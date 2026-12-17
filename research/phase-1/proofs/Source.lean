import Lookup

namespace Rindr.Phase1.Source

inductive Kind where
  | accountKey
  | request
  | replyStatus
  | ledgerKey
  | text
  | flag
  | appendStatus
  | readGrant
  | appendGrant
  | lookup
  | unknown
  deriving DecidableEq

inductive Label where
  | «public»
  | secret
  deriving DecidableEq

structure ValueType where
  kind : Kind
  label : Label

structure Parameter where
  name : String
  valueType : ValueType

inductive Operation where
  | authorizeRead
  | read
  | reply
  | authorizeAppend
  | append
  deriving DecidableEq

inductive Argument where
  | name (name : String)
  | literal
  deriving DecidableEq

inductive Instruction where
  | bind (name : String) (op : Operation) (args : List Argument)
  | guard (argument : Argument)
  | returnCall (op : Operation) (args : List Argument)

inductive Source where
  | malformed
  | function (effects : List Operation) (parameters : List Parameter)
      (result : ValueType) (body : List Instruction)

inductive Profile where
  | requestService
  | append

inductive Reason where
  | syntax
  | signature
  | publicBoundary
  | effectCeiling
  | binding
  | sequence
  | operands

inductive Plan where
  | requestService
  | append (guarded : Bool)

private def signature : Profile → List Kind × Kind
  | .requestService => ([.accountKey, .request, .request], .replyStatus)
  | .append => ([.ledgerKey, .request, .text, .flag], .appendStatus)

private def matchesSignature (profile : Profile) (parameters : List Parameter)
    (result : ValueType) : Bool :=
  let (kinds, resultKind) := signature profile
  decide (parameters.map (fun parameter => parameter.valueType.kind) = kinds ∧
    result.kind = resultKind)

def publicInterface (parameters : List Parameter) (result : ValueType) : Bool :=
  parameters.all (fun parameter => decide (parameter.valueType.label = .public)) &&
    decide (result.label = .public)

def requiredEffects : Profile → List Operation
  | .requestService => [.authorizeRead, .read, .reply]
  | .append => [.authorizeAppend, .append]

-- Each ceiling lists distinct effects, so these checks also exclude duplicates.
def withinCeiling (profile : Profile) (declared : List Operation) : Bool :=
  let ceiling := requiredEffects profile
  decide (declared.length = ceiling.length) &&
    ceiling.all (fun operation => decide (operation ∈ declared))

private def reservedNames : List String :=
  ["authorize_read", "read", "reply", "authorize_append", "append", "guard", "effects"]

private def distinct : List String → Bool
  | [] => true
  | name :: following => decide (name ∉ following) && distinct following

private def freshBindings (parameters : List Parameter) (body : List Instruction) : Bool :=
  let names := parameters.map Parameter.name ++ body.filterMap (fun
    | .bind name _ _ => some name
    | .guard _ | .returnCall _ _ => none)
  distinct names && names.all (fun name => decide (name ∉ reservedNames))

private def appendPlan (ledger caller row flag : Parameter) (grant : String)
    (issueArgs : List Argument) (guard : Option Argument) (commitArgs : List Argument) :
    Except Reason Plan :=
  let guardMatches := match guard with
    | none => true
    | some condition => decide (condition = .name flag.name)
  if guardMatches && decide (issueArgs = [.name ledger.name, .name caller.name] ∧
      commitArgs = [.name grant, .name row.name]) then
    .ok (.append guard.isSome)
  else
    .error .operands

private def lower : Profile → List Parameter → List Instruction → Except Reason Plan
  | .requestService, [key, caller, sink],
      [.bind grant .authorizeRead issueArgs, .bind lookup .read readArgs, .returnCall .reply replyArgs] =>
    if issueArgs = [.name key.name, .name caller.name] ∧
        readArgs = [.name grant] ∧ replyArgs = [.name lookup, .name sink.name] then
      .ok .requestService
    else
      .error .operands
  | .append, [ledger, caller, row, flag],
      [.bind grant .authorizeAppend issueArgs, .returnCall .append commitArgs] =>
    appendPlan ledger caller row flag grant issueArgs none commitArgs
  | .append, [ledger, caller, row, flag],
      [.bind grant .authorizeAppend issueArgs, .guard condition, .returnCall .append commitArgs] =>
    appendPlan ledger caller row flag grant issueArgs (some condition) commitArgs
  | _, _, _ => .error .sequence

def admit (profile : Profile) : Source → Except Reason Plan
  | .malformed => .error .syntax
  | .function effects parameters result body =>
    if !matchesSignature profile parameters result then .error .signature
    else if !publicInterface parameters result then .error .publicBoundary
    else if !withinCeiling profile effects then .error .effectCeiling
    else if !freshBindings parameters body then .error .binding
    else lower profile parameters body

theorem admitted_public_within_ceiling (profile : Profile) (effects : List Operation)
    (parameters : List Parameter) (result : ValueType) (body : List Instruction) (plan : Plan)
    (admitted : admit profile (.function effects parameters result body) = .ok plan) :
    publicInterface parameters result = true ∧ withinCeiling profile effects = true := by
  cases signatureOK : matchesSignature profile parameters result <;>
    cases publicOK : publicInterface parameters result <;>
    cases effectsOK : withinCeiling profile effects <;>
    simp [admit, signatureOK, publicOK, effectsOK] at admitted ⊢

structure AppendInput where
  caller : Lookup.Binding
  ledger : String
  row : String
  proceed : Bool
  before : Bool
  signal : Rindr.E01.Ordered.Signal

inductive HostInput where
  | requestService (query : Lookup.Query) (host : Lookup.HostInput)
  | append (input : AppendInput)

inductive AppendPoint where
  | beforeAppend
  | afterAppend

inductive AppendEffect where
  | write (caller : Lookup.Binding) (ledger row : String)
  | signal (point : AppendPoint) (signal : Lookup.Signal) (epoch : Nat)
  | unexpectedRead (value : Bool)

inductive AppendExit where
  | appended
  | unavailable
  | guardFailed

structure AppendReceipt where
  effects : List AppendEffect
  outcome : AppendExit

private def appendAllowed (input : AppendInput) : Bool :=
  decide (input.caller.principal = "casey" ∧ input.caller.tenant = .cedar ∧ input.ledger = "owned_rows")

private def appendPoint (input : AppendInput) : AppendPoint :=
  if input.before then .beforeAppend else .afterAppend

private def projectAppendEffect (input : AppendInput) : Rindr.E01.Ordered.Event → AppendEffect
  | .append _ => .write input.caller input.ledger input.row
  | .cancel => .signal (appendPoint input) .cancel 7
  | .revoke epoch => .signal (appendPoint input) .revoke epoch
  | .read value => .unexpectedRead value

private def projectAppendExit : Rindr.E01.Ordered.Outcome → AppendExit
  | .returned true => .appended
  | .guardFault => .guardFailed
  | .returned false | .readDenied | .appendDenied => .unavailable

private def executeAppend (guarded : Bool) (input : AppendInput) : AppendReceipt :=
  let guard : Rindr.E01.Expr := if guarded then .publicBit else .literal true
  let episode : Rindr.E01.Ordered.Episode := ⟨false, guard, .literal true, .literal true, input.before⟩
  let host : Rindr.E01.Ordered.HostTranscript := ⟨false, false, appendAllowed input, input.signal⟩
  let trace := Rindr.E01.Ordered.evaluate episode input.proceed false host
  ⟨trace.events.map (projectAppendEffect input), projectAppendExit trace.outcome⟩

inductive Result where
  | refused (reason : Reason)
  | requestService (receipt : Lookup.Receipt)
  | append (receipt : AppendReceipt)
  | inputMismatch

def execute (profile : Profile) (source : Source) (input : HostInput) : Result :=
  match admit profile source, input with
  | .error reason, _ => .refused reason
  | .ok .requestService, .requestService query host =>
    .requestService (Lookup.Entry.execute (.requestService query) host false)
  | .ok (.append guarded), .append host => .append (executeAppend guarded host)
  | .ok _, _ => .inputMismatch

def status : Result → Option Lookup.PublicStatus
  | .requestService receipt => some (Lookup.publicStatus receipt.outcome)
  | _ => none

theorem refused_before_effects (profile : Profile) (source : Source) (input : HostInput) (reason : Reason)
    (refused : admit profile source = .error reason) : execute profile source input = .refused reason := by
  simp [execute, refused]

theorem admitted_service_uses_lookup_entry (profile : Profile) (source : Source)
    (query : Lookup.Query) (host : Lookup.HostInput) (admitted : admit profile source = .ok .requestService) :
    execute profile source (.requestService query host) =
      .requestService (Lookup.Entry.execute (.requestService query) host false) := by
  simp [execute, admitted]

end Rindr.Phase1.Source

#print axioms Rindr.Phase1.Source.admitted_public_within_ceiling
#print axioms Rindr.Phase1.Source.refused_before_effects
#print axioms Rindr.Phase1.Source.admitted_service_uses_lookup_entry
