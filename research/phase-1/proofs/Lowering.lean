import Source

namespace Rindr.Phase1.TypedLowering

open Rindr.E01 (Expr evalExpr label)

inductive Pure where
  | bit (value : Bool)
  | var (name : String)
  | neg (operand : Pure)
  | conj (left right : Pure)
  | same (left right : Pure)

def substitute (environment : String → Option Expr) : Pure → Option Expr
  | .bit value => some (.literal value)
  | .var name => environment name
  | .neg operand => (substitute environment operand).map .neg
  | .conj left right => do
    let lhs ← substitute environment left
    let rhs ← substitute environment right
    pure (.conj lhs rhs)
  | .same left right => do
    let lhs ← substitute environment left
    let rhs ← substitute environment right
    pure (.same lhs rhs)

def evalPure (environment : String → Option Bool) : Pure → Option Bool
  | .bit value => some value
  | .var name => environment name
  | .neg operand => (evalPure environment operand).map Rindr.E01.negate
  | .conj left right => do
    let lhs ← evalPure environment left
    let rhs ← evalPure environment right
    pure (Rindr.E01.both lhs rhs)
  | .same left right => do
    let lhs ← evalPure environment left
    let rhs ← evalPure environment right
    pure (lhs == rhs)

theorem substitution_preserves_value (environment : String → Option Expr)
    (expression : Pure) (pub secret : Bool) :
    evalPure (fun name => (environment name).map (fun expr => evalExpr expr pub secret)) expression =
      (substitute environment expression).map (fun expr => evalExpr expr pub secret) := by
  induction expression with
  | bit value => rfl
  | var name => rfl
  | neg operand ih =>
    cases compiled : substitute environment operand <;>
      simp [evalPure, substitute, ih, compiled, evalExpr]
  | conj left right ihLeft ihRight =>
    cases compiledLeft : substitute environment left <;>
      cases compiledRight : substitute environment right <;>
      simp [evalPure, substitute, ihLeft, ihRight, compiledLeft, compiledRight, evalExpr]
  | same left right ihLeft ihRight =>
    cases compiledLeft : substitute environment left <;>
      cases compiledRight : substitute environment right <;>
      simp [evalPure, substitute, ihLeft, ihRight, compiledLeft, compiledRight, evalExpr]

inductive Line where
  | bind (name : String) (value : Pure)
  | host (instruction : Source.Instruction)
  | guard (value : Pure)

inductive Program where
  | malformed
  | function (effects : List Source.Operation) (parameters : List Source.Parameter)
      (result : Source.ValueType) (body : List Line)

inductive Reason where
  | syntax
  | pureSignature
  | binding
  | trailing
  | pureOperand
  | secretGuard
  | host (reason : Source.Reason)

structure Guard where
  expression : Expr
  nonsecret : label expression = false

private def interpretGuard (guard : Option Guard) (pub secret : Bool) : Option Bool :=
  guard.map (fun value => evalExpr value.expression pub secret)

inductive Checked where
  | requestService
  | append (guard : Option Guard)

private def reserved : List String :=
  ["authorize_read", "read", "reply", "authorize_append", "append", "guard", "effects"]

private def fresh : List String → Bool
  | [] => true
  | name :: rest => decide (name ∉ reserved ∧ name ∉ rest) && fresh rest

private def boundName : Line → Option String
  | .bind name _ | .host (.bind name _ _) => some name
  | _ => none

private def hasTerminalReturn (body : List Line) : Bool :=
  match body.getLast? with
  | some (.host (.returnCall _ _)) => true
  | _ => false

private def usesPureGuards (body : List Line) : Bool :=
  body.all fun
    | .host (.guard _) => false
    | _ => true

private def hostInstructions (publicName : String) (body : List Line) : List Source.Instruction :=
  body.filterMap fun
    | .bind _ _ => none
    | .host instruction => some instruction
    | .guard _ => some (.guard (.name publicName))

private def valueIs (parameter : Source.Parameter) (kind : Source.Kind) (level : Source.Label) : Bool :=
  decide (parameter.valueType.kind = kind ∧ parameter.valueType.label = level)

private def resolvePure (environment : String → Option Expr) (value : Pure) : Except Reason Expr :=
  match substitute environment value with
  | some expression => .ok expression
  | none => .error .pureOperand

private def withLocal (environment : String → Option α) (name : String) (value : α) :
    String → Option α :=
  fun query => if query = name then some value else environment query

private def checkLines (environment : String → Option Expr) (guard : Option Guard) :
    List Line → Except Reason (Option Guard)
  | [] => .ok guard
  | .host _ :: rest => checkLines environment guard rest
  | .bind name value :: rest => do
    let expression ← resolvePure environment value
    checkLines (withLocal environment name expression) guard rest
  | .guard value :: rest => do
    let expression ← resolvePure environment value
    if low : label expression = false then
      checkLines environment (some ⟨expression, low⟩) rest
    else
      .error .secretGuard

-- These total Boolean expressions have no host events. The host receives the guard value
-- and applies it at the original guard position between authorization and the append fence.
def evalLines (environment : String → Option Bool) (guard : Option Bool) :
    List Line → Option (Option Bool)
  | [] => some guard
  | .host _ :: rest => evalLines environment guard rest
  | .bind name value :: rest => do
    let evaluated ← evalPure environment value
    evalLines (withLocal environment name evaluated) guard rest
  | .guard value :: rest => do
    let evaluated ← evalPure environment value
    evalLines environment (some evaluated) rest

private def values (environment : String → Option Expr) (pub secret : Bool) :
    String → Option Bool :=
  fun name => (environment name).map (fun expression => evalExpr expression pub secret)

private theorem values_withLocal (environment : String → Option Expr) (name : String)
    (expression : Expr) (pub secret : Bool) :
    values (withLocal environment name expression) pub secret =
      withLocal (values environment pub secret) name (evalExpr expression pub secret) := by
  funext query
  by_cases same : query = name <;> simp [values, withLocal, same]

private theorem eval_compiled (environment : String → Option Expr) (value : Pure)
    (expression : Expr) (pub secret : Bool) (compiled : substitute environment value = some expression) :
    evalPure (values environment pub secret) value = some (evalExpr expression pub secret) := by
  unfold values
  rw [substitution_preserves_value, compiled, Option.map_some]

private theorem checkLines_preserves_guard (body : List Line) (environment : String → Option Expr)
    (guard checked : Option Guard) (pub secret : Bool)
    (admitted : checkLines environment guard body = .ok checked) :
    evalLines (values environment pub secret) (interpretGuard guard pub secret) body =
      some (interpretGuard checked pub secret) := by
  induction body generalizing environment guard with
  | nil =>
    have same : guard = checked := Except.ok.inj admitted
    subst checked
    rfl
  | cons line rest ih =>
    cases line with
    | host instruction => exact ih environment guard admitted
    | bind name value =>
      cases compiled : substitute environment value with
      | none => simp [checkLines, resolvePure, compiled, Bind.bind, Except.bind] at admitted
      | some expression =>
        have following : checkLines (withLocal environment name expression) guard rest = .ok checked := by
          simpa [checkLines, resolvePure, compiled, Bind.bind, Except.bind] using admitted
        have evaluated := eval_compiled environment value expression pub secret compiled
        simpa [evalLines, evaluated, values_withLocal] using ih (withLocal environment name expression) guard following
    | guard value =>
      cases compiled : substitute environment value with
      | none => simp [checkLines, resolvePure, compiled, Bind.bind, Except.bind] at admitted
      | some expression =>
        by_cases low : label expression = false
        · have following : checkLines environment (some ⟨expression, low⟩) rest = .ok checked := by
            simpa [checkLines, resolvePure, compiled, Bind.bind, Except.bind, low] using admitted
          have evaluated := eval_compiled environment value expression pub secret compiled
          simpa [evalLines, evaluated, interpretGuard] using ih environment (some ⟨expression, low⟩) following
        · simp [checkLines, resolvePure, compiled, Bind.bind, Except.bind, low] at admitted

private def sourceParameters (profile : Source.Profile) (parameters : List Source.Parameter) :
    List Source.Parameter :=
  match profile with
  | .requestService => parameters.take 3
  | .append => parameters.take 4

private def pureParameters : List Source.Parameter → Option (Source.Parameter × Source.Parameter)
  | [_, _, _, pub, secret] => some (pub, secret)
  | _ => none

private def inputExpr (publicName secretName : String) : String → Option Expr :=
  fun name => if name = publicName then some .publicBit else if name = secretName then some .secretBit else none

private def inputBool (publicName secretName : String) (pub secret : Bool) : String → Option Bool :=
  fun name => if name = publicName then some pub else if name = secretName then some secret else none

private theorem input_values (publicName secretName : String) (pub secret : Bool) :
    values (inputExpr publicName secretName) pub secret = inputBool publicName secretName pub secret := by
  funext name
  unfold values inputExpr inputBool
  by_cases isPublic : name = publicName
  · simp [isPublic, evalExpr]
  · rw [ite_eq_right isPublic, ite_eq_right isPublic]
    by_cases isSecret : name = secretName <;> simp [isSecret, evalExpr]

def evalSourceGuard (program : Program) (pub secret : Bool) : Option (Option Bool) :=
  match program with
  | .malformed => none
  | .function _ parameters _ body => do
    let (publicParameter, secretParameter) ← pureParameters parameters
    evalLines (inputBool publicParameter.name secretParameter.name pub secret) none body

private def admitHost (profile : Source.Profile) (effects : List Source.Operation)
    (parameters : List Source.Parameter) (result : Source.ValueType) (body : List Line)
    (pub secret : Source.Parameter) : Except Reason Source.Plan :=
  if !(valueIs pub .flag .public && valueIs secret .flag .secret) then .error .pureSignature
  else if !fresh (parameters.map Source.Parameter.name ++ body.filterMap boundName) then .error .binding
  else if !hasTerminalReturn body then .error .trailing
  else
    let backbone : Source.Source :=
      .function effects (sourceParameters profile parameters) result (hostInstructions pub.name body)
    (Source.admit profile backbone).mapError Reason.host

private def checkGuard (profile : Source.Profile) : Program → Except Reason (Option Guard)
  | .malformed => .error .syntax
  | .function effects parameters result body =>
    if !usesPureGuards body then .error .syntax
    else
      match pureParameters parameters with
      | none => .error .pureSignature
      | some (pub, secret) => do
        let _ ← admitHost profile effects parameters result body pub secret
        checkLines (inputExpr pub.name secret.name) none body

private theorem checkGuard_preserves_value (profile : Source.Profile) (program : Program)
    (guard : Option Guard) (pub secret : Bool) (admitted : checkGuard profile program = .ok guard) :
    evalSourceGuard program pub secret = some (interpretGuard guard pub secret) := by
  cases program with
  | malformed => simp [checkGuard] at admitted
  | function effects parameters result body =>
    by_cases normalized : usesPureGuards body
    · cases named : pureParameters parameters with
      | none => simp [checkGuard, normalized, named] at admitted
      | some names =>
        obtain ⟨publicParameter, secretParameter⟩ := names
        cases host : admitHost profile effects parameters result body publicParameter secretParameter with
        | error reason => simp [checkGuard, normalized, named, host, Bind.bind, Except.bind] at admitted
        | ok plan =>
          have compiled : checkLines (inputExpr publicParameter.name secretParameter.name) none body = .ok guard := by
            simpa [checkGuard, normalized, named, host, Bind.bind, Except.bind] using admitted
          simpa [evalSourceGuard, named, interpretGuard, input_values] using
            checkLines_preserves_guard body (inputExpr publicParameter.name secretParameter.name)
              none guard pub secret compiled
    · simp [checkGuard, normalized] at admitted

def check (profile : Source.Profile) (program : Program) : Except Reason Checked :=
  match profile, checkGuard profile program with
  | _, .error reason => .error reason
  | .requestService, .ok _ => .ok .requestService
  | .append, .ok guard => .ok (.append guard)

def checkedProfile : Checked → Source.Profile
  | .requestService => .requestService
  | .append _ => .append

theorem checked_has_profile (profile : Source.Profile) (program : Program) (checked : Checked)
    (admitted : check profile program = .ok checked) : checkedProfile checked = profile := by
  cases profile with
  | requestService =>
    cases checked with
    | requestService => rfl
    | append _ => cases found : checkGuard .requestService program <;> simp [check, found] at admitted
  | append =>
    cases checked with
    | requestService => cases found : checkGuard .append program <;> simp [check, found] at admitted
    | append _ => rfl

deriving instance DecidableEq for Expr

inductive Code where
  | authorizeRead
  | read
  | reply
  | authorizeAppend
  | guard (expression : Expr)
  | append
  deriving DecidableEq

structure Artifact where
  effects : List Source.Operation
  code : List Code
  deriving DecidableEq

def lower : Checked → Artifact
  | .requestService => ⟨Source.requiredEffects .requestService, [.authorizeRead, .read, .reply]⟩
  | .append none => ⟨Source.requiredEffects .append, [.authorizeAppend, .append]⟩
  | .append (some guard) =>
    ⟨Source.requiredEffects .append, [.authorizeAppend, .guard guard.expression, .append]⟩

inductive ArtifactReason where
  | effectCeiling
  | sequence
  | secretGuard

def validate (profile : Source.Profile) (artifact : Artifact) : Except ArtifactReason Checked :=
  if !Source.withinCeiling profile artifact.effects then .error .effectCeiling
  else
    match profile, artifact.code with
    | .requestService, [.authorizeRead, .read, .reply] => .ok .requestService
    | .append, [.authorizeAppend, .append] => .ok (.append none)
    | .append, [.authorizeAppend, .guard expression, .append] =>
      if low : label expression = false then .ok (.append (some ⟨expression, low⟩))
      else .error .secretGuard
    | _, _ => .error .sequence

theorem lowering_validates (checked : Checked) : validate (checkedProfile checked) (lower checked) = .ok checked := by
  cases checked with
  | requestService => rfl
  | append guard =>
    cases guard with
    | none => rfl
    | some guard =>
      cases guard with
      | mk expression low =>
        change (if h : label expression = false then
          (Except.ok (.append (some ⟨expression, h⟩)) : Except ArtifactReason Checked)
          else .error .secretGuard) = .ok (.append (some ⟨expression, low⟩))
        simp [low]

inductive GateError where
  | source (reason : Reason)
  | artifact (reason : ArtifactReason)
  | notLowering

def verify (profile : Source.Profile) (program : Program) (artifact : Artifact) : Except GateError Checked :=
  match check profile program with
  | .error reason => .error (.source reason)
  | .ok sourceChecked =>
    match validate profile artifact with
    | .error reason => .error (.artifact reason)
    | .ok artifactChecked =>
      if artifact = lower sourceChecked then .ok artifactChecked else .error .notLowering

theorem verify_accepts_lowering (profile : Source.Profile) (program : Program) (checked : Checked)
    (admitted : check profile program = .ok checked) : verify profile program (lower checked) = .ok checked := by
  have validated : validate profile (lower checked) = .ok checked :=
    checked_has_profile profile program checked admitted ▸ lowering_validates checked
  simp [verify, admitted, validated]

theorem verified_artifact_matches_lowering (profile : Source.Profile) (program : Program)
    (artifact : Artifact) (sourceChecked artifactChecked : Checked)
    (admitted : check profile program = .ok sourceChecked)
    (verified : verify profile program artifact = .ok artifactChecked) : artifact = lower sourceChecked := by
  by_cases identical : artifact = lower sourceChecked
  · exact identical
  · cases valid : validate profile artifact <;> simp [verify, admitted, valid, identical] at verified

private def parameter (name : String) (kind : Source.Kind) : Source.Parameter := ⟨name, ⟨kind, .public⟩⟩

private def serviceSource : Source.Source :=
  .function (Source.requiredEffects .requestService)
    [parameter "key" .accountKey, parameter "caller" .request, parameter "sink" .request]
    ⟨.replyStatus, .public⟩
    [.bind "permit" .authorizeRead [.name "key", .name "caller"],
     .bind "result" .read [.name "permit"], .returnCall .reply [.name "result", .name "sink"]]

private def appendSource (guarded : Bool) : Source.Source :=
  .function (Source.requiredEffects .append)
    [parameter "ledger" .ledgerKey, parameter "caller" .request, parameter "row" .text, parameter "proceed" .flag]
    ⟨.appendStatus, .public⟩
    ([.bind "permit" .authorizeAppend [.name "ledger", .name "caller"]] ++
     (if guarded then [.guard (.name "proceed")] else []) ++
     [.returnCall .append [.name "permit", .name "row"]])

private def executeHost (profile : Source.Profile) (guard : Option Bool) (input : Source.HostInput) : Source.Result :=
  match profile, input with
  | .requestService, .requestService query host =>
    Source.execute .requestService serviceSource (.requestService query host)
  | .append, .append host =>
    Source.execute .append (appendSource guard.isSome) (.append {host with proceed := guard.getD host.proceed})
  | _, _ => .inputMismatch

private def executeChecked (checked : Checked) (input : Source.HostInput) (pub secret : Bool) : Source.Result :=
  match checked with
  | .requestService => executeHost .requestService none input
  | .append guard => executeHost .append (interpretGuard guard pub secret) input

inductive Result where
  | refused (reason : GateError)
  | entered (result : Source.Result)

def executeSource (profile : Source.Profile) (program : Program) (input : Source.HostInput)
    (pub secret : Bool) : Result :=
  match check profile program with
  | .error reason => .refused (.source reason)
  | .ok _ =>
    match evalSourceGuard program pub secret with
    | none => .refused (.source .pureOperand)
    | some guard => .entered (executeHost profile guard input)

def executeLowered (profile : Source.Profile) (program : Program) (artifact : Artifact)
    (input : Source.HostInput) (pub secret : Bool) : Result :=
  match verify profile program artifact with
  | .error reason => .refused reason
  | .ok checked => .entered (executeChecked checked input pub secret)

def status : Result → Option Lookup.PublicStatus
  | .refused _ => none
  | .entered result => Source.status result

theorem admitted_lowering_preserves_result (profile : Source.Profile) (program : Program)
    (checked : Checked) (input : Source.HostInput) (pub secret : Bool)
    (admitted : check profile program = .ok checked) :
    executeLowered profile program (lower checked) input pub secret =
      executeSource profile program input pub secret := by
  have loaded := verify_accepts_lowering profile program checked admitted
  cases normalized : checkGuard profile program with
  | error reason => cases profile <;> simp [check, normalized] at admitted
  | ok guard =>
    have lexical := checkGuard_preserves_value profile program guard pub secret normalized
    cases profile <;> simp [check, normalized] at admitted
    · subst checked
      cases input <;> simp [executeLowered, loaded, executeSource, check, normalized, lexical, executeChecked, executeHost]
    · subst checked
      simp [executeLowered, loaded, executeSource, check, normalized, lexical, executeChecked]

theorem source_refusal_precedes_entry (profile : Source.Profile) (program : Program) (artifact : Artifact)
    (input : Source.HostInput) (pub secret : Bool) (reason : Reason)
    (rejected : check profile program = .error reason) :
    executeSource profile program input pub secret = .refused (.source reason) ∧
      executeLowered profile program artifact input pub secret = .refused (.source reason) := by
  simp [executeSource, executeLowered, verify, rejected]

end Rindr.Phase1.TypedLowering

#print axioms Rindr.Phase1.TypedLowering.substitution_preserves_value
#print axioms Rindr.Phase1.TypedLowering.checkGuard_preserves_value
#print axioms Rindr.Phase1.TypedLowering.lowering_validates
#print axioms Rindr.Phase1.TypedLowering.verified_artifact_matches_lowering
#print axioms Rindr.Phase1.TypedLowering.admitted_lowering_preserves_result
#print axioms Rindr.Phase1.TypedLowering.source_refusal_precedes_entry
