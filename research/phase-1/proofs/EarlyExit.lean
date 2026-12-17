import Lowering

namespace Rindr.Phase1.EarlyExit

open Rindr.E01 (Expr evalExpr label)

inductive Line where
  | base (instruction : TypedLowering.Line)
  | stopWhen (condition : TypedLowering.Pure)

inductive Program where
  | malformed
  | function (effects : List Source.Operation) (parameters : List Source.Parameter)
      (result : Source.ValueType) (body : List Line)

inductive Reason where
  | syntax
  | prior (reason : TypedLowering.Reason)
  | reservedStatus
  | sequence
  | pureOperand
  | secretExit

private inductive Step where
  | operation (operation : Source.Operation)
  | stop

private def projectStep : Line → Option Step
  | .base (.host (.bind _ operation _)) => some (.operation operation)
  | .base (.host (.returnCall operation _)) => some (.operation operation)
  | .base _ => none
  | .stopWhen _ => some .stop

private def stripStop : Line → Option TypedLowering.Line
  | .base instruction => some instruction
  | .stopWhen _ => none

private def bindsStatus : Line → Bool
  | .base (.bind name _) | .base (.host (.bind name _ _)) => name == "ReplyStatus"
  | _ => false

private def admitBackbone : Program → Except Reason Unit
  | .malformed => .error .syntax
  | .function effects parameters result body =>
    let backbone := TypedLowering.Program.function effects parameters result (body.filterMap stripStop)
    match TypedLowering.check .requestService backbone with
    | .error reason => .error (.prior reason)
    | .ok _ =>
      if parameters.any (fun parameter => parameter.name == "ReplyStatus") || body.any bindsStatus then
        .error .reservedStatus
      else
        match body.filterMap projectStep with
        | [.operation .authorizeRead, .operation .read, .stop, .operation .reply] => .ok ()
        | _ => .error .sequence

private def inputNames : List Source.Parameter → Option (String × String)
  | [_, _, _, pub, secret] => some (pub.name, secret.name)
  | _ => none

private def initial (publicName secretName : String) (publicValue secretValue : α) : String → Option α :=
  fun name => if name = publicName then some publicValue else if name = secretName then some secretValue else none

private def withLocal (environment : String → Option α) (name : String) (value : α) : String → Option α :=
  fun query => if query = name then some value else environment query

private def scanStop (interpret : (String → Option α) → TypedLowering.Pure → Option α)
    (environment : String → Option α) : List Line → Option α
  | [] => none
  | .base (.bind name value) :: rest => do
    let resolved ← interpret environment value
    scanStop interpret (withLocal environment name resolved) rest
  | .base _ :: rest => scanStop interpret environment rest
  | .stopWhen condition :: _ => interpret environment condition

private def decideStop (interpret : (String → Option α) → TypedLowering.Pure → Option α)
    (publicValue secretValue : α) : Program → Option α
  | .malformed => none
  | .function _ parameters _ body => do
    let (publicName, secretName) ← inputNames parameters
    scanStop interpret (initial publicName secretName publicValue secretValue) body

private def compileStop : Program → Option Expr := decideStop TypedLowering.substitute .publicBit .secretBit

def evalStop (program : Program) (pub secret : Bool) : Option Bool :=
  decideStop TypedLowering.evalPure pub secret program

def check (program : Program) : Except Reason TypedLowering.Guard :=
  match admitBackbone program with
  | .error reason => .error reason
  | .ok () =>
    match compileStop program with
    | none => .error .pureOperand
    | some expression =>
      if low : label expression = false then .ok ⟨expression, low⟩ else .error .secretExit

private def values (environment : String → Option Expr) (pub secret : Bool) : String → Option Bool :=
  fun name => (environment name).map (fun expression => evalExpr expression pub secret)

private theorem values_initial (publicName secretName : String) (pub secret : Bool) :
    values (initial publicName secretName .publicBit .secretBit) pub secret =
      initial publicName secretName pub secret := by
  funext name
  unfold values initial
  by_cases isPublic : name = publicName
  · simp [isPublic, evalExpr]
  · rw [ite_eq_right isPublic, ite_eq_right isPublic]
    by_cases isSecret : name = secretName <;> simp [isSecret, evalExpr]

private theorem values_withLocal (environment : String → Option Expr) (name : String)
    (value : Expr) (pub secret : Bool) :
    values (withLocal environment name value) pub secret =
      withLocal (values environment pub secret) name (evalExpr value pub secret) := by
  funext query
  by_cases same : query = name <;> simp [values, withLocal, same]

private theorem scan_preserves_value (body : List Line) (environment : String → Option Expr)
    (pub secret : Bool) :
    scanStop TypedLowering.evalPure (values environment pub secret) body =
      (scanStop TypedLowering.substitute environment body).map (fun expr => evalExpr expr pub secret) := by
  induction body generalizing environment with
  | nil => rfl
  | cons line rest ih =>
    cases line with
    | stopWhen condition => exact TypedLowering.substitution_preserves_value environment condition pub secret
    | base instruction =>
      cases instruction with
      | host _ | guard _ => exact ih environment
      | bind name value =>
        have evaluated : TypedLowering.evalPure (values environment pub secret) value =
            (TypedLowering.substitute environment value).map (fun expr => evalExpr expr pub secret) :=
          TypedLowering.substitution_preserves_value environment value pub secret
        cases compiled : TypedLowering.substitute environment value with
        | none => simp [scanStop, evaluated, compiled]
        | some expression =>
          simpa [scanStop, evaluated, compiled, values_withLocal] using
            ih (withLocal environment name expression)

private theorem compilation_preserves_value (program : Program) (pub secret : Bool) :
    evalStop program pub secret = (compileStop program).map (fun expression => evalExpr expression pub secret) := by
  cases program with
  | malformed => rfl
  | function effects parameters result body =>
    cases names : inputNames parameters with
    | none => simp [evalStop, compileStop, decideStop, names]
    | some pair =>
      rcases pair with ⟨publicName, secretName⟩
      simpa [evalStop, compileStop, decideStop, names, values_initial] using
        scan_preserves_value body (initial publicName secretName .publicBit .secretBit) pub secret

theorem admitted_stop_is_lexical (program : Program) (guard : TypedLowering.Guard) (pub secret : Bool)
    (admitted : check program = .ok guard) : evalStop program pub secret = some (evalExpr guard.expression pub secret) := by
  have evaluated := compilation_preserves_value program pub secret
  cases checked : admitBackbone program with
  | error reason => simp [check, checked] at admitted
  | ok valid =>
    cases valid
    cases compiled : compileStop program with
    | none => simp [check, checked, compiled] at admitted
    | some expression =>
      by_cases low : label expression = false
      · have identified : (⟨expression, low⟩ : TypedLowering.Guard) = guard := by
          simpa [check, checked, compiled, low] using admitted
        simpa [compiled, ← identified] using evaluated
      · simp [check, checked, compiled, low] at admitted

inductive Code where
  | authorizeRead
  | read
  | returnNoContentIf (expression : Expr)
  | reply
  | authorizeAppend
  deriving DecidableEq

structure Artifact where
  effects : List Source.Operation
  code : List Code
  deriving DecidableEq

def lower (guard : TypedLowering.Guard) : Artifact :=
  ⟨Source.requiredEffects .requestService, [.authorizeRead, .read, .returnNoContentIf guard.expression, .reply]⟩

inductive ArtifactReason where
  | effectCeiling
  | sequence
  | secretExit

def validate (artifact : Artifact) : Except ArtifactReason TypedLowering.Guard :=
  if !Source.withinCeiling .requestService artifact.effects then .error .effectCeiling
  else
    match artifact.code with
    | [.authorizeRead, .read, .returnNoContentIf expression, .reply] =>
      if low : label expression = false then .ok ⟨expression, low⟩ else .error .secretExit
    | _ => .error .sequence

theorem lowering_validates (guard : TypedLowering.Guard) : validate (lower guard) = .ok guard := by
  rcases guard with ⟨expression, low⟩
  change (if h : label expression = false then (Except.ok ⟨expression, h⟩ : Except ArtifactReason TypedLowering.Guard)
    else .error .secretExit) = .ok ⟨expression, low⟩
  simp [low]

inductive GateError where
  | source (reason : Reason)
  | artifact (reason : ArtifactReason)
  | notLowering

def verify (program : Program) (artifact : Artifact) : Except GateError TypedLowering.Guard :=
  match check program with
  | .error reason => .error (.source reason)
  | .ok sourceGuard =>
    match validate artifact with
    | .error reason => .error (.artifact reason)
    | .ok targetGuard =>
      if artifact = lower sourceGuard then .ok targetGuard else .error .notLowering

theorem verify_accepts_lowering (program : Program) (guard : TypedLowering.Guard)
    (admitted : check program = .ok guard) : verify program (lower guard) = .ok guard := by
  simp [verify, admitted, lowering_validates]

theorem verified_artifact_matches_lowering (program : Program) (artifact : Artifact)
    (sourceGuard targetGuard : TypedLowering.Guard) (admitted : check program = .ok sourceGuard)
    (verified : verify program artifact = .ok targetGuard) : artifact = lower sourceGuard := by
  by_cases identical : artifact = lower sourceGuard
  · exact identical
  · cases valid : validate artifact <;> simp [verify, admitted, valid, identical] at verified

inductive Exit where
  | inherited (outcome : Lookup.Exit)
  | noContent

inductive Call where
  | authorizeRead
  | read
  | reply

structure Receipt where
  calls : List Call
  fences : List Lookup.Fence
  effects : List Lookup.Effect
  outcome : Exit

private structure Authority where
  active : Bool
  epoch : Nat

private def initialAuthority : Authority := ⟨true, 7⟩

private def current (authority : Authority) : Bool :=
  authority.active && (authority.epoch == initialAuthority.epoch)

private def scopeAllowed (caller : Lookup.Binding) (key : Lookup.Key) : Bool :=
  decide (caller.tenant = key.tenant ∧ 1 ≤ key.localId ∧ key.localId ≤ 999) &&
    match key.tenant with
    | .cedar => caller.principal == "casey"
    | .birch => caller.principal == "rowan"

private def stepSignal (authority : Authority) : Lookup.Signal → Authority
  | .cancel => {authority with active := false}
  | .revoke => {authority with epoch := authority.epoch + 1}

private def reachFence (point : Lookup.Fence) : List Lookup.Signal → Authority → Authority × List Lookup.Effect
  | [], authority => (authority, [])
  | cause :: signals, authority =>
    let next := stepSignal authority cause
    let (final, following) := reachFence point signals next
    (final, .signal point cause next.epoch :: following)

-- This split reexpresses the pinned lookup prefixes and retains Lookup.release for continuation.
def evaluate (query : Lookup.Query) (host : Lookup.HostInput) (stop : Bool) : Receipt :=
  match query with
  | .rejected => ⟨[], [], [], .inherited .badRequest⟩
  | .account key =>
    if scopeAllowed host.caller key then
      let (readState, beforeRead) := reachFence .beforeRead host.beforeRead initialAuthority
      if current readState then
        let answer := host.accounts.find? (fun row => decide (row.key = key))
        let throughRead := beforeRead ++ [.lookup host.caller key answer.isSome]
        if stop then
          ⟨[.authorizeRead, .read], [.beforeRead], throughRead, .noContent⟩
        else
          let (replyState, beforeReply) := reachFence .beforeReply host.beforeReply readState
          let released := Lookup.release (throughRead ++ beforeReply) key host.caller host.sink
            (current replyState) answer
          ⟨[.authorizeRead, .read, .reply], [.beforeRead, .beforeReply], released.effects,
            .inherited released.outcome⟩
      else
        ⟨[.authorizeRead, .read], [.beforeRead], beforeRead, .inherited .readDenied⟩
    else
      ⟨[.authorizeRead], [], [], .inherited .authorizeDenied⟩

def publicStatus : Exit → Lookup.PublicStatus
  | .inherited outcome => Lookup.publicStatus outcome
  | .noContent => ⟨204, "no-content"⟩

theorem stopped_execution_skips_reply (query : Lookup.Query) (host : Lookup.HostInput) :
    Call.reply ∉ (evaluate query host true).calls ∧
      Lookup.Fence.beforeReply ∉ (evaluate query host true).fences := by
  cases query with
  | rejected => simp [evaluate]
  | account key =>
    by_cases allowed : scopeAllowed host.caller key = true
    · by_cases readable : current (reachFence .beforeRead host.beforeRead initialAuthority).1 = true <;>
        simp [evaluate, allowed, readable]
    · simp [evaluate, allowed]

private def noDelivery : Lookup.Effect → Prop
  | .reply _ _ _ | .signal .beforeReply _ _ => False
  | _ => True

private theorem read_signals_have_no_delivery (signals : List Lookup.Signal) (authority : Authority)
    (effect : Lookup.Effect) (recorded : effect ∈ (reachFence .beforeRead signals authority).2) :
    noDelivery effect := by
  induction signals generalizing authority with
  | nil => simp [reachFence] at recorded
  | cons cause rest ih =>
    cases reached : reachFence .beforeRead rest (stepSignal authority cause) with
    | mk next events =>
      simp [reachFence, reached] at recorded
      rcases recorded with first | following
      · subst effect
        trivial
      · exact ih (stepSignal authority cause) (by simpa [reached] using following)

theorem stopped_execution_has_no_delivery (query : Lookup.Query) (host : Lookup.HostInput)
    (effect : Lookup.Effect) : effect ∈ (evaluate query host true).effects →
    (match effect with
    | .reply _ _ _ | .signal .beforeReply _ _ => False
    | _ => True) := by
  change _ → noDelivery effect
  intro recorded
  cases query with
  | rejected => simp [evaluate] at recorded
  | account key =>
    by_cases allowed : scopeAllowed host.caller key = true
    · cases reached : reachFence .beforeRead host.beforeRead initialAuthority with
      | mk state events =>
        have safe (seen : effect ∈ events) : noDelivery effect :=
          read_signals_have_no_delivery host.beforeRead initialAuthority effect (by simpa [reached] using seen)
        by_cases readable : current state = true
        · simp [evaluate, allowed, reached, readable] at recorded
          rcases recorded with beforeRead | lookup
          · exact safe beforeRead
          · subst effect
            trivial
        · simp [evaluate, allowed, reached, readable] at recorded
          exact safe recorded
    · simp [evaluate, allowed] at recorded

theorem stopped_status_hides_reply_inputs (query : Lookup.Query) (host : Lookup.HostInput)
    (leftSink rightSink : Lookup.Binding) (leftAccounts rightAccounts : List Lookup.Account) :
    publicStatus (evaluate query {host with sink := leftSink, accounts := leftAccounts} true).outcome =
      publicStatus (evaluate query {host with sink := rightSink, accounts := rightAccounts} true).outcome := by
  cases query with
  | rejected => rfl
  | account key =>
    by_cases allowed : scopeAllowed host.caller key = true
    · by_cases readable : current (reachFence .beforeRead host.beforeRead initialAuthority).1 = true <;>
        simp [evaluate, allowed, readable]
    · simp [evaluate, allowed]

inductive Result where
  | refused (reason : GateError)
  | entered (receipt : Receipt)

def executeSource (program : Program) (query : Lookup.Query) (host : Lookup.HostInput)
    (pub secret : Bool) : Result :=
  match check program with
  | .error reason => .refused (.source reason)
  | .ok _ =>
    match evalStop program pub secret with
    | none => .refused (.source .pureOperand)
    | some stop => .entered (evaluate query host stop)

def executeLowered (program : Program) (artifact : Artifact) (query : Lookup.Query) (host : Lookup.HostInput)
    (pub secret : Bool) : Result :=
  match verify program artifact with
  | .error reason => .refused reason
  | .ok guard => .entered (evaluate query host (evalExpr guard.expression pub secret))

def status : Result → Option Lookup.PublicStatus
  | .refused _ => none
  | .entered receipt => some (publicStatus receipt.outcome)

theorem admitted_lowering_preserves_result (program : Program) (guard : TypedLowering.Guard)
    (query : Lookup.Query) (host : Lookup.HostInput) (pub secret : Bool) (admitted : check program = .ok guard) :
    executeLowered program (lower guard) query host pub secret = executeSource program query host pub secret := by
  simp [executeLowered, executeSource, admitted, verify_accepts_lowering program guard admitted,
    admitted_stop_is_lexical program guard pub secret admitted]

theorem source_refusal_precedes_entry (program : Program) (artifact : Artifact) (query : Lookup.Query)
    (host : Lookup.HostInput) (pub secret : Bool) (reason : Reason) (rejected : check program = .error reason) :
    executeSource program query host pub secret = .refused (.source reason) ∧
      executeLowered program artifact query host pub secret = .refused (.source reason) := by
  simp [executeSource, executeLowered, verify, rejected]

theorem admitted_source_hides_secret (program : Program) (guard : TypedLowering.Guard) (query : Lookup.Query)
    (host : Lookup.HostInput) (pub leftSecret rightSecret : Bool) (admitted : check program = .ok guard) :
    executeSource program query host pub leftSecret = executeSource program query host pub rightSecret := by
  have low := Rindr.E01.low_expression_agreement guard.expression pub leftSecret rightSecret guard.nonsecret
  simp [executeSource, admitted, admitted_stop_is_lexical program guard _ _ admitted, low]

end Rindr.Phase1.EarlyExit

#print axioms Rindr.Phase1.EarlyExit.admitted_stop_is_lexical
#print axioms Rindr.Phase1.EarlyExit.lowering_validates
#print axioms Rindr.Phase1.EarlyExit.verified_artifact_matches_lowering
#print axioms Rindr.Phase1.EarlyExit.stopped_execution_skips_reply
#print axioms Rindr.Phase1.EarlyExit.stopped_execution_has_no_delivery
#print axioms Rindr.Phase1.EarlyExit.stopped_status_hides_reply_inputs
#print axioms Rindr.Phase1.EarlyExit.admitted_lowering_preserves_result
#print axioms Rindr.Phase1.EarlyExit.source_refusal_precedes_entry
#print axioms Rindr.Phase1.EarlyExit.admitted_source_hides_secret
