import Profile

namespace Rindr.Phase1.Lookup

abbrev Tenant := Rindr.E01.Reply.Tenant
abbrev Binding := Rindr.E01.Reply.Request

structure Key where
  tenant : Tenant
  localId : Nat
  deriving DecidableEq

structure Account where
  key : Key
  title : String
  privateNote : String

inductive Query where
  | rejected
  | account (key : Key)

inductive Fence where
  | beforeRead
  | beforeReply

inductive Signal where
  | cancel
  | revoke

structure HostInput where
  caller : Binding
  sink : Binding
  accounts : List Account
  beforeRead : List Signal
  beforeReply : List Signal

inductive Effect where
  | lookup (request : Binding) (key : Key) (found : Bool)
  | reply (sink : Binding) (id : Nat) (title : String)
  | signal (point : Fence) (cause : Signal) (epoch : Nat)

inductive Exit where
  | badRequest
  | authorizeDenied
  | readDenied
  | releaseDenied
  | missing
  | delivered

structure Receipt where
  effects : List Effect
  outcome : Exit

structure PublicStatus where
  status : Nat
  code : String

def publicStatus : Exit → PublicStatus
  | .badRequest => ⟨400, "bad-request"⟩
  | .authorizeDenied | .readDenied | .releaseDenied => ⟨403, "unavailable"⟩
  | .missing => ⟨404, "missing"⟩
  | .delivered => ⟨200, "delivered"⟩

private structure Authority where
  active : Bool
  epoch : Nat

private def initialAuthority : Authority := ⟨true, 7⟩

private def current (authority : Authority) : Bool :=
  authority.active && (authority.epoch == initialAuthority.epoch)

private def scopeAllowed (caller : Binding) (key : Key) : Bool :=
  decide (caller.tenant = key.tenant ∧ 1 ≤ key.localId ∧ key.localId ≤ 999) &&
    match key.tenant with
    | .cedar => caller.principal == "casey"
    | .birch => caller.principal == "rowan"

private def applySignal (state : Authority) : Signal → Authority
  | .cancel => {state with active := false}
  | .revoke => {state with epoch := state.epoch + 1}

private def reach (point : Fence) : List Signal → Authority → Authority × List Effect
  | [], state => (state, [])
  | cause :: signals, state =>
    let next := applySignal state cause
    let (final, following) := reach point signals next
    (final, .signal point cause next.epoch :: following)

-- The answer remains inside the host until the current binding is checked.
def release (prior : List Effect) (key : Key) (caller sink : Binding)
    (authorized : Bool) (answer : Option Account) : Receipt :=
  if authorized && decide (sink = caller) then
    match answer with
    | none => ⟨prior, .missing⟩
    | some row => ⟨prior ++ [.reply sink key.localId row.title], .delivered⟩
  else
    ⟨prior, .releaseDenied⟩

theorem missing_requires_current_binding (prior : List Effect) (key : Key) (caller sink : Binding)
    (authorized : Bool) (answer : Option Account)
    (reported : (release prior key caller sink authorized answer).outcome = .missing) :
    authorized = true ∧ sink = caller ∧ answer = none ∧
      (release prior key caller sink authorized answer).effects = prior := by
  cases authorized <;> cases answer <;> by_cases same : sink = caller <;>
    simp [release, same] at reported ⊢

theorem denied_release_preserves_prior (prior : List Effect) (key : Key) (caller sink : Binding)
    (authorized : Bool) (answer : Option Account) (blocked : authorized = false ∨ sink ≠ caller) :
    release prior key caller sink authorized answer = ⟨prior, .releaseDenied⟩ := by
  rcases blocked with closed | wrongSink
  · simp [release, closed]
  · simp [release, wrongSink]

def evaluate (query : Query) (host : HostInput) : Receipt :=
  match query with
  | .rejected => ⟨[], .badRequest⟩
  | .account key =>
    if scopeAllowed host.caller key then
      let (readState, beforeRead) := reach .beforeRead host.beforeRead initialAuthority
      if current readState then
        let answer := host.accounts.find? (fun row => decide (row.key = key))
        let (replyState, beforeReply) := reach .beforeReply host.beforeReply readState
        let prior := beforeRead ++ [.lookup host.caller key answer.isSome] ++ beforeReply
        release prior key host.caller host.sink (current replyState) answer
      else
        ⟨beforeRead, .readDenied⟩
    else
      ⟨[], .authorizeDenied⟩

theorem wrong_sink_hides_account_snapshot (query : Query) (host : HostInput)
    (left right : List Account) (wrongSink : host.sink ≠ host.caller) :
    publicStatus (evaluate query {host with accounts := left}).outcome =
      publicStatus (evaluate query {host with accounts := right}).outcome := by
  cases query with
  | rejected => rfl
  | account key =>
    by_cases allowed : scopeAllowed host.caller key = true
    · by_cases readable : current (reach .beforeRead host.beforeRead initialAuthority).1 = true
      · simp [evaluate, allowed, readable, release, wrongSink]
      · simp [evaluate, allowed, readable]
    · simp [evaluate, allowed]

namespace Entry

inductive Program where
  | firstCore (body : Rindr.FirstCore.Profile.Program)
  | requestService (query : Query)

def Inputs : Program → Type
  | .firstCore _ => Rindr.FirstCore.Profile.PublicInputs
  | .requestService _ => HostInput

def Result : Program → Type
  | .firstCore _ => Rindr.FirstCore.Profile.Result
  | .requestService _ => Receipt

def execute : (program : Program) → Inputs program → Bool → Result program
  | .firstCore body, input, secret => Rindr.FirstCore.Profile.execute body input secret
  | .requestService query, input, _ => evaluate query input

theorem equal_result_at_fixed_inputs (program : Program) (input : Inputs program) (left right : Bool) :
    execute program input left = execute program input right := by
  cases program with
  | firstCore body => exact Rindr.FirstCore.Profile.equal_public_result body input left right
  | requestService _ => rfl

end Entry

end Rindr.Phase1.Lookup

#print axioms Rindr.Phase1.Lookup.missing_requires_current_binding
#print axioms Rindr.Phase1.Lookup.denied_release_preserves_prior
#print axioms Rindr.Phase1.Lookup.wrong_sink_hides_account_snapshot
#print axioms Rindr.Phase1.Lookup.Entry.equal_result_at_fixed_inputs
