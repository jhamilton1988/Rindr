import Core

namespace Rindr.E01.Reply

inductive Tenant where
  | cedar
  | birch
  deriving DecidableEq

structure Request where
  principal : String
  tenant : Tenant
  nonce : String
  deriving DecidableEq

inductive Signal where
  | none
  | cancel
  | revoke

inductive Position where
  | beforeRead
  | beforeReply
  | afterReply
  deriving DecidableEq

structure Episode where
  resource : Tenant
  caller : Request
  grantRequest : Request
  sink : Request
  position : Position
  signal : Signal
  returned : Expr

inductive Event where
  | read (tenant : Tenant) (request : Request)
  | reply (tenant : Tenant) (request : Request)
  | cancel
  | revoke (epoch : Nat)

inductive Outcome where
  | returned (value : Bool)
  | authorizeDenied
  | readDenied
  | replyDenied

structure Trace where
  events : List Event
  outcome : Outcome

private structure Authority where
  active : Bool
  epoch : Nat

private def initial : Authority := ⟨true, 7⟩

private structure Grant where
  resource : Tenant
  request : Request
  epoch : Nat

private def permits (authority : Authority) (resource : Tenant) (request : Request) : Bool :=
  authority.active && match resource with
    | .cedar => decide (request.tenant = .cedar ∧ request.principal = "casey" ∧ authority.epoch = 7)
    | .birch => decide (request.tenant = .birch ∧ request.principal = "rowan" ∧
        (authority.epoch = 7 ∨ authority.epoch = 8))

private def valid (authority : Authority) (grant : Grant) (request : Request) : Prop :=
  request = grant.request ∧ authority.epoch = grant.epoch ∧
    permits authority grant.resource request = true

private instance (authority : Authority) (grant : Grant) (request : Request) :
    Decidable (valid authority grant request) := by
  unfold valid
  infer_instance

private def tick (episode : Episode) (position : Position) (authority : Authority) :
    Authority × List Event :=
  if episode.position = position then
    match episode.signal with
    | .none => (authority, [])
    | .cancel => ({ authority with active := false }, [.cancel])
    | .revoke => ({ authority with epoch := 8 }, [.revoke 8])
  else
    (authority, [])

def accepted (episode : Episode) : Bool :=
  permit false episode.returned

-- The single grant belongs to the actor running this episode. A reply is
-- reached only with the projection from this episode's committed read.
def evaluate (episode : Episode) (pub secret : Bool) : Trace :=
  if episode.grantRequest = episode.caller ∧
      permits initial episode.resource episode.grantRequest = true then
    let grant : Grant := ⟨episode.resource, episode.grantRequest, initial.epoch⟩
    let (readAuthority, beforeRead) := tick episode .beforeRead initial
    if valid readAuthority grant episode.caller then
      let (replyAuthority, beforeReply) := tick episode .beforeReply readAuthority
      let prior := beforeRead ++ [.read grant.resource episode.caller] ++ beforeReply
      if valid replyAuthority grant episode.sink then
        let (_, afterReply) := tick episode .afterReply replyAuthority
        ⟨prior ++ [.reply grant.resource episode.sink] ++ afterReply,
          .returned (evalExpr episode.returned pub secret)⟩
      else
        ⟨prior, .replyDenied⟩
    else
      ⟨beforeRead, .readDenied⟩
  else
    ⟨[], .authorizeDenied⟩

theorem public_exact_delivery_trace (episode : Episode) (pub leftSecret rightSecret : Bool)
    (admitted : accepted episode = true) :
    evaluate episode pub leftSecret = evaluate episode pub rightSecret := by
  have low : label episode.returned = false := by
    cases observed : label episode.returned with
    | false => rfl
    | true => simp [accepted, permit, join, negate, observed] at admitted
  have sameReturn := low_expression_agreement episode.returned pub leftSecret rightSecret low
  simp only [evaluate, sameReturn]

@[simp] private theorem reply_not_in_tick (episode : Episode) (pos : Position) (authority : Authority)
    (tenant : Tenant) (request : Request) :
    Event.reply tenant request ∉ (tick episode pos authority).2 := by
  unfold tick
  split
  · cases episode.signal <;> simp
  · simp

theorem committed_reply_has_prior_read (episode : Episode) (pub secret : Bool)
    (tenant : Tenant) (recipient : Request)
    (delivered : Event.reply tenant recipient ∈ (evaluate episode pub secret).events) :
    tenant = episode.resource ∧ recipient = episode.caller ∧
      ∃ before between after,
        (evaluate episode pub secret).events =
          before ++ [.read tenant recipient] ++ between ++ [.reply tenant recipient] ++ after := by
  let grant : Grant := ⟨episode.resource, episode.grantRequest, initial.epoch⟩
  let readStep := tick episode .beforeRead initial
  let replyStep := tick episode .beforeReply readStep.1
  let afterStep := tick episode .afterReply replyStep.1
  by_cases issue : episode.grantRequest = episode.caller ∧
      permits initial episode.resource episode.grantRequest = true
  · by_cases atRead : valid readStep.1 grant episode.caller
    · by_cases atReply : valid replyStep.1 grant episode.sink
      · have sameBinding : episode.sink = episode.caller := atReply.1.trans issue.1
        have trace : (evaluate episode pub secret).events =
            readStep.2 ++ [.read episode.resource episode.caller] ++ replyStep.2 ++
              [.reply episode.resource episode.sink] ++ afterStep.2 := by
          rw [evaluate, ite_eq_left issue]
          simp only [readStep, replyStep, afterStep, grant] at atRead atReply ⊢
          rw [ite_eq_left atRead, ite_eq_left atReply]
        rw [trace] at delivered
        have eventMatch : tenant = episode.resource ∧ recipient = episode.sink := by
          simpa [readStep, replyStep, afterStep] using delivered
        obtain ⟨rfl, rfl⟩ := eventMatch
        exact ⟨rfl, sameBinding, readStep.2, replyStep.2, afterStep.2, by rw [trace, sameBinding]⟩
      · simp only [readStep, replyStep, grant] at atRead atReply
        rw [evaluate, ite_eq_left issue] at delivered
        simp [atRead, atReply] at delivered
    · simp only [readStep, grant] at atRead
      rw [evaluate, ite_eq_left issue] at delivered
      simp [atRead] at delivered
  · simp [evaluate, issue] at delivered

private def casey : Request := ⟨"casey", .cedar, "c0"⟩
private def rowan : Request := ⟨"rowan", .birch, "b0"⟩

example : accepted ⟨.cedar, casey, casey, casey, .beforeRead, .none, .publicBit⟩ = true := rfl
example : accepted ⟨.cedar, casey, casey, casey, .beforeRead, .none, .secretBit⟩ = false := rfl

example : evaluate ⟨.cedar, casey, casey, casey, .beforeRead, .none, .publicBit⟩ true false =
    ⟨[.read .cedar casey, .reply .cedar casey], .returned true⟩ := rfl

example : evaluate ⟨.birch, rowan, rowan, rowan, .beforeRead, .none, .publicBit⟩ false true =
    ⟨[.read .birch rowan, .reply .birch rowan], .returned false⟩ := rfl

example : evaluate ⟨.cedar, rowan, rowan, rowan, .beforeRead, .cancel, .publicBit⟩ true false =
    ⟨[], .authorizeDenied⟩ := rfl

-- Authorization requires the grant request to match the authenticated caller.
-- This example presents Rowan's otherwise permitted request on Casey's call.
example : evaluate ⟨.birch, casey, rowan, rowan, .beforeRead, .none, .publicBit⟩ true false =
    ⟨[], .authorizeDenied⟩ := rfl

example : evaluate ⟨.cedar, casey, casey, { casey with nonce := "c1" }, .beforeRead, .none, .publicBit⟩
    true false = ⟨[.read .cedar casey], .replyDenied⟩ := rfl

example : evaluate ⟨.cedar, casey, casey, { casey with tenant := .birch }, .beforeRead, .none, .publicBit⟩
    true false = ⟨[.read .cedar casey], .replyDenied⟩ := rfl

example : evaluate ⟨.birch, rowan, rowan, rowan, .beforeRead, .revoke, .publicBit⟩ true false =
    ⟨[.revoke 8], .readDenied⟩ := rfl

example : evaluate ⟨.birch, rowan, rowan, rowan, .beforeReply, .revoke, .publicBit⟩ true false =
    ⟨[.read .birch rowan, .revoke 8], .replyDenied⟩ := rfl

example : evaluate ⟨.cedar, casey, casey, casey, .beforeReply, .cancel, .publicBit⟩ true false =
    ⟨[.read .cedar casey, .cancel], .replyDenied⟩ := rfl

example : evaluate ⟨.cedar, casey, casey, casey, .afterReply, .cancel, .publicBit⟩ true false =
    ⟨[.read .cedar casey, .reply .cedar casey, .cancel], .returned true⟩ := rfl

example : evaluate ⟨.birch, rowan, rowan, rowan, .afterReply, .revoke, .publicBit⟩ true false =
    ⟨[.read .birch rowan, .reply .birch rowan, .revoke 8], .returned true⟩ := rfl

end Rindr.E01.Reply

#print axioms Rindr.E01.Reply.public_exact_delivery_trace
#print axioms Rindr.E01.Reply.committed_reply_has_prior_read
