import Core

namespace Rindr.E01.Ordered

inductive Signal where
  | none
  | cancel
  | revoke

structure HostTranscript where
  readAllowed : Bool
  readValue : Bool
  appendAllowed : Bool
  signal : Signal

structure Episode where
  readFirst : Bool
  guard : Expr
  appendValue : Expr
  returned : Expr
  tickBefore : Bool

inductive Event where
  | read (value : Bool)
  | append (value : Bool)
  | cancel
  | revoke (epoch : Nat)

inductive Outcome where
  | returned (value : Bool)
  | guardFault
  | readDenied
  | appendDenied

structure Trace where
  events : List Event
  outcome : Outcome

-- This episode starts at public control. The quiet total identity helper has
-- no event or exit of its own, so the episode starts after that helper.
def accepted (episode : Episode) : Bool :=
  permit false episode.guard && permit false episode.appendValue && permit false episode.returned

private def signalEvents : Signal → List Event
  | .none => []
  | .cancel => [.cancel]
  | .revoke => [.revoke 8]

-- This episode acquires a single append grant before the tick. A signal before
-- use invalidates that grant. A signal after the append preserves the commit.
private def appendAtTick (tickBefore : Bool) (signal : Signal) (value result : Bool) : Trace :=
  if tickBefore then
    match signal with
    | .none => ⟨[.append value], .returned result⟩
    | .cancel | .revoke => ⟨signalEvents signal, .appendDenied⟩
  else
    ⟨.append value :: signalEvents signal, .returned result⟩

def evaluate (episode : Episode) (pub secret : Bool) (host : HostTranscript) : Trace :=
  if episode.readFirst && !host.readAllowed then
    ⟨[], .readDenied⟩
  else
    let readEvents := if episode.readFirst then [Event.read host.readValue] else []
    let following :=
      if !host.appendAllowed then
        ⟨[], .appendDenied⟩
      else if evalExpr episode.guard pub secret then
        appendAtTick episode.tickBefore host.signal (evalExpr episode.appendValue pub secret)
          (evalExpr episode.returned pub secret)
      else
        ⟨[], .guardFault⟩
    ⟨readEvents ++ following.events, following.outcome⟩

private theorem permit_low {expr : Expr} (allowed : permit false expr = true) :
    label expr = false := by
  cases secrecy : label expr with
  | false => rfl
  | true => simp [permit, join, negate, secrecy] at allowed

theorem public_exact_ordered_trace (episode : Episode) (pub leftSecret rightSecret : Bool)
    (host : HostTranscript) (admitted : accepted episode = true) :
    evaluate episode pub leftSecret host = evaluate episode pub rightSecret host := by
  simp only [accepted, Bool.and_eq_true] at admitted
  have sameGuard := low_expression_agreement episode.guard pub leftSecret rightSecret
    (permit_low admitted.1.1)
  have sameValue := low_expression_agreement episode.appendValue pub leftSecret rightSecret
    (permit_low admitted.1.2)
  have sameReturn := low_expression_agreement episode.returned pub leftSecret rightSecret
    (permit_low admitted.2)
  simp only [evaluate, sameGuard, sameValue, sameReturn]

private def sample (readFirst : Bool) (guard : Expr) (tickBefore : Bool) : Episode :=
  ⟨readFirst, guard, .publicBit, .neg .publicBit, tickBefore⟩

example : accepted (sample true .publicBit true) = true := rfl
example : accepted (sample true .secretBit true) = false := rfl

example : evaluate (sample true (.literal true) true) true false ⟨false, true, true, .cancel⟩ =
    ⟨[], .readDenied⟩ := rfl

example : evaluate (sample true (.literal false) true) true false ⟨true, false, false, .cancel⟩ =
    ⟨[.read false], .appendDenied⟩ := rfl

example : evaluate (sample true (.literal false) true) true false ⟨true, true, true, .cancel⟩ =
    ⟨[.read true], .guardFault⟩ := rfl

example : evaluate (sample true (.literal true) true) true false ⟨true, false, true, .cancel⟩ =
    ⟨[.read false, .cancel], .appendDenied⟩ := rfl

example : evaluate (sample true (.literal true) true) true false ⟨true, true, true, .revoke⟩ =
    ⟨[.read true, .revoke 8], .appendDenied⟩ := rfl

example : evaluate (sample false (.literal true) false) true false ⟨false, true, true, .cancel⟩ =
    ⟨[.append true, .cancel], .returned false⟩ := rfl

example : evaluate (sample true (.literal true) false) true false ⟨true, true, true, .revoke⟩ =
    ⟨[.read true, .append true, .revoke 8], .returned false⟩ := rfl

example : evaluate (sample true (.literal true) true) false true ⟨true, true, true, .none⟩ =
    ⟨[.read true, .append false], .returned true⟩ := rfl

end Rindr.E01.Ordered

#print axioms Rindr.E01.Ordered.public_exact_ordered_trace
