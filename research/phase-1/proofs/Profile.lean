import Core
import Ordered
import Reply

namespace Rindr.FirstCore.Profile

open Rindr.E01

inductive GrantOperand where
  | caller
  | sink

structure Delivery where
  resource : Reply.Tenant
  grantOperand : GrantOperand
  fence : Reply.Position
  returned : Expr

inductive Program where
  | core (body : Stmt)
  | append (episode : Ordered.Episode)
  | delivery (body : Delivery)

structure PublicInputs where
  bit : Bool
  appendHost : Ordered.HostTranscript
  caller : Reply.Request
  sink : Reply.Request
  deliverySignal : Reply.Signal

inductive Observation where
  | core (trace : Rindr.E01.Trace)
  | append (trace : Ordered.Trace)
  | delivery (trace : Reply.Trace)

inductive Result where
  | refused
  | admitted (observation : Observation)

private def resolveDelivery (body : Delivery) (input : PublicInputs) : Reply.Episode :=
  let grantRequest := match body.grantOperand with
    | .caller => input.caller
    | .sink => input.sink
  ⟨body.resource, input.caller, grantRequest, input.sink, body.fence,
    input.deliverySignal, body.returned⟩

def accepted : Program → Bool
  | .core body => Rindr.E01.accepted body false
  | .append episode => Ordered.accepted episode
  | .delivery body => permit false body.returned

private def interpret (program : Program) (input : PublicInputs) (secret : Bool) : Observation :=
  match program with
  | .core body => .core (Rindr.E01.evaluate body input.bit secret)
  | .append episode => .append (Ordered.evaluate episode input.bit secret input.appendHost)
  | .delivery body => .delivery (Reply.evaluate (resolveDelivery body input) input.bit secret)

def execute (program : Program) (input : PublicInputs) (secret : Bool) : Result :=
  if accepted program then .admitted (interpret program input secret) else .refused

theorem refused_before_execution (program : Program) (input : PublicInputs) (secret : Bool)
    (refused : accepted program = false) : execute program input secret = .refused := by
  simp [execute, refused]

theorem equal_public_result (program : Program) (input : PublicInputs) (leftSecret rightSecret : Bool) :
    execute program input leftSecret = execute program input rightSecret := by
  by_cases admitted : accepted program = true
  · simp only [execute, admitted, ite_true]
    apply congrArg Result.admitted
    cases program with
    | core body =>
      exact congrArg Observation.core
        (Rindr.E01.public_exact_trace body input.bit leftSecret rightSecret admitted)
    | append episode =>
      exact congrArg Observation.append
        (Ordered.public_exact_ordered_trace episode input.bit leftSecret rightSecret
          input.appendHost admitted)
    | delivery body =>
      exact congrArg Observation.delivery
        (Reply.public_exact_delivery_trace (resolveDelivery body input) input.bit leftSecret
          rightSecret admitted)
  · simp [execute, admitted]

private def casey : Reply.Request := ⟨"casey", .cedar, "c0"⟩
private def rowan : Reply.Request := ⟨"rowan", .birch, "b0"⟩
private def witnessInput : PublicInputs := ⟨true, ⟨true, false, true, .cancel⟩, casey, casey, .none⟩

example : execute (.core (.seq (.privateEval .secretBit) (.returnValue .publicBit))) witnessInput true =
    .admitted (.core ⟨[], .returned true⟩) := rfl

example : execute (.core (.returnValue .secretBit)) witnessInput true = .refused := rfl

example : execute (.append ⟨true, .publicBit, .publicBit, .publicBit, false⟩) witnessInput false =
    .admitted (.append ⟨[.read false, .append true, .cancel], .returned true⟩) := rfl

example : execute (.append ⟨true, .publicBit, .publicBit, .publicBit, true⟩) witnessInput true =
    .admitted (.append ⟨[.read false, .cancel], .appendDenied⟩) := rfl

example : execute (.append ⟨true, .secretBit, .publicBit, .publicBit, false⟩) witnessInput true =
    .refused := rfl

example : execute (.delivery ⟨.cedar, .caller, .beforeReply, .publicBit⟩) witnessInput false =
    .admitted (.delivery ⟨[.read .cedar casey, .reply .cedar casey], .returned true⟩) := rfl

example : execute (.delivery ⟨.birch, .sink, .beforeReply, .publicBit⟩)
    { witnessInput with sink := rowan } false = .admitted (.delivery ⟨[], .authorizeDenied⟩) := rfl

example : execute (.delivery ⟨.cedar, .caller, .beforeReply, .publicBit⟩)
    { witnessInput with deliverySignal := .revoke } true =
    .admitted (.delivery ⟨[.read .cedar casey, .revoke 8], .replyDenied⟩) := rfl

example : execute (.delivery ⟨.cedar, .caller, .beforeReply, .secretBit⟩) witnessInput true =
    .refused := rfl

end Rindr.FirstCore.Profile

#print axioms Rindr.FirstCore.Profile.refused_before_execution
#print axioms Rindr.FirstCore.Profile.equal_public_result
