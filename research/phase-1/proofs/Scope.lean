import Lowering

namespace Rindr.Phase1.Scope

open Rindr.E01 (evalExpr low_expression_agreement)

theorem verified_lowered_secret_independent (profile : Source.Profile)
    (program : TypedLowering.Program) (artifact : TypedLowering.Artifact)
    (checked : TypedLowering.Checked) (input : Source.HostInput) (pub leftSecret rightSecret : Bool)
    (verified : TypedLowering.verify profile program artifact = .ok checked) :
    TypedLowering.executeLowered profile program artifact input pub leftSecret =
      TypedLowering.executeLowered profile program artifact input pub rightSecret := by
  simp only [TypedLowering.executeLowered, verified]
  cases checked with
  | requestService => rfl
  | append guard =>
    cases guard with
    | none => rfl
    | some guard =>
      cases input with
      | requestService query host => rfl
      | append host =>
        have agreement := low_expression_agreement guard.expression pub leftSecret rightSecret guard.nonsecret
        -- Reduce each entered result to the append call and compare its input fields.
        conv =>
          lhs
          arg 1
          whnf
        conv =>
          rhs
          arg 1
          whnf
        congr 4

theorem admitted_source_secret_independent (profile : Source.Profile)
    (program : TypedLowering.Program) (checked : TypedLowering.Checked) (input : Source.HostInput)
    (pub leftSecret rightSecret : Bool) (admitted : TypedLowering.check profile program = .ok checked) :
    TypedLowering.executeSource profile program input pub leftSecret =
      TypedLowering.executeSource profile program input pub rightSecret := by
  have left := TypedLowering.admitted_lowering_preserves_result profile program checked input pub leftSecret admitted
  have right := TypedLowering.admitted_lowering_preserves_result profile program checked input pub rightSecret admitted
  have verified := TypedLowering.verify_accepts_lowering profile program checked admitted
  rw [← left, ← right]
  exact verified_lowered_secret_independent profile program (TypedLowering.lower checked) checked
    input pub leftSecret rightSecret verified

end Rindr.Phase1.Scope

#print axioms Rindr.Phase1.Scope.verified_lowered_secret_independent
#print axioms Rindr.Phase1.Scope.admitted_source_secret_independent
