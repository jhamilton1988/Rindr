import Init

namespace Rindr.E01

inductive Expr where
  | literal (bit : Bool)
  | publicBit
  | secretBit
  | neg (operand : Expr)
  | conj (left right : Expr)
  | same (left right : Expr)

inductive Kind where
  | faultA
  | faultB

inductive Stmt where
  | skip
  | privateEval (expr : Expr)
  | emit (expr : Expr)
  | returnValue (expr : Expr)
  | raiseFault (kind : Kind) (payload : Expr)
  | checked (condition : Expr) (kind : Kind)
  | seq (front tail : Stmt)
  | branch (condition : Expr) (yes no : Stmt)

inductive Outcome where
  | normal
  | returned (value : Bool)
  | fault (kind : Kind) (payload : Bool)

structure Trace where
  events : List Bool
  outcome : Outcome

def quiet : Trace := ⟨[], .normal⟩

def both : Bool → Bool → Bool
  | false, _ => false
  | true, bit => bit

def join : Bool → Bool → Bool
  | false, bit => bit
  | true, _ => true

def negate : Bool → Bool
  | false => true
  | true => false

def label : Expr → Bool
  | .literal _ => false
  | .publicBit => false
  | .secretBit => true
  | .neg operand => label operand
  | .conj left right => join (label left) (label right)
  | .same left right => join (label left) (label right)

def evalExpr : Expr → Bool → Bool → Bool
  | .literal bit, _, _ => bit
  | .publicBit, pub, _ => pub
  | .secretBit, _, secret => secret
  | .neg operand, pub, secret => negate (evalExpr operand pub secret)
  | .conj left right, pub, secret =>
    both (evalExpr left pub secret) (evalExpr right pub secret)
  | .same left right, pub, secret =>
    evalExpr left pub secret == evalExpr right pub secret

def permit (pc : Bool) (expr : Expr) : Bool :=
  negate (join pc (label expr))

def accepted : Stmt → Bool → Bool
  | .skip, _ => true
  | .privateEval _, _ => true
  | .emit expr, pc => permit pc expr
  | .returnValue expr, pc => permit pc expr
  | .raiseFault _ payload, pc => permit pc payload
  | .checked condition _, pc => permit pc condition
  | .seq front tail, pc => both (accepted front pc) (accepted tail pc)
  | .branch condition yes no, pc =>
    let branchPc := join pc (label condition)
    both (accepted yes branchPc) (accepted no branchPc)

def continueWith (front : Trace) (suffix : Unit → Trace) : Trace :=
  match front.outcome with
  | .normal =>
    let following := suffix ()
    ⟨front.events ++ following.events, following.outcome⟩
  | .returned _ => front
  | .fault _ _ => front

def evaluate : Stmt → Bool → Bool → Trace
  | .skip, _, _ => quiet
  | .privateEval expr, pub, secret =>
    let _value := evalExpr expr pub secret
    quiet
  | .emit expr, pub, secret => ⟨[evalExpr expr pub secret], .normal⟩
  | .returnValue expr, pub, secret => ⟨[], .returned (evalExpr expr pub secret)⟩
  | .raiseFault kind payload, pub, secret => ⟨[], .fault kind (evalExpr payload pub secret)⟩
  | .checked condition kind, pub, secret =>
    match evalExpr condition pub secret with
    | false => ⟨[], .fault kind false⟩
    | true => quiet
  | .seq front tail, pub, secret =>
    continueWith (evaluate front pub secret) (fun _ => evaluate tail pub secret)
  | .branch condition yes no, pub, secret =>
    match evalExpr condition pub secret with
    | false => evaluate no pub secret
    | true => evaluate yes pub secret

private theorem join_low {a b : Bool} (low : join a b = false) :
    a = false ∧ b = false := by
  cases a with
  | false => exact ⟨rfl, low⟩
  | true =>
    change true = false at low
    cases low

private theorem both_true {a b : Bool} (allowed : both a b = true) :
    a = true ∧ b = true := by
  cases a with
  | false =>
    change false = true at allowed
    cases allowed
  | true => exact ⟨rfl, allowed⟩

private theorem negate_true {bit : Bool} (allowed : negate bit = true) : bit = false := by
  cases bit with
  | false => rfl
  | true =>
    change false = true at allowed
    cases allowed

private theorem permit_low {expr : Expr} (allowed : permit false expr = true) :
    label expr = false :=
  negate_true allowed

theorem low_expression_agreement (expr : Expr) :
    ∀ pub leftSecret rightSecret : Bool, label expr = false →
      evalExpr expr pub leftSecret = evalExpr expr pub rightSecret := by
  induction expr with
  | literal bit => intros; rfl
  | publicBit => intros; rfl
  | secretBit =>
    intro pub leftSecret rightSecret low
    change true = false at low
    cases low
  | neg operand ih =>
    intro pub leftSecret rightSecret low
    have agreement := ih pub leftSecret rightSecret low
    simp only [evalExpr, agreement]
  | conj left right ihLeft ihRight =>
    intro pub leftSecret rightSecret low
    have labels : label left = false ∧ label right = false := join_low low
    simp only [evalExpr, ihLeft pub leftSecret rightSecret labels.1, ihRight pub leftSecret rightSecret labels.2]
  | same left right ihLeft ihRight =>
    intro pub leftSecret rightSecret low
    have labels : label left = false ∧ label right = false := join_low low
    simp only [evalExpr, ihLeft pub leftSecret rightSecret labels.1, ihRight pub leftSecret rightSecret labels.2]

private theorem branch_quiet (condition : Expr) (yes no : Stmt) (pub secret : Bool)
    (yesQuiet : evaluate yes pub secret = quiet) (noQuiet : evaluate no pub secret = quiet) :
    evaluate (.branch condition yes no) pub secret = quiet := by
  cases bit : evalExpr condition pub secret with
  | false => simpa only [evaluate, bit] using noQuiet
  | true => simpa only [evaluate, bit] using yesQuiet

theorem high_control_quiet_normal (stmt : Stmt) :
    ∀ pub secret : Bool, accepted stmt true = true → evaluate stmt pub secret = quiet := by
  induction stmt with
  | skip => intros; rfl
  | privateEval expr => intros; rfl
  | emit expr =>
    intro pub secret allowed
    change false = true at allowed
    cases allowed
  | returnValue expr =>
    intro pub secret allowed
    change false = true at allowed
    cases allowed
  | raiseFault kind payload =>
    intro pub secret allowed
    change false = true at allowed
    cases allowed
  | checked condition kind =>
    intro pub secret allowed
    change false = true at allowed
    cases allowed
  | seq left right ihFirst ihSecond =>
    intro pub secret allowed
    have parts : accepted left true = true ∧ accepted right true = true := both_true allowed
    have firstQuiet := ihFirst pub secret parts.1
    have secondQuiet := ihSecond pub secret parts.2
    calc
      evaluate (.seq left right) pub secret
        = continueWith quiet (fun _ => quiet) := by simp only [evaluate, firstQuiet, secondQuiet]
      _ = quiet := rfl
  | branch condition yes no ihYes ihNo =>
    intro pub secret allowed
    have parts : accepted yes true = true ∧ accepted no true = true := both_true allowed
    exact branch_quiet condition yes no pub secret (ihYes pub secret parts.1) (ihNo pub secret parts.2)

theorem public_exact_trace (stmt : Stmt) :
    ∀ pub leftSecret rightSecret : Bool, accepted stmt false = true →
      evaluate stmt pub leftSecret = evaluate stmt pub rightSecret := by
  induction stmt with
  | skip => intros; rfl
  | privateEval expr => intros; rfl
  | emit expr =>
    intro pub leftSecret rightSecret allowed
    have agreement := low_expression_agreement expr pub leftSecret rightSecret (permit_low (expr := expr) allowed)
    simp only [evaluate, agreement]
  | returnValue expr =>
    intro pub leftSecret rightSecret allowed
    have agreement := low_expression_agreement expr pub leftSecret rightSecret (permit_low (expr := expr) allowed)
    simp only [evaluate, agreement]
  | raiseFault kind payload =>
    intro pub leftSecret rightSecret allowed
    have agreement := low_expression_agreement payload pub leftSecret rightSecret (permit_low (expr := payload) allowed)
    simp only [evaluate, agreement]
  | checked condition kind =>
    intro pub leftSecret rightSecret allowed
    have agreement :=
      low_expression_agreement condition pub leftSecret rightSecret (permit_low (expr := condition) allowed)
    simp only [evaluate, agreement]
  | seq left right ihLeft ihRight =>
    intro pub leftSecret rightSecret allowed
    have parts : accepted left false = true ∧ accepted right false = true := both_true allowed
    have leftAgreement := ihLeft pub leftSecret rightSecret parts.1
    have rightAgreement := ihRight pub leftSecret rightSecret parts.2
    simp only [evaluate, leftAgreement, rightAgreement]
  | branch condition yes no ihYes ihNo =>
    intro pub leftSecret rightSecret allowed
    cases branchLabel : label condition with
    | false =>
      have branches : both (accepted yes false) (accepted no false) = true := by
        simpa only [accepted, join, branchLabel] using allowed
      have parts := both_true branches
      have agreement := low_expression_agreement condition pub leftSecret rightSecret branchLabel
      cases chosen : evalExpr condition pub leftSecret with
      | false =>
        have other : evalExpr condition pub rightSecret = false := by
          simpa only [chosen] using agreement.symm
        simpa only [evaluate, chosen, other] using (ihNo pub leftSecret rightSecret parts.2)
      | true =>
        have other : evalExpr condition pub rightSecret = true := by
          simpa only [chosen] using agreement.symm
        simpa only [evaluate, chosen, other] using (ihYes pub leftSecret rightSecret parts.1)
    | true =>
      have branches : both (accepted yes true) (accepted no true) = true := by
        simpa only [accepted, join, branchLabel] using allowed
      have parts := both_true branches
      have firstQuiet := branch_quiet condition yes no pub leftSecret
        (high_control_quiet_normal yes pub leftSecret parts.1) (high_control_quiet_normal no pub leftSecret parts.2)
      have secondQuiet := branch_quiet condition yes no pub rightSecret
        (high_control_quiet_normal yes pub rightSecret parts.1) (high_control_quiet_normal no pub rightSecret parts.2)
      exact firstQuiet.trans secondQuiet.symm

end Rindr.E01

#print axioms Rindr.E01.public_exact_trace
