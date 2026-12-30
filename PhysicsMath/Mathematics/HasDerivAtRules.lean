module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Two tactics for derivatives of rational functions

Shorthands for the computation of derivatives of explicit rational functions of one variable. No
physical assumption is used.

## Main definitions
- `has_deriv_rules`: proves `HasDerivAt f ?f' x` for `f` built by `+`, `-`, `*`, `/` and powers
  from constants and the variable, and leaves the conditions that denominators do not vanish
- `nonzero_factors`: proves that a product of powers of factors is not zero, from the hypotheses
  on the factors
-/

public section

/-- Apply the rules for derivatives until only the conditions on denominators are left. -/
macro "has_deriv_rules" : tactic => `(tactic| repeat' (first
  | with_reducible apply hasDerivAt_const
  | with_reducible apply hasDerivAt_id'
  | with_reducible apply HasDerivAt.fun_add
  | with_reducible apply HasDerivAt.fun_sub
  | with_reducible apply HasDerivAt.fun_neg
  | with_reducible apply HasDerivAt.fun_pow
  | with_reducible apply HasDerivAt.fun_mul
  | with_reducible apply HasDerivAt.fun_div))

/-- Reduce `x * y ^ n ≠ 0` to the factors and close these with a hypothesis. -/
macro "nonzero_factors" : tactic => `(tactic| ((try dsimp only) <;> repeat' (first
  | assumption
  | with_reducible_and_instances apply mul_ne_zero
  | with_reducible_and_instances apply pow_ne_zero)))
