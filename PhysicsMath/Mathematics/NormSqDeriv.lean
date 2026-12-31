module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# The derivative of the squared modulus of a complex function
-/

@[expose] public section

open Complex Filter
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

/-- The derivative of `|f|²` is `2 Re (f̄ f')`. -/
theorem hasDerivAt_normSq_comp {f : ℝ → ℂ} {f' : ℂ} {z : ℝ} (hf : HasDerivAt f f' z) :
    HasDerivAt (fun z => normSq (f z)) (2 * (conj (f z) * f').re) z := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt z hf
  have him := imCLM.hasFDerivAt.comp_hasDerivAt z hf
  have h := (hre.mul hre).add (him.mul him)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => by
    simp [normSq_apply])).congr_deriv ?_
  simp only [reCLM_apply, imCLM_apply, Function.comp_apply, mul_re, conj_re, conj_im]
  ring

end PhysicsMath.Mathematics
