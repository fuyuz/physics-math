module

public import PhysicsMath.Optics.TransformationOptics.Transformation

/-!
# A plane wave in a uniaxial material

A homogeneous material with `ε = μ = diag(e, k, k)`, the same matrix for both, and a wave that
runs across the first axis with its electric field along it. Its wave number is `q = ω √(ek)`.
With `e = k = 1` this is a wave in empty space.

## Physical assumptions
The macroscopic Maxwell equations as in `Transformation.lean`. The material is an input.

Not covered: other directions and polarizations.

## Main results
- `solvesMaterial_uniaxialWave`

## References
- J. B. Pendry, D. Schurig, D. R. Smith, *Controlling electromagnetic fields*, Science **312**,
  1780 (2006)
-/

@[expose] public section

open Complex Matrix PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics

namespace PhysicsMath.Optics.TransformationOptics

/-- **A plane wave in a uniaxial material** with `ε = μ = diag(e, k, k)`, wave number `q` with
`q² = ω²ek` across the first axis and `E` along it. -/
theorem solvesMaterial_uniaxialWave {e k ω q : ℝ} (hω : ω ≠ 0) (hk : k ≠ 0)
    (hq : q ^ 2 = ω ^ 2 * (e * k)) :
    SolvesMaterial ω (fun _ => diagonal ![e, k, k]) (fun _ => diagonal ![e, k, k]) Set.univ
      (fun y => ![exp (I * q * y 1), 0, 0])
      (fun y => ![0, 0, -(q / (ω * (k : ℂ))) * exp (I * q * y 1)]) := by
  intro x _
  set f : Space → ℂ := fun y => exp (I * q * y 1) with hf
  have hfd : ∀ y : Space, HasFDerivAt f
      (f y • (I * q) • ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)) y := fun y =>
    ((ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)
      ).hasFDerivAt.const_mul (I * q)).cexp
  have hdf : Differentiable ℝ f := fun y => (hfd y).differentiableAt
  have hpd : ∀ (c : ℂ) (j : Fin 3), partialDeriv j (fun y => c * f y) x
      = if j = 1 then c * (I * q) * f x else 0 := by
    intro c j
    rw [partialDeriv, ((hfd x).const_mul c).fderiv]
    split_ifs with h
    · subst h
      simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        Pi.single_eq_same, ofRealCLM_apply, ofReal_one, smul_eq_mul, mul_one]
      ring
    · simp [h]
  set c : ℂ := -(q / (ω * k)) with hc
  set M : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![e, k, k] with hM
  have hm : ∀ v : Fin 3 → ℂ, matVec M v = ![(e : ℂ) * v 0, (k : ℂ) * v 1, (k : ℂ) * v 2] := by
    intro v
    funext i
    fin_cases i <;> simp [hM, matVec, diagonal]
  have hE : (fun y => matVec M ![f y, 0, 0]) = fun y => ![(e : ℂ) * f y, 0, 0] := by
    funext y
    simp [hm]
  have hH : (fun y => matVec M ![0, 0, c * f y]) = fun y => ![0, 0, (k : ℂ) * (c * f y)] := by
    funext y
    simp [hm]
  have vec : ∀ u v w : Space → ℂ, Differentiable ℝ u → Differentiable ℝ v → Differentiable ℝ w →
      DifferentiableAt ℝ (fun y => ![u y, v y, w y]) x := by
    intro u v w hu hv hw
    refine differentiableAt_pi.2 fun i => ?_
    fin_cases i
    exacts [hu x, hv x, hw x]
  have z : Differentiable ℝ (fun _ : Space => (0 : ℂ)) := differentiable_const _
  have hq' : (q : ℂ) ^ 2 = ω ^ 2 * (e * k) := by exact_mod_cast hq
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  have p0 : ∀ j : Fin 3, partialDeriv j (fun _ : Space => (0 : ℂ)) x = 0 := fun j =>
    partialDeriv_const j 0 x
  have p1 : ∀ j : Fin 3, partialDeriv j f x = if j = 1 then (I * q) * f x else 0 := fun j => by
    simpa using hpd 1 j
  have p2 : ∀ j : Fin 3, partialDeriv j (fun y => (k : ℂ) * (c * f y)) x
      = if j = 1 then (k : ℂ) * c * (I * q) * f x else 0 := fun j => by
    simpa only [mul_assoc] using hpd (k * c) j
  have p3 : ∀ j : Fin 3, partialDeriv j (fun y => (e : ℂ) * f y) x
      = if j = 1 then (e : ℂ) * (I * q) * f x else 0 := fun j => hpd e j
  refine ⟨vec _ _ _ hdf z z, vec _ _ _ z z (hdf.const_mul c), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hE]
    exact vec _ _ _ (hdf.const_mul _) z z
  · rw [hH]
    exact vec _ _ _ z z ((hdf.const_mul c).const_mul _)
  · funext i
    have ef : (fun y : Space => exp (I * q * y 1)) = f := rfl
    rw [show matVec M ![0, 0, c * f x] = ![0, 0, (k : ℂ) * (c * f x)] from congrFun hH x]
    fin_cases i <;>
      simp only [fieldCurl, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, ef, p0, p1,
        Pi.smul_apply, smul_eq_mul, Fin.reduceEq, ite_true, ite_false, sub_self, mul_zero,
        zero_sub]
    rw [hc]
    field_simp
  · funext i
    rw [show matVec M ![f x, 0, 0] = ![(e : ℂ) * f x, 0, 0] from congrFun hE x]
    have p4 : ∀ j : Fin 3, partialDeriv j (fun y : Space => c * exp (I * q * y 1)) x
        = if j = 1 then c * (I * q) * f x else 0 := hpd c
    fin_cases i <;>
      simp only [fieldCurl, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, p0, p4,
        Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Fin.reduceEq, ite_true, ite_false, sub_self,
        mul_zero, neg_zero, sub_zero]
    rw [hc]
    field_simp
    linear_combination (-f x) * hq'
  · rw [hE]
    simp [fieldDiv, Fin.sum_univ_three, p0, p3]
  · rw [hH]
    simp [fieldDiv, Fin.sum_univ_three, p0, p2]

end PhysicsMath.Optics.TransformationOptics
