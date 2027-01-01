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
  obtain ⟨f, hf⟩ : ∃ f : Space → ℂ, f = fun y => exp (I * q * y 1) := ⟨_, rfl⟩
  have hfd : ∀ y : Space, HasFDerivAt f
      (f y • (I * q) • ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)) y := fun y => by
    subst hf
    exact ((ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)
      ).hasFDerivAt.const_mul (I * q)).cexp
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
  have p1 : ∀ j : Fin 3, partialDeriv j f x = if j = 1 then (I * q) * f x else 0 := fun j => by
    simpa using hpd 1 j
  set c : ℂ := -(q / (ω * k)) with hc
  have hdf : DifferentiableAt ℝ (fun y : Space => exp (I * q * y 1)) x :=
    hf ▸ (hfd x).differentiableAt
  have z : DifferentiableAt ℝ (fun _ : Space => (0 : ℂ)) x := differentiableAt_const _
  have hq' : (q : ℂ) ^ 2 = ω ^ 2 * (e * k) := by exact_mod_cast hq
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  have ef : (fun y : Space => exp (I * q * y 1)) = f := hf.symm
  have p4 : ∀ j : Fin 3, partialDeriv j (fun y : Space => c * exp (I * q * y 1)) x
      = if j = 1 then c * (I * q) * f x else 0 := by
    subst hf
    exact hpd c
  have fx : exp (I * q * x 1) = f x := by rw [hf]
  refine materialAt_diagonal (fun i => ?_) (fun i => ?_) ?_ ?_ ?_ ?_
  · fin_cases i
    exacts [hdf, z, z]
  · fin_cases i
    exacts [z, z, hdf.const_mul c]
  · funext i
    fin_cases i <;> simp only [fieldCurl, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, partialDeriv_const, ef, p1, Pi.smul_apply, smul_eq_mul, Fin.reduceEq,
      ite_true, ite_false, sub_self, mul_zero, zero_sub]
    rw [hc, fx]
    field_simp
  · funext i
    fin_cases i <;> simp only [fieldCurl, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, partialDeriv_const, p4, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      Fin.reduceEq, ite_true, ite_false, sub_self, mul_zero, neg_zero, sub_zero]
    rw [hc, fx]
    field_simp
    linear_combination (-f x) * hq'
  · simp [Fin.sum_univ_three, partialDeriv_const, ef, p1]
  · simp [Fin.sum_univ_three, partialDeriv_const, p4]

end PhysicsMath.Optics.TransformationOptics
