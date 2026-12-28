module

public import Mathlib.Tactic.Positivity
public import PhysicsMath.Elasticity.Linear.Basic

/-!
# Stability and the engineering constants

The undeformed body is stable if every strain costs energy. This holds exactly for `mu > 0` and
`3 lam + 2 mu > 0`. A uniaxial stress then stretches the body by `T / E` and contracts it
transversally by `ν` times that. No physical assumption is used; positivity of the energy is a
hypothesis of the theorems.

## Main definitions
- `youngModulus lam mu`, `poissonRatio lam mu`

## Main results
- `hookeEnergy_pos_iff`: `W G > 0` for every `G` with `ε ≠ 0` if and only if `mu > 0` and
  `3 lam + 2 mu > 0`
- `isotropicStress_eq_uniaxial_iff`: the strain under a uniaxial stress
- `neg_one_lt_poissonRatio`, `poissonRatio_lt_half`: `-1 < ν < 1/2`

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §4, §5
-/

@[expose] public section

open PhysicsMath.ContinuumMechanics
open scoped Matrix

namespace PhysicsMath.Elasticity.Linear

variable {lam mu T : ℝ}

/-- **Young's modulus** `E = mu (3 lam + 2 mu) / (lam + mu)`. -/
noncomputable def youngModulus (lam mu : ℝ) : ℝ := mu * (3 * lam + 2 * mu) / (lam + mu)

/-- **Poisson's ratio** `ν = lam / (2 (lam + mu))`. -/
noncomputable def poissonRatio (lam mu : ℝ) : ℝ := lam / (2 * (lam + mu))

/-- The energy split into a change of shape and a change of volume. -/
theorem hookeEnergy_eq_deviator (lam mu : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    hookeEnergy lam mu G
      = mu * (∑ i, ∑ j,
          (strain G - ((strain G).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j ^ 2)
        + (3 * lam + 2 * mu) / 6 * (strain G).trace ^ 2 := by
  have hs : ∀ i j, strain G j i = strain G i j := fun i j => (isSymm_strain G).apply i j
  simp only [hookeEnergy, Matrix.trace_fin_three, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three, Fin.reduceEq,
    ite_true, ite_false, hs 0 1, hs 0 2, hs 1 2]
  ring

theorem hookeEnergy_diagonal (lam mu : ℝ) (d : Fin 3 → ℝ) :
    hookeEnergy lam mu (Matrix.diagonal d)
      = lam / 2 * (d 0 + d 1 + d 2) ^ 2 + mu * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) := by
  have h : strain (Matrix.diagonal d) = Matrix.diagonal d := by
    rw [strain, Matrix.diagonal_transpose]
    module
  rw [hookeEnergy, h, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Matrix.trace_diagonal,
    Fin.sum_univ_three, Fin.sum_univ_three]
  ring

/-- **Stability**: every strain costs energy if and only if the shear modulus `mu` and
`3 lam + 2 mu`, three times the bulk modulus, are positive. -/
theorem hookeEnergy_pos_iff :
    (∀ G, strain G ≠ 0 → 0 < hookeEnergy lam mu G) ↔ 0 < mu ∧ 0 < 3 * lam + 2 * mu := by
  constructor
  · intro h
    have hne : ∀ G : Matrix (Fin 3) (Fin 3) ℝ, strain G 0 0 ≠ 0 → strain G ≠ 0 := by
      intro G h0 h1
      exact h0 (by simp [h1])
    constructor
    · -- a change of shape at constant volume
      have h1 := h (Matrix.diagonal ![1, -1, 0]) (hne _ (by simp [strain]))
      have h2 : hookeEnergy lam mu (Matrix.diagonal ![1, -1, 0]) = 2 * mu := by
        rw [hookeEnergy_diagonal]
        norm_num
        ring
      linarith
    · -- a uniform expansion
      have h1 := h (Matrix.diagonal ![1, 1, 1]) (hne _ (by simp [strain]))
      have h2 : hookeEnergy lam mu (Matrix.diagonal ![1, 1, 1]) = 3 / 2 * (3 * lam + 2 * mu) := by
        rw [hookeEnergy_diagonal]
        norm_num
        ring
      linarith
  · rintro ⟨hmu, hbulk⟩ G hG
    rw [hookeEnergy_eq_deviator]
    by_cases htr : (strain G).trace = 0
    · have hpos : 0 < ∑ i, ∑ j, strain G i j ^ 2 := by
        obtain ⟨i, j, hij⟩ : ∃ i j, strain G i j ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hG (Matrix.ext hc)
        refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => sq_nonneg _)
            ⟨j, Finset.mem_univ _, by positivity⟩⟩
      simpa [htr] using mul_pos hmu hpos
    · refine add_pos_of_nonneg_of_pos (mul_nonneg hmu.le ?_) (mul_pos (by linarith) (by positivity))
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Hooke's law in terms of the strain: `σ = lam (tr ε) 1 + 2 mu ε`. -/
theorem isotropicStress_eq_strain (lam mu : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    isotropicStress lam mu G
      = (lam * (strain G).trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 * mu) • strain G := by
  rw [isotropicStress, trace_strain, strain, smul_smul]
  congr 2
  ring

theorem lam_add_mu_pos (hmu : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) : 0 < lam + mu := by
  linarith

theorem youngModulus_pos (hmu : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) :
    0 < youngModulus lam mu :=
  div_pos (mul_pos hmu hbulk) (lam_add_mu_pos hmu hbulk)

theorem neg_one_lt_poissonRatio (hmu : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) :
    -1 < poissonRatio lam mu := by
  have := lam_add_mu_pos hmu hbulk
  rw [poissonRatio, lt_div_iff₀ (by positivity)]
  linarith

theorem poissonRatio_lt_half (hmu : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu) :
    poissonRatio lam mu < 1 / 2 := by
  have := lam_add_mu_pos hmu hbulk
  rw [poissonRatio, div_lt_iff₀ (by positivity)]
  linarith

/-- **Uniaxial stress**: the stress has the single component `σ₁₁ = T` if and only if the strain is
`ε₁₁ = T / E`, `ε₂₂ = ε₃₃ = -ν T / E` with all other components zero. -/
theorem isotropicStress_eq_uniaxial_iff (hmu : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu)
    (G : Matrix (Fin 3) (Fin 3) ℝ) :
    isotropicStress lam mu G = Matrix.diagonal ![T, 0, 0] ↔
      strain G = Matrix.diagonal ![T / youngModulus lam mu,
        -poissonRatio lam mu * (T / youngModulus lam mu),
        -poissonRatio lam mu * (T / youngModulus lam mu)] := by
  have hlm := lam_add_mu_pos hmu hbulk
  have h1 : lam + mu ≠ 0 := hlm.ne'
  have h2 : mu ≠ 0 := hmu.ne'
  have h3 : 3 * lam + 2 * mu ≠ 0 := hbulk.ne'
  obtain ⟨t, rfl⟩ : ∃ t, T = t * (3 * lam + 2 * mu) := ⟨T / (3 * lam + 2 * mu), by field_simp⟩
  have hE : t * (3 * lam + 2 * mu) / youngModulus lam mu = t * (lam + mu) / mu := by
    rw [youngModulus]
    field_simp
  have hν : -poissonRatio lam mu * (t * (lam + mu) / mu) = -(lam * t) / (2 * mu) := by
    rw [poissonRatio]
    field_simp
  rw [hE, hν, isotropicStress_eq_strain]
  constructor
  · intro h
    have e : ∀ i j, lam * (strain G).trace * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
        + 2 * mu * strain G i j
          = Matrix.diagonal ![t * (3 * lam + 2 * mu), 0, 0] i j := fun i j => by
      simpa using congrFun (congrFun h i) j
    have e00 : lam * (strain G).trace + 2 * mu * strain G 0 0 = t * (3 * lam + 2 * mu) := by
      simpa using e 0 0
    have e11 : lam * (strain G).trace + 2 * mu * strain G 1 1 = 0 := by simpa using e 1 1
    have e22 : lam * (strain G).trace + 2 * mu * strain G 2 2 = 0 := by simpa using e 2 2
    have htr : (strain G).trace = t := by
      have : (strain G).trace = strain G 0 0 + strain G 1 1 + strain G 2 2 :=
        Matrix.trace_fin_three _
      refine mul_right_cancel₀ h3 ?_
      linear_combination e00 + e11 + e22 + (2 * mu) * this
    rw [htr] at e00 e11 e22
    ext i j
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
        rw [eq_div_iff h2]
        linear_combination (1 / 2 : ℝ) * e00
      · simp only [Fin.mk_one, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [eq_div_iff (mul_ne_zero two_ne_zero h2)]
        linear_combination e11
      · simp only [Fin.reduceFinMk, Matrix.diagonal_apply_eq, Matrix.cons_val]
        rw [eq_div_iff (mul_ne_zero two_ne_zero h2)]
        linear_combination e22
    · have := e i j
      rw [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij, mul_zero, zero_add] at this
      rw [Matrix.diagonal_apply_ne _ hij]
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero h2)
  · intro h
    have htr : (strain G).trace = t := by
      rw [h, Matrix.trace_diagonal, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      ring
    rw [htr, h]
    ext i j
    by_cases hij : i = j
    · subst hij
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.add_apply,
          Matrix.diagonal_apply_eq, Matrix.cons_val_zero, smul_eq_mul]
        field_simp
        ring
      · simp only [Fin.mk_one, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.add_apply,
          Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
        field_simp
        ring
      · simp only [Fin.reduceFinMk, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.add_apply,
          Matrix.diagonal_apply_eq, Matrix.cons_val, smul_eq_mul]
        field_simp
        ring
    · simp [hij]

end PhysicsMath.Elasticity.Linear
