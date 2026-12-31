module

public import PhysicsMath.Mathematics.PolygonLengths
public import PhysicsMath.ParticlePhysics.FlavourMixing.KMMatrix

/-!
# The effective neutrino mass of the double beta decay without neutrinos

If the neutrinos are Majorana particles, the rate of the double beta decay without neutrinos is
proportional to the square of the **effective mass** `|∑ U_ei² m_i|`, with the masses `m_i` of the
three neutrinos and the elements `U_ei` of the mixing matrix that belong to the electron. The
phases of the `U_ei²` are unknown. For given `|U_ei|` and `m_i` the effective mass takes exactly the
values between `max(0, 2 max_i x_i - ∑ x_i)` and `∑ x_i`, `x_i = |U_ei|² m_i`. For the measured
values of the oscillation experiments this gives: **in the inverted order (`ν₃` lightest) it is at
least `0.018 eV`**, whatever the lightest mass and the phases are, while in the normal order it can
vanish. So an experiment that excludes all effective masses from `0.018 eV` on excludes the
inverted order for Majorana neutrinos with these mixing angles and mass differences.

## Physical assumptions
- **Input**: the amplitude of the decay without neutrinos is proportional to `∑ U_ei² m_i` (the
  exchange of light Majorana neutrinos, and nothing else; see `NeutrinoPropagator.lean`).
- **Input, measured values**: `sin²θ₁₂ = 0.307`, `sin²θ₁₃ = 0.022`,
  `Δm² = 2.5·10⁻³ eV²`, `δm² = 7.5·10⁻⁵ eV²`, used only in the statements with numbers.
  Their errors are not taken into account.

## Main definitions
- `effectiveMass u m`

## Main results
- `setOf_effectiveMass_eq`: the values for free phases
- `le_effectiveMass_inverted`: at least `0.018 eV` in the inverted order
- `exists_effectiveMass_eq_zero_normal`: it can vanish in the normal order

## Not covered
The rate itself with its nuclear matrix elements, other mechanisms of the decay, heavy neutrinos,
and the errors of the measured values.

## References
- W. Rodejohann, *Neutrino-less double beta decay and particle physics*, Int. J. Mod. Phys. E
  **20**, 1833 (2011), doi 10.1142/S0218301311020186
-/

@[expose] public section

open Finset PhysicsMath.Mathematics PhysicsMath.ParticlePhysics.FlavourMixing

namespace PhysicsMath.NuclearPhysics

variable {ι : Type*} [Fintype ι]

/-- The **effective mass** `|∑ u_i² m_i|`, with `u_i = U_ei`. -/
noncomputable def effectiveMass (u : ι → ℂ) (m : ι → ℝ) : ℝ := ‖∑ i, u i ^ 2 * m i‖

omit [Fintype ι] in
private theorem norm_term {u : ι → ℂ} {a m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (hu : ∀ i, ‖u i‖ = a i)
    (i : ι) : ‖u i ^ 2 * (m i : ℂ)‖ = a i ^ 2 * m i := by
  rw [norm_mul, norm_pow, hu, Complex.norm_of_nonneg (hm i)]

/-- **The values of the effective mass** for given `|U_ei| = a_i`, masses `m_i ≥ 0` and free
phases. -/
theorem setOf_effectiveMass_eq {a m : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hm : ∀ i, 0 ≤ m i) :
    {t : ℝ | ∃ u : ι → ℂ, (∀ i, ‖u i‖ = a i) ∧ effectiveMass u m = t}
      = {t | 0 ≤ t ∧ (∀ i, 2 * (a i ^ 2 * m i) - ∑ j, a j ^ 2 * m j ≤ t)
          ∧ t ≤ ∑ j, a j ^ 2 * m j} := by
  have hx : ∀ i, 0 ≤ a i ^ 2 * m i := fun i => mul_nonneg (sq_nonneg _) (hm i)
  rw [← setOf_norm_sum_eq hx]
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun i => u i ^ 2 * m i, norm_term hm hu, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun i => a i * Complex.exp (((z i).arg / 2 : ℝ) * Complex.I), fun i => ?_, ?_⟩
    · rw [norm_mul, Complex.norm_of_nonneg (ha i), Complex.norm_exp_ofReal_mul_I, mul_one]
    · refine congrArg _ (sum_congr rfl fun i _ => ?_)
      have h : Complex.exp (((z i).arg / 2 : ℝ) * Complex.I) ^ 2
          = Complex.exp ((z i).arg * Complex.I) := by
        rw [← Complex.exp_natCast_mul]
        congr 1
        push_cast
        ring
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (z i), hz i]
      rw [mul_pow, h]
      push_cast
      ring

/-- **Lower bound**: the effective mass is at least one term `|U_ei|² m_i` minus the other ones. -/
theorem le_effectiveMass {u : ι → ℂ} {a m : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hm : ∀ i, 0 ≤ m i)
    (hu : ∀ i, ‖u i‖ = a i) (i : ι) :
    2 * (a i ^ 2 * m i) - ∑ j, a j ^ 2 * m j ≤ effectiveMass u m := by
  have h : effectiveMass u m ∈ {t : ℝ | ∃ u : ι → ℂ, (∀ i, ‖u i‖ = a i) ∧ effectiveMass u m = t} :=
    ⟨u, hu, rfl⟩
  rw [setOf_effectiveMass_eq ha hm] at h
  exact h.2.1 i

/-! ### The measured values -/

/-- The difference `Δm² = 2.5·10⁻³ eV²` of the squared masses. -/
noncomputable def largeSplitting : ℝ := 2.5e-3

/-- The difference `δm² = 7.5·10⁻⁵ eV²` of the squared masses. -/
noncomputable def smallSplitting : ℝ := 7.5e-5

/-- The masses (in eV) in the **inverted order** with the lightest mass `μ`, that of `ν₃`. -/
noncomputable def invertedMasses (μ : ℝ) : Fin 3 → ℝ :=
  ![√(μ ^ 2 + largeSplitting), √(μ ^ 2 + largeSplitting + smallSplitting), μ]

/-- The masses (in eV) in the **normal order** with the lightest mass `μ`, that of `ν₁`. -/
noncomputable def normalMasses (μ : ℝ) : Fin 3 → ℝ :=
  ![μ, √(μ ^ 2 + smallSplitting), √(μ ^ 2 + largeSplitting)]

/-- The moduli `|U_ei|` for `sin²θ₁₂ = 0.307` and `sin²θ₁₃ = 0.022`. -/
noncomputable def electronMixing : Fin 3 → ℝ :=
  ![√((1 - 0.022) * (1 - 0.307)), √((1 - 0.022) * 0.307), √0.022]

/-- The first row of the mixing matrix has the moduli `electronMixing` for these angles. -/
theorem norm_kmMatrix_zero {θ₁₂ θ₁₃ θ₂₃ δ : ℝ} (hs12 : Real.sin θ₁₂ ^ 2 = 0.307)
    (hs13 : Real.sin θ₁₃ ^ 2 = 0.022) (i : Fin 3) :
    ‖kmMatrix θ₁₂ θ₁₃ θ₂₃ δ 0 i‖ = electronMixing i := by
  have hc12 : Real.cos θ₁₂ ^ 2 = 1 - 0.307 := by rw [Real.cos_sq', hs12]
  have hc13 : Real.cos θ₁₃ ^ 2 = 1 - 0.022 := by rw [Real.cos_sq', hs13]
  have key : ∀ x y : ℝ, ‖(x : ℂ)‖ = √y ↔ x ^ 2 = y ∨ (x = 0 ∧ y < 0) := by
    intro x y
    rw [Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    constructor
    · intro h
      rcases lt_or_ge y 0 with hy | hy
      · rw [Real.sqrt_eq_zero_of_nonpos hy.le, Real.sqrt_eq_zero (sq_nonneg _)] at h
        exact Or.inr ⟨pow_eq_zero_iff two_ne_zero |>.1 h, hy⟩
      · exact Or.inl ((Real.sqrt_inj (sq_nonneg _) hy).1 h)
    · rintro (h | ⟨rfl, hy⟩)
      · rw [h]
      · rw [zero_pow two_ne_zero, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos hy.le]
  fin_cases i
  · have e : kmMatrix θ₁₂ θ₁₃ θ₂₃ δ 0 0 = ((Real.cos θ₁₂ * Real.cos θ₁₃ : ℝ) : ℂ) := by
      simp [kmMatrix, rotation12, rotation13, rotation23, Matrix.mul_apply, Fin.sum_univ_three,
        mul_comm]
    exact e ▸ (key _ _).2 (Or.inl (by rw [mul_pow, hc12, hc13]; ring))
  · have e : kmMatrix θ₁₂ θ₁₃ θ₂₃ δ 0 1 = ((Real.sin θ₁₂ * Real.cos θ₁₃ : ℝ) : ℂ) := by
      simp [kmMatrix, rotation12, rotation13, rotation23, Matrix.mul_apply, Fin.sum_univ_three,
        mul_comm]
    exact e ▸ (key _ _).2 (Or.inl (by rw [mul_pow, hs12, hc13]; ring))
  · have e : ‖kmMatrix θ₁₂ θ₁₃ θ₂₃ δ 0 2‖ = ‖((Real.sin θ₁₃ : ℝ) : ℂ)‖ := by
      have h : kmMatrix θ₁₂ θ₁₃ θ₂₃ δ 0 2
          = (Real.sin θ₁₃ : ℂ) * Complex.exp ((-δ : ℝ) * Complex.I) := by
        simp [kmMatrix, rotation12, rotation13, rotation23, Matrix.mul_apply, Fin.sum_univ_three,
          mul_comm]
      rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact e.trans ((key _ _).2 (Or.inl hs13))

/-- **In the inverted order the effective mass is at least `0.018 eV`**, for every lightest mass
`μ ≥ 0` and all phases. -/
theorem le_effectiveMass_inverted {μ : ℝ} (hμ : 0 ≤ μ) {u : Fin 3 → ℂ}
    (hu : ∀ i, ‖u i‖ = electronMixing i) : 0.018 ≤ effectiveMass u (invertedMasses μ) := by
  have ha : ∀ i, 0 ≤ electronMixing i := by
    intro i
    fin_cases i <;> exact Real.sqrt_nonneg _
  have hm : ∀ i, 0 ≤ invertedMasses μ i := by
    intro i
    fin_cases i
    exacts [Real.sqrt_nonneg _, Real.sqrt_nonneg _, hμ]
  refine le_trans ?_ (le_effectiveMass ha hm hu 0)
  have e0 : electronMixing 0 ^ 2 = 0.677754 := by
    rw [electronMixing, Matrix.cons_val_zero, Real.sq_sqrt (by norm_num)]
    norm_num
  have e1 : electronMixing 1 ^ 2 = 0.300246 := by
    rw [electronMixing, Matrix.cons_val_one, Matrix.cons_val_zero, Real.sq_sqrt (by norm_num)]
    norm_num
  have e2 : electronMixing 2 ^ 2 = 0.022 := Real.sq_sqrt (by norm_num)
  rw [Fin.sum_univ_three, e0, e1, e2]
  have m0 : invertedMasses μ 0 = √(μ ^ 2 + 0.0025) := by
    rw [invertedMasses, Matrix.cons_val_zero, largeSplitting]
  have m1 : invertedMasses μ 1 = √(μ ^ 2 + 0.002575) := by
    rw [invertedMasses, Matrix.cons_val_one, Matrix.cons_val_zero, largeSplitting, smallSplitting]
    congr 1
    ring
  have m2 : invertedMasses μ 2 = μ := rfl
  rw [m0, m1, m2]
  set r := √(μ ^ 2 + 0.0025) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = μ ^ 2 + 0.0025 := Real.sq_sqrt (by positivity)
  have h1 : √(μ ^ 2 + 0.002575) ≤ 1.0149 * r := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, hr2]
    nlinarith [sq_nonneg μ]
  have h2 : 0.018 + 0.022 * μ ≤ 0.373 * r := by
    have h : (0.018 + 0.022 * μ) ^ 2 ≤ (0.373 * r) ^ 2 := by
      rw [mul_pow, hr2]
      nlinarith [sq_nonneg (μ - 0.003)]
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 h
  linarith

/-- **In the normal order the effective mass can vanish**: for `μ = 0.004 eV` there are phases for
which it is zero. -/
theorem exists_effectiveMass_eq_zero_normal :
    ∃ μ : ℝ, 0 ≤ μ ∧ ∃ u : Fin 3 → ℂ, (∀ i, ‖u i‖ = electronMixing i) ∧
      effectiveMass u (normalMasses μ) = 0 := by
  refine ⟨0.004, by norm_num, ?_⟩
  have ha : ∀ i, 0 ≤ electronMixing i := by
    intro i
    fin_cases i <;> exact Real.sqrt_nonneg _
  have hm : ∀ i, 0 ≤ normalMasses 0.004 i := by
    intro i
    fin_cases i
    exacts [by norm_num [normalMasses], Real.sqrt_nonneg _, Real.sqrt_nonneg _]
  have e0 : electronMixing 0 ^ 2 = 0.677754 := by
    rw [electronMixing, Matrix.cons_val_zero, Real.sq_sqrt (by norm_num)]
    norm_num
  have e1 : electronMixing 1 ^ 2 = 0.300246 := by
    rw [electronMixing, Matrix.cons_val_one, Matrix.cons_val_zero, Real.sq_sqrt (by norm_num)]
    norm_num
  have e2 : electronMixing 2 ^ 2 = 0.022 := Real.sq_sqrt (by norm_num)
  have m0 : normalMasses 0.004 0 = 0.004 := rfl
  have m1 : normalMasses 0.004 1 = √0.000091 := by
    rw [normalMasses, Matrix.cons_val_one, Matrix.cons_val_zero, smallSplitting]
    congr 1
    norm_num
  have m2 : normalMasses 0.004 2 = √0.002516 := by
    change √((0.004 : ℝ) ^ 2 + largeSplitting) = _
    rw [largeSplitting]
    congr 1
    norm_num
  have l1 : (0.0095 : ℝ) ≤ √0.000091 := Real.le_sqrt_of_sq_le (by norm_num)
  have u1 : √(0.000091 : ℝ) ≤ 0.0096 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have l2 : (0.05 : ℝ) ≤ √0.002516 := Real.le_sqrt_of_sq_le (by norm_num)
  have u2 : √(0.002516 : ℝ) ≤ 0.0502 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have h : (0 : ℝ) ∈ {t : ℝ | ∃ u : Fin 3 → ℂ, (∀ i, ‖u i‖ = electronMixing i)
      ∧ effectiveMass u (normalMasses 0.004) = t} := by
    rw [setOf_effectiveMass_eq ha hm]
    refine ⟨le_rfl, fun i => ?_, sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hm i)⟩
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2, m0, m1, m2]
      <;> linarith
  exact h

end PhysicsMath.NuclearPhysics
