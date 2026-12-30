module

public import PhysicsMath.Mathematics.MatrixGaussianEnergy
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Order.Field

/-!
# London's model of the force between two atoms

Two atoms at the distance `R` are modelled by two isotropic oscillators (mass `m`, frequency `ω`,
charge `e`) with the interaction of their dipole moments. The ground state energy of this system
is exactly `ħω [√(1+q) + √(1-q) + √(1+2q)/2 + √(1-2q)/2]` with `q = e²/(m ω² R³) < 1/2`. It is
below the value `3ħω` of the separate atoms, and for large `R` the difference is
`-(3/4) ħω q² = -C₆/R⁶` with `C₆ = (3/4) ħω α²`, `α = e²/(mω²)`.

## Physical assumptions
The two oscillators, their dipole interaction `(e²/R³)(x₁x₂ + y₁y₂ - 2 z₁z₂)` (Gaussian units) and
the nuclei at rest are inputs that describe a system; no postulate is added. The Hamiltonian
`-(ħ²/2m)Δ + V` acts on wave functions of the six coordinates. The energy is taken in the form
`∫ (ħ²/2m)|∇ψ|² + V ψ²` for real `ψ` of finite energy.

## Main definitions
- `londonPotential`, `londonEnergy`, `londonGroundEnergy`

## Main results
- `londonGroundEnergy_le`: **every state has at least this energy**
- `exists_londonEnergy_eq`: **a Gaussian has exactly this energy**
- `londonShift_neg`, `londonShift_le`: **the atoms attract**, `ΔE ≤ -(3/4) ħω q²`
- `tendsto_londonShift_div_sq`: `ΔE/q² → -(3/4) ħω`, the law `-C₆/R⁶`

## Not covered
Real atoms (see `HydrogenDispersion.lean`), retardation (Casimir and Polder), distances where the
atoms overlap.

## References
- F. London, *Zur Theorie und Systematik der Molekularkräfte*, Z. Phys. **63**, 245 (1930)
- R. Eisenschitz, F. London, *Über das Verhältnis der van der Waalsschen Kräfte zu den
  homöopolaren Bindungskräften*, Z. Phys. **60**, 491 (1930)
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §89
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace PhysicsMath.AtomicPhysics.Molecules

open Mathematics

/-- The six coordinates `(x₁, y₁, z₁, x₂, y₂, z₂)` of the two electrons relative to their
nuclei. -/
abbrev TwoDipoles := EuclideanSpace ℝ (Fin 6)

/-- The potential: two oscillators and the interaction of their dipole moments. -/
noncomputable def londonPotential (m ω e R : ℝ) (x : TwoDipoles) : ℝ :=
  m * ω ^ 2 / 2 * ∑ j, x j ^ 2
    + e ^ 2 / R ^ 3 * (x 0 * x 3 + x 1 * x 4 - 2 * (x 2 * x 5))

/-- The **energy** `∫ (ħ²/2m)|∇ψ|² + V ψ²`. -/
noncomputable def londonEnergy (ħ m ω e R : ℝ) (ψ : TwoDipoles → ℝ) : ℝ :=
  (∫ x, ħ ^ 2 / (2 * m) * ∑ j, coordDeriv ψ j x ^ 2)
    + ∫ x, londonPotential m ω e R x * ψ x ^ 2

/-- The ground state energy `ħω [√(1+q) + √(1-q) + √(1+2q)/2 + √(1-2q)/2]`. -/
noncomputable def londonGroundEnergy (ħ ω q : ℝ) : ℝ :=
  ħ * ω * (√(1 + q) + √(1 - q) + √(1 + 2 * q) / 2 + √(1 - 2 * q) / 2)

/-- The square root `Ω` of the matrix of the potential: `(m/2)|Ωx|² = V(x)`. -/
private noncomputable def londonMatrix (ω a b c d : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![ω / 2 * (a + b), 0, 0, ω / 2 * (a - b), 0, 0;
    0, ω / 2 * (a + b), 0, 0, ω / 2 * (a - b), 0;
    0, 0, ω / 2 * (c + d), 0, 0, ω / 2 * (d - c);
    ω / 2 * (a - b), 0, 0, ω / 2 * (a + b), 0, 0;
    0, ω / 2 * (a - b), 0, 0, ω / 2 * (a + b), 0;
    0, 0, ω / 2 * (d - c), 0, 0, ω / 2 * (c + d)]

private theorem isSymm_londonMatrix (ω a b c d : ℝ) : (londonMatrix ω a b c d).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> rfl

private theorem linForm_londonMatrix (ω a b c d : ℝ) (x : TwoDipoles) :
    (fun j => linForm (londonMatrix ω a b c d) j x)
      = ![ω / 2 * ((a + b) * x 0 + (a - b) * x 3), ω / 2 * ((a + b) * x 1 + (a - b) * x 4),
        ω / 2 * ((c + d) * x 2 + (d - c) * x 5), ω / 2 * ((a - b) * x 0 + (a + b) * x 3),
        ω / 2 * ((a - b) * x 1 + (a + b) * x 4), ω / 2 * ((d - c) * x 2 + (c + d) * x 5)] := by
  funext j
  fin_cases j <;> simp [linForm, londonMatrix, Fin.sum_univ_six] <;> ring

private theorem trace_londonMatrix (ω a b c d : ℝ) :
    (londonMatrix ω a b c d).trace = ω * (2 * a + 2 * b + c + d) := by
  simp [Matrix.trace, londonMatrix, Fin.sum_univ_six]
  ring

private theorem coercive_londonMatrix {ω a b c d μ : ℝ} (hω : 0 ≤ ω) (ha : μ ≤ a) (hb : μ ≤ b)
    (hc : μ ≤ c) (hd : μ ≤ d) (x : TwoDipoles) :
    ω * μ * ‖x‖ ^ 2 ≤ ∑ j, x j * linForm (londonMatrix ω a b c d) j x := by
  have h := linForm_londonMatrix ω a b c d x
  have e : ∑ j, x j * linForm (londonMatrix ω a b c d) j x
      = ω / 2 * (a * (x 0 + x 3) ^ 2 + b * (x 0 - x 3) ^ 2 + a * (x 1 + x 4) ^ 2
        + b * (x 1 - x 4) ^ 2 + d * (x 2 + x 5) ^ 2 + c * (x 2 - x 5) ^ 2) := by
    simp only [congrFun h, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_six]
  have hle : ∀ t s : ℝ, μ ≤ t → μ * s ^ 2 ≤ t * s ^ 2 := fun t s ht =>
    mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  have key : μ * (2 * ‖x‖ ^ 2) ≤ a * (x 0 + x 3) ^ 2 + b * (x 0 - x 3) ^ 2
      + a * (x 1 + x 4) ^ 2 + b * (x 1 - x 4) ^ 2 + d * (x 2 + x 5) ^ 2
      + c * (x 2 - x 5) ^ 2 := by
    rw [hn]
    linear_combination hle a (x 0 + x 3) ha + hle b (x 0 - x 3) hb + hle a (x 1 + x 4) ha
      + hle b (x 1 - x 4) hb + hle d (x 2 + x 5) hd + hle c (x 2 - x 5) hc
  rw [e]
  have := mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ ω / 2 by positivity)
  linear_combination this

section

variable {ħ m ω e R : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
  (hq : |e ^ 2 / (m * ω ^ 2 * R ^ 3)| < 1 / 2)

/-- The matrix of the problem with coupling `q`. -/
private noncomputable abbrev coupledMatrix (ω q : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  londonMatrix ω √(1 + q) √(1 - q) √(1 + 2 * q) √(1 - 2 * q)

include hm hω hq in
private theorem potential_eq (x : TwoDipoles) :
    m / 2 * ∑ j, linForm (coupledMatrix ω (e ^ 2 / (m * ω ^ 2 * R ^ 3))) j x ^ 2
      = londonPotential m ω e R x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hq
  have he : e ^ 2 / R ^ 3 = m * ω ^ 2 * (e ^ 2 / (m * ω ^ 2 * R ^ 3)) := by
    have := hm.ne'
    have := hω.ne'
    field_simp
  rw [londonPotential, he]
  set q := e ^ 2 / (m * ω ^ 2 * R ^ 3)
  have ha := Real.sq_sqrt (show 0 ≤ 1 + q by linarith)
  have hb := Real.sq_sqrt (show 0 ≤ 1 - q by linarith)
  have hc := Real.sq_sqrt (show 0 ≤ 1 + 2 * q by linarith)
  have hd := Real.sq_sqrt (show 0 ≤ 1 - 2 * q by linarith)
  simp only [congrFun (linForm_londonMatrix ω _ _ _ _ x), Fin.sum_univ_six, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (m * ω ^ 2 / 4 * ((x 0 + x 3) ^ 2 + (x 1 + x 4) ^ 2)) * ha
    + (m * ω ^ 2 / 4 * ((x 0 - x 3) ^ 2 + (x 1 - x 4) ^ 2)) * hb
    + (m * ω ^ 2 / 4 * (x 2 - x 5) ^ 2) * hc + (m * ω ^ 2 / 4 * (x 2 + x 5) ^ 2) * hd

include hħ hm hω hq in
/-- The energy is `(ħ²/2m) ∫ Σ (∂ψ + (m/ħ)(Ωx)ψ)² + E₀ ∫ ψ²`. -/
private theorem londonEnergy_eq {ψ : TwoDipoles → ℝ} (h : IsFiniteEnergy ψ) :
    londonEnergy ħ m ω e R ψ
      = ħ ^ 2 / (2 * m) * (∫ x, ∑ j, (coordDeriv ψ j x
          + m / ħ * (linForm (coupledMatrix ω (e ^ 2 / (m * ω ^ 2 * R ^ 3))) j x * ψ x)) ^ 2)
        + londonGroundEnergy ħ ω (e ^ 2 / (m * ω ^ 2 * R ^ 3)) * ∫ x, ψ x ^ 2 := by
  set Ω := coupledMatrix ω (e ^ 2 / (m * ω ^ 2 * R ^ 3)) with hΩ
  have hpot : ∫ x, londonPotential m ω e R x * ψ x ^ 2
      = m / 2 * ∫ x, ∑ j, (linForm Ω j x * ψ x) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [← potential_eq hm hω hq x, mul_pow, ← Finset.sum_mul, ← hΩ]
    ring
  have htr : ħ / 2 * Ω.trace = londonGroundEnergy ħ ω (e ^ 2 / (m * ω ^ 2 * R ^ 3)) := by
    rw [hΩ, coupledMatrix, trace_londonMatrix, londonGroundEnergy]
    ring
  rw [londonEnergy, integral_sum_sq_eq h, hpot, integral_const_mul, ← htr]
  have := hħ.ne'
  have := hm.ne'
  field_simp
  ring

include hħ hm hω hq in
/-- **Every state has at least the energy `ħω [√(1+q) + √(1-q) + √(1+2q)/2 + √(1-2q)/2]`.** -/
theorem londonGroundEnergy_le {ψ : TwoDipoles → ℝ} (h : IsFiniteEnergy ψ) :
    londonGroundEnergy ħ ω (e ^ 2 / (m * ω ^ 2 * R ^ 3)) * ∫ x, ψ x ^ 2
      ≤ londonEnergy ħ m ω e R ψ := by
  rw [londonEnergy_eq hħ hm hω hq h]
  refine le_add_of_nonneg_left (mul_nonneg (by positivity) ?_)
  exact integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _

include hħ hm hω hq in
/-- **The bound is attained**: there is a state (a Gaussian) with exactly this energy. -/
theorem exists_londonEnergy_eq :
    ∃ ψ : TwoDipoles → ℝ, IsFiniteEnergy ψ ∧ 0 < ∫ x, ψ x ^ 2 ∧
      londonEnergy ħ m ω e R ψ
        = londonGroundEnergy ħ ω (e ^ 2 / (m * ω ^ 2 * R ^ 3)) * ∫ x, ψ x ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hq
  set q := e ^ 2 / (m * ω ^ 2 * R ^ 3) with hqdef
  set μ : ℝ := min (min √(1 + q) √(1 - q)) (min √(1 + 2 * q) √(1 - 2 * q)) with hμ
  have hμ0 : 0 < μ := by
    refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> exact Real.sqrt_pos.2 (by linarith)
  set Ω := coupledMatrix ω q with hΩ
  have hsym : Ω.IsSymm := isSymm_londonMatrix _ _ _ _ _
  have hκ : 0 < m / ħ := div_pos hm hħ
  have hg : IsFiniteEnergy (matrixGaussian (m / ħ) Ω) :=
    isFiniteEnergy_matrixGaussian hκ (mul_pos hω hμ0) hsym fun x =>
      coercive_londonMatrix hω.le ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_left _ _).trans (min_le_right _ _))
        ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_right _ _)) x
  refine ⟨_, hg, ?_, ?_⟩
  · refine (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hg.memLp.integrable_sq).2 ?_
    have : Function.support (fun x => matrixGaussian (m / ħ) Ω x ^ 2) = Set.univ :=
      Set.eq_univ_of_forall fun x => pow_ne_zero _ (Real.exp_pos _).ne'
    rw [this]
    exact Measure.measure_univ_pos.2 (NeZero.ne _)
  · rw [londonEnergy_eq hħ hm hω hq hg]
    have h0 : ∀ x, ∑ j, (coordDeriv (matrixGaussian (m / ħ) Ω) j x
        + m / ħ * (linForm Ω j x * matrixGaussian (m / ħ) Ω x)) ^ 2 = 0 := fun x =>
      Finset.sum_eq_zero fun j _ => by
        rw [coordDeriv_matrixGaussian _ hsym, neg_mul, neg_add_cancel, zero_pow two_ne_zero]
    simp only [← hqdef, ← hΩ, h0, integral_zero, mul_zero, zero_add]

end

/-! ### The force between the atoms -/

/-- `√(1+t) + √(1-t) ≤ 2 - t²/4`. -/
private theorem sqrt_add_sqrt_le {t : ℝ} (ht : |t| ≤ 1) :
    √(1 + t) + √(1 - t) ≤ 2 - t ^ 2 / 4 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  have ha := Real.sq_sqrt (show 0 ≤ 1 + t by linarith)
  have hb := Real.sq_sqrt (show 0 ≤ 1 - t by linarith)
  have hab : √(1 + t) * √(1 - t) ≤ 1 - t ^ 2 / 2 := by
    rw [← Real.sqrt_mul (by linarith), Real.sqrt_le_left (by nlinarith)]
    nlinarith [sq_nonneg (t ^ 2)]
  have h0 : 0 ≤ 2 - t ^ 2 / 4 := by nlinarith
  refine (sq_le_sq₀ (by positivity) h0).1 ?_
  nlinarith [sq_nonneg (t ^ 2)]

/-- **The shift of the energy is at most `-(3/4) ħω q²`.** -/
theorem londonShift_le {ħ ω q : ℝ} (hħ : 0 ≤ ħ) (hω : 0 ≤ ω) (hq : |q| ≤ 1 / 2) :
    londonGroundEnergy ħ ω q - 3 * ħ * ω ≤ -(3 / 4 * ħ * ω * q ^ 2) := by
  have h1 := sqrt_add_sqrt_le (t := q) (hq.trans (by norm_num))
  have h2 := sqrt_add_sqrt_le (t := 2 * q) (by rw [abs_mul, abs_two]; linarith)
  have h := mul_le_mul_of_nonneg_left
    (show √(1 + q) + √(1 - q) + √(1 + 2 * q) / 2 + √(1 - 2 * q) / 2 - 3 ≤ -(3 / 4 * q ^ 2) by
      linear_combination h1 + h2 / 2) (mul_nonneg hħ hω)
  rw [londonGroundEnergy]
  linear_combination h

/-- **The atoms attract**: the ground state energy is below that of the separate atoms. -/
theorem londonShift_neg {ħ ω q : ℝ} (hħ : 0 < ħ) (hω : 0 < ω) (hq : |q| ≤ 1 / 2)
    (hq0 : q ≠ 0) : londonGroundEnergy ħ ω q - 3 * ħ * ω < 0 := by
  refine (londonShift_le hħ.le hω.le hq).trans_lt (neg_lt_zero.2 ?_)
  have := pow_pos (abs_pos.2 hq0) 2
  rw [sq_abs] at this
  positivity

private theorem tendsto_sqrt_add_sqrt :
    Tendsto (fun t : ℝ => (√(1 + t) + √(1 - t) - 2) / t ^ 2) (𝓝[≠] 0) (𝓝 (-(1 / 4))) := by
  set g : ℝ → ℝ := fun t => -2 / ((√(1 - t ^ 2) + 1) * (√(1 + t) + √(1 - t) + 2)) with hg
  have hg0 : Tendsto g (𝓝 0) (𝓝 (-(1 / 4))) := by
    have hc : ContinuousAt g 0 := by
      refine continuousAt_const.div (by fun_prop) ?_
      norm_num
    have e : g 0 = -(1 / 4) := by norm_num [hg]
    exact e ▸ hc.tendsto
  refine (hg0.mono_left nhdsWithin_le_nhds).congr' ?_
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 :=
    (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually (gt_mem_nhds one_pos)
  filter_upwards [nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin] with t ht ht0
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have ha := Real.sq_sqrt (show 0 ≤ 1 + t by linarith)
  have hb := Real.sq_sqrt (show 0 ≤ 1 - t by linarith)
  have hc := Real.sq_sqrt (show 0 ≤ 1 - t ^ 2 by nlinarith)
  have hm : √(1 + t) * √(1 - t) = √(1 - t ^ 2) := by
    rw [← Real.sqrt_mul (by linarith)]
    congr 1
    ring
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero _ ht0
  have hden : (√(1 - t ^ 2) + 1) * (√(1 + t) + √(1 - t) + 2) ≠ 0 := by positivity
  rw [hg, div_eq_div_iff hden ht2]
  linear_combination (-(√(1 - t ^ 2) + 1)) * ha + (-(√(1 - t ^ 2) + 1)) * hb
    - 2 * (√(1 - t ^ 2) + 1) * hm - 2 * hc

/-- **The law `-C₆/R⁶`**: the shift of the energy divided by `q²` tends to `-(3/4) ħω` for weak
coupling. With `q = α/R³`, `α = e²/(mω²)`, this is `C₆ = (3/4) ħω α²`. -/
theorem tendsto_londonShift_div_sq (ħ ω : ℝ) :
    Tendsto (fun q => (londonGroundEnergy ħ ω q - 3 * ħ * ω) / q ^ 2) (𝓝[≠] 0)
      (𝓝 (-(3 / 4) * ħ * ω)) := by
  have h2 : Tendsto (fun q : ℝ => 2 * q) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact mul_ne_zero two_ne_zero hq
  have h := ((tendsto_sqrt_add_sqrt.add
    ((tendsto_sqrt_add_sqrt.comp h2).const_mul 2)).const_mul (ħ * ω))
  have e : ħ * ω * (-(1 / 4) + 2 * -(1 / 4)) = -(3 / 4) * ħ * ω := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have : q ≠ 0 := hq
  simp only [londonGroundEnergy, Function.comp_apply]
  field_simp
  ring

end PhysicsMath.AtomicPhysics.Molecules
