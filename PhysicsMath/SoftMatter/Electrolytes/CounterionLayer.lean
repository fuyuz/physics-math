module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.ConstantOnClosedInterval

/-!
# The counterions at a charged wall, without salt

A plane wall of the charge `σ` per area and only counterions of the charge `q`, `qσ < 0`. The
mean potential obeys `ε φ'' = -q n₀ e^{-qφ/T}`, `φ(0) = 0`, and the field vanishes far away. The
equations have exactly one solution: the density `n₀` at the wall is fixed, and
`n(x) = 2εT/(q² (x + λ)²)` with the length of Gouy and Chapman `λ = 2εT/(q|σ|)`. The counterions
neutralize the wall, and half of them are within the distance `λ`.

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **Poisson and Boltzmann** (a mean field **approximation**) for point ions in a solvent that
  acts only through its permittivity `ε`. Heaviside–Lorentz units, `k_B = 1`.
- The wall is plane and uniformly charged, with no field behind it: `σ = -ε φ'(0)`.

## Main definitions
- `IsCounterionLayer`: the boundary value problem
- `gouyChapmanLength`, `counterionDensity`

## Main results
- `isCounterionLayer_log`: **existence**
- `IsCounterionLayer.density_wall`, `IsCounterionLayer.density_eq`: **uniqueness**
- `integral_counterionDensity`, `integral_Ioi_counterionDensity`: **half of the ions are within
  `λ`**, and all of them neutralize the wall

## References
- G. Gouy, *Sur la constitution de la charge électrique à la surface d'un électrolyte*,
  J. Phys. Théor. Appl. **9**, 457 (1910)
- D. L. Chapman, *A contribution to the theory of electrocapillarity*, Philos. Mag. **25**, 475
  (1913)
-/

@[expose] public section

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.SoftMatter.Electrolytes

variable {q T ε σ n0 x : ℝ} {φ φ' : ℝ → ℝ}

/-- **The layer of counterions**: `ε φ'' = -q n₀ e^{-qφ/T}`, the potential `0` at the wall, the
charge `σ` of the wall, and no field far away. `n₀ > 0` is the density at the wall. -/
structure IsCounterionLayer (q T ε σ n0 : ℝ) (φ φ' : ℝ → ℝ) : Prop where
  density_pos : 0 < n0
  continuousOn : ContinuousOn φ (Ici 0)
  continuousOn_deriv : ContinuousOn φ' (Ici 0)
  hasDerivAt : ∀ x, 0 < x → HasDerivAt φ (φ' x) x
  equation : ∀ x, 0 < x → HasDerivAt φ' (-(q * (n0 * exp (-(q * φ x / T)))) / ε) x
  potential_wall : φ 0 = 0
  charge_wall : -(ε * φ' 0) = σ
  far : Tendsto φ' atTop (𝓝 0)

/-- The length of Gouy and Chapman, `λ = 2εT/(q|σ|)`, for `qσ < 0`. -/
noncomputable def gouyChapmanLength (q T ε σ : ℝ) : ℝ :=
  2 * ε * T / -(q * σ)

/-- The density `2εT/(q² (x + λ)²)` of the counterions. -/
noncomputable def counterionDensity (q T ε σ x : ℝ) : ℝ :=
  2 * ε * T / (q ^ 2 * (x + gouyChapmanLength q T ε σ) ^ 2)

private theorem gouyChapmanLength_pos (hT : 0 < T) (hε : 0 < ε) (hqσ : q * σ < 0) :
    0 < gouyChapmanLength q T ε σ :=
  div_pos (by positivity) (neg_pos.2 hqσ)

/-- **Existence**: `φ = (2T/q) ln(1 + x/λ)` solves the problem with `n₀ = 2εT/(q²λ²)`. -/
theorem isCounterionLayer_log (hT : 0 < T) (hε : 0 < ε) (hqσ : q * σ < 0) :
    IsCounterionLayer q T ε σ (2 * ε * T / (q ^ 2 * gouyChapmanLength q T ε σ ^ 2))
      (fun x => 2 * T / q * log (1 + x / gouyChapmanLength q T ε σ))
      (fun x => 2 * T / q / (x + gouyChapmanLength q T ε σ)) := by
  set l := gouyChapmanLength q T ε σ with hl
  have hl0 : 0 < l := gouyChapmanLength_pos hT hε hqσ
  have hq : q ≠ 0 := left_ne_zero_of_mul hqσ.ne
  have hσ : σ ≠ 0 := right_ne_zero_of_mul hqσ.ne
  have h1 : ∀ x : ℝ, 0 ≤ x → 0 < 1 + x / l := fun x hx => by positivity
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun x => 2 * T / q * log (1 + x / l))
      (2 * T / q / (x + l)) x := fun x hx => by
    refine (((((hasDerivAt_id' x).div_const l).const_add 1).log (h1 x hx).ne').const_mul
      (2 * T / q)).congr_deriv ?_
    have : x + l ≠ 0 := by positivity
    have := hl0.ne'
    field_simp
    ring
  have hd' : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun x => 2 * T / q / (x + l))
      (-(2 * T / q) / (x + l) ^ 2) x := fun x hx => by
    have : x + l ≠ 0 := by positivity
    refine ((hasDerivAt_const x (2 * T / q)).fun_div ((hasDerivAt_id' x).add_const l)
      this).congr_deriv ?_
    ring
  refine ⟨by positivity, fun x hx => (hd x hx).continuousAt.continuousWithinAt,
    fun x hx => (hd' x hx).continuousAt.continuousWithinAt, fun x hx => hd x hx.le,
    fun x hx => (hd' x hx.le).congr_deriv ?_, by simp, ?_, ?_⟩
  · have h2 : exp (-(q * (2 * T / q * log (1 + x / l)) / T)) = ((1 + x / l) ^ 2)⁻¹ := by
      have h3 : q * (2 * T / q * log (1 + x / l)) / T = (2 : ℕ) * log (1 + x / l) := by
        have := hT.ne'
        push_cast
        field_simp
      rw [h3, exp_neg, exp_natCast_mul, exp_log (h1 x hx.le)]
    have : x + l ≠ 0 := by positivity
    have := hl0.ne'
    have := hε.ne'
    rw [h2]
    field_simp
    ring
  · rw [zero_add, hl, gouyChapmanLength]
    have := hT.ne'
    have := hε.ne'
    field_simp
  · exact Tendsto.div_atTop tendsto_const_nhds (tendsto_atTop_add_const_right _ l tendsto_id)

/-- The first integral and the integration of the equation: `q φ/T = 2 ln(1 + x/λ)`. -/
private theorem IsCounterionLayer.solve (h : IsCounterionLayer q T ε σ n0 φ φ') (hT : 0 < T)
    (hε : 0 < ε) (hqσ : q * σ < 0) :
    n0 = 2 * ε * T / (q ^ 2 * gouyChapmanLength q T ε σ ^ 2)
      ∧ ∀ x, 0 ≤ x → q * φ x / T = 2 * log (1 + x / gouyChapmanLength q T ε σ) := by
  set l := gouyChapmanLength q T ε σ with hl
  have hl0 : 0 < l := gouyChapmanLength_pos hT hε hqσ
  have hq : q ≠ 0 := left_ne_zero_of_mul hqσ.ne
  have hσ : σ ≠ 0 := right_ne_zero_of_mul hqσ.ne
  set u : ℝ → ℝ := fun x => q / T * φ x with hu
  set v : ℝ → ℝ := fun x => q / T * φ' x with hv
  set K : ℝ := q ^ 2 * n0 / (ε * T) with hK
  have hK0 : 0 < K := div_pos (mul_pos (sq_pos_of_ne_zero hq) h.density_pos) (mul_pos hε hT)
  have huc : ContinuousOn u (Ici 0) := continuousOn_const.mul h.continuousOn
  have hvc : ContinuousOn v (Ici 0) := continuousOn_const.mul h.continuousOn_deriv
  have hud : ∀ x, 0 < x → HasDerivAt u (v x) x := fun x hx => (h.hasDerivAt x hx).const_mul _
  have hvd : ∀ x, 0 < x → HasDerivAt v (-(K * exp (-u x))) x := fun x hx => by
    refine ((h.equation x hx).const_mul (q / T)).congr_deriv ?_
    have h1 : q * φ x / T = u x := by
      simp only [hu]
      ring
    have := hT.ne'
    have := hε.ne'
    rw [h1, hK]
    field_simp
  have hu0 : u 0 = 0 := by simp [hu, h.potential_wall]
  have hv0 : v 0 = 2 / l := by
    have h1 : φ' 0 = -σ / ε := by
      rw [eq_div_iff hε.ne', ← h.charge_wall]
      ring
    have := hT.ne'
    have := hε.ne'
    simp only [hv, h1, hl, gouyChapmanLength]
    field_simp
  have hvlim : Tendsto v atTop (𝓝 0) := by
    have := h.far.const_mul (q / T)
    rwa [mul_zero] at this
  -- the field decreases to zero
  have hvanti : AntitoneOn v (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => -(K * exp (-u x)))
      (convex_Ici 0) hvc (fun x hx => ?_) fun x _ => ?_
    · rw [interior_Ici] at hx
      exact (hvd x hx).hasDerivWithinAt
    · exact neg_nonpos.2 (mul_nonneg hK0.le (exp_pos _).le)
  have hv_nonneg : ∀ x, 0 ≤ x → 0 ≤ v x := fun x hx =>
    le_of_tendsto hvlim (by
      filter_upwards [eventually_ge_atTop x] with y hy using
        hvanti (mem_Ici.2 hx) (mem_Ici.2 (hx.trans hy)) hy)
  have humono : MonotoneOn u (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := v) (convex_Ici 0) huc (fun x hx => ?_)
      fun x hx => ?_
    · rw [interior_Ici] at hx
      exact (hud x hx).hasDerivWithinAt
    · rw [interior_Ici] at hx
      exact hv_nonneg x (le_of_lt hx)
  -- the potential is not bounded
  have hunbounded : ∀ L, ∃ x, 0 ≤ x ∧ L < u x := by
    intro L
    by_contra hL
    push Not at hL
    set δ := K * exp (-L) with hδ
    have hδ0 : 0 < δ := mul_pos hK0 (exp_pos _)
    have hanti : AntitoneOn (fun x => v x + δ * x) (Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => -(K * exp (-u x)) + δ)
        (convex_Ici 0) (hvc.add (continuousOn_const.mul continuousOn_id)) (fun x hx => ?_)
        fun x hx => ?_
      · rw [interior_Ici] at hx
        exact (((hvd x hx).add ((hasDerivAt_id' x).const_mul δ)).congr_deriv
          (by ring)).hasDerivWithinAt
      · rw [interior_Ici] at hx
        have : δ ≤ K * exp (-u x) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg (hL x (le_of_lt hx)))) hK0.le
        linarith
    set X := (v 0 + 1) / δ with hX
    have hX0 : 0 ≤ X := div_nonneg (add_nonneg (hv_nonneg 0 le_rfl) zero_le_one) hδ0.le
    have h1 := hanti self_mem_Ici (mem_Ici.2 hX0) hX0
    have h2 : δ * X = v 0 + 1 := mul_div_cancel₀ _ hδ0.ne'
    simp only [mul_zero, add_zero] at h1
    linarith [hv_nonneg X hX0]
  have hulim : Tendsto u atTop atTop := by
    refine tendsto_atTop.2 fun L => ?_
    obtain ⟨X, hX0, hX⟩ := hunbounded L
    filter_upwards [eventually_ge_atTop X] with y hy
    exact hX.le.trans (humono (mem_Ici.2 hX0) (mem_Ici.2 (hX0.trans hy)) hy)
  -- the first integral vanishes
  have hfirst : ∀ x, 0 ≤ x → v x ^ 2 = 2 * K * exp (-u x) := by
    set F : ℝ → ℝ := fun x => v x ^ 2 / 2 - K * exp (-u x) with hF
    have hconst : ∀ x, 0 ≤ x → F x = F 0 := fun x hx => by
      refine eq_left_of_hasDerivAt_zero (b := x) ?_ (fun y hy => ?_) ⟨hx, le_rfl⟩
      · exact (((hvc.pow 2).div_const 2).sub (continuousOn_const.mul
          (continuous_exp.comp_continuousOn huc.neg))).mono Icc_subset_Ici_self
      · refine ((((hvd y hy.1).fun_pow 2).div_const 2).fun_sub
          (((hud y hy.1).fun_neg.exp).const_mul K)).congr_deriv ?_
        push_cast
        ring
    have hFlim : Tendsto F atTop (𝓝 0) := by
      have h1 := ((hvlim.pow 2).div_const 2).sub
        ((tendsto_exp_neg_atTop_nhds_zero.comp hulim).const_mul K)
      simpa using h1
    have hF0 : F 0 = 0 := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hFlim
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy using (hconst y hy).symm
    intro x hx
    have h1 := hconst x hx
    rw [hF0] at h1
    simp only [hF] at h1
    linear_combination 2 * h1
  -- integration
  have hK2 : √(2 * K) = 2 / l := by
    have h1 := hfirst 0 le_rfl
    rw [hu0, neg_zero, exp_zero, mul_one, hv0] at h1
    rw [← h1, sqrt_sq (by positivity)]
  have hg : ∀ x, 0 ≤ x → exp (u x / 2) = 1 + x / l := by
    set g : ℝ → ℝ := fun x => exp (u x / 2) - x / l with hg
    have hconst : ∀ x, 0 ≤ x → g x = g 0 := fun x hx => by
      refine eq_left_of_hasDerivAt_zero (b := x) ?_ (fun y hy => ?_) ⟨hx, le_rfl⟩
      · exact ((continuous_exp.comp_continuousOn (huc.div_const 2)).sub
          (continuousOn_id.div_const l)).mono Icc_subset_Ici_self
      · have h1 : v y = √(2 * K) * exp (-(u y / 2)) := by
          have h2 : (√(2 * K) * exp (-(u y / 2))) ^ 2 = v y ^ 2 := by
            rw [mul_pow, sq_sqrt (by positivity), hfirst y hy.1.le, ← exp_natCast_mul]
            congr 2
            push_cast
            ring
          exact ((sq_eq_sq₀ (by positivity) (hv_nonneg y hy.1.le)).1 h2).symm
        refine ((((hud y hy.1).div_const 2).exp).fun_sub
          ((hasDerivAt_id' y).div_const l)).congr_deriv ?_
        have h3 : exp (u y / 2) * exp (-(u y / 2)) = 1 := by
          rw [← exp_add, add_neg_cancel, exp_zero]
        rw [h1, hK2]
        linear_combination (1 / l) * h3
    intro x hx
    have h1 := hconst x hx
    simp only [hg, hu0, zero_div, exp_zero, sub_zero] at h1
    linear_combination h1
  constructor
  · have h1 : 2 * K = (2 / l) ^ 2 := by
      rw [← hK2, sq_sqrt (by positivity)]
    have := hT.ne'
    have := hε.ne'
    have := hl0.ne'
    rw [hK] at h1
    field_simp at h1 ⊢
    linear_combination h1
  · intro x hx
    have h1 : u x / 2 = log (1 + x / l) := by rw [← hg x hx, log_exp]
    have h2 : q * φ x / T = u x := by
      simp only [hu]
      ring
    rw [h2]
    linear_combination 2 * h1

/-- **The density at the wall is fixed** by the charge of the wall. -/
theorem IsCounterionLayer.density_wall (h : IsCounterionLayer q T ε σ n0 φ φ') (hT : 0 < T)
    (hε : 0 < ε) (hqσ : q * σ < 0) : n0 = counterionDensity q T ε σ 0 := by
  rw [counterionDensity, zero_add]
  exact (h.solve hT hε hqσ).1

/-- **The counterions have the density `2εT/(q² (x + λ)²)`** in every solution. -/
theorem IsCounterionLayer.density_eq (h : IsCounterionLayer q T ε σ n0 φ φ') (hT : 0 < T)
    (hε : 0 < ε) (hqσ : q * σ < 0) (hx : 0 ≤ x) :
    n0 * exp (-(q * φ x / T)) = counterionDensity q T ε σ x := by
  have hl0 := gouyChapmanLength_pos hT hε hqσ
  have h1 : 0 < 1 + x / gouyChapmanLength q T ε σ := by positivity
  have h2 : exp (2 * log (1 + x / gouyChapmanLength q T ε σ))
      = (1 + x / gouyChapmanLength q T ε σ) ^ 2 := by
    rw [two_mul, exp_add, exp_log h1, sq]
  have hq : q ≠ 0 := left_ne_zero_of_mul hqσ.ne
  have : x + gouyChapmanLength q T ε σ ≠ 0 := by positivity
  have := hl0.ne'
  rw [(h.solve hT hε hqσ).2 x hx, (h.solve hT hε hqσ).1, exp_neg, h2, counterionDensity]
  field_simp
  ring

private theorem hasDerivAt_counterionNumber (hl : 0 < gouyChapmanLength q T ε σ) (hx : 0 ≤ x) :
    HasDerivAt (fun x => -(2 * ε * T / q ^ 2 / (x + gouyChapmanLength q T ε σ)))
      (counterionDensity q T ε σ x) x := by
  have : x + gouyChapmanLength q T ε σ ≠ 0 := by positivity
  refine ((hasDerivAt_const x (2 * ε * T / q ^ 2)).fun_div
    ((hasDerivAt_id' x).add_const _) this).fun_neg.congr_deriv ?_
  rw [counterionDensity, zero_mul, zero_sub, mul_one, ← div_div]
  ring

/-- **Half of the counterions are within `λ` of the wall**: `|σ/q|/2` per area. -/
theorem integral_counterionDensity (hT : 0 < T) (hε : 0 < ε) (hqσ : q * σ < 0) :
    ∫ x in (0 : ℝ)..gouyChapmanLength q T ε σ, counterionDensity q T ε σ x = -(σ / q) / 2 := by
  have hl0 := gouyChapmanLength_pos hT hε hqσ
  have hq : q ≠ 0 := left_ne_zero_of_mul hqσ.ne
  have hσ : σ ≠ 0 := right_ne_zero_of_mul hqσ.ne
  have hd : ∀ x ∈ uIcc 0 (gouyChapmanLength q T ε σ), HasDerivAt
      (fun x => -(2 * ε * T / q ^ 2 / (x + gouyChapmanLength q T ε σ)))
      (counterionDensity q T ε σ x) x := fun x hx => by
    rw [uIcc_of_le hl0.le] at hx
    exact hasDerivAt_counterionNumber hl0 hx.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · rw [zero_add, gouyChapmanLength]
    have := hT.ne'
    have := hε.ne'
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable fun x hx => ?_
    rw [uIcc_of_le hl0.le] at hx
    have : q ^ 2 * (x + gouyChapmanLength q T ε σ) ^ 2 ≠ 0 := by
      have : 0 < x + gouyChapmanLength q T ε σ := by linarith [hx.1]
      positivity
    unfold counterionDensity
    exact (ContinuousAt.div (f := fun _ : ℝ => 2 * ε * T)
      (g := fun x => q ^ 2 * (x + gouyChapmanLength q T ε σ) ^ 2) continuousAt_const
      (by fun_prop) this).continuousWithinAt

/-- **The counterions neutralize the wall**: `q ∫₀^∞ n = -σ`. -/
theorem integral_Ioi_counterionDensity (hT : 0 < T) (hε : 0 < ε) (hqσ : q * σ < 0) :
    ∫ x in Ioi (0 : ℝ), counterionDensity q T ε σ x = -(σ / q) := by
  have hl0 := gouyChapmanLength_pos hT hε hqσ
  have hq : q ≠ 0 := left_ne_zero_of_mul hqσ.ne
  have hσ : σ ≠ 0 := right_ne_zero_of_mul hqσ.ne
  have hlim : Tendsto (fun x => -(2 * ε * T / q ^ 2 / (x + gouyChapmanLength q T ε σ))) atTop
      (𝓝 (-0)) :=
    (Tendsto.div_atTop tendsto_const_nhds
      (tendsto_atTop_add_const_right _ _ tendsto_id)).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x hx => hasDerivAt_counterionNumber hl0 (mem_Ici.1 hx))
    (fun x _ => div_nonneg (by positivity) (by positivity)) hlim, zero_add, gouyChapmanLength]
  have := hT.ne'
  have := hε.ne'
  field_simp
  ring

end PhysicsMath.SoftMatter.Electrolytes
