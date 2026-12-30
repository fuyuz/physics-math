module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.Elasticity.Rods.Buckling

/-!
# How high a column can stand under its own weight (Greenhill)

A rod of length `L`, stiffness `B` and weight `w` per length, clamped upright at its foot. The
weight above the point `s` is `w (L - s)`, and the energy is
`E[θ] = ∫_0^L (½ B θ'² - w (L - s) (1 - cos θ)) ds`. There is a number `C` with
`π²/4 ≤ C ≤ 8.31` such that the straight column has the lowest energy iff `w L³ ≤ C B`. For a
cylinder of radius `r` this gives a greatest height that grows as `r^{2/3}`.

## Physical assumptions
- **The energy of a rod** (an input that describes the system), as in `Buckling.lean`, with the
  weight distributed along the rod.

## Main definitions
- `columnEnergy B w L θ`
- `greenhillConstant`: the number `C`

## Main results
- `column_isMinimal_iff`: the straight column has the lowest energy iff `w L³ ≤ C B`
- `pi_sq_div_four_le_greenhillConstant`, `greenhillConstant_le`: `π²/4 ≤ C ≤ 8.31`
- `cylinder_isMinimal_iff`: a cylinder stands iff `L³ ≤ (C E / (4 ρ g)) r²`

## Not covered
The exact value `C = 7.837…`, which is given by a zero of a Bessel function, and tapered columns.

## References
- A. G. Greenhill, *Determination of the greatest height consistent with stability that a vertical
  pole or mast can be made*, Proc. Camb. Philos. Soc. **4**, 65 (1881)
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §21
-/

@[expose] public section

open Real Set MeasureTheory

namespace PhysicsMath.Elasticity.Rods

variable {B w L lam c r E ρ g : ℝ} {θ φ : ℝ → ℝ}

/-- The energy `∫_0^L (½ B θ'² - w (L - s) (1 - cos θ)) ds` of a column under its own weight. -/
noncomputable def columnEnergy (B w L : ℝ) (θ : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L, (B / 2 * deriv θ s ^ 2 - w * (L - s) * (1 - cos (θ s)))

/-- The `c` for which `c ∫_0^1 (1 - s) φ² ≤ ∫_0^1 φ'²` for all shapes `φ`. -/
def greenhillSet : Set ℝ :=
  {c | ∀ φ : ℝ → ℝ, IsRodShape φ →
    c * ∫ s in (0 : ℝ)..1, (1 - s) * φ s ^ 2 ≤ ∫ s in (0 : ℝ)..1, deriv φ s ^ 2}

/-- **Greenhill's constant**: the largest `c` with `c ∫_0^1 (1 - s) φ² ≤ ∫_0^1 φ'²` for all
shapes `φ`. -/
noncomputable def greenhillConstant : ℝ := sSup greenhillSet

theorem columnEnergy_zero (B w L : ℝ) : columnEnergy B w L (fun _ => 0) = 0 := by
  simp [columnEnergy]

private theorem weighted_nonneg (φ : ℝ → ℝ) : 0 ≤ ∫ s in (0 : ℝ)..1, (1 - s) * φ s ^ 2 :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hs =>
    mul_nonneg (sub_nonneg.2 hs.2) (sq_nonneg _)

/-- The test shape `sin (π s / 2)`. -/
private theorem le_of_mem_greenhillSet (hc : c ∈ greenhillSet) : c ≤ 8.31 := by
  have h := hc (fun s => sin (π / 2 * s)) ⟨by fun_prop, by simp⟩
  have hl : π / 2 ≠ 0 := by positivity
  have hder : ∀ s, deriv (fun s => sin (π / 2 * s)) s = π / 2 * cos (π / 2 * s) := fun s =>
    (((hasDerivAt_id s).const_mul (π / 2)).sin).deriv.trans (by simp [mul_comm])
  have h1 : ∫ s in (0 : ℝ)..1, deriv (fun s => sin (π / 2 * s)) s ^ 2 = π ^ 2 / 8 := by
    have h2 : ∫ s in (0 : ℝ)..1, cos (π / 2 * s) ^ 2 = 1 / 2 := by
      rw [intervalIntegral.integral_comp_mul_left (fun y => cos y ^ 2) hl, mul_zero, mul_one,
        integral_cos_sq]
      simp only [cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero, mul_zero, zero_mul,
        sub_zero, zero_add, smul_eq_mul]
      field_simp
    simp only [hder, mul_pow]
    rw [intervalIntegral.integral_const_mul, h2]
    ring
  have h3 : ∫ s in (0 : ℝ)..1, (1 - s) * sin (π / 2 * s) ^ 2 = 1 / 4 - 1 / π ^ 2 := by
    have hF : ∀ s : ℝ, HasDerivAt (fun s => (s - s ^ 2 / 2) / 2 - (1 - s) * sin (π * s) / (2 * π)
        + cos (π * s) / (2 * π ^ 2)) ((1 - s) * sin (π / 2 * s) ^ 2) s := by
      intro s
      have hs : HasDerivAt (fun s => sin (π * s)) (cos (π * s) * π) s := by
        simpa using ((hasDerivAt_id s).const_mul π).sin
      have hco : HasDerivAt (fun s => cos (π * s)) (-sin (π * s) * π) s := by
        simpa using ((hasDerivAt_id s).const_mul π).cos
      have h4 := ((((hasDerivAt_id' s).sub ((hasDerivAt_pow 2 s).div_const 2)).div_const 2).sub
        ((((hasDerivAt_id' s).const_sub 1).mul hs).div_const (2 * π))).add
        (hco.div_const (2 * π ^ 2))
      refine h4.congr_deriv ?_
      have h5 : sin (π / 2 * s) ^ 2 = (1 - cos (π * s)) / 2 := by
        rw [sin_sq_eq_half_sub]
        ring_nf
      rw [h5]
      push_cast
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_one, sin_pi, cos_pi, mul_zero, sin_zero, cos_zero]
    field_simp
    ring
  rw [h1, h3] at h
  have hπ := pi_gt_d4
  have hπ' := pi_lt_d4
  have h6 : 0 < 1 / 4 - 1 / π ^ 2 := by
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h7 : π ^ 2 / 8 ≤ 8.31 * (1 / 4 - 1 / π ^ 2) := by
    have h8 : π ^ 2 < 9.8698 := by nlinarith
    have h9 : 9.8690 < π ^ 2 := by nlinarith
    have h10 : 1 / π ^ 2 ≤ 1 / 9.8690 := one_div_le_one_div_of_le (by norm_num) h9.le
    have h11 : (1.2338 : ℝ) ≤ 8.31 * (1 / 4 - 1 / 9.8690) := by norm_num
    linarith
  exact le_of_mul_le_mul_right (h.trans h7) h6

private theorem pi_sq_div_four_mem : π ^ 2 / 4 ∈ greenhillSet := by
  intro φ hφ
  have hc : Continuous φ := hφ.contDiff.continuous
  have h1 := PhysicsMath.Mathematics.wirtinger_left hφ.contDiff one_pos hφ.clamp
  have h2 : ∫ s in (0 : ℝ)..1, (1 - s) * φ s ^ 2 ≤ ∫ s in (0 : ℝ)..1, φ s ^ 2 :=
    intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs =>
      mul_le_of_le_one_left (sq_nonneg _) (by linarith [hs.1])
  rw [show (π / (2 * 1)) ^ 2 = π ^ 2 / 4 by ring] at h1
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1

private theorem bddAbove_greenhillSet : BddAbove greenhillSet :=
  ⟨8.31, fun _ => le_of_mem_greenhillSet⟩

private theorem isClosed_greenhillSet : IsClosed greenhillSet := by
  simp only [greenhillSet, Set.ofPred_forall]
  exact isClosed_iInter fun φ => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.mul continuous_const) continuous_const

private theorem greenhillConstant_mem : greenhillConstant ∈ greenhillSet :=
  isClosed_greenhillSet.csSup_mem ⟨_, pi_sq_div_four_mem⟩ bddAbove_greenhillSet

private theorem mem_greenhillSet_iff : c ∈ greenhillSet ↔ c ≤ greenhillConstant :=
  ⟨fun h => le_csSup bddAbove_greenhillSet h, fun h φ hφ =>
    (mul_le_mul_of_nonneg_right h (weighted_nonneg φ)).trans (greenhillConstant_mem φ hφ)⟩

/-- The lower bound `π²/4` for Greenhill's constant. -/
theorem pi_sq_div_four_le_greenhillConstant : π ^ 2 / 4 ≤ greenhillConstant :=
  mem_greenhillSet_iff.1 pi_sq_div_four_mem

/-- The upper bound `8.31` for Greenhill's constant, from a trial shape. -/
theorem greenhillConstant_le : greenhillConstant ≤ 8.31 :=
  le_of_mem_greenhillSet greenhillConstant_mem

/-- The inequality with `1 - cos` is equivalent to the quadratic one. -/
private theorem forall_cos_le_iff :
    (∀ φ, IsRodShape φ → 2 * lam * ∫ s in (0 : ℝ)..1, (1 - s) * (1 - cos (φ s))
      ≤ ∫ s in (0 : ℝ)..1, deriv φ s ^ 2) ↔ lam ∈ greenhillSet := by
  have hint : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 1 :=
    fun f hf => hf.intervalIntegrable _ _
  constructor
  · intro h φ hφ
    have hc : Continuous φ := hφ.contDiff.continuous
    rcases le_or_gt lam 0 with hl | hl
    · exact (mul_nonpos_of_nonpos_of_nonneg hl (weighted_nonneg φ)).trans
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)
    obtain ⟨m, hm⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hc.continuousOn
    set I := ∫ s in (0 : ℝ)..1, (1 - s) * φ s ^ 2
    set J := ∫ s in (0 : ℝ)..1, (1 - s) * φ s ^ 4
    set A := ∫ s in (0 : ℝ)..1, deriv φ s ^ 2
    have key : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        lam * I - lam * ε ^ 2 * (5 / 48) * J ≤ A := by
      have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 left_mem_uIcc)
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (m + 1) by positivity)] with ε hε
      have hεm : ε * (m + 1) < 1 := (lt_div_iff₀ (by positivity)).1 hε.2
      have hshape : IsRodShape fun s => ε * φ s :=
        ⟨contDiff_const.mul hφ.contDiff, by rw [hφ.clamp, mul_zero]⟩
      have h1 := h _ hshape
      have hder : ∀ s, deriv (fun y => ε * φ y) s = ε * deriv φ s := fun s =>
        deriv_const_mul ε (hφ.contDiff.differentiable one_ne_zero s)
      simp only [hder, mul_pow] at h1
      rw [intervalIntegral.integral_const_mul] at h1
      have h2 : ∫ s in (0 : ℝ)..1, (ε ^ 2 / 2 * ((1 - s) * φ s ^ 2)
            - ε ^ 4 * (5 / 96) * ((1 - s) * φ s ^ 4))
          ≤ ∫ s in (0 : ℝ)..1, (1 - s) * (1 - cos (ε * φ s)) := by
        refine intervalIntegral.integral_mono_on zero_le_one (hint _ (by fun_prop))
          (hint _ (by fun_prop)) fun s hs => ?_
        have h3 : |ε * φ s| ≤ 1 := by
          have h4 : |φ s| ≤ m := by
            rw [← Real.norm_eq_abs]
            exact hm s (by rwa [uIcc_of_le zero_le_one])
          rw [abs_mul, abs_of_pos hε.1]
          exact (mul_le_mul_of_nonneg_left (h4.trans (le_add_of_nonneg_right zero_le_one))
            hε.1.le).trans hεm.le
        have h5 := (abs_le.1 (cos_bound h3)).2
        rw [(by decide : Even 4).pow_abs, mul_pow, mul_pow] at h5
        have h6 := mul_le_mul_of_nonneg_left (show ε ^ 2 * φ s ^ 2 / 2
          - ε ^ 4 * φ s ^ 4 * (5 / 96) ≤ 1 - cos (ε * φ s) by linarith) (sub_nonneg.2 hs.2)
        linear_combination h6
      rw [intervalIntegral.integral_sub (hint _ (by fun_prop)) (hint _ (by fun_prop)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h2
      have h7 := (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * lam)).trans h1
      refine le_of_mul_le_mul_left ?_ (pow_pos hε.1 2)
      linear_combination h7
    have hlim : Filter.Tendsto (fun ε : ℝ => lam * I - lam * ε ^ 2 * (5 / 48) * J)
        (nhdsWithin 0 (Ioi 0)) (nhds (lam * I - lam * 0 ^ 2 * (5 / 48) * J)) :=
      ((by fun_prop : Continuous fun ε : ℝ => lam * I - lam * ε ^ 2 * (5 / 48) * J).tendsto
        0).mono_left nhdsWithin_le_nhds
    have h8 := le_of_tendsto hlim key
    simpa using h8
  · intro h φ hφ
    have hc : Continuous φ := hφ.contDiff.continuous
    rcases le_or_gt lam 0 with hl | hl
    · refine le_trans ?_ (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)
      refine mul_nonpos_of_nonpos_of_nonneg (by linarith) (intervalIntegral.integral_nonneg
        zero_le_one fun s hs => mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 (cos_le_one _)))
    have h1 : ∫ s in (0 : ℝ)..1, (1 - s) * (1 - cos (φ s))
        ≤ ∫ s in (0 : ℝ)..1, 1 / 2 * ((1 - s) * φ s ^ 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one (hint _ (by fun_prop))
        (hint _ (by fun_prop)) fun s hs => ?_
      have h2 := mul_le_mul_of_nonneg_left
        (show 1 - cos (φ s) ≤ φ s ^ 2 / 2 by linarith [one_sub_sq_div_two_le_cos (x := φ s)])
        (sub_nonneg.2 hs.2)
      linear_combination h2
    rw [intervalIntegral.integral_const_mul] at h1
    refine (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * lam)).trans ?_
    exact le_of_eq_of_le (by ring) (h φ hφ)

/-- The energy of a column of length `L` in terms of the shape on `[0, 1]`. -/
private theorem columnEnergy_scale (hB : B ≠ 0) (hL : 0 < L) (hθ : IsRodShape θ) :
    columnEnergy B w L θ
      = B / (2 * L) * ((∫ s in (0 : ℝ)..1, deriv (fun y => θ (L * y)) s ^ 2)
        - 2 * (w * L ^ 3 / B) * ∫ s in (0 : ℝ)..1, (1 - s) * (1 - cos (θ (L * s)))) := by
  have hc : Continuous θ := hθ.contDiff.continuous
  have hc' : Continuous (deriv θ) := hθ.contDiff.continuous_deriv le_rfl
  have hder : ∀ s, deriv (fun y => θ (L * y)) s = L * deriv θ (L * s) := fun s =>
    deriv_comp_mul_left L θ s
  have h1 : columnEnergy B w L θ = L * ∫ s in (0 : ℝ)..1,
      (B / 2 * deriv θ (L * s) ^ 2 - w * (L - L * s) * (1 - cos (θ (L * s)))) := by
    rw [columnEnergy, intervalIntegral.integral_comp_mul_left
      (fun t => B / 2 * deriv θ t ^ 2 - w * (L - t) * (1 - cos (θ t))) hL.ne', mul_zero,
      mul_one, smul_eq_mul, mul_inv_cancel_left₀ hL.ne']
  rw [h1, ← intervalIntegral.integral_const_mul (2 * (w * L ^ 3 / B)),
    ← intervalIntegral.integral_sub, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  · refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hder]
    field_simp
  · simp only [hder]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem isRodShape_comp_mul (hθ : IsRodShape θ) (a : ℝ) :
    IsRodShape fun y => θ (a * y) :=
  ⟨hθ.contDiff.comp (contDiff_const.mul contDiff_id), by rw [mul_zero, hθ.clamp]⟩

/-- **Greenhill's criterion**: the straight column has the lowest energy of all shapes iff
`w L³ ≤ C B`. -/
theorem column_isMinimal_iff (hB : 0 < B) (hL : 0 < L) :
    (∀ θ, IsRodShape θ → columnEnergy B w L (fun _ => 0) ≤ columnEnergy B w L θ)
      ↔ w * L ^ 3 ≤ greenhillConstant * B := by
  rw [← div_le_iff₀ hB, ← mem_greenhillSet_iff, ← forall_cos_le_iff]
  simp only [columnEnergy_zero]
  have hpos : 0 < B / (2 * L) := by positivity
  constructor
  · intro h φ hφ
    have hθ := isRodShape_comp_mul hφ L⁻¹
    have h1 := h _ hθ
    rw [columnEnergy_scale hB.ne' hL hθ, mul_nonneg_iff_of_pos_left hpos, sub_nonneg] at h1
    simpa only [inv_mul_cancel_left₀ hL.ne'] using h1
  · intro h θ hθ
    rw [columnEnergy_scale hB.ne' hL hθ, mul_nonneg_iff_of_pos_left hpos, sub_nonneg]
    exact h _ (isRodShape_comp_mul hθ L)

/-- **The greatest height of a cylinder**: with Young's modulus `E`, density `ρ` and gravity `g`,
a cylinder of radius `r` has the stiffness `E π r⁴ / 4` and the weight `ρ g π r²` per length. It
stands straight iff `L³ ≤ (C E / (4 ρ g)) r²`: the greatest height grows as `r^{2/3}`. -/
theorem cylinder_isMinimal_iff (hE : 0 < E) (hρ : 0 < ρ) (hg : 0 < g) (hr : 0 < r)
    (hL : 0 < L) :
    (∀ θ, IsRodShape θ → columnEnergy (E * (π * r ^ 4 / 4)) (ρ * g * (π * r ^ 2)) L (fun _ => 0)
        ≤ columnEnergy (E * (π * r ^ 4 / 4)) (ρ * g * (π * r ^ 2)) L θ)
      ↔ L ^ 3 ≤ greenhillConstant * E / (4 * ρ * g) * r ^ 2 := by
  rw [column_isMinimal_iff (by positivity) hL, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h : 0 < π * r ^ 2 := by positivity
  constructor
  · intro h1
    refine le_of_mul_le_mul_left ?_ (div_pos h (by norm_num : (0 : ℝ) < 4))
    linear_combination h1
  · intro h1
    have h2 := mul_le_mul_of_nonneg_left h1 (div_pos h (by norm_num : (0 : ℝ) < 4)).le
    linear_combination h2

end PhysicsMath.Elasticity.Rods
