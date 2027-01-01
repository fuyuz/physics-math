module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import PhysicsMath.Mathematics.FastPeriodicForcing
public import PhysicsMath.Mathematics.LatticeRowSums

/-!
# The potential of a row of atoms

The atoms of a row are at `z = nd`, `n ∈ ℤ`; an ion at the distance `ρ` from the row interacts
with each of them through `V(r)`. Averaged over a period along the row, the potential is

`(1/d) ∫ V(√(ρ² + z²)) dz`.

For Lindhard's screened interaction `V(r) = κ (1/r - 1/√(r² + A²))` this is
`U(ρ) = (κ/d) log(1 + A²/ρ²)`.

## Physical input
Atoms at rest at equal distances on a straight line; the interaction of the ion with one atom is a
given central potential, in the second half of the file Lindhard's. No postulate is added.

## Main definitions
- `rowPotential V d ρ z`
- `lindhardInteraction κ A`, `lindhardPotential κ d A`
- `rowForce κ d A x z`: the transverse force of all atoms of the row
- `clampedRowForce`: the same force, with distances from the row below `a` counted as `a`

## Main results
- `average_rowPotential`, `average_lindhardInteraction`
- `hasFDerivAt_rowPotential`: `rowForce` is minus the transverse gradient of the potential
- `lipschitzWith_clampedRowForce`, `norm_clampedRowForce_le`, `periodAverage_clampedRowForce`

## Not covered
Vibrations of the atoms, the discreteness of the electrons, atoms in neighbouring rows.

## References
- J. Lindhard, *Influence of crystal lattice on motion of energetic charged particles*, Mat. Fys.
  Medd. Dan. Vid. Selsk. **34**, no. 14 (1965)
- D. S. Gemmell, *Channeling and related effects in the motion of charged particles through
  crystals*, Rev. Mod. Phys. **46**, 129 (1974)
-/

@[expose] public section

open MeasureTheory Filter Real Set Metric PhysicsMath.Mathematics
open scoped Topology NNReal

namespace PhysicsMath.AtomicPhysics.StoppingPower

/-- The potential of a row of atoms at `z = nd` at the distance `ρ` from the row. -/
noncomputable def rowPotential (V : ℝ → ℝ) (d ρ z : ℝ) : ℝ :=
  ∑' n : ℤ, V (√(ρ ^ 2 + (z - n * d) ^ 2))

variable {V : ℝ → ℝ} {d ρ κ A a z : ℝ}

/-- **The average along the row** is `(1/d) ∫ V(√(ρ² + z²)) dz`. -/
theorem average_rowPotential (hd : 0 < d) (hV : Integrable fun z => V (√(ρ ^ 2 + z ^ 2))) :
    d⁻¹ * ∫ z in (0 : ℝ)..d, rowPotential V d ρ z = d⁻¹ * ∫ z, V (√(ρ ^ 2 + z ^ 2)) := by
  simp only [rowPotential]
  rw [integral_tsum_sub_int_mul (h := fun z => V (√(ρ ^ 2 + z ^ 2))) hd hV]

/-! ### Lindhard's interaction -/

/-- Lindhard's screened interaction `κ (1/r - 1/√(r² + A²))` of an ion with an atom. -/
noncomputable def lindhardInteraction (κ A r : ℝ) : ℝ := κ * (r⁻¹ - (√(r ^ 2 + A ^ 2))⁻¹)

/-- The potential `(κ/d) log(1 + A²/ρ²)` of a row, averaged along the row. -/
noncomputable def lindhardPotential (κ d A ρ : ℝ) : ℝ := κ / d * log (1 + A ^ 2 / ρ ^ 2)

private theorem lindhardInteraction_sqrt (z : ℝ) :
    lindhardInteraction κ A (√(ρ ^ 2 + z ^ 2))
      = κ * ((√(ρ ^ 2 + z ^ 2))⁻¹ - (√(√(ρ ^ 2 + A ^ 2) ^ 2 + z ^ 2))⁻¹) := by
  rw [lindhardInteraction, sq_sqrt (by positivity), sq_sqrt (by positivity), add_right_comm]

private theorem le_sqrt_add_sq : ρ ≤ √(ρ ^ 2 + A ^ 2) :=
  le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg A))

theorem integrable_lindhardInteraction (hρ : 0 < ρ) (κ A : ℝ) :
    Integrable fun z => lindhardInteraction κ A (√(ρ ^ 2 + z ^ 2)) := by
  simp only [lindhardInteraction_sqrt]
  exact (integrable_inv_sqrt_sub_inv_sqrt hρ (le_sqrt_add_sq)).const_mul κ

/-- `∫ V(√(ρ² + z²)) dz = κ log(1 + A²/ρ²)`. -/
theorem integral_lindhardInteraction (hρ : 0 < ρ) (κ A : ℝ) :
    ∫ z, lindhardInteraction κ A (√(ρ ^ 2 + z ^ 2)) = κ * log (1 + A ^ 2 / ρ ^ 2) := by
  simp only [lindhardInteraction_sqrt]
  rw [integral_const_mul, integral_inv_sqrt_sub_inv_sqrt hρ (le_sqrt_add_sq)]
  have e : 1 + A ^ 2 / ρ ^ 2 = (√(ρ ^ 2 + A ^ 2) / ρ) ^ 2 := by
    rw [div_pow, sq_sqrt (by positivity)]
    have := hρ.ne'
    field_simp
  rw [e, log_pow, Nat.cast_ofNat]

/-- **Lindhard's potential of a row**: the average of the potential of the atoms is
`(κ/d) log(1 + A²/ρ²)`. -/
theorem average_lindhardInteraction (hd : 0 < d) (hρ : 0 < ρ) (κ A : ℝ) :
    d⁻¹ * ∫ z in (0 : ℝ)..d, rowPotential (lindhardInteraction κ A) d ρ z
      = lindhardPotential κ d A ρ := by
  rw [average_rowPotential hd (integrable_lindhardInteraction hρ κ A),
    integral_lindhardInteraction hρ, lindhardPotential]
  ring

/-! ### The force of the atoms -/

/-- The factor `κ (s^(-3/2) - (s + A²)^(-3/2))` of the force `-∇V` of one atom at the squared
distance `s`. -/
noncomputable def lindhardFactor (κ A s : ℝ) : ℝ :=
  κ * ((√s ^ 3)⁻¹ - (√(s + A ^ 2) ^ 3)⁻¹)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The transverse force on an ion at the transverse position `x` and the longitudinal position
`z`, of all atoms of the row. -/
noncomputable def rowForce (κ d A : ℝ) (x : E) (z : ℝ) : E :=
  ∑' n : ℤ, lindhardFactor κ A (‖x‖ ^ 2 + (z - n * d) ^ 2) • x

/-- The force of the row with distances from the row below `a` counted as `a`. It is bounded and
Lipschitz, and agrees with `rowForce` for `‖x‖ ≥ a`. -/
noncomputable def clampedRowForce (κ d A a : ℝ) (x : E) (z : ℝ) : E :=
  ∑' n : ℤ, lindhardFactor κ A (max ‖x‖ a ^ 2 + (z - n * d) ^ 2) • x

theorem clampedRowForce_of_le {x : E} (h : a ≤ ‖x‖) (z : ℝ) :
    clampedRowForce κ d A a x z = rowForce κ d A x z := by
  simp only [clampedRowForce, rowForce, max_eq_left h]

private theorem lindhardFactor_nonneg (hκ : 0 ≤ κ) {s : ℝ} (hs : 0 < s) :
    0 ≤ lindhardFactor κ A s := by
  refine mul_nonneg hκ (sub_nonneg.2 (inv_anti₀ (pow_pos (sqrt_pos.2 hs) 3) ?_))
  exact pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg A))) 3

private theorem lindhardFactor_le (hκ : 0 ≤ κ) (s : ℝ) :
    lindhardFactor κ A s ≤ κ * (√s ^ 3)⁻¹ :=
  mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.2 (pow_nonneg (sqrt_nonneg _) 3))) hκ

private theorem lindhardFactor_sub_le (hκ : 0 ≤ κ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    lindhardFactor κ A s - lindhardFactor κ A t ≤ κ * ((√s ^ 3)⁻¹ - (√t ^ 3)⁻¹) := by
  have hA : 0 < s + A ^ 2 := add_pos_of_pos_of_nonneg hs (sq_nonneg A)
  have h : (√(t + A ^ 2) ^ 3)⁻¹ ≤ (√(s + A ^ 2) ^ 3)⁻¹ := inv_anti₀ (pow_pos (sqrt_pos.2 hA) 3)
    (pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt (add_le_add hst le_rfl)) 3)
  rw [lindhardFactor, lindhardFactor, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) hκ

/-- The force of one atom is bounded. -/
private theorem norm_atomForce_le (hκ : 0 ≤ κ) (ha : 0 < a) (x : E) (ζ : ℝ) :
    ‖lindhardFactor κ A (max ‖x‖ a ^ 2 + ζ ^ 2) • x‖ ≤ κ * (a ^ 2 + ζ ^ 2)⁻¹ := by
  set r := max ‖x‖ a with hr
  have hr0 : 0 < r := ha.trans_le (le_max_right _ _)
  have hs : 0 < r ^ 2 + ζ ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hr0 2) (sq_nonneg _)
  set u := √(r ^ 2 + ζ ^ 2) with hu
  have hu0 : 0 < u := sqrt_pos.2 hs
  have hu2 : u ^ 2 = r ^ 2 + ζ ^ 2 := sq_sqrt hs.le
  have hxu : ‖x‖ ≤ u := (le_max_left _ _).trans (le_sqrt_of_sq_le
    (le_add_of_nonneg_right (sq_nonneg _)))
  rw [norm_smul, norm_of_nonneg (lindhardFactor_nonneg hκ hs)]
  refine (mul_le_mul (lindhardFactor_le hκ _) hxu (norm_nonneg _)
    (mul_nonneg hκ (inv_nonneg.2 (pow_nonneg (sqrt_nonneg _) 3)))).trans ?_
  have e : κ * (u ^ 3)⁻¹ * u = κ * (u ^ 2)⁻¹ := by
    have := hu0.ne'
    field_simp
  rw [← hu, e, hu2]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
    (add_le_add (pow_le_pow_left₀ ha.le (le_max_right _ _) 2) le_rfl)) hκ

/-- The force of one atom is Lipschitz. -/
private theorem norm_atomForce_sub_le (hκ : 0 ≤ κ) (ha : 0 < a) (x y : E) (ζ : ℝ) :
    ‖lindhardFactor κ A (max ‖x‖ a ^ 2 + ζ ^ 2) • x
        - lindhardFactor κ A (max ‖y‖ a ^ 2 + ζ ^ 2) • y‖
      ≤ 4 * κ / a * (a ^ 2 + ζ ^ 2)⁻¹ * ‖x - y‖ := by
  wlog hxy : max ‖x‖ a ≤ max ‖y‖ a generalizing x y
  · rw [norm_sub_rev, norm_sub_rev x]
    exact this y x (le_of_not_ge hxy)
  set r := max ‖x‖ a with hr
  set r' := max ‖y‖ a with hr'
  have hr0 : 0 < r := ha.trans_le (le_max_right _ _)
  set s := r ^ 2 + ζ ^ 2 with hs
  set t := r' ^ 2 + ζ ^ 2 with ht
  have hs0 : 0 < s := add_pos_of_pos_of_nonneg (pow_pos hr0 2) (sq_nonneg _)
  have hst : s ≤ t := add_le_add (pow_le_pow_left₀ hr0.le hxy 2) le_rfl
  have ht0 : 0 < t := hs0.trans_le hst
  set u := √s with hu
  set w := √t with hw
  have hu0 : 0 < u := sqrt_pos.2 hs0
  have huw : u ≤ w := sqrt_le_sqrt hst
  have hw0 : 0 < w := hu0.trans_le huw
  have hru : r ≤ u := le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  -- the distances to the atom change less than the distances to the row
  have hdiff : w - u ≤ ‖x - y‖ := by
    have h1 : w ≤ u + (r' - r) := by
      rw [hw, sqrt_le_iff]
      refine ⟨add_nonneg hu0.le (sub_nonneg.2 hxy), ?_⟩
      have h2 : u ^ 2 = s := sq_sqrt hs0.le
      have h3 := mul_le_mul_of_nonneg_right hru (sub_nonneg.2 hxy)
      have e : (u + (r' - r)) ^ 2 = u ^ 2 + 2 * (u * (r' - r)) + (r' - r) ^ 2 := by ring
      have e' : t = s + 2 * (r * (r' - r)) + (r' - r) ^ 2 := by
        rw [ht, hs]
        ring
      rw [e, h2, e']
      linarith
    have h4 : r' - r ≤ ‖x - y‖ := by
      have h := abs_max_sub_max_le_abs ‖y‖ ‖x‖ a
      rw [← hr', ← hr] at h
      rw [norm_sub_rev]
      exact (le_abs_self _).trans (h.trans (abs_norm_sub_norm_le y x))
    linarith
  have hcube : (u ^ 3)⁻¹ - (w ^ 3)⁻¹ ≤ 3 * (w - u) * (u ^ 4)⁻¹ := by
    have e : (u ^ 3)⁻¹ - (w ^ 3)⁻¹
        = (w - u) * ((w ^ 2 + u * w + u ^ 2) / (u ^ 3 * w ^ 3)) := by
      have := hu0.ne'
      have := hw0.ne'
      field_simp
      ring
    have h1 : (w ^ 2 + u * w + u ^ 2) / (u ^ 3 * w ^ 3) ≤ 3 * (u ^ 4)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (mul_pos (pow_pos hu0 3) (pow_pos hw0 3))
        (pow_pos hu0 4)]
      have h2 : w ^ 2 + u * w + u ^ 2 ≤ 3 * w ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_right huw hw0.le
        have h4 := pow_le_pow_left₀ hu0.le huw 2
        linarith [show w * w = w ^ 2 by ring]
      have h5 : u * w ^ 2 ≤ w ^ 3 := by
        rw [pow_succ' w 2]
        exact mul_le_mul_of_nonneg_right huw (sq_nonneg _)
      have h6 := mul_le_mul_of_nonneg_right h2 (pow_pos hu0 4).le
      have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 3 * u ^ 3 by positivity)
      linarith [show 3 * w ^ 2 * u ^ 4 = 3 * u ^ 3 * (u * w ^ 2) by ring,
        show 3 * u ^ 3 * w ^ 3 = 3 * (u ^ 3 * w ^ 3) by ring]
    rw [e]
    exact (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 huw)).trans_eq (by ring)
  have hg : lindhardFactor κ A t ≤ κ * (u ^ 3)⁻¹ := (lindhardFactor_le hκ t).trans
    (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hu0 3) (pow_le_pow_left₀ hu0.le huw 3)) hκ)
  have hsub : lindhardFactor κ A s - lindhardFactor κ A t
      ≤ κ * (3 * ‖x - y‖ * (u ^ 4)⁻¹) := by
    refine (lindhardFactor_sub_le hκ hs0 hst).trans (mul_le_mul_of_nonneg_left
      (hcube.trans ?_) hκ)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff zero_le_three)
      (inv_nonneg.2 (pow_nonneg hu0.le 4))
  have hmono : 0 ≤ lindhardFactor κ A s - lindhardFactor κ A t := by
    refine sub_nonneg.2 (mul_le_mul_of_nonneg_left ?_ hκ)
    have h1 : ∀ {p q : ℝ}, 0 < p → p ≤ q → (√q ^ 3)⁻¹ - (√(q + A ^ 2) ^ 3)⁻¹
        ≤ (√p ^ 3)⁻¹ - (√(p + A ^ 2) ^ 3)⁻¹ := by
      intro p q hp hpq
      have hanti : AntitoneOn (fun y => (√y ^ 3)⁻¹ - (√(y + A ^ 2) ^ 3)⁻¹) (Ioi 0) := by
        have hd : ∀ y : ℝ, 0 < y → HasDerivAt (fun y => (√y ^ 3)⁻¹)
            (-(3 / 2) * (√y ^ 5)⁻¹) y := by
          intro y hy
          have h0 := (sqrt_pos.2 hy).ne'
          refine (((hasDerivAt_sqrt hy.ne').pow 3).inv (pow_ne_zero 3 h0)).congr_deriv ?_
          simp only [Pi.pow_apply, Nat.cast_ofNat]
          field_simp
        have hd2 : ∀ y : ℝ, 0 < y → HasDerivAt
            (fun y => (√y ^ 3)⁻¹ - (√(y + A ^ 2) ^ 3)⁻¹)
            (-(3 / 2) * (√y ^ 5)⁻¹ - -(3 / 2) * (√(y + A ^ 2) ^ 5)⁻¹) y := by
          intro y hy
          have hy2 : 0 < y + A ^ 2 := add_pos_of_pos_of_nonneg hy (sq_nonneg A)
          exact (hd y hy).sub ((hd _ hy2).comp_add_const y (A ^ 2))
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
          (fun y hy => (hd2 y hy).continuousAt.continuousWithinAt)
          (fun y hy => (hd2 y (interior_subset hy)).hasDerivWithinAt) fun y hy => ?_
        have hy0 : 0 < y := interior_subset hy
        have h2 : (√(y + A ^ 2) ^ 5)⁻¹ ≤ (√y ^ 5)⁻¹ := inv_anti₀ (pow_pos (sqrt_pos.2 hy0) 5)
          (pow_le_pow_left₀ (sqrt_nonneg _)
            (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg A))) 5)
        linarith
      exact hanti hp (hp.trans_le hpq) hpq
    exact h1 hs0 hst
  have hxu : ‖x‖ ≤ u := (le_max_left _ _).trans hru
  have e : lindhardFactor κ A s • x - lindhardFactor κ A t • y
      = lindhardFactor κ A t • (x - y)
        + (lindhardFactor κ A s - lindhardFactor κ A t) • x := by
    module
  have hfinal : 4 * κ * (u ^ 3)⁻¹ ≤ 4 * κ / a * (a ^ 2 + ζ ^ 2)⁻¹ := by
    have hau : a ≤ u := (le_max_right _ _).trans hru
    have h1 : a ^ 2 + ζ ^ 2 ≤ u ^ 2 := by
      rw [sq_sqrt hs0.le]
      exact add_le_add (pow_le_pow_left₀ ha.le (le_max_right _ _) 2) le_rfl
    have h2 : a * (a ^ 2 + ζ ^ 2) ≤ u ^ 3 := by
      rw [pow_succ' u 2]
      exact mul_le_mul hau h1 (by positivity) hu0.le
    have h3 := inv_anti₀ (mul_pos ha (by positivity)) h2
    rw [mul_inv] at h3
    refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg zero_le_four hκ)).trans_eq ?_
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfinal (norm_nonneg _))
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_of_nonneg (lindhardFactor_nonneg hκ ht0), norm_of_nonneg hmono]
  refine (add_le_add (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
    (mul_le_mul hsub hxu (norm_nonneg _) (mul_nonneg hκ (by positivity)))).trans_eq ?_
  have := hu0.ne'
  field_simp
  ring

variable [CompleteSpace E]

private theorem summable_atomForce (hκ : 0 ≤ κ) (ha : 0 < a) (hd : 0 < d) (x : E) (z : ℝ) :
    Summable fun n : ℤ => lindhardFactor κ A (max ‖x‖ a ^ 2 + (z - n * d) ^ 2) • x :=
  Summable.of_norm_bounded ((summable_inv_sq_add_sq ha hd z).mul_left κ)
    fun _ => norm_atomForce_le hκ ha x _

omit [CompleteSpace E] in
/-- The clamped force is bounded. -/
theorem norm_clampedRowForce_le (ha : 0 < a) (hd : 0 < d) :
    ∃ B, ∀ (x : E) (z : ℝ), ‖clampedRowForce κ d A a x z‖ ≤ B := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_inv_sq_add_sq_le ha hd
  refine ⟨|κ| * C, fun x z => ?_⟩
  refine (tsum_of_norm_bounded ((summable_inv_sq_add_sq ha hd z).mul_left |κ|).hasSum
    fun n => ?_).trans ?_
  · have e : ∀ s, ‖lindhardFactor κ A s • x‖ = ‖lindhardFactor |κ| A s • x‖ := fun s => by
      simp only [lindhardFactor, norm_smul, norm_mul, Real.norm_eq_abs, abs_abs]
    rw [e]
    exact norm_atomForce_le (abs_nonneg κ) ha x _
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hC z) (abs_nonneg κ)

/-- The clamped force is Lipschitz in the transverse position, uniformly along the row. -/
theorem lipschitzWith_clampedRowForce (hκ : 0 ≤ κ) (ha : 0 < a) (hd : 0 < d) :
    ∃ K : ℝ≥0, ∀ z, LipschitzWith K fun x : E => clampedRowForce κ d A a x z := by
  obtain ⟨C, hC⟩ := exists_forall_tsum_inv_sq_add_sq_le ha hd
  refine ⟨(4 * κ / a * C).toNNReal, fun z => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, clampedRowForce, clampedRowForce,
    ← (summable_atomForce hκ ha hd x z).tsum_sub (summable_atomForce hκ ha hd y z)]
  have hs := ((summable_inv_sq_add_sq ha hd z).mul_left (4 * κ / a)).mul_right ‖x - y‖
  refine (tsum_of_norm_bounded hs.hasSum fun n => norm_atomForce_sub_le hκ ha x y _).trans ?_
  rw [tsum_mul_right, tsum_mul_left]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hC z)
    (div_nonneg (mul_nonneg zero_le_four hκ) ha.le)).trans (le_coe_toNNReal _)) (norm_nonneg _)

/-- The clamped force is continuous. -/
theorem continuous_clampedRowForce (hκ : 0 ≤ κ) (ha : 0 < a) (hd : 0 < d) :
    Continuous fun p : E × ℝ => clampedRowForce κ d A a p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨C, -, hC⟩ := exists_forall_inv_sq_add_sq_le ha hd (|p.2| + 1)
  have h : ContinuousOn (fun p : E × ℝ => clampedRowForce κ d A a p.1 p.2)
      (univ ×ˢ ball p.2 1) := by
    refine continuousOn_tsum (fun n => ?_)
      ((summable_one_div_one_add_int_sq.mul_left C).mul_left κ) fun n q hq => ?_
    · have hpos : ∀ q : E × ℝ, 0 < max ‖q.1‖ a ^ 2 + (q.2 - n * d) ^ 2 := fun q =>
        add_pos_of_pos_of_nonneg (pow_pos (ha.trans_le (le_max_right _ _)) 2) (sq_nonneg _)
      have hs : Continuous fun q : E × ℝ => max ‖q.1‖ a ^ 2 + (q.2 - n * d) ^ 2 := by fun_prop
      have h1 : Continuous fun q : E × ℝ =>
          (√(max ‖q.1‖ a ^ 2 + (q.2 - n * d) ^ 2) ^ 3)⁻¹ :=
        (hs.sqrt.pow 3).inv₀ fun q => pow_ne_zero 3 (sqrt_pos.2 (hpos q)).ne'
      have h2 : Continuous fun q : E × ℝ =>
          (√(max ‖q.1‖ a ^ 2 + (q.2 - n * d) ^ 2 + A ^ 2) ^ 3)⁻¹ :=
        ((hs.add continuous_const).sqrt.pow 3).inv₀ fun q => pow_ne_zero 3
          (sqrt_pos.2 (add_pos_of_pos_of_nonneg (hpos q) (sq_nonneg A))).ne'
      exact (((h1.sub h2).const_smul κ).smul continuous_fst).continuousOn
    · have hz : |q.2| ≤ |p.2| + 1 := by
        have h1 := mem_ball_iff_norm.1 hq.2
        rw [norm_eq_abs] at h1
        have := abs_sub_abs_le_abs_sub q.2 p.2
        linarith
      exact (norm_atomForce_le hκ ha q.1 _).trans (mul_le_mul_of_nonneg_left (hC _ hz n) hκ)
  exact h.continuousAt ((isOpen_univ.prod isOpen_ball).mem_nhds
    ⟨mem_univ _, mem_ball_self one_pos⟩)

omit [CompleteSpace E] in
theorem periodic_clampedRowForce (x : E) :
    Function.Periodic (clampedRowForce κ d A a x) d := by
  intro z
  rw [clampedRowForce, clampedRowForce, ← (Equiv.addRight (1 : ℤ)).tsum_eq
    fun n : ℤ => lindhardFactor κ A (max ‖x‖ a ^ 2 + (z + d - n * d) ^ 2) • x]
  refine tsum_congr fun n => ?_
  rw [Equiv.coe_addRight, Int.cast_add, Int.cast_one,
    show z + d - ((n : ℝ) + 1) * d = z - n * d by ring]

private theorem integral_lindhardFactor {r : ℝ} (hr : 0 < r) :
    Integrable (fun z => lindhardFactor κ A (r ^ 2 + z ^ 2)) ∧
      ∫ z, lindhardFactor κ A (r ^ 2 + z ^ 2)
        = κ * (2 * (r ^ 2)⁻¹ - 2 * (r ^ 2 + A ^ 2)⁻¹) := by
  have hR : 0 < √(r ^ 2 + A ^ 2) := sqrt_pos.2 (by positivity)
  have e : (fun z => lindhardFactor κ A (r ^ 2 + z ^ 2)) = fun z =>
      κ * ((√(r ^ 2 + z ^ 2) ^ 3)⁻¹ - (√(√(r ^ 2 + A ^ 2) ^ 2 + z ^ 2) ^ 3)⁻¹) := by
    funext z
    rw [lindhardFactor, sq_sqrt (by positivity : 0 ≤ r ^ 2 + A ^ 2), add_right_comm]
  have h1 := integrable_inv_sqrt_cube hr
  have h2 := integrable_inv_sqrt_cube hR
  have h12 : Integrable fun z =>
      (√(r ^ 2 + z ^ 2) ^ 3)⁻¹ - (√(√(r ^ 2 + A ^ 2) ^ 2 + z ^ 2) ^ 3)⁻¹ := h1.sub h2
  rw [e]
  refine ⟨h12.const_mul κ, ?_⟩
  rw [integral_const_mul, integral_sub h1 h2, integral_inv_sqrt_cube hr,
    integral_inv_sqrt_cube hR, sq_sqrt (by positivity : 0 ≤ r ^ 2 + A ^ 2)]

/-- **The average of the force along the row** is radial, `(2κA²/(d r²(r² + A²))) x` with
`r = max ‖x‖ a`. -/
theorem periodAverage_clampedRowForce (hκ : 0 ≤ κ) (ha : 0 < a) (hd : 0 < d) (x : E) :
    periodAverage (clampedRowForce κ d A a) d x
      = (2 * κ * A ^ 2 / (d * (max ‖x‖ a ^ 2 * (max ‖x‖ a ^ 2 + A ^ 2)))) • x := by
  set r := max ‖x‖ a with hr
  have hr0 : 0 < r := ha.trans_le (le_max_right _ _)
  obtain ⟨hi, hv⟩ := integral_lindhardFactor (κ := κ) (A := A) hr0
  have hs : ∀ z : ℝ, Summable fun n : ℤ => lindhardFactor κ A (r ^ 2 + (z - n * d) ^ 2) := by
    intro z
    have hsz : ∀ n : ℤ, 0 < r ^ 2 + (z - n * d) ^ 2 := fun n =>
      add_pos_of_pos_of_nonneg (pow_pos hr0 2) (sq_nonneg _)
    refine Summable.of_nonneg_of_le (fun n => lindhardFactor_nonneg hκ (hsz n)) (fun n => ?_)
      ((summable_inv_sq_add_sq hr0 hd z).mul_left (κ / r))
    refine (lindhardFactor_le hκ _).trans ?_
    set u := √(r ^ 2 + (z - n * d) ^ 2) with hu
    have hru : r ≤ u := le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have hu2 : u ^ 2 = r ^ 2 + (z - n * d) ^ 2 := sq_sqrt (hsz n).le
    have h : r * u ^ 2 ≤ u ^ 3 := by
      rw [pow_succ' u 2]
      exact mul_le_mul_of_nonneg_right hru (sq_nonneg _)
    have h3 := inv_anti₀ (mul_pos hr0 (pow_pos (hr0.trans_le hru) 2)) h
    rw [mul_inv, hu2] at h3
    exact (mul_le_mul_of_nonneg_left h3 hκ).trans_eq (by ring)
  have e : ∀ z, clampedRowForce κ d A a x z
      = (∑' n : ℤ, lindhardFactor κ A (r ^ 2 + (z - n * d) ^ 2)) • x := fun z => by
    rw [clampedRowForce, ← hr, (hs z).tsum_smul_const]
  simp only [periodAverage, e]
  rw [intervalIntegral.integral_smul_const,
    integral_tsum_sub_int_mul (h := fun z => lindhardFactor κ A (r ^ 2 + z ^ 2)) hd hi, hv,
    smul_smul]
  congr 1
  have := hd.ne'
  have := hr0.ne'
  have : r ^ 2 + A ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (pow_pos hr0 2) (sq_nonneg A)).ne'
  field_simp
  ring

/-! ### The force is the gradient of the potential -/

omit [CompleteSpace E] in
private theorem hasFDerivAt_atom {y : E} (hy : y ≠ 0) (κ A ζ : ℝ) :
    HasFDerivAt (fun y : E => lindhardInteraction κ A (√(‖y‖ ^ 2 + ζ ^ 2)))
      (-(innerSL ℝ (lindhardFactor κ A (‖y‖ ^ 2 + ζ ^ 2) • y))) y := by
  have hs : 0 < ‖y‖ ^ 2 + ζ ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.2 hy) 2) (sq_nonneg _)
  have hsA : 0 < ‖y‖ ^ 2 + ζ ^ 2 + A ^ 2 := add_pos_of_pos_of_nonneg hs (sq_nonneg A)
  have e : (fun y : E => lindhardInteraction κ A (√(‖y‖ ^ 2 + ζ ^ 2)))
      = fun y : E => κ * ((√(‖y‖ ^ 2 + ζ ^ 2))⁻¹ - (√(‖y‖ ^ 2 + ζ ^ 2 + A ^ 2))⁻¹) := by
    funext y
    rw [lindhardInteraction, sq_sqrt (by positivity)]
  have hinv : ∀ c : ℝ, 0 < ‖y‖ ^ 2 + c →
      HasFDerivAt (fun y : E => (√(‖y‖ ^ 2 + c))⁻¹)
        (-((√(‖y‖ ^ 2 + c) ^ 3)⁻¹) • innerSL ℝ y) y := by
    intro c hc
    have h0 : √(‖y‖ ^ 2 + c) ≠ 0 := (sqrt_pos.2 hc).ne'
    have h := (hasDerivAt_inv h0).comp_hasFDerivAt y
      (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const c).sqrt hc.ne')
    refine h.congr_fderiv ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    congr 1
    rw [Nat.cast_ofNat]
    field_simp
  rw [e]
  have h1 := hinv (ζ ^ 2) hs
  have h2 := hinv (ζ ^ 2 + A ^ 2) (by rwa [← add_assoc])
  simp only [← add_assoc] at h2
  refine ((h1.sub h2).const_mul κ).congr_fderiv ?_
  rw [smul_sub, smul_smul, smul_smul, ← sub_smul, map_smulₛₗ, ← neg_smul]
  congr 1
  rw [RCLike.conj_to_real, lindhardFactor]
  ring

private theorem lindhardInteraction_le (hκ : 0 ≤ κ) {r : ℝ} (hr : 0 < r) :
    0 ≤ lindhardInteraction κ A r ∧ lindhardInteraction κ A r ≤ κ * A ^ 2 / (2 * r ^ 3) := by
  set R := √(r ^ 2 + A ^ 2) with hR
  have hrR : r ≤ R := le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg A))
  have hR0 : 0 < R := hr.trans_le hrR
  refine ⟨mul_nonneg hκ (sub_nonneg.2 (inv_anti₀ hr hrR)), ?_⟩
  have e : r⁻¹ - R⁻¹ = A ^ 2 / (r * R * (R + r)) := by
    have h2 : R ^ 2 = r ^ 2 + A ^ 2 := sq_sqrt (by positivity)
    have := hr.ne'
    have := hR0.ne'
    have : R + r ≠ 0 := (add_pos hR0 hr).ne'
    field_simp
    linear_combination h2
  have h3 : 2 * r ^ 3 ≤ r * R * (R + r) := by
    have h4 : r * r ≤ r * R := mul_le_mul_of_nonneg_left hrR hr.le
    have h5 : 2 * r ≤ R + r := by linarith
    refine le_trans (le_of_eq (by ring)) (mul_le_mul h4 h5 (by positivity) (by positivity))
  rw [lindhardInteraction, ← hR, e, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h3) hκ

/-- **The force of the row is minus the transverse gradient of its potential**, off the row. -/
theorem hasFDerivAt_rowPotential (hκ : 0 ≤ κ) (hd : 0 < d) {x : E} (hx : x ≠ 0) (A z : ℝ) :
    HasFDerivAt (fun y : E => rowPotential (lindhardInteraction κ A) d ‖y‖ z)
      (-(innerSL ℝ (rowForce κ d A x z))) x := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  set a := ‖x‖ / 2 with ha
  have ha0 : 0 < a := by positivity
  have hball : ∀ y ∈ ball x a, a ≤ ‖y‖ := by
    intro y hy
    have h1 := mem_ball_iff_norm.1 hy
    have h2 := norm_sub_norm_le x y
    rw [norm_sub_rev] at h2
    linarith
  have hne : ∀ y ∈ ball x a, y ≠ 0 := fun y hy => norm_pos_iff.1 (ha0.trans_le (hball y hy))
  have hsum : Summable fun n : ℤ => lindhardInteraction κ A (√(‖x‖ ^ 2 + (z - n * d) ^ 2)) := by
    have hpos : ∀ n : ℤ, 0 < √(‖x‖ ^ 2 + (z - n * d) ^ 2) := fun n =>
      sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hx0 2) (sq_nonneg _))
    refine Summable.of_nonneg_of_le (fun n => (lindhardInteraction_le hκ (hpos n)).1)
      (fun n => (lindhardInteraction_le hκ (hpos n)).2.trans ?_)
      ((summable_inv_sq_add_sq hx0 hd z).mul_left (κ * A ^ 2 / (2 * ‖x‖)))
    set u := √(‖x‖ ^ 2 + (z - n * d) ^ 2) with hu
    have hxu : ‖x‖ ≤ u := le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have hu2 : u ^ 2 = ‖x‖ ^ 2 + (z - n * d) ^ 2 := sq_sqrt (by positivity)
    have h : ‖x‖ * u ^ 2 ≤ u ^ 3 := by
      rw [pow_succ' u 2]
      exact mul_le_mul_of_nonneg_right hxu (sq_nonneg _)
    rw [← hu2, ← div_eq_mul_inv, div_div, mul_assoc]
    exact div_le_div_of_nonneg_left (mul_nonneg hκ (sq_nonneg _))
      (mul_pos two_pos (mul_pos hx0 (pow_pos (hpos n) 2)))
      (mul_le_mul_of_nonneg_left h zero_le_two)
  have h := hasFDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
    (f := fun (n : ℤ) (y : E) => lindhardInteraction κ A (√(‖y‖ ^ 2 + (z - n * d) ^ 2)))
    (f' := fun (n : ℤ) (y : E) =>
      -(innerSL ℝ (lindhardFactor κ A (‖y‖ ^ 2 + (z - n * d) ^ 2) • y)))
    (u := fun n : ℤ => κ * (a ^ 2 + (z - n * d) ^ 2)⁻¹) (s := ball x a)
    ((summable_inv_sq_add_sq ha0 hd z).mul_left κ) isOpen_ball (convex_ball x a).isPreconnected
    (fun n y hy => hasFDerivAt_atom (hne y hy) κ A _)
    (fun n y hy => by
      rw [norm_neg, innerSL_apply_norm]
      have h1 := norm_atomForce_le (A := A) hκ ha0 y (z - n * d)
      rwa [max_eq_left (hball y hy)] at h1)
    (mem_ball_self ha0) hsum (mem_ball_self ha0)
  refine h.congr_fderiv ?_
  have hs : Summable fun n : ℤ => lindhardFactor κ A (‖x‖ ^ 2 + (z - n * d) ^ 2) • x := by
    have h1 := summable_atomForce (A := A) hκ ha0 hd x z
    rwa [max_eq_left (show a ≤ ‖x‖ by linarith)] at h1
  rw [tsum_neg, rowForce]
  exact congrArg Neg.neg ((innerSL ℝ : E →L⋆[ℝ] E →L[ℝ] ℝ).map_tsum hs).symm

end PhysicsMath.AtomicPhysics.StoppingPower
