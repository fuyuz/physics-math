module

public import PhysicsMath.Electromagnetism.Magnetostatics.Inductance
public import PhysicsMath.Mathematics.InverseDistanceExpansion

/-!
# Two currents far from each other

The mutual inductance of two stationary currents at the distance `R` is that of two magnetic
dipoles, `(3 (m₁·n)(m₂·n) - m₁·m₂)/(4πR³)`, up to terms of order `1/R⁴`.

## Physical assumptions
- **Stationary smooth currents** of bounded extent in vacuum, as in `Inductance.lean`.

## Main results
- `abs_mutualInductance_translate_sub_le`
- `tendsto_mutualInductance_translate`

## References
- J. D. Jackson, *Classical Electrodynamics*
-/

@[expose] public section

open MeasureTheory Filter Matrix PhysicsMath.Mathematics
open PhysicsMath.Electromagnetism.Electrostatics PhysicsMath.Electromagnetism.Multipoles
open scoped Real Topology

namespace PhysicsMath.Electromagnetism.Magnetostatics

variable {j k : Space → Space}

/-- The interaction `(3 (m·a)(m'·a) - |a|² m·m')/(4π |a|⁵)` of two dipoles. -/
noncomputable def dipoleCoupling (m m' a : Space) : ℝ :=
  (3 * (m ⬝ᵥ a) * (m' ⬝ᵥ a) - radius a ^ 2 * (m ⬝ᵥ m')) / (4 * π * radius a ^ 5)

private theorem integrable_current_pair (hj : IsStationaryCurrent j) (hk : IsStationaryCurrent k)
    {g : Space × Space → ℝ} (hg : Continuous g) (i : Fin 3) :
    Integrable (fun p : Space × Space => g p * (k p.1 i * j p.2 i)) (volume.prod volume) := by
  refine (hg.mul (((hk.contDiff i).continuous.comp continuous_fst).mul
    ((hj.contDiff i).continuous.comp continuous_snd))).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro
    ((hk.compact_component i).isCompact.prod (hj.compact_component i).isCompact) fun p hp => ?_
  rcases not_and_or.1 hp with h | h
  · rw [Pi.mul_apply, Pi.mul_apply, Function.comp_apply, Function.comp_apply,
      image_eq_zero_of_notMem_tsupport (f := fun y => k y i) h, zero_mul, mul_zero]
  · rw [Pi.mul_apply, Pi.mul_apply, Function.comp_apply, Function.comp_apply,
      image_eq_zero_of_notMem_tsupport (f := fun y => j y i) h, mul_zero, mul_zero]

/-- The double integral of a product of functions of the two variables against the currents. -/
private theorem integral_current_pair (f g : Space → ℝ) (i : Fin 3) :
    ∫ p : Space × Space, f p.1 * g p.2 * (k p.1 i * j p.2 i) ∂(volume.prod volume)
      = (∫ y, f y * k y i) * ∫ z, g z * j z i := by
  rw [← integral_prod_mul]
  congr 1
  funext p
  ring

/-- The expansion of `1/|a + w|` to second order in `w`. -/
private noncomputable def inverseDistanceTaylor (a w : Space) : ℝ :=
  (radius a)⁻¹ - a ⬝ᵥ w / radius a ^ 3
    + (3 * (a ⬝ᵥ w) ^ 2 - radius a ^ 2 * radius w ^ 2) / (2 * radius a ^ 5)

private theorem continuous_inverseDistanceTaylor (a : Space) :
    Continuous fun p : Space × Space => inverseDistanceTaylor a (p.1 - p.2) := by
  have h1 : Continuous fun p : Space × Space => a ⬝ᵥ (p.1 - p.2) := by
    unfold dotProduct
    fun_prop
  have h2 : Continuous fun p : Space × Space => radius (p.1 - p.2) :=
    continuous_radius.comp (continuous_fst.sub continuous_snd)
  exact (continuous_const.sub (h1.div_const _)).add
    (((continuous_const.mul (h1.pow 2)).sub (continuous_const.mul (h2.pow 2))).div_const _)

/-- The mutual inductance of a current and a displaced current as a double integral over the two
currents. -/
private theorem mutualInductance_translate_eq_integral {a : Space}
    (hiK : ∀ i : Fin 3, Integrable
      (fun p : Space × Space => (radius (a + (p.1 - p.2)))⁻¹ * (k p.1 i * j p.2 i))
      (volume.prod volume)) :
    mutualInductance (fun x => k (x - a)) j
      = (4 * π)⁻¹ * ∑ i, ∫ p : Space × Space,
          (radius (a + (p.1 - p.2)))⁻¹ * (k p.1 i * j p.2 i) ∂(volume.prod volume) := by
  set K : Space × Space → ℝ := fun p => (radius (a + (p.1 - p.2)))⁻¹ with hK
  change ∀ i : Fin 3, Integrable (fun p => K p * (k p.1 i * j p.2 i)) (volume.prod volume) at hiK
  change _ = (4 * π)⁻¹ * ∑ i, ∫ p, K p * (k p.1 i * j p.2 i) ∂(volume.prod volume)
  have h1 : mutualInductance (fun x => k (x - a)) j
      = ∫ y, ∑ i, k y i * currentPotential j (y + a) i := by
    rw [mutualInductance, ← integral_add_right_eq_self _ a]
    simp only [add_sub_cancel_right]
  have hA : ∀ (y : Space) (i : Fin 3), k y i * currentPotential j (y + a) i
      = (4 * π)⁻¹ * ∫ z, K (y, z) * (k y i * j z i) := by
    intro y i
    rw [currentPotential_eq_integral, ← integral_const_mul, ← integral_const_mul]
    congr 1
    funext z
    have e : y + a - z = a + (y - z) := by abel
    rw [e]
    simp only [hK, div_eq_mul_inv, mul_inv]
    ring
  have hi : ∀ i : Fin 3, Integrable fun y => ∫ z, K (y, z) * (k y i * j z i) := fun i =>
    (hiK i).integral_prod_left
  rw [h1]
  simp only [hA, ← Finset.mul_sum]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (integral_prod _ (hiK i)).symm
/-- The integral of the expansion against one component of the two currents: only the products of
the first moments remain. -/
private theorem integral_inverseDistanceTaylor_mul_current (hj' : IsStationaryCurrent j)
    (hk' : IsStationaryCurrent k) {a : Space} {r : ℝ} (hr : r = radius a) (hr0 : 0 < r)
    (i : Fin 3) :
    ∫ p : Space × Space, inverseDistanceTaylor a (p.1 - p.2) * (k p.1 i * j p.2 i)
        ∂(volume.prod volume)
      = -(3 / r ^ 5) * ((∑ l, a l * ∫ y, y l * k y i) * ∑ l, a l * ∫ z, z l * j z i)
        + r⁻¹ ^ 3 * ∑ l, (∫ y, y l * k y i) * ∫ z, z l * j z i := by
  have h0j : ∀ i, ∫ z, j z i = 0 := integral_current_eq_zero hj'
  have h0k : ∀ i, ∫ y, k y i = 0 := integral_current_eq_zero hk'
  -- split into products of functions of one variable
  set u : Space → ℝ := fun y => a ⬝ᵥ y with hu
  have huc : Continuous u := by
    rw [hu]
    unfold dotProduct
    fun_prop
  set F : Space → ℝ := fun y => r⁻¹ - u y / r ^ 3
    + (3 * u y ^ 2 - r ^ 2 * radiusSq y) / (2 * r ^ 5) with hF
  set G : Space → ℝ := fun z => u z / r ^ 3
    + (3 * u z ^ 2 - r ^ 2 * radiusSq z) / (2 * r ^ 5) with hG
  have hFc : Continuous F := by
    have := continuous_radiusSq (d := 3)
    rw [hF]
    fun_prop
  have hGc : Continuous G := by
    have := continuous_radiusSq (d := 3)
    rw [hG]
    fun_prop
  have hsplit : ∀ p : Space × Space,
      inverseDistanceTaylor a (p.1 - p.2) * (k p.1 i * j p.2 i)
      = F p.1 * 1 * (k p.1 i * j p.2 i) + 1 * G p.2 * (k p.1 i * j p.2 i)
        + (-(3 / r ^ 5)) * (u p.1 * u p.2 * (k p.1 i * j p.2 i))
        + r⁻¹ ^ 3 * ∑ l, p.1 l * p.2 l * (k p.1 i * j p.2 i) := by
    intro p
    have h1 : a ⬝ᵥ (p.1 - p.2) = u p.1 - u p.2 := dotProduct_sub _ _ _
    have h2 : radius (p.1 - p.2) ^ 2
        = radiusSq p.1 + radiusSq p.2 - 2 * ∑ l, p.1 l * p.2 l := by
      rw [radius_sq]
      simp only [radiusSq, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, Pi.sub_apply]
      exact Finset.sum_congr rfl fun l _ => by ring
    have := hr0.ne'
    rw [← Finset.sum_mul]
    simp only [inverseDistanceTaylor, ← hr, hF, hG, h1, h2]
    field_simp
    ring
  have i1 := integrable_current_pair hj' hk' (g := fun p => F p.1 * 1)
    ((hFc.comp continuous_fst).mul continuous_const) i
  have i2 := integrable_current_pair hj' hk' (g := fun p => 1 * G p.2)
    (continuous_const.mul (hGc.comp continuous_snd)) i
  have i3 := integrable_current_pair hj' hk' (g := fun p => u p.1 * u p.2)
    ((huc.comp continuous_fst).mul (huc.comp continuous_snd)) i
  have i4 : ∀ l : Fin 3, Integrable
      (fun p : Space × Space => p.1 l * p.2 l * (k p.1 i * j p.2 i))
      (volume.prod volume) := fun l =>
    integrable_current_pair hj' hk' (g := fun p => p.1 l * p.2 l)
      (((continuous_apply l).comp continuous_fst).mul
        ((continuous_apply l).comp continuous_snd)) i
  have i4' := integrable_finsetSum Finset.univ fun l _ => i4 l
  have i12 : Integrable (fun p : Space × Space => F p.1 * 1 * (k p.1 i * j p.2 i)
      + 1 * G p.2 * (k p.1 i * j p.2 i)) (volume.prod volume) := i1.add i2
  have i123 : Integrable (fun p : Space × Space => F p.1 * 1 * (k p.1 i * j p.2 i)
      + 1 * G p.2 * (k p.1 i * j p.2 i)
      + (-(3 / r ^ 5)) * (u p.1 * u p.2 * (k p.1 i * j p.2 i))) (volume.prod volume) :=
    i12.add (i3.const_mul _)
  have hmom : ∀ (m : Space → Space), IsStationaryCurrent m →
      ∫ y, u y * m y i = ∑ l, a l * ∫ y, y l * m y i := by
    intro m hm
    have h1 : ∀ y : Space, u y * m y i = ∑ l, a l * (y l * m y i) := fun y => by
      simp only [hu, dotProduct, Finset.sum_mul, mul_assoc]
    simp only [h1]
    rw [integral_finsetSum _ fun l _ => (hm.integrable_mul (continuous_apply l) i).const_mul _]
    simp only [integral_const_mul]
  simp only [hsplit]
  rw [integral_add i123 (i4'.const_mul _), integral_add i12 (i3.const_mul _),
    integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun l _ => i4 l, integral_current_pair F (fun _ => 1),
    integral_current_pair (fun _ => 1) G, integral_current_pair u u]
  simp only [one_mul, h0j, h0k, mul_zero, zero_mul, zero_add, hmom k hk', hmom j hj']
  congr 2
  exact Finset.sum_congr rfl fun l _ => integral_current_pair (fun y => y l) (fun y => y l) i

/-- The dipole interaction of the magnetic moments is the integral of the second-order expansion
against the two currents. -/
private theorem dipoleCoupling_eq_integral (hj' : IsStationaryCurrent j)
    (hk' : IsStationaryCurrent k) {a : Space} (hr0 : 0 < radius a) :
    dipoleCoupling (magneticMoment k) (magneticMoment j) a
      = (4 * π)⁻¹ * ∑ i, ∫ p : Space × Space,
          inverseDistanceTaylor a (p.1 - p.2) * (k p.1 i * j p.2 i) ∂(volume.prod volume) := by
  set r := radius a with hr
  set M : Fin 3 → Fin 3 → ℝ := fun l i => ∫ y, y l * k y i with hM
  set N : Fin 3 → Fin 3 → ℝ := fun l i => ∫ y, y l * j y i with hN
  have hterm : ∀ (i : Fin 3), ∫ p : Space × Space,
      inverseDistanceTaylor a (p.1 - p.2) * (k p.1 i * j p.2 i) ∂(volume.prod volume)
        = -(3 / r ^ 5) * ((∑ l, a l * M l i) * ∑ l, a l * N l i)
          + r⁻¹ ^ 3 * ∑ l, M l i * N l i := fun i =>
    integral_inverseDistanceTaylor_mul_current hj' hk' hr hr0 i
  have hMm : ∀ l i, M l i = !![0, magneticMoment k 2, -magneticMoment k 1;
      -magneticMoment k 2, 0, magneticMoment k 0;
      magneticMoment k 1, -magneticMoment k 0, 0] l i := fun l i => by
    rw [← integral_coordinate_mul_current hk', of_apply]
  have hNm : ∀ l i, N l i = !![0, magneticMoment j 2, -magneticMoment j 1;
      -magneticMoment j 2, 0, magneticMoment j 0;
      magneticMoment j 1, -magneticMoment j 0, 0] l i := fun l i => by
    rw [← integral_coordinate_mul_current hj', of_apply]
  simp only [hterm, hMm, hNm, dipoleCoupling, ← hr]
  have ha2 : r ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
    rw [hr, radius_sq, radiusSq, Fin.sum_univ_three]
  have := hr0.ne'
  have := Real.pi_ne_zero
  simp only [dotProduct, Fin.sum_univ_three, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val, cons_val_fin_one, empty_val']
  field_simp
  linear_combination (-3 * (magneticMoment k 0 * magneticMoment j 0
    + magneticMoment k 1 * magneticMoment j 1
    + magneticMoment k 2 * magneticMoment j 2)) * ha2
/-- **The coupling of two distant currents** is the dipole interaction of their magnetic moments:
for currents inside balls of radius `s` and a distance `|a| ≥ 8s`, the error is `O(1/|a|⁴)`. -/
theorem abs_mutualInductance_translate_sub_le (hj : SmoothCurrent j) (hk : SmoothCurrent k)
    {s : ℝ} (hs : 0 < s) (hjs : ∀ y, s < radius y → j y = 0)
    (hks : ∀ y, s < radius y → k y = 0) {a : Space} (ha : 8 * s ≤ radius a) :
    |mutualInductance (fun x => k (x - a)) j
        - dipoleCoupling (magneticMoment k) (magneticMoment j) a|
      ≤ (4 * π)⁻¹ * (320 * s ^ 3 / radius a ^ 4)
        * ∑ i, (∫ y, |k y i|) * ∫ z, |j z i| := by
  have hj' := hj.toIsStationaryCurrent
  have hk' := hk.toIsStationaryCurrent
  set r := radius a with hr
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) ha
  have ha0 : a ≠ 0 := fun h => by
    rw [hr, h, radius_eq_zero.2 rfl] at hr0
    exact lt_irrefl _ hr0
  set T : Space × Space → ℝ := fun p => inverseDistanceTaylor a (p.1 - p.2) with hT
  have hTc : Continuous T := continuous_inverseDistanceTaylor a
  -- near the supports the distance does not vanish
  have hsupp : ∀ (p : Space × Space) (i : Fin 3), k p.1 i * j p.2 i ≠ 0 →
      radius (p.1 - p.2) ≤ 2 * s := by
    intro p i h
    have h1 : radius p.1 ≤ s := not_lt.1 fun hlt => h (by rw [hks _ hlt, Pi.zero_apply, zero_mul])
    have h2 : radius p.2 ≤ s := not_lt.1 fun hlt => h (by rw [hjs _ hlt, Pi.zero_apply, mul_zero])
    have h3 := radius_add_le p.1 (-p.2)
    rw [← sub_eq_add_neg, radius_neg] at h3
    linarith
  have hw4 : ∀ (p : Space × Space) (i : Fin 3), k p.1 i * j p.2 i ≠ 0 →
      radius (p.1 - p.2) ≤ r / 4 := fun p i h => (hsupp p i h).trans (by linarith)
  set K : Space × Space → ℝ := fun p => (radius (a + (p.1 - p.2)))⁻¹ with hK
  have hbound : ∀ (p : Space × Space) (i : Fin 3),
      ‖(K p - T p) * (k p.1 i * j p.2 i)‖ ≤ 320 * s ^ 3 / r ^ 4 * ‖k p.1 i * j p.2 i‖ := by
    intro p i
    rw [norm_mul]
    rcases eq_or_ne (k p.1 i * j p.2 i) 0 with h | h
    · rw [h, norm_zero, mul_zero, mul_zero]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 := abs_inv_radius_add_sub_le ha0 (hw4 p i h)
    rw [← hr] at h1
    rw [Real.norm_eq_abs]
    refine h1.trans (div_le_div_of_nonneg_right ?_ (pow_nonneg hr0.le 4))
    have h2 := pow_le_pow_left₀ (radius_nonneg _) (hsupp p i h) 3
    nlinarith
  have hcur : ∀ i : Fin 3,
      Integrable (fun p : Space × Space => k p.1 i * j p.2 i) (volume.prod volume) := fun i => by
    simpa only [one_mul] using integrable_current_pair hj' hk' (g := fun _ => 1)
      continuous_const i
  have hiT : ∀ i : Fin 3, Integrable
      (fun p : Space × Space => T p * (k p.1 i * j p.2 i)) (volume.prod volume) := fun i =>
    integrable_current_pair hj' hk' hTc i
  have hKm : Measurable K := by
    rw [hK]
    exact ((continuous_radius.comp (continuous_const.add
      (continuous_fst.sub continuous_snd))).measurable).inv
  have hiE : ∀ i : Fin 3, Integrable
      (fun p : Space × Space => (K p - T p) * (k p.1 i * j p.2 i)) (volume.prod volume) := fun i =>
    ((hcur i).norm.const_mul (320 * s ^ 3 / r ^ 4)).mono'
      ((hKm.sub hTc.measurable).aestronglyMeasurable.mul (hcur i).aestronglyMeasurable)
      (ae_of_all _ fun p => hbound p i)
  have hiK : ∀ i : Fin 3, Integrable
      (fun p : Space × Space => K p * (k p.1 i * j p.2 i)) (volume.prod volume) := fun i => by
    refine ((hiE i).add (hiT i)).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply]
    ring
  have hL : mutualInductance (fun x => k (x - a)) j
      = (4 * π)⁻¹ * ∑ i, ∫ p, K p * (k p.1 i * j p.2 i) ∂(volume.prod volume) :=
    mutualInductance_translate_eq_integral hiK
  have hD : dipoleCoupling (magneticMoment k) (magneticMoment j) a
      = (4 * π)⁻¹ * ∑ i, ∫ p, T p * (k p.1 i * j p.2 i) ∂(volume.prod volume) :=
    dipoleCoupling_eq_integral hj' hk' hr0
  have hdiff : ∀ i : Fin 3, (∫ p, K p * (k p.1 i * j p.2 i) ∂(volume.prod volume))
      - ∫ p, T p * (k p.1 i * j p.2 i) ∂(volume.prod volume)
      = ∫ p, (K p - T p) * (k p.1 i * j p.2 i) ∂(volume.prod volume) := by
    intro i
    rw [← integral_sub (hiK i) (hiT i)]
    simp only [sub_mul]
  rw [hL, hD, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (by positivity : 0 < (4 * π)⁻¹), mul_assoc, Finset.mul_sum (s := Finset.univ)
      (a := 320 * s ^ 3 / r ^ 4)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) (by positivity)
  rw [hdiff, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hcur i).norm.const_mul _)
    (ae_of_all _ fun p => hbound p i)).trans_eq ?_
  rw [integral_const_mul]
  simp only [norm_mul, Real.norm_eq_abs]
  rw [← integral_prod_mul]

/-- In the direction `n` the coupling falls off like `1/R³` with the dipole interaction. -/
theorem tendsto_mutualInductance_translate (hj : SmoothCurrent j) (hk : SmoothCurrent k)
    {n : Space} (hn : radius n = 1) :
    Tendsto (fun R : ℝ => R ^ 3 * mutualInductance (fun x => k (x - R • n)) j) atTop
      (𝓝 (dipoleCoupling (magneticMoment k) (magneticMoment j) n)) := by
  -- a common radius of the supports
  have hsup : ∀ m : Space → Space, IsStationaryCurrent m →
      ∃ s, 0 < s ∧ ∀ y, s < radius y → m y = 0 := by
    intro m hm
    obtain ⟨C, hC⟩ := hm.compact.isCompact.exists_bound_of_continuousOn
      (continuous_radius (d := 3)).continuousOn
    refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun y hy => ?_⟩
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    exact not_lt.2 (((Real.le_norm_self _).trans (hC y h)).trans (le_max_left _ _)) hy
  obtain ⟨s₁, hs₁, h1⟩ := hsup j hj.toIsStationaryCurrent
  obtain ⟨s₂, -, h2⟩ := hsup k hk.toIsStationaryCurrent
  set s := max s₁ s₂ with hs
  have hs0 : 0 < s := lt_of_lt_of_le hs₁ (le_max_left _ _)
  set C : ℝ := (4 * π)⁻¹ * (320 * s ^ 3) * ∑ i, (∫ y, |k y i|) * ∫ z, |j z i| with hC
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_const_nhds.div_atTop (a := C) tendsto_id)
  filter_upwards [eventually_ge_atTop (8 * s), eventually_gt_atTop 0] with R hR hR0
  have hrad : radius (R • n) = R := by rw [radius_smul, abs_of_pos hR0, hn, mul_one]
  have h := abs_mutualInductance_translate_sub_le hj hk hs0
    (fun y hy => h1 y ((le_max_left _ _).trans_lt hy))
    (fun y hy => h2 y ((le_max_right _ _).trans_lt hy)) (a := R • n) (hR.trans_eq hrad.symm)
  have hd : dipoleCoupling (magneticMoment k) (magneticMoment j) (R • n)
      = dipoleCoupling (magneticMoment k) (magneticMoment j) n / R ^ 3 := by
    have := hR0.ne'
    simp only [dipoleCoupling, dotProduct_smul, smul_eq_mul, hrad, hn]
    field_simp
  rw [hrad, hd] at h
  have h3 : R ^ 3 * mutualInductance (fun x => k (x - R • n)) j
      - dipoleCoupling (magneticMoment k) (magneticMoment j) n
      = R ^ 3 * (mutualInductance (fun x => k (x - R • n)) j
        - dipoleCoupling (magneticMoment k) (magneticMoment j) n / R ^ 3) := by
    have := hR0.ne'
    field_simp
  rw [Real.dist_eq, h3, abs_mul, abs_of_pos (pow_pos hR0 3), id_eq]
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hR0.le 3)).trans_eq ?_
  have := hR0.ne'
  simp only [hC]
  field_simp

end PhysicsMath.Electromagnetism.Magnetostatics
