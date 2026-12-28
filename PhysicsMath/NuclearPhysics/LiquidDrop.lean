module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The liquid drop model of the nucleus

The binding energy of a nucleus with `A` nucleons, `Z` of them protons, is modelled by the mass
formula of von Weizsäcker,

`B(A, Z) = a_v A - a_s A^{2/3} - a_c Z²/A^{1/3} - a_a (A - 2Z)²/A`:

volume, surface, Coulomb repulsion and asymmetry. `A` and `Z` are real numbers here.

## Physical assumptions
- The mass formula, with positive coefficients, is an **input that describes a model**.

## Main definitions
- `LiquidDrop`, `LiquidDrop.binding`, `LiquidDrop.stableCharge`, `LiquidDrop.perNucleon`

## Main results
- `binding_le_stableCharge`: the line of stability, `Z* = (A/2)/(1 + (a_c/4a_a) A^{2/3})`
- `tendsto_stableCharge_div`, `stableCharge_lt_half`: light nuclei have `Z = A/2`, heavy ones
  have more neutrons
- `existsUnique_maxOn_perNucleon`: for `a_s² a_c < a_a³` **the energy per nucleon has exactly one
  maximum**; `example_not_exists_maxOn` shows that some such condition is needed
- `fusion_releases_energy`, `fission_releases_energy`
- `fission_iff`: division into two equal parts releases energy exactly if
  `Z²/A > (a_s/a_c)(2^{1/3} - 1)/(1 - 2^{-2/3})`
- `iron_peak`: with measured coefficients the maximum lies between `A = 55` and `A = 70`

## Not covered
Pairing and shell corrections (see `ShellModel.lean`); deformations, and therefore the barrier
of fission and the condition of Bohr and Wheeler; whole numbers of nucleons.

## References
- C. F. von Weizsäcker, *Zur Theorie der Kernmassen*, Z. Phys. **96**, 431 (1935)
- N. Bohr, J. A. Wheeler, *The mechanism of nuclear fission*, Phys. Rev. **56**, 426 (1939)
-/

@[expose] public section

open Set Filter Topology Real

namespace PhysicsMath.NuclearPhysics

/-- The coefficients of the mass formula. -/
structure LiquidDrop where
  /-- Volume energy per nucleon. -/
  volume : ℝ
  /-- Surface coefficient. -/
  surface : ℝ
  /-- Coulomb coefficient. -/
  coulomb : ℝ
  /-- Asymmetry coefficient. -/
  asymmetry : ℝ
  /-- Positivity of the volume coefficient. -/
  volume_pos : 0 < volume
  /-- Positivity of the surface coefficient. -/
  surface_pos : 0 < surface
  /-- Positivity of the Coulomb coefficient. -/
  coulomb_pos : 0 < coulomb
  /-- Positivity of the asymmetry coefficient. -/
  asymmetry_pos : 0 < asymmetry

namespace LiquidDrop

variable (d : LiquidDrop) {A Z : ℝ}

/-- The **binding energy** `B(A, Z)` of the mass formula, for `A > 0`. -/
noncomputable def binding (A Z : ℝ) : ℝ :=
  d.volume * A - d.surface * A ^ (2 / 3 : ℝ) - d.coulomb * Z ^ 2 / A ^ (1 / 3 : ℝ)
    - d.asymmetry * (A - 2 * Z) ^ 2 / A

/-- The number of protons `Z* = (A/2)/(1 + (a_c/4a_a) A^{2/3})` with the largest binding energy. -/
noncomputable def stableCharge (A : ℝ) : ℝ :=
  A / 2 / (1 + d.coulomb / (4 * d.asymmetry) * A ^ (2 / 3 : ℝ))

/-- The energy per nucleon on the line of stability, as a function of `t = A^{1/3}`. -/
noncomputable def profile (t : ℝ) : ℝ :=
  d.volume - d.surface / t
    - d.coulomb * d.asymmetry * t ^ 2 / (4 * d.asymmetry + d.coulomb * t ^ 2)

/-- The **binding energy per nucleon** on the line of stability. -/
noncomputable def perNucleon (A : ℝ) : ℝ := d.binding A (d.stableCharge A) / A

private theorem cube_rpow {t : ℝ} (ht : 0 ≤ t) :
    (t ^ 3) ^ (1 / 3 : ℝ) = t ∧ (t ^ 3) ^ (2 / 3 : ℝ) = t ^ 2 := by
  rw [← rpow_natCast t 3, ← rpow_mul ht, ← rpow_mul ht]
  norm_num

private theorem root_pos (hA : 0 < A) : 0 < A ^ (1 / 3 : ℝ) ∧ (A ^ (1 / 3 : ℝ)) ^ 3 = A := by
  refine ⟨rpow_pos_of_pos hA _, ?_⟩
  rw [← rpow_natCast, ← rpow_mul hA.le]
  norm_num

/-- The difference to the largest binding energy is a square. -/
theorem binding_stableCharge_sub (hA : 0 < A) (Z : ℝ) :
    d.binding A (d.stableCharge A) - d.binding A Z
      = (d.coulomb / A ^ (1 / 3 : ℝ) + 4 * d.asymmetry / A) * (Z - d.stableCharge A) ^ 2 := by
  obtain ⟨ht, e⟩ := root_pos hA
  set t := A ^ (1 / 3 : ℝ) with htd
  have h23 : A ^ (2 / 3 : ℝ) = t ^ 2 := by
    rw [← e]
    exact (cube_rpow ht.le).2
  have := d.coulomb_pos
  have := d.asymmetry_pos
  have h1 : (4 * d.asymmetry + d.coulomb * t ^ 2) ≠ 0 := by positivity
  rw [binding, binding, stableCharge, h23, ← htd, ← e]
  field_simp
  ring

/-- **The line of stability**: for given `A` the binding energy is largest at `Z = Z*`, and only
there. -/
theorem binding_le_stableCharge (hA : 0 < A) (Z : ℝ) :
    d.binding A Z ≤ d.binding A (d.stableCharge A) ∧
      (d.binding A Z = d.binding A (d.stableCharge A) ↔ Z = d.stableCharge A) := by
  have := d.coulomb_pos
  have := d.asymmetry_pos
  have := (root_pos hA).1
  have pos : 0 < d.coulomb / A ^ (1 / 3 : ℝ) + 4 * d.asymmetry / A := by positivity
  have e := d.binding_stableCharge_sub hA Z
  refine ⟨sub_nonneg.1 (e ▸ mul_nonneg pos.le (sq_nonneg _)), ?_⟩
  rw [eq_comm, ← sub_eq_zero, e, mul_eq_zero, or_iff_right pos.ne', sq_eq_zero_iff, sub_eq_zero]

/-- **Heavy nuclei have more neutrons than protons**: `Z* < A/2`. -/
theorem stableCharge_lt_half (hA : 0 < A) : d.stableCharge A < A / 2 := by
  have := d.coulomb_pos
  have := d.asymmetry_pos
  have : 0 < A ^ (2 / 3 : ℝ) := rpow_pos_of_pos hA _
  exact div_lt_self (by positivity) (lt_add_of_pos_right _ (by positivity))

/-- **Light nuclei have as many protons as neutrons**: `Z*/A → 1/2` for `A → 0`. -/
theorem tendsto_stableCharge_div :
    Tendsto (fun A => d.stableCharge A / A) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  set f : ℝ → ℝ := fun A => 1 / 2 / (1 + d.coulomb / (4 * d.asymmetry) * A ^ (2 / 3 : ℝ))
  have hf : ContinuousAt f 0 :=
    continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul
      (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))))) (by
        rw [zero_rpow (by norm_num), mul_zero, add_zero]
        exact one_ne_zero)
  have f0 : f 0 = 1 / 2 := by
    simp only [f]
    rw [zero_rpow (by norm_num), mul_zero, add_zero, div_one]
  refine (f0 ▸ hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with A hA
  have : A ≠ 0 := (mem_Ioi.1 hA).ne'
  simp only [f, stableCharge]
  field_simp

/-- The energy per nucleon in terms of `t = A^{1/3}`. -/
theorem perNucleon_eq_profile (hA : 0 < A) : d.perNucleon A = d.profile (A ^ (1 / 3 : ℝ)) := by
  obtain ⟨ht, e⟩ := root_pos hA
  set t := A ^ (1 / 3 : ℝ) with htd
  have h23 : A ^ (2 / 3 : ℝ) = t ^ 2 := by
    rw [← e]
    exact (cube_rpow ht.le).2
  have := d.coulomb_pos
  have := d.asymmetry_pos
  have h1 : (4 * d.asymmetry + d.coulomb * t ^ 2) ≠ 0 := by positivity
  rw [perNucleon, binding, stableCharge, profile, h23, ← htd, ← e]
  field_simp
  ring

/-! ### The maximum of the energy per nucleon

The derivative of `profile` has the sign of `h(t) - K`, with `h(t) = (4a_a + a_c t²)²/t³` and
`K = 8a_a²a_c/a_s`; `h` is strictly convex. -/

private noncomputable def shape (t : ℝ) : ℝ := (4 * d.asymmetry + d.coulomb * t ^ 2) ^ 2 / t ^ 3

private noncomputable def level : ℝ := 8 * d.asymmetry ^ 2 * d.coulomb / d.surface

private theorem hasDerivAt_profile {t : ℝ} (ht : 0 < t) :
    HasDerivAt d.profile (d.surface / (4 * d.asymmetry + d.coulomb * t ^ 2) ^ 2 * t
      * (d.shape t - d.level)) t := by
  have := d.coulomb_pos
  have := d.asymmetry_pos
  have := d.surface_pos
  have h1 : (4 * d.asymmetry + d.coulomb * t ^ 2) ≠ 0 := by positivity
  have d2 := hasDerivAt_pow 2 t
  have d3 := (hasDerivAt_const t d.surface).div (hasDerivAt_id t) ht.ne'
  have d4 := (d2.const_mul (d.coulomb * d.asymmetry)).div
    ((d2.const_mul d.coulomb).const_add (4 * d.asymmetry)) h1
  refine ((d3.const_sub d.volume).sub d4).congr_deriv ?_
  simp only [shape, level, id]
  push_cast
  field_simp
  ring

private theorem strictConvexOn_shape : StrictConvexOn ℝ (Ioi 0) d.shape := by
  have := d.coulomb_pos
  have := d.asymmetry_pos
  have e : EqOn (fun t => 16 * d.asymmetry ^ 2 * t ^ (-3 : ℤ)
      + (8 * d.asymmetry * d.coulomb * t ^ (-1 : ℤ) + d.coulomb ^ 2 * t)) d.shape (Ioi 0) := by
    intro t ht
    have : t ≠ 0 := (mem_Ioi.1 ht).ne'
    simp only [shape, zpow_neg]
    norm_num
    field_simp
    ring
  have z3 : StrictConvexOn ℝ (Ioi (0 : ℝ)) fun t => t ^ (-3 : ℤ) :=
    strictConvexOn_zpow (by norm_num) (by norm_num)
  have z1 : ConvexOn ℝ (Ioi (0 : ℝ)) fun t => t ^ (-1 : ℤ) :=
    (strictConvexOn_zpow (by norm_num) (by norm_num)).convexOn
  have z3' : StrictConvexOn ℝ (Ioi (0 : ℝ)) fun t => 16 * d.asymmetry ^ 2 * t ^ (-3 : ℤ) := by
    refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have hc : (0 : ℝ) < 16 * d.asymmetry ^ 2 := by positivity
    have := mul_lt_mul_of_pos_left (z3.2 hx hy hxy ha hb hab) hc
    simp only [smul_eq_mul] at this ⊢
    linear_combination this
  refine StrictConvexOn.congr ?_ e
  exact (z3'.add_convexOn
    ((z1.smul (by positivity : (0 : ℝ) ≤ 8 * d.asymmetry * d.coulomb)).add
      ((convexOn_id (convex_Ioi 0)).smul (sq_nonneg d.coulomb))))

private theorem continuousOn_profile : ContinuousOn d.profile (Ioi 0) := fun _ ht =>
  (d.hasDerivAt_profile ht).continuousAt.continuousWithinAt

/-- On an interval, the sign of `h - K` gives the monotonicity of the profile. -/
private theorem profile_strictMonoOn {s : Set ℝ} (hs : Convex ℝ s) (h0 : s ⊆ Ioi 0)
    (hh : ∀ t ∈ interior s, d.level < d.shape t) : StrictMonoOn d.profile s := by
  refine strictMonoOn_of_deriv_pos hs (d.continuousOn_profile.mono h0) fun t ht => ?_
  have ht0 : 0 < t := h0 (interior_subset ht)
  have := d.coulomb_pos
  have := d.asymmetry_pos
  have := d.surface_pos
  rw [(d.hasDerivAt_profile ht0).deriv]
  exact mul_pos (by positivity) (sub_pos.2 (hh t ht))

private theorem profile_strictAntiOn {s : Set ℝ} (hs : Convex ℝ s) (h0 : s ⊆ Ioi 0)
    (hh : ∀ t ∈ interior s, d.shape t < d.level) : StrictAntiOn d.profile s := by
  refine strictAntiOn_of_deriv_neg hs (d.continuousOn_profile.mono h0) fun t ht => ?_
  have ht0 : 0 < t := h0 (interior_subset ht)
  have := d.coulomb_pos
  have := d.asymmetry_pos
  have := d.surface_pos
  rw [(d.hasDerivAt_profile ht0).deriv]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 (hh t ht))

/-- A maximum is a point with `h = K`. -/
private theorem h_eq_of_isMaxOn {t : ℝ} (ht : 0 < t) (hm : IsMaxOn d.profile (Ioi 0) t) :
    d.shape t = d.level := by
  have := d.coulomb_pos
  have := d.asymmetry_pos
  have := d.surface_pos
  have z := (hm.isLocalMax (Ioi_mem_nhds ht)).hasDerivAt_eq_zero (d.hasDerivAt_profile ht)
  have : 0 < d.surface / (4 * d.asymmetry + d.coulomb * t ^ 2) ^ 2 * t := by positivity
  exact sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left this.ne')

/-- Between two points with `h ≤ K`, `h < K`. -/
private theorem h_lt_of_mem {s t u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo s t) (h1 : d.shape s ≤ d.level)
    (h2 : d.shape t ≤ d.level) : d.shape u < d.level := by
  have ht : 0 < t := hs.trans (hu.1.trans hu.2)
  have hst : s < t := hu.1.trans hu.2
  exact (d.strictConvexOn_shape.lt_on_openSegment (mem_Ioi.2 hs) (mem_Ioi.2 ht) hst.ne
    (by rwa [openSegment_eq_Ioo hst])).trans_le (max_le h1 h2)

private theorem maxOn_unique {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ms : IsMaxOn d.profile (Ioi 0) s) (mt : IsMaxOn d.profile (Ioi 0) t) : s = t := by
  have key : ∀ s t, 0 < s → s < t → IsMaxOn d.profile (Ioi 0) s →
      IsMaxOn d.profile (Ioi 0) t → False := by
    intro s t hs hst ms mt
    have ht := hs.trans hst
    have anti := d.profile_strictAntiOn (convex_Icc s t)
      (fun u hu => hs.trans_le hu.1) fun u hu => by
        rw [interior_Icc] at hu
        exact d.h_lt_of_mem hs hu (d.h_eq_of_isMaxOn hs ms).le (d.h_eq_of_isMaxOn ht mt).le
    have h1 := anti ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst
    exact not_le.2 h1 (mt (mem_Ioi.2 hs))
  rcases lt_trichotomy s t with h' | h' | h'
  · exact (key s t hs h' ms mt).elim
  · exact h'
  · exact (key t s ht h' mt ms).elim

private theorem exists_maxOn (hd : d.surface ^ 2 * d.coulomb < d.asymmetry ^ 3) :
    ∃ t, 0 < t ∧ IsMaxOn d.profile (Ioi 0) t := by
  have hc := d.coulomb_pos
  have ha := d.asymmetry_pos
  have hs := d.surface_pos
  have hv := d.volume_pos
  set L := d.volume - d.asymmetry with hL
  have excess : ∀ t, 0 < t → d.profile t - L
      = 4 * d.asymmetry ^ 2 / (4 * d.asymmetry + d.coulomb * t ^ 2) - d.surface / t := by
    intro t ht
    have h1 : (4 * d.asymmetry + d.coulomb * t ^ 2) ≠ 0 := by positivity
    rw [profile, hL]
    field_simp
    ring
  -- a point where the profile exceeds its limit at infinity
  set t₀ := 2 * d.asymmetry ^ 2 / (d.surface * d.coulomb) with ht₀d
  have ht₀ : 0 < t₀ := by positivity
  have above : L < d.profile t₀ := by
    have h1 : d.surface * (4 * d.asymmetry + d.coulomb * t₀ ^ 2)
        < 4 * d.asymmetry ^ 2 * t₀ := by
      have e : 4 * d.asymmetry ^ 2 * t₀ - d.surface * (4 * d.asymmetry + d.coulomb * t₀ ^ 2)
          = 4 * d.asymmetry * (d.asymmetry ^ 3 - d.surface ^ 2 * d.coulomb)
            / (d.surface * d.coulomb) := by
        rw [ht₀d]
        field_simp
        ring
      have : 0 < d.asymmetry ^ 3 - d.surface ^ 2 * d.coulomb := sub_pos.2 hd
      have : 0 < 4 * d.asymmetry * (d.asymmetry ^ 3 - d.surface ^ 2 * d.coulomb)
          / (d.surface * d.coulomb) := by positivity
      linarith
    rw [← sub_pos, excess t₀ ht₀, sub_pos, div_lt_div_iff₀ ht₀ (by positivity)]
    linarith
  set ε := min t₀ (d.surface / d.asymmetry) with hε
  set T := max t₀ (4 * d.asymmetry ^ 2 / (d.coulomb * d.surface)) with hTd
  have ε0 : 0 < ε := lt_min ht₀ (by positivity)
  have small : ∀ t, 0 < t → t < ε → d.profile t < L := by
    intro t ht h'
    have h1 : d.asymmetry < d.surface / t := by
      rw [lt_div_iff₀ ht, mul_comm]
      exact (lt_div_iff₀ ha).1 (h'.trans_le (min_le_right _ _))
    have h2 : 4 * d.asymmetry ^ 2 / (4 * d.asymmetry + d.coulomb * t ^ 2) ≤ d.asymmetry := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_nonneg ha.le (mul_nonneg hc.le (sq_nonneg t))
      linarith
    have := excess t ht
    linarith
  have large : ∀ t, T < t → d.profile t < L := by
    intro t h'
    have ht : 0 < t := ht₀.trans_le ((le_max_left _ _).trans h'.le)
    have h1 : 4 * d.asymmetry ^ 2 < d.coulomb * d.surface * t := by
      have := (div_lt_iff₀ (mul_pos hc hs)).1 ((le_max_right _ _).trans_lt h')
      linarith
    have h2 : 4 * d.asymmetry ^ 2 / (4 * d.asymmetry + d.coulomb * t ^ 2) < d.surface / t := by
      rw [div_lt_div_iff₀ (by positivity) ht]
      have := mul_lt_mul_of_pos_right h1 ht
      have : 0 ≤ d.surface * (4 * d.asymmetry) := by positivity
      linarith
    have := excess t ht
    linarith
  have sub : Icc ε T ⊆ Ioi 0 := fun t ht => ε0.trans_le ht.1
  have mem₀ : t₀ ∈ Icc ε T := ⟨min_le_left _ _, le_max_left _ _⟩
  obtain ⟨t, ht, hm⟩ := (isCompact_Icc (a := ε) (b := T)).exists_isMaxOn ⟨t₀, mem₀⟩
    (d.continuousOn_profile.mono sub)
  refine ⟨t, sub ht, fun u hu => ?_⟩
  by_cases h' : u ∈ Icc ε T
  · exact hm h'
  have low : d.profile u < L := by
    rw [mem_Icc, not_and_or, not_le, not_le] at h'
    exact h'.elim (small u hu) (large u)
  exact (low.trans (above.trans_le (hm mem₀))).le

/-- **The energy per nucleon along the line of stability has exactly one maximum** if
`a_s² a_c < a_a³`. -/
theorem existsUnique_maxOn_perNucleon (hd : d.surface ^ 2 * d.coulomb < d.asymmetry ^ 3) :
    ∃! A, 0 < A ∧ IsMaxOn d.perNucleon (Ioi 0) A := by
  have cube : ∀ {t : ℝ}, 0 < t → (t ^ 3) ^ (1 / 3 : ℝ) = t := fun ht => (cube_rpow ht.le).1
  have transfer : ∀ t, 0 < t →
      (IsMaxOn d.perNucleon (Ioi 0) (t ^ 3) ↔ IsMaxOn d.profile (Ioi 0) t) := by
    intro t ht
    have e : d.perNucleon (t ^ 3) = d.profile t := by
      rw [d.perNucleon_eq_profile (pow_pos ht 3), cube ht]
    constructor
    · intro m u hu
      have := m (mem_Ioi.2 (pow_pos (mem_Ioi.1 hu) 3))
      rwa [mem_ofPred_eq, e, d.perNucleon_eq_profile (pow_pos (mem_Ioi.1 hu) 3),
        cube (mem_Ioi.1 hu)] at this
    · intro m B hB
      rw [mem_ofPred_eq, e, d.perNucleon_eq_profile hB]
      exact m (mem_Ioi.2 (root_pos hB).1)
  obtain ⟨t, ht, hm⟩ := d.exists_maxOn hd
  refine ⟨t ^ 3, ⟨pow_pos ht 3, (transfer t ht).2 hm⟩, fun B ⟨hB, mB⟩ => ?_⟩
  obtain ⟨hr, e⟩ := root_pos hB
  rw [← e] at mB ⊢
  rw [d.maxOn_unique hr ht ((transfer _ hr).1 mB) hm]

/-- Below the maximum the profile increases strictly, and `h > K` there. -/
private theorem K_lt_h {t s : ℝ} (ht : 0 < t) (hm : IsMaxOn d.profile (Ioi 0) t) (hs : 0 < s)
    (hst : s < t) : d.level < d.shape s := by
  by_contra c
  rw [not_lt] at c
  have anti := d.profile_strictAntiOn (convex_Icc s t)
    (fun u hu => hs.trans_le hu.1) fun u hu => by
      rw [interior_Icc] at hu
      exact d.h_lt_of_mem hs hu c (d.h_eq_of_isMaxOn ht hm).le
  have h1 := anti ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst
  exact not_le.2 h1 (hm (mem_Ioi.2 hs))

/-- **Fusion releases energy**: two nuclei on the line of stability whose sum is not heavier than
the most strongly bound one, `A*`, are less strongly bound than their union. -/
theorem fusion_releases_energy {A₀ A₁ A₂ : ℝ} (h₀ : 0 < A₀)
    (hm : IsMaxOn d.perNucleon (Ioi 0) A₀) (h₁ : 0 < A₁) (h₂ : 0 < A₂) (h : A₁ + A₂ ≤ A₀) :
    d.binding A₁ (d.stableCharge A₁) + d.binding A₂ (d.stableCharge A₂)
      < d.binding (A₁ + A₂) (d.stableCharge (A₁ + A₂)) := by
  obtain ⟨r0, e0⟩ := root_pos h₀
  set t := A₀ ^ (1 / 3 : ℝ) with htd
  have hmt : IsMaxOn d.profile (Ioi 0) t := by
    intro u hu
    have hu3 := pow_pos (mem_Ioi.1 hu) 3
    have := hm (mem_Ioi.2 hu3)
    rwa [mem_ofPred_eq, d.perNucleon_eq_profile hu3, d.perNucleon_eq_profile h₀,
      (cube_rpow (mem_Ioi.1 hu).le).1] at this
  have mono : StrictMonoOn d.profile (Ioc 0 t) :=
    d.profile_strictMonoOn (convex_Ioc 0 t) (fun u hu => hu.1) fun u hu => by
      rw [interior_Ioc] at hu
      exact d.K_lt_h r0 hmt hu.1 hu.2
  have less : ∀ B, 0 < B → B < A₁ + A₂ → d.perNucleon B < d.perNucleon (A₁ + A₂) := by
    intro B hB hlt
    have hS : 0 < A₁ + A₂ := add_pos h₁ h₂
    have le : ∀ C, 0 < C → C ≤ A₀ → C ^ (1 / 3 : ℝ) ∈ Ioc 0 t := fun C hC hCA =>
      ⟨rpow_pos_of_pos hC _, rpow_le_rpow hC.le hCA (by norm_num)⟩
    rw [d.perNucleon_eq_profile hB, d.perNucleon_eq_profile hS]
    exact mono (le B hB (hlt.le.trans h)) (le _ hS h) (rpow_lt_rpow hB.le hlt (by norm_num))
  have l1 := less A₁ h₁ (lt_add_of_pos_right _ h₂)
  have l2 := less A₂ h₂ (lt_add_of_pos_left _ h₁)
  have val : ∀ B, 0 < B → d.binding B (d.stableCharge B) = B * d.perNucleon B := fun B hB => by
    rw [perNucleon, mul_div_cancel₀ _ hB.ne']
  rw [val _ h₁, val _ h₂, val _ (add_pos h₁ h₂), add_mul]
  exact add_lt_add (mul_lt_mul_of_pos_left l1 h₁) (mul_lt_mul_of_pos_left l2 h₂)

/-- **Fission releases energy**: beyond the maximum the energy per nucleon decreases, as long as
`h(A^{1/3}) ≤ K`, that is, up to the minimum that follows the maximum. A nucleus there with
`A ≥ 2A*` is less strongly bound than its two halves. -/
theorem fission_releases_energy {A₀ A : ℝ} (h₀ : 0 < A₀) (hm : IsMaxOn d.perNucleon (Ioi 0) A₀)
    (h : 2 * A₀ ≤ A)
    (hK : (4 * d.asymmetry + d.coulomb * A ^ (2 / 3 : ℝ)) ^ 2 / A
      ≤ 8 * d.asymmetry ^ 2 * d.coulomb / d.surface) :
    d.binding A (d.stableCharge A) < 2 * d.binding (A / 2) (d.stableCharge (A / 2)) := by
  have hA : 0 < A := lt_of_lt_of_le (by positivity) h
  obtain ⟨r0, e0⟩ := root_pos h₀
  obtain ⟨r1, e1⟩ := root_pos hA
  set t := A₀ ^ (1 / 3 : ℝ) with htd
  set u := A ^ (1 / 3 : ℝ) with hud
  have hmt : IsMaxOn d.profile (Ioi 0) t := by
    intro v hv
    have hv3 := pow_pos (mem_Ioi.1 hv) 3
    have := hm (mem_Ioi.2 hv3)
    rwa [mem_ofPred_eq, d.perNucleon_eq_profile hv3, d.perNucleon_eq_profile h₀,
      (cube_rpow (mem_Ioi.1 hv).le).1] at this
  have hu : d.shape u ≤ d.level := by
    have h23 : A ^ (2 / 3 : ℝ) = u ^ 2 := by
      rw [← e1]
      exact (cube_rpow r1.le).2
    rw [shape, level, e1, ← h23]
    exact hK
  have half : 0 < A / 2 := half_pos hA
  have h0half : A₀ ≤ A / 2 := by linarith
  have le1 : t ≤ (A / 2) ^ (1 / 3 : ℝ) := rpow_le_rpow h₀.le h0half (by norm_num)
  have lt1 : (A / 2) ^ (1 / 3 : ℝ) < u := rpow_lt_rpow half.le (half_lt_self hA) (by norm_num)
  have anti : StrictAntiOn d.profile (Icc t u) :=
    d.profile_strictAntiOn (convex_Icc t u) (fun v hv => r0.trans_le hv.1) fun v hv => by
      rw [interior_Icc] at hv
      exact d.h_lt_of_mem r0 hv (d.h_eq_of_isMaxOn r0 hmt).le hu
  have key := anti ⟨le1, lt1.le⟩ ⟨le1.trans lt1.le, le_rfl⟩ lt1
  rw [← d.perNucleon_eq_profile half, hud, ← d.perNucleon_eq_profile hA] at key
  have val : ∀ B, 0 < B → d.binding B (d.stableCharge B) = B * d.perNucleon B := fun B hB => by
    rw [perNucleon, mul_div_cancel₀ _ hB.ne']
  rw [val _ hA, val _ half]
  have := mul_lt_mul_of_pos_left key hA
  linarith

/-- A drop with a large surface energy has no nucleus that is most strongly bound: some
condition as in `existsUnique_maxOn_perNucleon` is needed. -/
theorem example_not_exists_maxOn :
    ¬∃ A, 0 < A ∧ IsMaxOn (⟨1, 10, 1, 1, one_pos, by norm_num, one_pos, one_pos⟩ :
      LiquidDrop).perNucleon (Ioi 0) A := by
  set d : LiquidDrop := ⟨1, 10, 1, 1, one_pos, by norm_num, one_pos, one_pos⟩ with hd
  rintro ⟨A, hA, hm⟩
  obtain ⟨r, e⟩ := root_pos hA
  have hmt : IsMaxOn d.profile (Ioi 0) (A ^ (1 / 3 : ℝ)) := by
    intro v hv
    have hv3 := pow_pos (mem_Ioi.1 hv) 3
    have := hm (mem_Ioi.2 hv3)
    rwa [mem_ofPred_eq, d.perNucleon_eq_profile hv3, d.perNucleon_eq_profile hA,
      (cube_rpow (mem_Ioi.1 hv).le).1] at this
  have eq := d.h_eq_of_isMaxOn r hmt
  set t := A ^ (1 / 3 : ℝ)
  have : d.level < d.shape t := by
    simp only [shape, level, hd]
    rw [lt_div_iff₀ (pow_pos r 3)]
    have h1 : 0 < t ^ 2 - 4 / 5 * t + 8 := by nlinarith [sq_nonneg (t - 2 / 5)]
    nlinarith [mul_pos (pow_pos r 1) h1]
  exact this.ne' eq

/-- **Division into two equal parts releases energy** exactly if
`Z²/A > (a_s/a_c) (2^{1/3} - 1)/(1 - 2^{-2/3})`. -/
theorem fission_iff (hA : 0 < A) (Z : ℝ) :
    d.binding A Z < 2 * d.binding (A / 2) (Z / 2) ↔
      d.surface / d.coulomb * ((2 ^ (1 / 3 : ℝ) - 1) / (1 - 2 ^ (-(2 / 3) : ℝ)))
        < Z ^ 2 / A := by
  obtain ⟨r, e⟩ := root_pos hA
  have hc := d.coulomb_pos
  set t := A ^ (1 / 3 : ℝ) with htd
  set w := (2 : ℝ) ^ (1 / 3 : ℝ) with hwd
  obtain ⟨w0, w3⟩ := root_pos (two_pos (α := ℝ))
  rw [← hwd] at w0 w3
  have w1 : 1 < w := one_lt_rpow one_lt_two (by norm_num)
  have h23 : A ^ (2 / 3 : ℝ) = t ^ 2 := by
    rw [← e]
    exact (cube_rpow r.le).2
  have h1 : (A / 2) ^ (1 / 3 : ℝ) = t / w := by rw [div_rpow hA.le zero_le_two]
  have h2 : (A / 2) ^ (2 / 3 : ℝ) = (t / w) ^ 2 := by
    have : A / 2 = (t / w) ^ 3 := by rw [div_pow, e, w3]
    rw [this]
    exact (cube_rpow (div_nonneg r.le w0.le)).2
  have h3 : (2 : ℝ) ^ (-(2 / 3) : ℝ) = w / 2 := by
    have : (-(2 / 3) : ℝ) = 1 / 3 - 1 := by norm_num
    rw [this, rpow_sub two_pos, rpow_one, ← hwd]
  have w2 : w < 2 := by
    have := rpow_lt_rpow_of_exponent_lt one_lt_two (show (1 / 3 : ℝ) < 1 by norm_num)
    rwa [rpow_one, ← hwd] at this
  have den : 0 < 1 - w / 2 := by linarith
  have diff : 2 * d.binding (A / 2) (Z / 2) - d.binding A Z
      = d.coulomb * (1 - w / 2) * t ^ 2 * (Z ^ 2 / A
        - d.surface / d.coulomb * ((w - 1) / (1 - w / 2))) := by
    have den' : (2 - w) ≠ 0 := by linarith
    have ht3 : A = t ^ 3 := e.symm
    rw [binding, binding, h1, h2, h23, ← htd]
    have w4 : w ^ 3 = 2 := w3
    rw [ht3]
    field_simp
    linear_combination 2 * t ^ 5 * d.surface * w4
  rw [h3, ← sub_pos, diff, ← sub_pos (b := d.surface / d.coulomb * ((w - 1) / (1 - w / 2)))]
  have pos : 0 < d.coulomb * (1 - w / 2) * t ^ 2 := mul_pos (mul_pos hc den) (pow_pos r 2)
  exact mul_pos_iff_of_pos_left pos

/-- The coefficients `15.75, 17.8, 0.711, 23.7` in MeV. -/
noncomputable def measured : LiquidDrop :=
  ⟨15.75, 17.8, 0.711, 23.7, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **The most strongly bound nuclei are near iron**: with the measured coefficients the maximum
of the energy per nucleon lies between `A = 55` and `A = 70`. -/
theorem iron_peak : ∃ A, 55 < A ∧ A < 70 ∧ IsMaxOn measured.perNucleon (Ioi 0) A := by
  obtain ⟨A, ⟨hA, hm⟩, -⟩ := measured.existsUnique_maxOn_perNucleon (by
    norm_num [measured])
  obtain ⟨r, e⟩ := root_pos hA
  set t := A ^ (1 / 3 : ℝ) with htd
  have hmt : IsMaxOn measured.profile (Ioi 0) t := by
    intro v hv
    have hv3 := pow_pos (mem_Ioi.1 hv) 3
    have := hm (mem_Ioi.2 hv3)
    rwa [mem_ofPred_eq, measured.perNucleon_eq_profile hv3, measured.perNucleon_eq_profile hA,
      (cube_rpow (mem_Ioi.1 hv).le).1] at this
  have eq := measured.h_eq_of_isMaxOn r hmt
  have above : measured.level < measured.shape 3.81 := by
    norm_num [shape, level, measured]
  have below : measured.shape 4.12 < measured.level := by
    norm_num [shape, level, measured]
  have low : 3.81 ≤ t := by
    by_contra c
    rw [not_le] at c
    exact lt_asymm above (measured.h_lt_of_mem r ⟨c, by norm_num⟩ eq.le below.le)
  have high : t ≤ 4.12 := by
    by_contra c
    rw [not_le] at c
    exact lt_asymm below (measured.K_lt_h r hmt (by norm_num) c)
  refine ⟨A, ?_, ?_, hm⟩
  · rw [← e]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) low 3)
  · rw [← e]
    exact lt_of_le_of_lt (pow_le_pow_left₀ r.le high 3) (by norm_num)

end LiquidDrop

end PhysicsMath.NuclearPhysics
