module

public import Mathlib.Topology.Order.IntermediateValue
public import PhysicsMath.Mathematics.RadialMotion

/-!
# Overshooting and undershooting

The radial equation `φ'' + (d - 1) φ'/r = G(φ)` describes a particle in the potential `-W`,
`W' = G`, with friction, released at rest at `φ(0) = a`. Let `W(φp) = 0` with `G(φp) = 0`, let
`W > 0` up to a zero `φ1`, and `G < 0` from `φ1` to the next zero `φm` of `G`. Then for `d ≥ 2`
there is a start `a` between `φ1` and `φm` from which the solution decreases for ever and tends to
`φp`. Pure analysis; no physical assumption is used.

## Main results
- `exists_isRadialOrbit_tendsto`
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology NNReal

namespace PhysicsMath.Mathematics

/-! ### The force, and the two kinds of starts -/

/-- The hypotheses of the shooting argument: a bounded Lipschitz force `G` with the primitive `W`,
equilibria at `φp` and `φm`, `W φp = 0`, a hill `W > 0` up to the zero `φ1` of `W`, and `G < 0`
from there to `φm`. -/
private structure IsShootingForce (d : ℕ) (G W : ℝ → ℝ) (K : ℝ≥0) (M φp φ1 φm : ℝ) : Prop where
  two_le : 2 ≤ d
  lipschitz : LipschitzWith K G
  bound : ∀ u, |G u| ≤ M
  primitive : ∀ u, HasDerivAt W (G u) u
  lt_zero : φp < φ1
  zero_lt : φ1 < φm
  W_phip : W φp = 0
  W_phi1 : W φ1 = 0
  hill : ∀ u ∈ Ioo φp φ1, 0 < W u
  force_neg : ∀ u ∈ Ico φ1 φm, G u < 0
  G_phip : G φp = 0
  G_phim : G φm = 0

/-- The field passes below `φp` while the velocity is negative. -/
private def Overshoots (d : ℕ) (G : ℝ → ℝ) (φp : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ r, 0 < r ∧ f r < φp ∧ ∀ s ∈ Icc 0 r, radialMean d G f s < 0

/-- The energy becomes negative while the field is still above `φp`. -/
private def TurnsBack (d : ℕ) (G W : ℝ → ℝ) (φp : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ r, 0 ≤ r ∧ radialEnergyAlong d G W f r < 0 ∧ ∀ s ∈ Icc 0 r, φp < f s

section Shooting

variable {d : ℕ} {G W f : ℝ → ℝ} {K : ℝ≥0} {M φp φ1 φm a : ℝ}

private theorem IsShootingForce.one_le (h : IsShootingForce d G W K M φp φ1 φm) : 1 ≤ d :=
  one_le_two.trans h.two_le

private theorem IsShootingForce.continuous_W (h : IsShootingForce d G W K M φp φ1 φm) :
    Continuous W :=
  continuous_iff_continuousAt.2 fun u => (h.primitive u).continuousAt

/-- `W` decreases from `φ1` to `φm`. -/
private theorem IsShootingForce.strictAntiOn_W (h : IsShootingForce d G W K M φp φ1 φm) :
    StrictAntiOn W (Icc φ1 φm) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) h.continuous_W.continuousOn
    (fun u _ => (h.primitive u).hasDerivWithinAt) fun u hu => ?_
  rw [interior_Icc] at hu
  exact h.force_neg u ⟨hu.1.le, hu.2⟩

/-- A motion released between `φ1` and `φm` starts downwards. -/
private theorem IsShootingForce.radialMean_zero_neg (h : IsShootingForce d G W K M φp φ1 φm)
    (hf : IsRadialOrbit d G a f) (ha : a ∈ Ico φ1 φm) : radialMean d G f 0 < 0 := by
  rw [hf.radialMean_zero h.one_le]
  exact div_neg_of_neg_of_pos (h.force_neg a ha) (by exact_mod_cast h.one_le)

/-- The starts that overshoot form an open set. -/
private theorem IsShootingForce.isOpen_overshoots (h : IsShootingForce d G W K M φp φ1 φm) :
    IsOpen {a | Overshoots d G φp (radialOrbit d G a)} := by
  have hfc := continuous_radialOrbit d h.lipschitz h.bound
  have e : {a | Overshoots d G φp (radialOrbit d G a)} = ⋃ r ∈ Ioi (0 : ℝ),
      {a | radialOrbit d G a r < φp} ∩
        {a | ∀ s ∈ Icc 0 r, radialMean d G (radialOrbit d G a) s < 0} := by
    ext a
    simp only [Overshoots, mem_ofPred_eq, mem_iUnion, mem_Ioi, mem_inter_iff, exists_prop]
  rw [e]
  exact isOpen_biUnion fun r _ => (isOpen_lt (hfc.comp (by fun_prop : Continuous fun a : ℝ =>
    (a, r))) continuous_const).inter (isOpen_forall_neg
      (continuous_radialMean_radialOrbit d h.lipschitz h.bound) isCompact_Icc)

/-- The starts that turn back form an open set. -/
private theorem IsShootingForce.isOpen_turnsBack (h : IsShootingForce d G W K M φp φ1 φm) :
    IsOpen {a | TurnsBack d G W φp (radialOrbit d G a)} := by
  have hfc := continuous_radialOrbit d h.lipschitz h.bound
  have hmc := continuous_radialMean_radialOrbit d h.lipschitz h.bound
  have hEc : Continuous fun p : ℝ × ℝ => radialEnergyAlong d G W (radialOrbit d G p.1) p.2 :=
    (((continuous_snd.mul hmc).pow 2).div_const 2).sub (h.continuous_W.comp hfc)
  have e : {a | TurnsBack d G W φp (radialOrbit d G a)} = ⋃ r ∈ Ici (0 : ℝ),
      {a | radialEnergyAlong d G W (radialOrbit d G a) r < 0} ∩
        {a | ∀ s ∈ Icc 0 r, φp - radialOrbit d G a s < 0} := by
    ext a
    simp only [TurnsBack, mem_ofPred_eq, mem_iUnion, mem_Ici, mem_inter_iff, exists_prop, sub_neg]
  rw [e]
  exact isOpen_biUnion fun r _ => (isOpen_lt (hEc.comp (by fun_prop : Continuous fun a : ℝ =>
    (a, r))) continuous_const).inter (isOpen_forall_neg
      (F := fun p => φp - radialOrbit d G p.1 p.2) (continuous_const.sub hfc) isCompact_Icc)

/-- No motion both overshoots and turns back: the energy at `φp` is not negative. -/
private theorem IsShootingForce.not_turnsBack (h : IsShootingForce d G W K M φp φ1 φm)
    (hf : IsRadialOrbit d G a f) (ho : Overshoots d G φp f) : ¬ TurnsBack d G W φp f := by
  obtain ⟨r₁, hr₁, hlt, -⟩ := ho
  rintro ⟨r₂, hr₂, hE, hab⟩
  rcases le_or_gt r₁ r₂ with h' | h'
  · exact lt_asymm hlt (hab r₁ ⟨hr₁.le, h'⟩)
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc' h'.le hf.continuous.continuousOn
    (show φp ∈ Icc (f r₁) (f r₂) from ⟨hlt.le, (hab r₂ (right_mem_Icc.2 hr₂)).le⟩)
  have h3 := antitoneOn_radialEnergyAlong hf h.lipschitz.continuous h.one_le h.primitive
    (hr₂ : r₂ ∈ Ici 0) (hr₂.trans hr.1 : r ∈ Ici 0) hr.1
  have h4 : 0 ≤ radialEnergyAlong d G W f r := by
    simp only [radialEnergyAlong, e, h.W_phip, sub_zero]
    positivity
  linarith

/-- The motion released at `φ1`, where `W = 0`, turns back. -/
private theorem IsShootingForce.turnsBack_phi1 (h : IsShootingForce d G W K M φp φ1 φm)
    (hf : IsRadialOrbit d G φ1 f) : TurnsBack d G W φp f := by
  have hGc := h.lipschitz.continuous
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), radialMean d G f r < 0 ∧ φp < f r :=
    ((continuous_radialMean hGc hf.continuous).continuousAt.eventually_lt_const
        (h.radialMean_zero_neg hf ⟨le_rfl, h.zero_lt⟩)).and
      (hf.continuous.continuousAt.eventually_const_lt (by rw [hf.apply_zero]; exact h.lt_zero))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmem : ∀ s ∈ Icc 0 (ε / 2), radialMean d G f s < 0 ∧ φp < f s := fun s hs => hball (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2])
  refine ⟨ε / 2, by positivity, ?_, fun s hs => (hmem s hs).2⟩
  have hanti : StrictAntiOn (radialEnergyAlong d G W f) (Icc 0 (ε / 2)) := by
    have hdE := hasDerivAt_radialEnergyAlong hf hGc h.one_le h.primitive
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
      (fun r _ => (hdE r).continuousAt.continuousWithinAt)
      (fun r _ => (hdE r).hasDerivWithinAt) fun r hr => ?_
    rw [interior_Icc] at hr
    have hmr0 : radialMean d G f r ≠ 0 := (hmem r (Ioo_subset_Icc_self hr)).1.ne
    have hd0 : (0 : ℝ) < d - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast h.two_le
      linarith
    exact neg_neg_of_pos (mul_pos (mul_pos hd0 hr.1) (by positivity))
  have h1 := hanti (left_mem_Icc.2 (by positivity)) (right_mem_Icc.2 (by positivity))
    (half_pos hε)
  have h0 : radialEnergyAlong d G W f 0 = 0 := by
    simp only [radialEnergyAlong, zero_mul, zero_pow two_ne_zero, zero_div, zero_sub,
      hf.apply_zero, h.W_phi1, neg_zero]
  rwa [h0] at h1

/-! ### Motions that do not overshoot -/

/-- A motion that does not overshoot, and keeps a nonnegative energy while it goes down above
`φp`, never stops. -/
private theorem IsShootingForce.velocity_neg (h : IsShootingForce d G W K M φp φ1 φm)
    (hf : IsRadialOrbit d G a f) (ha : a ∈ Ico φ1 φm) (ho : ¬ Overshoots d G φp f)
    (hE : ∀ t, 0 ≤ t → (∀ s ∈ Icc 0 t, radialMean d G f s ≤ 0) → φp ≤ f t →
      0 ≤ radialEnergyAlong d G W f t) {r : ℝ} (hr : 0 ≤ r) :
    radialMean d G f r < 0 ∧ φp < f r := by
  have hGc := h.lipschitz.continuous
  have hmr := continuous_radialMean (d := d) hGc hf.continuous
  by_contra hbad
  have hf0 : φp - f 0 < 0 := by
    rw [hf.apply_zero]
    linarith [h.lt_zero, ha.1]
  obtain ⟨t, ht0, htm, htlt⟩ := exists_first (F := radialMean d G f) (H := fun s => φp - f s) hmr
    (continuous_const.sub hf.continuous) (r₀ := 0) (by
      refine ⟨r, hr, ?_⟩
      rcases not_and_or.1 hbad with h' | h'
      · exact Or.inl (not_lt.1 h')
      · exact Or.inr (sub_nonneg.2 (not_lt.1 h'))) (h.radialMean_zero_neg hf ha) hf0
  have hcl : ∀ s ∈ Icc 0 t, radialMean d G f s ≤ 0 ∧ φp ≤ f s := by
    intro s hs
    rw [← closure_Ico ht0.ne] at hs
    exact ⟨le_on_closure (fun x hx => (htlt x hx).1.le) hmr.continuousOn continuousOn_const hs,
      le_on_closure (fun x hx => (sub_neg.1 (htlt x hx).2).le) continuousOn_const
        hf.continuous.continuousOn hs⟩
  obtain ⟨hmt, hft⟩ := hcl t (right_mem_Icc.2 ht0.le)
  have hEt := hE t ht0.le (fun s hs => (hcl s hs).1) hft
  have hfta : f t ≤ a := by
    have h1 := antitoneOn_orbit hf hGc (r := t) (fun x hx => (hcl x (Ioo_subset_Icc_self hx)).1)
      (left_mem_Icc.2 ht0.le) (right_mem_Icc.2 ht0.le) ht0.le
    rwa [hf.apply_zero] at h1
  rcases hmt.lt_or_eq with hm | hm
  · -- it is at `φp` with a negative velocity, so it passes `φp`
    have hft0 : f t = φp := by
      rcases htm with h' | h'
      · exact absurd h' (not_le.2 hm)
      · exact le_antisymm (sub_nonneg.1 h') hft
    have hneg : ∀ s ∈ Icc 0 t, radialMean d G f s < 0 := fun s hs => by
      rcases hs.2.lt_or_eq with h' | h'
      · exact (htlt s ⟨hs.1, h'⟩).1
      · rwa [h']
    obtain ⟨r', hr', hlt, hneg'⟩ := exists_lt_of_velocity_neg hf hGc ht0 hneg
    exact ho ⟨r', ht0.trans hr', hlt.trans_eq hft0, hneg'⟩
  rcases hft.eq_or_lt with hfp | hfp
  · have := hf.eq_of_equilibrium h.lipschitz h.one_le h.G_phip ht0 hfp.symm hm
    linarith [h.lt_zero, ha.1]
  have hUt : W (f t) ≤ 0 := by
    simpa only [radialEnergyAlong, hm, mul_zero, zero_pow two_ne_zero, zero_div, zero_sub,
      Left.nonneg_neg_iff] using hEt
  have h1t : φ1 ≤ f t := not_lt.1 fun h' => not_le.2 (h.hill _ ⟨hfp, h'⟩) hUt
  exact false_of_velocity_zero hf hGc h.one_le ht0 (fun x hx => (htlt x hx).1) hm
    (h.force_neg _ ⟨h1t, hfta.trans_lt ha.2⟩)

/-- **Such a motion comes to rest at `φp`**, with no energy left. -/
private theorem IsShootingForce.comes_to_rest (h : IsShootingForce d G W K M φp φ1 φm)
    (hf : IsRadialOrbit d G a f) (ha : a ∈ Ico φ1 φm) (ho : ¬ Overshoots d G φp f)
    (hE : ∀ t, 0 ≤ t → (∀ s ∈ Icc 0 t, radialMean d G f s ≤ 0) → φp ≤ f t →
      0 ≤ radialEnergyAlong d G W f t) :
    (∀ r, 0 ≤ r → radialMean d G f r < 0 ∧ f r ∈ Ioc φp a) ∧ Tendsto f atTop (𝓝 φp) ∧
      Tendsto (radialEnergyAlong d G W f) atTop (𝓝 0) ∧
      Tendsto (fun r => r * radialMean d G f r) atTop (𝓝 0) := by
  have hGc := h.lipschitz.continuous
  have hall : ∀ r, 0 ≤ r → radialMean d G f r < 0 ∧ φp < f r := fun r hr =>
    h.velocity_neg hf ha ho hE hr
  have hle : ∀ r, 0 ≤ r → f r ≤ a := fun r hr => by
    have h1 := antitoneOn_orbit hf hGc (r := r) (fun x hx => (hall x hx.1.le).1.le)
      (left_mem_Icc.2 hr) (right_mem_Icc.2 hr) hr
    rwa [hf.apply_zero] at h1
  obtain ⟨L, hL, hGL, hEL, hvL⟩ := exists_tendsto_of_decreasing hf hGc h.one_le h.primitive
    (fun r hr => (hall r hr).1.le) (b := φp) fun r hr => (hall r hr).2.le
  have hLp : L = φp := by
    have h3 : φp ≤ L := ge_of_tendsto hL (by
      filter_upwards [eventually_ge_atTop 0] with r hr using (hall r hr).2.le)
    have h4 : L ≤ a := le_of_tendsto hL (by
      filter_upwards [eventually_ge_atTop 0] with r hr using hle r hr)
    have h5 : 0 ≤ -W L := ge_of_tendsto hEL (by
      filter_upwards [eventually_ge_atTop 0] with r hr
      exact hE r hr (fun s hs => (hall s hs.1).1.le) (hall r hr).2.le)
    rcases h3.eq_or_lt with h' | h'
    · exact h'.symm
    have h6 : φ1 ≤ L := not_lt.1 fun h'' => absurd (h.hill L ⟨h', h''⟩) (by linarith)
    exact absurd hGL (h.force_neg L ⟨h6, h4.trans_lt ha.2⟩).ne
  rw [hLp] at hL hEL
  rw [h.W_phip, neg_zero] at hEL
  exact ⟨fun r hr => ⟨(hall r hr).1, (hall r hr).2, hle r hr⟩, hL, hEL, hvL⟩

/-! ### A start close to the true vacuum overshoots -/

/-- A motion released close to the equilibrium `φm` stays close to it up to a large radius. -/
private theorem IsShootingForce.exists_stays_above (h : IsShootingForce d G W K M φp φ1 φm)
    {u : ℝ} (hu : u < φm) {R : ℝ} (hR : 0 ≤ R) :
    ∃ a ∈ Ioo u φm, ∀ f, IsRadialOrbit d G a f → ∀ s ∈ Icc 0 R, u < f s := by
  have hconst : IsRadialOrbit d G φm fun _ => φm :=
    ⟨continuous_const, fun r => by simp [radialMean, h.G_phim]⟩
  set c := 1 + exp ((K + 1) * R ^ 2) with hc
  have hc0 : 0 < c := by positivity
  set a := φm - (φm - u) / (2 * c) with ha
  have hstep : 0 < (φm - u) / (2 * c) := div_pos (sub_pos.2 hu) (by positivity)
  have ham : a < φm := by rw [ha]; linarith
  have hstay : ∀ f, IsRadialOrbit d G a f → ∀ s ∈ Icc 0 R, u < f s := by
    intro f hf s hs
    have h1 := hf.abs_sub_le hconst h.lipschitz h.bound s
    have h3 : |a - φm| = (φm - u) / (2 * c) := by
      rw [abs_of_neg (by linarith), ha]
      ring
    have h4 : 1 + exp ((K + 1) * s ^ 2) ≤ c := by
      rw [hc]
      exact add_le_add le_rfl (exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hs.1 hs.2 2) (by positivity)))
    have h5 : (φm - u) / (2 * c) * c = (φm - u) / 2 := by field_simp
    have h6 : |f s - φm| ≤ (φm - u) / 2 := by
      rw [← h5, ← h3]
      exact h1.trans (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))
    linarith [(abs_le.1 h6).1]
  have hf := isRadialOrbit_radialOrbit d h.lipschitz h.bound a
  have hau := hstay _ hf 0 (left_mem_Icc.2 hR)
  rw [hf.apply_zero] at hau
  exact ⟨a, ⟨hau, ham⟩, hstay⟩

/-- The energy bounds the speed, as long as the field is between `φp` and `φm`. -/
private theorem IsShootingForce.speed_le (h : IsShootingForce d G W K M φp φ1 φm)
    (hf : IsRadialOrbit d G a f) (ha : a ∈ Icc φp φm) {C : ℝ} (hC : ∀ v ∈ Icc φp φm, |W v| ≤ C)
    {s : ℝ} (hs : 0 ≤ s) (hfs : f s ∈ Icc φp φm) : -(s * radialMean d G f s) ≤ √(4 * C) := by
  have h1 := antitoneOn_radialEnergyAlong hf h.lipschitz.continuous h.one_le h.primitive
    (le_refl (0 : ℝ)) (hs : s ∈ Ici 0) hs
  simp only [radialEnergyAlong, zero_mul, zero_pow two_ne_zero, zero_div, zero_sub,
    hf.apply_zero] at h1
  refine le_sqrt_of_sq_le ?_
  rw [neg_sq]
  linarith [(abs_le.1 (hC _ hfs)).2, (abs_le.1 (hC a ha)).1]

/-- A motion that stays above `u` up to a large radius `R` keeps half of the energy `-W u`: after
`R` the friction is too small to take more. -/
private theorem IsShootingForce.half_le_energy (h : IsShootingForce d G W K M φp φ1 φm)
    (hf : IsRadialOrbit d G a f) {u C R : ℝ} (hu : u ∈ Ioo φ1 φm) (ha : a ∈ Ioo u φm)
    (hC : ∀ v ∈ Icc φp φm, |W v| ≤ C) (hR0 : 0 < R)
    (hR : 2 * (d - 1) * √(4 * C) * (φm - φp) ≤ -W u * R) (hstay : ∀ s ∈ Icc 0 R, u < f s)
    {t : ℝ} (ht : 0 ≤ t) (hm : ∀ s ∈ Icc 0 t, radialMean d G f s ≤ 0) (hft : φp ≤ f t) :
    -W u / 2 ≤ radialEnergyAlong d G W f t := by
  have hGc := h.lipschitz.continuous
  have h1u := h.lt_zero.trans hu.1
  have hδ : 0 < -W u := by
    have h1 := h.strictAntiOn_W (left_mem_Icc.2 h.zero_lt.le) ⟨hu.1.le, hu.2.le⟩ hu.1
    rw [h.W_phi1] at h1
    exact neg_pos.2 h1
  have hanti := antitoneOn_orbit hf hGc (r := t) fun x hx => hm x (Ioo_subset_Icc_self hx)
  have hle : ∀ s ∈ Icc 0 t, f s ≤ a := fun s hs => by
    have h1 := hanti (left_mem_Icc.2 ht) hs hs.1
    rwa [hf.apply_zero] at h1
  rcases le_or_gt u (f t) with hut | hut
  · have h1 := h.strictAntiOn_W.antitoneOn ⟨hu.1.le, hu.2.le⟩
      ⟨hu.1.le.trans hut, (hle t (right_mem_Icc.2 ht)).trans ha.2.le⟩ hut
    simp only [radialEnergyAlong]
    linarith [sq_nonneg (t * radialMean d G f t)]
  obtain ⟨r₁, hr₁, hlev⟩ := intermediate_value_Icc' ht hf.continuous.continuousOn
    (show u ∈ Icc (f t) (f 0) from ⟨hut.le, by rw [hf.apply_zero]; exact ha.1.le⟩)
  have hRr : R ≤ r₁ := by
    by_contra h'
    exact (hstay r₁ ⟨hr₁.1, (not_le.1 h').le⟩).ne' hlev
  have hfI : ∀ s ∈ Icc r₁ t, f s ∈ Icc φp φm := fun s hs => by
    have hs' : s ∈ Icc 0 t := ⟨hr₁.1.trans hs.1, hs.2⟩
    exact ⟨hft.trans (hanti hs' (right_mem_Icc.2 ht) hs.2), (hle s hs').trans ha.2.le⟩
  have h2 := sub_le_radialEnergyAlong hf hGc h.one_le h.primitive hR0 hRr hr₁.2
    (fun s hs => hm s ⟨hr₁.1.trans hs.1, hs.2⟩) fun s hs =>
      h.speed_le hf ⟨(h1u.trans ha.1).le, ha.2.le⟩ hC (hr₁.1.trans hs.1) (hfI s hs)
  have h3 : -W u ≤ radialEnergyAlong d G W f r₁ := by
    simp only [radialEnergyAlong, hlev]
    linarith [sq_nonneg (r₁ * radialMean d G f r₁)]
  have hd' : (0 : ℝ) ≤ d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast h.one_le
    linarith
  have h4 : (d - 1) * √(4 * C) / R * (f r₁ - f t) ≤ -W u / 2 := by
    have h5 : f r₁ - f t ≤ φm - φp := by
      rw [hlev]
      linarith [hu.2]
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hR0]
    linarith
  linarith

/-- **A start close to the true vacuum overshoots.** -/
private theorem IsShootingForce.exists_overshoots (h : IsShootingForce d G W K M φp φ1 φm) :
    ∃ a ∈ Ico φ1 φm, Overshoots d G φp (radialOrbit d G a) := by
  obtain ⟨u, hu1, hu2⟩ := exists_between h.zero_lt
  have hδ : 0 < -W u := by
    have h1 := h.strictAntiOn_W (left_mem_Icc.2 h.zero_lt.le) ⟨hu1.le, hu2.le⟩ hu1
    rw [h.W_phi1] at h1
    exact neg_pos.2 h1
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := φp) (b := φm)).exists_bound_of_continuousOn
    h.continuous_W.continuousOn
  set R := 2 * (d - 1) * √(4 * C) * (φm - φp) / -W u + 1 with hRdef
  have hR0 : 0 < R := by
    have : (0 : ℝ) ≤ d - 1 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast h.one_le
      linarith
    have : 0 ≤ φm - φp := by linarith [h.lt_zero, h.zero_lt]
    positivity
  have hR : 2 * (d - 1) * √(4 * C) * (φm - φp) ≤ -W u * R := by
    rw [hRdef, mul_add, mul_div_cancel₀ _ hδ.ne']
    linarith
  obtain ⟨a, ha, hstay⟩ := h.exists_stays_above hu2 hR0.le
  have haI : a ∈ Ico φ1 φm := ⟨(hu1.trans ha.1).le, ha.2⟩
  have hf := isRadialOrbit_radialOrbit d h.lipschitz h.bound a
  refine ⟨a, haI, by_contra fun ho => ?_⟩
  -- otherwise it would come to rest with no energy, but it keeps half of `-W u`
  have hE := fun t (ht : 0 ≤ t) hm hft => h.half_le_energy hf ⟨hu1, hu2⟩ ha hC hR0 hR
    (hstay _ hf) (t := t) ht hm hft
  obtain ⟨hall, -, hE0, -⟩ := h.comes_to_rest hf haI ho fun t ht hm hft =>
    (half_pos hδ).le.trans (hE t ht hm hft)
  have h1 : -W u / 2 ≤ 0 := ge_of_tendsto hE0 (by
    filter_upwards [eventually_ge_atTop 0] with r hr
    exact hE r hr (fun s hs => (hall s hs.1).1.le) (hall r hr).2.1.le)
  linarith

end Shooting

/-! ### The shooting argument -/

/-- **There is a start from which the particle comes to rest on the hill at `φp`**: the solution
decreases for ever and tends to `φp`. -/
theorem exists_isRadialOrbit_tendsto {d : ℕ} (hd : 2 ≤ d) {G W : ℝ → ℝ} {K : ℝ≥0} {M φp φ1 φm : ℝ}
    (hG : LipschitzWith K G) (hGM : ∀ u, |G u| ≤ M) (hW : ∀ u, HasDerivAt W (G u) u)
    (h12 : φp < φ1) (h13 : φ1 < φm) (hWp : W φp = 0) (hW1 : W φ1 = 0)
    (hpos : ∀ u ∈ Ioo φp φ1, 0 < W u) (hGneg : ∀ u ∈ Ico φ1 φm, G u < 0) (hGp : G φp = 0)
    (hGm : G φm = 0) :
    ∃ a ∈ Ioo φ1 φm, ∃ f, IsRadialOrbit d G a f ∧
      (∀ r, 0 ≤ r → radialMean d G f r < 0 ∧ f r ∈ Ioc φp a) ∧
      Tendsto f atTop (𝓝 φp) ∧ Tendsto (fun r => r * radialMean d G f r) atTop (𝓝 0) := by
  have h : IsShootingForce d G W K M φp φ1 φm :=
    ⟨hd, hG, hGM, hW, h12, h13, hWp, hW1, hpos, hGneg, hGp, hGm⟩
  have hf := fun a => isRadialOrbit_radialOrbit d hG hGM a
  -- there is a start which neither overshoots nor turns back
  obtain ⟨a, haI, haA, haB⟩ : ∃ a ∈ Ico φ1 φm, ¬ Overshoots d G φp (radialOrbit d G a) ∧
      ¬ TurnsBack d G W φp (radialOrbit d G a) := by
    by_contra hcon
    have hsub : Ico φ1 φm ⊆ {a | Overshoots d G φp (radialOrbit d G a)} ∪
        {a | TurnsBack d G W φp (radialOrbit d G a)} := fun a ha => by
      by_contra h'
      exact hcon ⟨a, ha, fun h'' => h' (Or.inl h''), fun h'' => h' (Or.inr h'')⟩
    obtain ⟨a, haI, haA⟩ := h.exists_overshoots
    obtain ⟨b, -, hbA, hbB⟩ := isPreconnected_Ico _ _ h.isOpen_overshoots h.isOpen_turnsBack hsub
      ⟨a, haI, haA⟩ ⟨φ1, ⟨le_rfl, h13⟩, h.turnsBack_phi1 (hf φ1)⟩
    exact h.not_turnsBack (hf b) hbA hbB
  have ha1 : φ1 < a := lt_of_le_of_ne haI.1 fun e => haB (e ▸ h.turnsBack_phi1 (hf φ1))
  -- its energy is nonnegative while it goes down above `φp`
  have hE : ∀ t, 0 ≤ t → (∀ s ∈ Icc 0 t, radialMean d G (radialOrbit d G a) s ≤ 0) →
      φp ≤ radialOrbit d G a t → 0 ≤ radialEnergyAlong d G W (radialOrbit d G a) t := by
    intro t ht hm hft
    rcases hft.eq_or_lt with hfp | hfp
    · simp only [radialEnergyAlong, ← hfp, hWp, sub_zero]
      positivity
    refine not_lt.1 fun h' => haB ⟨t, ht, h', fun s hs => hfp.trans_le ?_⟩
    exact antitoneOn_orbit (hf a) hG.continuous (fun x hx => hm x (Ioo_subset_Icc_self hx))
      hs (right_mem_Icc.2 ht) hs.2
  obtain ⟨hall, hL, -, hvL⟩ := h.comes_to_rest (hf a) haI haA hE
  exact ⟨a, ⟨ha1, haI.2⟩, radialOrbit d G a, hf a, hall, hL, hvL⟩

end PhysicsMath.Mathematics
