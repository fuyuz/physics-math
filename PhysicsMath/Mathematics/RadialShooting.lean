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
  have hd1 : 1 ≤ d := one_le_two.trans hd
  have hd1' : (1 : ℝ) ≤ d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hGc := hG.continuous
  have hWanti : StrictAntiOn W (Icc φ1 φm) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
      (fun u _ => (hW u).continuousAt.continuousWithinAt) (fun u _ => (hW u).hasDerivWithinAt)
      fun u hu => ?_
    rw [interior_Icc] at hu
    exact hGneg u ⟨hu.1.le, hu.2⟩
  have hWnonneg : ∀ u ∈ Icc φp φ1, 0 ≤ W u := by
    intro u hu
    rcases hu.1.eq_or_lt with h | h
    · rw [← h, hWp]
    rcases hu.2.eq_or_lt with h' | h'
    · rw [h', hW1]
    exact (hpos u ⟨h, h'⟩).le
  -- the motions
  set f : ℝ → ℝ → ℝ := radialOrbit d G with hfdef
  have hf : ∀ a, IsRadialOrbit d G a (f a) := fun a => isRadialOrbit_radialOrbit d hG hGM a
  set m : ℝ → ℝ → ℝ := fun a r => radialMean d G (f a) r with hmdef
  have hfc : Continuous fun p : ℝ × ℝ => f p.1 p.2 := continuous_radialOrbit d hG hGM
  have hmc : Continuous fun p : ℝ × ℝ => m p.1 p.2 :=
    continuous_radialMean_radialOrbit d hG hGM
  have hfr : ∀ a, Continuous (f a) := fun a => (hf a).continuous
  have hmr : ∀ a, Continuous (m a) := fun a => continuous_radialMean hGc (hfr a)
  set E : ℝ → ℝ → ℝ := fun a r => radialEnergyAlong d G W (f a) r with hEdef
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun u => (hW u).continuousAt
  have hEc : Continuous fun p : ℝ × ℝ => E p.1 p.2 :=
    (((continuous_snd.mul hmc).pow 2).div_const 2).sub (hWc.comp hfc)
  have hEanti : ∀ a, AntitoneOn (E a) (Ici 0) := fun a =>
    antitoneOn_radialEnergyAlong (hf a) hGc hd1 hW
  have hE0 : ∀ a, E a 0 = -W a := fun a => by
    simp only [hEdef, radialEnergyAlong, zero_mul, zero_pow two_ne_zero, zero_div, zero_sub,
      (hf a).apply_zero]
  have hm0 : ∀ a ∈ Ico φ1 φm, m a 0 < 0 := fun a ha => by
    rw [hmdef]
    dsimp only
    rw [(hf a).radialMean_zero hd1]
    exact div_neg_of_neg_of_pos (hGneg a ha) (by exact_mod_cast hd1)
  -- the starts that overshoot and those that turn back
  set A : Set ℝ := {a | ∃ r, 0 < r ∧ f a r < φp ∧ ∀ s ∈ Icc 0 r, m a s < 0} with hAdef
  set B : Set ℝ := {a | ∃ r, 0 ≤ r ∧ E a r < 0 ∧ ∀ s ∈ Icc 0 r, φp < f a s} with hBdef
  have hAo : IsOpen A := by
    have e : A = ⋃ r ∈ Ioi (0 : ℝ), {a | f a r < φp} ∩ {a | ∀ s ∈ Icc 0 r, m a s < 0} := by
      ext a
      simp only [hAdef, mem_ofPred_eq, mem_iUnion, mem_Ioi, mem_inter_iff, exists_prop]
    rw [e]
    exact isOpen_biUnion fun r _ => (isOpen_lt (hfc.comp (by fun_prop : Continuous fun a : ℝ =>
      (a, r))) continuous_const).inter (isOpen_forall_neg hmc isCompact_Icc)
  have hBo : IsOpen B := by
    have e : B = ⋃ r ∈ Ici (0 : ℝ), {a | E a r < 0} ∩ {a | ∀ s ∈ Icc 0 r, φp - f a s < 0} := by
      ext a
      simp only [hBdef, mem_ofPred_eq, mem_iUnion, mem_Ici, mem_inter_iff, exists_prop, sub_neg]
    rw [e]
    exact isOpen_biUnion fun r _ => (isOpen_lt (hEc.comp (by fun_prop : Continuous fun a : ℝ =>
      (a, r))) continuous_const).inter
      (isOpen_forall_neg (F := fun p => φp - f p.1 p.2) (continuous_const.sub hfc) isCompact_Icc)
  have hAB : ∀ a, a ∈ A → a ∈ B → False := by
    rintro a ⟨r₁, hr₁, hlt, -⟩ ⟨r₂, hr₂, hE, hab⟩
    rcases le_or_gt r₁ r₂ with h | h
    · exact lt_asymm hlt (hab r₁ ⟨hr₁.le, h⟩)
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc' h.le (hfr a).continuousOn
      (show φp ∈ Icc (f a r₁) (f a r₂) from ⟨hlt.le, (hab r₂ (right_mem_Icc.2 hr₂)).le⟩)
    have h3 := hEanti a (hr₂ : r₂ ∈ Ici 0) (hr₂.trans hr.1 : r ∈ Ici 0) hr.1
    have h4 : 0 ≤ E a r := by
      simp only [hEdef, radialEnergyAlong, e, hWp, sub_zero]
      positivity
    linarith
  -- a start with `W ≥ 0` turns back
  have h1B : φ1 ∈ B := by
    have h : ∀ᶠ r in 𝓝 (0 : ℝ), m φ1 r < 0 ∧ φp < f φ1 r :=
      ((hmr φ1).continuousAt.eventually_lt_const (hm0 φ1 ⟨le_rfl, h13⟩)).and
        ((hfr φ1).continuousAt.eventually_const_lt (by rw [(hf φ1).apply_zero]; exact h12))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
    have hmem : ∀ s ∈ Icc 0 (ε / 2), m φ1 s < 0 ∧ φp < f φ1 s := fun s hs => hball (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2])
    refine ⟨ε / 2, by positivity, ?_, fun s hs => (hmem s hs).2⟩
    have hanti : StrictAntiOn (E φ1) (Icc 0 (ε / 2)) := by
      have hdE := hasDerivAt_radialEnergyAlong (hf φ1) hGc hd1 hW
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
        (fun r _ => (hdE r).continuousAt.continuousWithinAt)
        (fun r _ => (hdE r).hasDerivWithinAt) fun r hr => ?_
      rw [interior_Icc] at hr
      have hmr0 : m φ1 r ≠ 0 := (hmem r (Ioo_subset_Icc_self hr)).1.ne
      have := hr.1
      have hd0 : (0 : ℝ) < d - 1 := by linarith
      exact neg_neg_of_pos (mul_pos (mul_pos hd0 hr.1) (by positivity))
    have h := hanti (left_mem_Icc.2 (by positivity)) (right_mem_Icc.2 (by positivity))
      (half_pos hε)
    rwa [hE0, hW1, neg_zero] at h
  -- a start close to the true vacuum overshoots
  have hAne : (A ∩ Ico φ1 φm).Nonempty := by
    set u := (φ1 + φm) / 2 with hu
    have hu1 : φ1 < u := by rw [hu]; linarith
    have hu2 : u < φm := by rw [hu]; linarith
    set δ := -W u with hδ
    have hδ0 : 0 < δ := by
      have h := hWanti (left_mem_Icc.2 h13.le) ⟨hu1.le, hu2.le⟩ hu1
      rw [hW1] at h
      rw [hδ]
      linarith
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := φp) (b := φm)).exists_bound_of_continuousOn
      hWc.continuousOn
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC φp ⟨le_rfl, by linarith⟩)
    set V := √(4 * C) with hV
    set R := 2 * (d - 1) * V * (φm - φp) / δ + 1 with hR
    have hR0 : 0 < R := by
      have : 0 ≤ (d : ℝ) - 1 := by linarith
      have : 0 ≤ φm - φp := by linarith
      positivity
    -- the start
    have hconst : IsRadialOrbit d G φm fun _ => φm := by
      refine ⟨continuous_const, fun r => ?_⟩
      simp [radialMean, hGm]
    set c := 1 + exp ((K + 1) * R ^ 2) with hc
    have hc0 : 0 < c := by positivity
    set a := φm - (φm - u) / (2 * c) with ha
    have hstep : 0 < (φm - u) / (2 * c) := div_pos (by linarith) (by positivity)
    have ham : a < φm := by rw [ha]; linarith
    have hstay : ∀ s ∈ Icc 0 R, u < f a s := by
      intro s hs
      have h := (hf a).abs_sub_le hconst hG hGM s
      have h3 : |a - φm| = (φm - u) / (2 * c) := by
        rw [abs_of_neg (by linarith), ha]
        ring
      have h4 : 1 + exp ((K + 1) * s ^ 2) ≤ c := by
        rw [hc]
        exact add_le_add le_rfl (exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hs.1 hs.2 2) (by positivity)))
      have h5 : (φm - u) / (2 * c) * c = (φm - u) / 2 := by field_simp
      have h6 : |f a s - φm| ≤ (φm - u) / 2 := by
        rw [← h5, ← h3]
        exact h.trans (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))
      linarith [(abs_le.1 h6).1]
    have hau : u < a := by
      have h := hstay 0 (left_mem_Icc.2 hR0.le)
      rwa [(hf a).apply_zero] at h
    have haI : a ∈ Ico φ1 φm := ⟨(hu1.trans hau).le, ham⟩
    refine ⟨a, ?_, haI⟩
    -- the velocity stays negative while the field is above `φ₁`
    have hneg1 : ∀ r, 0 ≤ r → (∀ s ∈ Icc 0 r, φ1 < f a s) → ∀ s ∈ Icc 0 r, m a s < 0 := by
      intro r _ hab s hs
      by_contra hcon
      obtain ⟨t, ht0, htm, htlt⟩ := exists_first (hmr a) (hmr a) (r₀ := 0)
        ⟨s, hs.1, Or.inl (not_lt.1 hcon)⟩ (hm0 a haI) (hm0 a haI)
      have hts : t ≤ s := by
        by_contra h
        exact hcon (htlt s ⟨hs.1, not_le.1 h⟩).1
      have htz : m a t = 0 := by
        refine le_antisymm ?_ (htm.elim id id)
        have hcl : t ∈ closure (Ico 0 t) := by
          rw [closure_Ico ht0.ne]
          exact right_mem_Icc.2 ht0.le
        exact le_on_closure (fun x hx => (htlt x hx).1.le) (hmr a).continuousOn
          continuousOn_const hcl
      have hft : f a t ≤ a := by
        have h := antitoneOn_orbit (hf a) hGc (r := t)
          (fun x hx => (htlt x ⟨hx.1.le, hx.2⟩).1.le) (left_mem_Icc.2 ht0.le)
          (right_mem_Icc.2 ht0.le) ht0.le
        rwa [(hf a).apply_zero] at h
      exact false_of_velocity_zero (hf a) hGc hd1 ht0 (fun x hx => (htlt x hx).1) htz
        (hGneg _ ⟨(hab t ⟨ht0.le, hts.trans hs.2⟩).le, hft.trans_lt ham⟩)
    -- it reaches the level `u`
    have hreach : ∃ r, 0 ≤ r ∧ f a r ≤ u := by
      by_contra hcon
      have hab : ∀ r, 0 ≤ r → u < f a r := fun r hr => not_le.1 fun h => hcon ⟨r, hr, h⟩
      have hmneg : ∀ r, 0 ≤ r → m a r ≤ 0 := fun r hr =>
        (hneg1 r hr (fun s hs => hu1.trans (hab s hs.1)) r (right_mem_Icc.2 hr)).le
      obtain ⟨L, hL, hGL, -, -⟩ := exists_tendsto_of_decreasing (hf a) hGc hd1 hW hmneg
        (b := u) fun r hr => (hab r hr).le
      have hLu : u ≤ L := ge_of_tendsto hL (by
        filter_upwards [eventually_ge_atTop 0] with r hr using (hab r hr).le)
      have hLa : L ≤ a := le_of_tendsto hL (by
        filter_upwards [eventually_ge_atTop 0] with r hr
        have h := antitoneOn_orbit (hf a) hGc (r := r) (fun x hx => hmneg x hx.1.le)
          (left_mem_Icc.2 hr) (right_mem_Icc.2 hr) hr
        rwa [(hf a).apply_zero] at h)
      exact (hGneg L ⟨by linarith, hLa.trans_lt ham⟩).ne hGL
    obtain ⟨r₁, hr₁, hlev, hbefore⟩ : ∃ r₁, 0 < r₁ ∧ f a r₁ = u ∧ ∀ s ∈ Icc 0 r₁, u ≤ f a s := by
      obtain ⟨r, hr, hfr'⟩ := hreach
      have hneg0 : u - f a 0 < 0 := by
        rw [(hf a).apply_zero]
        linarith
      obtain ⟨t, ht0, htm, htlt⟩ := exists_first (F := fun s => u - f a s)
        (H := fun s => u - f a s) (continuous_const.sub (hfr a)) (continuous_const.sub (hfr a))
        (r₀ := 0) ⟨r, hr, Or.inl (sub_nonneg.2 hfr')⟩ hneg0 hneg0
      have hle : f a t ≤ u := sub_nonneg.1 (htm.elim id id)
      have hcl : ∀ s ∈ Icc 0 t, u ≤ f a s := by
        intro s hs
        rw [← closure_Ico ht0.ne] at hs
        exact le_on_closure (fun x hx => (sub_neg.1 (htlt x hx).1).le) continuousOn_const
          (hfr a).continuousOn hs
      exact ⟨t, ht0, le_antisymm hle (hcl t (right_mem_Icc.2 ht0.le)), hcl⟩
    have hRr : R ≤ r₁ := by
      by_contra h
      exact (hstay r₁ ⟨hr₁.le, (not_le.1 h).le⟩).ne' hlev
    have hbefore' := hneg1 r₁ hr₁.le fun s hs => hu1.trans_le (hbefore s hs)
    -- after that the friction is too small to stop it
    have henergy : ∀ r, r₁ ≤ r → (∀ s ∈ Icc 0 r, m a s ≤ 0) → φp ≤ f a r → δ / 2 ≤ E a r := by
      intro r hr hmneg hfp
      have hanti := antitoneOn_orbit (hf a) hGc (r := r) fun x hx =>
        hmneg x (Ioo_subset_Icc_self hx)
      have hr1r : r₁ ∈ Icc 0 r := ⟨hr₁.le, hr⟩
      have hrr : r ∈ Icc 0 r := right_mem_Icc.2 (hr₁.le.trans hr)
      have hspeed : ∀ s ∈ Icc r₁ r, -(s * m a s) ≤ V := by
        intro s hs
        have hs0 : 0 ≤ s := hr₁.le.trans hs.1
        have hsr : s ∈ Icc 0 r := ⟨hs0, hs.2⟩
        have hfs : f a s ∈ Icc φp φm := by
          have h3 := hanti hsr hrr hs.2
          have h4 := hanti (left_mem_Icc.2 (hr₁.le.trans hr)) hsr hs0
          rw [(hf a).apply_zero] at h4
          exact ⟨hfp.trans h3, h4.trans ham.le⟩
        have hEs := hEanti a (le_refl (0 : ℝ)) (hs0 : s ∈ Ici 0) hs0
        rw [hE0] at hEs
        simp only [hEdef, radialEnergyAlong] at hEs
        have h5 := (abs_le.1 (hC _ hfs)).2
        have h6 := (abs_le.1 (hC a ⟨by linarith, ham.le⟩)).1
        refine le_sqrt_of_sq_le ?_
        rw [neg_sq]
        change (s * radialMean d G (f a) s) ^ 2 ≤ 4 * C
        linarith
      set κ := (d - 1) * V / R with hκ
      have hmono : MonotoneOn (fun s => E a s - κ * f a s) (Icc r₁ r) := by
        have hdF : ∀ s, HasDerivAt (fun s => E a s - κ * f a s)
            (-((d - 1) * s * m a s ^ 2) - κ * (s * m a s)) s := fun s =>
          (hasDerivAt_radialEnergyAlong (hf a) hGc hd1 hW s).sub
            (((hf a).hasDerivAt hGc s).const_mul κ)
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
          (fun s _ => (hdF s).continuousAt.continuousWithinAt)
          (fun s _ => (hdF s).hasDerivWithinAt) fun s hs => ?_
        rw [interior_Icc] at hs
        have hs0 : 0 < s := hr₁.trans hs.1
        have hms := hmneg s ⟨hs0.le, hs.2.le⟩
        have h3 := hspeed s (Ioo_subset_Icc_self hs)
        have h4 : -(s * m a s) * R ≤ V * s :=
          mul_le_mul h3 (hRr.trans hs.1.le) hR0.le (Real.sqrt_nonneg _)
        have h5 : -(m a s) * s ≤ V * s / R := by
          rw [le_div_iff₀ hR0]
          refine le_trans ?_ (le_trans h4 le_rfl) |>.trans le_rfl
          exact le_of_eq (by ring)
        have h6 : -(m a s) ≤ V / R := by
          rw [mul_div_right_comm] at h5
          exact le_of_mul_le_mul_right h5 hs0
        have h7 : 0 ≤ (d - 1) * s * -(m a s) * (V / R - -(m a s)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hs0.le) (neg_nonneg.2 hms))
            (sub_nonneg.2 h6)
        have e : -((d - 1) * s * m a s ^ 2) - κ * (s * m a s)
            = (d - 1) * s * -(m a s) * (V / R - -(m a s)) := by
          rw [hκ]
          ring
        rw [e]
        exact h7
      have h3 := hmono (left_mem_Icc.2 hr) (right_mem_Icc.2 hr) hr
      dsimp only at h3
      have h4 : δ ≤ E a r₁ := by
        simp only [hEdef, radialEnergyAlong, hlev, hδ]
        nlinarith [sq_nonneg (r₁ * radialMean d G (f a) r₁)]
      have h5 : f a r₁ - f a r ≤ φm - φp := by
        rw [hlev]
        linarith
      have hκ0 : 0 ≤ κ := by
        have : 0 ≤ (d : ℝ) - 1 := by linarith
        positivity
      have h6 : κ * (φm - φp) ≤ δ / 2 := by
        have h7 : 2 * (d - 1) * V * (φm - φp) ≤ δ * R := by
          rw [hR, mul_add, mul_div_cancel₀ _ hδ0.ne']
          linarith
        rw [hκ, div_mul_eq_mul_div, div_le_iff₀ hR0]
        linarith
      have h8 := mul_le_mul_of_nonneg_left h5 hκ0
      linarith
    by_contra hcon
    -- otherwise the velocity stays negative and the field above `φp`
    have hall : ∀ r, 0 ≤ r → m a r < 0 ∧ φp ≤ f a r := by
      intro r hr
      rcases le_or_gt r r₁ with h | h
      · exact ⟨hbefore' r ⟨hr, h⟩, by linarith [hbefore r ⟨hr, h⟩]⟩
      have hm1 : m a r₁ < 0 := hbefore' r₁ (right_mem_Icc.2 hr₁.le)
      have hf1 : φp - f a r₁ < 0 := by
        rw [hlev]
        linarith
      by_contra hbad
      obtain ⟨t, ht1, htm, htlt⟩ := exists_first (F := m a) (H := fun s => φp - f a s) (hmr a)
        (continuous_const.sub (hfr a)) (r₀ := r₁) (by
          refine ⟨r, h.le, ?_⟩
          rcases not_and_or.1 hbad with h' | h'
          · exact Or.inl (not_lt.1 h')
          · exact Or.inr (sub_nonneg.2 (not_le.1 h').le)) hm1 hf1
      have ht0 : 0 < t := hr₁.trans ht1
      have hlt : ∀ s ∈ Ico 0 t, m a s < 0 := by
        intro s hs
        rcases le_or_gt s r₁ with h' | h'
        · exact hbefore' s ⟨hs.1, h'⟩
        · exact (htlt s ⟨h'.le, hs.2⟩).1
      have hmt : m a t ≤ 0 := by
        have hcl : t ∈ closure (Ico 0 t) := by
          rw [closure_Ico ht0.ne]
          exact right_mem_Icc.2 ht0.le
        exact le_on_closure (fun x hx => (hlt x hx).le) (hmr a).continuousOn continuousOn_const hcl
      have hmt' : ∀ s ∈ Icc 0 t, m a s ≤ 0 := by
        intro s hs
        rcases hs.2.eq_or_lt with h' | h'
        · rw [h']
          exact hmt
        · exact (hlt s ⟨hs.1, h'⟩).le
      have hft : φp ≤ f a t := by
        by_contra h'
        -- then it has passed `φp` before `t`
        have h'' : ∀ᶠ s in 𝓝[<] t, f a s < φp :=
          ((hfr a).continuousAt.eventually_lt_const (not_le.1 h')).filter_mono nhdsWithin_le_nhds
        obtain ⟨s, hs1, hs2⟩ := (h''.and (Ioo_mem_nhdsLT ht0)).exists
        exact hcon ⟨s, hs2.1, hs1, fun x hx => hlt x ⟨hx.1, hx.2.trans_lt hs2.2⟩⟩
      have hEt := henergy t ht1.le hmt' hft
      have hmz : m a t = 0 := by
        rcases htm with h' | h'
        · exact le_antisymm hmt h'
        by_contra hne
        have hft0 : f a t = φp := le_antisymm (sub_nonneg.1 h') hft
        have hmlt : m a t < 0 := lt_of_le_of_ne hmt hne
        -- then it passes `φp`
        have h1' : ∀ᶠ s in 𝓝 t, m a s < 0 := (hmr a).continuousAt.eventually_lt_const hmlt
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1'
        have hmneg : ∀ s ∈ Icc 0 (t + ε / 2), m a s < 0 := by
          intro s hs
          rcases lt_or_ge s t with h'' | h''
          · exact hlt s ⟨hs.1, h''⟩
          · refine hball ?_
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h'')]
            linarith [hs.2]
        have hsa : StrictAntiOn (f a) (Icc t (t + ε / 2)) := by
          refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) (hfr a).continuousOn
            (fun s _ => ((hf a).hasDerivAt hGc s).hasDerivWithinAt) fun s hs => ?_
          rw [interior_Icc] at hs
          exact mul_neg_of_pos_of_neg (ht0.trans hs.1)
            (hmneg s ⟨(ht0.trans hs.1).le, hs.2.le⟩)
        have h3 := hsa (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
          (lt_add_of_pos_right t (half_pos hε))
        exact hcon ⟨t + ε / 2, by positivity, h3.trans_eq hft0, hmneg⟩
      have hWt : δ / 2 ≤ -W (f a t) := by
        have h3 := hEt
        simp only [hEdef, radialEnergyAlong] at h3
        rw [show radialMean d G (f a) t = 0 from hmz] at h3
        simpa using h3
      have hfta : f a t ≤ u := by
        have h3 := antitoneOn_orbit (hf a) hGc (r := t) (fun x hx => hmt' x
          (Ioo_subset_Icc_self hx)) ⟨hr₁.le, ht1.le⟩ (right_mem_Icc.2 ht0.le) ht1.le
        rwa [hlev] at h3
      have hf1' : φ1 < f a t := by
        by_contra h'
        have h3 := hWnonneg (f a t) ⟨hft, not_lt.1 h'⟩
        linarith
      exact false_of_velocity_zero (hf a) hGc hd1 ht0 hlt hmz
        (hGneg _ ⟨hf1'.le, hfta.trans_lt hu2⟩)
    obtain ⟨L, hL, hGL, hEL, -⟩ := exists_tendsto_of_decreasing (hf a) hGc hd1 hW
      (fun r hr => (hall r hr).1.le) (b := φp) fun r hr => (hall r hr).2
    have hLp : φp ≤ L := ge_of_tendsto hL (by
      filter_upwards [eventually_ge_atTop 0] with r hr using (hall r hr).2)
    have hLu : L ≤ u := le_of_tendsto hL (by
      filter_upwards [eventually_ge_atTop r₁] with r hr
      have h3 := antitoneOn_orbit (hf a) hGc (r := r) (fun x hx => (hall x hx.1.le).1.le)
        ⟨hr₁.le, hr⟩ (right_mem_Icc.2 (hr₁.le.trans hr)) hr
      rwa [hlev] at h3)
    have hWL : δ / 2 ≤ -W L := ge_of_tendsto hEL (by
      filter_upwards [eventually_ge_atTop r₁] with r hr
      exact henergy r hr (fun s hs => (hall s hs.1).1.le) (hall r (hr₁.le.trans hr)).2)
    have hL1 : φ1 < L := by
      by_contra h'
      have h3 := hWnonneg L ⟨hLp, not_lt.1 h'⟩
      linarith
    exact (hGneg L ⟨hL1.le, hLu.trans_lt hu2⟩).ne hGL
  -- hence there is a start in between
  obtain ⟨a, haI, haA, haB⟩ : ∃ a ∈ Ico φ1 φm, a ∉ A ∧ a ∉ B := by
    by_contra hcon
    have hsub : Ico φ1 φm ⊆ A ∪ B := fun a ha => by
      by_contra h
      exact hcon ⟨a, ha, fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩
    obtain ⟨a, -, haA, haB⟩ := isPreconnected_Ico A B hAo hBo hsub
      (by rwa [inter_comm] : (Ico φ1 φm ∩ A).Nonempty) ⟨φ1, ⟨le_rfl, h13⟩, h1B⟩
    exact hAB a haA haB
  have ha1 : φ1 < a := lt_of_le_of_ne haI.1 fun h => haB (h ▸ h1B)
  have hfa0 : f a 0 = a := (hf a).apply_zero
  have hENB : ∀ r, 0 ≤ r → (∀ s ∈ Icc 0 r, φp < f a s) → 0 ≤ E a r := fun r hr h =>
    not_lt.1 fun h' => haB ⟨r, hr, h', h⟩
  -- this motion goes down for ever and stays above `φp`
  have hall : ∀ r, 0 ≤ r → m a r < 0 ∧ φp < f a r := by
    intro r hr
    by_contra hbad
    have hf0 : φp - f a 0 < 0 := by
      rw [hfa0]
      linarith
    obtain ⟨t, ht0, htm, htlt⟩ := exists_first (F := m a) (H := fun s => φp - f a s) (hmr a)
      (continuous_const.sub (hfr a)) (r₀ := 0) (by
        refine ⟨r, hr, ?_⟩
        rcases not_and_or.1 hbad with h' | h'
        · exact Or.inl (not_lt.1 h')
        · exact Or.inr (sub_nonneg.2 (not_lt.1 h'))) (hm0 a haI) hf0
    have hcl : t ∈ closure (Ico 0 t) := by
      rw [closure_Ico ht0.ne]
      exact right_mem_Icc.2 ht0.le
    have hmt : m a t ≤ 0 :=
      le_on_closure (fun x hx => (htlt x hx).1.le) (hmr a).continuousOn continuousOn_const hcl
    have hft : φp ≤ f a t :=
      le_on_closure (fun x hx => (sub_neg.1 (htlt x hx).2).le) continuousOn_const
        (hfr a).continuousOn hcl
    have hEt : 0 ≤ E a t := by
      have h : ∀ x ∈ Ico 0 t, 0 ≤ E a x := fun x hx => hENB x hx.1 fun s hs =>
        sub_neg.1 (htlt s ⟨hs.1, hs.2.trans_lt hx.2⟩).2
      exact le_on_closure h continuousOn_const
        (hEc.comp (by fun_prop : Continuous fun x : ℝ => (a, x))).continuousOn hcl
    have hfta : f a t ≤ a := by
      have h := antitoneOn_orbit (hf a) hGc (r := t)
        (fun x hx => (htlt x ⟨hx.1.le, hx.2⟩).1.le) (left_mem_Icc.2 ht0.le)
        (right_mem_Icc.2 ht0.le) ht0.le
      rwa [hfa0] at h
    rcases hft.eq_or_lt with hfp | hfp
    · rcases hmt.lt_or_eq with hm' | hm'
      · -- it passes `φp`
        have h1' : ∀ᶠ s in 𝓝 t, m a s < 0 := (hmr a).continuousAt.eventually_lt_const hm'
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1'
        have hmneg : ∀ s ∈ Icc 0 (t + ε / 2), m a s < 0 := by
          intro s hs
          rcases lt_or_ge s t with h'' | h''
          · exact (htlt s ⟨hs.1, h''⟩).1
          · refine hball ?_
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h'')]
            linarith [hs.2]
        have hsa : StrictAntiOn (f a) (Icc t (t + ε / 2)) := by
          refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) (hfr a).continuousOn
            (fun s _ => ((hf a).hasDerivAt hGc s).hasDerivWithinAt) fun s hs => ?_
          rw [interior_Icc] at hs
          exact mul_neg_of_pos_of_neg (ht0.trans hs.1)
            (hmneg s ⟨(ht0.trans hs.1).le, hs.2.le⟩)
        have h3 := hsa (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
          (lt_add_of_pos_right t (half_pos hε))
        exact haA ⟨t + ε / 2, by positivity, h3.trans_eq hfp.symm, hmneg⟩
      · have h := (hf a).eq_of_equilibrium hG hd1 hGp ht0 hfp.symm hm'
        linarith
    · have hmz : m a t = 0 := by
        rcases htm with h' | h'
        · exact le_antisymm hmt h'
        · exact absurd (sub_nonneg.1 h') (not_le.2 hfp)
      have hUt : W (f a t) ≤ 0 := by
        have h := hEt
        simp only [hEdef, radialEnergyAlong] at h
        rw [show radialMean d G (f a) t = 0 from hmz] at h
        simpa using h
      have h1t : φ1 ≤ f a t := not_lt.1 fun h => not_le.2 (hpos _ ⟨hfp, h⟩) hUt
      exact false_of_velocity_zero (hf a) hGc hd1 ht0 (fun x hx => (htlt x hx).1) hmz
        (hGneg _ ⟨h1t, hfta.trans_lt haI.2⟩)
  have hle : ∀ r, 0 ≤ r → f a r ≤ a := fun r hr => by
    have h := antitoneOn_orbit (hf a) hGc (r := r) (fun x hx => (hall x hx.1.le).1.le)
      (left_mem_Icc.2 hr) (right_mem_Icc.2 hr) hr
    rwa [hfa0] at h
  obtain ⟨L, hL, hGL, hEL, hvL⟩ := exists_tendsto_of_decreasing (hf a) hGc hd1 hW
    (fun r hr => (hall r hr).1.le) (b := φp) fun r hr => (hall r hr).2.le
  have hLp : L = φp := by
    have h3 : φp ≤ L := ge_of_tendsto hL (by
      filter_upwards [eventually_ge_atTop 0] with r hr using (hall r hr).2.le)
    have h4 : L ≤ a := le_of_tendsto hL (by
      filter_upwards [eventually_ge_atTop 0] with r hr using hle r hr)
    have h5 : 0 ≤ -W L := ge_of_tendsto hEL (by
      filter_upwards [eventually_ge_atTop 0] with r hr
      exact hENB r hr fun s hs => (hall s hs.1).2)
    rcases h3.eq_or_lt with h | h
    · exact h.symm
    have h6 : φ1 ≤ L := not_lt.1 fun h' => absurd (hpos L ⟨h, h'⟩) (by linarith)
    exact absurd hGL (hGneg L ⟨h6, h4.trans_lt haI.2⟩).ne
  rw [hLp] at hL
  refine ⟨a, ⟨ha1, haI.2⟩, f a, hf a, fun r hr => ⟨(hall r hr).1, (hall r hr).2, hle r hr⟩,
    hL, hvL⟩

end PhysicsMath.Mathematics
