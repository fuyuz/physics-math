module

public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.RadialInitialValue

/-!
# The radial equation as a motion with friction

A solution of `φ'' + (d - 1) φ'/r = G(φ)` moves as a particle in the potential `-W`, `W' = G`, with
friction: the energy `φ'²/2 - W(φ)` decreases, a velocity that is negative cannot vanish where
`G < 0`, and a solution that decreases and is bounded below comes to rest at a zero of `G`.
Pure analysis; no physical assumption is used.

## Main definitions
- `radialEnergyAlong d G W f`

## Main results
- `antitoneOn_radialEnergyAlong`
- `false_of_velocity_zero`
- `exists_lt_of_velocity_neg`: a falling field can be followed further
- `sub_le_radialEnergyAlong`: friction takes little energy at large radii
- `exists_tendsto_of_decreasing`
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology NNReal

namespace PhysicsMath.Mathematics

/-- A function with a limit whose derivative has a limit: the latter is `0`. -/
theorem eq_zero_of_tendsto_of_tendsto_deriv {f f' : ℝ → ℝ} {L l : ℝ}
    (hf : ∀ r, HasDerivAt f (f' r) r) (h : Tendsto f atTop (𝓝 L)) (h' : Tendsto f' atTop (𝓝 l)) :
    l = 0 := by
  have hex : ∀ r : ℝ, ∃ c ∈ Ioo r (r + 1), f' c = f (r + 1) - f r := by
    intro r
    have hc : ContinuousOn f (Icc r (r + 1)) := fun s _ => (hf s).continuousAt.continuousWithinAt
    obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_one r) hc fun s _ => hf s
    exact ⟨c, hc, by rw [e, add_sub_cancel_left, div_one]⟩
  choose c hc e using hex
  have hct : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun r => (hc r).1.le) tendsto_id
  have h1 : Tendsto (fun r => f (r + 1) - f r) atTop (𝓝 (L - L)) :=
    (h.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub h
  rw [sub_self] at h1
  exact tendsto_nhds_unique (h'.comp hct) (h1.congr fun r => (e r).symm)

/-- The set of parameters for which a continuous function is negative on a compact set is open. -/
theorem isOpen_forall_neg {F : ℝ × ℝ → ℝ} (hF : Continuous F) {S : Set ℝ}
    (hS : IsCompact S) : IsOpen {a | ∀ s ∈ S, F (a, s) < 0} := by
  refine isOpen_iff_mem_nhds.2 fun a ha => ?_
  exact hS.eventually_forall_of_forall_eventually (P := fun a s => F (a, s) < 0) fun s hs =>
    hF.continuousAt.eventually_lt_const (ha s hs)

/-- The first radius at which one of two continuous functions is nonnegative. -/
theorem exists_first {F H : ℝ → ℝ} (hF : Continuous F) (hH : Continuous H) {r₀ : ℝ}
    (hex : ∃ r, r₀ ≤ r ∧ (0 ≤ F r ∨ 0 ≤ H r)) (hF0 : F r₀ < 0) (hH0 : H r₀ < 0) :
    ∃ s, r₀ < s ∧ (0 ≤ F s ∨ 0 ≤ H s) ∧ ∀ t ∈ Ico r₀ s, F t < 0 ∧ H t < 0 := by
  set S := Ici r₀ ∩ ({r | 0 ≤ F r} ∪ {r | 0 ≤ H r}) with hS
  have hclosed : IsClosed S := isClosed_Ici.inter
    ((isClosed_le continuous_const hF).union (isClosed_le continuous_const hH))
  have hbdd : BddBelow S := ⟨r₀, fun r hr => hr.1⟩
  have hne : S.Nonempty := hex
  have hmem := hclosed.csInf_mem hne hbdd
  refine ⟨sInf S, lt_of_le_of_ne hmem.1 fun h => ?_, hmem.2, fun t ht => ?_⟩
  · rcases hmem.2 with h' | h' <;> rw [mem_ofPred_eq, ← h] at h'
    · exact absurd h' (not_le.2 hF0)
    · exact absurd h' (not_le.2 hH0)
  · have h : t ∉ S := fun h => not_lt.2 (csInf_le hbdd h) ht.2
    exact ⟨not_le.1 fun h' => h ⟨ht.1, Or.inl h'⟩, not_le.1 fun h' => h ⟨ht.1, Or.inr h'⟩⟩

/-! ### The motion with friction -/

section Motion

variable {d : ℕ} {G W f : ℝ → ℝ} {K : ℝ≥0} {a : ℝ}

/-- The energy `v²/2 - W(f)` of the particle with the velocity `v = r m(r)`. -/
noncomputable def radialEnergyAlong (d : ℕ) (G W f : ℝ → ℝ) (r : ℝ) : ℝ :=
  (r * radialMean d G f r) ^ 2 / 2 - W (f r)

theorem hasDerivAt_radialEnergyAlong (hf : IsRadialOrbit d G a f) (hG : Continuous G) (hd : 1 ≤ d)
    (hW : ∀ u, HasDerivAt W (G u) u) (r : ℝ) :
    HasDerivAt (radialEnergyAlong d G W f) (-((d - 1) * r * radialMean d G f r ^ 2)) r := by
  refine ((((hf.hasDerivAt_velocity hG hd r).fun_pow 2).div_const 2).sub
    ((hW (f r)).comp r (hf.hasDerivAt hG r))).congr_deriv ?_
  push_cast
  ring

theorem antitoneOn_radialEnergyAlong (hf : IsRadialOrbit d G a f) (hG : Continuous G) (hd : 1 ≤ d)
    (hW : ∀ u, HasDerivAt W (G u) u) : AntitoneOn (radialEnergyAlong d G W f) (Ici 0) := by
  have h := hasDerivAt_radialEnergyAlong hf hG hd hW
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun r _ => (h r).continuousAt.continuousWithinAt) (fun r _ => (h r).hasDerivWithinAt)
    fun r hr => ?_
  rw [interior_Ici] at hr
  have hd' : (0 : ℝ) ≤ d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact neg_nonpos.2 (mul_nonneg (mul_nonneg hd' hr.out.le) (sq_nonneg _))

/-- While the velocity is negative, the field decreases. -/
theorem antitoneOn_orbit (hf : IsRadialOrbit d G a f) (hG : Continuous G) {r : ℝ}
    (h : ∀ s ∈ Ioo 0 r, radialMean d G f s ≤ 0) : AntitoneOn f (Icc 0 r) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 r) hf.continuous.continuousOn
    (fun s _ => (hf.hasDerivAt hG s).hasDerivWithinAt) fun s hs => ?_
  rw [interior_Icc] at hs
  exact mul_nonpos_of_nonneg_of_nonpos hs.1.le (h s hs)

/-- The velocity cannot come back to `0` where the force is negative. -/
theorem false_of_velocity_zero (hf : IsRadialOrbit d G a f) (hG : Continuous G)
    (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) (h : ∀ t ∈ Ico 0 s, radialMean d G f t < 0)
    (h0 : radialMean d G f s = 0) (hF : G (f s) < 0) : False := by
  have hdv := hf.hasDerivAt_velocity hG hd s
  rw [h0, mul_zero, sub_zero] at hdv
  have h1 : Tendsto (slope (fun r => r * radialMean d G f r) s) (𝓝[<] s) (𝓝 (G (f s))) :=
    (hasDerivAt_iff_tendsto_slope.1 hdv).mono_left (nhdsLT_le_nhdsNE s)
  have h2 : ∀ᶠ t in 𝓝[<] s, 0 ≤ slope (fun r => r * radialMean d G f r) s t := by
    filter_upwards [Ioo_mem_nhdsLT hs] with t ht
    rw [slope_def_field, h0, mul_zero, sub_zero]
    exact div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht.1.le
      (h t ⟨ht.1.le, ht.2⟩).le) (sub_nonpos.2 ht.2.le)
  exact not_le.2 hF (ge_of_tendsto h1 h2)

/-- While the velocity is negative, the field can be followed past its present value. -/
theorem exists_lt_of_velocity_neg (hf : IsRadialOrbit d G a f) (hG : Continuous G) {t : ℝ}
    (ht : 0 < t) (h : ∀ s ∈ Icc 0 t, radialMean d G f s < 0) :
    ∃ r, t < r ∧ f r < f t ∧ ∀ s ∈ Icc 0 r, radialMean d G f s < 0 := by
  have h' : ∀ᶠ s in 𝓝 t, radialMean d G f s < 0 :=
    (continuous_radialMean hG hf.continuous).continuousAt.eventually_lt_const
      (h t (right_mem_Icc.2 ht.le))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h'
  have hneg : ∀ s ∈ Icc 0 (t + ε / 2), radialMean d G f s < 0 := by
    intro s hs
    rcases le_or_gt s t with hst | hst
    · exact h s ⟨hs.1, hst⟩
    · refine hball ?_
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst.le)]
      linarith [hs.2]
  have hanti : StrictAntiOn f (Icc t (t + ε / 2)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hf.continuous.continuousOn
      (fun s _ => (hf.hasDerivAt hG s).hasDerivWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    exact mul_neg_of_pos_of_neg (ht.trans hs.1) (hneg s ⟨(ht.trans hs.1).le, hs.2.le⟩)
  have hlt := lt_add_of_pos_right t (half_pos hε)
  exact ⟨t + ε / 2, hlt, hanti (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt, hneg⟩

/-- **Friction takes little energy at large radii**: from a radius `R` on, a particle whose speed
is at most `V` loses at most `(d - 1) V / R` times the distance it moves down. -/
theorem sub_le_radialEnergyAlong (hf : IsRadialOrbit d G a f) (hG : Continuous G) (hd : 1 ≤ d)
    (hW : ∀ u, HasDerivAt W (G u) u) {R V r₁ r : ℝ} (hR : 0 < R) (hRr : R ≤ r₁) (hr : r₁ ≤ r)
    (hm : ∀ s ∈ Icc r₁ r, radialMean d G f s ≤ 0)
    (hV : ∀ s ∈ Icc r₁ r, -(s * radialMean d G f s) ≤ V) :
    radialEnergyAlong d G W f r₁ - (d - 1) * V / R * (f r₁ - f r)
      ≤ radialEnergyAlong d G W f r := by
  have hd' : (0 : ℝ) ≤ d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set κ := (d - 1) * V / R with hκ
  have hmono : MonotoneOn (fun s => radialEnergyAlong d G W f s - κ * f s) (Icc r₁ r) := by
    have hdF : ∀ s, HasDerivAt (fun s => radialEnergyAlong d G W f s - κ * f s)
        (-((d - 1) * s * radialMean d G f s ^ 2) - κ * (s * radialMean d G f s)) s := fun s =>
      (hasDerivAt_radialEnergyAlong hf hG hd hW s).sub ((hf.hasDerivAt hG s).const_mul κ)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s _ => (hdF s).continuousAt.continuousWithinAt)
      (fun s _ => (hdF s).hasDerivWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    have hs' := Ioo_subset_Icc_self hs
    have hs0 : 0 < s := hR.trans_le (hRr.trans hs'.1)
    have hms := hm s hs'
    have h1 : -(radialMean d G f s) * R ≤ V := by
      refine le_trans ?_ (hV s hs')
      rw [← mul_neg, mul_comm s]
      exact mul_le_mul_of_nonneg_left (hRr.trans hs'.1) (neg_nonneg.2 hms)
    have h2 : -(radialMean d G f s) ≤ V / R := (le_div_iff₀ hR).2 h1
    have e : -((d - 1) * s * radialMean d G f s ^ 2) - κ * (s * radialMean d G f s)
        = (d - 1) * s * -(radialMean d G f s) * (V / R - -(radialMean d G f s)) := by
      rw [hκ]
      ring
    rw [e]
    exact mul_nonneg (mul_nonneg (mul_nonneg hd' hs0.le) (neg_nonneg.2 hms)) (sub_nonneg.2 h2)
  have h := hmono (left_mem_Icc.2 hr) (right_mem_Icc.2 hr) hr
  dsimp only at h
  linarith

/-- **A decreasing motion that stays above a level** comes to rest at an equilibrium. -/
theorem exists_tendsto_of_decreasing (hf : IsRadialOrbit d G a f) (hG : Continuous G)
    (hd : 1 ≤ d) (hW : ∀ u, HasDerivAt W (G u) u) {b : ℝ}
    (hm : ∀ r, 0 ≤ r → radialMean d G f r ≤ 0) (hb : ∀ r, 0 ≤ r → b ≤ f r) :
    ∃ L, Tendsto f atTop (𝓝 L) ∧ G L = 0 ∧
      Tendsto (radialEnergyAlong d G W f) atTop (𝓝 (-W L)) ∧
      Tendsto (fun r => r * radialMean d G f r) atTop (𝓝 0) := by
  have hanti : ∀ r, 0 ≤ r → AntitoneOn f (Icc 0 r) := fun r _ =>
    antitoneOn_orbit hf hG fun s hs => hm s hs.1.le
  have hmax : Antitone fun r => f (max r 0) := fun r s hrs =>
    hanti (max s 0) (le_max_right _ _)
      ⟨le_max_right _ _, max_le_max_right _ hrs⟩ (right_mem_Icc.2 (le_max_right _ _))
      (max_le_max_right _ hrs)
  have hbdd : BddBelow (range fun r => f (max r 0)) :=
    ⟨b, by rintro _ ⟨r, rfl⟩; exact hb _ (le_max_right _ _)⟩
  set L := ⨅ r, f (max r 0) with hL
  have hfL : Tendsto f atTop (𝓝 L) := by
    refine (tendsto_atTop_ciInf hmax hbdd).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with r hr
    rw [max_eq_left hr]
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun u => (hW u).continuousAt
  have hWL : Tendsto (fun r => W (f r)) atTop (𝓝 (W L)) := (hWc.tendsto L).comp hfL
  -- the energy decreases and is bounded below
  have hEmax : Antitone fun r => radialEnergyAlong d G W f (max r 0) := fun r s hrs =>
    antitoneOn_radialEnergyAlong hf hG hd hW (le_max_right _ _ : (0 : ℝ) ≤ max r 0)
      (le_max_right _ _)
      (max_le_max_right _ hrs)
  have hEbdd : BddBelow (range fun r => radialEnergyAlong d G W f (max r 0)) := by
    have h1 : ∀ᶠ r in atTop, W (f r) < W L + 1 := hWL.eventually_lt_const (lt_add_one _)
    obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 h1
    refine ⟨-(W L + 1), ?_⟩
    rintro _ ⟨r, rfl⟩
    have h2 := hEmax (le_max_left r (max r₁ 0))
    have h3 : max (max r (max r₁ 0)) 0 = max r (max r₁ 0) :=
      max_eq_left (le_trans (le_max_right _ _) (le_max_right _ _))
    have h4 := hr₁ (max r (max r₁ 0)) (le_trans (le_max_left _ _) (le_max_right _ _))
    simp only [h3] at h2
    refine le_trans ?_ h2
    unfold radialEnergyAlong
    nlinarith [sq_nonneg (max r (max r₁ 0) * radialMean d G f (max r (max r₁ 0)))]
  set Einf := ⨅ r, radialEnergyAlong d G W f (max r 0)
  have hE : Tendsto (radialEnergyAlong d G W f) atTop (𝓝 Einf) := by
    refine (tendsto_atTop_ciInf hEmax hEbdd).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with r hr
    rw [max_eq_left hr]
  -- hence the velocity has a limit, which is `0`
  have hsq : Tendsto (fun r => (r * radialMean d G f r) ^ 2) atTop (𝓝 (2 * (Einf + W L))) := by
    refine ((hE.add hWL).const_mul 2).congr fun r => ?_
    unfold radialEnergyAlong
    ring
  have hv : Tendsto (fun r => r * radialMean d G f r) atTop (𝓝 (-√(2 * (Einf + W L)))) := by
    refine hsq.sqrt.neg.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with r hr
    rw [sqrt_sq_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hr (hm r hr)), neg_neg]
  have h0 := eq_zero_of_tendsto_of_tendsto_deriv (hf.hasDerivAt hG) hfL hv
  rw [h0] at hv
  have hmean : Tendsto (radialMean d G f) atTop (𝓝 0) := by
    have h := hv.mul tendsto_inv_atTop_zero
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with r hr
    rw [mul_comm r, mul_inv_cancel_right₀ hr]
  have hacc : Tendsto (fun r => G (f r) - (d - 1) * radialMean d G f r) atTop (𝓝 (G L)) := by
    have h := ((hG.tendsto L).comp hfL).sub (hmean.const_mul ((d : ℝ) - 1))
    rwa [mul_zero, sub_zero] at h
  have hGL := eq_zero_of_tendsto_of_tendsto_deriv (hf.hasDerivAt_velocity hG hd) hv hacc
  refine ⟨L, hfL, hGL, ?_, hv⟩
  have h : Tendsto (fun r => (r * radialMean d G f r) ^ 2 / 2 - W (f r)) atTop
      (𝓝 (0 ^ 2 / 2 - W L)) := ((hv.pow 2).div_const 2).sub hWL
  rwa [zero_pow two_ne_zero, zero_div, zero_sub] at h

end Motion

end PhysicsMath.Mathematics
