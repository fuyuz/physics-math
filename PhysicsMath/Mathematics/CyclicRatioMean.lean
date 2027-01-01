module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import PhysicsMath.Mathematics.CyclicGeomMean
public import PhysicsMath.Mathematics.CyclicRatio
public import PhysicsMath.Mathematics.SchwarzPick

/-!
# The mean factor of a wave on a cycle maps the upper half-plane into itself

For an exponent `z` in the upper half-plane let `r i` be the factors of `CyclicRatio.lean` and `ζ`
the mean of their logarithms, so that `e^ζ` is their geometric mean. With the geometric means `x`,
`y` of `F`, `G` the function `H z = x e^ζ + y e^(-ζ)` is holomorphic and maps the upper half-plane
into itself, because `0 < Im ζ < π` and `∏ |r i|² > ∏ G i / F i`. At the boundary point `0` it has
the value `x + y` and the slope `(x - y) ∑ m / (N J)`, which depend on the numbers on the bonds and
sites only through `x`, `y`, `J` and `∑ m`. If all bonds and all sites are equal, then
`H z = x + y + m z`. Pure mathematics; no physical assumption is used.

The use of a holomorphic map of the upper half-plane into itself for Markov processes on a ring is
due to Xu and Meng.

## Main definitions
- `cyclicMeanLog r`: the mean of the logarithms
- `uniformSymbol x y ζ = x e^ζ + y e^(-ζ)`

## Main results
- `IsCyclicRatio.sum_log_normSq_gt`: `∏ |r i|² > ∏ G i / F i`
- `IsCyclicRatio.uniformSymbol_im_pos`: **`Im H > 0`**
- `exists_meanMap`: **the map `H`** with its value and its slope at `0`

## References
- R. Xu, C. Meng, *Kinetic heterogeneity tightens thermodynamic bounds on spectra of Markov cycles*,
  arXiv:2608.22934 (2026)
-/

@[expose] public section

open Asymptotics Complex Filter Finset Topology

namespace PhysicsMath.Mathematics

variable {N : ℕ} [NeZero N] {F G m : ZMod N → ℝ} {J : ℝ} {z : ℂ}

/-- The mean of the logarithms of the factors `r i`. -/
noncomputable def cyclicMeanLog (r : ZMod N → ℂ) : ℂ := (∑ i, log (r i)) / N

/-- The exponent, up to an additive constant, of the wave with the mean factor `e^ζ` on the ring
with the uniform rates `x` and `y`: `x e^ζ + y e^(-ζ)`. -/
noncomputable def uniformSymbol (x y : ℝ) (ζ : ℂ) : ℂ := x * exp ζ + y * exp (-ζ)

theorem uniformSymbol_im (x y : ℝ) (ζ : ℂ) :
    (uniformSymbol x y ζ).im = Real.sin ζ.im * (x * Real.exp ζ.re - y * Real.exp (-ζ.re)) := by
  simp only [uniformSymbol, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, exp_im,
    neg_re, neg_im, Real.sin_neg]
  ring

/-- The product of the factors is not too small: `∏ |r i|² > ∏ G i / F i`. -/
theorem IsCyclicRatio.sum_log_normSq_gt (h : IsCirculation F G m J) (hz : 0 < z.im)
    {r : ZMod N → ℂ} (hr : IsCyclicRatio F G m z r) :
    ∑ i, Real.log (G i) - ∑ i, Real.log (F i) < ∑ i, Real.log (normSq (r i)) := by
  have hn : ∀ i, 0 < normSq (r i) := fun i => normSq_pos.2 fun h0 => by
    have := (hr i).1
    rw [h0, zero_im] at this
    exact this.false
  have h1 : ∀ i, Real.log (G i) + Real.log (r i).im - Real.log (normSq (r i))
      < Real.log (F (i + 1)) + Real.log (r (i + 1)).im := fun i => by
    have h2 := im_ratio_step (hr i).2
    have h3 := div_pos (hr i).1 (hn i)
    rw [add_sub_assoc, ← Real.log_div (hr i).1.ne' (hn i).ne',
      ← Real.log_mul (h.G_pos i).ne' h3.ne', ← Real.log_mul (h.F_pos _).ne' (hr _).1.ne', h2]
    exact Real.log_lt_log (mul_pos (h.G_pos i) h3)
      (lt_add_of_pos_right _ (mul_pos hz (h.m_pos _)))
  have h2 := sum_lt_sum_of_nonempty univ_nonempty fun i (_ : i ∈ univ) => h1 i
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib,
    sum_cyclic_succ fun i => Real.log (F i), sum_cyclic_succ fun i => Real.log (r i).im] at h2
  linarith

theorem cyclicMeanLog_re (r : ZMod N → ℂ) :
    (cyclicMeanLog r).re = (∑ i, Real.log (normSq (r i))) / (2 * N) := by
  have h1 : ∀ i, Real.log ‖r i‖ = Real.log (normSq (r i)) / 2 := fun i => by
    rw [normSq_eq_norm_sq, Real.log_pow]
    push_cast
    ring
  rw [cyclicMeanLog, ← ofReal_natCast, div_ofReal_re, re_sum]
  simp only [log_re, h1]
  rw [← sum_div, div_div]

theorem cyclicMeanLog_im (r : ZMod N → ℂ) :
    (cyclicMeanLog r).im = (∑ i, arg (r i)) / N := by
  rw [cyclicMeanLog, ← ofReal_natCast, div_ofReal_im, im_sum]
  simp only [log_im]

/-- **The symbol of the mean factor lies in the upper half-plane.** -/
theorem IsCyclicRatio.uniformSymbol_im_pos (h : IsCirculation F G m J) (hz : 0 < z.im)
    {r : ZMod N → ℂ} (hr : IsCyclicRatio F G m z r) :
    0 < (uniformSymbol (cyclicGeomMean F) (cyclicGeomMean G) (cyclicMeanLog r)).im := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have harg : ∀ i, 0 < arg (r i) ∧ arg (r i) < Real.pi := fun i =>
    ⟨(arg_nonneg_iff.2 (hr i).1.le).lt_of_ne fun h0 =>
        (hr i).1.ne (arg_eq_zero_iff.1 h0.symm).2.symm,
      (arg_le_pi _).lt_of_ne fun h0 => (hr i).1.ne' (arg_eq_pi_iff.1 h0).2⟩
  rw [uniformSymbol_im, cyclicMeanLog_im]
  refine mul_pos (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) (sub_pos.2 ?_)
  · exact div_pos (sum_pos (fun i _ => (harg i).1) univ_nonempty) hN
  · have h1 := sum_lt_sum_of_nonempty univ_nonempty fun i (_ : i ∈ univ) => (harg i).2
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h1
    rwa [div_lt_iff₀ hN, mul_comm]
  · rw [cyclicGeomMean, cyclicGeomMean, ← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp,
      cyclicMeanLog_re, ← sub_pos]
    have h1 := hr.sum_log_normSq_gt h hz
    have h2 := div_pos (sub_pos.2 h1) hN
    refine h2.trans_eq ?_
    field_simp
    ring

/-- For `z → 0` in the upper half-plane the mean of the logarithms of the factors vanishes like
`z ∑ m / (N J)`. -/
private theorem isLittleO_cyclicMeanLog (h : IsCirculation F G m J) {r : ZMod N → ℂ → ℂ}
    (hr : ∀ z : ℂ, 0 < z.im → IsCyclicRatio F G m z fun i => r i z) {C δ : ℝ} (hδ : 0 < δ)
    (hC : ∀ z : ℂ, 0 < z.im → ‖z‖ < δ → ∀ i, ‖r i z - 1‖ ≤ C * ‖z‖) :
    (fun z => cyclicMeanLog (fun i => r i z) - z * ((∑ i, m i) / (N * J) : ℝ))
      =o[𝓝[{z | 0 < z.im}] 0] fun z => z := by
  set l := 𝓝[{z : ℂ | 0 < z.im}] 0 with hl
  have hJ := ofReal_ne_zero.2 h.J_pos.ne'
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have him : ∀ᶠ z in l, 0 < z.im := self_mem_nhdsWithin
  have hz0 : Tendsto (fun z : ℂ => z) l (𝓝 0) := nhdsWithin_le_nhds
  have hO : ∀ i, (fun z => r i z - 1) =O[l] fun z => z := fun i => by
    refine IsBigO.of_bound C ?_
    filter_upwards [him, hz0 (Metric.ball_mem_nhds 0 hδ)] with z h1 h2
    exact hC z h1 (mem_ball_zero_iff.1 h2) i
  have h1 : ∀ i, Tendsto (fun z => r i z) l (𝓝 1) := fun i => by
    have := ((hO i).trans_tendsto hz0).add_const 1
    simpa using this
  have h2 : ∀ i, (fun z => log (r i z) - (r i z - 1)) =o[l] fun z => z := fun i => by
    have h3 := ((hasStrictDerivAt_log one_mem_slitPlane).hasDerivAt.isLittleO.comp_tendsto
      (h1 i)).trans_isBigO (hO i)
    refine h3.congr_left fun z => ?_
    simp
  have h3 : ∀ i, (fun z => (G i : ℂ) * ((r i z - 1) * ((r i z - 1) / r i z))) =o[l]
      fun z => z := fun i => by
    have h4 : Tendsto (fun z => (r i z - 1) / r i z) l (𝓝 0) := by
      have := ((h1 i).sub_const 1).div (h1 i) one_ne_zero
      rwa [sub_self, zero_div] at this
    have h5 := (hO i).mul_isLittleO ((isLittleO_one_iff ℂ).2 h4)
    simp only [mul_one] at h5
    exact h5.const_mul_left _
  have h4 : ∀ z : ℂ, 0 < z.im → z * ∑ i, (m i : ℂ)
      = ∑ i, (J * (r i z - 1) + G i * ((r i z - 1) * ((r i z - 1) / r i z))) := fun z hz => by
    have h5 := sum_congr rfl fun i (_ : i ∈ univ) => (hr z hz i).2
    rw [sum_add_distrib, sum_cyclic_succ fun i => F i * (r i z - 1), ← mul_sum,
      sum_cyclic_succ fun i => (m i : ℂ), ← sub_eq_iff_eq_add', ← sum_sub_distrib] at h5
    rw [← h5]
    refine sum_congr rfl fun i _ => ?_
    have h6 : r i z ≠ 0 := fun h0 => by
      have : 0 < (r i z).im := (hr z hz i).1
      rw [h0, zero_im] at this
      exact this.false
    have h7 : (F i : ℂ) - G i = J := by exact_mod_cast h.sub_eq i
    rw [← h7]
    field_simp
    ring
  have h5 := (IsLittleO.sum fun i (_ : i ∈ univ) => (h2 i).const_mul_left (J : ℂ)).sub
    (IsLittleO.sum fun i (_ : i ∈ univ) => h3 i)
  have h6 := h5.const_mul_left ((N * J : ℂ)⁻¹)
  refine h6.congr' ?_ .rfl
  filter_upwards [him] with z hz
  have h7 := h4 z hz
  rw [sum_add_distrib, ← mul_sum] at h7
  simp only [cyclicMeanLog, Finset.sum_apply]
  rw [← mul_sum, sum_sub_distrib]
  push_cast
  generalize ∑ i, (G i : ℂ) * ((r i z - 1) * ((r i z - 1) / r i z)) = S at h7 ⊢
  field_simp
  linear_combination h7

/-- **The mean factor as a holomorphic map of the upper half-plane into itself.** With the geometric
means `x` and `y` of `F` and `G`, the function `H z = x e^ζ + y e^(-ζ)` of the mean `ζ` of the
logarithms of the factors for the exponent `z` maps the upper half-plane into itself; at the
boundary point `0` it has the value `x + y` and the slope `(x - y) ∑ m / (N J)`. -/
theorem exists_meanMap (h : IsCirculation F G m J) : ∃ H : ℂ → ℂ,
    DifferentiableOn ℂ H {z | 0 < z.im} ∧ (∀ z : ℂ, 0 < z.im → 0 < (H z).im)
      ∧ (∀ (z : ℂ) (r : ZMod N → ℂ), 0 < z.im → IsCyclicRatio F G m z r →
        H z = uniformSymbol (cyclicGeomMean F) (cyclicGeomMean G) (cyclicMeanLog r))
      ∧ Tendsto (fun ε : ℝ => H (ε * I)) (𝓝[>] 0) (𝓝 ((cyclicGeomMean F + cyclicGeomMean G : ℝ)))
      ∧ Tendsto (fun ε : ℝ => (H (ε * I)).im / ε) (𝓝[>] 0)
        (𝓝 ((cyclicGeomMean F - cyclicGeomMean G) * ((∑ i, m i) / (N * J)))) := by
  obtain ⟨r, hd, hr, C, δ, hδ, hC⟩ := exists_ratioFunctions h
  set x := cyclicGeomMean F
  set y := cyclicGeomMean G
  set ζ : ℂ → ℂ := fun z => cyclicMeanLog fun i => r i z with hζ
  set c := (∑ i, m i) / (N * J) with hc
  have hsymb : Differentiable ℂ (uniformSymbol x y) := by
    unfold uniformSymbol
    fun_prop
  have hζd : DifferentiableOn ℂ ζ {z | 0 < z.im} := by
    simp only [hζ, cyclicMeanLog]
    exact (DifferentiableOn.fun_sum fun i _ => (hd i).clog fun z hz =>
      Or.inr (hr z hz i).1.ne').div_const _
  set l := 𝓝[{z : ℂ | 0 < z.im}] 0 with hl
  have h1 : (fun z => ζ z - z * (c : ℝ)) =o[l] fun z => z := isLittleO_cyclicMeanLog h hr hδ hC
  have hz0 : Tendsto (fun z : ℂ => z) l (𝓝 0) := nhdsWithin_le_nhds
  have h2 : ζ =O[l] fun z => z := by
    have h3 : (fun z : ℂ => z * (c : ℝ)) =O[l] fun z => z := by
      have := (isBigO_refl (fun z : ℂ => z) l).const_mul_left (c : ℂ)
      exact this.congr_left fun z => mul_comm _ _
    exact (h1.isBigO.add h3).congr_left fun z => sub_add_cancel _ _
  have h3 : Tendsto ζ l (𝓝 0) := h2.trans_tendsto hz0
  have h4 : HasDerivAt (uniformSymbol x y) (x - y) 0 := by
    have h5 := ((hasDerivAt_exp (0 : ℂ)).const_mul (x : ℂ)).add
      (((hasDerivAt_neg (0 : ℂ)).cexp).const_mul (y : ℂ))
    refine h5.congr_deriv ?_
    simp [sub_eq_add_neg]
  have h5 : uniformSymbol x y 0 = (x + y : ℝ) := by simp [uniformSymbol]
  have h6 : (fun z => uniformSymbol x y (ζ z) - (x + y : ℝ) - z * ((x - y) * c : ℝ)) =o[l]
      fun z => z := by
    have h7 := (h4.isLittleO.comp_tendsto h3).trans_isBigO
      (h2.congr_left fun z => (sub_zero _).symm)
    refine (h7.add (h1.const_mul_left (x - y : ℂ))).congr_left fun z => ?_
    simp only [Function.comp_apply, h5, sub_zero, smul_eq_mul]
    push_cast
    ring
  have h7 : Tendsto (fun ε : ℝ => (ε : ℂ) * I) (𝓝[>] 0) l := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h8 : Continuous fun ε : ℝ => (ε : ℂ) * I := by fun_prop
      have h9 := (h8.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h9
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa using hε
  refine ⟨fun z => uniformSymbol x y (ζ z), hsymb.comp_differentiableOn hζd,
    fun z hz => (hr z hz).uniformSymbol_im_pos h hz, fun z s hz hs => ?_, ?_, ?_⟩
  · rw [hs.unique h hz (hr z hz)]
  · have h8 := (hsymb.continuous.tendsto 0).comp (h3.comp h7)
    rwa [h5] at h8
  · have h8 := (continuous_re.tendsto _).comp ((h6.tendsto_div_nhds_zero.comp h7).add_const
      (((x - y) * c : ℝ) : ℂ))
    rw [zero_add, ofReal_re] at h8
    refine h8.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hε)
    have e1 : (uniformSymbol x y (ζ (ε * I)) - (x + y : ℝ) - ε * I * ((x - y) * c : ℝ)) / (ε * I)
        + ((x - y) * c : ℝ) = (uniformSymbol x y (ζ (ε * I)) - (x + y : ℝ)) * (-I) / (ε : ℝ) := by
      field_simp
      linear_combination (uniformSymbol x y (ζ (ε * I)) - (x + y : ℝ)) * I_sq
    simp only [Function.comp_apply]
    rw [e1, div_ofReal_re]
    simp

end PhysicsMath.Mathematics
