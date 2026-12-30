module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhysicsMath.ParticlePhysics.Partons.SplittingExistence
public import PhysicsMath.ParticlePhysics.Unification.RunningCoupling

/-!
# The violation of scaling

With the parameter `dτ = (α/2π) d ln Q²` the densities of the quarks (differences of two flavours,
or quarks minus antiquarks, where the gluons drop out) depend on the scale `Q` of the momentum
transfer:

`Q dM_n/dQ = -(α(Q)/π) γ_n M_n`.

For the coupling of one loop, `1/α = -(b/2π) ln (Q/Λ)` with `b < 0`, `β₀ = -b`,

`M_n(Q) / M_n(Q₀) = (ln (Q²/Λ²) / ln (Q₀²/Λ²))^{-2γ_n/β₀}`:

the moments fall like a power of the logarithm. With a coupling that does not run they would fall
like a power of `Q²`. For any coupling, `ln M_n` against `ln M_m` is a straight line of slope
`γ_n/γ_m`, which contains neither the coupling nor the colour factor nor `Λ`, but depends on the
spin of the gluon.

## Physical assumptions
The equation of evolution (`Splitting.lean`) with `α` taken at the scale `Q`.

## Main definitions
- `IsScaleEvolution g s μ ν`

## Main results
- `IsScaleEvolution.moment_eq_of_isOneLoopRunning`: **the logarithms of the moments**
- `IsScaleEvolution.moment_eq_of_const`: a power of `Q²` for a constant coupling
- `IsScaleEvolution.log_moment`: **the straight line of the log-log plot**
- `anomalousDimension_six_div_four`, `scalarGluon_slope`: the slopes `1.290…` for gluons of spin 1
  and `1.058…` for gluons of spin 0
- `exists_isScaleEvolution`: solutions exist

## Not covered
Higher orders, which add terms of order `α` to the slopes and powers; the masses of the quarks.

## References
- D. J. Gross, F. Wilczek, *Asymptotically free gauge theories. II*, Phys. Rev. D 9, 980 (1974)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Partons

open MeasureTheory Set Real PhysicsMath.Mathematics PhysicsMath.ParticlePhysics.Unification

/-- **The evolution with the scale** `Q ∈ s` of the number densities `μ - ν`, with the coupling
`g(Q)`: the equation of `IsQuarkEvolution` with `dτ = (α/π) dQ/Q`. -/
structure IsScaleEvolution (g : ℝ → ℝ) (s : Set ℝ) (μ ν : ℝ → Measure ℝ) : Prop where
  /-- The number of quarks is finite. -/
  finite_pos : ∀ Q, IsFiniteMeasure (μ Q)
  /-- The number of antiquarks is finite. -/
  finite_neg : ∀ Q, IsFiniteMeasure (ν Q)
  /-- The momentum fractions lie in `[0, 1]`. -/
  supported_pos : ∀ Q, ∀ᵐ x ∂μ Q, x ∈ Icc (0 : ℝ) 1
  /-- The momentum fractions lie in `[0, 1]`. -/
  supported_neg : ∀ Q, ∀ᵐ x ∂ν Q, x ∈ Icc (0 : ℝ) 1
  /-- The balance of gain and loss per `dQ`. -/
  evolves : ∀ φ : ℝ → ℝ, ContDiffOn ℝ 1 φ (Icc 0 1) → ∀ Q ∈ s,
    HasDerivWithinAt (fun Q => (∫ x, φ x ∂μ Q) - ∫ x, φ x ∂ν Q)
      (alpha (g Q) / (π * Q)
        * ((∫ x, splittingOperator φ x ∂μ Q) - ∫ x, splittingOperator φ x ∂ν Q)) s Q

variable {g : ℝ → ℝ} {s t : Set ℝ} {μ ν : ℝ → Measure ℝ} {b Q Q₀ : ℝ} {n m : ℕ}

/-- **The moments**: `dM_n/dQ = -(α/(πQ)) γ_n M_n`. -/
theorem IsScaleEvolution.hasDerivWithinAt_moment (h : IsScaleEvolution g s μ ν) (hn : 1 ≤ n)
    (hQ : Q ∈ s) :
    HasDerivWithinAt (quarkMoment μ ν n)
      (-(alpha (g Q) / (π * Q)) * anomalousDimension n * quarkMoment μ ν n Q) s Q := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
  have h1 := h.evolves (fun x => x ^ k) (contDiff_id.pow k).contDiffOn Q hQ
  simp only [splittingOperator_pow, integral_const_mul] at h1
  exact h1.congr_deriv (by simp only [quarkMoment, Nat.add_sub_cancel]; ring)

/-- A function with derivative zero within a convex set is constant on it. -/
private theorem eq_of_hasDerivWithinAt_zero {f : ℝ → ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasDerivWithinAt f 0 s x) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  have := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hf
    (fun _ _ => by rw [norm_zero]) hy hx
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  exact this

/-- On the scales of a running coupling with `b < 0`: `Q > Λ` and `α/(πQ) = 2/(β₀ Q ln (Q/Λ))`. -/
private theorem running_facts (h : IsOneLoopRunning b g t) (ht : IsOpen t) (hconv : Convex ℝ t)
    (hpos : t ⊆ Ioi 0) (h₀ : Q₀ ∈ t) (hQ : Q ∈ t) (hg : g Q₀ ≠ 0) (hb : b < 0) :
    0 < log (Q / scaleLambda b Q₀ (alpha (g Q₀))) ∧
      alpha (g Q) / (π * Q) = 2 / -b / (Q * log (Q / scaleLambda b Q₀ (alpha (g Q₀)))) := by
  have hQ0 : 0 < Q := hpos hQ
  have hΛ : 0 < scaleLambda b Q₀ (alpha (g Q₀)) := mul_pos (hpos h₀) (exp_pos _)
  have hL : 0 < log (Q / scaleLambda b Q₀ (alpha (g Q₀))) :=
    log_pos ((one_lt_div hΛ).2 (h.scaleLambda_lt ht hconv hpos h₀ hQ hg hb))
  refine ⟨hL, ?_⟩
  have e := h.inv_alpha_eq_log_scaleLambda ht hconv hpos h₀ hQ hg hb.ne
  rw [← inv_inv (alpha (g Q)), e]
  have := pi_pos.ne'
  have := hQ0.ne'
  have := hL.ne'
  have := hb.ne
  field_simp

/-- **The logarithms of the moments** for a running coupling with `b < 0`, `β₀ = -b`:
`M_n(Q) = M_n(Q₀) (ln (Q²/Λ²) / ln (Q₀²/Λ²))^{-2γ_n/β₀}`. -/
theorem IsScaleEvolution.moment_eq_of_isOneLoopRunning (hev : IsScaleEvolution g s μ ν)
    (h : IsOneLoopRunning b g t) (ht : IsOpen t) (hconv : Convex ℝ t) (hpos : t ⊆ Ioi 0)
    (hst : s ⊆ t) (hs : Convex ℝ s) (h₀ : Q₀ ∈ s) (hQ : Q ∈ s) (hg : g Q₀ ≠ 0) (hb : b < 0)
    (hn : 1 ≤ n) {Λ : ℝ} (hΛ : Λ = scaleLambda b Q₀ (alpha (g Q₀))) :
    quarkMoment μ ν n Q = quarkMoment μ ν n Q₀
      * (log (Q ^ 2 / Λ ^ 2) / log (Q₀ ^ 2 / Λ ^ 2)) ^ (-(2 * anomalousDimension n / -b)) := by
  have hΛ0 : 0 < Λ := hΛ ▸ mul_pos (hpos (hst h₀)) (exp_pos _)
  set p := 2 * anomalousDimension n / -b with hp
  have hL : ∀ q ∈ s, 0 < log (q / Λ) := fun q hq =>
    hΛ ▸ (running_facts h ht hconv hpos (hst h₀) (hst hq) hg hb).1
  have hd : ∀ q ∈ s, HasDerivWithinAt (fun q => quarkMoment μ ν n q * log (q / Λ) ^ p) 0 s q := by
    intro q hq
    have hq0 : q ≠ 0 := (hpos (hst hq)).ne'
    have h1 := hev.hasDerivWithinAt_moment hn hq
    have h2 : HasDerivAt (fun q => log (q / Λ)) q⁻¹ q := by
      have := ((hasDerivAt_id q).div_const Λ).log (div_ne_zero hq0 hΛ0.ne')
      refine this.congr_deriv ?_
      simp only [id]
      field_simp
    have h3 := h1.mul (h2.rpow_const (p := p) (Or.inl (hL q hq).ne')).hasDerivWithinAt
    refine h3.congr_deriv ?_
    have e := (running_facts h ht hconv hpos (hst h₀) (hst hq) hg hb).2
    rw [← hΛ] at e
    rw [e, rpow_sub_one (hL q hq).ne', hp]
    have := (hL q hq).ne'
    have := hb.ne
    field_simp
    ring
  have h1 := eq_of_hasDerivWithinAt_zero hs hd hQ h₀
  have e2 : ∀ q ∈ s, log (q ^ 2 / Λ ^ 2) = 2 * log (q / Λ) := fun q _ => by
    rw [← div_pow, log_pow]
    norm_num
  rw [e2 Q hQ, e2 Q₀ h₀, mul_div_mul_left _ _ two_ne_zero, rpow_neg (div_pos (hL Q hQ)
    (hL Q₀ h₀)).le, div_rpow (hL Q hQ).le (hL Q₀ h₀).le, inv_div, mul_div_assoc',
    eq_div_iff (rpow_pos_of_pos (hL Q hQ) p).ne']
  exact h1

/-- For a coupling that does not run the moments fall like a power of `Q²`:
`M_n(Q) = M_n(Q₀) (Q²/Q₀²)^{-γ_n α/(2π)}`. -/
theorem IsScaleEvolution.moment_eq_of_const (hev : IsScaleEvolution g s μ ν) {g₀ : ℝ}
    (hg : ∀ q ∈ s, g q = g₀) (hpos : s ⊆ Ioi 0) (hs : Convex ℝ s) (h₀ : Q₀ ∈ s) (hQ : Q ∈ s)
    (hn : 1 ≤ n) :
    quarkMoment μ ν n Q = quarkMoment μ ν n Q₀
      * (Q ^ 2 / Q₀ ^ 2) ^ (-(anomalousDimension n * alpha g₀ / (2 * π))) := by
  set p := anomalousDimension n * alpha g₀ / π with hp
  have hd : ∀ q ∈ s, HasDerivWithinAt (fun q => quarkMoment μ ν n q * q ^ p) 0 s q := by
    intro q hq
    have hq0 : q ≠ 0 := (hpos hq).ne'
    have h1 := hev.hasDerivWithinAt_moment hn hq
    have h3 := h1.mul (hasDerivAt_rpow_const (p := p) (Or.inl hq0)).hasDerivWithinAt
    refine h3.congr_deriv ?_
    rw [hg q hq, rpow_sub_one hq0, hp]
    have := pi_pos.ne'
    field_simp
    ring
  have hQ0 : 0 < Q := hpos hQ
  have hQ00 : 0 < Q₀ := hpos h₀
  have h1 := eq_of_hasDerivWithinAt_zero hs hd hQ h₀
  have e : (Q ^ 2 / Q₀ ^ 2) ^ (-(anomalousDimension n * alpha g₀ / (2 * π)))
      = Q₀ ^ p / Q ^ p := by
    have e1 : (2 : ℕ) * -(anomalousDimension n * alpha g₀ / (2 * π)) = -p := by
      rw [hp]
      push_cast
      ring
    rw [← div_pow, ← rpow_natCast_mul (div_pos hQ0 hQ00).le, e1,
      rpow_neg (div_pos hQ0 hQ00).le, div_rpow hQ0.le hQ00.le, inv_div]
  rw [e, mul_div_assoc', eq_div_iff (rpow_pos_of_pos hQ0 p).ne']
  exact h1

/-- **The straight line of the log-log plot**: for every continuous coupling
`ln (M_n(Q)/M_n(Q₀)) = (γ_n/γ_m) ln (M_m(Q)/M_m(Q₀))`. -/
theorem IsScaleEvolution.log_moment (hev : IsScaleEvolution g s μ ν) (hgc : ContinuousOn g s)
    (ho : IsOpen s) (hs : Convex ℝ s) (hpos : s ⊆ Ioi 0) (h₀ : Q₀ ∈ s) (hQ : Q ∈ s) (hn : 1 ≤ n)
    (hm : 2 ≤ m) (hMn : quarkMoment μ ν n Q₀ ≠ 0) (hMm : quarkMoment μ ν m Q₀ ≠ 0) :
    log (quarkMoment μ ν n Q / quarkMoment μ ν n Q₀)
      = anomalousDimension n / anomalousDimension m
        * log (quarkMoment μ ν m Q / quarkMoment μ ν m Q₀) := by
  set c := fun q => -(alpha (g q) / (π * q)) with hc
  have hcc : ContinuousOn c s := by
    refine (ContinuousOn.div ?_ (continuousOn_const.mul continuousOn_id) fun q hq =>
      mul_ne_zero pi_pos.ne' (hpos hq).ne').neg
    exact (hgc.pow 2).div_const _
  have hd : ∀ k, 1 ≤ k → ∀ q ∈ s, HasDerivAt (quarkMoment μ ν k)
      (c q * anomalousDimension k * quarkMoment μ ν k q) q := fun k hk q hq =>
    (hev.hasDerivWithinAt_moment hk hq).hasDerivAt (ho.mem_nhds hq)
  have hne : ∀ k, 1 ≤ k → quarkMoment μ ν k Q₀ ≠ 0 → ∀ q ∈ s, quarkMoment μ ν k q ≠ 0 :=
    fun k hk h0 q hq => ne_zero_of_hasDerivAt_mul ho hs
      (c := fun q => c q * anomalousDimension k) (hcc.mul continuousOn_const) (hd k hk) h₀ hq h0
  have hm1 : 1 ≤ m := by lia
  set F := fun q => anomalousDimension m * log (quarkMoment μ ν n q)
    - anomalousDimension n * log (quarkMoment μ ν m q) with hF
  have hF' : ∀ q ∈ s, HasDerivWithinAt F 0 s q := fun q hq => by
    have h1 := ((hd n hn q hq).log (hne n hn hMn q hq)).const_mul (anomalousDimension m)
    have h2 := ((hd m hm1 q hq).log (hne m hm1 hMm q hq)).const_mul (anomalousDimension n)
    refine ((h1.sub h2).congr_deriv ?_).hasDerivWithinAt
    rw [mul_div_assoc, div_self (hne n hn hMn q hq), mul_div_assoc,
      div_self (hne m hm1 hMm q hq)]
    ring
  have h1 := eq_of_hasDerivWithinAt_zero hs hF' hQ h₀
  have hγ := (anomalousDimension_pos hm).ne'
  rw [log_div (hne n hn hMn Q hQ) hMn, log_div (hne m hm1 hMm Q hQ) hMm, div_mul_eq_mul_div,
    eq_div_iff hγ]
  simp only [hF] at h1
  linear_combination h1

/-- **The slope of `ln M₆` against `ln M₄`** is `γ₆/γ₄ = 1418/1099 = 1.290…`. -/
theorem anomalousDimension_six_div_four :
    anomalousDimension 6 / anomalousDimension 4 = 1418 / 1099 := by
  have h4 : harmonic 4 = 25 / 12 := by norm_num [harmonic, Finset.sum_range_succ]
  have h6 : harmonic 6 = 49 / 20 := by norm_num [harmonic, Finset.sum_range_succ]
  simp only [anomalousDimension, h4, h6, colourFactor]
  norm_num

/-- For gluons of spin 0 the rate of `q → q g` would be proportional to `1 - z`. Then
`γ_n ∝ 1/2 - 1/(n(n+1))`. -/
theorem integral_scalarGluon (hn : 1 ≤ n) :
    ∫ z in (0 : ℝ)..1, (1 - z) * (1 - z ^ (n - 1)) = 1 / 2 - 1 / (n * (n + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
  have e : ∀ z : ℝ, (1 - z) * (1 - z ^ k) = 1 - z ^ 1 - z ^ k + z ^ (k + 1) := fun z => by ring
  have i : ∀ j : ℕ, IntervalIntegrable (fun z : ℝ => z ^ j) volume 0 1 :=
    fun j => (continuous_pow j).intervalIntegrable _ _
  simp only [Nat.add_sub_cancel, e]
  rw [intervalIntegral.integral_add ((intervalIntegrable_const.sub (i 1)).sub (i k)) (i _),
    intervalIntegral.integral_sub (intervalIntegrable_const.sub (i 1)) (i k),
    intervalIntegral.integral_sub intervalIntegrable_const (i 1),
    intervalIntegral.integral_const, integral_pow, integral_pow, integral_pow]
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
  push_cast
  simp only [one_pow, sub_zero, smul_eq_mul, mul_one, ne_eq, Nat.add_eq_zero_iff,
    OfNat.ofNat_ne_zero, one_ne_zero, and_false, not_false_eq_true, zero_pow]
  field_simp
  ring

/-- **For gluons of spin 0** the slope of `ln M₆` against `ln M₄` would be `200/189 = 1.058…`. -/
theorem scalarGluon_slope :
    (∫ z in (0 : ℝ)..1, (1 - z) * (1 - z ^ 5)) / (∫ z in (0 : ℝ)..1, (1 - z) * (1 - z ^ 3))
      = 200 / 189 := by
  rw [integral_scalarGluon (n := 6) (by norm_num), integral_scalarGluon (n := 4) (by norm_num)]
  norm_num

/-- **Solutions exist**: above a scale `Q₀` of a running coupling with `b < 0`, for every initial
number density. -/
theorem exists_isScaleEvolution (h : IsOneLoopRunning b g t) (ht : IsOpen t) (hconv : Convex ℝ t)
    (hpos : t ⊆ Ioi 0) (h₀ : Q₀ ∈ t) (hg : g Q₀ ≠ 0) (hb : b < 0) (ρ : Measure ℝ)
    [IsFiniteMeasure ρ] (hρ : ∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1) :
    ∃ μ : ℝ → Measure ℝ, IsScaleEvolution g (t ∩ Ici Q₀) μ (fun _ => 0) ∧ μ Q₀ = ρ := by
  obtain ⟨M, hM, hM0⟩ := exists_isQuarkEvolution ρ hρ
  set Λ := scaleLambda b Q₀ (alpha (g Q₀)) with hΛ
  have hΛ0 : 0 < Λ := mul_pos (hpos h₀) (exp_pos _)
  set τ := fun q => 2 / -b * (log (log (q / Λ)) - log (log (Q₀ / Λ))) with hτ
  have hf := fun q (hq : q ∈ t) => running_facts h ht hconv hpos h₀ hq hg hb
  have hmaps : MapsTo τ (t ∩ Ici Q₀) (Ici 0) := by
    intro q hq
    have h1 : log (Q₀ / Λ) ≤ log (q / Λ) :=
      log_le_log (div_pos (hpos h₀) hΛ0) (div_le_div_of_nonneg_right hq.2 hΛ0.le)
    exact mul_nonneg (div_nonneg zero_le_two (neg_nonneg.2 hb.le))
      (sub_nonneg.2 (log_le_log (hf Q₀ h₀).1 h1))
  refine ⟨fun q => M (τ q), ⟨fun q => hM.finite_pos _, fun _ => inferInstance,
    fun q => hM.supported_pos _, fun _ => by simp, fun φ hφ q hq => ?_⟩, ?_⟩
  swap
  · simp only [hτ, sub_self, mul_zero, hM0]
  have hq0 : q ≠ 0 := (hpos hq.1).ne'
  have hL := (hf q hq.1).1
  rw [← hΛ] at hL
  have hd : HasDerivAt τ (alpha (g q) / (π * q)) q := by
    have h1 : HasDerivAt (fun q => log (q / Λ)) q⁻¹ q := by
      have := ((hasDerivAt_id q).div_const Λ).log (div_ne_zero hq0 hΛ0.ne')
      refine this.congr_deriv ?_
      simp only [id]
      field_simp
    have h2 := ((h1.log hL.ne').sub_const (log (log (Q₀ / Λ)))).const_mul (2 / -b)
    refine h2.congr_deriv ?_
    rw [(hf q hq.1).2, ← hΛ]
    have := hL.ne'
    have := hb.ne
    field_simp
  have h1 := hM.evolves φ hφ (τ q) (hmaps hq)
  simp only [integral_zero_measure, sub_zero] at h1 ⊢
  exact (h1.comp q hd.hasDerivWithinAt hmaps).congr_deriv (mul_comm _ _)

end PhysicsMath.ParticlePhysics.Partons
