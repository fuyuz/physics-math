module

public import Mathlib.Analysis.Fourier.ZMod
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.DissipationCoherence

/-!
# A ring with uniform rates

If all jumps forward have the same rate `a` and all jumps backward the same rate `b`, the modes are
plane waves with the wave numbers `k = 2πj/N` and the exponents
`-(a + b) (1 - cos k) + i (a - b) sin k`. The longest wave is the slowest mode, and the entropy
production is `(a - b) log (a/b)`. For rates that are almost equal and a sufficiently long ring the
entropy production comes as close as one likes to `λ_I² / λ_R`, so the constant in the bound of
`DissipationCoherence.lean` cannot be improved.

## Physical assumptions
The system is a Markov jump process on a single cycle with uniform positive rates, in its stationary
state.

## Main definitions
- `SingleCycle.uniform`, `SingleCycle.waveExponent`

## Main results
- `SingleCycle.isRelaxationMode_uniform`, `SingleCycle.exists_eq_waveExponent`: the plane waves are
  modes, and there are no other exponents
- `SingleCycle.isSlowestMode_uniform`: **the longest wave is the slowest mode**
- `SingleCycle.entropyRate_uniform`: `σ = (a - b) log (a/b)`
- `SingleCycle.exists_entropyRate_le`: **the bound `σ ≥ λ_I² / λ_R` is sharp**

## References
- A. C. Barato, U. Seifert, *Coherence of biochemical oscillations is bounded by driving force and
  network topology*, Phys. Rev. E **95**, 062409 (2017)
- L. Oberreiter, U. Seifert, A. C. Barato, *Universal minimal cost of coherent biochemical
  oscillations*, Phys. Rev. E **106**, 014106 (2022)
-/

@[expose] public section

open Finset Real Filter Topology

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics Canonical

variable {N : ℕ} {a b : ℝ}

/-- A ring of `N ≥ 3` states with the same rate `a` for all jumps forward and the same rate `b` for
all jumps backward. -/
def uniform (hN : 3 ≤ N) (ha : 0 < a) (hb : 0 < b) : SingleCycle N :=
  ⟨fun _ => a, fun _ => b, hN, fun _ => ha, fun _ => hb⟩

/-- The exponent `-(a + b) (1 - cos k) + i (a - b) sin k` of the wave with the wave number `k`. -/
noncomputable def waveExponent (a b k : ℝ) : ℂ :=
  ⟨-((a + b) * (1 - cos k)), (a - b) * sin k⟩

variable [NeZero N] (hN : 3 ≤ N) (ha : 0 < a) (hb : 0 < b)

/-- A character of the ring as a number on the unit circle. -/
private theorem stdAddChar_eq (k : ZMod N) :
    ZMod.stdAddChar k = (⟨cos (2 * π * k.val / N), sin (2 * π * k.val / N)⟩ : ℂ) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  have h : 2 * (π : ℂ) * Complex.I * k.val / N = ((2 * π * k.val / N : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

private theorem waveExponent_eq (k : ZMod N) :
    waveExponent a b (2 * π * k.val / N)
      = a * ZMod.stdAddChar k + b * ZMod.stdAddChar (-k) - (a + b) := by
  have h1 : ZMod.stdAddChar (-k) = starRingEnd ℂ (ZMod.stdAddChar k) :=
    (AddChar.map_neg_eq_conj _ _)
  rw [h1, stdAddChar_eq]
  apply Complex.ext
  · simp [waveExponent]
    ring
  · simp [waveExponent]
    ring

/-- **The plane waves are modes.** -/
theorem isRelaxationMode_uniform (k : ZMod N) :
    IsRelaxationMode (uniform hN ha hb).rates (waveExponent a b (2 * π * k.val / N))
      fun i => ZMod.stdAddChar (-(i * k)) := by
  have key : ∀ i : ZMod N, (ZMod.stdAddChar (-((i - 1) * k)) * a - ZMod.stdAddChar (-(i * k)) * b)
      - (ZMod.stdAddChar (-(i * k)) * a - ZMod.stdAddChar (-((i + 1) * k)) * b)
      = waveExponent a b (2 * π * k.val / N) * ZMod.stdAddChar (-(i * k)) := fun i => by
    rw [waveExponent_eq, show -((i - 1) * k) = k + -(i * k) by ring,
      show -((i + 1) * k) = -k + -(i * k) by ring, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  refine ⟨fun h => ?_, fun i => ?_, fun i => ?_⟩
  · have h1 := congrFun h 0
    simp at h1
  · rw [masterRHS_rates, ← key i]
    simp [uniform]
  · rw [masterRHS_rates, ← key i]
    simp [uniform]

/-- **There are no other exponents**: every mode of a uniform ring has the exponent of a plane
wave. -/
theorem exists_eq_waveExponent {mu : ℂ} {x : ZMod N → ℂ}
    (h : IsRelaxationMode (uniform hN ha hb).rates mu x) :
    ∃ k : ZMod N, mu = waveExponent a b (2 * π * k.val / N) := by
  obtain ⟨k, hk⟩ : ∃ k, ZMod.dft x k ≠ 0 := by
    by_contra! h0
    exact h.ne_zero ((LinearEquiv.map_eq_zero_iff ZMod.dft).1 (funext h0))
  refine ⟨-k, ?_⟩
  rw [waveExponent_eq, neg_neg]
  refine mul_right_cancel₀ hk ?_
  have h1 : ∀ i : ZMod N, mu * (ZMod.stdAddChar (-((i + 1) * k)) • x (i + 1))
      = a * ZMod.stdAddChar (-k) * (ZMod.stdAddChar (-(i * k)) • x i)
        + b * ZMod.stdAddChar k * (ZMod.stdAddChar (-((i + 1 + 1) * k)) • x (i + 1 + 1))
        - (a + b) * (ZMod.stdAddChar (-((i + 1) * k)) • x (i + 1)) := fun i => by
    have h2 := (uniform hN ha hb).mode_eq h i
    have e1 : ZMod.stdAddChar (-((i + 1) * k))
        = ZMod.stdAddChar (-k) * ZMod.stdAddChar (-(i * k)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    have e2 : ZMod.stdAddChar k * ZMod.stdAddChar (-((i + 1 + 1) * k))
        = ZMod.stdAddChar (-((i + 1) * k)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [smul_eq_mul, uniform] at h2 ⊢
    linear_combination (-ZMod.stdAddChar (-((i + 1) * k))) * h2 + a * x i * e1
      - b * x (i + 1 + 1) * e2
  have h3 := sum_congr rfl fun i (_ : i ∈ univ) => h1 i
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_cyclic_succ fun i => ZMod.stdAddChar (-(i * k)) • x i,
    sum_cyclic_succ fun i => ZMod.stdAddChar (-((i + 1) * k)) • x (i + 1),
    sum_cyclic_succ fun i => ZMod.stdAddChar (-(i * k)) • x i, ← ZMod.dft_apply] at h3
  rw [h3]
  ring

/-- Among the waves that are not constant, the longest ones have the largest cosine. -/
private theorem cos_le_cos_of_ne_zero {k : ZMod N} (hk : k ≠ 0) :
    cos (2 * π * k.val / N) ≤ cos (2 * π / N) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h1 : (1 : ℝ) ≤ k.val := by
    exact_mod_cast Nat.pos_of_ne_zero fun c => hk ((ZMod.val_eq_zero k).1 c)
  have h2 : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt k)
  have hπ := pi_pos
  rcases le_total (2 * π * k.val / N) π with h3 | h3
  · exact cos_le_cos_of_nonneg_of_le_pi (by positivity) h3
      (div_le_div_of_nonneg_right (le_mul_of_one_le_right two_pi_pos.le h1) hN0.le)
  · rw [← cos_two_pi_sub]
    have h4 : 2 * π / N ≤ 2 * π - 2 * π * k.val / N := by
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hN0]
      nlinarith
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) h4

/-- **The longest wave is the slowest mode.** -/
theorem isSlowestMode_uniform :
    IsSlowestMode (uniform hN ha hb).rates (waveExponent a b (2 * π / N))
      fun i => ZMod.stdAddChar (-i) := by
  have h1 : (1 : ZMod N).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
  have h2 := isRelaxationMode_uniform hN ha hb 1
  simp only [h1, Nat.cast_one, mul_one] at h2
  have hN0 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hπ := pi_pos
  have h3 : cos (2 * π / N) < 1 := by
    rw [← cos_zero]
    refine cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨h2, fun h0 => ?_, fun mu x hmu hx => ?_⟩
  · have h4 : (a + b) * (1 - cos (2 * π / N)) = 0 := neg_eq_zero.1 (congrArg Complex.re h0)
    exact (mul_pos (add_pos ha hb) (sub_pos.2 h3)).ne' h4
  · obtain ⟨k, rfl⟩ := exists_eq_waveExponent hN ha hb hx
    have hk : k ≠ 0 := fun hk => hmu (by
      rw [hk, ZMod.val_zero]
      apply Complex.ext <;> simp [waveExponent])
    exact neg_le_neg (mul_le_mul_of_nonneg_left (sub_le_sub_left (cos_le_cos_of_ne_zero hk) 1)
      (add_pos ha hb).le)

/-- **The entropy production of a uniform ring**: `σ = (a - b) log (a / b)`. -/
theorem entropyRate_uniform : (uniform hN ha hb).entropyRate = (a - b) * log (a / b) := by
  set S := uniform hN ha hb with hS
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h1 : (fun _ => (N : ℝ)⁻¹) = S.stationary :=
    eq_stationaryDistribution S.isRateMatrix S.isIrreducible
      ⟨fun _ => by positivity, by simp [ZMod.card, hN0]⟩ fun i => by
        rw [S.masterRHS_rates]
        simp [hS, uniform]
  have h2 : S.current = (N : ℝ)⁻¹ * (a - b) := by
    rw [current, ← h1]
    simp [hS, uniform, mul_sub]
  have h3 : S.affinity = N * log (a / b) := by
    rw [affinity]
    simp [hS, uniform, ZMod.card]
  rw [S.entropyRate_eq, h2, h3]
  field_simp

/-- **The bound is sharp.** For every `ε > 0` there is a single cycle whose slowest mode satisfies
`λ_R ≤ λ_I` and whose entropy production is at most `(1 + ε) λ_I² / λ_R`. -/
theorem exists_entropyRate_le {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (_ : NeZero N) (S : SingleCycle N) (lam : ℂ) (v : ZMod N → ℂ),
      IsSlowestMode S.rates lam v ∧ -lam.re ≤ |lam.im|
        ∧ S.entropyRate ≤ (1 + ε) * (lam.im ^ 2 / -lam.re) := by
  have hlim : Tendsto (fun N : ℕ => 2 * π / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h1 : ∀ᶠ N : ℕ in atTop, (2 + ε) / (1 + ε) < 1 + cos (2 * π / N) := by
    have h := ((continuous_cos.tendsto 0).comp hlim).const_add 1
    rw [cos_zero] at h
    exact h.eventually_const_lt (by rw [div_lt_iff₀ (by positivity)]; linarith)
  have h2 : ∀ᶠ N : ℕ in atTop,
      (2 + ε) * sin (2 * π / N / 2) - ε * cos (2 * π / N / 2) < 0 := by
    have hc : Continuous fun x : ℝ => (2 + ε) * sin (x / 2) - ε * cos (x / 2) := by fun_prop
    have h := (hc.tendsto 0).comp hlim
    rw [zero_div, sin_zero, cos_zero, mul_zero, mul_one, zero_sub] at h
    exact h.eventually_lt_const (neg_lt_zero.2 hε)
  obtain ⟨N, h1, h2, hN⟩ := (h1.and (h2.and (eventually_ge_atTop 3))).exists
  have hN0 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have : NeZero N := ⟨by omega⟩
  have hε1 : 0 < 1 + ε := by linarith
  set θ := 2 * π / N with hθ
  have hθ0 : 0 < θ := by positivity
  have hθπ : θ < π := by
    rw [hθ, div_lt_iff₀ (by linarith)]
    nlinarith [pi_pos]
  have hs := sin_pos_of_pos_of_lt_pi (half_pos hθ0) (by linarith)
  have hsin : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul, mul_div_cancel₀ θ two_ne_zero]
  have hcos : 1 - cos θ = 2 * sin (θ / 2) ^ 2 := by
    have h3 := cos_two_mul_eq_one_sub (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero] at h3
    linarith
  have hre : -(waveExponent (1 + ε) 1 θ).re = (2 + ε) * (1 - cos θ) := by
    simp only [waveExponent, neg_neg]
    ring
  have him : (waveExponent (1 + ε) 1 θ).im = ε * sin θ := by
    simp only [waveExponent]
    ring
  have hc1 : 0 < 1 - cos θ := by
    rw [hcos]
    positivity
  refine ⟨N, this, uniform hN hε1 one_pos, _, _, isSlowestMode_uniform hN hε1 one_pos, ?_, ?_⟩
  · rw [hre, him]
    refine le_trans ?_ (le_abs_self _)
    rw [hcos, hsin]
    nlinarith
  · rw [entropyRate_uniform, hre, him, div_one, add_sub_cancel_left]
    have h3 : log (1 + ε) ≤ ε := by linarith [log_le_sub_one_of_pos hε1]
    have h4 : (ε * sin θ) ^ 2 / ((2 + ε) * (1 - cos θ)) = ε ^ 2 * ((1 + cos θ) / (2 + ε)) := by
      rw [mul_pow, sin_sq]
      field_simp
      ring
    have h5 : 1 ≤ (1 + ε) * ((1 + cos θ) / (2 + ε)) := by
      rw [div_lt_iff₀ hε1] at h1
      rw [← mul_div_assoc, one_le_div (by positivity)]
      linarith
    calc ε * log (1 + ε) ≤ ε * ε := mul_le_mul_of_nonneg_left h3 hε.le
      _ = ε ^ 2 * 1 := by ring
      _ ≤ ε ^ 2 * ((1 + ε) * ((1 + cos θ) / (2 + ε))) :=
        mul_le_mul_of_nonneg_left h5 (sq_nonneg ε)
      _ = (1 + ε) * ((ε * sin θ) ^ 2 / ((2 + ε) * (1 - cos θ))) := by
        rw [h4]
        ring

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
