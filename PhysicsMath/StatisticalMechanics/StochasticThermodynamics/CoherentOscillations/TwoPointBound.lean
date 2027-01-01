module

public import PhysicsMath.Mathematics.CyclicWaveTwoPoint
public import PhysicsMath.Mathematics.HyperbolicBounds
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.AffinityBound

/-!
# Two sharp inequalities for the modes of a ring

Let `-λ_R ± i λ_I` be the exponent of an oscillating mode of a ring of `N` states whose phase turns
`W` times around the ring, and let `θ = π|W|/N`, `J` the stationary current, `A` the affinity and
`T = tanh (|A| / 2N)`. For arbitrary rates `0 < θ < π/2`, and

* **`λ_I tan θ ≤ λ_R T`**: the exponent lies in a sector that depends only on the number of states,
  the affinity and the winding number;
* **`2N tan θ (sin² θ / T² + cos² θ) |J| λ_I ≤ λ_R² + λ_I²`**.

For uniform rates both are equalities (`SharpUniformRing.lean`).

The first one is known. Barato and Seifert conjectured it for `W = 1`, Ohga, Ito and Kolchinsky
proved it, and Kolchinsky, Ohga and Ito have the form with the winding number. The proof here
compares every bond of the polygon of the mode with a symmetric one (`SlopeCycleSector.lean`).

The second one contains the current. Neither the inequality nor a proof was found in the literature
in a search in January 2027. It is Julia's inequality for a holomorphic map of the upper half-plane
into itself (`CyclicRatioMean.lean`, `CyclicWaveTwoPoint.lean`); the use of such maps for rings is
due to Xu and Meng.

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates, in its
stationary state.

## Main results
- `SingleCycle.halfAngle_mem`: **`0 < θ < π/2`**, so a mode turns less than `N/2` times
- `SingleCycle.tan_mul_abs_im_le`: **`λ_I tan θ ≤ λ_R T`**
- `SingleCycle.coherentPeriods_le_tanh`: `2π 𝒩 tan (π/N) ≤ tanh (|A| / 2N)` for every mode
- `SingleCycle.two_point_le_normSq`: **`2N tan θ (sin² θ / T² + cos² θ) |J| λ_I ≤ |λ|²`**

## References
- A. C. Barato, U. Seifert, *Coherence of biochemical oscillations is bounded by driving force and
  network topology*, Phys. Rev. E **95**, 062409 (2017)
- N. Ohga, S. Ito, A. Kolchinsky, *Thermodynamic bound on the asymmetry of cross-correlations*,
  Phys. Rev. Lett. **131**, 077101 (2023)
- A. Kolchinsky, N. Ohga, S. Ito, *Cycle affinity and winding localize eigenvalues of Markov
  generators*, arXiv:2605.15884 (2026)
- R. Xu, C. Meng, *Kinetic heterogeneity tightens thermodynamic bounds on spectra of Markov cycles*,
  arXiv:2608.22934 (2026)
- G. Julia, *Extension nouvelle d'un lemme de Schwarz*, Acta Math. **42**, 349 (1920)
-/

@[expose] public section

open Complex Finset

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

variable {N : ℕ} [NeZero N] (S : SingleCycle N) {lam : ℂ} {v : ZMod N → ℂ} {θ : ℝ}

/-- A statement about `λ_R`, `|λ_I|` and `|W|` that holds for the cyclic waves with the current and
the affinity of the ring holds for every oscillating mode. -/
theorem forall_mode_of_cyclicWave {P : ℝ → ℝ → ℝ → Prop}
    (hP : ∀ {F G m : ZMod N → ℝ} {mu : ℂ} {u : ZMod N → ℂ} {W : ℝ},
      IsCyclicWave F G m |S.current| mu u → ∑ i, m i = 1 →
      ∑ i, Real.log (F i / G i) = |S.affinity| → ∑ i, arg (bondRatio u i) = 2 * Real.pi * W →
      P (-mu.re) mu.im W)
    (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    P (-lam.re) |lam.im| |windingNumber v| := by
  rcases lt_or_gt_of_ne him with h1 | h1
  · obtain ⟨F, G, m, u, hw, hm, hA, hΘ, -⟩ :=
      S.exists_isCyclicWave h.conj (by rw [conj_im]; exact neg_pos.2 h1)
    have h2 := hP hw hm hA hΘ
    rwa [conj_re, conj_im, S.windingNumber_conj h h1, abs_neg, ← abs_of_neg h1] at h2
  · obtain ⟨F, G, m, u, hw, hm, hA, hΘ, -⟩ := S.exists_isCyclicWave h h1
    have h2 := hP hw hm hA hΘ
    rwa [← abs_of_pos h1] at h2

private theorem two_pi_mul_eq {W : ℝ} (hθ : θ = Real.pi * W / N) :
    2 * Real.pi * W = 2 * N * θ := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [hθ]
  field_simp

/-- **The phase of a mode turns by less than `π` per bond**: `0 < θ < π/2` for half of the mean
angle per bond, `θ = π|W|/N`. So the winding number is smaller than `N/2`. -/
theorem halfAngle_mem (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0)
    (hθ : θ = Real.pi * |windingNumber v| / N) : 0 < θ ∧ θ < Real.pi / 2 :=
  S.forall_mode_of_cyclicWave (P := fun _ _ W => ∀ θ, θ = Real.pi * W / N → 0 < θ ∧ θ < Real.pi / 2)
    (fun hw _ _ hΘ _ hθ => hw.angle_mem (hΘ.trans (two_pi_mul_eq hθ))) h him θ hθ

/-- The angle per bond is at least that of a mode that turns once. -/
theorem pi_div_le_halfAngle (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0)
    (hθ : θ = Real.pi * |windingNumber v| / N) : Real.pi / N ≤ θ := by
  rw [hθ]
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_right Real.pi_pos.le (S.one_le_abs_windingNumber h him)) (Nat.cast_nonneg N)

/-- An oscillating mode needs a driving force. -/
theorem tanh_abs_affinity_pos (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0) :
    0 < Real.tanh (|S.affinity| / (2 * N)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  rw [← Real.tanh_zero]
  exact strictMono_tanh' (div_pos (abs_pos.2 (S.affinity_ne_zero h him)) (by positivity))

/-- **The exponents lie in a sector**: `λ_I tan θ ≤ λ_R tanh (|A| / 2N)` with `θ = π|W|/N`, for
every oscillating mode of a ring with arbitrary rates. -/
theorem tan_mul_abs_im_le (h : IsRelaxationMode S.rates lam v) (him : lam.im ≠ 0)
    (hθ : θ = Real.pi * |windingNumber v| / N) :
    Real.tan θ * |lam.im| ≤ -lam.re * Real.tanh (|S.affinity| / (2 * N)) :=
  S.forall_mode_of_cyclicWave (P := fun R I W => ∀ θ, θ = Real.pi * W / N →
      Real.tan θ * I ≤ R * Real.tanh (|S.affinity| / (2 * N)))
    (fun {_ _ _ mu _ _} hw _ hA hΘ θ hθ => by
      have h1 := mul_le_mul_of_nonneg_right (hw.tan_le (hΘ.trans (two_pi_mul_eq hθ))) hw.im_pos.le
      rw [hA] at h1
      refine h1.trans_eq ?_
      rw [waveRho, mul_right_comm, div_mul_cancel₀ _ hw.im_pos.ne']) h him θ hθ

/-- **The driving force and the number of states bound the coherence of every mode**:
`2π 𝒩 tan (π/N) ≤ tanh (|A| / 2N)` for the number `𝒩` of coherent periods. -/
theorem coherentPeriods_le_tanh (h : IsRelaxationMode S.rates lam v) :
    2 * Real.pi * coherentPeriods lam * Real.tan (Real.pi / N)
      ≤ Real.tanh (|S.affinity| / (2 * N)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  by_cases him : lam.im = 0
  · rw [coherentPeriods, him, abs_zero, zero_div, mul_zero, zero_mul, ← Real.tanh_zero]
    exact strictMono_tanh'.monotone (by positivity)
  have hR := neg_pos.2 (S.re_neg h him)
  have hπ := Real.pi_pos
  have h1 := S.pi_div_le_halfAngle h him rfl
  have h2 : Real.tan (Real.pi / N) ≤ Real.tan (Real.pi * |windingNumber v| / N) :=
    Real.strictMonoOn_tan.monotoneOn ⟨by linarith [div_pos hπ hN],
      h1.trans_lt (S.halfAngle_mem h him rfl).2⟩ ⟨by linarith [(S.halfAngle_mem h him rfl).1],
      (S.halfAngle_mem h him rfl).2⟩ h1
  have h3 := (mul_le_mul_of_nonneg_right h2 (abs_nonneg lam.im)).trans
    (S.tan_mul_abs_im_le h him rfl)
  rw [coherentPeriods, show 2 * Real.pi * (|lam.im| / (2 * Real.pi * -lam.re))
    = |lam.im| / -lam.re by field_simp, div_mul_eq_mul_div, div_le_iff₀ hR]
  linarith

/-- **The inequality for two points**: `2N tan θ (sin² θ / T² + cos² θ) |J| λ_I ≤ |λ|²` with
`θ = π|W|/N` and `T = tanh (|A| / 2N)`, for every mode of a ring with arbitrary rates, without any
condition on `λ_R / λ_I`. -/
theorem two_point_le_normSq (h : IsRelaxationMode S.rates lam v)
    (hθ : θ = Real.pi * |windingNumber v| / N) :
    2 * N * Real.tan θ * (Real.sin θ ^ 2 / Real.tanh (|S.affinity| / (2 * N)) ^ 2
      + Real.cos θ ^ 2) * (|S.current| * |lam.im|) ≤ normSq lam := by
  by_cases him : lam.im = 0
  · rw [him, abs_zero, mul_zero, mul_zero]
    exact normSq_nonneg _
  have h1 := S.forall_mode_of_cyclicWave (P := fun R I W => ∀ θ, θ = Real.pi * W / N →
      2 * N * Real.tan θ * (Real.sin θ ^ 2 / Real.tanh (|S.affinity| / (2 * N)) ^ 2
        + Real.cos θ ^ 2) * (|S.current| * I) ≤ R * R + I * I)
    (fun {_ _ _ mu _ _} hw hm hA hΘ θ hθ => by
      have h1 := hw.le_normSq (hΘ.trans (two_pi_mul_eq hθ))
      rw [hA, hm, mul_one, normSq_apply] at h1
      rwa [neg_mul_neg]) h him θ hθ
  rwa [neg_mul_neg, abs_mul_abs_self, ← normSq_apply] at h1

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
