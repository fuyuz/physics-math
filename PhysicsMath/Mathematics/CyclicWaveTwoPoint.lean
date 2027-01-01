module

public import PhysicsMath.Mathematics.CyclicRatioMean
public import PhysicsMath.Mathematics.SlopeCycleSector

/-!
# Sharp inequalities for a wave on a cycle

For a wave on a cycle with `N` bonds (`CyclicWave.lean`) with the exponent `λ = -R + iI`, let
`2θ = ∑ arg (r i) / N` be the mean angle per bond, `A = ∑ log (F i / G i)` and `T = tanh (A / 2N)`.
Then `0 < θ < π/2` and

* `tan θ ≤ (R/I) T`;
* `2N tan θ (sin² θ / T² + cos² θ) J I ≤ |λ|² ∑ m`;
* `2N sin² θ J ≤ R T ∑ m` if `(R/I) tan θ ≤ T`.

If all bonds and all sites are equal, all three are equalities. The first one is proved with the
slopes of `SlopeCycleSector.lean`. The second one is Julia's inequality for the holomorphic map `H`
of `CyclicRatioMean.lean` at the boundary point `0` and the point `λ`, where `H` has the value
`x e^(2iθ) + y e^(-2iθ)`, as if all bonds were equal. The third one follows by algebra. Pure
mathematics; no physical assumption is used.

## Main results
- `IsCyclicWave.angle_mem`: `0 < θ < π/2`
- `IsCyclicWave.tan_le`: **the exponent lies in a sector**
- `IsCyclicWave.le_normSq`: **the inequality for two points**
- `IsCyclicWave.sin_sq_mul_le`: **the decay rate and the circulation**

## References
- R. Xu, C. Meng, *Kinetic heterogeneity tightens thermodynamic bounds on spectra of Markov cycles*,
  arXiv:2608.22934 (2026)
- G. Julia, *Extension nouvelle d'un lemme de Schwarz*, Acta Math. **42**, 349 (1920)
-/

@[expose] public section

open Complex Finset

namespace PhysicsMath.Mathematics

variable {N : ℕ} [NeZero N] {F G m : ZMod N → ℝ} {J : ℝ} {lam : ℂ} {u : ZMod N → ℂ}

namespace IsCyclicWave

omit [NeZero N] in
theorem isCirculation (h : IsCyclicWave F G m J lam u) : IsCirculation F G m J :=
  ⟨h.F_pos, h.G_pos, h.m_pos, h.J_pos, h.sub_eq⟩

/-- The factors of a cyclic wave solve the equation for the factors. -/
theorem isCyclicRatio (h : IsCyclicWave F G m J lam u) : IsCyclicRatio F G m lam (bondRatio u) :=
  fun i => by
    refine ⟨h.bondRatio_im_pos i, ?_⟩
    have h0 := h.ne_zero_apply i
    have h1 := h.ne_zero_apply (i + 1)
    have h2 := h.eq i
    simp only [bondRatio]
    field_simp
    linear_combination h2

theorem angle_mem (h : IsCyclicWave F G m J lam u) {θ : ℝ}
    (hθ : ∑ i, arg (bondRatio u i) = 2 * N * θ) : 0 < θ ∧ θ < Real.pi / 2 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h1 := h.isSlopeCycle.angle_pos
  have h2 := h.isSlopeCycle.angle_lt
  rw [hθ] at h1 h2
  exact ⟨pos_of_mul_pos_right h1 (by positivity), lt_of_mul_lt_mul_left (by linarith) hN.le⟩

theorem sum_log_pos (h : IsCyclicWave F G m J lam u) : 0 < ∑ i, Real.log (F i / G i) :=
  sum_pos (fun i _ => Real.log_pos ((one_lt_div (h.G_pos i)).2 (by linarith [h.sub_eq i, h.J_pos])))
    univ_nonempty

theorem tanh_pos (h : IsCyclicWave F G m J lam u) :
    0 < Real.tanh ((∑ i, Real.log (F i / G i)) / (2 * N)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 (div_pos h.sum_log_pos (by positivity))) (Real.cosh_pos _)

/-- **The exponent lies in a sector**: `tan θ ≤ (R/I) tanh (A / 2N)` for the exponent `-R + iI`. -/
theorem tan_le (h : IsCyclicWave F G m J lam u) {θ : ℝ}
    (hθ : ∑ i, arg (bondRatio u i) = 2 * N * θ) :
    Real.tan θ ≤ waveRho lam * Real.tanh ((∑ i, Real.log (F i / G i)) / (2 * N)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h1 := h.isSlopeCycle.tan_le
  rwa [hθ, mul_div_cancel_left₀ _ (by positivity), ← h.sum_log_eq] at h1

/-- **The inequality for two points**: `2N tan θ (sin² θ / T² + cos² θ) J I ≤ |λ|² ∑ m` with
`T = tanh (A / 2N)`, for every wave. It is Julia's inequality for the map of the mean factor at the
points `0` and `λ`. -/
theorem le_normSq (h : IsCyclicWave F G m J lam u) {θ : ℝ}
    (hθ : ∑ i, arg (bondRatio u i) = 2 * N * θ) :
    2 * N * Real.tan θ * (Real.sin θ ^ 2 / Real.tanh ((∑ i, Real.log (F i / G i)) / (2 * N)) ^ 2
      + Real.cos θ ^ 2) * (J * lam.im) ≤ normSq lam * ∑ i, m i := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hT := h.tanh_pos
  have hsub := sub_cyclicGeomMean h.F_pos h.G_pos
  obtain ⟨hθ1, hθ2⟩ := h.angle_mem hθ
  obtain ⟨H, hd, hm, hval, h0, hc⟩ := exists_meanMap h.isCirculation
  set T := Real.tanh ((∑ i, Real.log (F i / G i)) / (2 * N)) with hTdef
  set x := cyclicGeomMean F with hx
  set y := cyclicGeomMean G with hy
  have hx0 : 0 < x := cyclicGeomMean_pos F
  have hy0 : 0 < y := cyclicGeomMean_pos G
  have hJ := h.J_pos
  have hζ : cyclicMeanLog (bondRatio u) = (2 * θ : ℝ) * I := by
    apply Complex.ext
    · rw [cyclicMeanLog_re, ← Real.log_prod fun i _ => (h.normSq_bondRatio_pos i).ne',
        h.prod_normSq_bondRatio, Real.log_one, zero_div]
      simp
    · rw [cyclicMeanLog_im, hθ]
      simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
      field_simp
  have h1 := normSq_sub_mul_im_le_of_tendsto hd hm h0 hc h.im_pos
  rw [hval lam _ h.im_pos h.isCyclicRatio, hζ] at h1
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ1 (by linarith [Real.pi_pos])
  have hco := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
  have hI := h.im_pos
  have him : (uniformSymbol x y ((2 * θ : ℝ) * I)).im
      = 2 * (x - y) * (Real.sin θ * Real.cos θ) := by
    rw [uniformSymbol_im]
    simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero,
      sub_zero, neg_zero, Real.exp_zero, Real.sin_two_mul]
    ring
  have hre : (uniformSymbol x y ((2 * θ : ℝ) * I)).re = (x + y) * (1 - 2 * Real.sin θ ^ 2) := by
    simp only [uniformSymbol, add_re, mul_re, exp_re, exp_im, neg_re, neg_im, mul_im, ofReal_re,
      ofReal_im, I_re, I_im, mul_one, mul_zero, zero_mul, add_zero, sub_zero, neg_zero,
      Real.exp_zero, Real.cos_neg, one_mul, Real.cos_two_mul_eq_one_sub]
    ring
  have hn : normSq (uniformSymbol x y ((2 * θ : ℝ) * I) - (x + y : ℝ))
      = 4 * Real.sin θ ^ 2 * ((x + y) ^ 2 * Real.sin θ ^ 2 + (x - y) ^ 2 * Real.cos θ ^ 2) := by
    rw [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, him, hre]
    ring
  rw [hn, him, hsub] at h1
  have hxy : 0 < x + y := by positivity
  have hsin : Real.sin θ ≠ 0 := hs.ne'
  rw [Real.tan_eq_sin_div_cos]
  have hpos : 0 < 2 * Real.sin θ * ((x + y) ^ 2 * T ^ 2) * Real.cos θ / (N * J) := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  refine le_trans (le_of_eq ?_) (h1.trans_eq ?_)
  · field_simp
    ring
  · field_simp

/-- **The sharp relation between the decay rate and the current**: if `(R/I) tan θ ≤ tanh (A / 2N)`,
then `2N sin² θ J ≤ R tanh (A / 2N) ∑ m`, with equality for uniform rates. -/
theorem sin_sq_mul_le (h : IsCyclicWave F G m J lam u) {θ : ℝ}
    (hθ : ∑ i, arg (bondRatio u i) = 2 * N * θ)
    (hρ : waveRho lam * Real.tan θ ≤ Real.tanh ((∑ i, Real.log (F i / G i)) / (2 * N))) :
    2 * N * Real.sin θ ^ 2 * J
      ≤ -lam.re * Real.tanh ((∑ i, Real.log (F i / G i)) / (2 * N)) * ∑ i, m i := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hT := h.tanh_pos
  have h1 := h.le_normSq hθ
  have h2 := h.tan_le hθ
  obtain ⟨hθ1, hθ2⟩ := h.angle_mem hθ
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hθ1 hθ2
  have hco := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ1 (by linarith [Real.pi_pos])
  set T := Real.tanh ((∑ i, Real.log (F i / G i)) / (2 * N))
  set t := Real.tan θ with ht'
  have hI := h.im_pos
  have hJ := h.J_pos
  have hr := h.waveRho_pos
  have hlam : normSq lam = lam.im ^ 2 * (1 + waveRho lam ^ 2) := by
    rw [waveRho, normSq_apply]
    field_simp
    ring
  have hre : -lam.re = waveRho lam * lam.im := (div_mul_cancel₀ _ hI.ne').symm
  have hsin : Real.sin θ = t * Real.cos θ := by rw [ht', Real.tan_mul_cos hco.ne']
  have hM : 0 < ∑ i, m i := sum_pos (fun i _ => h.m_pos i) univ_nonempty
  -- `ρ + 1/ρ ≤ t/T + T/t` between `t/T` and `T/t`
  have h3 : (1 + waveRho lam ^ 2) * (t * T) ≤ waveRho lam * (t ^ 2 + T ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hρ)]
  rw [hlam, hsin] at h1
  rw [hsin, hre]
  have h4 : 2 * N * t * (t ^ 2 + T ^ 2) * Real.cos θ ^ 2 * J
      ≤ lam.im * (1 + waveRho lam ^ 2) * T ^ 2 * ∑ i, m i := by
    have e : 2 * N * t * ((t * Real.cos θ) ^ 2 / T ^ 2 + Real.cos θ ^ 2) * (J * lam.im)
        = 2 * N * t * (t ^ 2 + T ^ 2) * Real.cos θ ^ 2 * J * (lam.im / T ^ 2) := by
      field_simp
    rw [e] at h1
    refine le_of_mul_le_mul_right (h1.trans_eq ?_) (by positivity : 0 < lam.im / T ^ 2)
    field_simp
  have h5 : 0 < t ^ 2 + T ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ h5
  calc 2 * N * (t * Real.cos θ) ^ 2 * J * (t ^ 2 + T ^ 2)
      = 2 * N * t * (t ^ 2 + T ^ 2) * Real.cos θ ^ 2 * J * t := by ring
    _ ≤ lam.im * (1 + waveRho lam ^ 2) * T ^ 2 * (∑ i, m i) * t :=
        mul_le_mul_of_nonneg_right h4 ht.le
    _ = (1 + waveRho lam ^ 2) * (t * T) * (lam.im * T * ∑ i, m i) := by ring
    _ ≤ waveRho lam * (t ^ 2 + T ^ 2) * (lam.im * T * ∑ i, m i) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

end IsCyclicWave

end PhysicsMath.Mathematics
