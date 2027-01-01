module

public import PhysicsMath.Mathematics.DirichletIntegral
public import PhysicsMath.StatisticalMechanics.HeatBaths.LangevinLimit

/-!
# Baths whose friction loses its memory

An explicit sequence of baths that satisfies the hypotheses of `LangevinLimit.lean` for every
friction coefficient `γ ≥ 0`: `(n + 1)³` oscillators with the frequencies `ω j = (j + 1/2) δ`,
`δ = 1 / (n + 1)²`, and couplings `c j² / ω j² = 2γδ/π`. The largest frequency grows like `n`, so
`∫₀ᵗ Γ n` is close to `(2γ/π) ∫₀^{(n+1) t} sin u / u du`, which tends to `γ`.

## Physical assumptions
None. The bath is an example.

## Main definitions
- `denseBath γ n`

## Main results
- `tendsto_integral_memory_denseBath`, `exists_abs_integral_memory_denseBath_le`
- `tendsto_response_denseBath`: **`R n t → e^{-γ|t|/M}`**

## References
- G. W. Ford, M. Kac, P. Mazur, *Statistical mechanics of assemblies of coupled oscillators*, J.
  Math. Phys. **6**, 504 (1965)
-/

@[expose] public section

open Real Filter Set intervalIntegral PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.HeatBaths

/-- The spacing `1 / (n + 1)²` of the frequencies. -/
noncomputable def spacing (n : ℕ) : ℝ := (((n : ℝ) + 1) ^ 2)⁻¹

theorem spacing_pos (n : ℕ) : 0 < spacing n := by
  unfold spacing
  positivity

/-- **A dense bath** of `(n + 1)³` oscillators with equally spaced frequencies up to about
`n + 1`, coupled so that the friction coefficient tends to `γ`. -/
noncomputable def denseBath (γ : ℝ) (n : ℕ) : OscillatorBath (Fin ((n + 1) ^ 3)) where
  freq j := ((j : ℝ) + 1 / 2) * spacing n
  coupling j := ((j : ℝ) + 1 / 2) * spacing n * √(2 * γ * spacing n / π)
  freq_pos j := mul_pos (by positivity) (spacing_pos n)

/-- The midpoint sum of `cos (ω u)` over `ω ∈ [0, n + 1]` differs from its integral
`sin ((n + 1) u) / u = (n + 1) sinc ((n + 1) u)` by at most `|u| / (n + 1)`. -/
private theorem abs_sum_cos_sub_le (n : ℕ) (u : ℝ) :
    |(∑ j : Fin ((n + 1) ^ 3), spacing n * cos (((j : ℝ) + 1 / 2) * spacing n * u))
        - (n + 1) * sinc ((n + 1) * u)| ≤ |u| / (n + 1) := by
  set δ := spacing n with hδ
  have hδ0 : 0 < δ := spacing_pos n
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hNδ : (((n + 1) ^ 3 : ℕ) : ℝ) * δ = n + 1 := by
    rw [hδ, spacing]
    push_cast
    field_simp
  have hint : (n + 1) * sinc ((n + 1) * u)
      = ∑ j ∈ Finset.range ((n + 1) ^ 3),
          ∫ ω in (j : ℝ) * δ..((j + 1 : ℕ) : ℝ) * δ, cos (ω * u) := by
    rw [sum_integral_adjacent_intervals (a := fun j : ℕ => (j : ℝ) * δ)
      (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _), Nat.cast_zero, zero_mul, hNδ]
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · rw [integral_comp_mul_right cos hu, integral_cos, zero_mul, sin_zero, sub_zero,
        smul_eq_mul, sinc_of_ne_zero (mul_ne_zero hn.ne' hu)]
      field_simp
  rw [hint, Fin.sum_univ_eq_sum_range (fun j : ℕ => δ * cos (((j : ℝ) + 1 / 2) * δ * u)),
    ← Finset.sum_sub_distrib]
  have hcell : ∀ j : ℕ, |δ * cos (((j : ℝ) + 1 / 2) * δ * u)
      - ∫ ω in (j : ℝ) * δ..((j + 1 : ℕ) : ℝ) * δ, cos (ω * u)| ≤ δ * |u| * δ := by
    intro j
    have hlen : ((j + 1 : ℕ) : ℝ) * δ - (j : ℝ) * δ = δ := by
      push_cast
      ring
    have hle : (j : ℝ) * δ ≤ ((j + 1 : ℕ) : ℝ) * δ := by linarith
    have hconst : δ * cos (((j : ℝ) + 1 / 2) * δ * u)
        = ∫ _ in (j : ℝ) * δ..((j + 1 : ℕ) : ℝ) * δ, cos (((j : ℝ) + 1 / 2) * δ * u) := by
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := δ * |u|) fun ω hω => ?_).trans_eq ?_
    · rw [uIoc_of_le hle] at hω
      rw [Real.norm_eq_abs]
      refine (abs_cos_sub_cos_le _ _).trans ?_
      rw [← sub_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right (abs_le.2 ?_) (abs_nonneg _)
      have h1 := hω.1
      have h2 := hω.2
      push_cast at h2
      constructor <;> linarith
    · rw [hlen, abs_of_pos hδ0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hcell j).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : δ * ((n : ℝ) + 1) = ((n : ℝ) + 1)⁻¹ := by
    rw [hδ, spacing]
    field_simp
  calc (((n + 1) ^ 3 : ℕ) : ℝ) * (δ * |u| * δ)
      = |u| * (δ * ((((n + 1) ^ 3 : ℕ) : ℝ) * δ)) := by ring
    _ = |u| / (n + 1) := by rw [hNδ, h2, div_eq_mul_inv]

variable {γ : ℝ}

/-- The friction of the dense bath is close to the sine integral. -/
private theorem abs_integral_memory_sub_le (hγ : 0 ≤ γ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |(∫ s in 0..t, memory (denseBath γ n) s)
        - 2 * γ / π * ∫ u in (0 : ℝ)..(n + 1) * t, sinc u|
      ≤ 2 * γ / π * (t ^ 2 / (n + 1)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hmem : ∀ s, memory (denseBath γ n) s
      = 2 * γ / π * ∑ j : Fin ((n + 1) ^ 3),
          spacing n * cos (((j : ℝ) + 1 / 2) * spacing n * s) := by
    intro s
    rw [memory, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hf : ((j : ℝ) + 1 / 2) * spacing n ≠ 0 := ((denseBath γ n).freq_pos j).ne'
    have hsq : √(2 * γ * spacing n / π) ^ 2 = 2 * γ * spacing n / π :=
      sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg two_pos.le hγ) (spacing_pos n).le)
        pi_pos.le)
    simp only [denseBath]
    rw [mul_pow, hsq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hf)]
    ring
  have hsinc : ∫ u in (0 : ℝ)..(n + 1) * t, sinc u
      = ∫ s in 0..t, ((n : ℝ) + 1) * sinc ((n + 1) * s) := by
    rw [intervalIntegral.integral_const_mul, mul_integral_comp_mul_left, mul_zero]
  have hc : Continuous fun s => sinc (((n : ℝ) + 1) * s) := continuous_sinc.comp (by fun_prop)
  simp only [hmem]
  rw [hsinc, intervalIntegral.integral_const_mul, ← mul_sub,
    ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * γ / π), ← Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le_const (C := t / (n + 1))
    fun s hs => ?_).trans_eq ?_) (by positivity)
  · rw [uIoc_of_le ht] at hs
    refine (abs_sum_cos_sub_le n s).trans (div_le_div_of_nonneg_right ?_ hn.le)
    rw [abs_of_pos hs.1]
    exact hs.2
  · rw [sub_zero, abs_of_nonneg ht]
    ring

/-- **The integrated memory tends to `γ`** at every positive time. -/
theorem tendsto_integral_memory_denseBath (hγ : 0 ≤ γ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => ∫ s in 0..t, memory (denseBath γ n) s) atTop (𝓝 γ) := by
  have h1 : Tendsto (fun n : ℕ => 2 * γ / π * ∫ u in (0 : ℝ)..(n + 1) * t, sinc u) atTop
      (𝓝 γ) := by
    have h := (tendsto_integral_sinc.comp ((tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const ht)).const_mul (2 * γ / π)
    have hπ : 2 * γ / π * (π / 2) = γ := by
      have := pi_pos.ne'
      field_simp
    rwa [hπ] at h
  have h2 : Tendsto (fun n : ℕ => 2 * γ / π * (t ^ 2 / (n + 1))) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (2 * γ / π * t ^ 2)
    rw [mul_zero] at h
    exact h.congr fun n => by ring
  have h3 := squeeze_zero_norm (fun n => (Real.norm_eq_abs _).trans_le
    (abs_integral_memory_sub_le hγ n ht.le)) h2
  simpa using h3.add h1

/-- The integrated memory is bounded on bounded time intervals, uniformly in `n`. -/
theorem exists_abs_integral_memory_denseBath_le (hγ : 0 ≤ γ) (t₁ : ℝ) :
    ∃ C, ∀ n, ∀ t ∈ Icc 0 t₁, |∫ s in 0..t, memory (denseBath γ n) s| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_integral_sinc_le
  refine ⟨2 * γ / π * t₁ ^ 2 + 2 * γ / π * C, fun n t ht => ?_⟩
  have hn : (1 : ℝ) ≤ n + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hk : 0 ≤ 2 * γ / π := by positivity
  have h1 := abs_integral_memory_sub_le hγ n ht.1
  have h2 : t ^ 2 / (n + 1) ≤ t₁ ^ 2 :=
    (div_le_self (sq_nonneg _) hn).trans (pow_le_pow_left₀ ht.1 ht.2 2)
  have h3 : |2 * γ / π * ∫ u in (0 : ℝ)..(n + 1) * t, sinc u| ≤ 2 * γ / π * C := by
    rw [abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left (hC _ (mul_nonneg (by positivity) ht.1)) hk
  have h4 := abs_sub_abs_le_abs_sub (∫ s in 0..t, memory (denseBath γ n) s)
    (2 * γ / π * ∫ u in (0 : ℝ)..(n + 1) * t, sinc u)
  linarith [mul_le_mul_of_nonneg_left h2 hk]

/-- **Langevin's friction from an explicit sequence of baths**: the response functions tend to
`e^{-γ|t|/M}`. -/
theorem tendsto_response_denseBath {M : ℝ} (hM : 0 < M) (hγ : 0 ≤ γ) (t : ℝ) :
    Tendsto (fun n => response (denseBath γ n) M t) atTop (𝓝 (exp (-(γ / M) * |t|))) :=
  tendsto_response hM (fun _ => tendsto_integral_memory_denseBath hγ)
    (exists_abs_integral_memory_denseBath_le hγ) t

end PhysicsMath.StatisticalMechanics.HeatBaths
