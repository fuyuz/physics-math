module

public import PhysicsMath.Optics.Interference.TwoBeams

/-!
# The diffraction grating

`N` equal coherent sources with the separation `a` add the amplitudes `e^{-inδ}`, `δ = k s·a`.
The intensity `sin²(Nδ/2)/sin²(δ/2)` has principal maxima of height `N²` exactly at
`δ ∈ 2πℤ` (`d sin θ = mλ`), zeros at `δ = 2πj/N`, and stays bounded in `N` elsewhere. By
Rayleigh's criterion the resolving power is `λ/Δλ = mN`.

## Physical assumptions
Those of `TwoBeams.lean`; the slits act as coherent sources of equal amplitude.

## Main results
- `normSq_gratingSum_mul_sin`: `|∑_{n<N} e^{inδ}|² sin²(δ/2) = sin²(Nδ/2)`
- `normSq_gratingSum_eq_sq_iff`: the principal maxima
- `gratingSum_eq_zero`, `normSq_gratingSum_le`: zeros and the bound away from the maxima
- `tendsto_grating_intensity`: the pattern of `N` point sources far away
- `rayleigh_criterion`: **the resolving power `mN`**

## References
- M. Born, E. Wolf, *Principles of Optics*
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.Optics.Diffraction Filter Finset
open scoped Topology Matrix Real

namespace PhysicsMath.Optics.Interference

/-- The sum `∑_{n<N} e^{inδ}` of the amplitudes of `N` sources with successive phase `δ`. -/
noncomputable def gratingSum (N : ℕ) (δ : ℝ) : ℂ :=
  ∑ n ∈ range N, exp (I * (n * δ : ℝ))

theorem gratingSum_eq_geom (N : ℕ) (δ : ℝ) :
    gratingSum N δ = ∑ n ∈ range N, exp (I * δ) ^ n := by
  refine sum_congr rfl fun n _ => ?_
  rw [← exp_natCast_mul]
  push_cast
  ring_nf

private theorem normSq_exp_sub_one (x : ℝ) :
    normSq (exp (I * x) - 1) = 4 * Real.sin (x / 2) ^ 2 := by
  rw [normSq_eq_norm_sq, norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs]
  ring

/-- **The intensity of a grating**: `|∑ e^{inδ}|² sin²(δ/2) = sin²(Nδ/2)`. -/
theorem normSq_gratingSum_mul_sin (N : ℕ) (δ : ℝ) :
    normSq (gratingSum N δ) * Real.sin (δ / 2) ^ 2 = Real.sin (N * δ / 2) ^ 2 := by
  have h : gratingSum N δ * (exp (I * δ) - 1) = exp (I * (N * δ : ℝ)) - 1 := by
    rw [gratingSum_eq_geom, geom_sum_mul, ← exp_natCast_mul]
    push_cast
    ring_nf
  have h' := congrArg normSq h
  rw [normSq_mul, normSq_exp_sub_one, normSq_exp_sub_one] at h'
  linear_combination h' / 4

/-- `|∑ e^{inδ}|² = sin²(Nδ/2)/sin²(δ/2)`. -/
theorem normSq_gratingSum (N : ℕ) {δ : ℝ} (hδ : Real.sin (δ / 2) ≠ 0) :
    normSq (gratingSum N δ) = Real.sin (N * δ / 2) ^ 2 / Real.sin (δ / 2) ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hδ), normSq_gratingSum_mul_sin]

/-- `sin(δ/2) = 0` exactly for `δ ∈ 2πℤ`. -/
theorem sin_half_eq_zero_iff (δ : ℝ) : Real.sin (δ / 2) = 0 ↔ ∃ m : ℤ, δ = 2 * π * m := by
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by linarith⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [hm]; ring⟩

theorem gratingSum_of_sin_eq_zero (N : ℕ) {δ : ℝ} (h : Real.sin (δ / 2) = 0) :
    gratingSum N δ = N := by
  obtain ⟨m, rfl⟩ := (sin_half_eq_zero_iff δ).1 h
  have e : exp (I * (2 * π * m : ℝ)) = 1 := by
    rw [← exp_int_mul_two_pi_mul_I m]
    push_cast
    ring_nf
  rw [gratingSum_eq_geom, e]
  simp

theorem norm_gratingSum_le (N : ℕ) (δ : ℝ) : ‖gratingSum N δ‖ ≤ N := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ => (norm_exp_I_mul_ofReal _).le).trans ?_)
  simp

/-- **The principal maxima**: for `N ≥ 2` the intensity is `N²` exactly for `δ ∈ 2πℤ`, that is
`d sin θ = mλ`. -/
theorem normSq_gratingSum_eq_sq_iff {N : ℕ} (hN : 2 ≤ N) (δ : ℝ) :
    normSq (gratingSum N δ) = (N : ℝ) ^ 2 ↔ ∃ m : ℤ, δ = 2 * π * m := by
  rw [← sin_half_eq_zero_iff]
  constructor
  · intro h
    by_contra hs
    have h2 : ‖gratingSum 2 δ‖ < 2 := by
      have h := normSq_gratingSum_mul_sin 2 δ
      have e : Real.sin ((2 : ℕ) * δ / 2) = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
        rw [← Real.sin_two_mul]
        push_cast
        ring_nf
      have h4 : normSq (gratingSum 2 δ) = 4 * Real.cos (δ / 2) ^ 2 := by
        refine mul_right_cancel₀ (pow_ne_zero 2 hs) (h.trans ?_)
        rw [e]
        ring
      have hc : Real.cos (δ / 2) ^ 2 < 1 := by
        have := Real.sin_sq_add_cos_sq (δ / 2)
        have : 0 < Real.sin (δ / 2) ^ 2 := by positivity
        linarith
      rw [normSq_eq_norm_sq] at h4
      exact (sq_lt_sq₀ (norm_nonneg _) zero_le_two).1 (by linarith)
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hsplit : gratingSum (2 + M) δ
        = gratingSum 2 δ + ∑ n ∈ range M, exp (I * ((2 + n : ℕ) * δ : ℝ)) := by
      simp only [gratingSum, sum_range_add]
    have hrest : ‖∑ n ∈ range M, exp (I * ((2 + n : ℕ) * δ : ℝ))‖ ≤ M := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ =>
        (norm_exp_I_mul_ofReal _).le).trans ?_)
      simp
    have hlt : ‖gratingSum (2 + M) δ‖ < (2 + M : ℕ) := by
      rw [hsplit]
      push_cast at hrest ⊢
      exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le h2 hrest)
    rw [normSq_eq_norm_sq] at h
    exact absurd h (ne_of_lt (pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero))
  · intro h
    rw [gratingSum_of_sin_eq_zero N h, normSq_natCast, sq]

/-- **Zeros** at `δ = 2πj/N` for `j` not a multiple of `N`. -/
theorem gratingSum_eq_zero {N : ℕ} (hN : N ≠ 0) {j : ℤ} (hj : ¬(N : ℤ) ∣ j) :
    gratingSum N (2 * π * j / N) = 0 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hs : Real.sin (2 * π * j / N / 2) ≠ 0 := by
    rw [Ne, sin_half_eq_zero_iff]
    rintro ⟨m, hm⟩
    refine hj ⟨m, ?_⟩
    have h : (j : ℝ) = N * m := by
      field_simp at hm
      linear_combination hm
    exact_mod_cast h
  have h := normSq_gratingSum_mul_sin N (2 * π * j / N)
  have e : (N : ℝ) * (2 * π * j / N) / 2 = j * π := by
    field_simp
  rw [e, Real.sin_int_mul_pi, zero_pow two_ne_zero, mul_eq_zero,
    or_iff_left (pow_ne_zero 2 hs), normSq_eq_zero] at h
  exact h

/-- Away from the maxima the intensity is bounded independently of `N`. -/
theorem normSq_gratingSum_le (N : ℕ) {δ : ℝ} (hδ : Real.sin (δ / 2) ≠ 0) :
    normSq (gratingSum N δ) ≤ (Real.sin (δ / 2) ^ 2)⁻¹ := by
  rw [normSq_gratingSum N hδ, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (Real.sin_sq_le_one _)

/-- **The pattern of a grating** of `N` point sources at `n a`: far away in the direction `s` the
intensity is `|∑ e^{inδ}|²/R²` with `δ = k s·a`. -/
theorem tendsto_grating_intensity (k : ℝ) (a : Fin 3 → ℝ) (N : ℕ) {s : Fin 3 → ℝ}
    (hs : radius s = 1) :
    Tendsto (fun R : ℝ => R ^ 2 * normSq (pointSources k (fun n : Fin N => (n : ℝ) • a)
        (fun _ => 1) (R • s))) atTop (𝓝 (normSq (gratingSum N (k * (s ⬝ᵥ a))))) := by
  have h := tendsto_farField_intensity k (fun n : Fin N => (n : ℝ) • a) (fun _ => 1) hs
  have e : sourcesAmplitude k (fun n : Fin N => (n : ℝ) • a) (fun _ => 1) s
      = (starRingEnd ℂ) (gratingSum N (k * (s ⬝ᵥ a))) := by
    rw [sourcesAmplitude, gratingSum, map_sum, ← Fin.sum_univ_eq_sum_range
      fun n : ℕ => (starRingEnd ℂ) (exp (I * (n * (k * (s ⬝ᵥ a)) : ℝ)))]
    refine sum_congr rfl fun n _ => ?_
    rw [one_mul, ← exp_conj, map_mul, conj_I, conj_ofReal, dotProduct_smul, smul_eq_mul]
    push_cast
    ring_nf
  rwa [e, normSq_conj] at h

/-- The intensity of a grating of `N` slits for light of wavelength `l`, as a function of the path
difference `x = d sin θ` between neighbouring slits. -/
noncomputable def gratingIntensity (N : ℕ) (l x : ℝ) : ℝ :=
  normSq (gratingSum N (2 * π * x / l))

/-- **Rayleigh's criterion**: the principal maximum of order `m` of the wavelength `l` is at the
path difference `ml`; the next zero is at `ml + l/N`, and the intensity is positive between.
The maximum of the wavelength `l + Δ` falls on this zero exactly if `l/Δ = mN`: this is the
resolving power. -/
theorem rayleigh_criterion {N m : ℕ} (hN : 2 ≤ N) (hm : m ≠ 0) {l Δ : ℝ} (hl : 0 < l)
    (hΔ : Δ ≠ 0) :
    (∀ x ∈ Set.Ico (m * l) (m * l + l / N), 0 < gratingIntensity N l x) ∧
      gratingIntensity N l (m * l + l / N) = 0 ∧
      ((m : ℝ) * (l + Δ) = m * l + l / N ↔ l / Δ = m * N) := by
  have hN0 : N ≠ 0 := by omega
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · -- write `x = m l + t l/N` with `0 ≤ t < 1`
    set t := (x - m * l) * N / l with ht
    have ht0 : 0 ≤ t := div_nonneg (mul_nonneg (sub_nonneg.2 hx.1) (Nat.cast_nonneg N)) hl.le
    have ht1 : t < 1 := by
      have h := hx.2
      rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)] at h
      rwa [ht, div_lt_one hl]
    have hδ : 2 * π * x / l = 2 * π * (t / N) + m * (2 * π) := by
      rw [ht]
      field_simp
      ring
    unfold gratingIntensity
    rcases ht0.eq_or_lt with h0 | h0
    · have hs : Real.sin (2 * π * x / l / 2) = 0 := by
        rw [sin_half_eq_zero_iff]
        exact ⟨m, by rw [hδ, ← h0]; push_cast; ring⟩
      rw [gratingSum_of_sin_eq_zero N hs, normSq_natCast]
      exact mul_pos (Nat.cast_pos.2 hN0.bot_lt) (Nat.cast_pos.2 hN0.bot_lt)
    · refine lt_of_le_of_ne (normSq_nonneg _) fun h => ?_
      have h1 := normSq_gratingSum_mul_sin N (2 * π * x / l)
      rw [← h, zero_mul] at h1
      have e : (N : ℝ) * (2 * π * x / l) / 2 = t * π + (N * m : ℕ) * π := by
        rw [hδ]
        push_cast
        field_simp
      rw [e, Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm (N * m), pow_mul,
        neg_one_sq, one_pow, one_mul] at h1
      have := Real.sin_pos_of_pos_of_lt_pi (mul_pos h0 Real.pi_pos)
        (mul_lt_of_lt_one_left Real.pi_pos ht1)
      exact (pow_pos this 2).ne h1
  · have e : 2 * π * (m * l + l / N) / l = 2 * π * ((m * N + 1 : ℤ) : ℝ) / N := by
      push_cast
      field_simp
    have hj : ¬(N : ℤ) ∣ (m * N + 1 : ℤ) := by
      rw [Int.dvd_add_right (dvd_mul_left _ _)]
      intro h
      have := Int.le_of_dvd one_pos h
      omega
    rw [gratingIntensity, e, gratingSum_eq_zero hN0 hj, normSq_zero]
  · rw [div_eq_iff hΔ, mul_add, add_right_inj, eq_div_iff hN']
    constructor <;> intro h <;> linear_combination -h

end PhysicsMath.Optics.Interference
