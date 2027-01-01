module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import PhysicsMath.CondensedMatter.Altermagnets.Magnons

/-!
# The two magnon branches of an altermagnet

The frequencies of `Magnons.lean` are `ω = C(k) ± √(A(k)² - B(k)²)`. The two directions of
precession are split by `2C(k)`, which changes sign under the exchange of `k_x` and `k_y` like the
splitting of the electrons, and vanishes for `J₂ = J₂'`, in the antiferromagnet. Near `k = 0` both
frequencies are linear in `|k|`, as in an antiferromagnet.

## Physical assumptions
Those of `Magnons.lean`.

## Main definitions
- `magnonFreq`

## Main results
- `magnonFreq_swap`: **the splitting is a d-wave**, and vanishes in the antiferromagnet
- `sq_magnonB_le_sq_magnonA`: stability for `J₂ + J₂' ≤ 0`
- `tendsto_magnonFreq_div`: **linear dispersion** with the velocity `2S√(J₁(J₁ - J₂ - J₂'))`

## References
- L. Šmejkal et al., *Chiral magnons in altermagnetic RuO₂*, Phys. Rev. Lett. **131**, 256703
  (2023)
- Z. Liu et al., *Chiral split magnon in altermagnetic MnTe*, Phys. Rev. Lett. **133**, 156702
  (2024)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Altermagnets

open Filter
open scoped Topology

variable {J₁ J₂ J₂' S : ℝ} {k : Fin 2 → ℝ}

/-- The two branches `C ± √(A² - B²)`, with `s = ±1`. -/
noncomputable def magnonFreq (J₁ J₂ J₂' S s : ℝ) (k : Fin 2 → ℝ) : ℝ :=
  magnonC J₂ J₂' S k + s * √(magnonA J₁ J₂ J₂' S k ^ 2 - magnonB J₁ S k ^ 2)

/-- `C` changes sign under the exchange of the axes, `A` and `B` do not: the splitting is a
d-wave. In the antiferromagnet, `J₂ = J₂'`, it vanishes. -/
theorem magnonFreq_swap (s : ℝ) :
    magnonC J₂ J₂' S (k ∘ Equiv.swap 0 1) = -magnonC J₂ J₂' S k
      ∧ magnonA J₁ J₂ J₂' S (k ∘ Equiv.swap 0 1) = magnonA J₁ J₂ J₂' S k
      ∧ magnonB J₁ S (k ∘ Equiv.swap 0 1) = magnonB J₁ S k
      ∧ magnonFreq J₁ J₂ J₂ S s k = s * √(magnonA J₁ J₂ J₂ S k ^ 2 - magnonB J₁ S k ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [magnonC, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  · simp only [magnonA, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  · simp only [magnonB, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  · simp [magnonFreq, magnonC]

/-- **Stability**: if `J₁ ≥ 0` and `J₂ + J₂' ≤ 0`, then `B² ≤ A²`, so that all frequencies are
real. -/
theorem sq_magnonB_le_sq_magnonA (h1 : 0 ≤ J₁) (h2 : J₂ + J₂' ≤ 0) :
    magnonB J₁ S k ^ 2 ≤ magnonA J₁ J₂ J₂' S k ^ 2 := by
  have hA : 4 * J₁ ≤ 4 * J₁ - (J₂ + J₂') * (2 - Real.cos (k 0) - Real.cos (k 1)) := by
    have := mul_nonpos_of_nonpos_of_nonneg h2
      (by linarith [Real.cos_le_one (k 0), Real.cos_le_one (k 1)] :
        0 ≤ 2 - Real.cos (k 0) - Real.cos (k 1))
    linarith
  have hB : |4 * J₁ * Real.cos (k 0 / 2) * Real.cos (k 1 / 2)| ≤ 4 * J₁ := by
    have h4 : 0 ≤ 4 * J₁ := by linarith
    rw [abs_mul, abs_mul, abs_of_nonneg h4]
    calc 4 * J₁ * |Real.cos (k 0 / 2)| * |Real.cos (k 1 / 2)|
        ≤ 4 * J₁ * 1 * 1 := by
          gcongr <;> exact Real.abs_cos_le_one _
      _ = 4 * J₁ := by ring
  have h := sq_le_sq.2 (hB.trans (hA.trans (le_abs_self _)))
  have eB : magnonB J₁ S k = S * (4 * J₁ * Real.cos (k 0 / 2) * Real.cos (k 1 / 2)) := by
    rw [magnonB]
    ring
  rw [eB, magnonA, mul_pow, mul_pow S]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg S)

private theorem one_sub_cos (x : ℝ) : 1 - Real.cos x = x ^ 2 / 2 * Real.sinc (x / 2) ^ 2 := by
  have h : x / 2 * Real.sinc (x / 2) = Real.sin (x / 2) := by
    rcases eq_or_ne (x / 2) 0 with h | h
    · simp [h]
    · rw [Real.sinc_of_ne_zero h, mul_div_cancel₀ _ h]
  have c := Real.cos_two_mul (x / 2)
  rw [mul_div_cancel₀ x two_ne_zero, Real.cos_sq'] at c
  rw [c, ← h]
  ring

private theorem eventually_normSq_pos :
    ∀ᶠ k : Fin 2 → ℝ in 𝓝[≠] 0, 0 < k 0 ^ 2 + k 1 ^ 2 := by
  filter_upwards [self_mem_nhdsWithin] with k hk
  refine lt_of_le_of_ne (by positivity) fun h => hk ?_
  obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
  funext i
  fin_cases i
  · exact pow_eq_zero_iff two_ne_zero |>.1 a
  · exact pow_eq_zero_iff two_ne_zero |>.1 b

/-- `(p k₀² + q k₁²)/k² → L` if both coefficients tend to `L`. -/
private theorem tendsto_weighted_sq_div {p q : (Fin 2 → ℝ) → ℝ} {L : ℝ}
    (hp : Tendsto p (𝓝 0) (𝓝 L)) (hq : Tendsto q (𝓝 0) (𝓝 L)) :
    Tendsto (fun k => (p k * k 0 ^ 2 + q k * k 1 ^ 2) / (k 0 ^ 2 + k 1 ^ 2))
      (𝓝[≠] 0) (𝓝 L) := by
  have rest : Tendsto (fun k : Fin 2 → ℝ => (q k - p k) * (k 1 ^ 2 / (k 0 ^ 2 + k 1 ^ 2)))
      (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => |q k - p k|) (fun k => ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rw [abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
    · have h := ((hq.sub hp).abs).mono_left (nhdsWithin_le_nhds (s := {(0 : Fin 2 → ℝ)}ᶜ))
      rwa [sub_self, abs_zero] at h
  have h := (hp.mono_left nhdsWithin_le_nhds).add rest
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_normSq_pos] with k hk
  field_simp
  ring

/-- `(A - B)/k² → S (J₁ - J₂ - J₂')/2`. -/
private theorem tendsto_magnonA_sub_magnonB_div :
    Tendsto (fun k => (magnonA J₁ J₂ J₂' S k - magnonB J₁ S k) / (k 0 ^ 2 + k 1 ^ 2))
      (𝓝[≠] 0) (𝓝 (S * (J₁ - J₂ - J₂') / 2)) := by
  set p : (Fin 2 → ℝ) → ℝ := fun k =>
    S * (J₁ / 2 * Real.sinc (k 0 / 4) ^ 2 - (J₂ + J₂') / 2 * Real.sinc (k 0 / 2) ^ 2)
  set q : (Fin 2 → ℝ) → ℝ := fun k =>
    S * (J₁ / 2 * Real.cos (k 0 / 2) * Real.sinc (k 1 / 4) ^ 2
      - (J₂ + J₂') / 2 * Real.sinc (k 1 / 2) ^ 2)
  have key : ∀ k, magnonA J₁ J₂ J₂' S k - magnonB J₁ S k = p k * k 0 ^ 2 + q k * k 1 ^ 2 := by
    intro k
    have a := one_sub_cos (k 0)
    have b := one_sub_cos (k 1)
    have c := one_sub_cos (k 0 / 2)
    have d := one_sub_cos (k 1 / 2)
    have e4 : ∀ x : ℝ, x / 2 / 2 = x / 4 := fun x => by ring
    rw [e4] at c d
    simp only [magnonA, magnonB, p, q]
    linear_combination (-(S * (J₂ + J₂'))) * a - S * (J₂ + J₂') * b + 4 * J₁ * S * c
      + 4 * J₁ * S * Real.cos (k 0 / 2) * d
  have cp : Tendsto p (𝓝 0) (𝓝 (S * (J₁ - J₂ - J₂') / 2)) := by
    have c : Continuous p := by
      have := Real.continuous_sinc
      fun_prop
    have e : p 0 = S * (J₁ - J₂ - J₂') / 2 := by
      simp [p]
      ring
    exact e ▸ c.tendsto 0
  have cq : Tendsto q (𝓝 0) (𝓝 (S * (J₁ - J₂ - J₂') / 2)) := by
    have c : Continuous q := by
      have := Real.continuous_sinc
      fun_prop
    have e : q 0 = S * (J₁ - J₂ - J₂') / 2 := by
      simp [q]
      ring
    exact e ▸ c.tendsto 0
  simp only [key]
  exact tendsto_weighted_sq_div cp cq

/-- `C/|k| → 0`. -/
private theorem tendsto_magnonC_div :
    Tendsto (fun k => magnonC J₂ J₂' S k / √(k 0 ^ 2 + k 1 ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
  refine squeeze_zero_norm'
    (a := fun k => |S * (J₂ - J₂')| * √(k 0 ^ 2 + k 1 ^ 2) / 2) ?_ ?_
  · filter_upwards [eventually_normSq_pos] with k hk
    have hr := Real.sqrt_pos.2 hk
    have hc : |Real.cos (k 1) - Real.cos (k 0)| ≤ (k 0 ^ 2 + k 1 ^ 2) / 2 := by
      rw [abs_le]
      constructor <;>
        linarith [Real.cos_le_one (k 0), Real.cos_le_one (k 1),
          Real.one_sub_sq_div_two_le_cos (x := k 0), Real.one_sub_sq_div_two_le_cos (x := k 1),
          sq_nonneg (k 0), sq_nonneg (k 1)]
    rw [Real.norm_eq_abs, magnonC, abs_div, abs_mul, abs_of_pos hr, div_le_iff₀ hr]
    refine (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans_eq ?_
    have e := Real.mul_self_sqrt hk.le
    linear_combination (-(|S * (J₂ - J₂')| / 2)) * e
  · have c : Continuous fun k : Fin 2 → ℝ =>
        |S * (J₂ - J₂')| * √(k 0 ^ 2 + k 1 ^ 2) / 2 := by fun_prop
    have h := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : Fin 2 → ℝ)}ᶜ))
    simpa using h

/-- **The dispersion near `k = 0` is linear**: if `J₂ + J₂' < J₁`, the frequencies near `k = 0`
are real and `ω/|k| → ±2S√(J₁ (J₁ - J₂ - J₂'))`. -/
theorem tendsto_magnonFreq_div (h1 : 0 < J₁) (h2 : J₂ + J₂' < J₁) (hS : 0 < S) (s : ℝ) :
    (∀ᶠ k in 𝓝[≠] 0, magnonB J₁ S k ^ 2 ≤ magnonA J₁ J₂ J₂' S k ^ 2) ∧
    Tendsto (fun k => magnonFreq J₁ J₂ J₂' S s k / √(k 0 ^ 2 + k 1 ^ 2)) (𝓝[≠] 0)
      (𝓝 (s * (2 * S * √(J₁ * (J₁ - J₂ - J₂'))))) := by
  have hk := eventually_normSq_pos
  set L := S * (J₁ - J₂ - J₂') / 2 with hL
  have minus : Tendsto (fun k => (magnonA J₁ J₂ J₂' S k - magnonB J₁ S k) / (k 0 ^ 2 + k 1 ^ 2))
      (𝓝[≠] 0) (𝓝 L) := tendsto_magnonA_sub_magnonB_div
  have plus : Tendsto (fun k => magnonA J₁ J₂ J₂' S k + magnonB J₁ S k) (𝓝[≠] 0)
      (𝓝 (8 * J₁ * S)) := by
    have c : Continuous fun k => magnonA J₁ J₂ J₂' S k + magnonB J₁ S k := by
      unfold magnonA magnonB
      fun_prop
    have e : magnonA J₁ J₂ J₂' S 0 + magnonB J₁ S 0 = 8 * J₁ * S := by
      simp [magnonA, magnonB]
      ring
    exact e ▸ (c.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨?_, ?_⟩
  · have hL0 : 0 < L := by
      have : 0 < J₁ - J₂ - J₂' := by linarith
      positivity
    filter_upwards [hk, minus.eventually_const_lt hL0,
      plus.eventually_const_lt (by positivity : (0 : ℝ) < 8 * J₁ * S)] with k hk hm hp
    have hm' := (div_pos_iff_of_pos_right hk).1 hm
    nlinarith [mul_pos hm' hp]
  have Clim := tendsto_magnonC_div (J₂ := J₂) (J₂' := J₂') (S := S)
  have root := (minus.mul plus).sqrt
  have val : √(L * (8 * J₁ * S)) = 2 * S * √(J₁ * (J₁ - J₂ - J₂')) := by
    have e : L * (8 * J₁ * S) = (2 * S) ^ 2 * (J₁ * (J₁ - J₂ - J₂')) := by
      rw [hL]
      ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg zero_le_two hS.le)]
  rw [val] at root
  have h := Clim.add (root.const_mul s)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hk] with k hk
  have e : (magnonA J₁ J₂ J₂' S k - magnonB J₁ S k) / (k 0 ^ 2 + k 1 ^ 2)
        * (magnonA J₁ J₂ J₂' S k + magnonB J₁ S k)
      = (magnonA J₁ J₂ J₂' S k ^ 2 - magnonB J₁ S k ^ 2) / (k 0 ^ 2 + k 1 ^ 2) := by
    ring
  rw [magnonFreq, e, Real.sqrt_div' _ hk.le]
  ring

end PhysicsMath.CondensedMatter.Altermagnets
