module

public import PhysicsMath.StatisticalMechanics.SelfOrganization.Synchronization.Adler

/-!
# A density wave with one phase: depinning and narrow-band noise

With one phase, `φ' = F - F_T sin φ` (Adler's equation). For `|F| ≤ |F_T|` the wave comes to rest.
Above the threshold it slides with the mean velocity `±√(F² - F_T²)`: the current is not linear in
the field, and it is modulated periodically with a frequency proportional to the mean current
(narrow-band noise).

## Physical assumptions
The **model** of Grüner, Zawadowski and Chaikin: one degree of freedom, overdamped, in the
potential of the pinning centres, `F_T` the threshold field. It is an input that describes the
system; the current of the wave is proportional to `φ'`.

## Main definitions
- `slidingVelocity F F_T`

## Main results
- `tendsto_div_slidingVelocity`: at rest up to the threshold, `√(F² - F_T²)` above
- `tendsto_slidingVelocity_div`: Ohm's law is approached only for large fields
- `exists_period_of_sliding`: the narrow-band noise

## References
- G. Grüner, A. Zawadowski, P. M. Chaikin, *Nonlinear Conductivity and Noise due to
  Charge-Density-Wave Depinning in NbSe₃*, Phys. Rev. Lett. **46**, 511 (1981),
  doi 10.1103/PhysRevLett.46.511
-/

@[expose] public section

open Real Filter PhysicsMath.StatisticalMechanics.SelfOrganization
open scoped Topology

namespace PhysicsMath.CondensedMatter.ChargeDensityWaves

variable {F FT : ℝ} {φ : ℝ → ℝ}

/-- The mean velocity of the phase in the field `F` with the threshold field `F_T`. -/
noncomputable def slidingVelocity (F FT : ℝ) : ℝ :=
  if |F| ≤ |FT| then 0 else driftFrequency F FT

/-- **Depinning**: every solution of `φ' = F - F_T sin φ` has the mean velocity
`slidingVelocity F F_T`: zero up to the threshold and `sign F · √(F² - F_T²)` above. -/
theorem tendsto_div_slidingVelocity (h : IsAdlerSolution F FT φ) :
    Tendsto (fun t => φ t / t) atTop (𝓝 (slidingVelocity F FT)) := by
  unfold slidingVelocity
  split_ifs with hF
  · obtain ⟨L, -, hL⟩ := h.tendsto_locked hF
    exact hL.div_atTop tendsto_id
  · exact h.tendsto_div (not_le.mp hF)

/-- At large fields the velocity approaches `F`: `v/F → 1`. -/
theorem tendsto_slidingVelocity_div (FT : ℝ) :
    Tendsto (fun F => slidingVelocity F FT / F) atTop (𝓝 1) := by
  have h : Tendsto (fun F : ℝ => √(1 - FT ^ 2 / F ^ 2)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun F : ℝ => FT ^ 2 / F ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    simpa using (h0.const_sub 1).sqrt
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop |FT|] with F hF
  have hF0 : 0 < F := (abs_nonneg _).trans_lt hF
  rw [slidingVelocity, ite_eq_right (by rw [abs_of_pos hF0]; exact not_le.mpr hF), driftFrequency,
    Real.sign_of_pos hF0, one_mul]
  have e : 1 - FT ^ 2 / F ^ 2 = (F ^ 2 - FT ^ 2) / F ^ 2 := by
    field_simp
  rw [e, sqrt_div' _ (sq_nonneg _), sqrt_sq hF0.le]

/-- **Narrow-band noise**: above the threshold the phase advances by `±2π` in the time
`T = 2π/|v|`, and the current `φ'` has this period. The frequency `1/T = |v|/2π` is proportional to
the mean current. -/
theorem exists_period_of_sliding (h : IsAdlerSolution F FT φ) (hF : |FT| < |F|) :
    let T := 2 * π / |slidingVelocity F FT|
    0 < T ∧ (∀ t, φ (t + T) = φ t + Real.sign F * (2 * π)) ∧
      Function.Periodic (deriv φ) T := by
  intro T
  have hF0 : F ≠ 0 := abs_pos.mp ((abs_nonneg FT).trans_lt hF)
  have hv : slidingVelocity F FT = driftFrequency F FT := ite_eq_right (not_le.mpr hF)
  have hsq : 0 < √(F ^ 2 - FT ^ 2) := sqrt_pos.mpr (sub_pos.mpr (sq_lt_sq.mpr hF))
  have hsign : Real.sign F = 1 ∨ Real.sign F = -1 :=
    (Real.sign_apply_eq_of_ne_zero F hF0).symm
  have habs : |driftFrequency F FT| = √(F ^ 2 - FT ^ 2) := by
    rw [driftFrequency, abs_mul, abs_of_pos hsq]
    rcases hsign with h | h <;> simp [h]
  have hT : 0 < T := by
    refine div_pos two_pi_pos ?_
    rw [hv, habs]
    exact hsq
  set s := Real.sign F with hs
  have hdrift : driftFrequency F FT = s * √(F ^ 2 - FT ^ 2) := rfl
  have hs2 : s * s = 1 := by rcases hsign with h | h <;> rw [h] <;> norm_num
  have hsin : ∀ x, sin (x + s * (2 * π)) = sin x := fun x => by
    rcases hsign with h | h <;> rw [h]
    · rw [one_mul, sin_add_two_pi]
    · rw [neg_one_mul, ← sub_eq_add_neg, sin_sub_two_pi]
  have hfield : ∀ x, adlerField F FT (x + s * (2 * π)) = adlerField F FT x := fun x => by
    rw [adlerField, adlerField, hsin]
  have hc : Continuous φ := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  -- a time at which the phase has advanced by one turn
  obtain ⟨C, hC⟩ := h.abs_sub_drift_le hF
  have hex : ∃ t₁, φ t₁ = φ 0 + s * (2 * π) := by
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => s * (φ t - φ 0) := ⟨_, rfl⟩
    have hg0 : g 0 = 0 := by simp [hg]
    obtain ⟨b, hb0, hb⟩ : ∃ b, 0 ≤ b ∧ 2 * π ≤ g b := by
      refine ⟨(2 * π + |C|) / √(F ^ 2 - FT ^ 2), by positivity, ?_⟩
      have h1 := hC ((2 * π + |C|) / √(F ^ 2 - FT ^ 2))
      rw [hdrift, mul_assoc, mul_div_cancel₀ _ hsq.ne'] at h1
      have h2 := abs_le.mp (h1.trans (le_abs_self C))
      rcases hsign with e | e <;> rw [e] at h2 <;> simp only [hg, e] <;> linarith [h2.1, h2.2]
    obtain ⟨t₁, -, ht₁⟩ := intermediate_value_Icc hb0
      (show Continuous g from hg ▸ continuous_const.mul (hc.sub continuous_const)).continuousOn
      ⟨by rw [hg0]; positivity, hb⟩
    refine ⟨t₁, ?_⟩
    have h3 : s * g t₁ = s * (2 * π) := by rw [ht₁]
    simp only [hg] at h3
    simp only [← mul_assoc, hs2, one_mul] at h3
    linear_combination h3
  obtain ⟨t₁, ht₁⟩ := hex
  -- the shifted solution is again a solution with the same start
  have hshift : ∀ t, φ (t + t₁) = φ t + s * (2 * π) := by
    have h1 : IsAdlerSolution F FT fun t => φ (t + t₁) - s * (2 * π) := fun t => by
      refine (((h (t + t₁)).comp_add_const t t₁).sub_const _).congr_deriv ?_
      rw [← hfield (φ (t + t₁) - s * (2 * π)), sub_add_cancel]
    have h2 := ODE_solution_unique_univ (v := fun _ => adlerField F FT) (s := fun _ => Set.univ)
      (fun _ => (lipschitzWith_adlerField F FT).lipschitzOnWith)
      (f := fun t => φ (t + t₁) - s * (2 * π)) (g := φ) (t₀ := 0)
      (fun t => ⟨h1 t, trivial⟩) (fun t => ⟨h t, trivial⟩) (by simp [ht₁])
    intro t
    have h3 := congrFun h2 t
    linear_combination h3
  -- the time `t₁` is the period
  have hn : ∀ n : ℕ, φ (n * t₁) = φ 0 + n * (s * (2 * π)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add_one, add_one_mul, hshift, ih]
      ring
  have ht₁T : t₁ = T := by
    have h1 : ∀ n : ℕ, |n * (s * (2 * π)) - driftFrequency F FT * (n * t₁)| ≤ C := fun n => by
      have h := hC (n * t₁)
      rwa [hn, add_sub_cancel_left] at h
    have h2 : s * (2 * π) = driftFrequency F FT * t₁ := by
      by_contra hne
      have hd : 0 < |s * (2 * π) - driftFrequency F FT * t₁| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨n, hn⟩ := exists_nat_gt (C / |s * (2 * π) - driftFrequency F FT * t₁|)
      rw [div_lt_iff₀ hd] at hn
      have h3 := h1 n
      rw [show (n : ℝ) * (s * (2 * π)) - driftFrequency F FT * (n * t₁)
        = n * (s * (2 * π) - driftFrequency F FT * t₁) by ring, abs_mul, Nat.abs_cast] at h3
      linarith
    have h3 : √(F ^ 2 - FT ^ 2) * t₁ = 2 * π := by
      rw [hdrift] at h2
      rcases hsign with e | e <;> rw [e] at h2 <;> linarith
    simp only [T, hv, habs]
    rw [eq_div_iff hsq.ne', mul_comm, h3]
  rw [ht₁T] at hshift
  refine ⟨hT, hshift, fun t => ?_⟩
  rw [(h (t + T)).deriv, (h t).deriv, hshift, hfield]

end PhysicsMath.CondensedMatter.ChargeDensityWaves
