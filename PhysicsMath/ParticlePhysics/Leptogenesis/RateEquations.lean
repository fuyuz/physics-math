module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.LinearODE

/-!
# Out of equilibrium: the rate equations of leptogenesis

The number `N` of heavy neutrinos and the asymmetry `B` as functions of `z = M/T` obey

`N' = -D (N - N_eq)`, `B' = ε D (N - N_eq) - W B`,

with the decay rate `D`, the washout rate `W` and the CP asymmetry `ε`. The solution is

`B(z) = B(0) e^{-∫₀ᶻ W} - ε ∫₀ᶻ N'(s) e^{-∫ₛᶻ W} ds`.

So in equilibrium, `N = N_eq`, no asymmetry arises (the third condition of Sakharov); an asymmetry
that exists before is washed out by the factor `e^{-∫W}`; and `|B(z) - B(0) e^{-∫W}|` is at most
`|ε| ∫|N'|`. For a number of neutrinos that only decreases, `B = ε κ` with an efficiency
`0 ≤ κ ≤ N(0) - N(z)`, equal to `N(0) - N(z)` without washout.

## Physical assumptions
Inputs that describe the system: the rate equations. The continuity of the functions `D`, `W`,
`N_eq` and the signs of `D` and `W` are hypotheses of the theorems that use them.

## Main definitions
- `IsLeptogenesisSolution ε D W Neq N B`, `efficiency`

## Main results
- `exists_isLeptogenesisSolution`
- `IsLeptogenesisSolution.asymmetry_eq`
- `IsLeptogenesisSolution.eq_zero_of_equilibrium`, `asymmetry_eq_of_equilibrium`
- `IsLeptogenesisSolution.abs_asymmetry_sub_le`
- `IsLeptogenesisSolution.equilibrium_le`: `N ≥ N_eq` if `N_eq` decreases
- `IsLeptogenesisSolution.efficiency_mem_Icc`, `asymmetry_of_no_washout`

## Not covered
The calculation of `D`, `W` and `N_eq`, and the conversion of the lepton asymmetry into baryons.

## References
- E. W. Kolb, S. Wolfram, *Baryon number generation in the early universe*, Nucl. Phys. B
  **172**, 224 (1980)
- W. Buchmüller, P. Di Bari, M. Plümacher, *Leptogenesis for pedestrians*, Ann. Phys. **315**,
  305 (2005)
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics

namespace PhysicsMath.ParticlePhysics.Leptogenesis

/-- `N' = -D (N - N_eq)` and `B' = ε D (N - N_eq) - W B`. -/
structure IsLeptogenesisSolution (ε : ℝ) (D W Neq N B : ℝ → ℝ) : Prop where
  /-- Decays and inverse decays drive the number of heavy neutrinos to equilibrium. -/
  abundance : ∀ z, HasDerivAt N (-(D z * (N z - Neq z))) z
  /-- The decays out of equilibrium are the source of the asymmetry, the washout reduces it. -/
  asymmetry : ∀ z, HasDerivAt B (ε * (D z * (N z - Neq z)) - W z * B z) z

variable {ε : ℝ} {D W Neq N B : ℝ → ℝ}

/-- The equations have a solution for all initial values. -/
theorem exists_isLeptogenesisSolution (ε : ℝ) (hD : Continuous D) (hW : Continuous W)
    (hNeq : Continuous Neq) (N₀ B₀ : ℝ) :
    ∃ N B : ℝ → ℝ, N 0 = N₀ ∧ B 0 = B₀ ∧ IsLeptogenesisSolution ε D W Neq N B := by
  have hs : ∀ f : ℝ → ℝ, Continuous f →
      Continuous fun z => -f z • ContinuousLinearMap.id ℝ ℝ :=
    fun f hf => hf.neg.smul continuous_const
  obtain ⟨N, hN0, hN⟩ := exists_hasDerivAt_linear (hs D hD) (hD.mul hNeq) N₀
  have hNc : Continuous N := continuous_iff_continuousAt.2 fun z => (hN z).continuousAt
  obtain ⟨B, hB0, hB⟩ := exists_hasDerivAt_linear (hs W hW)
    (g := fun z => ε * (D z * (N z - Neq z))) (continuous_const.mul (hD.mul (hNc.sub hNeq))) B₀
  refine ⟨N, B, hN0, hB0, fun z => (hN z).congr_deriv ?_, fun z => (hB z).congr_deriv ?_⟩
  · simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Pi.mul_apply]
    ring
  · simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring

namespace IsLeptogenesisSolution

private theorem continuous_deriv (h : IsLeptogenesisSolution ε D W Neq N B) (hD : Continuous D)
    (hNeq : Continuous Neq) : Continuous (deriv N) := by
  have hNc : Continuous N :=
    continuous_iff_continuousAt.2 fun z => (h.abundance z).continuousAt
  have e : deriv N = fun z => -(D z * (N z - Neq z)) := funext fun z => (h.abundance z).deriv
  rw [e]
  exact (hD.mul (hNc.sub hNeq)).neg

/-- **The solution**: `B(z) = B(0) e^{-∫₀ᶻ W} - ε ∫₀ᶻ N'(s) e^{-∫ₛᶻ W} ds`. -/
theorem asymmetry_eq (h : IsLeptogenesisSolution ε D W Neq N B) (hD : Continuous D)
    (hW : Continuous W) (hNeq : Continuous Neq) (z : ℝ) :
    B z = B 0 * Real.exp (-∫ u in (0 : ℝ)..z, W u)
      - ε * ∫ s in (0 : ℝ)..z, deriv N s * Real.exp (-∫ u in s..z, W u) := by
  set Φ : ℝ → ℝ := fun z => ∫ u in (0 : ℝ)..z, W u with hΦ
  have hΦd : ∀ s, HasDerivAt Φ (W s) s := fun s => hW.integral_hasStrictDerivAt 0 s |>.hasDerivAt
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun s => (hΦd s).continuousAt
  have hd : ∀ s, HasDerivAt (fun s => B s * Real.exp (Φ s))
      (-ε * (deriv N s * Real.exp (Φ s))) s := fun s => by
    refine ((h.asymmetry s).mul (hΦd s).exp).congr_deriv ?_
    rw [(h.abundance s).deriv]
    ring
  have hint : IntervalIntegrable (fun s => -ε * (deriv N s * Real.exp (Φ s))) volume 0 z :=
    (continuous_const.mul ((h.continuous_deriv hD hNeq).mul
      (Real.continuous_exp.comp hΦc))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hint
  have hΦ0 : Φ 0 = 0 := intervalIntegral.integral_same
  rw [intervalIntegral.integral_const_mul, hΦ0, Real.exp_zero, mul_one] at hftc
  have hsplit : ∀ s, Real.exp (-∫ u in s..z, W u) = Real.exp (Φ s) * Real.exp (-Φ z) := fun s => by
    rw [← Real.exp_add, ← intervalIntegral.integral_interval_sub_left
      (hW.intervalIntegrable 0 z) (hW.intervalIntegrable 0 s)]
    congr 1
    simp only [hΦ]
    ring
  have hI : ∫ s in (0 : ℝ)..z, deriv N s * Real.exp (-∫ u in s..z, W u)
      = (∫ s in (0 : ℝ)..z, deriv N s * Real.exp (Φ s)) * Real.exp (-Φ z) := by
    simp only [hsplit, ← mul_assoc]
    exact intervalIntegral.integral_mul_const _ _
  have h1 : Real.exp (Φ z) * Real.exp (-Φ z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hI]
  linear_combination (-Real.exp (-Φ z)) * hftc - B z * h1

/-- **In equilibrium an asymmetry is only washed out**: if `N = N_eq` at all times,
`B(z) = B(0) e^{-∫₀ᶻ W}`. -/
theorem asymmetry_eq_of_equilibrium (h : IsLeptogenesisSolution ε D W Neq N B)
    (hW : Continuous W) (heq : ∀ s, N s = Neq s) (z : ℝ) :
    B z = B 0 * Real.exp (-∫ u in (0 : ℝ)..z, W u) := by
  set Φ : ℝ → ℝ := fun z => ∫ u in (0 : ℝ)..z, W u with hΦ
  have hd : ∀ s, HasDerivAt (fun s => B s * Real.exp (Φ s)) 0 s := fun s => by
    have hΦd : HasDerivAt Φ (W s) s := hW.integral_hasStrictDerivAt 0 s |>.hasDerivAt
    refine ((h.asymmetry s).mul hΦd.exp).congr_deriv ?_
    rw [heq, sub_self, mul_zero, mul_zero]
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) z 0
  have hΦ0 : Φ 0 = 0 := intervalIntegral.integral_same
  rw [hΦ0, Real.exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **The third condition of Sakharov**: in equilibrium no asymmetry arises. -/
theorem eq_zero_of_equilibrium (h : IsLeptogenesisSolution ε D W Neq N B)
    (hW : Continuous W) (heq : ∀ s, N s = Neq s) (hB : B 0 = 0) (z : ℝ) : B z = 0 := by
  rw [h.asymmetry_eq_of_equilibrium hW heq, hB, zero_mul]

private theorem washout_factor_le_one (hW0 : ∀ s, 0 ≤ W s) {s z : ℝ} (hs : s ≤ z) :
    Real.exp (-∫ u in s..z, W u) ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (intervalIntegral.integral_nonneg hs fun u _ => hW0 u))

private theorem continuous_washout_factor (hW : Continuous W) (z : ℝ) :
    Continuous fun s => Real.exp (-∫ u in s..z, W u) := by
  have e : (fun s => ∫ u in s..z, W u) = fun s => -∫ u in z..s, W u :=
    funext fun s => intervalIntegral.integral_symm _ _
  have hc : Continuous fun s => ∫ u in s..z, W u := by
    rw [e]
    exact (intervalIntegral.continuous_primitive (fun a b => hW.intervalIntegrable a b) z).neg
  exact Real.continuous_exp.comp hc.neg

/-- **The asymmetry is at most `|ε| ∫|N'|`**, besides what is left of the initial one. -/
theorem abs_asymmetry_sub_le (h : IsLeptogenesisSolution ε D W Neq N B) (hD : Continuous D)
    (hW : Continuous W) (hNeq : Continuous Neq) (hW0 : ∀ s, 0 ≤ W s) {z : ℝ} (hz : 0 ≤ z) :
    |B z - B 0 * Real.exp (-∫ u in (0 : ℝ)..z, W u)| ≤ |ε| * ∫ s in (0 : ℝ)..z, |deriv N s| := by
  have hc := h.continuous_deriv hD hNeq
  have e : B z - B 0 * Real.exp (-∫ u in (0 : ℝ)..z, W u)
      = -(ε * ∫ s in (0 : ℝ)..z, deriv N s * Real.exp (-∫ u in s..z, W u)) := by
    rw [h.asymmetry_eq hD hW hNeq]
    ring
  rw [e, abs_neg, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (intervalIntegral.abs_integral_le_integral_abs hz).trans ?_
  refine intervalIntegral.integral_mono_on hz
    ((hc.mul (continuous_washout_factor hW z)).abs.intervalIntegrable _ _)
    (hc.abs.intervalIntegrable _ _) fun s hs => ?_
  rw [abs_mul, Real.abs_exp]
  exact mul_le_of_le_one_right (abs_nonneg _) (washout_factor_le_one hW0 hs.2)

/-- **The neutrinos lag behind a decreasing equilibrium**: if `N_eq` does not increase and
`N(0) ≥ N_eq(0)`, then `N(z) ≥ N_eq(z)` for `z ≥ 0`. -/
theorem equilibrium_le (h : IsLeptogenesisSolution ε D W Neq N B) (hD : Continuous D)
    (hNeq : Differentiable ℝ Neq) (hdec : ∀ s, deriv Neq s ≤ 0) (h0 : Neq 0 ≤ N 0) {z : ℝ}
    (hz : 0 ≤ z) : Neq z ≤ N z := by
  set Ψ : ℝ → ℝ := fun z => ∫ u in (0 : ℝ)..z, D u with hΨ
  have hΨd : ∀ s, HasDerivAt Ψ (D s) s := fun s => hD.integral_hasStrictDerivAt 0 s |>.hasDerivAt
  have hd : ∀ s, HasDerivAt (fun s => (N s - Neq s) * Real.exp (Ψ s))
      (-deriv Neq s * Real.exp (Ψ s)) s := fun s => by
    refine (((h.abundance s).sub (hNeq s).hasDerivAt).mul (hΨd s).exp).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hmono : Monotone fun s => (N s - Neq s) * Real.exp (Ψ s) :=
    monotone_of_hasDerivAt_nonneg hd fun s =>
      mul_nonneg (neg_nonneg.2 (hdec s)) (Real.exp_nonneg _)
  have h1 := hmono hz
  have hΨ0 : Ψ 0 = 0 := intervalIntegral.integral_same
  simp only [hΨ0, Real.exp_zero, mul_one] at h1
  have h2 : 0 ≤ (N z - Neq z) * Real.exp (Ψ z) := (sub_nonneg.2 h0).trans h1
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left h2 (Real.exp_pos _))

end IsLeptogenesisSolution

/-- The efficiency `κ(z) = -∫₀ᶻ N'(s) e^{-∫ₛᶻ W} ds`. -/
noncomputable def efficiency (W N : ℝ → ℝ) (z : ℝ) : ℝ :=
  -∫ s in (0 : ℝ)..z, deriv N s * Real.exp (-∫ u in s..z, W u)

namespace IsLeptogenesisSolution

/-- Without an initial asymmetry `B = ε κ`. -/
theorem asymmetry_eq_mul_efficiency (h : IsLeptogenesisSolution ε D W Neq N B)
    (hD : Continuous D) (hW : Continuous W) (hNeq : Continuous Neq) (hB : B 0 = 0) (z : ℝ) :
    B z = ε * efficiency W N z := by
  rw [h.asymmetry_eq hD hW hNeq, hB, efficiency]
  ring

/-- **The efficiency lies between `0` and the number of neutrinos that have decayed**, if they only
decay, `N ≥ N_eq`. -/
theorem efficiency_mem_Icc (h : IsLeptogenesisSolution ε D W Neq N B)
    (hW : Continuous W) (hD0 : ∀ s, 0 ≤ D s) (hW0 : ∀ s, 0 ≤ W s)
    (hN : ∀ s, 0 ≤ s → Neq s ≤ N s) {z : ℝ} (hz : 0 ≤ z) :
    efficiency W N z ∈ Set.Icc 0 (N 0 - N z) := by
  have hneg : ∀ s ∈ Set.Icc 0 z, 0 ≤ -deriv N s := fun s hs => by
    rw [(h.abundance s).deriv, neg_neg]
    exact mul_nonneg (hD0 s) (sub_nonneg.2 (hN s hs.1))
  -- the derivative of a monotone function is integrable
  have hint : IntervalIntegrable (fun s => -deriv N s) volume 0 z := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := fun s => -N s)
      (continuous_iff_continuousAt.2 fun s => (h.abundance s).continuousAt).neg.continuousOn
      (fun s _ => (h.abundance s).differentiableAt.hasDerivAt.neg) fun s hs => hneg s ?_
    rw [min_eq_left hz, max_eq_right hz] at hs
    exact Set.Ioo_subset_Icc_self hs
  have e : efficiency W N z
      = ∫ s in (0 : ℝ)..z, -deriv N s * Real.exp (-∫ u in s..z, W u) := by
    rw [efficiency, ← intervalIntegral.integral_neg]
    simp only [neg_mul]
  have htot : ∫ s in (0 : ℝ)..z, -deriv N s = N 0 - N z := by
    have h' : IntervalIntegrable (deriv N) volume 0 z := by
      simpa only [Pi.neg_def, neg_neg] using hint.neg
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
      (fun s _ => (h.abundance s).differentiableAt) h', neg_sub]
  rw [e, ← htot]
  refine ⟨intervalIntegral.integral_nonneg hz fun s hs =>
      mul_nonneg (hneg s hs) (Real.exp_nonneg _), ?_⟩
  exact intervalIntegral.integral_mono_on hz
    (hint.mul_continuousOn (continuous_washout_factor hW z).continuousOn) hint
    fun s hs => mul_le_of_le_one_right (hneg s hs) (washout_factor_le_one hW0 hs.2)

/-- **Without washout** `B = ε (N(0) - N(z))`. -/
theorem asymmetry_of_no_washout (h : IsLeptogenesisSolution ε D 0 Neq N B) (hB : B 0 = 0)
    (z : ℝ) : B z = ε * (N 0 - N z) := by
  have hd : ∀ s, HasDerivAt (fun s => B s + ε * N s) 0 s := fun s => by
    refine ((h.asymmetry s).add ((h.abundance s).const_mul ε)).congr_deriv ?_
    rw [Pi.zero_apply, zero_mul, sub_zero]
    ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) z 0
  rw [hB, zero_add] at hc
  linear_combination hc

end IsLeptogenesisSolution

end PhysicsMath.ParticlePhysics.Leptogenesis
