module

public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.Mathematics.DampedModes

/-!
# Jams from nothing: the optimal velocity model

`N` cars on a ring of length `N h`. Each driver approaches the speed `V(gap)` that is appropriate
for the distance to the car in front, at the rate `a`: `x_n'' = a (V(x_{n+1} - x_n) - x_n')`.
Uniform flow, all gaps equal to `h`, is a solution. Small perturbations obey the linear equations
`y_n'' = a (b (y_{n+1} - y_n) - y_n')` with `b = V'(h)`, and the mode `exp (i k n + z t)` with
`k = 2πj/N` solves them if `z² + a z - a b (e^{ik} - 1) = 0`. Both roots have a negative real part
exactly if `a > b (1 + cos k)`. So uniform flow is stable on all rings exactly if `b ≤ a/2`; for
`b > a/2` it is unstable on every large enough ring, against the longest waves first: a jam forms
without any obstacle.

## Physical assumptions
The law of the drivers above; `a` and the function `V` are inputs.

## Main definitions
- `ringGap`, `ovField`: the equations of motion on the ring
- `ovLinear`, `IsLinearFlow`: the linearized equations

## Main results
- `hasDerivAt_uniformFlow`: uniform flow solves the equations
- `hasFDerivAt_ovField`: the linearization at uniform flow is `ovLinear`
- `isLinearFlow_mode`: the modes
- `IsLinearFlow.tendsto_sub_average`, `exists_isLinearFlow_not_tendsto`: **uniform flow is stable
  if `a > b (1 + cos k)` for all `k ≠ 0`, and unstable otherwise**
- `forall_stable_iff`, `eventually_unstable`, `longest_wave_unstable`

## Not covered
The nonlinear stage of the jam.

## References
- M. Bando, K. Hasebe, A. Nakayama, A. Shibata, Y. Sugiyama, *Dynamical model of traffic
  congestion and numerical simulation*, Phys. Rev. E **51**, 1035 (1995)
-/

@[expose] public section

open Finset Filter Set PhysicsMath.Mathematics ZMod
open scoped Topology Real

namespace PhysicsMath.StatisticalMechanics.Traffic

variable {N : ℕ} [NeZero N] {a b h : ℝ} {V : ℝ → ℝ}

/-- The distance from the car `n` to the car in front on a ring of length `N h`: the last car,
`n = -1`, follows the car `0` one turn ahead. -/
def ringGap (h : ℝ) (x : ZMod N → ℝ) (n : ZMod N) : ℝ :=
  x (n + 1) - x n + if n + 1 = 0 then N * h else 0

/-- **The equations of the optimal velocity model** for the positions `z.1` and the velocities
`z.2`: `x' = v`, `v_n' = a (V(gap_n) - v_n)`. -/
def ovField (a : ℝ) (V : ℝ → ℝ) (h : ℝ) (z : (ZMod N → ℝ) × (ZMod N → ℝ)) :
    (ZMod N → ℝ) × (ZMod N → ℝ) :=
  (z.2, fun n => a * (V (ringGap h z.1 n) - z.2 n))

/-- The positions and velocities of uniform flow at the time `t`. -/
def uniformFlow (V : ℝ → ℝ) (h : ℝ) (t : ℝ) : (ZMod N → ℝ) × (ZMod N → ℝ) :=
  (fun n => n.val * h + V h * t, fun _ => V h)

theorem ringGap_uniformFlow (t : ℝ) (n : ZMod N) : ringGap h (uniformFlow V h t).1 n = h := by
  have hlt := ZMod.val_lt n
  have hcast : ((n.val + 1 : ℕ) : ZMod N) = n + 1 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  simp only [ringGap, uniformFlow]
  split_ifs with h0
  · have hN : n.val + 1 = N := by
      rw [h0, ZMod.natCast_eq_zero_iff] at hcast
      have := Nat.le_of_dvd n.val.succ_pos hcast
      omega
    have : (N : ℝ) = n.val + 1 := by exact_mod_cast hN.symm
    rw [h0, ZMod.val_zero, this]
    push_cast
    ring
  · have hne : n.val + 1 ≠ N := fun c => h0 (by rw [← hcast, c, ZMod.natCast_self])
    have hv : (n + 1).val = n.val + 1 := by
      rw [← hcast, ZMod.val_cast_of_lt (by omega)]
    rw [hv]
    push_cast
    ring

/-- **Uniform flow solves the equations of motion.** -/
theorem hasDerivAt_uniformFlow (a : ℝ) (t : ℝ) :
    HasDerivAt (uniformFlow (N := N) V h) (ovField a V h (uniformFlow V h t)) t := by
  have hf : ovField a V h (uniformFlow (N := N) V h t) = (fun _ => V h, fun _ => 0) := by
    simp only [ovField, ringGap_uniformFlow]
    simp [uniformFlow]
  rw [hf]
  refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun n => ?_)
    (hasDerivAt_const t fun _ : ZMod N => V h)
  simpa using ((hasDerivAt_id t).const_mul (V h)).const_add ((n.val : ℝ) * h)

/-- The linearized equations for the deviations `y` of the positions and `w` of the velocities,
with `b = V'(h)`: `y' = w`, `w_n' = a (b (y_{n+1} - y_n) - w_n)`. -/
def ovLinear {R : Type*} [CommRing R] (a b : R) (z : (ZMod N → R) × (ZMod N → R)) :
    (ZMod N → R) × (ZMod N → R) :=
  (z.2, fun n => a * (b * (z.1 (n + 1) - z.1 n) - z.2 n))

/-- **The linear equations are the linearization at uniform flow.** -/
theorem hasFDerivAt_ovField (a : ℝ) (hV : HasDerivAt V b h) (t : ℝ) :
    ∃ A : (ZMod N → ℝ) × (ZMod N → ℝ) →L[ℝ] (ZMod N → ℝ) × (ZMod N → ℝ),
      HasFDerivAt (ovField a V h) A (uniformFlow V h t) ∧ ∀ z, A z = ovLinear a b z := by
  set p₁ : ZMod N → ((ZMod N → ℝ) × (ZMod N → ℝ)) →L[ℝ] ℝ := fun n =>
    (ContinuousLinearMap.proj n).comp (ContinuousLinearMap.fst ℝ (ZMod N → ℝ) (ZMod N → ℝ))
    with hp₁
  set p₂ : ZMod N → ((ZMod N → ℝ) × (ZMod N → ℝ)) →L[ℝ] ℝ := fun n =>
    (ContinuousLinearMap.proj n).comp (ContinuousLinearMap.snd ℝ (ZMod N → ℝ) (ZMod N → ℝ))
    with hp₂
  set A := (ContinuousLinearMap.snd ℝ (ZMod N → ℝ) (ZMod N → ℝ)).prod
    (ContinuousLinearMap.pi fun n => a • (b • (p₁ (n + 1) - p₁ n) - p₂ n)) with hA
  refine ⟨A, ?_, fun z => by simp [hA, hp₁, hp₂, ovLinear]⟩
  refine HasFDerivAt.prodMk hasFDerivAt_snd (hasFDerivAt_pi.2 fun n => ?_)
  have hgap : HasFDerivAt (fun z : (ZMod N → ℝ) × (ZMod N → ℝ) => ringGap h z.1 n)
      (p₁ (n + 1) - p₁ n) (uniformFlow V h t) :=
    (((p₁ (n + 1)).hasFDerivAt).sub (p₁ n).hasFDerivAt).add_const _
  have hV' : HasDerivAt V b (ringGap h (uniformFlow (N := N) V h t).1 n) := by
    rwa [ringGap_uniformFlow]
  have hcomp : HasFDerivAt (fun z : (ZMod N → ℝ) × (ZMod N → ℝ) => V (ringGap h z.1 n))
      (b • (p₁ (n + 1) - p₁ n)) (uniformFlow V h t) :=
    hV'.comp_hasFDerivAt (uniformFlow V h t) hgap
  exact (hcomp.sub (p₂ n).hasFDerivAt).const_mul a

/-- A solution of the linearized equations for the times `t ≥ 0`. The values are complex; the real
and imaginary parts of a solution are real solutions, since the coefficients are real. -/
def IsLinearFlow (a b : ℝ) (y w : ℝ → ZMod N → ℂ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => (y s, w s)) (ovLinear (a : ℂ) b (y t, w t)) (Ici 0) t

/-- **The modes** `exp (i k n + z t)` with `e^{ik} = stdAddChar j`, that is `k = 2πj/N`. -/
theorem isLinearFlow_mode (j : ZMod N) {z : ℂ}
    (hz : z ^ 2 + a * z - a * b * (stdAddChar j - 1) = 0) :
    IsLinearFlow a b (fun t n => stdAddChar (j * n) * Complex.exp (z * t))
      fun t n => z * (stdAddChar (j * n) * Complex.exp (z * t)) := by
  intro t _
  have h : HasDerivAt (fun s : ℝ => Complex.exp (z * s)) (Complex.exp (z * t) * z) t := by
    have h1 : HasDerivAt (fun s : ℝ => z * (s : ℂ)) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
    exact h1.cexp
  refine (HasDerivAt.prodMk (hasDerivAt_pi.2 fun n => ?_)
    (hasDerivAt_pi.2 fun n => ?_)).hasDerivWithinAt
  · exact (h.const_mul _).congr_deriv (by ring)
  · refine ((h.const_mul _).const_mul z).congr_deriv ?_
    dsimp only [ovLinear]
    rw [mul_add j, mul_one, AddChar.map_add_eq_mul]
    linear_combination (stdAddChar (j * n) * Complex.exp (z * t)) * hz

/-- `e^{ik}` for `k = 2πj/N`. -/
theorem stdAddChar_eq_exp (j : ZMod N) :
    stdAddChar j = Complex.exp ((2 * π * j.val / N : ℝ) * Complex.I) := by
  rw [stdAddChar_apply, toCircle_apply]
  congr 1
  push_cast
  ring

/-- **The criterion**: for `k = 2πj/N ≠ 0` both roots of `z² + a z - a b (e^{ik} - 1)` have a
negative real part exactly if `a > b (1 + cos k)`. -/
theorem forall_root_re_neg_iff_cos (ha : 0 < a) (hb : 0 < b) {k : ℝ} (hk : Real.cos k ≠ 1) :
    (∀ z : ℂ, z ^ 2 + a * z - a * b * (Complex.exp (k * Complex.I) - 1) = 0 → z.re < 0)
      ↔ b * (1 + Real.cos k) < a := by
  have hc : 0 < a ^ 2 * b * (1 - Real.cos k) :=
    mul_pos (mul_pos (pow_pos ha 2) hb) (sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one k) hk))
  have h := forall_root_re_neg_iff_of_complex ha (-(a * b * (Complex.exp (k * Complex.I) - 1)))
  simp only [← sub_eq_add_neg] at h
  rw [h]
  have hre : (-(a * b * (Complex.exp (k * Complex.I) - 1)) : ℂ).re = a * b * (1 - Real.cos k) := by
    simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    ring
  have him : (-(a * b * (Complex.exp (k * Complex.I) - 1)) : ℂ).im = -(a * b * Real.sin k) := by
    simp [Complex.mul_im, Complex.exp_ofReal_mul_I_im]
  have key : a ^ 2 * (a * b * (1 - Real.cos k)) - (-(a * b * Real.sin k)) ^ 2
      = a ^ 2 * b * (1 - Real.cos k) * (a - b * (1 + Real.cos k)) := by
    linear_combination -(a ^ 2 * b ^ 2) * Real.sin_sq_add_cos_sq k
  rw [hre, him, ← sub_pos, key, mul_pos_iff_of_pos_left hc, sub_pos]

private theorem cos_ne_one {j : ZMod N} (hj : j ≠ 0) : Real.cos (2 * π * j.val / N) ≠ 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hj0 : 0 < j.val := Nat.pos_of_ne_zero fun c => hj ((ZMod.val_eq_zero j).1 c)
  have h1 : (0 : ℝ) < 2 * π * j.val / N := by
    have : (0 : ℝ) < j.val := Nat.cast_pos.2 hj0
    positivity
  have h2 : 2 * π * j.val / N < 2 * π := by
    rw [div_lt_iff₀ hN]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.2 (ZMod.val_lt j)) Real.two_pi_pos
  intro c
  rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_pi_pos]) h2] at c
  exact h1.ne' c

namespace IsLinearFlow

variable {y w : ℝ → ZMod N → ℂ}

theorem hasDerivWithinAt (hs : IsLinearFlow a b y w) {t : ℝ} (ht : 0 ≤ t) (n : ZMod N) :
    HasDerivWithinAt (fun s => y s n) (w t n) (Ici 0) t
      ∧ HasDerivWithinAt (fun s => w s n) (a * (b * (y t (n + 1) - y t n) - w t n)) (Ici 0) t := by
  have h1 : HasDerivWithinAt y (w t) (Ici 0) t :=
    (ContinuousLinearMap.fst ℝ (ZMod N → ℂ) (ZMod N → ℂ)).hasFDerivAt.comp_hasDerivWithinAt t
      (hs t ht)
  have h2 : HasDerivWithinAt w (ovLinear (a : ℂ) b (y t, w t)).2 (Ici 0) t :=
    (ContinuousLinearMap.snd ℝ (ZMod N → ℂ) (ZMod N → ℂ)).hasFDerivAt.comp_hasDerivWithinAt t
      (hs t ht)
  exact ⟨hasDerivWithinAt_pi.1 h1 n, hasDerivWithinAt_pi.1 h2 n⟩

/-- The discrete Fourier transforms of a solution. -/
private theorem hasDerivWithinAt_dft (hs : IsLinearFlow a b y w) (j : ZMod N) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => 𝓕 (y s) j) (𝓕 (w t) j) (Ici 0) t
      ∧ HasDerivWithinAt (fun s => 𝓕 (w s) j)
        (-a * 𝓕 (w t) j - -(a * b * (stdAddChar j - 1)) * 𝓕 (y t) j) (Ici 0) t := by
  have shift : ∑ n, stdAddChar (-(n * j)) * y t (n + 1) = stdAddChar j * 𝓕 (y t) j := by
    rw [dft_apply, mul_sum, ← Equiv.sum_comp (Equiv.subRight (1 : ZMod N))]
    refine sum_congr rfl fun n _ => ?_
    rw [Equiv.subRight_apply, sub_add_cancel, smul_eq_mul, ← mul_assoc,
      ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [dft_apply, smul_eq_mul]
  constructor
  · exact HasDerivWithinAt.fun_sum fun n _ => ((hs.hasDerivWithinAt ht n).1).const_mul _
  · refine (HasDerivWithinAt.fun_sum fun n _ =>
      ((hs.hasDerivWithinAt ht n).2).const_mul (stdAddChar (-(n * j)))).congr_deriv ?_
    have e : ∀ n, stdAddChar (-(n * j)) * (a * (b * (y t (n + 1) - y t n) - w t n))
        = a * b * (stdAddChar (-(n * j)) * y t (n + 1))
          - a * b * (stdAddChar (-(n * j)) * y t n) - a * (stdAddChar (-(n * j)) * w t n) :=
      fun n => by ring
    simp only [e, sum_sub_distrib, ← mul_sum, shift, dft_apply, smul_eq_mul]
    ring

/-- **Uniform flow is linearly stable** if `a > b (1 + cos k)` for all `k = 2πj/N ≠ 0`: for every
solution all deviations from the mean, of positions and velocities, tend to zero. -/
theorem tendsto_sub_average (hs : IsLinearFlow a b y w) (ha : 0 < a) (hb : 0 < b)
    (hstab : ∀ j : ZMod N, j ≠ 0 → b * (1 + Real.cos (2 * π * j.val / N)) < a) (n : ZMod N) :
    Tendsto (fun t => y t n - (N : ℂ)⁻¹ * ∑ m, y t m) atTop (𝓝 0)
      ∧ Tendsto (fun t => w t n - (N : ℂ)⁻¹ * ∑ m, w t m) atTop (𝓝 0) := by
  have mode : ∀ j : ZMod N, j ≠ 0 → Tendsto (fun t => 𝓕 (y t) j) atTop (𝓝 0)
      ∧ Tendsto (fun t => 𝓕 (w t) j) atTop (𝓝 0) := fun j hj => by
    refine tendsto_zero_of_damped (a := a) (c := -(a * b * (stdAddChar j - 1)))
      (fun z hz => ?_) (fun t ht => (hs.hasDerivWithinAt_dft j ht).1)
      fun t ht => (hs.hasDerivWithinAt_dft j ht).2
    rw [← sub_eq_add_neg, stdAddChar_eq_exp] at hz
    exact (forall_root_re_neg_iff_cos ha hb (cos_ne_one hj)).2 (hstab j hj) z hz
  have inv : ∀ f : ZMod N → ℂ, f n - (N : ℂ)⁻¹ * ∑ m, f m
      = (N : ℂ)⁻¹ * ∑ j ∈ univ.erase 0, stdAddChar (j * n) * 𝓕 f j := fun f => by
    have h := congrFun (dft.symm_apply_apply f) n
    rw [invDFT_apply, smul_eq_mul, ← add_sum_erase univ _ (mem_univ 0)] at h
    simp only [zero_mul, AddChar.map_zero_eq_one, dft_apply_zero, smul_eq_mul] at h
    linear_combination -h
  have lim : ∀ f : ℝ → ZMod N → ℂ,
      (∀ j : ZMod N, j ≠ 0 → Tendsto (fun t => 𝓕 (f t) j) atTop (𝓝 0)) →
      Tendsto (fun t => f t n - (N : ℂ)⁻¹ * ∑ m, f t m) atTop (𝓝 0) := fun f hf => by
    have h := (tendsto_finsetSum (univ.erase (0 : ZMod N)) fun j hj =>
      (hf j (ne_of_mem_erase hj)).const_mul (stdAddChar (j * n))).const_mul (N : ℂ)⁻¹
    simp only [mul_zero, sum_const_zero] at h
    exact h.congr fun t => (inv (f t)).symm
  exact ⟨lim y fun j hj => (mode j hj).1, lim w fun j hj => (mode j hj).2⟩

end IsLinearFlow

/-- **Uniform flow is linearly unstable** if `a ≤ b (1 + cos k)` for some `k = 2πj/N ≠ 0`: there
is a solution with vanishing mean that does not tend to zero. -/
theorem exists_isLinearFlow_not_tendsto (ha : 0 < a) (hb : 0 < b) {j : ZMod N} (hj : j ≠ 0)
    (hunst : a ≤ b * (1 + Real.cos (2 * π * j.val / N))) :
    ∃ y w : ℝ → ZMod N → ℂ, IsLinearFlow a b y w ∧ (∀ t, ∑ n, y t n = 0)
      ∧ ∀ n, ¬ Tendsto (fun t => y t n) atTop (𝓝 0) := by
  have h := (forall_root_re_neg_iff_cos ha hb (cos_ne_one hj)).not.2 hunst.not_gt
  simp only [not_forall, not_lt, exists_prop] at h
  obtain ⟨z, hz, hre⟩ := h
  rw [← stdAddChar_eq_exp] at hz
  refine ⟨_, _, isLinearFlow_mode j hz, fun t => ?_, fun n c => ?_⟩
  · have hψ : AddChar.mulShift (stdAddChar (N := N)) j ≠ 1 := isPrimitive_stdAddChar N hj
    have h0 := AddChar.sum_eq_zero_of_ne_one hψ
    simp only [AddChar.mulShift_apply] at h0
    rw [← sum_mul, h0, zero_mul]
  · have h1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ ‖stdAddChar (j * n) * Complex.exp (z * t)‖ := fun t ht => by
      rw [norm_mul, stdAddChar_apply, Circle.norm_coe, one_mul, Complex.norm_exp]
      refine Real.one_le_exp ?_
      simpa [Complex.mul_re] using mul_nonneg hre ht
    have := ge_of_tendsto c.norm ((eventually_ge_atTop 0).mono h1)
    rw [norm_zero] at this
    exact zero_lt_one.not_ge this

/-- **Uniform flow is stable on all rings exactly if `V'(h) ≤ a/2`.** -/
theorem forall_stable_iff (hb : 0 < b) :
    (∀ (M : ℕ) [NeZero M] (j : ZMod M), j ≠ 0 → b * (1 + Real.cos (2 * π * j.val / M)) < a)
      ↔ b ≤ a / 2 := by
  have hcos : Tendsto (fun M : ℕ => b * (1 + Real.cos (2 * π / M))) atTop (𝓝 (b * 2)) := by
    have h := (Real.continuous_cos.tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat (2 * π))
    rw [Real.cos_zero] at h
    rw [show b * 2 = b * (1 + 1) by ring]
    simpa only [Function.comp_def] using (h.const_add 1).const_mul b
  constructor
  · intro H
    by_contra hc
    have hlt : a < b * 2 := by linarith
    obtain ⟨M, hM, hM2⟩ := ((hcos.eventually_const_lt hlt).and (eventually_ge_atTop 2)).exists
    have : NeZero M := ⟨by omega⟩
    have : Fact (1 < M) := ⟨by omega⟩
    have h := H M 1 one_ne_zero
    rw [ZMod.val_one, Nat.cast_one, mul_one] at h
    exact lt_asymm h hM
  · intro hab M _ j hj
    have h1 : Real.cos (2 * π * j.val / M) < 1 :=
      lt_of_le_of_ne (Real.cos_le_one _) (cos_ne_one hj)
    have := mul_lt_mul_of_pos_left (add_lt_add_right h1 1) hb
    linarith

/-- **Above the threshold every large enough ring is unstable**, against the longest wave. -/
theorem eventually_unstable (hab : a < 2 * b) :
    ∀ᶠ M : ℕ in atTop, a < b * (1 + Real.cos (2 * π / M)) := by
  have h := (Real.continuous_cos.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat (2 * π))
  rw [Real.cos_zero] at h
  have h' : Tendsto (fun M : ℕ => b * (1 + Real.cos (2 * π / M))) atTop (𝓝 (b * (1 + 1))) := by
    simpa only [Function.comp_def] using (h.const_add 1).const_mul b
  exact h'.eventually_const_lt (by linarith)

/-- **The longest waves become unstable first**: if any mode of the ring is unstable, the one with
`k = 2π/N` is. -/
theorem longest_wave_unstable (hb : 0 < b) {j : ZMod N} (hj : j ≠ 0)
    (hunst : a ≤ b * (1 + Real.cos (2 * π * j.val / N))) :
    a ≤ b * (1 + Real.cos (2 * π / N)) := by
  refine hunst.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) hb.le)
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hj0 : 1 ≤ j.val := Nat.pos_of_ne_zero fun c => hj ((ZMod.val_eq_zero j).1 c)
  have hjN : j.val + 1 ≤ N := ZMod.val_lt j
  set θ := 2 * π / N with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have e : 2 * π * j.val / N = j.val * θ := by
    rw [hθ]
    ring
  have h1 : (1 : ℝ) ≤ j.val := by exact_mod_cast hj0
  have h2 : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast hjN
  have hN2 : θ * N = 2 * π := by
    rw [hθ, div_mul_cancel₀ _ hN.ne']
  have hlow : θ ≤ j.val * θ := le_mul_of_one_le_left hθ0 h1
  have hhigh : j.val * θ ≤ 2 * π - θ := by
    have := mul_le_mul_of_nonneg_right h2 hθ0
    rw [add_mul, one_mul, mul_comm (N : ℝ), hN2] at this
    linarith
  rw [e]
  rcases le_total (j.val * θ) π with h3 | h3
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0 h3 hlow
  · rw [← Real.cos_two_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith) (by linarith)

end PhysicsMath.StatisticalMechanics.Traffic
