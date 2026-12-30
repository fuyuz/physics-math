module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.PerturbedOscillator

/-!
# The approximation of Liouville and Green, with bounds of the error

For a positive function `p` on `[a, b]` with two derivatives, the solutions of
`ψ'' = ∓(p/ħ)² ψ` are compared with `p^{-1/2} e^{±iS/ħ}` and `p^{-1/2} e^{±S/ħ}`, where
`S = ∫ p`. The error is controlled by `∫ p^{-1/2} |(p^{-1/2})''|` (Olver). Pure analysis; no
physical assumption is used.

The variable is changed to `S` and the unknown to `u = √p ψ`, which gives
`d²u/dS² ± u/ħ² = -p^{-3/2} (p^{-1/2})'' u`.

## Main definitions
- `SmoothPositive a b`: a continuous function that is positive on `[a, b]` with two derivatives
  there
- `SmoothPositive.sqrt`, `SmoothPositive.reflect`
- `SmoothPositive.action`, `SmoothPositive.control`
- `SmoothPositive.scaled ψ`: `√p ψ`; `SmoothPositive.scaledDeriv ψ φ`: its derivative with
  respect to `S`

## Main results
- `SmoothPositive.norm_sub_wave_le`: the oscillating case
- `SmoothPositive.norm_sub_exponential_le`: the exponential case

## References
- H. Jeffreys, *On Certain Approximate Solutions of Linear Differential Equations of the Second
  Order*, Proc. Lond. Math. Soc. **s2-23**, 428 (1925)
- F. W. J. Olver, *Error bounds for the Liouville–Green (or WKB) approximation*, Proc. Camb. Phil.
  Soc. **57**, 790 (1961)
-/

@[expose] public section

open Set Real MeasureTheory

namespace PhysicsMath.Mathematics

/-- A continuous function `p` that is positive on `[a, b]` and has two derivatives there, the
second one continuous. -/
structure SmoothPositive (a b : ℝ) where
  /-- The function. -/
  p : ℝ → ℝ
  /-- Its first derivative. -/
  dp : ℝ → ℝ
  /-- Its second derivative. -/
  ddp : ℝ → ℝ
  /-- The function is continuous, also outside the interval. -/
  continuous_p : Continuous p
  /-- `dp` is the derivative of `p` on the interval. -/
  hasDerivAt_p : ∀ x ∈ Icc a b, HasDerivAt p (dp x) x
  /-- `ddp` is the derivative of `dp` on the interval. -/
  hasDerivAt_dp : ∀ x ∈ Icc a b, HasDerivAt dp (ddp x) x
  /-- The second derivative is continuous on the interval. -/
  continuousOn_ddp : ContinuousOn ddp (Icc a b)
  /-- The function is positive on the interval. -/
  pos : ∀ x ∈ Icc a b, 0 < p x

namespace SmoothPositive

/-- The constant function `1`: an example. -/
def one (a b : ℝ) : SmoothPositive a b where
  p _ := 1
  dp _ := 0
  ddp _ := 0
  continuous_p := continuous_const
  hasDerivAt_p x _ := hasDerivAt_const x 1
  hasDerivAt_dp x _ := hasDerivAt_const x 0
  continuousOn_ddp := continuousOn_const
  pos _ _ := one_pos

/-- The square root of a positive function with two derivatives. -/
noncomputable def sqrt {a b : ℝ} (f df ddf : ℝ → ℝ) (hf : Continuous f)
    (h1 : ∀ x ∈ Icc a b, HasDerivAt f (df x) x) (h2 : ∀ x ∈ Icc a b, HasDerivAt df (ddf x) x)
    (h3 : ContinuousOn ddf (Icc a b)) (h0 : ∀ x ∈ Icc a b, 0 < f x) : SmoothPositive a b where
  p x := √(f x)
  dp x := df x / (2 * √(f x))
  ddp x := ddf x / (2 * √(f x)) - df x ^ 2 / (4 * f x * √(f x))
  continuous_p := hf.sqrt
  hasDerivAt_p x hx := (h1 x hx).sqrt (h0 x hx).ne'
  hasDerivAt_dp x hx := by
    have h := h0 x hx
    have hs : Real.sqrt (f x) ≠ 0 := (sqrt_pos.2 h).ne'
    have hq : Real.sqrt (f x) ^ 2 = f x := sq_sqrt h.le
    refine ((h2 x hx).div (((h1 x hx).sqrt h.ne').const_mul 2)
      (mul_ne_zero two_ne_zero hs)).congr_deriv ?_
    field_simp
    rw [hq]
    ring
  continuousOn_ddp := by
    have hfc : ContinuousOn f (Icc a b) := hf.continuousOn
    have hdf : ContinuousOn df (Icc a b) := fun x hx =>
      (h2 x hx).continuousAt.continuousWithinAt
    have hs : ∀ x ∈ Icc a b, Real.sqrt (f x) ≠ 0 := fun x hx => (sqrt_pos.2 (h0 x hx)).ne'
    refine (h3.div (continuousOn_const.mul hfc.sqrt) fun x hx =>
      mul_ne_zero two_ne_zero (hs x hx)).sub ((hdf.pow 2).div
      ((continuousOn_const.mul hfc).mul hfc.sqrt) fun x hx =>
      mul_ne_zero (mul_ne_zero four_ne_zero (h0 x hx).ne') (hs x hx))
  pos x hx := sqrt_pos.2 (h0 x hx)

variable {a b : ℝ} (P : SmoothPositive a b)

/-- The amplitude `p^{-1/2}`. -/
noncomputable def amp (x : ℝ) : ℝ := (√(P.p x))⁻¹

/-- The derivative of the amplitude. -/
noncomputable def damp (x : ℝ) : ℝ := -(P.dp x) / (2 * P.p x * √(P.p x))

/-- The second derivative of the amplitude. -/
noncomputable def ddamp (x : ℝ) : ℝ :=
  3 * P.dp x ^ 2 / (4 * P.p x ^ 2 * √(P.p x)) - P.ddp x / (2 * P.p x * √(P.p x))

/-- The action `S(x) = ∫_a^x p`. -/
noncomputable def action (x : ℝ) : ℝ := ∫ t in a..x, P.p t

/-- The **error control** `∫_a^x p^{-1/2} |(p^{-1/2})''|`. -/
noncomputable def control (x : ℝ) : ℝ := ∫ t in a..x, |P.amp t * P.ddamp t|

theorem amp_pos {x : ℝ} (hx : x ∈ Icc a b) : 0 < P.amp x :=
  inv_pos.2 (sqrt_pos.2 (P.pos x hx))

theorem amp_sq_mul {x : ℝ} (hx : x ∈ Icc a b) : P.amp x ^ 2 * P.p x = 1 := by
  have := P.pos x hx
  rw [amp, inv_pow, sq_sqrt this.le, inv_mul_cancel₀ this.ne']

theorem hasDerivAt_amp {x : ℝ} (hx : x ∈ Icc a b) : HasDerivAt P.amp (P.damp x) x := by
  have h := P.pos x hx
  have hs : √(P.p x) ≠ 0 := (sqrt_pos.2 h).ne'
  refine (((P.hasDerivAt_p x hx).sqrt h.ne').inv hs).congr_deriv ?_
  rw [damp, sq_sqrt h.le]
  field_simp

theorem hasDerivAt_damp {x : ℝ} (hx : x ∈ Icc a b) : HasDerivAt P.damp (P.ddamp x) x := by
  have h := P.pos x hx
  have hs : √(P.p x) ≠ 0 := (sqrt_pos.2 h).ne'
  have hq : √(P.p x) ^ 2 = P.p x := sq_sqrt h.le
  have hd : 2 * P.p x * √(P.p x) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero h.ne') hs
  refine (((P.hasDerivAt_dp x hx).fun_neg).div (((P.hasDerivAt_p x hx).const_mul 2).mul
    ((P.hasDerivAt_p x hx).sqrt h.ne')) hd).congr_deriv ?_
  rw [ddamp]
  simp only [Pi.mul_apply]
  field_simp
  rw [hq]
  ring

theorem continuousOn_amp_mul_ddamp : ContinuousOn (fun x => P.amp x * P.ddamp x) (Icc a b) := by
  have hp : ContinuousOn P.p (Icc a b) := P.continuous_p.continuousOn
  have hdp : ContinuousOn P.dp (Icc a b) := fun x hx =>
    (P.hasDerivAt_dp x hx).continuousAt.continuousWithinAt
  have hs : ContinuousOn (fun x => √(P.p x)) (Icc a b) := hp.sqrt
  have h0 : ∀ x ∈ Icc a b, √(P.p x) ≠ 0 := fun x hx => (sqrt_pos.2 (P.pos x hx)).ne'
  refine (hs.inv₀ h0).mul (ContinuousOn.sub ?_ ?_)
  · exact (continuousOn_const.mul (hdp.pow 2)).div ((continuousOn_const.mul (hp.pow 2)).mul hs)
      fun x hx => mul_ne_zero (mul_ne_zero four_ne_zero (pow_ne_zero 2 (P.pos x hx).ne')) (h0 x hx)
  · exact P.continuousOn_ddp.div ((continuousOn_const.mul hp).mul hs)
      fun x hx => mul_ne_zero (mul_ne_zero two_ne_zero (P.pos x hx).ne') (h0 x hx)

theorem hasDerivAt_action (x : ℝ) : HasDerivAt P.action (P.p x) x :=
  (P.continuous_p.integral_hasStrictDerivAt a x).hasDerivAt

theorem action_left : P.action a = 0 := intervalIntegral.integral_same

theorem action_mono {t x : ℝ} (ht : t ∈ Icc a b) (hx : x ∈ Icc a b) (htx : t ≤ x) :
    P.action t ≤ P.action x := by
  have h := intervalIntegral.integral_interval_sub_left
    (P.continuous_p.intervalIntegrable (μ := volume) a x)
    (P.continuous_p.intervalIntegrable a t)
  have h0 : 0 ≤ ∫ u in t..x, P.p u :=
    intervalIntegral.integral_nonneg htx fun u hu =>
      (P.pos u ⟨ht.1.trans hu.1, hu.2.trans hx.2⟩).le
  rw [← h] at h0
  exact sub_nonneg.1 h0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `u = √p ψ`. -/
noncomputable def scaled (ψ : ℝ → E) (x : ℝ) : E := √(P.p x) • ψ x

/-- `du/dS` for `u = √p ψ` and `ψ' = φ`. -/
noncomputable def scaledDeriv (ψ φ : ℝ → E) (x : ℝ) : E := P.amp x • φ x - P.damp x • ψ x

theorem scaled_eq_inv_amp (ψ : ℝ → E) (x : ℝ) : P.scaled ψ x = (P.amp x)⁻¹ • ψ x := by
  rw [scaled, amp, inv_inv]

variable {ψ φ : ℝ → E}

theorem hasDerivAt_scaled {x : ℝ} (hx : x ∈ Icc a b) (hψ : HasDerivAt ψ (φ x) x) :
    HasDerivAt (P.scaled ψ) (P.p x • P.scaledDeriv ψ φ x) x := by
  have h := P.pos x hx
  have hs : √(P.p x) ≠ 0 := (sqrt_pos.2 h).ne'
  have hq : √(P.p x) ^ 2 = P.p x := sq_sqrt h.le
  refine (((P.hasDerivAt_p x hx).sqrt h.ne').smul hψ).congr_deriv ?_
  have e1 : √(P.p x) = P.p x * P.amp x := by
    rw [amp]
    field_simp
    rw [hq]
  have e2 : P.dp x / (2 * √(P.p x)) = -(P.p x * P.damp x) := by
    rw [damp]
    field_simp
  rw [e2, e1, scaledDeriv]
  module

/-- The derivative of `du/dS` for a solution of `ψ'' = σ (p/ħ)² ψ`. -/
theorem hasDerivAt_scaledDeriv {x σ ħ : ℝ} (hx : x ∈ Icc a b) (hψ : HasDerivAt ψ (φ x) x)
    (hφ : HasDerivAt φ ((σ * (P.p x / ħ) ^ 2) • ψ x) x) :
    HasDerivAt (P.scaledDeriv ψ φ)
      ((σ * P.p x / ħ ^ 2) • P.scaled ψ x
        - (P.amp x * P.ddamp x) • P.scaled ψ x) x := by
  refine (((P.hasDerivAt_amp hx).smul hφ).sub
    ((P.hasDerivAt_damp hx).smul hψ)).congr_deriv ?_
  have hw := P.amp_sq_mul hx
  have key : P.amp x * (σ * (P.p x / ħ) ^ 2) = σ * P.p x / ħ ^ 2 * (P.amp x)⁻¹ := by
    have e : (P.amp x)⁻¹ = P.amp x * P.p x :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← pow_two, hw])
    rw [e]
    ring
  have key2 : P.amp x * P.ddamp x * (P.amp x)⁻¹ = P.ddamp x := by
    have h0 := (P.amp_pos hx).ne'
    field_simp
  rw [P.scaled_eq_inv_amp, smul_smul, smul_smul, smul_smul, key, key2]
  module

/-- **The oscillating case**: a solution of `ψ'' = -(p/ħ)² ψ` compared with the wave
`p^{-1/2} (cos (S/ħ) c + sin (S/ħ) s)`. Here `K` bounds the wave and `δ` is the difference of
the initial values. -/
theorem norm_sub_wave_le [CompleteSpace E] {ħ K : ℝ} (hħ : 0 < ħ)
    (hψ : ∀ x ∈ Icc a b, HasDerivAt ψ (φ x) x)
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (-(P.p x / ħ) ^ 2 • ψ x) x) (c s : E)
    (hK : ∀ θ : ℝ, ‖cos θ • c + sin θ • s‖ ≤ K) :
    ∀ x ∈ Icc a b,
      ‖P.scaled ψ x - (cos (P.action x / ħ) • c + sin (P.action x / ħ) • s)‖
          ≤ (K + (‖P.scaled ψ a - c‖ + ‖ħ • P.scaledDeriv ψ φ a - s‖))
              * exp (ħ * P.control x) - K ∧
        ‖ħ • P.scaledDeriv ψ φ x - (-sin (P.action x / ħ) • c + cos (P.action x / ħ) • s)‖
          ≤ (K + (‖P.scaled ψ a - c‖ + ‖ħ • P.scaledDeriv ψ φ a - s‖))
              * exp (ħ * P.control x) - K := by
  intro x hx
  set θ := fun t => P.action t / ħ with hθ
  set z := fun t => P.scaled ψ t - (cos (θ t) • c + sin (θ t) • s) with hz
  set y := fun t => ħ • P.scaledDeriv ψ φ t - (-sin (θ t) • c + cos (θ t) • s) with hy
  set f := fun t => -(ħ * (P.amp t * P.ddamp t)) • P.scaled ψ t with hf
  have dθ : ∀ t, HasDerivAt θ (P.p t / ħ) t := fun t => (P.hasDerivAt_action t).div_const ħ
  have dz : ∀ t ∈ Icc a b, HasDerivAt z ((P.p t / ħ) • y t) t := fun t ht => by
    refine ((P.hasDerivAt_scaled ht (hψ t ht)).sub
      (((dθ t).cos.smul_const c).add ((dθ t).sin.smul_const s))).congr_deriv ?_
    have e : P.p t / ħ * ħ = P.p t := div_mul_cancel₀ _ hħ.ne'
    simp only [hy]
    rw [smul_sub, smul_smul, e]
    module
  have dy : ∀ t ∈ Icc a b, HasDerivAt y (-(P.p t / ħ) • z t + f t) t := fun t ht => by
    have h := P.hasDerivAt_scaledDeriv (σ := -1) ht (hψ t ht)
      (by simpa only [neg_one_mul] using hφ t ht)
    refine ((h.const_smul ħ).sub
      (((dθ t).sin.fun_neg.smul_const c).add ((dθ t).cos.smul_const s))).congr_deriv ?_
    have e : ħ * (-1 * P.p t / ħ ^ 2) = -(P.p t / ħ) := by
      field_simp
    simp only [hz, hf]
    rw [smul_sub, smul_smul, smul_smul, e]
    module
  have hu : ContinuousOn (P.scaled ψ) (Icc a b) := fun t ht =>
    (P.hasDerivAt_scaled ht (hψ t ht)).continuousAt.continuousWithinAt
  have hμ := P.continuousOn_amp_mul_ddamp
  have main := norm_le_of_perturbed_oscillator (c := K) (θ := θ) (θ' := fun t => P.p t / ħ)
    (μ := fun t => ħ * |P.amp t * P.ddamp t|) (z := z) (y := y) (f := f) (a := a) (b := b)
    (fun t _ => dθ t) dz dy ((continuousOn_const.mul hμ).fun_neg.smul hu)
    (continuousOn_const.mul hμ.abs) (fun _ _ => mul_nonneg hħ.le (abs_nonneg _))
    (fun t _ => by
      simp only [hf]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hħ]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hħ.le (abs_nonneg _))
      have e : P.scaled ψ t = (cos (θ t) • c + sin (θ t) • s) + z t := by
        simp only [hz]
        abel
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add (hK _) le_rfl)) x hx
  have e0 : θ a = 0 := by simp only [hθ, P.action_left, zero_div]
  have za : z a = P.scaled ψ a - c := by simp [hz, e0]
  have ya : y a = ħ • P.scaledDeriv ψ φ a - s := by simp [hy, e0]
  rw [za, ya, intervalIntegral.integral_const_mul] at main
  exact main

/-- **The estimate for the two amplitudes**: if `A' = -g` and `B' = e^{2θ} g` with
`‖g‖ = μ ‖A + e^{-2θ} B‖` and `θ` increasing from `0`, then `A ± e^{-2θ} B` stays close to
`α ± e^{-2θ} β`, the value without the source. -/
private theorem norm_amplitudes_sub_le [CompleteSpace E] {θ μ : ℝ → ℝ} {A B g : ℝ → E}
    {α β : E} (hθc : Continuous θ) (hθm : MonotoneOn θ (Icc a b)) (e0 : θ a = 0)
    (hμc : ContinuousOn μ (Icc a b)) (hμ0 : ∀ t, 0 ≤ μ t)
    (dA : ∀ t ∈ Icc a b, HasDerivAt A (-g t) t)
    (dB : ∀ t ∈ Icc a b, HasDerivAt B (exp (2 * θ t) • g t) t)
    (hgc : ContinuousOn g (Icc a b))
    (hgn : ∀ t, ‖g t‖ = μ t * ‖A t + exp (-(2 * θ t)) • B t‖)
    (Aa : A a = α) (Ba : B a = β) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖(A x + exp (-(2 * θ x)) • B x) - (α + exp (-(2 * θ x)) • β)‖
        ≤ (‖α‖ + ‖β‖) * (exp (∫ t in a..x, μ t) - 1) ∧
      ‖(A x - exp (-(2 * θ x)) • B x) - (α - exp (-(2 * θ x)) • β)‖
        ≤ 2 * ((‖α‖ + ‖β‖) * (exp (∫ t in a..x, μ t) - 1)) := by
  have hab : a ≤ b := hx.1.trans hx.2
  set U := fun t => A t + exp (-(2 * θ t)) • B t with hU
  have hUc : ContinuousOn U (Icc a b) := fun t ht =>
    ((dA t ht).continuousAt.add (((hθc.const_mul 2).neg.rexp).continuousAt.smul
      (dB t ht).continuousAt)).continuousWithinAt
  have hgU : ∀ t, ‖g t‖ = μ t * ‖U t‖ := hgn
  set z := fun t => U t - (α + exp (-(2 * θ t)) • β) with hz
  -- the integral equations
  have eqs : ∀ u ∈ Icc a b, ∀ σ : ℝ,
      (A u + σ • exp (-(2 * θ u)) • B u) - (α + σ • exp (-(2 * θ u)) • β)
        = ∫ t in a..u, (σ * exp (-(2 * (θ u - θ t))) - 1) • g t := by
    intro u hu σ
    have hsub : uIcc a u ⊆ Icc a b := by
      rw [uIcc_of_le hu.1]
      exact Icc_subset_Icc_right hu.2
    have i1 : IntervalIntegrable (fun t => -g t) volume a u :=
      (hgc.mono hsub).neg.intervalIntegrable
    have i2 : IntervalIntegrable (fun t => exp (2 * θ t) • g t) volume a u :=
      ((continuous_const.mul hθc).rexp.continuousOn.smul (hgc.mono hsub)).intervalIntegrable
    have eA := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => dA t (hsub ht)) i1
    have eB := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => dB t (hsub ht)) i2
    have e : (A u + σ • exp (-(2 * θ u)) • B u) - (α + σ • exp (-(2 * θ u)) • β)
        = (A u - A a) + (σ * exp (-(2 * θ u))) • (B u - B a) := by
      rw [Aa, Ba]
      module
    rw [e, ← eA, ← eB, ← intervalIntegral.integral_smul,
      ← intervalIntegral.integral_add i1 (i2.fun_smul _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have ee : σ * exp (-(2 * θ u)) * exp (2 * θ t) = σ * exp (-(2 * (θ u - θ t))) := by
      rw [mul_assoc, ← exp_add]
      ring_nf
    rw [smul_smul, ee]
    module
  have mono : ∀ u ∈ Icc a b, ∀ t ∈ Icc a u, exp (-(2 * (θ u - θ t))) ≤ 1 := by
    intro u hu t ht
    have : θ t ≤ θ u := hθm ⟨ht.1, ht.2.trans hu.2⟩ hu ht.2
    exact exp_le_one_iff.2 (by linarith)
  have bound : ∀ u ∈ Icc a b, ∀ σ : ℝ, ∀ k : ℝ,
      (∀ t ∈ Icc a u, |σ * exp (-(2 * (θ u - θ t))) - 1| ≤ k) →
      ‖∫ t in a..u, (σ * exp (-(2 * (θ u - θ t))) - 1) • g t‖
        ≤ k * ∫ t in a..u, μ t * ((‖α‖ + ‖β‖) + ‖z t‖) := by
    intro u hu σ k hk
    have hsub : Icc a u ⊆ Icc a b := Icc_subset_Icc_right hu.2
    have hzc : ContinuousOn z (Icc a b) :=
      hUc.sub (continuousOn_const.add
        ((continuous_const.mul hθc).fun_neg.rexp.continuousOn.smul continuousOn_const))
    have hF : ContinuousOn (fun t => μ t * ((‖α‖ + ‖β‖) + ‖z t‖)) (Icc a u) :=
      (hμc.mul (continuousOn_const.add hzc.norm)).mono hsub
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hu.1
      (Filter.Eventually.of_forall fun t ht => ?_)
      ((hF.intervalIntegrable_of_Icc hu.1).const_mul k)
    have ht' : t ∈ Icc a u := Ioc_subset_Icc_self ht
    have hk0 : 0 ≤ k := (abs_nonneg _).trans (hk t ht')
    rw [norm_smul, Real.norm_eq_abs, hgU]
    refine mul_le_mul (hk t ht') (mul_le_mul_of_nonneg_left ?_ (hμ0 t))
      (mul_nonneg (hμ0 t) (norm_nonneg _)) hk0
    have hθ0 : 0 ≤ θ t := e0 ▸ hθm ⟨le_rfl, hab⟩ (hsub ht') ht'.1
    have e : U t = (α + exp (-(2 * θ t)) • β) + z t := by
      simp only [hz]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add le_rfl ?_)) le_rfl)
    rw [norm_smul, Real.norm_eq_abs, abs_exp]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 (by linarith))
  have int_le : ∀ u ∈ Icc a b,
      ∫ t in a..u, μ t * ((‖α‖ + ‖β‖) + ‖z t‖)
        ≤ (‖α‖ + ‖β‖) * (exp (∫ t in a..u, μ t) - 1) := by
    have hzc : ContinuousOn z (Icc a b) :=
      hUc.sub (continuousOn_const.add
        ((continuous_const.mul hθc).fun_neg.rexp.continuousOn.smul continuousOn_const))
    have h : ∀ u ∈ Icc a b, ‖z u‖ ≤ 0 + ∫ t in a..u, μ t * ((‖α‖ + ‖β‖) + ‖z t‖) := by
      intro u hu
      have e : z u = ∫ t in a..u, (1 * exp (-(2 * (θ u - θ t))) - 1) • g t := by
        rw [← eqs u hu 1]
        simp only [hz, hU, one_smul]
      rw [e, zero_add]
      refine (bound u hu 1 1 fun t ht => ?_).trans_eq (one_mul _)
      rw [one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (mono u hu t ht))]
      exact sub_le_self _ (exp_nonneg _)
    intro u hu
    have := integral_mul_add_le_exp (c := ‖α‖ + ‖β‖) (δ := 0) hμc hzc.norm
      (fun t _ => hμ0 t) h u hu
    rwa [add_zero] at this
  constructor
  · have e : A x + exp (-(2 * θ x)) • B x - (α + exp (-(2 * θ x)) • β)
        = ∫ t in a..x, (1 * exp (-(2 * (θ x - θ t))) - 1) • g t := by
      rw [← eqs x hx 1]
      simp only [one_smul]
    rw [e]
    refine (bound x hx 1 1 fun t ht => ?_).trans ((one_mul _).trans_le (int_le x hx))
    rw [one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (mono x hx t ht))]
    exact sub_le_self _ (exp_nonneg _)
  · have e : A x - exp (-(2 * θ x)) • B x - (α - exp (-(2 * θ x)) • β)
        = ∫ t in a..x, ((-1) * exp (-(2 * (θ x - θ t))) - 1) • g t := by
      rw [← eqs x hx (-1)]
      simp only [neg_one_smul, ← sub_eq_add_neg]
    rw [e]
    refine (bound x hx (-1) 2 fun t ht => ?_).trans
      (mul_le_mul_of_nonneg_left (int_le x hx) zero_le_two)
    have h1 := mono x hx t ht
    have h2 := exp_nonneg (-(2 * (θ x - θ t)))
    rw [abs_le]
    constructor <;> linarith

/-- **The exponential case**: a solution of `ψ'' = (p/ħ)² ψ` compared with
`p^{-1/2} (e^{S/ħ} α + e^{-S/ħ} β)`, where `α` and `β` are read off from the values at `a`. -/
theorem norm_sub_exponential_le [CompleteSpace E] {ħ : ℝ} (hħ : 0 < ħ)
    (hψ : ∀ x ∈ Icc a b, HasDerivAt ψ (φ x) x)
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ ((P.p x / ħ) ^ 2 • ψ x) x) {α β : E}
    (h0 : P.scaled ψ a = α + β) (h1 : ħ • P.scaledDeriv ψ φ a = α - β) :
    ∀ x ∈ Icc a b,
      ‖exp (-(P.action x / ħ)) • P.scaled ψ x - (α + exp (-(2 * (P.action x / ħ))) • β)‖
          ≤ (‖α‖ + ‖β‖) * (exp (ħ / 2 * P.control x) - 1) ∧
        ‖exp (-(P.action x / ħ)) • ħ • P.scaledDeriv ψ φ x
            - (α - exp (-(2 * (P.action x / ħ))) • β)‖
          ≤ 2 * ((‖α‖ + ‖β‖) * (exp (ħ / 2 * P.control x) - 1)) := by
  intro x hx
  have hab : a ≤ b := hx.1.trans hx.2
  set θ := fun t => P.action t / ħ with hθ
  set U := fun t => exp (-θ t) • P.scaled ψ t with hU
  set g := fun t => (ħ / 2 * (P.amp t * P.ddamp t)) • U t with hg
  set A := fun t => (exp (-θ t) / 2) • (P.scaled ψ t + ħ • P.scaledDeriv ψ φ t) with hA
  set B := fun t => (exp (θ t) / 2) • (P.scaled ψ t - ħ • P.scaledDeriv ψ φ t) with hB
  have dθ : ∀ t, HasDerivAt θ (P.p t / ħ) t := fun t => (P.hasDerivAt_action t).div_const ħ
  have du : ∀ t ∈ Icc a b, HasDerivAt (P.scaled ψ) (P.p t • P.scaledDeriv ψ φ t) t :=
    fun t ht => P.hasDerivAt_scaled ht (hψ t ht)
  have dv : ∀ t ∈ Icc a b, HasDerivAt (fun t => ħ • P.scaledDeriv ψ φ t)
      ((P.p t / ħ) • P.scaled ψ t - (ħ * (P.amp t * P.ddamp t)) • P.scaled ψ t) t :=
    fun t ht => by
      have h := P.hasDerivAt_scaledDeriv (σ := 1) ht (hψ t ht)
        (by simpa only [one_mul] using hφ t ht)
      refine (h.const_smul ħ).congr_deriv ?_
      have e : ħ * (1 * P.p t / ħ ^ 2) = P.p t / ħ := by
        field_simp
      rw [smul_sub, smul_smul, smul_smul, e]
  have eq2 : ∀ t, exp (2 * θ t) * exp (-θ t) = exp (θ t) := fun t => by
    rw [← exp_add]
    congr 1
    ring
  have dA : ∀ t ∈ Icc a b, HasDerivAt A (-g t) t := fun t ht => by
    refine (((dθ t).fun_neg.exp.div_const 2).smul
      ((du t ht).add (dv t ht))).congr_deriv ?_
    have e : P.p t / ħ * ħ = P.p t := div_mul_cancel₀ _ hħ.ne'
    have e' : P.p t • P.scaledDeriv ψ φ t = (P.p t / ħ) • (ħ • P.scaledDeriv ψ φ t) := by
      rw [smul_smul, e]
    rw [e']
    simp only [hg, hU, Pi.add_apply]
    module
  have dB : ∀ t ∈ Icc a b, HasDerivAt B (exp (2 * θ t) • g t) t := fun t ht => by
    refine (((dθ t).exp.div_const 2).smul ((du t ht).sub (dv t ht))).congr_deriv ?_
    have e : P.p t / ħ * ħ = P.p t := div_mul_cancel₀ _ hħ.ne'
    have e' : P.p t • P.scaledDeriv ψ φ t = (P.p t / ħ) • (ħ • P.scaledDeriv ψ φ t) := by
      rw [smul_smul, e]
    have eg : exp (2 * θ t) • g t
        = (ħ / 2 * (P.amp t * P.ddamp t) * exp (θ t)) • P.scaled ψ t := by
      simp only [hg, hU]
      rw [smul_smul, smul_smul, mul_comm (exp (2 * θ t)), mul_assoc, eq2]
    rw [e', eg]
    simp only [Pi.sub_apply]
    module
  have hUc : ContinuousOn U (Icc a b) := fun t ht =>
    ((dθ t).fun_neg.exp.smul (du t ht)).continuousAt.continuousWithinAt
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun t => (dθ t).continuousAt
  have hμ := P.continuousOn_amp_mul_ddamp
  have hgc : ContinuousOn g (Icc a b) := (continuousOn_const.mul hμ).smul hUc
  set μ := fun t => ħ / 2 * |P.amp t * P.ddamp t| with hμd
  have hμc : ContinuousOn μ (Icc a b) := continuousOn_const.mul hμ.abs
  have hμ0 : ∀ t, 0 ≤ μ t := fun t => mul_nonneg (half_pos hħ).le (abs_nonneg _)
  have hgn : ∀ t, ‖g t‖ = μ t * ‖U t‖ := fun t => by
    simp only [hg, hμd]
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hħ)]
  have e0 : θ a = 0 := by simp only [hθ, P.action_left, zero_div]
  have Aa : A a = α := by
    simp only [hA, e0, h0, h1, neg_zero, exp_zero]
    module
  have Ba : B a = β := by
    simp only [hB, e0, h0, h1, exp_zero]
    module
  have UAB : ∀ u, U u = A u + exp (-(2 * θ u)) • B u := fun u => by
    have e : exp (-(2 * θ u)) * exp (θ u) = exp (-θ u) := by
      rw [← exp_add]
      congr 1
      ring
    have e' : exp (-(2 * θ u)) * (exp (θ u) / 2) = exp (-θ u) / 2 := by
      rw [← mul_div_assoc, e]
    simp only [hU, hA, hB]
    rw [smul_smul, e']
    module
  have h := norm_amplitudes_sub_le (A := A) (B := B) (g := g) (μ := μ) hθc
    (fun s hs t ht hst => div_le_div_of_nonneg_right (P.action_mono hs ht hst) hħ.le) e0 hμc hμ0
    dA dB hgc (fun t => by rw [← UAB]; exact hgn t) Aa Ba hx
  have eμ : ∫ t in a..x, μ t = ħ / 2 * P.control x := intervalIntegral.integral_const_mul _ _
  have e1 : exp (-(2 * θ x)) * exp (θ x) = exp (-θ x) := by
    rw [← exp_add]
    congr 1
    ring
  have e2 : exp (-(2 * θ x)) * (exp (θ x) / 2) = exp (-θ x) / 2 := by
    rw [← mul_div_assoc, e1]
  have e3 : A x - exp (-(2 * θ x)) • B x = exp (-θ x) • ħ • P.scaledDeriv ψ φ x := by
    simp only [hA, hB]
    rw [smul_smul (exp (-(2 * θ x))), e2]
    module
  rw [← UAB, e3, eμ] at h
  exact h

/-- The mirror image `x ↦ p (-x)` on `[-b, -a]`. -/
def reflect : SmoothPositive (-b) (-a) where
  p x := P.p (-x)
  dp x := -P.dp (-x)
  ddp x := P.ddp (-x)
  continuous_p := P.continuous_p.comp continuous_neg
  hasDerivAt_p x hx := by
    simpa [Function.comp_def] using
      (P.hasDerivAt_p (-x) ⟨le_neg.1 hx.2, neg_le.1 hx.1⟩).comp x (hasDerivAt_neg x)
  hasDerivAt_dp x hx := by
    simpa [Function.comp_def] using
      ((P.hasDerivAt_dp (-x) ⟨le_neg.1 hx.2, neg_le.1 hx.1⟩).comp x (hasDerivAt_neg x)).fun_neg
  continuousOn_ddp := P.continuousOn_ddp.comp continuous_neg.continuousOn
    fun _ hx => ⟨le_neg.1 hx.2, neg_le.1 hx.1⟩
  pos x hx := P.pos (-x) ⟨le_neg.1 hx.2, neg_le.1 hx.1⟩

theorem reflect_amp (x : ℝ) : P.reflect.amp x = P.amp (-x) := rfl

theorem reflect_damp (x : ℝ) : P.reflect.damp x = -P.damp (-x) := by
  simp only [damp, reflect]
  ring

theorem reflect_action (x : ℝ) : P.reflect.action (-x) = P.action b - P.action x := by
  have h := intervalIntegral.integral_interval_sub_left
    (P.continuous_p.intervalIntegrable (μ := volume) a b)
    (P.continuous_p.intervalIntegrable a x)
  simp only [action, reflect]
  rw [intervalIntegral.integral_comp_neg, neg_neg, neg_neg, h]

theorem reflect_control {x : ℝ} (hx : x ∈ Icc a b) :
    P.reflect.control (-x) = P.control b - P.control x := by
  have hab : a ≤ b := hx.1.trans hx.2
  have i : ∀ u ∈ Icc a b,
      IntervalIntegrable (fun t => |P.amp t * P.ddamp t|) volume a u := fun u hu =>
    (P.continuousOn_amp_mul_ddamp.abs.mono
      (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1
  have h := intervalIntegral.integral_interval_sub_left (i b ⟨hab, le_rfl⟩) (i x hx)
  have e : ∀ t, |P.reflect.amp t * P.reflect.ddamp t| = |P.amp (-t) * P.ddamp (-t)| := fun t => by
    simp only [amp, ddamp, reflect, neg_sq]
  simp only [control, e]
  rw [intervalIntegral.integral_comp_neg (fun t => |P.amp t * P.ddamp t|), neg_neg, neg_neg, h]

end SmoothPositive

end PhysicsMath.Mathematics
