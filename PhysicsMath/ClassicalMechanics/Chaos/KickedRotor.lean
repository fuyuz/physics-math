module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The kicked rotor and the standard map

A rotor turns freely and receives at every time `n` a kick that changes its angular momentum by
`K sin θ`. From one kick to the next the state is mapped by `p' = p + K sin θ`, `θ' = θ + p'`
(Chirikov's standard map). The map preserves the area and is reversible. For `K = 0` the momentum
is conserved; the fixed point `(π, 0)` is elliptic exactly for `0 < K < 4`, the fixed point
`(0, 0)` is hyperbolic for `K > 0`; and for `K = 2π` there is an orbit whose momentum grows
without bound.

## Physical assumptions
The motion is free between kicks and the momentum jumps by `K sin θ` at a kick
(`IsKickedMotion`). This describes the Hamiltonian `p²/2 + K cos θ ∑ₙ δ(t - n)`, which is not
given a meaning here: the jump condition is the model. Units are chosen such that the moment of
inertia and the time between kicks are one.

## Main definitions
- `liftStep`: the map from one kick to the next for the unreduced angle
- `rotorStep`: the same on the cylinder, with the angle modulo `2π`
- `IsKickedMotion`: piecewise solutions
- `standardJacobian`: the derivative of the map

## Main results
- `IsKickedMotion.exists_momentum_step`, `exists_isKickedMotion`: the map describes the motion
- `measurePreserving_rotorStep`: area preservation
- `rotorStep_eq_comp`: a product of two involutions
- `norm_eq_one_of_det_standardJacobian_pi`, `exists_one_lt_det_standardJacobian_zero`:
  elliptic and hyperbolic fixed points
- `iterate_rotorStep_accelerator`: unlimited acceleration for `K = 2π`

## Not covered
Invariant curves, the Kolmogorov–Arnold–Moser theorem, the transition to global chaos, and the
quantum kicked rotor.

## References
- B. V. Chirikov, *A universal instability of many-dimensional oscillator systems*, Phys. Rep.
  **52**, 263 (1979)
-/

@[expose] public section

open MeasureTheory Set Filter Real Matrix
open scoped Topology

namespace PhysicsMath.ClassicalMechanics.Chaos

variable {K : ℝ}

/-- The map from the state just before one kick to the state just before the next, for the angle
`x` not reduced modulo `2π`: `p' = p + K sin x`, `x' = x + p'`. -/
noncomputable def liftStep (K : ℝ) : ℝ × ℝ ≃ ℝ × ℝ where
  toFun z := (z.1 + (z.2 + K * sin z.1), z.2 + K * sin z.1)
  invFun w := (w.1 - w.2, w.2 - K * sin (w.1 - w.2))
  left_inv z := by
    simp only [add_sub_cancel_right]
  right_inv w := by
    simp only [sub_add_cancel]

@[simp]
theorem liftStep_apply (K : ℝ) (z : ℝ × ℝ) :
    liftStep K z = (z.1 + (z.2 + K * sin z.1), z.2 + K * sin z.1) := (rfl)

/-- A motion of the kicked rotor: the angle `θ` is continuous, between two kicks the motion is
free, and at the time `n` the momentum jumps by `K sin (θ n)`. -/
structure IsKickedMotion (K : ℝ) (θ p : ℝ → ℝ) : Prop where
  continuous : Continuous θ
  /-- Between the kicks `θ' = p`. -/
  hasDerivAt_angle : ∀ n : ℤ, ∀ t ∈ Ioo (n : ℝ) (n + 1), HasDerivAt θ (p t) t
  /-- Between the kicks `p' = 0`. -/
  hasDerivAt_momentum : ∀ n : ℤ, ∀ t ∈ Ioo (n : ℝ) (n + 1), HasDerivAt p 0 t
  /-- The kick. -/
  jump : ∀ n : ℤ, ∃ before after, Tendsto p (𝓝[<] (n : ℝ)) (𝓝 before)
    ∧ Tendsto p (𝓝[>] (n : ℝ)) (𝓝 after) ∧ after - before = K * sin (θ n)

/-- **From one kick to the next**: along every motion the angle at the kicks and the momentum
between them follow the map `liftStep`. Here `P n` is the momentum between the times `n - 1` and
`n`. -/
theorem IsKickedMotion.exists_momentum_step {θ p : ℝ → ℝ} (h : IsKickedMotion K θ p) :
    ∃ P : ℤ → ℝ, (∀ n : ℤ, ∀ t ∈ Ioo (n : ℝ) (n + 1), p t = P (n + 1))
      ∧ ∀ n : ℤ, (θ (n + 1 : ℤ), P (n + 1)) = liftStep K (θ n, P n) := by
  set P : ℤ → ℝ := fun n => p ((n - 1 : ℤ) + 1 / 2) with hP
  have hmid : ∀ n : ℤ, ((n : ℝ) + 1 / 2) ∈ Ioo (n : ℝ) (n + 1) := fun n =>
    ⟨by linarith, by linarith⟩
  have hconst : ∀ n : ℤ, ∀ t ∈ Ioo (n : ℝ) (n + 1), p t = P (n + 1) := by
    intro n t ht
    have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (h.hasDerivAt_momentum n s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (h.hasDerivAt_momentum n s hs).deriv) ht (hmid n)
    rw [this, hP]
    dsimp only
    rw [add_sub_cancel_right]
  refine ⟨P, hconst, fun n => ?_⟩
  -- the kick
  have hkick : P (n + 1) = P n + K * sin (θ n) := by
    obtain ⟨a, c, ha, hc, hj⟩ := h.jump n
    have h1 : a = P n := by
      have hev : p =ᶠ[𝓝[<] (n : ℝ)] fun _ => P n := by
        filter_upwards [Ioo_mem_nhdsLT (show (n : ℝ) - 1 < n by linarith)] with t ht
        have := hconst (n - 1) t (by rwa [Int.cast_sub, Int.cast_one, sub_add_cancel])
        rwa [sub_add_cancel] at this
      exact tendsto_nhds_unique ha (tendsto_const_nhds.congr' hev.symm)
    have h2 : c = P (n + 1) := by
      have hev : p =ᶠ[𝓝[>] (n : ℝ)] fun _ => P (n + 1) := by
        filter_upwards [Ioo_mem_nhdsGT (show (n : ℝ) < n + 1 by linarith)] with t ht
        exact hconst n t ht
      exact tendsto_nhds_unique hc (tendsto_const_nhds.congr' hev.symm)
    linarith
  -- the free flight
  have hfree : θ (n + 1 : ℤ) = θ n + P (n + 1) := by
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope θ p (show (n : ℝ) < n + 1 by linarith)
      h.continuous.continuousOn fun t ht => h.hasDerivAt_angle n t ht
    rw [hconst n c hc, add_sub_cancel_left, div_one] at he
    rw [Int.cast_add, Int.cast_one]
    linarith
  rw [liftStep_apply, hfree, hkick]

/-- **The motion exists** for every angle and momentum just before the kick at time `0`, and for
all times. -/
theorem exists_isKickedMotion (K x₀ p₀ : ℝ) :
    ∃ θ p, IsKickedMotion K θ p ∧ θ 0 = x₀ ∧ Tendsto p (𝓝[<] 0) (𝓝 p₀) := by
  set s : ℤ → ℝ × ℝ := fun n => (liftStep K ^ n) (x₀, p₀) with hs
  have hstep : ∀ n, s (n + 1) = liftStep K (s n) := by
    intro n
    simp only [hs]
    rw [add_comm, _root_.zpow_add, zpow_one, Equiv.Perm.mul_apply]
  set θ : ℝ → ℝ := fun t => (s ⌊t⌋).1 + (t - ⌊t⌋) * (s (⌊t⌋ + 1)).2 with hθ
  set p : ℝ → ℝ := fun t => (s (⌊t⌋ + 1)).2 with hp
  have hnext : ∀ n, (s (n + 1)).1 = (s n).1 + (s (n + 1)).2 := by
    intro n
    rw [hstep, liftStep_apply]
  -- on each interval between kicks, including its ends, the angle is affine
  have haff : ∀ n : ℤ, EqOn θ (fun t => (s n).1 + (t - n) * (s (n + 1)).2)
      (Icc (n : ℝ) (n + 1)) := by
    intro n t ht
    rcases ht.2.lt_or_eq with h | h
    · have hf : ⌊t⌋ = n := Int.floor_eq_iff.2 ⟨ht.1, h⟩
      simp only [hθ, hf]
    · have hf : ⌊t⌋ = n + 1 := by rw [h, Int.floor_add_one, Int.floor_intCast]
      simp only [hθ, hf]
      rw [h, hnext n, Int.cast_add, Int.cast_one, sub_self, zero_mul, add_zero,
        add_sub_cancel_left, one_mul]
  have hfloor : ∀ n : ℤ, ∀ t ∈ Ioo (n : ℝ) (n + 1), ⌊t⌋ = n := fun n t ht =>
    Int.floor_eq_iff.2 ⟨ht.1.le, ht.2⟩
  have hleft : ∀ n : ℤ, Tendsto p (𝓝[<] (n : ℝ)) (𝓝 (s n).2) := by
    intro n
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (n : ℝ) - 1 < n by linarith)] with t ht
    have hf : ⌊t⌋ = n - 1 :=
      hfloor (n - 1) t (by rwa [Int.cast_sub, Int.cast_one, sub_add_cancel])
    simp only [hp, hf, sub_add_cancel]
  have h0 : θ 0 = x₀ := by
    have h00 : s 0 = (x₀, p₀) := by simp [hs]
    simp only [hθ, Int.floor_zero, Int.cast_zero, sub_zero, zero_mul, add_zero, h00]
  refine ⟨θ, p, ⟨?_, ?_, ?_, ?_⟩, h0, ?_⟩
  · refine continuous_iff_continuousAt.2 fun t => continuousAt_iff_continuous_left_right.2 ?_
    have hc : ∀ n : ℤ, ContinuousOn θ (Icc (n : ℝ) (n + 1)) := fun n =>
      (by fun_prop : Continuous fun t : ℝ => (s n).1 + (t - n) * (s (n + 1)).2).continuousOn.congr
        (haff n)
    constructor
    · -- from the left, in the interval that ends at or contains `t`
      set m : ℤ := ⌈t⌉ - 1 with hm
      have h1 : (m : ℝ) < t := by
        have := Int.ceil_lt_add_one t
        rw [hm, Int.cast_sub, Int.cast_one]
        linarith
      have h2 : t ≤ m + 1 := by
        have := Int.le_ceil t
        rw [hm, Int.cast_sub, Int.cast_one]
        linarith
      refine (hc m t ⟨h1.le, h2⟩).mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (Ioc_mem_nhdsLE h1)
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right h2))
    · have h1 := Int.floor_le t
      have h2 := Int.lt_floor_add_one t
      refine (hc ⌊t⌋ t ⟨h1, h2.le⟩).mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (Ico_mem_nhdsGE h2)
        (Ico_subset_Icc_self.trans (Icc_subset_Icc_left h1))
  · intro n t ht
    have h : HasDerivAt (fun t => (s n).1 + (t - n) * (s (n + 1)).2) (s (n + 1)).2 t := by
      have := (((hasDerivAt_id t).sub_const (n : ℝ)).mul_const (s (n + 1)).2).const_add (s n).1
      rwa [one_mul] at this
    have hpt : p t = (s (n + 1)).2 := by simp only [hp, hfloor n t ht]
    rw [hpt]
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact haff n (Ioo_subset_Icc_self hu)
  · intro n t ht
    refine (hasDerivAt_const t (s (n + 1)).2).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    simp only [hp, hfloor n u hu]
  · intro n
    refine ⟨(s n).2, (s (n + 1)).2, hleft n, ?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (n : ℝ) < n + 1 by linarith)] with t ht
      simp only [hp, hfloor n t ht]
    · have hθn : θ n = (s n).1 := by
        simp only [hθ, Int.floor_intCast, sub_self, zero_mul, add_zero]
      have h2 : (s (n + 1)).2 = (s n).2 + K * sin (s n).1 := by
        rw [hstep, liftStep_apply]
      rw [hθn, h2, add_sub_cancel_left]
  · have h := hleft 0
    have h00 : s 0 = (x₀, p₀) := by simp [hs]
    rwa [Int.cast_zero, h00] at h

/-! ### The map on the cylinder -/

/-- The length of the circle of angles is positive. -/
instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- The sine of an angle modulo `2π`. -/
noncomputable def angleSin : AddCircle (2 * π) → ℝ := sin_periodic.lift

theorem angleSin_coe (x : ℝ) : angleSin (x : AddCircle (2 * π)) = sin x := sin_periodic.lift_coe x

@[fun_prop]
theorem continuous_angleSin : Continuous angleSin :=
  continuous_coinduced_dom.2 <| continuous_sin.congr fun x => (angleSin_coe x).symm

/-- **The standard map** on the cylinder. -/
noncomputable def rotorStep (K : ℝ) (z : AddCircle (2 * π) × ℝ) : AddCircle (2 * π) × ℝ :=
  (z.1 + ((z.2 + K * angleSin z.1 : ℝ) : AddCircle (2 * π)), z.2 + K * angleSin z.1)

/-- The standard map is the map `liftStep` with the angle reduced modulo `2π`. -/
theorem rotorStep_coe (K x p : ℝ) :
    rotorStep K ((x : AddCircle (2 * π)), p)
      = (((liftStep K (x, p)).1 : AddCircle (2 * π)), (liftStep K (x, p)).2) := by
  simp only [rotorStep, liftStep_apply, angleSin_coe, ← AddCircle.coe_add]

/-- The first involution, `(θ, p) ↦ (-θ, p + K sin θ)`. -/
noncomputable def rotorInvolutionOne (K : ℝ) (z : AddCircle (2 * π) × ℝ) :
    AddCircle (2 * π) × ℝ := (-z.1, z.2 + K * angleSin z.1)

/-- The second involution, `(θ, p) ↦ (p - θ, p)`. -/
noncomputable def rotorInvolutionTwo (z : AddCircle (2 * π) × ℝ) : AddCircle (2 * π) × ℝ :=
  ((z.2 : AddCircle (2 * π)) - z.1, z.2)

private theorem angleSin_neg (θ : AddCircle (2 * π)) : angleSin (-θ) = -angleSin θ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [← AddCircle.coe_neg, angleSin_coe, angleSin_coe, sin_neg]

theorem involutive_rotorInvolutionOne (K : ℝ) : Function.Involutive (rotorInvolutionOne K) := by
  intro z
  refine Prod.ext (neg_neg z.1) ?_
  simp only [rotorInvolutionOne, angleSin_neg]
  ring

theorem involutive_rotorInvolutionTwo : Function.Involutive rotorInvolutionTwo := by
  intro z
  exact Prod.ext (sub_sub_cancel _ _) rfl

/-- **The standard map is reversible**: it is the product of two involutions. -/
theorem rotorStep_eq_comp (K : ℝ) : rotorStep K = rotorInvolutionTwo ∘ rotorInvolutionOne K := by
  funext z
  refine Prod.ext ?_ rfl
  simp only [rotorStep, rotorInvolutionOne, rotorInvolutionTwo, Function.comp_apply,
    sub_neg_eq_add, add_comm z.1]

/-- **The standard map preserves the area** of the cylinder. -/
theorem measurePreserving_rotorStep (K : ℝ) :
    MeasurePreserving (rotorStep K) (volume.prod volume) (volume.prod volume) := by
  -- a kick shears the momentum
  have h1 : MeasurePreserving (fun z : AddCircle (2 * π) × ℝ => (z.1, z.2 + K * angleSin z.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun θ p => p + K * angleSin θ)
      (by fun_prop) (ae_of_all _ fun θ => (measurePreserving_add_right volume _).map_eq)
  -- free flight shears the angle
  have h2 : MeasurePreserving (fun z : ℝ × AddCircle (2 * π) => (z.1, z.2 + (z.1 : AddCircle _)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product
      (g := fun (p : ℝ) (θ : AddCircle (2 * π)) => θ + (p : AddCircle (2 * π)))
      (measurable_snd.add ((AddCircle.continuous_mk' (2 * π)).measurable.comp measurable_fst))
      (ae_of_all _ fun p => (measurePreserving_add_right volume _).map_eq)
  exact ((Measure.measurePreserving_swap.comp h2).comp Measure.measurePreserving_swap).comp h1

/-! ### Orbits -/

/-- Without kicks the momentum is conserved. -/
theorem iterate_rotorStep_zero_snd (n : ℕ) (z : AddCircle (2 * π) × ℝ) :
    ((rotorStep 0)^[n] z).2 = z.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [rotorStep, zero_mul, add_zero, ih]

/-- **Unlimited acceleration** for `K = 2π`: the orbit of `(π/2, 0)` gains the momentum `2π` at
every kick. -/
theorem iterate_rotorStep_accelerator (n : ℕ) :
    (rotorStep (2 * π))^[n] (((π / 2 : ℝ) : AddCircle (2 * π)), 0)
      = (((π / 2 : ℝ) : AddCircle (2 * π)), 2 * π * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 2 * π * n + 2 * π * angleSin ((π / 2 : ℝ) : AddCircle (2 * π))
        = 2 * π * (n + 1 : ℕ) := by
      rw [angleSin_coe, sin_pi_div_two]
      push_cast
      ring
    have h0 : ((2 * π * (n + 1 : ℕ) : ℝ) : AddCircle (2 * π)) = 0 :=
      (AddCircle.coe_eq_zero_iff (2 * π)).2 ⟨(n + 1 : ℕ), by
        rw [natCast_zsmul, nsmul_eq_mul, mul_comm]⟩
    rw [Function.iterate_succ_apply', ih, rotorStep, hp, h0, add_zero]

/-- The fixed points `(0, 0)` and `(π, 0)`. -/
theorem rotorStep_fixed (K : ℝ) :
    rotorStep K (0, 0) = (0, 0)
      ∧ rotorStep K (((π : ℝ) : AddCircle (2 * π)), 0) = (((π : ℝ) : AddCircle (2 * π)), 0) := by
  have h0 : angleSin 0 = 0 := by
    rw [← AddCircle.coe_zero, angleSin_coe, sin_zero]
  refine ⟨?_, ?_⟩
  · simp [rotorStep, h0]
  · simp [rotorStep, angleSin_coe]

/-! ### Linearization -/

/-- The derivative of the standard map at the angle `x`. -/
noncomputable def standardJacobian (K x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + K * cos x, 1; K * cos x, 1]

/-- The derivative of the map in the direction of a tangent vector `v` is `J v`. -/
theorem hasDerivAt_liftStep (K x p : ℝ) (v : Fin 2 → ℝ) :
    HasDerivAt (fun s => (liftStep K (x + s * v 0, p + s * v 1)).1)
        ((standardJacobian K x *ᵥ v) 0) 0
      ∧ HasDerivAt (fun s => (liftStep K (x + s * v 0, p + s * v 1)).2)
        ((standardJacobian K x *ᵥ v) 1) 0 := by
  have hx : HasDerivAt (fun s => x + s * v 0) (v 0) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add x
    rwa [one_mul] at this
  have hp : HasDerivAt (fun s => p + s * v 1) (v 1) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add p
    rwa [one_mul] at this
  have h2 := hp.add (hx.sin.const_mul K)
  refine ⟨(hx.add h2).congr_deriv ?_, h2.congr_deriv ?_⟩
  · simp [standardJacobian, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [standardJacobian, mulVec, dotProduct, Fin.sum_univ_two]
    ring

theorem det_standardJacobian (K x : ℝ) : (standardJacobian K x).det = 1 := by
  rw [standardJacobian, det_fin_two_of]
  ring

/-- The characteristic polynomial is `z² - (2 + K cos x) z + 1`. -/
private theorem det_sub_standardJacobian (K x : ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (standardJacobian K x).map (algebraMap ℝ ℂ)).det
      = z ^ 2 - ((2 + K * cos x : ℝ) : ℂ) * z + 1 := by
  have hM : z • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        - (standardJacobian K x).map (algebraMap ℝ ℂ)
      = !![z - (1 + K * cos x : ℝ), -1; -((K * cos x : ℝ) : ℂ), z - 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [standardJacobian]
  rw [hM, det_fin_two_of]
  push_cast
  ring

/-- **`(π, 0)` is elliptic** for `0 < K < 4`: the eigenvalues of the linearized map lie on the
unit circle and are not real. -/
theorem norm_eq_one_of_det_standardJacobian_pi (hK0 : 0 < K) (hK4 : K < 4) {z : ℂ}
    (hz : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      - (standardJacobian K π).map (algebraMap ℝ ℂ)).det = 0) : ‖z‖ = 1 ∧ z.im ≠ 0 := by
  rw [det_sub_standardJacobian, cos_pi] at hz
  set τ : ℝ := 2 + K * -1 with hτ
  have hτ2 : τ ^ 2 < 4 := by
    rw [hτ]
    nlinarith
  have h1 := congrArg Complex.re hz
  have h2 := congrArg Complex.im hz
  simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re, Complex.zero_re] at h1
  simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.one_im, Complex.zero_im] at h2
  have him : z.im ≠ 0 := by
    intro h
    rw [h, mul_zero, sub_zero] at h1
    nlinarith [sq_nonneg (2 * z.re - τ)]
  have hre : 2 * z.re = τ := by
    have : z.im * (2 * z.re - τ) = 0 := by linear_combination h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left him)
  refine ⟨?_, him⟩
  have hsq : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    linear_combination -h1 + z.re * hre
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 hsq

/-- **`(π, 0)` is not elliptic** for `K ≥ 4` or `K ≤ 0`: there is a real eigenvalue. -/
theorem exists_real_det_standardJacobian_pi (hK : K ≤ 0 ∨ 4 ≤ K) :
    ∃ l : ℝ, ((l : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      - (standardJacobian K π).map (algebraMap ℝ ℂ)).det = 0 := by
  set τ : ℝ := 2 - K with hτ
  have hτ2 : 4 ≤ τ ^ 2 := by
    rcases hK with h | h <;> nlinarith
  set l := (τ + √(τ ^ 2 - 4)) / 2 with hl
  have h : l ^ 2 - τ * l + 1 = 0 := by
    have hs := sq_sqrt (sub_nonneg.2 hτ2)
    rw [hl]
    linear_combination (1 / 4 : ℝ) * hs
  refine ⟨l, ?_⟩
  have e : 2 + K * cos π = τ := by
    rw [cos_pi, hτ]
    ring
  rw [det_sub_standardJacobian, e]
  exact_mod_cast h

/-- **`(0, 0)` is hyperbolic** for `K > 0`: the linearized map stretches one direction by a
factor `l > 1` and squeezes another by `1/l`. -/
theorem exists_one_lt_det_standardJacobian_zero (hK : 0 < K) :
    ∃ l : ℝ, 1 < l ∧ ∀ m : ℝ, m = l ∨ m = l⁻¹ →
      ((m : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        - (standardJacobian K 0).map (algebraMap ℝ ℂ)).det = 0 := by
  set τ : ℝ := 2 + K with hτ
  have hτ2 : 0 ≤ τ ^ 2 - 4 := by nlinarith
  set l := (τ + √(τ ^ 2 - 4)) / 2 with hl
  have h : l ^ 2 - τ * l + 1 = 0 := by
    have hs := sq_sqrt hτ2
    rw [hl]
    linear_combination (1 / 4 : ℝ) * hs
  have hl1 : 1 < l := by
    have := sqrt_nonneg (τ ^ 2 - 4)
    rw [hl]
    linarith
  have hinv : l⁻¹ ^ 2 - τ * l⁻¹ + 1 = 0 := by
    have hl0 : l ≠ 0 := (zero_lt_one.trans hl1).ne'
    field_simp
    linear_combination h
  refine ⟨l, hl1, fun m hm => ?_⟩
  have hm' : m ^ 2 - τ * m + 1 = 0 := by
    rcases hm with rfl | rfl
    · exact h
    · exact hinv
  have e : 2 + K * cos 0 = τ := by rw [cos_zero, mul_one]
  rw [det_sub_standardJacobian, e]
  exact_mod_cast hm'

end PhysicsMath.ClassicalMechanics.Chaos
