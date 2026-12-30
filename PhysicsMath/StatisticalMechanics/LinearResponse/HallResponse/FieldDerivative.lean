module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhysicsMath.CondensedMatter.ChernInsulators.HallConductance
public import PhysicsMath.StatisticalMechanics.LinearResponse.Kubo

/-!
# The current of a crystal in an electric field, and its derivative in the field

The crystal in a field that is switched on adiabatically, the current of the filled states, and the
first of the three limits of `HallResponse.lean`: the derivative at vanishing field.
-/

@[expose] public section

open Matrix Filter intervalIntegral MeasureTheory Set InnerProductSpace
open scoped Topology InnerProductSpace ComplexConjugate Real Interval

namespace PhysicsMath.StatisticalMechanics.LinearResponse

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix as an operator on `ℂⁿ`. -/
noncomputable abbrev toOp (M : Matrix n n ℂ) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) M

/-- A Hermitian matrix as an observable. -/
noncomputable def hermitianObservable (M : Matrix n n ℂ) (hM : M.IsHermitian) :
    Observable (EuclideanSpace ℂ n) :=
  ⟨toOp M, by
    change IsSelfAdjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) M)
    rw [isSelfAdjoint_iff, ← map_star]
    exact congrArg _ hM⟩

theorem hasDerivAt_toOp {M : ℝ → Matrix n n ℂ} {M' : Matrix n n ℂ} {x : ℝ}
    (h : ∀ i j, HasDerivAt (fun x => M x i j) (M' i j) x) :
    HasDerivAt (fun x => toOp (M x)) (toOp M') x := by
  let L : (n → n → ℂ) →ₗ[ℝ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    { toFun := fun N => toOp (Matrix.of N)
      map_add' := fun N N' => map_add (Matrix.toEuclideanCLM (𝕜 := ℂ)) (Matrix.of N) (Matrix.of N')
      map_smul' := fun r N => by
        rw [RingHom.id_apply, ← Complex.coe_smul]
        refine Eq.trans ?_ (map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)) (r : ℂ) (Matrix.of N))
        refine congrArg _ (Matrix.ext fun i j => ?_)
        simp }
  have h1 : HasDerivAt (fun x i j => M x i j) (fun i j => M' i j) x :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h i j
  exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt x h1

omit [Fintype n] [DecidableEq n] in
/-- The derivative of a Hermitian matrix field is Hermitian. -/
theorem isHermitian_matrixDeriv {M : ℝ × ℝ → Matrix n n ℂ} (hM : ∀ q, (M q).IsHermitian)
    (e q : ℝ × ℝ) (hd : ∀ i j, DifferentiableAt ℝ (fun x => M x i j) q) :
    (matrixDeriv e M q).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  have hline : ∀ i j, HasDerivAt (fun s : ℝ => M (q + s • e) i j) (matrixDeriv e M q i j) 0 := by
    intro i j
    have h := hasDerivAt_apply_line (M := M) (k := q) (e := e) (t := 0) (i := i) (j := j)
      (by simpa using hd i j)
    simpa using h
  refine (hline j i).star.unique ((hline i j).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_))
  exact (hM (q + s • e)).apply i j

/-! ### The crystal in an electric field -/

variable {H : ℝ × ℝ → Matrix n n ℂ} {μ : ℝ} (hH : IsGappedHamiltonian H μ)
variable (e ħ η T : ℝ) (k b c : ℝ × ℝ)

/-- The shift of the momentum, per unit field, at the time `s`: `(e/ħ) a(s) / 𝓔`, for the field
`𝓔(r) = 𝓔 e^{η(r - T)}` switched on at time `0`. -/
noncomputable def momentumShift (s : ℝ) : ℝ :=
  -(e / (ħ * η)) * (Real.exp (η * (s - T)) - Real.exp (-(η * T)))

/-- `d/ds` of the shift is `-(e/ħ) e^{η(s - T)}`, and it vanishes at `s = 0`: it is
`(e/ħ) a(s)` with `𝓔(s) = -da/ds = 𝓔 e^{η(s - T)}`. -/
theorem hasDerivAt_momentumShift (hη : η ≠ 0) (s : ℝ) :
    HasDerivAt (momentumShift e ħ η T) (-(e / ħ) * Real.exp (η * (s - T))) s
      ∧ momentumShift e ħ η T 0 = 0 := by
  constructor
  · refine (((((hasDerivAt_id s).sub_const T).const_mul η).exp.sub_const _).const_mul
      (-(e / (ħ * η)))).congr_deriv ?_
    rw [id_eq]
    field_simp
  · simp [momentumShift]

theorem continuous_momentumShift : Continuous (momentumShift e ħ η T) := by
  unfold momentumShift
  fun_prop

/-- The Hamiltonian at the momentum `k`, shifted by `x` in the direction `b`. -/
noncomputable def shiftedHamiltonian (x : ℝ) : Observable (EuclideanSpace ℂ n) :=
  hermitianObservable (H (k + x • b)) (hH.isHermitian _)

/-- The velocity `∂_c H` at the momentum `k + x b`, an observable. -/
noncomputable def velocity (x : ℝ) : Observable (EuclideanSpace ℂ n) :=
  hermitianObservable (matrixDeriv c H (k + x • b))
    (isHermitian_matrixDeriv hH.isHermitian _ _ fun i j =>
      (hH.smooth _).differentiableAt two_ne_zero i j)

/-- The energies of the states at the momentum `k`. -/
noncomputable def bandEnergy (a : n) : ℝ := (hH.isHermitian k).eigenvalues a

/-- The eigenstates of `H(k)`. -/
noncomputable def bandState (a : n) : State (EuclideanSpace ℂ n) :=
  ⟨(hH.isHermitian k).eigenvectorBasis a, (hH.isHermitian k).eigenvectorBasis.norm_eq_one a⟩

/-- The **current** of the filled states of the momentum `k` at the time `T`, in the direction `c`,
in the field `𝓔` in the direction `b`: the sum over the filled states `a` of
`-(e/ħ) Tr (ρₐ(T) ∂_c H(k + (e/ħ) a(T)))`, where `ρₐ` solves the von Neumann equation with the
Hamiltonian `H(k + (e/ħ) a(s))` and starts in `|a⟩⟨a|`. -/
noncomputable def current (𝓔 : ℝ) : ℝ :=
  -(e / ħ) * ∑ a ∈ hH.filled k,
    (tr (evolve ħ (fun s => shiftedHamiltonian hH k b (𝓔 * momentumShift e ħ η T s))
        (DensityOperator.ofState (bandState hH k a)).op T
      * (velocity hH k b c (𝓔 * momentumShift e ħ η T T) :
          EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))).re

/-- The **conductivity** `σ_cb` of the momentum `k` at finite `η` and `T`. -/
noncomputable def conductivityAt : ℝ :=
  -(e / ħ) * ∑ a ∈ hH.filled k,
    (momentumShift e ħ η T T
        * (DensityOperator.ofState (bandState hH k a)).expectation
          (toOp (matrixDeriv b (matrixDeriv c H) k))
      + ∫ s in (0 : ℝ)..T,
        responseFunction ħ (shiftedHamiltonian hH k b 0)
          (DensityOperator.ofState (bandState hH k a))
          (velocity hH k b c 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
          (toOp (matrixDeriv b H k)) (T - s) * -momentumShift e ħ η T s)

/-! ### Taylor estimates -/

include hH in
theorem hasDerivAt_shifted_entry (x : ℝ) (i j : n) :
    HasDerivAt (fun x : ℝ => H (k + x • b) i j) (matrixDeriv b H (k + x • b) i j) x :=
  hasDerivAt_apply_line ((hH.smooth _).differentiableAt two_ne_zero i j)

theorem hasDerivAt_shifted (x : ℝ) :
    HasDerivAt (fun x => (shiftedHamiltonian hH k b x :
        EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
      (toOp (matrixDeriv b H (k + x • b))) x :=
  hasDerivAt_toOp fun i j => hasDerivAt_shifted_entry hH k b x i j

include hH in
theorem hasDerivAt_velocity (c' : ℝ × ℝ) (x : ℝ) :
    HasDerivAt (fun x => toOp (matrixDeriv c' H (k + x • b)))
      (toOp (matrixDeriv b (matrixDeriv c' H) (k + x • b))) x := by
  refine hasDerivAt_toOp fun i j => hasDerivAt_apply_line ?_
  exact (SmoothMatrixAt.matrixDeriv (N := 1)
      (by rw [one_add_one_eq_two]; exact hH.smooth (k + x • b))).differentiableAt one_ne_zero i j

include hH in
private theorem continuous_second_derivative :
    Continuous fun x : ℝ => toOp (matrixDeriv b (matrixDeriv b H) (k + x • b)) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h : ∀ i j, ContinuousAt
      (fun x : ℝ => matrixDeriv b (matrixDeriv b H) (k + x • b) i j) x := by
    intro i j
    have h1 : SmoothMatrixAt 1 (matrixDeriv b H) (k + x • b) :=
      SmoothMatrixAt.matrixDeriv (N := 1)
      (by rw [one_add_one_eq_two]; exact hH.smooth (k + x • b))
    exact (h1.continuousAt_matrixDeriv i j).comp
      (f := fun x : ℝ => k + x • b) (by fun_prop : Continuous fun x : ℝ => k + x • b).continuousAt
  let L : (n → n → ℂ) →ₗ[ℝ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    { toFun := fun N => toOp (Matrix.of N)
      map_add' := fun N N' => map_add (Matrix.toEuclideanCLM (𝕜 := ℂ)) (Matrix.of N) (Matrix.of N')
      map_smul' := fun r N => by
        rw [RingHom.id_apply, ← Complex.coe_smul]
        refine Eq.trans ?_ (map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)) (r : ℂ) (Matrix.of N))
        refine congrArg _ (Matrix.ext fun i j => ?_)
        simp }
  have h2 : ContinuousAt
      (fun x : ℝ => fun i j => matrixDeriv b (matrixDeriv b H) (k + x • b) i j) x :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => h i j
  exact (LinearMap.toContinuousLinearMap L).continuous.continuousAt.comp h2

/-- `H(k + x b) = H(k) + x ∂_b H(k) + O(x²)`. -/
private theorem exists_taylor :
    ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ x : ℝ, |x| ≤ 1 →
      ‖(shiftedHamiltonian hH k b x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
          - shiftedHamiltonian hH k b 0 - x • toOp (matrixDeriv b H k)‖ ≤ C * x ^ 2
      ∧ ‖(shiftedHamiltonian hH k b x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
          - shiftedHamiltonian hH k b 0‖ ≤ M * |x| := by
  set h := fun x => (shiftedHamiltonian hH k b x :
    EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) with hh
  set h' := fun x : ℝ => toOp (matrixDeriv b H (k + x • b)) with hh'
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_second_derivative hH k b).continuousOn
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 h0)
  have hlip : ∀ y ∈ Icc (-1 : ℝ) 1, ‖h' y - h' 0‖ ≤ C * |y| := by
    intro y hy
    have := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hasDerivAt_velocity hH k b b z).hasDerivWithinAt) hC h0 hy
    rw [sub_zero, Real.norm_eq_abs] at this
    exact this
  have hsub : ∀ x : ℝ, |x| ≤ 1 → uIcc 0 x ⊆ Icc (-1 : ℝ) 1 := fun x hx =>
    uIcc_subset_Icc h0 (abs_le.1 hx)
  refine ⟨C, C + ‖h' 0‖, hC0, add_nonneg hC0 (norm_nonneg _), fun x hx => ?_⟩
  have hbound : ∀ y ∈ uIcc 0 x, |y| ≤ |x| := fun y hy => by
    simpa using abs_sub_left_of_mem_uIcc hy
  have h1 : ‖h x - h 0 - x • h' 0‖ ≤ C * x ^ 2 := by
    have := (convex_uIcc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => h y - y • h' 0) (f' := fun y => h' y - h' 0) (C := C * |x|)
      (fun y _ => (((hasDerivAt_shifted hH k b y).sub
        ((hasDerivAt_id y).smul_const (h' 0))).congr_deriv (by rw [one_smul])).hasDerivWithinAt)
      (fun y hy => (hlip y (hsub x hx hy)).trans (mul_le_mul_of_nonneg_left (hbound y hy) hC0))
      left_mem_uIcc right_mem_uIcc
    have e : h x - x • h' 0 - (h 0 - (0 : ℝ) • h' 0) = h x - h 0 - x • h' 0 := by
      module
    rw [e, sub_zero, Real.norm_eq_abs, mul_assoc, ← pow_two, sq_abs] at this
    exact this
  have h0' : h' 0 = toOp (matrixDeriv b H k) := by rw [hh']; simp
  refine ⟨h0' ▸ h1, ?_⟩
  have h2 : h x - h 0 = (h x - h 0 - x • h' 0) + x • h' 0 := by abel
  change ‖h x - h 0‖ ≤ _
  rw [h2, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (h1.trans ?_) ?_)
  · refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [← sq_abs, pow_two]
    exact mul_le_of_le_one_left (abs_nonneg _) hx
  · rw [norm_smul, Real.norm_eq_abs, mul_comm]

/-! ### First limit: the derivative in the field -/

private theorem commute_bandState (a : n) :
    Commute (DensityOperator.ofState (bandState hH k a)).op
      (shiftedHamiltonian hH k b 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := by
  set h := (shiftedHamiltonian hH k b 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) with hh
  set v := (bandState hH k a).vec with hv
  have heig : h v = (bandEnergy hH k a : ℂ) • v := by
    have h1 := (hH.isHermitian k).mulVec_eigenvectorBasis a
    refine (WithLp.ofLp_injective 2) ?_
    have h2 : (h v).ofLp = H k *ᵥ v.ofLp := by
      rw [hh]
      change (toOp (H (k + (0 : ℝ) • b)) v).ofLp = _
      rw [zero_smul, add_zero]
      exact Matrix.ofLp_toEuclideanCLM _ _
    rw [h2, WithLp.ofLp_smul, Complex.coe_smul]
    exact h1
  have hsym : ∀ x y, ⟪h x, y⟫_ℂ = ⟪x, h y⟫_ℂ := fun x y =>
    (shiftedHamiltonian hH k b 0).2.isSymmetric x y
  refine ContinuousLinearMap.ext fun x => ?_
  change rankOne ℂ v v (h x) = h (rankOne ℂ v v x)
  rw [rankOne_apply, rankOne_apply, map_smul, heig, ← hsym, heig, inner_smul_left,
    Complex.conj_ofReal, smul_smul, mul_comm]

/-! ### The response to a Hamiltonian that depends on a parameter -/

omit [DecidableEq n] in
private theorem expectation_zero (ρ : DensityOperator (EuclideanSpace ℂ n)) :
    ρ.expectation 0 = 0 := by simp [DensityOperator.expectation, tr]

omit [DecidableEq n] in
/-- The response function at the time `T - s` is continuous in `s`. -/
private theorem continuous_responseFunction_sub (ħ T : ℝ)
    (H₀ : Observable (EuclideanSpace ℂ n)) (ρ₀ : DensityOperator (EuclideanSpace ℂ n))
    (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
    {X : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} (hX : Continuous X) :
    Continuous fun s => responseFunction ħ H₀ ρ₀ B (X s) (T - s) := by
  have h1 := continuous_freeEvolution_ofReal ħ H₀ (X := fun _ => B) continuous_const
  have h2 : Continuous fun s : ℝ => freeEvolution ħ H₀ (T - s : ℝ) B :=
    h1.comp (continuous_const.sub continuous_id)
  have htr : Continuous (tr : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) → ℂ) :=
    (LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (EuclideanSpace ℂ n)).comp
      (ContinuousLinearMap.coeLM ℂ))).continuous
  unfold responseFunction
  simp only [Ring.lie_def]
  exact Complex.continuous_re.comp (continuous_const.mul
    (htr.comp (continuous_const.mul ((h2.mul hX).sub (hX.mul h2)))))

omit [DecidableEq n] in
/-- The size of the perturbation `h(𝓔 g(s)) - h(0)` for a small parameter `𝓔`: it is of first
order, and `𝓔 g(s) A` up to second order. -/
private theorem exists_perturbation_bounds {h : ℝ → Observable (EuclideanSpace ℂ n)}
    (hh : Continuous fun x => (h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} {C M : ℝ} (hC0 : 0 ≤ C) (hM0 : 0 ≤ M)
    (htay : ∀ x : ℝ, |x| ≤ 1 →
      ‖(h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0 - x • A‖ ≤ C * x ^ 2
      ∧ ‖(h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0‖ ≤ M * |x|)
    {g : ℝ → ℝ} (hg : Continuous g) {T : ℝ} (hT : 0 ≤ T) :
    ∃ N R : ℝ, 0 ≤ N ∧ 0 ≤ R ∧ ∀ᶠ 𝓔 : ℝ in 𝓝 0,
      (∫ s in (0 : ℝ)..T,
          ‖(h (𝓔 * g s) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0‖ ≤ N * |𝓔|)
      ∧ ∀ s ∈ Icc 0 T,
          ‖(h (𝓔 * g s) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0 - (𝓔 * g s) • A‖
            ≤ R * 𝓔 ^ 2 := by
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hg.continuousOn
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 ⟨le_rfl, hT⟩)
  refine ⟨M * G * T, C * G ^ 2, by positivity, by positivity, ?_⟩
  have hsmall : ∀ᶠ 𝓔 : ℝ in 𝓝 0, |𝓔| * G ≤ 1 := by
    have : Tendsto (fun 𝓔 : ℝ => |𝓔| * G) (𝓝 0) (𝓝 0) := by
      have h : Tendsto (fun 𝓔 : ℝ => |𝓔| * G) (𝓝 0) (𝓝 (|0| * G)) :=
        (continuous_abs.tendsto 0).mul_const G
      rwa [abs_zero, zero_mul] at h
    exact this.eventually_le_const one_pos
  filter_upwards [hsmall] with 𝓔 h𝓔
  have hxs : ∀ s ∈ Icc 0 T, |𝓔 * g s| ≤ 1 ∧ |𝓔 * g s| ≤ |𝓔| * G := by
    intro s hs
    have h1 : |𝓔 * g s| ≤ |𝓔| * G := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa using hG s hs) (abs_nonneg _)
    exact ⟨h1.trans h𝓔, h1⟩
  refine ⟨?_, fun s hs => ?_⟩
  · have hc : Continuous fun s =>
        (h (𝓔 * g s) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0 :=
      (hh.comp (continuous_const.mul hg)).sub continuous_const
    have h1 := integral_mono_on hT (hc.norm.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := M * (|𝓔| * G))) fun s hs => by
        have h2 := hxs s hs
        exact ((htay _ h2.1).2).trans (mul_le_mul_of_nonneg_left h2.2 hM0)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    exact h1.trans_eq (by ring)
  · have h2 := hxs s hs
    refine ((htay _ h2.1).1).trans ?_
    have h4 : (𝓔 * g s) ^ 2 ≤ (|𝓔| * G) ^ 2 := sq_le_sq' (abs_le.1 h2.2).1 (abs_le.1 h2.2).2
    rw [mul_pow |𝓔|, sq_abs] at h4
    refine (mul_le_mul_of_nonneg_left h4 hC0).trans_eq ?_
    ring

omit [DecidableEq n] in
/-- The exact expectation value differs from that of the linear response by a term of second
order in the perturbation. -/
private theorem abs_expectation_evolve_sub_le {h : ℝ → Observable (EuclideanSpace ℂ n)}
    (hh : Continuous fun x => (h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {ρ₀ : DensityOperator (EuclideanSpace ℂ n)}
    (hcomm : Commute ρ₀.op (h 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {g : ℝ → ℝ} (hg : Continuous g) {ħ T : ℝ} (hħ : 0 < ħ) (hT : 0 ≤ T) (𝓔 : ℝ)
    (B : Observable (EuclideanSpace ℂ n)) :
    |(tr (evolve ħ (fun s => h (𝓔 * g s)) ρ₀.op T
          * (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))).re
        - ρ₀.expectation (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
        - ∫ s in (0 : ℝ)..T, -responseFunction ħ (h 0) ρ₀
          (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
          ((h (𝓔 * g s) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0) (T - s)|
      ≤ 2 * ‖(B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)‖
        * (∫ s in (0 : ℝ)..T,
          ‖(h (𝓔 * g s) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0‖) ^ 2
        / ħ ^ 2 := by
  set V : ℝ → Observable (EuclideanSpace ℂ n) := fun s => h (𝓔 * g s) - h 0 with hV
  have hHV : (fun s => h (𝓔 * g s)) = fun s => h 0 + V s := by
    funext s
    exact (add_sub_cancel _ _).symm
  have hVc : Continuous fun s => (V s : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    (hh.comp (continuous_const.mul hg)).sub continuous_const
  have hsol : IsVonNeumannEvolution ħ (fun s => h 0 + V s)
      (evolve ħ (fun s => h (𝓔 * g s)) ρ₀.op) := by
    rw [hHV]
    refine isVonNeumannEvolution_evolve ?_ hħ _
    simp only [AddSubgroup.coe_add]
    exact continuous_const.add hVc
  exact abs_expectation_sub_le hVc hcomm hsol (evolve_zero _) B hT

omit [DecidableEq n] in
/-- **The derivative of an expectation value in the parameter** of the Hamiltonian
`h(𝓔 g(s))` is the linear response. -/
private theorem hasDerivAt_expectation_evolve {h : ℝ → Observable (EuclideanSpace ℂ n)}
    (hh : Continuous fun x => (h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} {C M : ℝ} (hC0 : 0 ≤ C) (hM0 : 0 ≤ M)
    (htay : ∀ x : ℝ, |x| ≤ 1 →
      ‖(h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0 - x • A‖ ≤ C * x ^ 2
      ∧ ‖(h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0‖ ≤ M * |x|)
    {ρ₀ : DensityOperator (EuclideanSpace ℂ n)}
    (hcomm : Commute ρ₀.op (h 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {g : ℝ → ℝ} (hg : Continuous g) {ħ T : ℝ} (hħ : 0 < ħ) (hT : 0 ≤ T)
    (B : Observable (EuclideanSpace ℂ n)) :
    HasDerivAt (fun 𝓔 => (tr (evolve ħ (fun s => h (𝓔 * g s)) ρ₀.op T
        * (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))).re)
      (∫ s in (0 : ℝ)..T, responseFunction ħ (h 0) ρ₀
        (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) A (T - s) * -g s) 0 := by
  obtain ⟨N, R, hN, hR, hbounds⟩ := exists_perturbation_bounds hh hC0 hM0 htay hg hT
  set b' := (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) with hb'
  set ρ := fun 𝓔 => evolve ħ (fun s => h (𝓔 * g s)) ρ₀.op with hρ
  set V : ℝ → ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := fun 𝓔 s =>
    (h (𝓔 * g s) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0 with hV
  set L := ∫ s in (0 : ℝ)..T, responseFunction ħ (h 0) ρ₀ b' A (T - s) * -g s with hL
  set K := 2 * ‖b'‖ * N ^ 2 / ħ ^ 2 + 2 * R * ‖b'‖ / ħ * T with hK
  have hest : ∀ᶠ 𝓔 : ℝ in 𝓝 0,
      |(tr (ρ 𝓔 T * b')).re - ρ₀.expectation b' - 𝓔 * L| ≤ K * 𝓔 ^ 2 := by
    filter_upwards [hbounds] with 𝓔 ⟨hVn, hQ⟩
    set Q := fun s => V 𝓔 s - (𝓔 * g s) • A with hQdef
    have hVc : Continuous (V 𝓔) := (hh.comp (continuous_const.mul hg)).sub continuous_const
    have hQc : Continuous Q := hVc.sub ((continuous_const.mul hg).smul continuous_const)
    have hsplit : ∫ s in (0 : ℝ)..T, -responseFunction ħ (h 0) ρ₀ b' (V 𝓔 s) (T - s)
        = 𝓔 * L - ∫ s in (0 : ℝ)..T, responseFunction ħ (h 0) ρ₀ b' (Q s) (T - s) := by
      have i1 : IntervalIntegrable
          (fun s => 𝓔 * (responseFunction ħ (h 0) ρ₀ b' A (T - s) * -g s)) volume 0 T :=
        (continuous_const.mul ((continuous_responseFunction_sub ħ T (h 0) ρ₀ b'
          continuous_const).mul hg.neg)).intervalIntegrable _ _
      have i2 : IntervalIntegrable
          (fun s => responseFunction ħ (h 0) ρ₀ b' (Q s) (T - s)) volume 0 T :=
        (continuous_responseFunction_sub ħ T (h 0) ρ₀ b' hQc).intervalIntegrable _ _
      rw [hL, ← intervalIntegral.integral_const_mul, ← integral_sub i1 i2]
      refine integral_congr fun s _ => ?_
      have h1 : V 𝓔 s = (𝓔 * g s) • A + Q s := (add_sub_cancel _ _).symm
      change -responseFunction ħ (h 0) ρ₀ b' _ (T - s) = _
      rw [h1, responseFunction_add_right, responseFunction_smul_right]
      ring
    have hQn : |∫ s in (0 : ℝ)..T, responseFunction ħ (h 0) ρ₀ b' (Q s) (T - s)|
        ≤ 2 * R * ‖b'‖ / ħ * T * 𝓔 ^ 2 := by
      have h1 : ∀ s ∈ Ι (0 : ℝ) T, ‖responseFunction ħ (h 0) ρ₀ b' (Q s) (T - s)‖
          ≤ 2 * (R * 𝓔 ^ 2) * ‖b'‖ / ħ := by
        intro s hs
        rw [uIoc_of_le hT] at hs
        have h2 := abs_responseFunction_le ħ (h 0) ρ₀ b' (Q s) (T - s)
        rw [abs_of_pos hħ] at h2
        refine h2.trans ?_
        gcongr
        exact hQ s (Ioc_subset_Icc_self hs)
      have h5 := norm_integral_le_of_norm_le_const h1
      rw [sub_zero, abs_of_nonneg hT, Real.norm_eq_abs] at h5
      refine h5.trans_eq ?_
      ring
    have h6 := abs_expectation_evolve_sub_le hh hcomm hg hħ hT 𝓔 B
    rw [← hb'] at h6
    change |(tr (ρ 𝓔 T * b')).re - ρ₀.expectation b'
        - ∫ s in (0 : ℝ)..T, -responseFunction ħ (h 0) ρ₀ b' (V 𝓔 s) (T - s)|
      ≤ 2 * ‖b'‖ * (∫ s in (0 : ℝ)..T, ‖V 𝓔 s‖) ^ 2 / ħ ^ 2 at h6
    rw [hsplit] at h6
    have h7 : 2 * ‖b'‖ * (∫ s in (0 : ℝ)..T, ‖V 𝓔 s‖) ^ 2 / ħ ^ 2
        ≤ 2 * ‖b'‖ * N ^ 2 / ħ ^ 2 * 𝓔 ^ 2 := by
      have h8 := pow_le_pow_left₀ (integral_nonneg hT fun _ _ => norm_nonneg _) hVn 2
      rw [mul_pow, sq_abs] at h8
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h8
        (mul_nonneg zero_le_two (norm_nonneg _))) (sq_nonneg _)).trans_eq ?_
      ring
    have h10 := abs_sub_le ((tr (ρ 𝓔 T * b')).re - ρ₀.expectation b' - 𝓔 * L)
      (-∫ s in (0 : ℝ)..T, responseFunction ħ (h 0) ρ₀ b' (Q s) (T - s)) 0
    rw [sub_zero, sub_zero, abs_neg] at h10
    have h11 : (tr (ρ 𝓔 T * b')).re - ρ₀.expectation b' - 𝓔 * L
          - -∫ s in (0 : ℝ)..T, responseFunction ħ (h 0) ρ₀ b' (Q s) (T - s)
        = (tr (ρ 𝓔 T * b')).re - ρ₀.expectation b'
          - (𝓔 * L - ∫ s in (0 : ℝ)..T, responseFunction ħ (h 0) ρ₀ b' (Q s) (T - s)) := by
      ring
    rw [h11] at h10
    refine h10.trans ((add_le_add (h6.trans h7) hQn).trans_eq ?_)
    rw [hK]
    ring
  have hzero : (tr (ρ 0 T * b')).re = ρ₀.expectation b' := by
    have := hest.self_of_nhds
    rw [zero_mul, sub_zero, zero_pow two_ne_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at this
    exact this
  refine hasDerivAt_of_eventually_abs_sub_le_sq (K := K) ?_
  simp only [hρ] at hzero hest
  simpa only [hzero] using hest

omit [DecidableEq n] in
/-- For an observable `X(𝓔)` that vanishes at `𝓔 = 0` the change of the expectation value due to
the perturbation is of second order. -/
private theorem hasDerivAt_expectation_evolve_sub {h : ℝ → Observable (EuclideanSpace ℂ n)}
    (hh : Continuous fun x => (h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n} {C M : ℝ} (hC0 : 0 ≤ C) (hM0 : 0 ≤ M)
    (htay : ∀ x : ℝ, |x| ≤ 1 →
      ‖(h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0 - x • A‖ ≤ C * x ^ 2
      ∧ ‖(h x : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0‖ ≤ M * |x|)
    {ρ₀ : DensityOperator (EuclideanSpace ℂ n)}
    (hcomm : Commute ρ₀.op (h 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
    {g : ℝ → ℝ} (hg : Continuous g) {ħ T : ℝ} (hħ : 0 < ħ) (hT : 0 ≤ T)
    {X : ℝ → Observable (EuclideanSpace ℂ n)} {X' : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n}
    (hXd : HasDerivAt (fun 𝓔 => (X 𝓔 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)) X' 0)
    (hX0 : (X 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) = 0) :
    HasDerivAt (fun 𝓔 =>
      (tr (evolve ħ (fun s => h (𝓔 * g s)) ρ₀.op T
          * (X 𝓔 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))).re
        - ρ₀.expectation (X 𝓔 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)) 0 0 := by
  obtain ⟨N, _, hN, -, hbounds⟩ := exists_perturbation_bounds hh hC0 hM0 htay hg hT
  set ρ := fun 𝓔 => evolve ħ (fun s => h (𝓔 * g s)) ρ₀.op with hρ
  set V : ℝ → ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := fun 𝓔 s =>
    (h (𝓔 * g s) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - h 0 with hV
  have hXO : (fun 𝓔 => (X 𝓔 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
      =O[𝓝 0] fun 𝓔 : ℝ => 𝓔 := by
    have := hXd.isBigO_sub
    simpa only [hX0, sub_zero] using this
  obtain ⟨c₁, hc₁, hXc⟩ := hXO.exists_pos
  set K := 2 * N ^ 2 / ħ ^ 2 + 2 * N / ħ with hK
  have hK0 : 0 ≤ K := by positivity
  refine hasDerivAt_of_eventually_abs_sub_le_sq (K := K * c₁) ?_
  have hsmall : ∀ᶠ 𝓔 : ℝ in 𝓝 0, |𝓔| ≤ 1 := by
    have : Tendsto (fun 𝓔 : ℝ => |𝓔|) (𝓝 0) (𝓝 0) := by
      simpa using continuous_abs.tendsto (0 : ℝ)
    exact this.eventually_le_const one_pos
  filter_upwards [hbounds, hsmall, hXc.bound] with 𝓔 ⟨h3, _⟩ h𝓔1 hXb
  have htr0 : (tr (0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)).re = 0 := by simp [tr]
  rw [hX0, mul_zero, htr0, expectation_zero, sub_self, sub_zero, mul_zero, sub_zero]
  set x := (X 𝓔 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) with hx
  have hVc : Continuous (V 𝓔) := (hh.comp (continuous_const.mul hg)).sub continuous_const
  have hV0 : 0 ≤ ∫ s in (0 : ℝ)..T, ‖V 𝓔 s‖ := integral_nonneg hT fun _ _ => norm_nonneg _
  have h1 := abs_expectation_evolve_sub_le hh hcomm hg hħ hT 𝓔 (X 𝓔)
  rw [← hx] at h1
  change |(tr (ρ 𝓔 T * x)).re - ρ₀.expectation x
      - ∫ s in (0 : ℝ)..T, -responseFunction ħ (h 0) ρ₀ x (V 𝓔 s) (T - s)|
    ≤ 2 * ‖x‖ * (∫ s in (0 : ℝ)..T, ‖V 𝓔 s‖) ^ 2 / ħ ^ 2 at h1
  have h2 : |∫ s in (0 : ℝ)..T, -responseFunction ħ (h 0) ρ₀ x (V 𝓔 s) (T - s)|
      ≤ 2 * ‖x‖ / ħ * ∫ s in (0 : ℝ)..T, ‖V 𝓔 s‖ := by
    rw [← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
    refine norm_integral_le_of_norm_le hT (Eventually.of_forall fun s _ => ?_)
      ((continuous_const.mul hVc.norm).intervalIntegrable _ _)
    rw [norm_neg, Real.norm_eq_abs]
    have h6 := abs_responseFunction_le ħ (h 0) ρ₀ x (V 𝓔 s) (T - s)
    rw [abs_of_pos hħ] at h6
    refine h6.trans_eq ?_
    ring
  have h4 := abs_sub_abs_le_abs_sub ((tr (ρ 𝓔 T * x)).re - ρ₀.expectation x)
    (∫ s in (0 : ℝ)..T, -responseFunction ħ (h 0) ρ₀ x (V 𝓔 s) (T - s))
  have h5 : |(tr (ρ 𝓔 T * x)).re - ρ₀.expectation x| ≤ ‖x‖ * (K * |𝓔|) := by
    have h6 := pow_le_pow_left₀ hV0 h3 2
    have h7 : 2 * ‖x‖ * (∫ s in (0 : ℝ)..T, ‖V 𝓔 s‖) ^ 2 / ħ ^ 2
        ≤ 2 * ‖x‖ * (N ^ 2 * |𝓔|) / ħ ^ 2 := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h6.trans ?_)
        (mul_nonneg zero_le_two (norm_nonneg _))) (sq_nonneg _)
      rw [mul_pow, pow_two |𝓔|]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) h𝓔1) (sq_nonneg _)
    have h8 : 2 * ‖x‖ / ħ * ∫ s in (0 : ℝ)..T, ‖V 𝓔 s‖ ≤ 2 * ‖x‖ / ħ * (N * |𝓔|) :=
      mul_le_mul_of_nonneg_left h3 (div_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) hħ.le)
    have h9 : ‖x‖ * (K * |𝓔|) = 2 * ‖x‖ * (N ^ 2 * |𝓔|) / ħ ^ 2
        + 2 * ‖x‖ / ħ * (N * |𝓔|) := by
      rw [hK]
      ring
    linarith
  refine h5.trans ?_
  rw [Real.norm_eq_abs] at hXb
  refine (mul_le_mul_of_nonneg_right hXb (mul_nonneg hK0 (abs_nonneg _))).trans_eq ?_
  rw [← sq_abs 𝓔]
  ring

/-! ### The first limit -/

/-- **The first limit**: the derivative of the current of the exact solution with respect to the
field, at zero field. -/
theorem hasDerivAt_current (hħ : 0 < ħ) (hT : 0 ≤ T) :
    HasDerivAt (current hH e ħ η T k b c) (conductivityAt hH e ħ η T k b c) 0 := by
  unfold current conductivityAt
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun a _ => ?_)
  set ρ₀ := DensityOperator.ofState (bandState hH k a) with hρ₀
  set H₀ := shiftedHamiltonian hH k b 0 with hH₀
  set A := toOp (matrixDeriv b H k) with hA
  set g := momentumShift e ħ η T with hg
  have hgc : Continuous g := continuous_momentumShift e ħ η T
  have hsc : Continuous fun x => (shiftedHamiltonian hH k b x :
      EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_shifted hH k b x).continuousAt
  obtain ⟨C, M, hC0, hM0, htay⟩ := exists_taylor hH k b
  have hcomm := commute_bandState hH k b a
  set ρ := fun 𝓔 => evolve ħ (fun s => shiftedHamiltonian hH k b (𝓔 * g s)) ρ₀.op with hρ
  -- the velocity depends on the field as well
  set B := velocity hH k b c 0 with hB
  set X : ℝ → Observable (EuclideanSpace ℂ n) := fun 𝓔 => velocity hH k b c (𝓔 * g T) - B with hX
  set D := toOp (matrixDeriv b (matrixDeriv c H) k) with hD
  have hXd : HasDerivAt
      (fun 𝓔 => (X 𝓔 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)) (g T • D) 0 := by
    have h1 := hasDerivAt_velocity hH k b c ((0 : ℝ) * g T)
    have h2 := h1.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const (g T))
    rw [one_mul, zero_mul, zero_smul, add_zero] at h2
    exact (h2.sub_const (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
  have hX0 : (X 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) = 0 := by
    rw [hX]
    change ((velocity hH k b c (0 * g T) - B : Observable (EuclideanSpace ℂ n)) :
      EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) = 0
    rw [zero_mul, ← hB, sub_self, ZeroMemClass.coe_zero]
  set trρ : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((LinearMap.toContinuousLinearMap
      ((LinearMap.trace ℂ (EuclideanSpace ℂ n)).comp ((ContinuousLinearMap.coeLM ℂ).comp
        (LinearMap.mulLeft ℂ ρ₀.op)))).restrictScalars ℝ) with htrρ
  have htrρ' : ∀ Y, trρ Y = ρ₀.expectation Y := fun _ => rfl
  have hfirst : HasDerivAt
      (fun 𝓔 => ρ₀.expectation (X 𝓔 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
      (g T * ρ₀.expectation D) 0 := by
    have h := trρ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hXd
    rw [map_smul, smul_eq_mul, htrρ'] at h
    exact h
  -- the remaining part is of second order
  have hsecond := hasDerivAt_expectation_evolve_sub (h := shiftedHamiltonian hH k b) hsc hC0 hM0
    htay hcomm hgc hħ hT hXd hX0
  have hfixed := hasDerivAt_expectation_evolve (h := shiftedHamiltonian hH k b) hsc hC0 hM0
    htay hcomm hgc hħ hT B
  have htotal := hfixed.add (hsecond.add hfirst)
  refine (htotal.congr_of_eventuallyEq (Eventually.of_forall fun 𝓔 => ?_)).congr_deriv
    (by rw [zero_add, add_comm])
  have h1 : (velocity hH k b c (𝓔 * g T) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
      = B + X 𝓔 := by
    rw [hX]
    change _ = (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
      + (((velocity hH k b c (𝓔 * g T)) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) - B)
    abel
  have h2 : ∀ P Q R : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n,
      (tr (P * (Q + R))).re = (tr (P * Q)).re + (tr (P * R)).re := fun P Q R => by
    simp [tr, mul_add]
  change (tr (ρ 𝓔 T * _)).re = _
  rw [h1, h2]
  simp only [Pi.add_apply]
  ring

end PhysicsMath.StatisticalMechanics.LinearResponse
