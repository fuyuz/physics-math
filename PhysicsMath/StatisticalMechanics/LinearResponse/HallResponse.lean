module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhysicsMath.CondensedMatter.ChernInsulators.HallConductance
public import PhysicsMath.StatisticalMechanics.LinearResponse.Kubo

/-!
# The Hall conductance from linear response

Non-interacting electrons of charge `-e` in a two-dimensional crystal with the Bloch Hamiltonian
`H(k)`, at zero temperature, with a gap at the Fermi energy. A uniform electric field `𝓔` in the
direction `b` is switched on adiabatically from time `0`, `𝓔(s) = 𝓔 e^{η(s - T)}`. It is described
by the vector potential `a(s) = -∫₀ˢ 𝓔(r) dr`, so that the Hamiltonian at the momentum `k` is
`H(k + (e/ħ) a(s))`. Each electron that fills a state `|n⟩` of `H(k)` at time `0` evolves by the
von Neumann equation, and the current at time `T` in the direction `c` is
`-(e/ħ) ∑ₙ Tr (ρₙ(T) ∂_c H(k + (e/ħ) a(T)))`.

`σ_cb` is the coefficient of `𝓔` in this current, so `j_c = σ_cb 𝓔_b`.

## The limits, in this order and for each momentum `k`
1. the derivative at `𝓔 = 0`, of the exact solution, at fixed `η` and `T`;
2. `T → ∞`: the field has been switched on in the infinite past;
3. `η → 0⁺`: adiabatic switching.

In the last limit there remains a term `(e²/(ħ²η)) M_cb(k)` that diverges, where
`M_cb = ∂_c ∂_b ∑ₙ Eₙ(k)` is symmetric: it is the current of a static shift of the momentum. It
drops out of the antisymmetric part `σ_cb - σ_bc`, and its integral over the Brillouin zone
vanishes, so that the limit of `σ_cb(k) - (e²/(ħ²η)) M_cb(k)` integrates to the conductivity.
The limit `η → 0⁺` is taken before the integral over `k`; that the two may be exchanged is **not
proved** here.

## The result and its sign
`∫ d²k/(2π)² σ_xy = -σ` and `∫ d²k/(2π)² σ_yx = +σ`, where `σ` is `hallConductivity` of
`CondensedMatter/ChernInsulators/HallConductance.lean`. The formula taken as an input there
therefore is the conductivity `σ_yx` (current in `y`, field in `x`), or `-σ_xy`, with the convention
`j_c = σ_cb 𝓔_b`. The sign does not depend on the sign of the charge, which enters as its square.
The quantization is not affected.

## Physical assumptions
Non-interacting electrons, translation invariance, the von Neumann equation, coupling to the field
by `k ↦ k + (e/ħ) a`, and the filled states of `H(k)` as the initial state.

## Main definitions
- `current`: the current of the filled states at time `T`
- `conductivityAt`: its derivative in the field
- `adiabaticConductivity`: the limit `T → ∞`
- `staticResponse`: `M_cb`

## Main results
- `hasDerivAt_current`, `tendsto_conductivityAt`: the first two limits
- `tendsto_adiabaticConductivity_xy`, `tendsto_adiabaticConductivity_yx`: the third
- `tendsto_antisymm_adiabaticConductivity`: the antisymmetric part
- `integral_staticResponse`: the diverging term does not contribute
- `integral_hall_eq`: **the Hall conductance**

## Not covered
The thermodynamic limit (the integral over `k` is the definition of the current density), disorder,
interactions, finite temperature.

## References
- D. J. Thouless, M. Kohmoto, M. P. Nightingale, M. den Nijs, Phys. Rev. Lett. **49**, 405 (1982)
- D. Xiao, M.-C. Chang, Q. Niu, Rev. Mod. Phys. **82**, 1959 (2010), sections I and III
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

omit [DecidableEq n] in
private theorem expectation_zero (ρ : DensityOperator (EuclideanSpace ℂ n)) :
    ρ.expectation 0 = 0 := by simp [DensityOperator.expectation, tr]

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
  set V : ℝ → ℝ → Observable (EuclideanSpace ℂ n) := fun 𝓔 s =>
    shiftedHamiltonian hH k b (𝓔 * g s) - H₀ with hV
  have hHV : ∀ 𝓔, (fun s => shiftedHamiltonian hH k b (𝓔 * g s)) = fun s => H₀ + V 𝓔 s := by
    intro 𝓔
    funext s
    rw [hV]
    exact (add_sub_cancel _ _).symm
  have hsc : Continuous fun x => (shiftedHamiltonian hH k b x :
      EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_shifted hH k b x).continuousAt
  have hVc : ∀ 𝓔, Continuous fun s =>
      (V 𝓔 s : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := fun 𝓔 =>
    (hsc.comp (continuous_const.mul hgc)).sub continuous_const
  set ρ := fun 𝓔 => evolve ħ (fun s => shiftedHamiltonian hH k b (𝓔 * g s)) ρ₀.op with hρ
  have hsol : ∀ 𝓔, IsVonNeumannEvolution ħ (fun s => H₀ + V 𝓔 s) (ρ 𝓔) := fun 𝓔 => by
    rw [hρ]
    simp only [hHV]
    refine isVonNeumannEvolution_evolve ?_ hħ _
    simp only [AddSubgroup.coe_add]
    exact continuous_const.add (hVc 𝓔)
  have h0 : ∀ 𝓔, ρ 𝓔 0 = ρ₀.op := fun 𝓔 =>
    evolve_zero (hsc.comp (continuous_const.mul hgc)) _
  -- bounds on the shift
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hgc.continuousOn
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 ⟨le_rfl, hT⟩)
  obtain ⟨C, M, hC0, hM0, htay⟩ := exists_taylor hH k b
  have hsmall : ∀ᶠ 𝓔 : ℝ in 𝓝 0, |𝓔| * G ≤ 1 := by
    have : Tendsto (fun 𝓔 : ℝ => |𝓔| * G) (𝓝 0) (𝓝 0) := by
      have h : Tendsto (fun 𝓔 : ℝ => |𝓔| * G) (𝓝 0) (𝓝 (|0| * G)) :=
        (continuous_abs.tendsto 0).mul_const G
      rwa [abs_zero, zero_mul] at h
    exact this.eventually_le_const one_pos
  have hxs : ∀ 𝓔 : ℝ, |𝓔| * G ≤ 1 → ∀ s ∈ Icc 0 T, |𝓔 * g s| ≤ 1 ∧ |𝓔 * g s| ≤ |𝓔| * G := by
    intro 𝓔 h𝓔 s hs
    have h1 : |𝓔 * g s| ≤ |𝓔| * G := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa using hG s hs) (abs_nonneg _)
    exact ⟨h1.trans h𝓔, h1⟩
  have hVn : ∀ 𝓔 : ℝ, |𝓔| * G ≤ 1 → ∫ s in (0 : ℝ)..T,
      ‖(V 𝓔 s : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)‖ ≤ M * (|𝓔| * G) * T := by
    intro 𝓔 h𝓔
    have h1 := integral_mono_on hT ((hVc 𝓔).norm.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := M * (|𝓔| * G))) fun s hs => by
        have h2 := hxs 𝓔 h𝓔 s hs
        exact ((htay _ h2.1).2).trans (mul_le_mul_of_nonneg_left h2.2 hM0)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm T] at h1
    exact h1
  -- the response to the perturbation `V`
  have hχ : ∀ (B X : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (t : ℝ),
      |responseFunction ħ H₀ ρ₀ B X t| ≤ 2 * ‖X‖ * ‖B‖ / ħ := fun B X t => by
    have := abs_responseFunction_le ħ H₀ ρ₀ B X t
    rwa [abs_of_pos hħ] at this
  have hχc : ∀ (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
      (X : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n), Continuous X →
      Continuous fun s => responseFunction ħ H₀ ρ₀ B (X s) (T - s) := by
    intro B X hX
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
  have hresp : ∀ (B : Observable (EuclideanSpace ℂ n)) (𝓔 : ℝ),
      |(tr (ρ 𝓔 T * (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))).re
          - ρ₀.expectation (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
          - ∫ s in (0 : ℝ)..T, -responseFunction ħ H₀ ρ₀
            (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
            (V 𝓔 s : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (T - s)|
        ≤ 2 * ‖(B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)‖
          * (∫ s in (0 : ℝ)..T, ‖(V 𝓔 s : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)‖) ^ 2
          / ħ ^ 2 := fun B 𝓔 =>
    abs_expectation_sub_le (hVc 𝓔) (commute_bandState hH k b a) (hsol 𝓔) (h0 𝓔) B hT
  have hV0 : ∀ 𝓔 : ℝ, |𝓔| * G ≤ 1 → 0 ≤ ∫ s in (0 : ℝ)..T,
      ‖(V 𝓔 s : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)‖ := fun _ _ =>
    integral_nonneg hT fun _ _ => norm_nonneg _
  -- derivative of the expectation value of a fixed observable
  set L := fun B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n =>
    ∫ s in (0 : ℝ)..T, responseFunction ħ H₀ ρ₀ B A (T - s) * -g s with hL
  have hfixed : ∀ B : Observable (EuclideanSpace ℂ n),
      HasDerivAt (fun 𝓔 => (tr (ρ 𝓔 T * (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))).re)
        (L (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)) 0 := by
    intro B
    set b' := (B : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) with hb'
    set K := 2 * ‖b'‖ * (M * G * T) ^ 2 / ħ ^ 2 + 2 * (C * G ^ 2) * ‖b'‖ / ħ * T with hK
    have hest : ∀ᶠ 𝓔 : ℝ in 𝓝 0,
        |(tr (ρ 𝓔 T * b')).re - ρ₀.expectation b' - 𝓔 * L b'| ≤ K * 𝓔 ^ 2 := by
      filter_upwards [hsmall] with 𝓔 h𝓔
      set R := fun s => (V 𝓔 s : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
        - (𝓔 * g s) • A with hR
      have hRc : Continuous R := (hVc 𝓔).sub ((continuous_const.mul hgc).smul continuous_const)
      have hsplit : ∫ s in (0 : ℝ)..T, -responseFunction ħ H₀ ρ₀ b'
            (V 𝓔 s : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (T - s)
          = 𝓔 * L b' - ∫ s in (0 : ℝ)..T, responseFunction ħ H₀ ρ₀ b' (R s) (T - s) := by
        rw [hL]
        change _ = 𝓔 * (∫ s in (0 : ℝ)..T, responseFunction ħ H₀ ρ₀ b' A (T - s) * -g s) - _
        have i1 : IntervalIntegrable
            (fun s => 𝓔 * (responseFunction ħ H₀ ρ₀ b' A (T - s) * -g s)) volume 0 T :=
          (continuous_const.mul ((hχc b' (fun _ => A) continuous_const).mul
            hgc.neg)).intervalIntegrable _ _
        have i2 : IntervalIntegrable
            (fun s => responseFunction ħ H₀ ρ₀ b' (R s) (T - s)) volume 0 T :=
          (hχc b' R hRc).intervalIntegrable _ _
        rw [← intervalIntegral.integral_const_mul, ← integral_sub i1 i2]
        refine integral_congr fun s _ => ?_
        have h1 : (V 𝓔 s : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
            = (𝓔 * g s) • A + R s := (add_sub_cancel _ _).symm
        change -responseFunction ħ H₀ ρ₀ b' _ (T - s) = _
        rw [h1, responseFunction_add_right, responseFunction_smul_right]
        ring
      have hRn : |∫ s in (0 : ℝ)..T, responseFunction ħ H₀ ρ₀ b' (R s) (T - s)|
          ≤ 2 * (C * G ^ 2) * ‖b'‖ / ħ * T * 𝓔 ^ 2 := by
        have h1 : ∀ s ∈ Ι (0 : ℝ) T, ‖responseFunction ħ H₀ ρ₀ b' (R s) (T - s)‖
            ≤ 2 * (C * G ^ 2 * 𝓔 ^ 2) * ‖b'‖ / ħ := by
          intro s hs
          rw [uIoc_of_le hT] at hs
          have hs' : s ∈ Icc 0 T := Ioc_subset_Icc_self hs
          have h2 := hxs 𝓔 h𝓔 s hs'
          have h3 : ‖R s‖ ≤ C * G ^ 2 * 𝓔 ^ 2 := by
            refine ((htay _ h2.1).1).trans ?_
            have h4 : (𝓔 * g s) ^ 2 ≤ (|𝓔| * G) ^ 2 :=
              sq_le_sq' (abs_le.1 h2.2).1 (abs_le.1 h2.2).2
            rw [mul_pow |𝓔|, sq_abs] at h4
            refine (mul_le_mul_of_nonneg_left h4 hC0).trans_eq ?_
            ring
          refine (hχ _ _ _).trans ?_
          gcongr
        have h5 := norm_integral_le_of_norm_le_const h1
        rw [sub_zero, abs_of_nonneg hT, Real.norm_eq_abs] at h5
        refine h5.trans_eq ?_
        ring
      have h6 := hresp B 𝓔
      rw [← hb', hsplit] at h6
      have h7 : 2 * ‖b'‖ * (∫ s in (0 : ℝ)..T,
            ‖(V 𝓔 s : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)‖) ^ 2 / ħ ^ 2
          ≤ 2 * ‖b'‖ * (M * G * T) ^ 2 / ħ ^ 2 * 𝓔 ^ 2 := by
        have h8 := pow_le_pow_left₀ (hV0 𝓔 h𝓔) (hVn 𝓔 h𝓔) 2
        have h9 : (M * (|𝓔| * G) * T) ^ 2 = (M * G * T) ^ 2 * 𝓔 ^ 2 := by
          rw [← sq_abs 𝓔]
          ring
        rw [h9] at h8
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h8
          (mul_nonneg zero_le_two (norm_nonneg _))) (sq_nonneg _)).trans_eq ?_
        ring
      have h10 := abs_sub_le ((tr (ρ 𝓔 T * b')).re - ρ₀.expectation b' - 𝓔 * L b')
        (-∫ s in (0 : ℝ)..T, responseFunction ħ H₀ ρ₀ b' (R s) (T - s)) 0
      rw [sub_zero, sub_zero, abs_neg] at h10
      have h11 : (tr (ρ 𝓔 T * b')).re - ρ₀.expectation b' - 𝓔 * L b'
            - -∫ s in (0 : ℝ)..T, responseFunction ħ H₀ ρ₀ b' (R s) (T - s)
          = (tr (ρ 𝓔 T * b')).re - ρ₀.expectation b'
            - (𝓔 * L b' - ∫ s in (0 : ℝ)..T, responseFunction ħ H₀ ρ₀ b' (R s) (T - s)) := by
        ring
      rw [h11] at h10
      refine h10.trans ((add_le_add (h6.trans h7) hRn).trans_eq ?_)
      rw [hK]
      ring
    have hzero : (tr (ρ 0 T * b')).re = ρ₀.expectation b' := by
      have := hest.self_of_nhds
      rw [zero_mul, sub_zero, zero_pow two_ne_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at this
      exact this
    refine hasDerivAt_of_eventually_abs_sub_le_sq (K := K) ?_
    simpa only [hzero] using hest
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
  have hsecond : HasDerivAt (fun 𝓔 =>
      (tr (ρ 𝓔 T * (X 𝓔 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))).re
        - ρ₀.expectation (X 𝓔 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)) 0 0 := by
    have hXO : (fun 𝓔 => (X 𝓔 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n))
        =O[𝓝 0] fun 𝓔 : ℝ => 𝓔 := by
      have := hXd.isBigO_sub
      simpa only [hX0, sub_zero] using this
    obtain ⟨c₁, hc₁, hXc⟩ := hXO.exists_pos
    set K := 2 * (M * G * T) ^ 2 / ħ ^ 2 + 2 * (M * G * T) / ħ with hK
    have hK0 : 0 ≤ K := by positivity
    refine hasDerivAt_of_eventually_abs_sub_le_sq (K := K * c₁) ?_
    have hsmall' : ∀ᶠ 𝓔 : ℝ in 𝓝 0, |𝓔| ≤ 1 := by
      have : Tendsto (fun 𝓔 : ℝ => |𝓔|) (𝓝 0) (𝓝 0) := by
        simpa using continuous_abs.tendsto (0 : ℝ)
      exact this.eventually_le_const one_pos
    filter_upwards [hsmall, hsmall', hXc.bound] with 𝓔 h𝓔 h𝓔1 hXb
    have htr0 : (tr (0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)).re = 0 := by simp [tr]
    rw [hX0, mul_zero, htr0, expectation_zero, sub_self, sub_zero, mul_zero, sub_zero]
    set x := (X 𝓔 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) with hx
    have h1 := hresp (X 𝓔) 𝓔
    rw [← hx] at h1
    have h2 : |∫ s in (0 : ℝ)..T, -responseFunction ħ H₀ ρ₀ x
        (V 𝓔 s : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (T - s)|
        ≤ 2 * ‖x‖ / ħ * ∫ s in (0 : ℝ)..T,
          ‖(V 𝓔 s : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)‖ := by
      rw [← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
      refine norm_integral_le_of_norm_le hT (Eventually.of_forall fun s _ => ?_)
        ((continuous_const.mul (hVc 𝓔).norm).intervalIntegrable _ _)
      rw [norm_neg, Real.norm_eq_abs]
      refine (hχ _ _ _).trans_eq ?_
      ring
    have h3 : ∫ s in (0 : ℝ)..T, ‖(V 𝓔 s : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)‖
        ≤ M * G * T * |𝓔| := (hVn 𝓔 h𝓔).trans_eq (by ring)
    have h4 := abs_sub_abs_le_abs_sub
      ((tr (ρ 𝓔 T * x)).re - ρ₀.expectation x)
      (∫ s in (0 : ℝ)..T, -responseFunction ħ H₀ ρ₀ x
        (V 𝓔 s : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (T - s))
    have h5 : |(tr (ρ 𝓔 T * x)).re - ρ₀.expectation x| ≤ ‖x‖ * (K * |𝓔|) := by
      have h6 := pow_le_pow_left₀ (hV0 𝓔 h𝓔) h3 2
      have h7 : 2 * ‖x‖ * (∫ s in (0 : ℝ)..T,
            ‖(V 𝓔 s : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)‖) ^ 2 / ħ ^ 2
          ≤ 2 * ‖x‖ * ((M * G * T) ^ 2 * |𝓔|) / ħ ^ 2 := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h6.trans ?_)
          (mul_nonneg zero_le_two (norm_nonneg _))) (sq_nonneg _)
        rw [mul_pow, pow_two |𝓔|]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) h𝓔1) (sq_nonneg _)
      have h8 : 2 * ‖x‖ / ħ * ∫ s in (0 : ℝ)..T,
            ‖(V 𝓔 s : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)‖
          ≤ 2 * ‖x‖ / ħ * (M * G * T * |𝓔|) :=
        mul_le_mul_of_nonneg_left h3 (div_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) hħ.le)
      have h9 : ‖x‖ * (K * |𝓔|) = 2 * ‖x‖ * ((M * G * T) ^ 2 * |𝓔|) / ħ ^ 2
          + 2 * ‖x‖ / ħ * (M * G * T * |𝓔|) := by
        rw [hK]
        ring
      linarith
    refine h5.trans ?_
    rw [Real.norm_eq_abs] at hXb
    refine (mul_le_mul_of_nonneg_right hXb (mul_nonneg hK0 (abs_nonneg _))).trans_eq ?_
    rw [← sq_abs 𝓔]
    ring
  have htotal := (hfixed B).add (hsecond.add hfirst)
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

/-! ### Second limit: the field was switched on in the infinite past -/

/-- The matrix element `⟨a|M|a'⟩` between eigenstates of `H(k)`. -/
noncomputable def bandElem (M : Matrix n n ℂ) (a a' : n) : ℂ :=
  ((hH.eigenvectors k)ᴴ * M * hH.eigenvectors k) a a'

/-- The frequency `(E_{a'} - E_a)/ħ`. -/
noncomputable def bandFrequency (a a' : n) : ℝ := (bandEnergy hH k a' - bandEnergy hH k a) / ħ

/-- `⟨a|∂_b H|a'⟩⟨a'|∂_c H|a⟩`. -/
noncomputable def bandProduct (a a' : n) : ℂ :=
  bandElem hH k (matrixDeriv b H k) a a' * bandElem hH k (matrixDeriv c H k) a' a

/-- **The conductivity for a field that is switched on adiabatically** from the infinite past. -/
noncomputable def adiabaticConductivity (η : ℝ) : ℝ :=
  -(e / ħ) * (-(e / (ħ * η)) * ∑ a ∈ hH.filled k,
      (bandElem hH k (matrixDeriv b (matrixDeriv c H) k) a a).re
    + e / (ħ * η) * (2 / ħ) * ∑ a ∈ hH.filled k, ∑ a' ∈ (hH.filled k)ᶜ,
      (bandProduct hH k b c a a'
        / ((η : ℂ) - Complex.I * bandFrequency hH ħ k a a')).im)

private theorem bandElem_eq (M : Matrix n n ℂ) (a a' : n) :
    bandElem hH k M a a' = ⟪(bandState hH k a).vec, toOp M (bandState hH k a').vec⟫_ℂ := by
  rw [bandElem, IsGappedHamiltonian.eigenvectors, bandState, bandState]
  change _ = ⟪(hH.isHermitian k).eigenvectorBasis a,
    toOp M ((hH.isHermitian k).eigenvectorBasis a')⟫_ℂ
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, Matrix.mul_assoc,
    Matrix.mul_apply, dotProduct_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.mul_apply]
  simp [Matrix.mulVec, dotProduct, Matrix.IsHermitian.eigenvectorUnitary_apply]

/-- The response of the filled state `a` as a sum over all states. -/
private theorem responseFunction_band (a : n) (t : ℝ) :
    responseFunction ħ (shiftedHamiltonian hH k b 0)
        (DensityOperator.ofState (bandState hH k a))
        (velocity hH k b c 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
        (toOp (matrixDeriv b H k)) t
      = 2 / ħ * ∑ a', (bandProduct hH k b c a a'
        * Complex.exp (Complex.I * bandFrequency hH ħ k a a' * t)).im := by
  set H₀ := shiftedHamiltonian hH k b 0 with hH₀
  set B := (velocity hH k b c 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) with hB
  set A := toOp (matrixDeriv b H k) with hA
  set ψ := (hH.isHermitian k).eigenvectorBasis with hψ
  have hvec : ∀ a, (bandState hH k a).vec = ψ a := fun _ => rfl
  have hBc : B = toOp (matrixDeriv c H k) := by
    rw [hB]
    change toOp (matrixDeriv c H (k + (0 : ℝ) • b)) = _
    rw [zero_smul, add_zero]
  have hBa : ∀ a a', ⟪ψ a, B (ψ a')⟫_ℂ = bandElem hH k (matrixDeriv c H k) a a' :=
    fun a a' => by rw [bandElem_eq, hvec, hvec, hBc]
  have hAa : ∀ a a', ⟪ψ a, A (ψ a')⟫_ℂ = bandElem hH k (matrixDeriv b H k) a a' :=
    fun a a' => by rw [bandElem_eq, hvec, hvec, hA]
  have heig : ∀ a, (H₀ : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (ψ a)
      = (bandEnergy hH k a : ℂ) • ψ a := by
    intro a
    have h1 := (hH.isHermitian k).mulVec_eigenvectorBasis a
    refine (WithLp.ofLp_injective 2) ?_
    have h2 : ((H₀ : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (ψ a)).ofLp
        = H k *ᵥ (ψ a).ofLp := by
      rw [hH₀]
      change (toOp (H (k + (0 : ℝ) • b)) (ψ a)).ofLp = _
      rw [zero_smul, add_zero]
      exact Matrix.ofLp_toEuclideanCLM _ _
    rw [h2, WithLp.ofLp_smul, Complex.coe_smul]
    exact h1
  -- matrix elements of the freely evolved velocity
  have hexp : ∀ (z : ℂ) a, NormedSpace.exp
      (z • (H₀ : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)) (ψ a)
      = Complex.exp (z * bandEnergy hH k a) • ψ a := fun z a =>
    exp_apply_of_apply_eq_smul (by rw [smul_apply, heig, smul_smul])
  have hBt : ∀ a a', ⟪ψ a, freeEvolution ħ H₀ t B (ψ a')⟫_ℂ
      = Complex.exp (Complex.I * t / ħ * ((bandEnergy hH k a : ℂ) - bandEnergy hH k a'))
        * ⟪ψ a, B (ψ a')⟫_ℂ := by
    intro a a'
    rw [freeEvolution, mul_apply_eq_comp, mul_apply_eq_comp, hexp, map_smul, map_smul,
      inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, star_exp_free, hexp, inner_smul_left,
      ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [map_mul, map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_ofReal]
    ring
  have hsum : ∀ (X Y : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) (a : n),
      ⟪ψ a, (X * Y) (ψ a)⟫_ℂ = ∑ a', ⟪ψ a, X (ψ a')⟫_ℂ * ⟪ψ a', Y (ψ a)⟫_ℂ := by
    intro X Y a
    rw [mul_apply_eq_comp]
    conv_lhs => rw [← ψ.sum_repr' (Y (ψ a))]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [map_smul, inner_smul_right, mul_comm]
  have htr : tr ((DensityOperator.ofState (bandState hH k a)).op * ⁅freeEvolution ħ H₀ t B, A⁆)
      = ∑ a', (conj (bandProduct hH k b c a a'
          * Complex.exp (Complex.I * bandFrequency hH ħ k a a' * t))
        - bandProduct hH k b c a a'
          * Complex.exp (Complex.I * bandFrequency hH ħ k a a' * t)) := by
    rw [DensityOperator.tr_ofState_mul, hvec, Ring.lie_def, sub_apply, inner_sub_right, hsum,
      hsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a' _ => ?_
    have hBs : (matrixDeriv c H k).IsHermitian := isHermitian_matrixDeriv hH.isHermitian _ _
      fun i j => (hH.smooth _).differentiableAt two_ne_zero i j
    have hAs : (matrixDeriv b H k).IsHermitian := isHermitian_matrixDeriv hH.isHermitian _ _
      fun i j => (hH.smooth _).differentiableAt two_ne_zero i j
    have hconj : ∀ M : Matrix n n ℂ, M.IsHermitian → ∀ a a',
        conj (bandElem hH k M a a') = bandElem hH k M a' a := fun M hM a a' =>
      (Matrix.isHermitian_conjTranspose_mul_mul (hH.eigenvectors k) hM).apply a' a
    rw [hBt, hBt, hBa, hBa, hAa, hAa]
    have hph : conj (Complex.exp (Complex.I * bandFrequency hH ħ k a a' * t))
        = Complex.exp (Complex.I * t / ħ * ((bandEnergy hH k a : ℂ) - bandEnergy hH k a')) := by
      rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_ofReal, bandFrequency]
      congr 1
      push_cast
      ring
    have hph' : Complex.exp (Complex.I * t / ħ
          * ((bandEnergy hH k a' : ℂ) - bandEnergy hH k a))
        = Complex.exp (Complex.I * bandFrequency hH ħ k a a' * t) := by
      rw [bandFrequency]
      congr 1
      push_cast
      ring
    rw [bandProduct, map_mul, map_mul, hconj _ hAs, hconj _ hBs, hph, hph']
    ring
  have hr : ∀ z : ℂ, (Complex.I / ħ * (conj z - z)).re = 2 / ħ * z.im := by
    intro z
    have h : conj z - z = ((-(2 * z.im) : ℝ) : ℂ) * Complex.I := by
      refine Complex.ext ?_ ?_
      · simp
      · simp
        ring
    rw [h]
    have h2 : Complex.I / ħ * (((-(2 * z.im) : ℝ) : ℂ) * Complex.I)
        = ((2 / ħ * z.im : ℝ) : ℂ) := by
      push_cast
      linear_combination (-(2 * (z.im : ℂ) / ħ)) * Complex.I_sq
    rw [h2, Complex.ofReal_re]
  rw [responseFunction, htr, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a' _ => hr _

/-- `∫₀ᵀ (e^{-ηt} - e^{-ηT}) e^{iΩt} dt → 1/(η - iΩ)`. -/
private theorem tendsto_switching_integral {η Ω : ℝ} (hη : 0 < η) (hΩ : Ω ≠ 0) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T,
        ((Real.exp (-(η * t)) - Real.exp (-(η * T)) : ℝ) : ℂ) * Complex.exp (Complex.I * Ω * t))
      atTop (𝓝 (((η : ℂ) - Complex.I * Ω)⁻¹)) := by
  set z : ℂ := Complex.I * Ω - η with hz
  have hz0 : z ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp [hz] at this
    exact hη.ne' this
  have hw0 : Complex.I * (Ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hΩ)
  have hdecay : Tendsto (fun T : ℝ => Real.exp (-(η * T))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hη)
  have hval : ∀ T : ℝ, (∫ t in (0 : ℝ)..T,
        ((Real.exp (-(η * t)) - Real.exp (-(η * T)) : ℝ) : ℂ) * Complex.exp (Complex.I * Ω * t))
      = (Complex.exp (z * T) - 1) / z
        - (Real.exp (-(η * T)) : ℂ) * ((Complex.exp (Complex.I * Ω * T) - 1)
          / (Complex.I * Ω)) := by
    intro T
    have h : ∀ t : ℝ, ((Real.exp (-(η * t)) - Real.exp (-(η * T)) : ℝ) : ℂ)
          * Complex.exp (Complex.I * Ω * t)
        = Complex.exp (z * t) - (Real.exp (-(η * T)) : ℂ) * Complex.exp (Complex.I * Ω * t) := by
      intro t
      have h1 : Complex.exp (z * t)
          = (Real.exp (-(η * t)) : ℂ) * Complex.exp (Complex.I * Ω * t) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add, hz]
        congr 1
        push_cast
        ring
      rw [h1, Complex.ofReal_sub, sub_mul]
    simp only [h]
    rw [integral_sub ((by fun_prop : Continuous fun t : ℝ =>
        Complex.exp (z * t)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => (Real.exp (-(η * T)) : ℂ)
        * Complex.exp (Complex.I * Ω * t)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_exp_mul_complex hz0,
      integral_exp_mul_complex hw0]
    simp
  simp only [hval]
  have h1 : Tendsto (fun T : ℝ => Complex.exp (z * T)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine hdecay.congr fun T => ?_
    rw [Complex.norm_exp]
    congr 1
    simp [hz]
  have h2 : Tendsto (fun T : ℝ => (Real.exp (-(η * T)) : ℂ)
      * ((Complex.exp (Complex.I * Ω * T) - 1) / (Complex.I * Ω))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun T => Real.exp (-(η * T)) * (2 / |Ω|)) (fun T => ?_)
      (by simpa using hdecay.mul_const (2 / |Ω|))
    rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (abs_nonneg _))
      (Real.exp_pos _).le
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp, norm_one]
    have : (Complex.I * (Ω : ℂ) * (T : ℂ)).re = 0 := by simp
    rw [this, Real.exp_zero]
    norm_num
  have h3 := ((h1.sub_const 1).div_const z).sub h2
  have h4 : (0 - 1) / z - 0 = ((η : ℂ) - Complex.I * Ω)⁻¹ := by
    rw [sub_zero, zero_sub, neg_div, one_div, ← inv_neg, hz, neg_sub]
  rwa [h4] at h3

/-- The frequencies between filled and empty states do not vanish. -/
theorem bandFrequency_ne_zero (hħ : ħ ≠ 0) {a a' : n} (ha : a ∈ hH.filled k)
    (ha' : a' ∈ (hH.filled k)ᶜ) : bandFrequency hH ħ k a a' ≠ 0 := by
  have h := (hH.isEigenbasis k).gap a ha a' (Finset.mem_compl.1 ha')
  exact div_ne_zero (sub_ne_zero.2 h.symm) hħ

/-- **The second limit**: `σ_cb(η, T) → σ_cb(η)` as `T → ∞`. -/
theorem tendsto_conductivityAt (hħ : ħ ≠ 0) (hη : 0 < η) :
    Tendsto (fun T => conductivityAt hH e ħ η T k b c) atTop
      (𝓝 (adiabaticConductivity hH e ħ k b c η)) := by
  set S := hH.filled k with hS
  set w := bandFrequency hH ħ k with hw
  set α := bandProduct hH k b c with hα
  set I := fun (Ω T : ℝ) => ∫ t in (0 : ℝ)..T,
    ((Real.exp (-(η * t)) - Real.exp (-(η * T)) : ℝ) : ℂ) * Complex.exp (Complex.I * Ω * t) with hI
  have hdiag : ∀ a, (DensityOperator.ofState (bandState hH k a)).expectation
        (toOp (matrixDeriv b (matrixDeriv c H) k))
      = (bandElem hH k (matrixDeriv b (matrixDeriv c H) k) a a).re := fun a => by
    rw [DensityOperator.expectation, DensityOperator.tr_ofState_mul, bandElem_eq]
  -- the time integral
  have hint : ∀ T a, (∫ s in (0 : ℝ)..T,
        responseFunction ħ (shiftedHamiltonian hH k b 0)
          (DensityOperator.ofState (bandState hH k a))
          (velocity hH k b c 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
          (toOp (matrixDeriv b H k)) (T - s) * -momentumShift e ħ η T s)
      = e / (ħ * η) * (2 / ħ) * ∑ a', (α a a' * I (w a a') T).im := by
    intro T a
    set F := fun t : ℝ => ∑ a', ((α a a' * Complex.exp (Complex.I * w a a' * t)).im
      * (Real.exp (-(η * t)) - Real.exp (-(η * T)))) with hF
    have h1 : ∀ s : ℝ, responseFunction ħ (shiftedHamiltonian hH k b 0)
          (DensityOperator.ofState (bandState hH k a))
          (velocity hH k b c 0 : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)
          (toOp (matrixDeriv b H k)) (T - s) * -momentumShift e ħ η T s
        = e / (ħ * η) * (2 / ħ) * F (T - s) := by
      intro s
      have h2 : -momentumShift e ħ η T s
          = e / (ħ * η) * (Real.exp (-(η * (T - s))) - Real.exp (-(η * T))) := by
        rw [momentumShift, neg_mul, neg_neg]
        congr 3
        ring_nf
      rw [responseFunction_band, h2, hF]
      change _ = _ * ∑ a', _
      rw [← Finset.sum_mul, ← hα, ← hw]
      ring
    simp only [h1]
    rw [intervalIntegral.integral_const_mul, integral_comp_sub_left F T, sub_self, sub_zero, hF,
      integral_finsetSum fun a' _ => (by fun_prop : Continuous fun t : ℝ =>
        (α a a' * Complex.exp (Complex.I * w a a' * t)).im
          * (Real.exp (-(η * t)) - Real.exp (-(η * T)))).intervalIntegrable _ _]
    congr 1
    refine Finset.sum_congr rfl fun a' _ => ?_
    have h3 : ∀ t : ℝ, (α a a' * Complex.exp (Complex.I * w a a' * t)).im
          * (Real.exp (-(η * t)) - Real.exp (-(η * T)))
        = Complex.imCLM (α a a' * (((Real.exp (-(η * t)) - Real.exp (-(η * T)) : ℝ) : ℂ)
          * Complex.exp (Complex.I * w a a' * t))) := by
      intro t
      rw [Complex.imCLM_apply, mul_left_comm, Complex.im_ofReal_mul, mul_comm]
    simp only [h3]
    rw [Complex.imCLM.intervalIntegral_comp_comm ((by fun_prop : Continuous fun t : ℝ =>
        α a a' * (((Real.exp (-(η * t)) - Real.exp (-(η * T)) : ℝ) : ℂ)
          * Complex.exp (Complex.I * w a a' * t))).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, Complex.imCLM_apply]
  -- the pairs of filled states cancel
  have hcancel : ∀ T, ∑ a ∈ S, ∑ a', (α a a' * I (w a a') T).im
      = ∑ a ∈ S, ∑ a' ∈ Sᶜ, (α a a' * I (w a a') T).im := by
    intro T
    have h1 : ∀ a a', (α a' a * I (w a' a) T).im = -(α a a' * I (w a a') T).im := by
      intro a a'
      have hHerm : ∀ d : ℝ × ℝ, (matrixDeriv d H k).IsHermitian := fun d =>
        isHermitian_matrixDeriv hH.isHermitian _ _
          fun i j => (hH.smooth _).differentiableAt two_ne_zero i j
      have hconj : ∀ d a a', conj (bandElem hH k (matrixDeriv d H k) a a')
          = bandElem hH k (matrixDeriv d H k) a' a := fun d a a' =>
        (Matrix.isHermitian_conjTranspose_mul_mul (hH.eigenvectors k) (hHerm d)).apply a' a
      have h2 : α a' a = conj (α a a') := by
        rw [hα, bandProduct, bandProduct, map_mul, hconj, hconj]
      have h3 : w a' a = -w a a' := by
        rw [hw, bandFrequency, bandFrequency]
        ring
      have h4 : I (-w a a') T = conj (I (w a a') T) := by
        rw [hI]
        simp only
        rw [intervalIntegral_eq_integral_uIoc, intervalIntegral_eq_integral_uIoc,
          Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj]
        congr 2
        funext t
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
          Complex.conj_ofReal, Complex.conj_ofReal]
        push_cast
        ring_nf
      rw [h2, h3, h4, ← map_mul, Complex.conj_im]
    have h5 : ∑ a ∈ S, ∑ a' ∈ S, (α a a' * I (w a a') T).im = 0 := by
      have h6 : ∑ a ∈ S, ∑ a' ∈ S, (α a a' * I (w a a') T).im
          = -∑ a ∈ S, ∑ a' ∈ S, (α a a' * I (w a a') T).im := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a' _ => h1 a a'
      linarith
    have h7 : ∀ a, ∑ a', (α a a' * I (w a a') T).im
        = ∑ a' ∈ S, (α a a' * I (w a a') T).im + ∑ a' ∈ Sᶜ, (α a a' * I (w a a') T).im :=
      fun a => (Finset.sum_add_sum_compl S _).symm
    simp only [h7, Finset.sum_add_distrib, h5, zero_add]
  have hform : ∀ T, conductivityAt hH e ħ η T k b c
      = -(e / ħ) * (momentumShift e ħ η T T
          * (∑ a ∈ S, (bandElem hH k (matrixDeriv b (matrixDeriv c H) k) a a).re)
        + e / (ħ * η) * (2 / ħ) * ∑ a ∈ S, ∑ a' ∈ Sᶜ, (α a a' * I (w a a') T).im) := by
    intro T
    rw [conductivityAt, ← hS, ← hcancel, Finset.sum_add_distrib, Finset.mul_sum S, Finset.mul_sum S]
    simp only [hdiag, hint]
  simp only [hform]
  unfold adiabaticConductivity
  rw [← hS, ← hα, ← hw]
  have hshift : Tendsto (fun T => momentumShift e ħ η T T) atTop (𝓝 (-(e / (ħ * η)))) := by
    have hdecay : Tendsto (fun T : ℝ => Real.exp (-(η * T))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hη)
    have h := (hdecay.const_sub 1).const_mul (-(e / (ħ * η)))
    rw [sub_zero, mul_one] at h
    refine h.congr fun T => ?_
    rw [momentumShift, sub_self, mul_zero, Real.exp_zero]
  refine ((hshift.mul_const _).add (Tendsto.const_mul _ ?_)).const_mul _
  refine tendsto_finsetSum _ fun a ha => tendsto_finsetSum _ fun a' ha' => ?_
  have h := (tendsto_switching_integral hη
    (bandFrequency_ne_zero hH ħ k hħ ha ha')).const_mul (α a a')
  rw [← div_eq_mul_inv] at h
  exact (Complex.continuous_im.tendsto _).comp h

/-! ### Third limit: adiabatic switching -/

/-- The **static response** `M_cb = ∑ₐ ⟨a|∂_b∂_c H|a⟩ - 2 ∑ Re (⟨a|∂_b H|a'⟩⟨a'|∂_c H|a⟩) /
(E_{a'} - E_a)`: by second order perturbation theory the second derivative of the energy of the
filled states. -/
noncomputable def staticResponse : ℝ :=
  ∑ a ∈ hH.filled k, (bandElem hH k (matrixDeriv b (matrixDeriv c H) k) a a).re
    - 2 * ∑ a ∈ hH.filled k, ∑ a' ∈ (hH.filled k)ᶜ,
      (bandProduct hH k b c a a').re / (bandEnergy hH k a' - bandEnergy hH k a)

/-- The limit of `σ_cb(η) - (e²/(ħ²η)) M_cb`. -/
theorem tendsto_adiabaticConductivity_sub (hħ : ħ ≠ 0) :
    Tendsto (fun η => adiabaticConductivity hH e ħ k b c η
        - e ^ 2 / (ħ ^ 2 * η) * staticResponse hH k b c) (𝓝[>] 0)
      (𝓝 (-(2 * e ^ 2 / ħ ^ 3) * ∑ a ∈ hH.filled k, ∑ a' ∈ (hH.filled k)ᶜ,
        (bandProduct hH k b c a a').im / bandFrequency hH ħ k a a' ^ 2)) := by
  set S := hH.filled k with hS
  set w := bandFrequency hH ħ k with hw
  set α := bandProduct hH k b c with hα
  set F := fun η : ℝ => -(2 * e ^ 2 / ħ ^ 3) * ∑ a ∈ S, ∑ a' ∈ Sᶜ,
    ((α a a').im / (η ^ 2 + w a a' ^ 2)
      - η * (α a a').re / (w a a' * (η ^ 2 + w a a' ^ 2))) with hF
  have hw0 : ∀ a ∈ S, ∀ a' ∈ Sᶜ, w a a' ≠ 0 := fun a ha a' ha' =>
    bandFrequency_ne_zero hH ħ k hħ ha ha'
  have hlim : Tendsto F (𝓝 0) (𝓝 (-(2 * e ^ 2 / ħ ^ 3)
      * ∑ a ∈ S, ∑ a' ∈ Sᶜ, (α a a').im / w a a' ^ 2)) := by
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun a ha => tendsto_finsetSum _
      fun a' ha' => ?_)
    have h0 := hw0 a ha a' ha'
    have h1 : ContinuousAt (fun η : ℝ => (α a a').im / (η ^ 2 + w a a' ^ 2)
        - η * (α a a').re / (w a a' * (η ^ 2 + w a a' ^ 2))) 0 := by
      have hne : (0 : ℝ) ^ 2 + w a a' ^ 2 ≠ 0 := by
        rw [zero_pow two_ne_zero, zero_add]
        exact pow_ne_zero 2 h0
      have d1 : ContinuousAt (fun η : ℝ => η ^ 2 + w a a' ^ 2) 0 := by fun_prop
      exact (continuousAt_const.div d1 hne).sub
        ((continuousAt_id.mul continuousAt_const).div (continuousAt_const.mul d1)
          (mul_ne_zero h0 hne))
    have h2 := h1.tendsto
    simpa using h2
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  refine eventually_nhdsWithin_of_forall fun η (hη : 0 < η) => ?_
  have hterm : ∀ a ∈ S, ∀ a' ∈ Sᶜ,
      (α a a' / ((η : ℂ) - Complex.I * w a a')).im
        = η * ((α a a').im / (η ^ 2 + w a a' ^ 2)
          - η * (α a a').re / (w a a' * (η ^ 2 + w a a' ^ 2)))
          + (α a a').re / w a a' := by
    intro a ha a' ha'
    have h0 := hw0 a ha a' ha'
    have h1 : η ^ 2 + w a a' ^ 2 ≠ 0 := by positivity
    have hn : Complex.normSq ((η : ℂ) - Complex.I * w a a') = η ^ 2 + w a a' ^ 2 := by
      simp [Complex.normSq_apply, pow_two]
    rw [Complex.div_im, hn]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    field_simp
    ring
  have henergy : ∀ a ∈ S, ∀ a' ∈ Sᶜ,
      (α a a').re / (bandEnergy hH k a' - bandEnergy hH k a) = (α a a').re / w a a' / ħ := by
    intro a ha a' ha'
    rw [hw, bandFrequency]
    field_simp
  have h1 : ∑ a ∈ S, ∑ a' ∈ Sᶜ, (α a a' / ((η : ℂ) - Complex.I * w a a')).im
      = η * (∑ a ∈ S, ∑ a' ∈ Sᶜ, ((α a a').im / (η ^ 2 + w a a' ^ 2)
          - η * (α a a').re / (w a a' * (η ^ 2 + w a a' ^ 2))))
        + ∑ a ∈ S, ∑ a' ∈ Sᶜ, (α a a').re / w a a' := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a' ha' => hterm a ha a' ha'
  have h2 : ∑ a ∈ S, ∑ a' ∈ Sᶜ, (α a a').re / (bandEnergy hH k a' - bandEnergy hH k a)
      = (∑ a ∈ S, ∑ a' ∈ Sᶜ, (α a a').re / w a a') / ħ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun a' ha' => henergy a ha a' ha'
  have hη0 := hη.ne'
  unfold adiabaticConductivity staticResponse
  rw [← hS, ← hα, ← hw]
  beta_reduce
  change -(2 * e ^ 2 / ħ ^ 3) * _ = _
  rw [h1, h2]
  field_simp
  ring

/-- The static response is symmetric in the directions of the current and of the field. -/
theorem staticResponse_comm : staticResponse hH k b c = staticResponse hH k c b := by
  have h1 : matrixDeriv b (matrixDeriv c H) k = matrixDeriv c (matrixDeriv b H) k :=
    matrixDeriv_comm (hH.smooth k)
  have hHerm : ∀ d : ℝ × ℝ, (matrixDeriv d H k).IsHermitian := fun d =>
    isHermitian_matrixDeriv hH.isHermitian _ _
      fun i j => (hH.smooth _).differentiableAt two_ne_zero i j
  have hconj : ∀ d a a', conj (bandElem hH k (matrixDeriv d H k) a a')
      = bandElem hH k (matrixDeriv d H k) a' a := fun d a a' =>
    (Matrix.isHermitian_conjTranspose_mul_mul (hH.eigenvectors k) (hHerm d)).apply a' a
  have h2 : ∀ a a', (bandProduct hH k b c a a').re = (bandProduct hH k c b a a').re := by
    intro a a'
    have : bandProduct hH k c b a a' = conj (bandProduct hH k b c a a') := by
      rw [bandProduct, bandProduct, map_mul, hconj, hconj, mul_comm]
    rw [this, Complex.conj_re]
  unfold staticResponse
  rw [h1]
  simp only [h2]

private theorem kuboSum_eq (k : ℝ × ℝ) :
    Complex.I * kuboSum H (hH.eigenvectors k) (hH.energies k) (hH.filled k) k
      = ((2 * ∑ a ∈ hH.filled k, ∑ a' ∈ (hH.filled k)ᶜ,
        (bandProduct hH k (0, 1) (1, 0) a a').im
          / (bandEnergy hH k a' - bandEnergy hH k a) ^ 2 : ℝ) : ℂ) := by
  have hHerm : ∀ d : ℝ × ℝ, (matrixDeriv d H k).IsHermitian := fun d =>
    isHermitian_matrixDeriv hH.isHermitian _ _
      fun i j => (hH.smooth _).differentiableAt two_ne_zero i j
  have hconj : ∀ d a a', conj (bandElem hH k (matrixDeriv d H k) a a')
      = bandElem hH k (matrixDeriv d H k) a' a := fun d a a' =>
    (Matrix.isHermitian_conjTranspose_mul_mul (hH.eigenvectors k) (hHerm d)).apply a' a
  rw [kuboSum, Finset.mul_sum, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  set α := bandProduct hH k (0, 1) (1, 0) a a' with hα
  have h1 : bandElem hH k (matrixDeriv (1, 0) H k) a a'
      * bandElem hH k (matrixDeriv (0, 1) H k) a' a = conj α := by
    rw [hα, bandProduct, map_mul, hconj, hconj, mul_comm]
  have h2 : bandElem hH k (matrixDeriv (0, 1) H k) a a'
      * bandElem hH k (matrixDeriv (1, 0) H k) a' a = α := rfl
  have h3 : conj α - α = ((-(2 * α.im) : ℝ) : ℂ) * Complex.I := by
    refine Complex.ext ?_ ?_
    · simp
    · simp
      ring
  change Complex.I * ((bandElem hH k (matrixDeriv (1, 0) H k) a a'
      * bandElem hH k (matrixDeriv (0, 1) H k) a' a
    - bandElem hH k (matrixDeriv (0, 1) H k) a a'
      * bandElem hH k (matrixDeriv (1, 0) H k) a' a)
      / ((bandEnergy hH k a' - bandEnergy hH k a : ℝ) : ℂ) ^ 2) = _
  rw [h1, h2, h3]
  generalize bandEnergy hH k a' - bandEnergy hH k a = d
  push_cast
  linear_combination (-(2 * (α.im : ℂ)) / (d : ℂ) ^ 2) * Complex.I_sq

private theorem limit_eq_kubo (hħ : ħ ≠ 0) :
    ((-(2 * e ^ 2 / ħ ^ 3) * ∑ a ∈ hH.filled k, ∑ a' ∈ (hH.filled k)ᶜ,
        (bandProduct hH k (0, 1) (1, 0) a a').im
          / bandFrequency hH ħ k a a' ^ 2 : ℝ) : ℂ)
      = -(e ^ 2 / ħ : ℝ) * (Complex.I
        * kuboSum H (hH.eigenvectors k) (hH.energies k) (hH.filled k) k) := by
  rw [kuboSum_eq, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [bandFrequency, div_pow]
  field_simp

/-- **The third limit, current in `x`, field in `y`**: `σ_xy(η) - (e²/(ħ²η)) M_xy` tends to
`-(e²/ħ)` times `i` times the sum of the Kubo formula. -/
theorem tendsto_adiabaticConductivity_xy (hħ : ħ ≠ 0) :
    Tendsto (fun η => ((adiabaticConductivity hH e ħ k (0, 1) (1, 0) η
        - e ^ 2 / (ħ ^ 2 * η) * staticResponse hH k (0, 1) (1, 0) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (-(e ^ 2 / ħ : ℝ) * (Complex.I
        * kuboSum H (hH.eigenvectors k) (hH.energies k) (hH.filled k) k))) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_adiabaticConductivity_sub hH e ħ k (0, 1) (1, 0) hħ)
  rwa [limit_eq_kubo hH e ħ k hħ] at h

/-- **The third limit, current in `y`, field in `x`**: the opposite sign. -/
theorem tendsto_adiabaticConductivity_yx (hħ : ħ ≠ 0) :
    Tendsto (fun η => ((adiabaticConductivity hH e ħ k (1, 0) (0, 1) η
        - e ^ 2 / (ħ ^ 2 * η) * staticResponse hH k (1, 0) (0, 1) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 ((e ^ 2 / ħ : ℝ) * (Complex.I
        * kuboSum H (hH.eigenvectors k) (hH.energies k) (hH.filled k) k))) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_adiabaticConductivity_sub hH e ħ k (1, 0) (0, 1) hħ)
  have hHerm : ∀ d : ℝ × ℝ, (matrixDeriv d H k).IsHermitian := fun d =>
    isHermitian_matrixDeriv hH.isHermitian _ _
      fun i j => (hH.smooth _).differentiableAt two_ne_zero i j
  have hconj : ∀ d a a', conj (bandElem hH k (matrixDeriv d H k) a a')
      = bandElem hH k (matrixDeriv d H k) a' a := fun d a a' =>
    (Matrix.isHermitian_conjTranspose_mul_mul (hH.eigenvectors k) (hHerm d)).apply a' a
  have h2 : ∀ a a', (bandProduct hH k (1, 0) (0, 1) a a').im
      = -(bandProduct hH k (0, 1) (1, 0) a a').im := by
    intro a a'
    have : bandProduct hH k (1, 0) (0, 1) a a'
        = conj (bandProduct hH k (0, 1) (1, 0) a a') := by
      rw [bandProduct, bandProduct, map_mul, hconj, hconj, mul_comm]
    rw [this, Complex.conj_im]
  have h3 : -(2 * e ^ 2 / ħ ^ 3) * ∑ a ∈ hH.filled k, ∑ a' ∈ (hH.filled k)ᶜ,
        (bandProduct hH k (1, 0) (0, 1) a a').im / bandFrequency hH ħ k a a' ^ 2
      = -(-(2 * e ^ 2 / ħ ^ 3) * ∑ a ∈ hH.filled k, ∑ a' ∈ (hH.filled k)ᶜ,
        (bandProduct hH k (0, 1) (1, 0) a a').im / bandFrequency hH ħ k a a' ^ 2) := by
    simp only [h2, neg_div, Finset.sum_neg_distrib, mul_neg]
  rw [h3] at h
  have h4 := limit_eq_kubo hH e ħ k hħ
  have h5 : ∀ x : ℝ, ((-x : ℝ) : ℂ) = -(x : ℂ) := Complex.ofReal_neg
  rw [h5, h4, neg_mul, neg_neg] at h
  exact h

/-- **The antisymmetric part of the conductivity** has a limit without any subtraction:
`σ_xy - σ_yx → -2 (e²/ħ) i ∑ (…)`. -/
theorem tendsto_antisymm_adiabaticConductivity (hħ : ħ ≠ 0) :
    Tendsto (fun η => ((adiabaticConductivity hH e ħ k (0, 1) (1, 0) η
        - adiabaticConductivity hH e ħ k (1, 0) (0, 1) η : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (-(2 * (e ^ 2 / ħ : ℝ)) * (Complex.I
        * kuboSum H (hH.eigenvectors k) (hH.energies k) (hH.filled k) k))) := by
  have h := (tendsto_adiabaticConductivity_xy hH e ħ k hħ).sub
    (tendsto_adiabaticConductivity_yx hH e ħ k hħ)
  have h1 : -(e ^ 2 / ħ : ℝ) * (Complex.I
        * kuboSum H (hH.eigenvectors k) (hH.energies k) (hH.filled k) k)
      - (e ^ 2 / ħ : ℝ) * (Complex.I
        * kuboSum H (hH.eigenvectors k) (hH.energies k) (hH.filled k) k)
      = -(2 * (e ^ 2 / ħ : ℝ)) * (Complex.I
        * kuboSum H (hH.eigenvectors k) (hH.energies k) (hH.filled k) k) := by ring
  rw [h1] at h
  refine h.congr fun η => ?_
  rw [staticResponse_comm hH k (0, 1) (1, 0)]
  push_cast
  ring

/-! ### The integral over the Brillouin zone -/

/-- `M_cb = ∂_b tr (P ∂_c H)`, where `P` is the projection on the filled states. -/
theorem staticResponse_eq_fderiv (q : ℝ × ℝ) :
    (staticResponse hH q b c : ℂ)
      = fderiv ℝ (fun x => (hH.filledBand x * matrixDeriv c H x).trace) q b := by
  have hP := hH.isBand
  have hsm : ∀ x, SmoothMatrixAt 1 (matrixDeriv c H) x := fun x =>
    SmoothMatrixAt.matrixDeriv (N := 1)
      (by rw [one_add_one_eq_two]; exact hH.smooth x)
  have dP : ∀ i j, DifferentiableAt ℝ (fun x => hH.filledBand x i j) q :=
    fun i j => (hP.smooth q).differentiableAt two_ne_zero i j
  have dH : ∀ i j, DifferentiableAt ℝ (fun x => H x i j) q :=
    fun i j => (hH.smooth q).differentiableAt two_ne_zero i j
  have dD : ∀ i j, DifferentiableAt ℝ (fun x => matrixDeriv c H x i j) q :=
    fun i j => (hsm q).differentiableAt one_ne_zero i j
  have dPD : ∀ i j, DifferentiableAt ℝ (fun x => (hH.filledBand x * matrixDeriv c H x) i j) q := by
    intro i j
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun l _ => (dP i l).mul (dD l j)
  rw [fderiv_trace dPD, matrixDeriv_mul dP dD, Matrix.trace_add]
  set U := hH.eigenvectors q with hU
  set S := hH.filled q with hS
  have h := hH.isEigenbasis q
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 h.unitary
  set χ : n → ℂ := fun a => if a ∈ S then 1 else 0 with hχ
  have hQ : Uᴴ * hH.filledBand q * U = diagonal χ := by
    have h1 : hH.filledBand q = U * diagonal χ * Uᴴ := h.proj
    have h2 : Uᴴ * U = 1 := h.unitary
    rw [h1]
    simp only [Matrix.mul_assoc, h2, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have hDH : Uᴴ * H q * U = diagonal fun a => (bandEnergy hH q a : ℂ) := by
    rw [Matrix.mul_assoc, h.eigen, ← Matrix.mul_assoc, h.unitary, Matrix.one_mul]
    rfl
  have hmul : ∀ A B : Matrix n n ℂ, Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U) := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
  have htrace : ∀ A : Matrix n n ℂ, A.trace = (Uᴴ * A * U).trace := fun A => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  set X := Uᴴ * matrixDeriv b hH.filledBand q * U with hX
  set Y := Uᴴ * matrixDeriv c H q * U with hY
  -- `⟨a|∂P|a'⟩` vanishes within the filled and within the empty states
  have hidem : matrixDeriv b hH.filledBand q
      = matrixDeriv b hH.filledBand q * hH.filledBand q
        + hH.filledBand q * matrixDeriv b hH.filledBand q := by
    rw [← matrixDeriv_mul dP dP]
    exact congrArg (fun M => matrixDeriv b M q) (funext fun x => (hP.idem x).symm)
  have hXeq : ∀ a a', X a a' = X a a' * χ a' + χ a * X a a' := by
    intro a a'
    have h1 := congrArg (fun M => (Uᴴ * M * U) a a') hidem
    simp only [Matrix.mul_add, Matrix.add_mul, hmul, hQ, Matrix.add_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul] at h1
    exact h1
  have hXzero : ∀ a a', (a ∈ S ↔ a' ∈ S) → X a a' = 0 := by
    intro a a' haa
    have h1 := hXeq a a'
    by_cases ha : a ∈ S
    · have ha' := haa.1 ha
      simp only [hχ, ha, ha', ite_true, mul_one, one_mul] at h1
      exact left_eq_add.1 h1
    · have ha' : a' ∉ S := fun h => ha (haa.2 h)
      simpa only [hχ, ha, ha', ite_false, mul_zero, zero_mul, add_zero] using h1
  -- off the diagonal blocks `∂P` is given by `∂H`
  have hXoff : ∀ a ∈ S, ∀ a' ∉ S,
      (Uᴴ * matrixDeriv b H q * U) a a' = ((bandEnergy hH q a : ℂ) - bandEnergy hH q a') * X a a'
      ∧ (Uᴴ * matrixDeriv b H q * U) a' a
        = ((bandEnergy hH q a : ℂ) - bandEnergy hH q a') * X a' a := by
    intro a ha a' ha'
    have hcom : matrixDeriv b H q * hH.filledBand q + H q * matrixDeriv b hH.filledBand q
        = matrixDeriv b hH.filledBand q * H q + hH.filledBand q * matrixDeriv b H q := by
      rw [← matrixDeriv_mul dH dP, ← matrixDeriv_mul dP dH]
      exact congrArg (fun M => matrixDeriv b M q) (funext fun x => hH.commute_filledBand x)
    have hrel : ∀ a a', (Uᴴ * matrixDeriv b H q * U) a a' * χ a'
          + (bandEnergy hH q a : ℂ) * X a a'
        = X a a' * (bandEnergy hH q a' : ℂ) + χ a * (Uᴴ * matrixDeriv b H q * U) a a' := by
      intro a a'
      have := congrArg (fun M => (Uᴴ * M * U) a a') hcom
      simp only [Matrix.mul_add, Matrix.add_mul, hmul, hQ, hDH, Matrix.add_apply,
        Matrix.mul_diagonal, Matrix.diagonal_mul] at this
      exact this
    have χa : χ a = 1 := by simp [hχ, ha]
    have χa' : χ a' = 0 := by simp [hχ, ha']
    constructor
    · have h1 := hrel a a'
      rw [χa, χa', mul_zero, zero_add, one_mul] at h1
      linear_combination -h1
    · have h1 := hrel a' a
      rw [χa, χa', mul_one, zero_mul, add_zero] at h1
      linear_combination h1
  -- the trace of `∂P ∂H`
  have hfirst : (matrixDeriv b hH.filledBand q * matrixDeriv c H q).trace
      = ∑ a ∈ S, ∑ a' ∈ Sᶜ, (X a a' * Y a' a + X a' a * Y a a') := by
    rw [htrace, hmul, ← hX, ← hY]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have h1 : ∀ a, ∑ a', X a a' * Y a' a
        = if a ∈ S then ∑ a' ∈ Sᶜ, X a a' * Y a' a else ∑ a' ∈ S, X a a' * Y a' a := by
      intro a
      split_ifs with ha
      · rw [← Finset.sum_add_sum_compl S, Finset.sum_eq_zero, zero_add]
        intro a' ha'
        rw [hXzero a a' (iff_of_true ha ha'), zero_mul]
      · rw [← Finset.sum_add_sum_compl S, add_eq_left]
        refine Finset.sum_eq_zero fun a' ha' => ?_
        rw [hXzero a a' (iff_of_false ha (Finset.mem_compl.1 ha')), zero_mul]
    simp only [h1]
    rw [← Finset.sum_add_sum_compl S]
    have h2 : ∑ a ∈ S, (if a ∈ S then ∑ a' ∈ Sᶜ, X a a' * Y a' a
          else ∑ a' ∈ S, X a a' * Y a' a) = ∑ a ∈ S, ∑ a' ∈ Sᶜ, X a a' * Y a' a :=
      Finset.sum_congr rfl fun a ha => ite_eq_left ha
    have h3 : ∑ a ∈ Sᶜ, (if a ∈ S then ∑ a' ∈ Sᶜ, X a a' * Y a' a
          else ∑ a' ∈ S, X a a' * Y a' a) = ∑ a ∈ S, ∑ a' ∈ Sᶜ, X a' a * Y a a' := by
      rw [Finset.sum_comm (s := S)]
      exact Finset.sum_congr rfl fun a ha => ite_eq_right (Finset.mem_compl.1 ha)
    rw [h2, h3]
    simp only [Finset.sum_add_distrib]
  have hsecond : (hH.filledBand q * matrixDeriv b (matrixDeriv c H) q).trace
      = ∑ a ∈ S, bandElem hH q (matrixDeriv b (matrixDeriv c H) q) a a := by
    rw [htrace, hmul, hQ]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, hχ, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rfl
  have hHerm : ∀ d : ℝ × ℝ, (matrixDeriv d H q).IsHermitian := fun d =>
    isHermitian_matrixDeriv hH.isHermitian _ _ dH
  have hconj : ∀ d a a', conj (bandElem hH q (matrixDeriv d H q) a a')
      = bandElem hH q (matrixDeriv d H q) a' a := fun d a a' =>
    (Matrix.isHermitian_conjTranspose_mul_mul (hH.eigenvectors q) (hHerm d)).apply a' a
  have hsym : (matrixDeriv b (matrixDeriv c H) q).IsHermitian := by
    refine isHermitian_matrixDeriv (M := matrixDeriv c H) (fun x => ?_) _ _ dD
    exact isHermitian_matrixDeriv hH.isHermitian _ _
      fun i j => (hH.smooth x).differentiableAt two_ne_zero i j
  have hdiagre : ∀ a, ((bandElem hH q (matrixDeriv b (matrixDeriv c H) q) a a).re : ℂ)
      = bandElem hH q (matrixDeriv b (matrixDeriv c H) q) a a := fun a =>
    Complex.conj_eq_iff_re.1
      ((Matrix.isHermitian_conjTranspose_mul_mul (hH.eigenvectors q) hsym).apply a a)
  have hpair : ∀ a ∈ S, ∀ a' ∈ Sᶜ, X a a' * Y a' a + X a' a * Y a a'
      = ((-(2 * ((bandProduct hH q b c a a').re
        / (bandEnergy hH q a' - bandEnergy hH q a))) : ℝ) : ℂ) := by
    intro a ha a' ha'
    have h1 := hXoff a ha a' (Finset.mem_compl.1 ha')
    have hd : (bandEnergy hH q a : ℂ) - bandEnergy hH q a' ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.2
        (sub_ne_zero.2 (h.gap a ha a' (Finset.mem_compl.1 ha')))
    have hd' : (bandEnergy hH q a' : ℂ) - bandEnergy hH q a ≠ 0 := by
      rw [← neg_sub]
      exact neg_ne_zero.2 hd
    have e1 : X a a' = (Uᴴ * matrixDeriv b H q * U) a a'
        / ((bandEnergy hH q a : ℂ) - bandEnergy hH q a') := by
      rw [eq_div_iff hd, mul_comm]
      exact h1.1.symm
    have e2 : X a' a = (Uᴴ * matrixDeriv b H q * U) a' a
        / ((bandEnergy hH q a : ℂ) - bandEnergy hH q a') := by
      rw [eq_div_iff hd, mul_comm]
      exact h1.2.symm
    have hα : (Uᴴ * matrixDeriv b H q * U) a a' * Y a' a = bandProduct hH q b c a a' := rfl
    have hα' : (Uᴴ * matrixDeriv b H q * U) a' a * Y a a'
        = conj (bandProduct hH q b c a a') := by
      rw [bandProduct, map_mul, hconj, hconj]
      rfl
    have hre : bandProduct hH q b c a a' + conj (bandProduct hH q b c a a')
        = ((2 * (bandProduct hH q b c a a').re : ℝ) : ℂ) := Complex.add_conj _
    rw [e1, e2, div_mul_eq_mul_div, div_mul_eq_mul_div, hα, hα', ← add_div, hre]
    push_cast
    field_simp
    ring
  rw [hfirst, hsecond, staticResponse, ← hS,
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a' ha' => hpair a ha a' ha']
  rw [Complex.ofReal_sub, Complex.ofReal_sum, sub_eq_add_neg, add_comm, Finset.mul_sum,
    Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  simp only [hdiagre]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a' _ => by rw [Complex.ofReal_neg]

/-- **The diverging term does not contribute**: the integral of the static response over the
Brillouin zone vanishes. -/
theorem integral_staticResponse (hb : b = (1, 0) ∨ b = (0, 1)) (hc : c = (1, 0) ∨ c = (0, 1)) :
    ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, (staticResponse hH (x, y) b c : ℂ) = 0 := by
  set f := fun q => (hH.filledBand q * matrixDeriv c H q).trace with hf
  have hsm : ∀ q, ContDiffAt ℝ 1 f q := fun q => by
    refine SmoothMatrixAt.trace (SmoothMatrixAt.mul ?_ ?_)
    · exact (hH.isBand.smooth q).of_le one_le_two
    · refine SmoothMatrixAt.matrixDeriv (N := 1) ?_
      rw [one_add_one_eq_two]
      exact hH.smooth q
  have hfc : ContDiff ℝ 1 f := contDiff_iff_contDiffAt.2 hsm
  have hdc : Continuous fun q => fderiv ℝ f q b :=
    (hfc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hline : ∀ q d : ℝ × ℝ, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => f (q + s • d)) (fderiv ℝ f (q + t • d) d) t := fun q d t => by
    have hl : HasDerivAt (fun s : ℝ => q + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add q
    exact ((hsm _).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hl
  -- periodicity
  have hmd : ∀ (v : ℝ × ℝ), (∀ q, H (q + v) = H q) → ∀ q, f (q + v) = f q := by
    intro v hv q
    have h1 : matrixDeriv c H (q + v) = matrixDeriv c H q := by
      ext i j
      rw [matrixDeriv_apply, matrixDeriv_apply, ← fderiv_comp_add_right]
      simp only [hv]
    have h2 : hH.filledBand (q + v) = hH.filledBand q := hH.filledBand_eq_of_eq (hv q)
    simp only [hf, h1, h2]
  have hstat : ∀ q, (staticResponse hH q b c : ℂ) = fderiv ℝ f q b := fun q =>
    staticResponse_eq_fderiv hH b c q
  have _ := hc
  simp only [hstat]
  have hzero : ∀ (d q : ℝ × ℝ), (∀ q, H (q + (2 * π) • d) = H q) →
      ∫ t in (0 : ℝ)..2 * π, fderiv ℝ f (q + t • d) d = 0 := by
    intro d q hv
    have hcont : Continuous fun t : ℝ => fderiv ℝ f (q + t • d) d :=
      ((hfc.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hline q d t) (hcont.intervalIntegrable _ _),
      hmd _ hv, zero_smul, add_zero, sub_self]
  rcases hb with rfl | rfl
  · have hswap := intervalIntegral_intervalIntegral_swap
      (F := fun x y => fderiv ℝ f (x, y) (1, 0)) (a := 0) (b := 2 * π) (c := 0) (d := 2 * π)
      ((hdc.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
    have h0 : ∀ y : ℝ, ∫ x in (0 : ℝ)..2 * π, fderiv ℝ f (x, y) (1, 0) = 0 := fun y => by
      have h := hzero (1, 0) (0, y) fun q => by
        have e1 : (2 * π) • ((1, 0) : ℝ × ℝ) = (2 * π, 0) := by simp
        rw [e1]
        exact hH.periodic_fst q
      simpa using h
    rw [hswap]
    simp only [h0, intervalIntegral.integral_zero]
  · have h0 : ∀ x : ℝ, ∫ y in (0 : ℝ)..2 * π, fderiv ℝ f (x, y) (0, 1) = 0 := fun x => by
      have h := hzero (0, 1) (x, 0) fun q => by
        have e1 : (2 * π) • ((0, 1) : ℝ × ℝ) = (0, 2 * π) := by simp
        rw [e1]
        exact hH.periodic_snd q
      simpa using h
    simp only [h0, intervalIntegral.integral_zero]

/-- **The Hall conductance.** For each momentum let `L_cb(k)` be the limit of
`σ_cb(k, η) - (e²/(ħ²η)) M_cb(k)` as `η → 0⁺`. Then `L_xy` and `L_yx` exist, and their integrals
over the Brillouin zone with the measure `d²k/(2π)²` are `-σ` and `σ`, where `σ` is the Kubo formula
`hallConductivity`. -/
theorem integral_hall_eq (hħ : ħ ≠ 0) :
    ∃ Lxy Lyx : ℝ × ℝ → ℂ,
      (∀ q, Tendsto (fun η => ((adiabaticConductivity hH e ħ q (0, 1) (1, 0) η
          - e ^ 2 / (ħ ^ 2 * η) * staticResponse hH q (0, 1) (1, 0) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (Lxy q)))
      ∧ (∀ q, Tendsto (fun η => ((adiabaticConductivity hH e ħ q (1, 0) (0, 1) η
          - e ^ 2 / (ħ ^ 2 * η) * staticResponse hH q (1, 0) (0, 1) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (Lyx q)))
      ∧ ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, Lxy (x, y) / (2 * π) ^ 2
          = -hallConductivity e ħ H hH.eigenvectors hH.energies hH.filled
      ∧ ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, Lyx (x, y) / (2 * π) ^ 2
          = hallConductivity e ħ H hH.eigenvectors hH.energies hH.filled := by
  set K := fun q : ℝ × ℝ => Complex.I
    * kuboSum H (hH.eigenvectors q) (hH.energies q) (hH.filled q) q with hK
  have hint : ∀ r : ℂ, ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, r * K (x, y) / (2 * π) ^ 2
      = r * ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, K (x, y) / (2 * π) ^ 2 := by
    intro r
    simp only [mul_div_assoc, intervalIntegral.integral_const_mul]
  have hσ : hallConductivity e ħ H hH.eigenvectors hH.energies hH.filled
      = (e ^ 2 / ħ : ℝ) * ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        K (x, y) / (2 * π) ^ 2 := rfl
  refine ⟨fun q => -(e ^ 2 / ħ : ℝ) * K q, fun q => (e ^ 2 / ħ : ℝ) * K q,
    fun q => tendsto_adiabaticConductivity_xy hH e ħ q hħ,
    fun q => tendsto_adiabaticConductivity_yx hH e ħ q hħ, ?_, ?_⟩
  · rw [hint, hσ, neg_mul]
  · rw [hint, hσ]

end PhysicsMath.StatisticalMechanics.LinearResponse
