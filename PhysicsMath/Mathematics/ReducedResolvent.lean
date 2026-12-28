module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The reduced resolvent of an eigenvalue separated by a gap, and the commutator trick

Let `K` be a bounded self-adjoint operator on a Hilbert space, `P` an orthogonal projection with
`K P = e P`, and let `K - e` be bounded below by `g > 0` on the kernel of `P`. Then
`S = (K - e + P)⁻¹ - P` inverts `K - e` on the kernel of `P` and vanishes on the range of `P`.
If `K`, `e` and `P` depend on a parameter, so does `S`, with the same smoothness. For a derivative
`D` of a family of projections, the operator `Y = S D P - P D S` solves `[K, Y] = D`
(T. Kato). Pure mathematics; no physical assumption is used.

## Main definitions
- `IsGappedProjection K P e g`: the hypotheses above
- `reducedResolvent K P e`: the operator `S`

## Main results
- `IsGappedProjection.isUnit`: `K - e + P` is invertible
- `IsGappedProjection.reducedResolvent_mul`, `IsGappedProjection.mul_reducedResolvent`:
  `S P = P S = 0`
- `IsGappedProjection.sub_mul_reducedResolvent`: `(K - e) S = S (K - e) = 1 - P`
- `IsGappedProjection.norm_reducedResolvent_le`: `‖S‖ ≤ 1 / g`
- `isGappedProjection_rankOne`: the hypotheses for a simple eigenvalue
- `contDiff_reducedResolvent`: smooth dependence on a parameter
- `IsGappedProjection.commutator_eq`: `[K, S D P - P D S] = D` if `D = D P + P D`

## References
- T. Kato, *On the adiabatic theorem of quantum mechanics*, J. Phys. Soc. Jpn. **5**, 435 (1950)
-/

@[expose] public section

open scoped InnerProductSpace ContDiff
open InnerProductSpace

namespace PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `P` is an orthogonal projection onto eigenvectors of the self-adjoint operator `K` with the
eigenvalue `e`, and the rest of the spectrum of `K` has at least the distance `g` from `e`. -/
structure IsGappedProjection (K P : H →L[ℂ] H) (e g : ℝ) : Prop where
  /-- `K` is self-adjoint. -/
  selfAdjoint : IsSelfAdjoint K
  /-- `P` is an orthogonal projection. -/
  proj : IsStarProjection P
  /-- The range of `P` consists of eigenvectors with the eigenvalue `e`. -/
  eigen : K * P = (e : ℂ) • P
  /-- The gap is positive. -/
  gap_pos : 0 < g
  /-- On the kernel of `P` the operator `K - e` is bounded below by the gap. -/
  gap : ∀ x, P x = 0 → g * ‖x‖ ≤ ‖K x - (e : ℂ) • x‖

/-- The reduced resolvent `(K - e + P)⁻¹ - P`. -/
noncomputable def reducedResolvent (K P : H →L[ℂ] H) (e : ℝ) : H →L[ℂ] H :=
  Ring.inverse (K - (e : ℂ) • 1 + P) - P

namespace IsGappedProjection

variable {K P D : H →L[ℂ] H} {e g : ℝ}

/-- `P K = e P`. -/
theorem eigen' (h : IsGappedProjection K P e g) : P * K = (e : ℂ) • P := by
  have := congrArg star h.eigen
  rwa [star_mul, star_smul, h.selfAdjoint.star_eq, h.proj.isSelfAdjoint.star_eq,
    Complex.star_def, Complex.conj_ofReal] at this

private theorem sub_mul (h : IsGappedProjection K P e g) : (K - (e : ℂ) • 1) * P = 0 := by
  rw [_root_.sub_mul, smul_mul_assoc, one_mul, h.eigen, sub_self]

private theorem mul_sub (h : IsGappedProjection K P e g) : P * (K - (e : ℂ) • 1) = 0 := by
  rw [_root_.mul_sub, mul_smul_comm, mul_one, h.eigen', sub_self]

private theorem add_mul (h : IsGappedProjection K P e g) : (K - (e : ℂ) • 1 + P) * P = P := by
  rw [_root_.add_mul, h.sub_mul, h.proj.isIdempotentElem.eq, zero_add]

private theorem mul_add (h : IsGappedProjection K P e g) : P * (K - (e : ℂ) • 1 + P) = P := by
  rw [_root_.mul_add, h.mul_sub, h.proj.isIdempotentElem.eq, zero_add]

/-- `K - e + P` is bounded below. -/
theorem le_norm_apply (h : IsGappedProjection K P e g) (x : H) :
    min g 1 * ‖x‖ ≤ ‖(K - (e : ℂ) • 1 + P) x‖ := by
  set y := x - P x with hy
  have hPP : ∀ z, P (P z) = P z := fun z => DFunLike.congr_fun h.proj.isIdempotentElem.eq z
  have hPy : P y = 0 := by rw [hy, map_sub, hPP, sub_self]
  have h1 : (K - (e : ℂ) • 1) (P x) = 0 := DFunLike.congr_fun h.sub_mul x
  have hR : (K - (e : ℂ) • 1 + P) x = (K - (e : ℂ) • 1) y + P x := by
    rw [hy, map_sub, h1, sub_zero, add_apply]
  have horth : ∀ a b : H, P a = 0 → ⟪a, P b⟫_ℂ = 0 := fun a b ha => by
    have hsymm : ⟪a, P b⟫_ℂ = ⟪P a, b⟫_ℂ := (h.proj.isSelfAdjoint.isSymmetric a b).symm
    rw [hsymm, ha, inner_zero_left]
  have hPKy : P ((K - (e : ℂ) • 1) y) = 0 := DFunLike.congr_fun h.mul_sub y
  have hsq : ‖(K - (e : ℂ) • 1 + P) x‖ ^ 2 = ‖(K - (e : ℂ) • 1) y‖ ^ 2 + ‖P x‖ ^ 2 := by
    rw [hR, sq, sq, sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth _ _ hPKy)
  have hx : ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖P x‖ ^ 2 := by
    have : x = y + P x := by rw [hy, sub_add_cancel]
    conv_lhs => rw [this]
    rw [sq, sq, sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth _ _ hPy)
  have hgap : g * ‖y‖ ≤ ‖(K - (e : ℂ) • 1) y‖ := by simpa using h.gap y hPy
  have hm : 0 ≤ min g 1 := le_min h.gap_pos.le zero_le_one
  have h2 : min g 1 * ‖y‖ ≤ ‖(K - (e : ℂ) • 1) y‖ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans hgap
  have h3 : min g 1 * ‖P x‖ ≤ ‖P x‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _)
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [hsq, mul_pow, hx, _root_.mul_add, ← mul_pow, ← mul_pow]
  gcongr

/-- **`K - e + P` is invertible.** -/
theorem isUnit (h : IsGappedProjection K P e g) : IsUnit (K - (e : ℂ) • 1 + P) := by
  set R := K - (e : ℂ) • 1 + P with hR
  have hsa : IsSelfAdjoint R :=
    (h.selfAdjoint.sub (IsSelfAdjoint.smul (Complex.conj_ofReal e) (IsSelfAdjoint.one _))).add
      h.proj.isSelfAdjoint
  have hm : 0 < min g 1 := lt_min h.gap_pos zero_lt_one
  have hanti : AntilipschitzWith (Real.toNNReal (min g 1)⁻¹) R := by
    refine R.antilipschitz_of_bound fun x => ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hm.le), inv_mul_eq_div, le_div_iff₀' hm]
    exact h.le_norm_apply x
  rw [ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz]
  refine ⟨?_, _, hanti⟩
  rw [Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range,
    hsa.adjoint_eq]
  exact LinearMap.ker_eq_bot.mpr hanti.injective

/-- `S P = 0`. -/
theorem reducedResolvent_mul (h : IsGappedProjection K P e g) : reducedResolvent K P e * P = 0 := by
  have : Ring.inverse (K - (e : ℂ) • 1 + P) * P = P := by
    conv_lhs => arg 2; rw [← h.add_mul]
    rw [Ring.inverse_mul_cancel_left _ _ h.isUnit]
  rw [reducedResolvent, _root_.sub_mul, this, h.proj.isIdempotentElem.eq, sub_self]

/-- `P S = 0`. -/
theorem mul_reducedResolvent (h : IsGappedProjection K P e g) : P * reducedResolvent K P e = 0 := by
  have : P * Ring.inverse (K - (e : ℂ) • 1 + P) = P := by
    conv_lhs => arg 1; rw [← h.mul_add]
    rw [Ring.mul_inverse_cancel_right _ _ h.isUnit]
  rw [reducedResolvent, _root_.mul_sub, this, h.proj.isIdempotentElem.eq, sub_self]

/-- `(K - e) S = 1 - P`. -/
theorem sub_mul_reducedResolvent (h : IsGappedProjection K P e g) :
    (K - (e : ℂ) • 1) * reducedResolvent K P e = 1 - P := by
  have h1 : K - (e : ℂ) • 1 = (K - (e : ℂ) • 1 + P) - P := by abel
  conv_lhs => arg 1; rw [h1]
  rw [_root_.sub_mul, h.mul_reducedResolvent, sub_zero, reducedResolvent, _root_.mul_sub,
    Ring.mul_inverse_cancel _ h.isUnit, h.add_mul]

/-- `S (K - e) = 1 - P`. -/
theorem reducedResolvent_mul_sub (h : IsGappedProjection K P e g) :
    reducedResolvent K P e * (K - (e : ℂ) • 1) = 1 - P := by
  have h1 : K - (e : ℂ) • 1 = (K - (e : ℂ) • 1 + P) - P := by abel
  conv_lhs => arg 2; rw [h1]
  rw [_root_.mul_sub, h.reducedResolvent_mul, sub_zero, reducedResolvent, _root_.sub_mul,
    Ring.inverse_mul_cancel _ h.isUnit, h.mul_add]

/-- **The reduced resolvent is bounded by the inverse gap.** -/
theorem norm_reducedResolvent_le (h : IsGappedProjection K P e g) :
    ‖reducedResolvent K P e‖ ≤ 1 / g := by
  refine ContinuousLinearMap.opNorm_le_bound _ (one_div_nonneg.mpr h.gap_pos.le) fun x => ?_
  rw [one_div_mul_eq_div, le_div_iff₀' h.gap_pos]
  have hP : P (reducedResolvent K P e x) = 0 := DFunLike.congr_fun h.mul_reducedResolvent x
  have hQ : ‖(1 - P) x‖ ≤ ‖x‖ := by
    refine ((1 - P).le_opNorm x).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) h.proj.one_sub.norm_le
  refine (h.gap _ hP).trans (le_of_eq_of_le ?_ hQ)
  rw [← h.sub_mul_reducedResolvent]
  simp

/-- **The commutator trick**: if `D = D P + P D`, as for a derivative `D` of a family of
projections through `P`, then `Y = S D P - P D S` solves `K Y - Y K = D`. -/
theorem commutator_eq (h : IsGappedProjection K P e g) (hD : D = D * P + P * D) :
    K * (reducedResolvent K P e * D * P - P * D * reducedResolvent K P e)
      - (reducedResolvent K P e * D * P - P * D * reducedResolvent K P e) * K = D := by
  set S := reducedResolvent K P e with hS
  have hKS : K * S = (e : ℂ) • S + (1 - P) := by
    rw [← h.sub_mul_reducedResolvent, _root_.sub_mul, smul_mul_assoc, one_mul, add_sub_cancel]
  have hSK : S * K = (e : ℂ) • S + (1 - P) := by
    rw [← h.reducedResolvent_mul_sub, _root_.mul_sub, mul_smul_comm, mul_one, add_sub_cancel]
  have hPDP : P * D * P = 0 := by
    have hPP : P * P = P := h.proj.isIdempotentElem.eq
    have h1 : P * D * P = P * D * P + P * D * P := by
      conv_lhs => rw [hD]
      rw [_root_.mul_add, _root_.add_mul]
      simp only [mul_assoc, hPP]
      rw [← mul_assoc P P, hPP]
    exact left_eq_add.mp h1
  have h1 : K * (S * D * P) = (e : ℂ) • (S * D * P) + (D * P - P * D * P) := by
    rw [mul_assoc S, ← mul_assoc K, hKS, _root_.add_mul, smul_mul_assoc, _root_.sub_mul,
      one_mul, mul_assoc P]
  have h2 : K * (P * D * S) = (e : ℂ) • (P * D * S) := by
    rw [mul_assoc P, ← mul_assoc K, h.eigen, smul_mul_assoc]
  have h3 : S * D * P * K = (e : ℂ) • (S * D * P) := by
    rw [mul_assoc, h.eigen', mul_smul_comm]
  have h4 : P * D * S * K = (e : ℂ) • (P * D * S) + (P * D - P * D * P) := by
    rw [mul_assoc, hSK, _root_.mul_add, mul_smul_comm, _root_.mul_sub, mul_one]
  rw [_root_.mul_sub, _root_.sub_mul, h1, h2, h3, h4, hPDP, sub_zero, sub_zero]
  conv_rhs => rw [hD]
  abel

end IsGappedProjection

/-- The projection onto a simple eigenvalue: `u` is a unit eigenvector with the eigenvalue `e`, and
the vectors orthogonal to `u` are eigenvectors with an eigenvalue `μ` at distance at least `g`. -/
theorem isGappedProjection_rankOne {K : H →L[ℂ] H} (hK : IsSelfAdjoint K) {u : H} (hu : ‖u‖ = 1)
    {e μ g : ℝ} (hKu : K u = (e : ℂ) • u) (hperp : ∀ x, ⟪u, x⟫_ℂ = 0 → K x = (μ : ℂ) • x)
    (hg : 0 < g) (hgap : g ≤ |μ - e|) : IsGappedProjection K (rankOne ℂ u u) e g where
  selfAdjoint := hK
  proj := isStarProjection_rankOne_self hu
  eigen := ContinuousLinearMap.ext fun x => by
    rw [mul_apply_eq_comp, smul_apply, rankOne_apply, map_smul, hKu, smul_comm]
  gap_pos := hg
  gap x hx := by
    rw [rankOne_apply, smul_eq_zero] at hx
    have h0 : ⟪u, x⟫_ℂ = 0 := hx.resolve_right (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))
    rw [hperp x h0, ← sub_smul, norm_smul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hgap (norm_nonneg _)

/-- **The reduced resolvent depends smoothly on a parameter.** -/
theorem contDiff_reducedResolvent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K P : X → H →L[ℂ] H} {e : X → ℝ} {g : ℝ} {n : ℕ∞ω} (h : ∀ x, IsGappedProjection (K x) (P x)
      (e x) g) (hK : ContDiff ℝ n K) (he : ContDiff ℝ n e) (hP : ContDiff ℝ n P) :
    ContDiff ℝ n fun x => reducedResolvent (K x) (P x) (e x) := by
  have hR : ContDiff ℝ n fun x => K x - (e x : ℂ) • (1 : H →L[ℂ] H) + P x :=
    (hK.sub ((Complex.ofRealCLM.contDiff.comp he).smul contDiff_const)).add hP
  have hinv : ContDiff ℝ n fun x => Ring.inverse (K x - (e x : ℂ) • (1 : H →L[ℂ] H) + P x) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    obtain ⟨u, hu⟩ := (h x).isUnit
    have hu' : ContDiffAt ℝ n Ring.inverse (K x - (e x : ℂ) • (1 : H →L[ℂ] H) + P x) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact hu'.comp x hR.contDiffAt
  exact hinv.sub hP

end PhysicsMath.Mathematics
