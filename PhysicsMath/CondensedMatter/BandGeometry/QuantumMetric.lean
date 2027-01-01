module

public import PhysicsMath.CondensedMatter.ChernInsulators.Basic
public import PhysicsMath.Mathematics.ProjectionTangent

/-!
# The quantum metric of a band

A band is described by the projection `P(k)` on its Bloch states
(`ChernInsulators/Basic.lean`). Besides the Berry curvature, its derivatives define the **quantum
metric** `g_ij = ½ tr (∂_i P ∂_j P)` (Provost and Vallee). It is symmetric and positive, does not
depend on the phases of the states, and measures how fast the states change:
`1 - |⟨u(k), u(k+q)⟩|² = Σ g_ij q_i q_j + o(|q|²)`, or, for a group of `r` bands,
`r - tr (P(k) P(k+q)) = Σ g_ij q_i q_j + o(|q|²)`.

The real Berry curvature used here is `Ω = i tr (P [∂₁P, ∂₂P])`, `i` times `berryCurvature`; the
Chern number is `C = -(1/2π) ∫∫ Ω`.

## Physical assumptions
None beyond the description of the system: the family `P(k)` is an input.

## Not covered
Momenta in three or more dimensions, metrics of states that are not those of a band (mixed
states), and the Christoffel symbols or geodesics of the metric.

## Main definitions
- `bandDeriv P i k`: the derivative `∂_i P`
- `bandTangent P i k`: `(1 - P) ∂_i P P`
- `quantumMetric P k`, `quantumCurvature P k`
- `stateProjector u k`: the projection `|u(k)⟩⟨u(k)|`

## Main results
- `quantumMetric_isHermitian`, `quantumMetric_posSemidef`
- `quantumMetric_stateProjector_smul`: the metric does not depend on the phase of the state
- `quantumMetric_apply_eq_inner`, `ofReal_quantumCurvature`
- `isLittleO_distance`: `tr P(k) - tr (P(k) P(k+q)) = Σ g_ij q_i q_j + o(|q|²)`
- `isLittleO_overlap`: the same for one state `u`

The metric is measured by the absorption of light (`OpticalMoments.lean`), bounds the gap of a band
with a Chern number (`GapBound.lean`) and gives pairs of electrons in a flat band their mass
(`FlatBandPairs/PairMass.lean`).

## References
- J. P. Provost, G. Vallee, *Riemannian structure on manifolds of quantum states*, Commun. Math.
  Phys. **76**, 289 (1980)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.BandGeometry

open Matrix Complex Asymptotics Filter
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators
open scoped Topology ComplexConjugate ComplexOrder InnerProductSpace

variable {n : Type*} [Fintype n] {P : ℝ × ℝ → Matrix n n ℂ}

/-- The two directions of the momentum plane. -/
def direction : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]

/-- The derivative `∂_i P` of the band. -/
noncomputable def bandDeriv (P : ℝ × ℝ → Matrix n n ℂ) (i : Fin 2) (k : ℝ × ℝ) :
    Matrix n n ℂ :=
  matrixDeriv (direction i) P k

/-- The part `(1 - P) ∂_i P P` of the derivative, which leads out of the band. -/
noncomputable def bandTangent [DecidableEq n] (P : ℝ × ℝ → Matrix n n ℂ) (i : Fin 2)
    (k : ℝ × ℝ) : Matrix n n ℂ :=
  (1 - P k) * bandDeriv P i k * P k

/-- The **quantum metric** `g_ij = ½ tr (∂_i P ∂_j P)`. -/
noncomputable def quantumMetric (P : ℝ × ℝ → Matrix n n ℂ) (k : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => (bandDeriv P i k * bandDeriv P j k).trace.re / 2

/-- The real **Berry curvature** `Ω = i tr (P [∂₁P, ∂₂P])`. -/
noncomputable def quantumCurvature (P : ℝ × ℝ → Matrix n n ℂ) (k : ℝ × ℝ) : ℝ :=
  (I * berryCurvature P k).re

theorem quantumMetric_apply (P : ℝ × ℝ → Matrix n n ℂ) (k : ℝ × ℝ) (i j : Fin 2) :
    quantumMetric P k i j = (bandDeriv P i k * bandDeriv P j k).trace.re / 2 := rfl

/-- `Ω` is the Berry curvature times `i`, which is real. -/
theorem ofReal_quantumCurvature (hP : IsBand P) (k : ℝ × ℝ) :
    (quantumCurvature P k : ℂ) = I * berryCurvature P k := by
  refine conj_eq_iff_re.1 ?_
  rw [map_mul, conj_I, starRingEnd_apply, hP.star_berryCurvature]
  ring

theorem quantumMetric_isHermitian (P : ℝ × ℝ → Matrix n n ℂ) (k : ℝ × ℝ) :
    (quantumMetric P k).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  rw [star_trivial, quantumMetric_apply, quantumMetric_apply, trace_mul_comm]

omit [Fintype n] in
theorem isHermitian_bandDeriv (hP : ∀ q, (P q).IsHermitian) (i : Fin 2) (k : ℝ × ℝ) :
    (bandDeriv P i k).IsHermitian :=
  isHermitian_matrixDeriv hP _ k

/-- The combination `Σ_i v_i ∂_i P`. -/
private noncomputable def derivAlong (P : ℝ × ℝ → Matrix n n ℂ) (v : Fin 2 → ℝ) (k : ℝ × ℝ) :
    Matrix n n ℂ :=
  ∑ i, (v i : ℂ) • bandDeriv P i k

private theorem sum_quantumMetric (P : ℝ × ℝ → Matrix n n ℂ) (k : ℝ × ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ quantumMetric P k *ᵥ v = (derivAlong P v k * derivAlong P v k).trace.re / 2 := by
  have c : (bandDeriv P 1 k * bandDeriv P 0 k).trace
      = (bandDeriv P 0 k * bandDeriv P 1 k).trace := trace_mul_comm _ _
  simp only [dotProduct, mulVec, Fin.sum_univ_two, quantumMetric_apply, derivAlong,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul,
    smul_eq_mul, add_re, re_ofReal_mul, c]
  ring

private theorem trace_sq_nonneg {D : Matrix n n ℂ} (hD : D.IsHermitian) :
    0 ≤ (D * D).trace.re := by
  have h := (posSemidef_conjTranspose_mul_self D).trace_nonneg
  rw [hD.eq] at h
  exact (Complex.nonneg_iff.1 h).1

/-- **The quantum metric is positive.** -/
theorem quantumMetric_posSemidef (hP : ∀ q, (P q).IsHermitian) (k : ℝ × ℝ) :
    (quantumMetric P k).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (quantumMetric_isHermitian P k) fun v => ?_
  rw [star_trivial, sum_quantumMetric]
  refine div_nonneg (trace_sq_nonneg ?_) zero_le_two
  refine IsHermitian.add ?_ ?_ |> fun h => by
    simpa only [derivAlong, Fin.sum_univ_two] using h
  all_goals
    exact (isHermitian_bandDeriv hP _ k).smul (conj_ofReal _)

/-! ### In terms of the tangent directions -/

variable [DecidableEq n]

omit [DecidableEq n] in
/-- The product rule for `P² = P`. -/
theorem bandDeriv_eq_add (hP : IsBand P) (i : Fin 2) (k : ℝ × ℝ) :
    bandDeriv P i k = bandDeriv P i k * P k + P k * bandDeriv P i k := by
  have h : ∀ a b, DifferentiableAt ℝ (fun x => P x a b) k :=
    fun a b => (hP.smooth k).differentiableAt two_ne_zero a b
  unfold bandDeriv
  conv_lhs => rw [show P = fun x => P x * P x from funext fun x => (hP.idem x).symm]
  rw [matrixDeriv_mul h h]

theorem bandTangent_eq (hP : IsBand P) (i : Fin 2) (k : ℝ × ℝ) :
    bandTangent P i k = bandDeriv P i k * P k :=
  one_sub_mul_mul (hP.idem k) (bandDeriv_eq_add hP i k)

/-- **The metric is the real part of the inner product of the tangent directions.** -/
theorem quantumMetric_apply_eq_inner (hP : IsBand P) (k : ℝ × ℝ) (i j : Fin 2) :
    quantumMetric P k i j
      = (⟪frobeniusVec (bandTangent P i k), frobeniusVec (bandTangent P j k)⟫_ℂ).re := by
  have h := trace_mul_offDiagonal (hP.idem k) (hP.isHermitian k)
    (isHermitian_bandDeriv hP.isHermitian i k) (isHermitian_bandDeriv hP.isHermitian j k)
    (bandDeriv_eq_add hP i k)
  rw [← bandTangent_eq hP, ← bandTangent_eq hP, ← inner_frobeniusVec, ← inner_frobeniusVec,
    ← inner_conj_symm (frobeniusVec (bandTangent P j k))] at h
  rw [quantumMetric_apply, h, add_re, conj_re]
  ring

/-- **The curvature is minus twice the imaginary part.** -/
theorem quantumCurvature_eq_inner (hP : IsBand P) (k : ℝ × ℝ) :
    quantumCurvature P k
      = -2 * (⟪frobeniusVec (bandTangent P 0 k), frobeniusVec (bandTangent P 1 k)⟫_ℂ).im := by
  have h := trace_mul_commutator_offDiagonal (hP.idem k) (hP.isHermitian k)
    (isHermitian_bandDeriv hP.isHermitian 0 k) (isHermitian_bandDeriv hP.isHermitian 1 k)
  rw [← bandTangent_eq hP, ← bandTangent_eq hP, ← inner_frobeniusVec, ← inner_frobeniusVec,
    ← inner_conj_symm (frobeniusVec (bandTangent P 1 k))] at h
  have e : berryCurvature P k
      = (P k * (bandDeriv P 0 k * bandDeriv P 1 k
        - bandDeriv P 1 k * bandDeriv P 0 k)).trace := rfl
  rw [quantumCurvature, e, h, I_mul_re, sub_im, conj_im]
  ring

/-! ### The distance of neighbouring states -/

omit [DecidableEq n] in
private theorem isLittleO_trace_sq_sub {D L : ℝ × ℝ → Matrix n n ℂ}
    (h : ∀ a b, (fun q => D q a b - L q a b) =o[𝓝 0] fun q => ‖q‖)
    (hL : ∀ a b, (fun q => L q a b) =O[𝓝 0] fun q => ‖q‖) :
    (fun q => (D q * D q).trace - (L q * L q).trace) =o[𝓝 0] fun q => ‖q‖ ^ 2 := by
  have hD : ∀ a b, (fun q => D q a b) =O[𝓝 0] fun q => ‖q‖ := fun a b =>
    ((h a b).isBigO.add (hL a b)).congr_left fun q => sub_add_cancel _ _
  have e : (fun q => (D q * D q).trace - (L q * L q).trace) = fun q =>
      ∑ a, ∑ b, ((D q a b - L q a b) * D q b a + (D q b a - L q b a) * L q a b) := by
    funext q
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e]
  refine IsLittleO.fun_sum fun a _ => IsLittleO.fun_sum fun b _ => ?_
  simp only [sq]
  exact ((h a b).mul_isBigO (hD b a)).add ((h b a).mul_isBigO (hL a b))

omit [DecidableEq n] in
/-- **The quantum metric measures the distance of neighbouring states**: for a differentiable
family of projections of constant trace `r`,
`r - tr (P(k) P(k+q)) = Σ g_ij q_i q_j + o(|q|²)`. -/
theorem isLittleO_distance {k : ℝ × ℝ} (hd : ∀ a b, DifferentiableAt ℝ (fun q => P q a b) k)
    (hid : ∀ q, P q * P q = P q) (htr : ∀ q, (P q).trace = (P k).trace) :
    (fun q : ℝ × ℝ => ((P k).trace - (P k * P (k + q)).trace).re
      - ![q.1, q.2] ⬝ᵥ quantumMetric P k *ᵥ ![q.1, q.2]) =o[𝓝 0] fun q => ‖q‖ ^ 2 := by
  set D : ℝ × ℝ → Matrix n n ℂ := fun q => P (k + q) - P k with hD
  set L : ℝ × ℝ → Matrix n n ℂ := fun q => derivAlong P ![q.1, q.2] k with hL
  have entry : ∀ q a b, L q a b = fderiv ℝ (fun x => P x a b) k q := by
    intro q a b
    have hq : q = q.1 • ((1, 0) : ℝ × ℝ) + q.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    conv_rhs => rw [hq]
    rw [map_add, map_smul, map_smul]
    simp [hL, derivAlong, Fin.sum_univ_two, bandDeriv, direction, matrixDeriv_apply]
  have h1 : ∀ a b, (fun q => D q a b - L q a b) =o[𝓝 0] fun q => ‖q‖ := by
    intro a b
    refine (hasFDerivAt_iff_isLittleO_nhds_zero.1 (hd a b).hasFDerivAt).norm_right.congr_left
      fun q => ?_
    rw [entry]
    rfl
  have h2 : ∀ a b, (fun q => L q a b) =O[𝓝 0] fun q => ‖q‖ := by
    intro a b
    simp only [entry]
    exact ((fderiv ℝ (fun x => P x a b) k).isBigO_id _).norm_right
  have key := (isLittleO_trace_sq_sub h1 h2).const_mul_left (2⁻¹ : ℂ)
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun q => ?_)) key
  have sq : (D q * D q).trace = 2 * ((P k).trace - (P k * P (k + q)).trace) := by
    simp only [hD, Matrix.sub_mul, Matrix.mul_sub, trace_sub, hid, htr (k + q),
      trace_mul_comm (P (k + q)) (P k)]
    ring
  have e : ((P k).trace - (P k * P (k + q)).trace).re
      - ![q.1, q.2] ⬝ᵥ quantumMetric P k *ᵥ ![q.1, q.2]
      = ((2⁻¹ : ℂ) * ((D q * D q).trace - (L q * L q).trace)).re := by
    have half : ∀ z : ℂ, ((2⁻¹ : ℂ) * z).re = z.re / 2 := fun z => by
      rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, re_ofReal_mul, inv_mul_eq_div]
    have two : ∀ z : ℂ, ((2 : ℂ) * z).re = 2 * z.re := fun z => by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, re_ofReal_mul]
    rw [sum_quantumMetric, sq, half, sub_re ((2 : ℂ) * _), two]
    simp only [hL]
    ring
  rw [one_mul, e, Real.norm_eq_abs]
  exact abs_re_le_norm _

/-! ### One state -/

/-- The projection `|u(k)⟩⟨u(k)|` on the state `u(k)`. -/
def stateProjector (u : ℝ × ℝ → n → ℂ) (k : ℝ × ℝ) : Matrix n n ℂ :=
  vecMulVec (u k) (star (u k))

omit [Fintype n] [DecidableEq n] in
/-- **The projection, and with it the metric, does not depend on the phase of the state.** -/
theorem stateProjector_smul (u : ℝ × ℝ → n → ℂ) (c : ℝ × ℝ → ℂ) (hc : ∀ k, ‖c k‖ = 1) :
    stateProjector (fun k => c k • u k) = stateProjector u := by
  funext k
  have h : c k * conj (c k) = 1 := by
    rw [mul_conj', hc]
    norm_num
  ext a b
  simp only [stateProjector, vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    star_mul']
  simp only [← starRingEnd_apply]
  linear_combination (u k a * conj (u k b)) * h

omit [DecidableEq n] in
theorem quantumMetric_stateProjector_smul (u : ℝ × ℝ → n → ℂ) (c : ℝ × ℝ → ℂ)
    (hc : ∀ k, ‖c k‖ = 1) :
    quantumMetric (stateProjector fun k => c k • u k) = quantumMetric (stateProjector u) := by
  rw [stateProjector_smul u c hc]

omit [DecidableEq n] in
/-- **`1 - |⟨u(k), u(k+q)⟩|² = Σ g_ij q_i q_j + o(|q|²)`** for a normalized differentiable
state. -/
theorem isLittleO_overlap {u : ℝ × ℝ → n → ℂ} {k : ℝ × ℝ}
    (hd : ∀ a, DifferentiableAt ℝ (fun q => u q a) k) (h1 : ∀ q, star (u q) ⬝ᵥ u q = 1) :
    (fun q : ℝ × ℝ => 1 - ‖star (u k) ⬝ᵥ u (k + q)‖ ^ 2
      - ![q.1, q.2] ⬝ᵥ quantumMetric (stateProjector u) k *ᵥ ![q.1, q.2])
      =o[𝓝 0] fun q => ‖q‖ ^ 2 := by
  have mul : ∀ p q, stateProjector u p * stateProjector u q
      = (star (u p) ⬝ᵥ u q) • vecMulVec (u p) (star (u q)) := fun p q => by
    rw [stateProjector, stateProjector, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have tr : ∀ q, (stateProjector u q).trace = 1 := fun q => by
    rw [stateProjector, trace_vecMulVec, dotProduct_comm, h1]
  have h := isLittleO_distance (P := stateProjector u) (k := k)
    (fun a b => (hd a).mul (hd b).star) (fun q => by rw [mul, h1, one_smul]; rfl)
    (fun q => by rw [tr, tr])
  refine h.congr_left fun q => ?_
  have e : (stateProjector u k * stateProjector u (k + q)).trace
      = ((‖star (u k) ⬝ᵥ u (k + q)‖ ^ 2 : ℝ) : ℂ) := by
    have c : u k ⬝ᵥ star (u (k + q)) = conj (star (u k) ⬝ᵥ u (k + q)) := by
      rw [starRingEnd_apply, star_dotProduct, star_star, dotProduct_comm]
    rw [mul, trace_smul, trace_vecMulVec, c, smul_eq_mul, mul_conj', ofReal_pow]
  rw [tr, e, sub_re, one_re, ofReal_re]

end PhysicsMath.CondensedMatter.BandGeometry
