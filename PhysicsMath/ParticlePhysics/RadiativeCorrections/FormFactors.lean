module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PhysicsMath.ParticlePhysics.RadiativeCorrections.Vertex

/-!
# The two form factors are determined by the amplitudes

The decomposition `V^μ = a ū' γ^μ u + b ū' (i σ^μν q_ν/2m) u` for all spinors determines the
numbers `a` and `b`, if the momentum changes. This is why one may speak of the form factors `F₁`
and `F₂`. Pure Dirac algebra; the only input is the free Dirac equation for the spinors.

## Physical assumptions
The free Dirac equation in momentum space.

## Main results
- `momentumTransfer_neg`: `q² < 0` for `𝐩 ≠ 𝐩'`
- `formFactors_unique`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §6.2
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.RadiativeCorrections

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ} {m : ℝ}

/-- If the momentum changes, the momentum transfer is spacelike: `q² < 0`. -/
theorem momentumTransfer_neg (hm : m ≠ 0) {p p' : Momentum} (hpp : p ≠ p') :
    momentumTransfer m p p' < 0 := by
  rw [momentumTransfer, minkowski_sub_fourMomentum_self]
  linarith [sq_mass_lt_minkowski_fourMomentum hm hpp]

/-- There is a spacelike four-vector orthogonal to both momenta. -/
private theorem exists_orthogonal (hm : m ≠ 0) (p p' : Momentum) :
    ∃ v : FourVector, minkowski v (fourMomentum m p) = 0 ∧
      minkowski v (fourMomentum m p') = 0 ∧ minkowski v v ≠ 0 := by
  set f : FourVector →ₗ[ℝ] ℝ × ℝ := (minkowski.flip (fourMomentum m p)).prod
    (minkowski.flip (fourMomentum m p')) with hf
  have hker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hker
  rw [LinearMap.mem_ker] at hv
  have hv1 : minkowski v (fourMomentum m p) = 0 := by
    have := congrArg Prod.fst hv
    simpa [hf] using this
  have hv2 : minkowski v (fourMomentum m p') = 0 := by
    have := congrArg Prod.snd hv
    simpa [hf] using this
  refine ⟨v, hv1, hv2, fun hvv => hv0 ?_⟩
  set l : Momentum := !₂[v 1, v 2, v 3] with hl
  have hvl : v = timeSpace (v 0) l := by
    funext α
    fin_cases α <;> simp [timeSpace, hl]
  have h1 : v 0 ^ 2 = ‖l‖ ^ 2 := by
    rw [hvl, minkowski_timeSpace_self] at hvv
    linarith
  have h2 : v 0 * particleEnergy m p = inner ℝ l p := by
    have h3 := hv1
    rw [hvl, fourMomentum_eq_timeSpace, minkowski_apply] at h3
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [timeSpace, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h3
    simp only [RCLike.inner_apply, conj_trivial]
    linarith
  have hE := particleEnergy_sq m p
  have h4 : (v 0 * particleEnergy m p) ^ 2 ≤ (‖l‖ * ‖p‖) ^ 2 := by
    rw [h2]
    exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm l p))
      (real_inner_le_norm l p)
  have h5 : ‖l‖ ^ 2 * m ^ 2 ≤ 0 := by
    rw [mul_pow, mul_pow, h1, hE] at h4
    linarith
  have h6 : ‖l‖ ^ 2 = 0 := by
    have h7 : 0 < m ^ 2 := by positivity
    nlinarith [sq_nonneg ‖l‖]
  have h8 : l = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)
  have h9 : v 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (h1.trans h6)
  rw [hvl, h8, h9]
  funext α
  fin_cases α <;> simp [timeSpace]

/-- `p̸ + m` maps every vector to a solution of `(p̸ - m) u = 0`, for `p² = m²`. -/
private theorem slash_mulVec_add_smul_mulVec (hc : IsClifford γ) {Q : FourVector}
    (hQ : minkowski Q Q = m ^ 2) (χ : n → ℂ) :
    slash γ Q *ᵥ ((slash γ Q + (m : ℂ) • 1) *ᵥ χ)
      = (m : ℂ) • ((slash γ Q + (m : ℂ) • 1) *ᵥ χ) := by
  rw [mulVec_mulVec, ← smul_mulVec]
  congr 1
  rw [Matrix.mul_add, hc.slash_mul_self, hQ, Matrix.mul_smul, Matrix.mul_one, smul_add,
    smul_smul, ← sq, add_comm, ofReal_pow]

/-- A matrix whose elements between all solutions of the Dirac equation vanish is annihilated by
the two projectors on the solutions. -/
private theorem add_smul_mul_mul_add_smul_eq_zero (h : IsGammaFamily γ) {P P' : FourVector}
    (hs : minkowski P P = m ^ 2) (hs' : minkowski P' P' = m ^ 2) {X : Matrix n n ℂ}
    (hX : ∀ u u' : n → ℂ, slash γ P *ᵥ u = (m : ℂ) • u → slash γ P' *ᵥ u' = (m : ℂ) • u' →
      diracBar γ u' X u = 0) :
    (slash γ P' + (m : ℂ) • 1) * X * (slash γ P + (m : ℂ) • 1) = 0 := by
  set A : Matrix n n ℂ := slash γ P' + (m : ℂ) • 1 with hA
  set B : Matrix n n ℂ := slash γ P + (m : ℂ) • 1 with hB
  have zero : ∀ χ χ' : n → ℂ, diracBar γ (A *ᵥ χ') X (B *ᵥ χ) = 0 := fun χ χ' =>
    hX _ _ (slash_mulVec_add_smul_mulVec h.toIsClifford hs χ)
      (slash_mulVec_add_smul_mulVec h.toIsClifford hs' χ')
  have h0 : γ 0 * (A * X * B) = 0 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [zero_mulVec]
    funext j
    have hz := zero (Pi.single i 1) (Pi.single j 1)
    have hstar : star (A *ᵥ Pi.single j 1) ᵥ* γ 0
        = star (Pi.single j 1 : n → ℂ) ᵥ* (γ 0 * A) := by
      rw [star_mulVec, vecMul_vecMul]
      congr 1
      rw [hA, conjTranspose_add, conjTranspose_smul, conjTranspose_one, Complex.star_def,
        conj_ofReal, conjTranspose_slash h, Matrix.add_mul, Matrix.mul_assoc,
        h.gamma_zero_mul_self, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    rw [diracBar, ← mulVec_mulVec, dotProduct_mulVec, hstar, ← dotProduct_mulVec,
      mulVec_mulVec, mulVec_mulVec, ← Pi.single_star, star_one, single_one_dotProduct] at hz
    simpa only [Matrix.mul_assoc, Pi.zero_apply] using hz
  have := congrArg (γ 0 * ·) h0
  simpa only [← Matrix.mul_assoc, h.gamma_zero_mul_self, Matrix.one_mul, Matrix.mul_zero]
    using this

section traces

variable (hc : IsClifford γ) (hcard : Fintype.card n = 4) (P P' : FourVector)
include hc hcard

/-- `tr [(p̸' + m) (p̸ + m)] = 4 (p · p' + m²)`. -/
private theorem trace_add_smul_mul_add_smul :
    ((slash γ P' + (m : ℂ) • 1) * (slash γ P + (m : ℂ) • 1)).trace
      = 4 * ((minkowski P P' : ℂ) + m ^ 2) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, trace_add, trace_smul, smul_eq_mul, trace_slash hc, trace_one,
    hcard, trace_slash_mul_slash hc hcard, minkowski_comm P' P]
  push_cast
  ring

/-- `tr [(p̸' + m) v̸ (p̸ + m)] = 4 m v · (p + p')`. -/
private theorem trace_add_smul_mul_slash_mul_add_smul (v : FourVector) :
    ((slash γ P' + (m : ℂ) • 1) * slash γ v * (slash γ P + (m : ℂ) • 1)).trace
      = 4 * m * (minkowski v (P + P') : ℂ) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, trace_add, trace_smul, smul_eq_mul, trace_three_slash hc,
    trace_slash_mul_slash hc hcard, trace_slash hc, minkowski_comm P' v, map_add, ofReal_mul,
    ofReal_add, ofReal_ofNat]
  ring

/-- `tr [(p̸' + m) v̸ (p̸ + m) v̸] = 4 v² (m² - p · p')` for `v` orthogonal to `p` and `p'`. -/
private theorem trace_add_smul_mul_slash_of_orthogonal {v : FourVector}
    (hv : minkowski v P = 0) (hv' : minkowski v P' = 0) :
    ((slash γ P' + (m : ℂ) • 1) * slash γ v * (slash γ P + (m : ℂ) • 1) * slash γ v).trace
      = 4 * (minkowski v v : ℂ) * ((m : ℂ) ^ 2 - minkowski P P') := by
  have c1 := minkowski_comm P' v
  have c2 := minkowski_comm P v
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, trace_add, trace_smul, smul_eq_mul, trace_three_slash hc,
    trace_slash_mul_slash hc hcard, trace_four_slash hc hcard, c1, c2, hv, hv',
    minkowski_comm P' P]
  push_cast
  ring

end traces

/-- If two pairs of form factors give the same matrix elements, the difference of the vertices,
contracted with any `v`, vanishes between the projectors of the two spinors. -/
private theorem projector_mul_sub_mul_projector_eq_zero (h : IsGammaFamily γ) (hm : m ≠ 0)
    {p p' : Momentum} {a b a' b' : ℂ}
    (heq : ∀ u u' : n → ℂ, slash γ (fourMomentum m p) *ᵥ u = (m : ℂ) • u →
      slash γ (fourMomentum m p') *ᵥ u' = (m : ℂ) • u' → ∀ μ,
      a * diracBar γ u' (γ μ) u + b * diracBar γ u' ((2 * (m : ℂ))⁻¹
          • pauliMatrixOf γ (fourMomentum m p' - fourMomentum m p) μ) u
        = a' * diracBar γ u' (γ μ) u + b' * diracBar γ u' ((2 * (m : ℂ))⁻¹
          • pauliMatrixOf γ (fourMomentum m p' - fourMomentum m p) μ) u) (v : FourVector) :
    (slash γ (fourMomentum m p') + (m : ℂ) • 1)
      * ((a - a' + (b - b')) • slash γ v - ((b - b') * (2 * (m : ℂ))⁻¹
        * (minkowski v (fourMomentum m p + fourMomentum m p') : ℂ)) • 1)
      * (slash γ (fourMomentum m p) + (m : ℂ) • 1) = 0 := by
  set P : FourVector := fourMomentum m p with hP
  set P' : FourVector := fourMomentum m p' with hP'
  have hs : minkowski P P = m ^ 2 := minkowski_fourMomentum_self m p
  have hs' : minkowski P' P' = m ^ 2 := minkowski_fourMomentum_self m p'
  have hc := h.toIsClifford
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  set d : ℂ := a - a' with hd
  set e : ℂ := b - b' with he
  set A : Matrix n n ℂ := slash γ P' + (m : ℂ) • 1 with hA
  set B : Matrix n n ℂ := slash γ P + (m : ℂ) • 1 with hB
  -- the operator between the projectors vanishes
  have op : ∀ μ, A * ((d + e) • γ μ - (e * (2 * (m : ℂ))⁻¹ * ((P μ + P' μ : ℝ) : ℂ)) • 1) * B
      = 0 := by
    intro μ
    refine add_smul_mul_mul_add_smul_eq_zero h hs hs' fun u u' hu hu' => ?_
    have g := two_mul_diracBar_gamma h hu hu' μ
    have e1 := heq _ _ hu hu' μ
    rw [diracBar_smul] at e1
    rw [diracBar_sub, diracBar_smul, diracBar_smul, hd, he]
    set V := diracBar γ u' (γ μ) u
    set S := diracBar γ u' 1 u
    set G := diracBar γ u' (pauliMatrixOf γ (P' - P) μ) u
    have h2m : (2 * (m : ℂ))⁻¹ * (2 * m) = 1 := inv_mul_cancel₀ (mul_ne_zero two_ne_zero hm')
    linear_combination e1 + (b - b') * (2 * (m : ℂ))⁻¹ * g - (b - b') * V * h2m
  -- contraction of the index with a four-vector
  have hsum : (d + e) • slash γ v - (e * (2 * (m : ℂ))⁻¹ * (minkowski v (P + P') : ℂ))
        • (1 : Matrix n n ℂ)
      = ∑ μ, ((metricSign μ * v μ : ℝ) : ℂ) • ((d + e) • γ μ
        - (e * (2 * (m : ℂ))⁻¹ * ((P μ + P' μ : ℝ) : ℂ)) • 1) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [slash, minkowski_eq_sum]
    congr 1
    · rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun μ _ => smul_comm _ _ _
    · rw [ofReal_sum, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [smul_smul]
      congr 1
      rw [Pi.add_apply]
      push_cast
      ring
  rw [hsum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, op, smul_zero]

/-- **The form factors are determined**: if `q ≠ 0` and two pairs of numbers give the same
`a ū' γ^μ u + b ū' (i σ^μν q_ν/2m) u` for all solutions `u`, `u'` of the Dirac equation and all
`μ`, then the pairs are equal. -/
theorem formFactors_unique (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (hm : m ≠ 0)
    {p p' : Momentum} (hpp : p ≠ p') {a b a' b' : ℂ}
    (heq : ∀ u u' : n → ℂ, slash γ (fourMomentum m p) *ᵥ u = (m : ℂ) • u →
      slash γ (fourMomentum m p') *ᵥ u' = (m : ℂ) • u' → ∀ μ,
      a * diracBar γ u' (γ μ) u + b * diracBar γ u' ((2 * (m : ℂ))⁻¹
          • pauliMatrixOf γ (fourMomentum m p' - fourMomentum m p) μ) u
        = a' * diracBar γ u' (γ μ) u + b' * diracBar γ u' ((2 * (m : ℂ))⁻¹
          • pauliMatrixOf γ (fourMomentum m p' - fourMomentum m p) μ) u) :
    a = a' ∧ b = b' := by
  set P : FourVector := fourMomentum m p with hP
  set P' : FourVector := fourMomentum m p' with hP'
  have hs : minkowski P P = m ^ 2 := minkowski_fourMomentum_self m p
  have hs' : minkowski P' P' = m ^ 2 := minkowski_fourMomentum_self m p'
  have hc := h.toIsClifford
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  set d : ℂ := a - a' with hd
  set e : ℂ := b - b' with he
  set A : Matrix n n ℂ := slash γ P' + (m : ℂ) • 1 with hA
  set B : Matrix n n ℂ := slash γ P + (m : ℂ) • 1 with hB
  have contr : ∀ v : FourVector,
      A * ((d + e) • slash γ v - (e * (2 * (m : ℂ))⁻¹ * (minkowski v (P + P') : ℂ)) • 1) * B
        = 0 := projector_mul_sub_mul_projector_eq_zero h hm heq
  set s : ℝ := minkowski P P' with hsdef
  have hs1 : m ^ 2 < s := sq_mass_lt_minkowski_fourMomentum hm hpp
  have hsc : minkowski P' P = s := minkowski_comm _ _
  have hsm : (s : ℂ) + m ^ 2 ≠ 0 := by
    rw [← ofReal_pow, ← ofReal_add, ofReal_ne_zero]
    have : 0 < m ^ 2 := by positivity
    linarith
  -- the trace with `v = p + p'`
  have first : (d + e) * (2 * (m : ℂ) ^ 2) - e * ((s : ℂ) + m ^ 2) = 0 := by
    have t := congrArg Matrix.trace (contr (P + P'))
    have t1 : (A * slash γ (P + P') * B).trace = 4 * m * (minkowski (P + P') (P + P') : ℂ) :=
      trace_add_smul_mul_slash_mul_add_smul hc hcard P P' _
    have t2 : (A * B).trace = 4 * ((s : ℂ) + m ^ 2) := trace_add_smul_mul_add_smul hc hcard P P'
    have hq : minkowski (P + P') (P + P') = 2 * (s + m ^ 2) := by
      simp only [map_add, LinearMap.add_apply, hs, hs', hsc, ← hsdef]
      ring
    have expand : A * ((d + e) • slash γ (P + P')
          - (e * (2 * (m : ℂ))⁻¹ * (minkowski (P + P') (P + P') : ℂ)) • 1) * B
        = (d + e) • (A * slash γ (P + P') * B)
          - (e * (2 * (m : ℂ))⁻¹ * (minkowski (P + P') (P + P') : ℂ)) • (A * B) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one]
    rw [expand, trace_sub, trace_smul, trace_smul, t1, t2, hq, trace_zero] at t
    have key : 4 * ((s : ℂ) + m ^ 2) / m
        * ((d + e) * (2 * (m : ℂ) ^ 2) - e * ((s : ℂ) + m ^ 2)) = 0 := by
      rw [← t, smul_eq_mul, smul_eq_mul]
      push_cast
      field_simp
    exact (mul_eq_zero.1 key).resolve_left
      (div_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hsm) hm')
  -- the trace with a vector orthogonal to both momenta
  have second : d + e = 0 := by
    obtain ⟨v, hv, hv', hvv⟩ := exists_orthogonal hm p p'
    rw [← hP] at hv
    rw [← hP'] at hv'
    have t := congrArg (fun X => (X * slash γ v).trace) (contr v)
    have hvP : minkowski v (P + P') = 0 := by
      rw [map_add, hv, hv', add_zero]
    simp only [hvP, ofReal_zero, mul_zero, zero_smul, sub_zero, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.zero_mul, trace_smul, trace_zero, smul_eq_mul] at t
    have t3 : (A * slash γ v * B * slash γ v).trace
        = 4 * (minkowski v v : ℂ) * ((m : ℂ) ^ 2 - s) :=
      trace_add_smul_mul_slash_of_orthogonal hc hcard P P' hv hv'
    rw [t3] at t
    refine (mul_eq_zero.1 t).resolve_right (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0)
      (ofReal_ne_zero.2 hvv)) (sub_ne_zero.2 ?_))
    rw [← ofReal_pow]
    exact fun h => hs1.ne (ofReal_injective h)
  have hde : d = 0 := by
    have e1 : e = -d := by linear_combination second
    have : d * ((s : ℂ) + m ^ 2) = 0 := by
      rw [second, zero_mul, zero_sub, e1, neg_mul, neg_neg] at first
      exact first
    exact (mul_eq_zero.1 this).resolve_right hsm
  have hee : e = 0 := by
    rwa [hde, zero_add] at second
  exact ⟨sub_eq_zero.1 hde, sub_eq_zero.1 hee⟩

end PhysicsMath.ParticlePhysics.RadiativeCorrections
