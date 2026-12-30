module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Kinematics

/-!
# The polarizations of a massive vector particle

A vector particle of momentum `P` with `P·P = M² > 0` has three states of polarization: real
four-vectors `ε_λ` with `P·ε_λ = 0` and `ε_λ·ε_κ = -δ_λκ`. Together with `P/M` they are an
orthonormal frame of Minkowski space, which gives the sum over the polarizations
`∑_λ ε_λ^μ ε_λ^ν = -g^{μν} + P^μ P^ν/M²`. The signature is `(+,-,-,-)`.

## Physical assumptions
None: this is the geometry of Minkowski space. That the states of a massive vector particle are
described by such vectors is an input of the amplitudes in the files that use them.

## Main definitions
- `IsPolarizationTriple P M ε`
- `boostedPolarization M p b`: the vector `(0, b)` of the rest frame, boosted to momentum `p`
- `longitudinalPolarization M p`: `(|p|/M, E p/(M|p|))`

## Main results
- `IsPolarizationTriple.sum_mul`: **the sum over the polarizations**
- `IsPolarizationTriple.sum_minkowski_mul`, `IsPolarizationTriple.sum_sq_minkowski`
- `exists_isPolarizationTriple`: such a triple exists for every `P`
- `exists_isPolarizationTriple_longitudinal`: one that contains the longitudinal one
- `abs_longitudinalPolarization_sub_le`: `ε_L = P/M + O(M/E)`

## Not covered
Complex (circular) polarizations; massless vector particles.

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §21.2
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.WeakBosons

open Matrix PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped RealInnerProductSpace

/-- Three polarizations of a vector particle of momentum `P` and mass `M`. -/
structure IsPolarizationTriple (P : FourVector) (M : ℝ) (ε : Fin 3 → FourVector) : Prop where
  /-- Each polarization is orthogonal to the momentum. -/
  transverse : ∀ i, minkowski P (ε i) = 0
  /-- `ε_i·ε_j = -δ_ij`. -/
  orthonormal : ∀ i j, minkowski (ε i) (ε j) = if i = j then -1 else 0

variable {P : FourVector} {M : ℝ} {ε : Fin 3 → FourVector}

/-- **The sum over the polarizations**: `∑_λ ε_λ^μ ε_λ^ν = -g^{μν} + P^μ P^ν/M²`. -/
theorem IsPolarizationTriple.sum_mul (h : IsPolarizationTriple P M ε) (hM : M ≠ 0)
    (hP : minkowski P P = M ^ 2) (μ ν : Fin 4) :
    ∑ i, ε i μ * ε i ν = -(diagonal metricSign : Matrix (Fin 4) (Fin 4) ℝ) μ ν
      + P μ * P ν / M ^ 2 := by
  set η : Matrix (Fin 4) (Fin 4) ℝ := diagonal metricSign with hη
  set v : Fin 4 → FourVector := Fin.cons (M⁻¹ • P) ε with hv
  set E : Matrix (Fin 4) (Fin 4) ℝ := of v with hE
  have hηη : η * η = 1 := by
    rw [hη, diagonal_mul_diagonal, funext metricSign_mul_self, diagonal_one]
  have hrow : ∀ i j, (E * η * Eᵀ) i j = minkowski (v i) (v j) := by
    intro i j
    rw [minkowski_eq_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hη, mul_diagonal, transpose_apply, hE, of_apply, of_apply]
    ring
  have h00 : minkowski (v 0) (v 0) = 1 := by
    simp only [hv, Fin.cons_zero, map_smul, LinearMap.smul_apply, smul_eq_mul, hP]
    field_simp
  have h0i : ∀ i : Fin 3, minkowski (v 0) (v i.succ) = 0 := fun i => by
    rw [hv, Fin.cons_zero, Fin.cons_succ, map_smul, LinearMap.smul_apply, h.transverse,
      smul_zero]
  have h1 : E * η * Eᵀ = η := by
    ext i j
    rw [hrow, hη]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rw [h00]; simp [metricSign]
      | succ j => rw [h0i, diagonal_apply_ne _ (Fin.succ_ne_zero j).symm]
    | succ i =>
      induction j using Fin.cases with
      | zero => rw [minkowski_comm, h0i, diagonal_apply_ne _ (Fin.succ_ne_zero i)]
      | succ j =>
        have hs : metricSign j.succ = -1 := by fin_cases j <;> simp [metricSign]
        rcases eq_or_ne i j with rfl | hij
        · simp [hv, h.orthonormal, hs]
        · simp [hv, h.orthonormal, hij]
  have h2 : E * (η * Eᵀ * η) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, hηη]
  have h3 : η * (Eᵀ * η * E) = 1 := by
    have := mul_eq_one_comm.1 h2
    simpa only [Matrix.mul_assoc] using this
  have h4 : Eᵀ * η * E = η := by
    have := congrArg (η * ·) h3
    simpa only [← Matrix.mul_assoc, hηη, Matrix.one_mul, Matrix.mul_one] using this
  have h5 := congrFun (congrFun h4 μ) ν
  have h6 : (Eᵀ * η * E) μ ν = P μ * P ν / M ^ 2 - ∑ i, ε i μ * ε i ν := by
    have hentry : ∀ k, (Eᵀ * η) μ k * E k ν = metricSign k * E k μ * E k ν := fun k => by
      rw [hη, mul_diagonal, transpose_apply, mul_comm (E k μ)]
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun k _ => hentry k, Fin.sum_univ_succ]
    have hs : ∀ i : Fin 3, metricSign i.succ = -1 := fun i => by
      fin_cases i <;> simp [metricSign]
    simp only [hE, hv, of_apply, Fin.cons_zero, Fin.cons_succ, hs, Pi.smul_apply, smul_eq_mul,
      neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    have h0 : metricSign 0 = 1 := by simp [metricSign]
    rw [h0]
    field_simp
  rw [h6] at h5
  linear_combination -h5

/-- The sum over the polarizations contracted with two vectors:
`∑_λ (a·ε_λ)(b·ε_λ) = -a·b + (a·P)(b·P)/M²`. -/
theorem IsPolarizationTriple.sum_minkowski_mul (h : IsPolarizationTriple P M ε) (hM : M ≠ 0)
    (hP : minkowski P P = M ^ 2) (a b : FourVector) :
    ∑ i, minkowski a (ε i) * minkowski b (ε i)
      = -minkowski a b + minkowski a P * minkowski b P / M ^ 2 := by
  have h1 : ∑ i, minkowski a (ε i) * minkowski b (ε i)
      = ∑ μ, ∑ ν, metricSign μ * a μ * (metricSign ν * b ν) * ∑ i, ε i μ * ε i ν := by
    simp only [minkowski_eq_sum, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  simp only [h.sum_mul hM hP, minkowski_eq_sum, Fin.sum_univ_four]
  simp [metricSign]
  ring

/-- `∑_λ (a·ε_λ)² = -a·a + (a·P)²/M²`. -/
theorem IsPolarizationTriple.sum_sq_minkowski (h : IsPolarizationTriple P M ε) (hM : M ≠ 0)
    (hP : minkowski P P = M ^ 2) (a : FourVector) :
    ∑ i, minkowski a (ε i) ^ 2 = -minkowski a a + minkowski a P ^ 2 / M ^ 2 := by
  simp only [sq (minkowski _ _)]
  exact h.sum_minkowski_mul hM hP a a

/-- `∑_λ ε_λ·ε_λ = -3`. -/
theorem IsPolarizationTriple.sum_minkowski_self (h : IsPolarizationTriple P M ε) :
    ∑ i, minkowski (ε i) (ε i) = -3 := by
  simp [h.orthonormal]

/-- The polarizations of momentum `P` are also those of `-P`. -/
theorem IsPolarizationTriple.neg (h : IsPolarizationTriple P M ε) :
    IsPolarizationTriple (-P) M ε :=
  ⟨fun i => by rw [map_neg, LinearMap.neg_apply, h.transverse, neg_zero], h.orthonormal⟩

/-! ### Existence -/

/-- The four-vector with time component `t` and space components `x`. -/
def fourVec (t : ℝ) (x : Momentum) : FourVector := ![t, x 0, x 1, x 2]

theorem minkowski_fourVec (t t' : ℝ) (x y : Momentum) :
    minkowski (fourVec t x) (fourVec t' y) = t * t' - ⟪x, y⟫ := by
  rw [minkowski_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [fourVec, cons_val_zero, cons_val_one, cons_val, RCLike.inner_apply, conj_trivial]
  ring

theorem fourMomentum_eq_fourVec (m : ℝ) (p : Momentum) :
    fourMomentum m p = fourVec (particleEnergy m p) p := rfl

/-- The vector `(0, b)` of the rest frame of a particle of mass `M`, boosted to the momentum
`p`. -/
noncomputable def boostedPolarization (M : ℝ) (p b : Momentum) : FourVector :=
  fourVec (⟪p, b⟫ / M) (b + (⟪p, b⟫ / (M * (M + particleEnergy M p))) • p)

/-- The boosts of an orthonormal basis are the polarizations of momentum `p`. -/
theorem isPolarizationTriple_boosted (hM : 0 < M) (p : Momentum)
    (b : OrthonormalBasis (Fin 3) ℝ Momentum) :
    IsPolarizationTriple (fourMomentum M p) M fun i => boostedPolarization M p (b i) := by
  have hE : particleEnergy M p ^ 2 = ‖p‖ ^ 2 + M ^ 2 := Mathematics.shellEnergy_sq _ _
  have hD : M * (M + particleEnergy M p) ≠ 0 :=
    (mul_pos hM (add_pos_of_pos_of_nonneg hM (particleEnergy_nonneg _ _))).ne'
  have hD' : M + particleEnergy M p ≠ 0 := (mul_ne_zero_iff.1 hD).2
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rw [fourMomentum_eq_fourVec, boostedPolarization, minkowski_fourVec, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    linear_combination ⟪p, b i⟫ * hE
  · have hij : ⟪b i, b j⟫ = if i = j then (1 : ℝ) else 0 := orthonormal_iff_ite.1 b.orthonormal i j
    have key : minkowski (boostedPolarization M p (b i)) (boostedPolarization M p (b j))
        = -⟪b i, b j⟫ := by
      rw [boostedPolarization, boostedPolarization, minkowski_fourVec]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm p (b i)]
      field_simp
      linear_combination (⟪p, b i⟫ * ⟪p, b j⟫) * hE
    rw [key, hij]
    split_ifs <;> simp

/-- **Polarizations exist** for every momentum with `P·P = M² > 0`. -/
theorem exists_isPolarizationTriple (hM : 0 < M) (hP : minkowski P P = M ^ 2) :
    ∃ ε, IsPolarizationTriple P M ε := by
  have key : ∀ Q : FourVector, minkowski Q Q = M ^ 2 → 0 ≤ Q 0 →
      ∃ ε, IsPolarizationTriple Q M ε := by
    intro Q hQ h0
    set p : Momentum := !₂[Q 1, Q 2, Q 3] with hp
    have hQp : Q = fourVec (Q 0) p := by
      funext μ
      fin_cases μ <;> simp [fourVec, hp]
    have hE : particleEnergy M p = Q 0 := by
      rw [hQp, minkowski_fourVec, real_inner_self_eq_norm_sq] at hQ
      rw [particleEnergy, Mathematics.shellEnergy,
        show ‖p‖ ^ 2 + M ^ 2 = Q 0 ^ 2 by linear_combination -hQ, Real.sqrt_sq h0]
    have h := isPolarizationTriple_boosted hM p
      ((EuclideanSpace.basisFun (Fin 3) ℝ))
    rw [fourMomentum_eq_fourVec, hE, ← hQp] at h
    exact ⟨_, h⟩
  rcases le_total 0 (P 0) with h0 | h0
  · exact key P hP h0
  · obtain ⟨ε, hε⟩ := key (-P)
      (by rwa [map_neg, map_neg, LinearMap.neg_apply, neg_neg]) (by simpa using h0)
    exact ⟨ε, by simpa only [neg_neg] using hε.neg⟩

/-! ### The longitudinal polarization -/

/-- The longitudinal polarization `(|p|/M, E p/(M|p|))`, along the momentum. -/
noncomputable def longitudinalPolarization (M : ℝ) (p : Momentum) : FourVector :=
  fourVec (‖p‖ / M) ((particleEnergy M p / (M * ‖p‖)) • p)

/-- It is the boost of the unit vector along the momentum. -/
theorem boostedPolarization_unit (hM : 0 < M) {p : Momentum} (hp : p ≠ 0) :
    boostedPolarization M p (‖p‖⁻¹ • p) = longitudinalPolarization M p := by
  have hr : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have hE : particleEnergy M p ^ 2 = ‖p‖ ^ 2 + M ^ 2 := Mathematics.shellEnergy_sq _ _
  have hD : M + particleEnergy M p ≠ 0 :=
    (add_pos_of_pos_of_nonneg hM (particleEnergy_nonneg _ _)).ne'
  have h1 : ⟪p, ‖p‖⁻¹ • p⟫ = ‖p‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [boostedPolarization, longitudinalPolarization, h1, ← add_smul]
  congr 2
  have := hM.ne'
  field_simp
  linear_combination -hE

/-- A triple of polarizations whose third one is the longitudinal one. -/
theorem exists_isPolarizationTriple_longitudinal (hM : 0 < M) {p : Momentum} (hp : p ≠ 0) :
    ∃ ε, IsPolarizationTriple (fourMomentum M p) M ε ∧ ε 2 = longitudinalPolarization M p := by
  have hu : ‖‖p‖⁻¹ • p‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hp
  have hon : Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict fun _ => ‖p‖⁻¹ • p) :=
    ⟨fun _ => hu, fun a b hab => (hab (Subsingleton.elim a b)).elim⟩
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨_, isPolarizationTriple_boosted hM p b, ?_⟩
  rw [hb 2 rfl, boostedPolarization_unit hM hp]

/-- `ε_L(p)·ε_L(-p) = p·p'/M²` with `p' = (E, -p)`: for two particles moving apart it is large at
high energy. -/
theorem minkowski_longitudinal_neg (hM : M ≠ 0) {p : Momentum} (hp : p ≠ 0) :
    minkowski (longitudinalPolarization M p) (longitudinalPolarization M (-p))
      = minkowski (fourMomentum M p) (fourMomentum M (-p)) / M ^ 2 := by
  have hr : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  rw [longitudinalPolarization, longitudinalPolarization, minkowski_fourMomentum,
    minkowski_fourVec, particleEnergy_neg, norm_neg, real_inner_smul_left,
    real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- **At high energy the longitudinal polarization is along the momentum**: `ε_L = P/M` up to
terms of the order `M/E`. -/
theorem abs_longitudinalPolarization_sub_le (hM : 0 < M) {p : Momentum} (hp : p ≠ 0)
    (μ : Fin 4) :
    |longitudinalPolarization M p μ - fourMomentum M p μ / M| ≤ M / particleEnergy M p := by
  have hr : 0 < ‖p‖ := norm_pos_iff.2 hp
  set E := particleEnergy M p with hE
  have hE2 : E ^ 2 = ‖p‖ ^ 2 + M ^ 2 := Mathematics.shellEnergy_sq _ _
  have hrE : ‖p‖ ≤ E := norm_le_particleEnergy M p
  have hE0 : 0 < E := hr.trans_le hrE
  have h1 : 0 ≤ (E - ‖p‖) / M := div_nonneg (sub_nonneg.2 hrE) hM.le
  have h2 : (E - ‖p‖) / M ≤ M / E := by
    rw [div_le_div_iff₀ hM hE0]
    nlinarith [mul_le_mul_of_nonneg_left hrE hr.le]
  have key : ∀ c : ℝ, |c| ≤ 1 → |(E - ‖p‖) / M * c| ≤ M / E := fun c hc => by
    rw [abs_mul, abs_of_nonneg h1]
    exact (mul_le_of_le_one_right h1 hc).trans h2
  have hspace : ∀ j : Fin 3, |E / (M * ‖p‖) * p j - p j / M| ≤ M / E := by
    intro j
    have hj : |p j / ‖p‖| ≤ 1 := by
      rw [abs_div, abs_of_pos hr, div_le_one hr]
      exact PiLp.norm_apply_le p j
    have e : E / (M * ‖p‖) * p j - p j / M = (E - ‖p‖) / M * (p j / ‖p‖) := by
      field_simp
    rw [e]
    exact key _ hj
  have h0 : |‖p‖ / M - E / M| ≤ M / E := by
    have e : ‖p‖ / M - E / M = (E - ‖p‖) / M * (-1) := by ring
    rw [e]
    exact key _ (by simp)
  fin_cases μ <;>
    simp only [longitudinalPolarization, fourVec, fourMomentum, ← hE, PiLp.smul_apply,
      smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  · exact h0
  · exact hspace 0
  · exact hspace 1
  · exact hspace 2

end PhysicsMath.ParticlePhysics.WeakBosons
