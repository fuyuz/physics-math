module

public import PhysicsMath.CondensedMatter.ChernInsulators.HallConductance
public import PhysicsMath.Mathematics.SpectralProjectionFamily
public import PhysicsMath.QuantumMechanics.TimeReversal.Kramers

/-!
# Bands with time reversal symmetry: no Hall effect

The Bloch states of a two-dimensional crystal with half-integer spin and time reversal symmetry
satisfy `W H̄(k) W† = H(-k)`, where `Θψ = W ψ̄` and `W W̄ = -1`. Time reversal takes the states at
`k` into states at `-k`. Hence the Berry curvature of the filled states is odd, the Chern number
and the Hall conductance vanish, and the number of filled bands is even: at `k = 0` they form
Kramers pairs.

## Physical assumptions
Non-interacting electrons, translation invariance, time reversal symmetry with `Θ² = -1`. The
family `P(k)` or the Hamiltonian `H(k)` and the matrix `W` are inputs that describe the system.

## Main definitions
- `timeReversed W P`: `k ↦ W P̄(-k) W†`
- `IsKramersFamily W P`: a continuous periodic family of orthogonal projections with
  `W P̄(k) W† = P(-k)`
- `IsTimeReversalBand W P`: a band (twice differentiable) with this symmetry

## Main results
- `chernNumber_timeReversed`: `C (W P̄(-k) W†) = -C (P)`
- `IsTimeReversalBand.berryCurvature_neg`: the curvature is odd
- `IsTimeReversalBand.chernNumber_eq_zero`: `C = 0`
- `hallConductivity_eq_zero_of_timeReversal`: **the Hall conductance vanishes**
- `IsKramersFamily.exists_rank_eq_two_mul`: the number of filled bands is even
- `isTimeReversalBand_filledBand`: the filled states of a gapped symmetric Hamiltonian

## Not covered
Interactions; disorder (there is no crystal momentum without translation invariance); three
dimensions.

## References
- C. L. Kane, E. J. Mele, *Z₂ topological order and the quantum spin Hall effect*, Phys. Rev.
  Lett. **95**, 146802 (2005)
- L. Fu, C. L. Kane, *Time reversal polarization and a Z₂ adiabatic spin pump*, Phys. Rev. B
  **74**, 195312 (2006)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumSpinHall

open Matrix Complex MeasureTheory Set
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators
open PhysicsMath.QuantumMechanics.TimeReversal
open scoped Real ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The band of the time-reversed states, `k ↦ W P̄(-k) W†`. -/
def timeReversed (W : Matrix n n ℂ) (P : ℝ × ℝ → Matrix n n ℂ) (k : ℝ × ℝ) : Matrix n n ℂ :=
  W * (P (-k)).map (starRingEnd ℂ) * Wᴴ

/-- A **continuous family of bands with time reversal symmetry**: orthogonal projections `P(k)`,
continuous and of period `2π`, with `W P̄(k) W† = P(-k)` for a unitary `W` with `W W̄ = -1`. -/
structure IsKramersFamily (W : Matrix n n ℂ) (P : ℝ × ℝ → Matrix n n ℂ) : Prop where
  /-- `W` is unitary. -/
  unitary : Wᴴ * W = 1
  /-- `Θ² = -1`. -/
  sq_neg : W * W.map (starRingEnd ℂ) = -1
  /-- The projections depend continuously on the momentum. -/
  continuous : Continuous P
  /-- They are orthogonal projections. -/
  isHermitian : ∀ k, (P k).IsHermitian
  /-- They are idempotent. -/
  idem : ∀ k, P k * P k = P k
  /-- Period `2π` in the first component of the momentum. -/
  periodic_fst : ∀ k, P (k + (2 * π, 0)) = P k
  /-- Period `2π` in the second component of the momentum. -/
  periodic_snd : ∀ k, P (k + (0, 2 * π)) = P k
  /-- **Time reversal symmetry.** -/
  symm : ∀ k, W * (P k).map (starRingEnd ℂ) * Wᴴ = P (-k)

/-- A **band with time reversal symmetry**: a band with `W P̄(k) W† = P(-k)`, `W W̄ = -1`. -/
structure IsTimeReversalBand (W : Matrix n n ℂ) (P : ℝ × ℝ → Matrix n n ℂ) : Prop
    extends IsBand P where
  /-- `W` is unitary. -/
  unitary : Wᴴ * W = 1
  /-- `Θ² = -1`. -/
  sq_neg : W * W.map (starRingEnd ℂ) = -1
  /-- **Time reversal symmetry.** -/
  symm : ∀ k, W * (P k).map (starRingEnd ℂ) * Wᴴ = P (-k)

variable {W : Matrix n n ℂ} {P : ℝ × ℝ → Matrix n n ℂ}

theorem IsTimeReversalBand.isKramersFamily (hP : IsTimeReversalBand W P) :
    IsKramersFamily W P where
  unitary := hP.unitary
  sq_neg := hP.sq_neg
  continuous := continuous_matrix hP.toIsBand.toIsPeriodicIdempotent.continuous_apply
  isHermitian := hP.isHermitian
  idem := hP.idem
  periodic_fst := hP.periodic_fst
  periodic_snd := hP.periodic_snd
  symm := hP.symm

/-! ### The curvature is odd -/

private noncomputable def conjugation (W : Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => W * M.map (starRingEnd ℂ) * Wᴴ
      map_add' := fun A B => by
        rw [Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A => by
        have h : (c • A).map (starRingEnd ℂ) = c • A.map (starRingEnd ℂ) := by
          ext
          simp
        rw [h, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

omit [DecidableEq n] in
private theorem matrixDeriv_timeReversed (hP : IsBand P) (e k : ℝ × ℝ) :
    matrixDeriv e (timeReversed W P) k
      = -(W * (matrixDeriv e P (-k)).map (starRingEnd ℂ) * Wᴴ) := by
  ext i j
  have hd : ∀ a b, HasFDerivAt (fun q => P (-q) a b)
      ((fderiv ℝ (fun x => P x a b) (-k)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) k :=
    fun a b => (((hP.smooth (-k) a b).differentiableAt two_ne_zero).hasFDerivAt).comp k
      (hasFDerivAt_id k).neg
  have hc : ∀ a b, HasFDerivAt (fun q => conj (P (-q) a b))
      (conjCLE.toContinuousLinearMap.comp
        ((fderiv ℝ (fun x => P x a b) (-k)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ)))) k :=
    fun a b => conjCLE.toContinuousLinearMap.hasFDerivAt.comp k (hd a b)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun b _ =>
    (HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => (hc a b).const_mul (W i a)).mul_const
      (Wᴴ b j)
  have he : (fun q => timeReversed W P q i j)
      = fun q => ∑ b, (∑ a, W i a * conj (P (-q) a b)) * Wᴴ b j := by
    funext q
    simp only [timeReversed, Matrix.mul_apply, map_apply]
  rw [matrixDeriv_apply, he, hsum.fderiv, Matrix.neg_apply]
  simp only [Matrix.mul_apply, map_apply, matrixDeriv_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply, map_neg, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- The time-reversed family of a band is a band. -/
theorem isBand_timeReversed (hW : Wᴴ * W = 1) (hP : IsBand P) : IsBand (timeReversed W P) where
  smooth k i j := by
    have h : ∀ a b, ContDiffAt ℝ 2 (fun q => conj (P (-q) a b)) k := fun a b =>
      conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp k
        ((hP.smooth (-k) a b).comp k contDiff_neg.contDiffAt)
    have he : (fun q => timeReversed W P q i j)
        = fun q => ∑ b, (∑ a, W i a * conj (P (-q) a b)) * Wᴴ b j := by
      funext q
      simp only [timeReversed, Matrix.mul_apply, map_apply]
    rw [he]
    exact ContDiffAt.sum fun b _ =>
      (ContDiffAt.sum fun a _ => contDiffAt_const.mul (h a b)).mul contDiffAt_const
  idem k := by
    have h : (P (-k)).map (starRingEnd ℂ) * (P (-k)).map (starRingEnd ℂ)
        = (P (-k)).map (starRingEnd ℂ) := by
      rw [← Matrix.map_mul, hP.idem]
    simp only [timeReversed, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul,
      ← Matrix.mul_assoc ((P (-k)).map (starRingEnd ℂ)), h]
  periodic_fst k := by
    have h : P (-(k + (2 * π, 0))) = P (-k) := by
      rw [← hP.periodic_fst (-(k + (2 * π, 0)))]
      congr 1
      abel
    rw [timeReversed, timeReversed, h]
  periodic_snd k := by
    have h : P (-(k + (0, 2 * π))) = P (-k) := by
      rw [← hP.periodic_snd (-(k + (0, 2 * π)))]
      congr 1
      abel
    rw [timeReversed, timeReversed, h]
  isHermitian k := by
    have h : ((P (-k)).map (starRingEnd ℂ)).IsHermitian :=
      (hP.isHermitian (-k)).map _ fun _ => rfl
    exact isHermitian_mul_mul_conjTranspose W h

/-- The curvature of the time-reversed band at `k` is minus that of the band at `-k`. -/
theorem berryCurvature_timeReversed (hW : Wᴴ * W = 1) (hP : IsBand P) (k : ℝ × ℝ) :
    berryCurvature (timeReversed W P) k = -berryCurvature P (-k) := by
  have hmul : ∀ A B : Matrix n n ℂ, W * A.map (starRingEnd ℂ) * Wᴴ
      * (W * B.map (starRingEnd ℂ) * Wᴴ) = W * (A * B).map (starRingEnd ℂ) * Wᴴ := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul, Matrix.map_mul, Matrix.mul_assoc]
  have htr : ∀ A : Matrix n n ℂ,
      (W * A.map (starRingEnd ℂ) * Wᴴ).trace = conj A.trace := by
    intro A
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
    simp [Matrix.trace]
  have h : conj (berryCurvature P (-k)) = -berryCurvature P (-k) :=
    hP.star_berryCurvature (-k)
  rw [← h, berryCurvature, berryCurvature, projectionCurvature, projectionCurvature,
    matrixDeriv_timeReversed hP, matrixDeriv_timeReversed hP, timeReversed]
  have hsub : ∀ A B : Matrix n n ℂ, W * (A - B).map (starRingEnd ℂ) * Wᴴ
      = W * A.map (starRingEnd ℂ) * Wᴴ - W * B.map (starRingEnd ℂ) * Wᴴ := by
    intro A B
    rw [Matrix.map_sub _ (map_sub _), Matrix.mul_sub, Matrix.sub_mul]
  simp only [neg_mul_neg, hmul, ← hsub, htr]

/-- **Time reversal reverses the Chern number.** -/
theorem chernNumber_timeReversed (hW : Wᴴ * W = 1) (hP : IsBand P) :
    chernNumber (timeReversed W P) = -chernNumber P := by
  have key : (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        berryCurvature (timeReversed W P) (x, y))
      = -∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, berryCurvature P (x, y) := by
    simp only [berryCurvature_timeReversed hW hP, Prod.neg_mk, intervalIntegral.integral_neg,
      neg_inj]
    set g : ℝ → ℝ → ℂ := fun x y => berryCurvature P (x, y) with hg
    change (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, g (-x) (-y))
      = ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, g x y
    have h1 : ∀ x, (∫ y in (0 : ℝ)..2 * π, g x (-y)) = ∫ y in -(2 * π)..0, g x y := fun x => by
      rw [intervalIntegral.integral_comp_neg (fun y => g x y), neg_zero]
    simp only [h1]
    rw [intervalIntegral.integral_comp_neg (fun x => ∫ y in -(2 * π)..0, g x y), neg_zero]
    have h2 := hP.toIsPeriodicIdempotent.integral_curvature_period (-(2 * π)) (-(2 * π))
    rwa [neg_add_cancel] at h2
  rw [chernNumber_eq_integral, chernNumber_eq_integral, key, mul_neg]

namespace IsTimeReversalBand

theorem timeReversed_eq (hP : IsTimeReversalBand W P) : timeReversed W P = P := by
  funext k
  rw [timeReversed, hP.symm, neg_neg]

/-- **The Berry curvature is odd** in a band with time reversal symmetry. -/
theorem berryCurvature_neg (hP : IsTimeReversalBand W P) (k : ℝ × ℝ) :
    berryCurvature P (-k) = -berryCurvature P k := by
  have h := berryCurvature_timeReversed hP.unitary hP.toIsBand k
  rw [hP.timeReversed_eq] at h
  rw [h, neg_neg]

/-- **The Chern number of a band with time reversal symmetry vanishes.** -/
theorem chernNumber_eq_zero (hP : IsTimeReversalBand W P) : chernNumber P = 0 := by
  have h := chernNumber_timeReversed hP.unitary hP.toIsBand
  rw [hP.timeReversed_eq] at h
  exact CharZero.eq_neg_self_iff.1 h

end IsTimeReversalBand

/-! ### The number of bands is even -/

namespace IsKramersFamily

/-- The number of bands `tr P(k)` does not depend on the momentum. -/
theorem trace_eq (hP : IsKramersFamily W P) (k k' : ℝ × ℝ) : (P k).trace = (P k').trace := by
  have h : ∀ k, ∃ r : ℕ, (P k).trace = r := fun k => by
    obtain ⟨r, _, _, _, _, hr⟩ := exists_factorization_of_idempotent (hP.idem k)
    exact ⟨r, hr⟩
  choose r hr using h
  have hc : Continuous fun k => ((r k : ℝ)) := by
    have : (fun k => ((r k : ℝ))) = fun k => (P k).trace.re := by
      funext k
      rw [hr, natCast_re]
    rw [this]
    exact continuous_re.comp hP.continuous.matrix_trace
  have : r k = r k' := by
    by_contra hne
    wlog hlt : r k < r k' generalizing k k'
    · exact this k' k (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have h1 : ((r k : ℝ)) + 1 ≤ r k' := by exact_mod_cast hlt
    obtain ⟨x, hx⟩ : (r k : ℝ) + 1 / 2 ∈ range fun k => ((r k : ℝ)) :=
      intermediate_value_univ k k' hc ⟨by linarith, by linarith⟩
    have h2 : 2 * r x = 2 * r k + 1 := by
      have : (2 : ℝ) * r x = 2 * r k + 1 := by
        simp only at hx
        rw [hx]
        ring
      exact_mod_cast this
    omega
  rw [hr, hr, this]

/-- **The number of bands is even**: at `k = 0` the states form Kramers pairs. -/
theorem exists_rank_eq_two_mul (hP : IsKramersFamily W P) :
    ∃ r : ℕ, ∀ k, (P k).trace = (2 * r : ℕ) := by
  set Θ := matrixAntiunitary W hP.unitary
  have hsymm : W * (P 0).map (starRingEnd ℂ) = P 0 * W := by
    have h := congrArg (· * W) (hP.symm 0)
    simpa only [Matrix.mul_assoc, hP.unitary, Matrix.mul_one, neg_zero] using h
  have hc := (matrixAntiunitary_commute_iff hP.unitary (P 0)).2 hsymm
  set f := toEuclideanLin (P 0) with hf
  have heven : Even (Module.finrank ℂ (LinearMap.range f)) := by
    refine even_finrank_of_antiunitary_mem Θ (matrixAntiunitary_sq_neg hP.unitary hP.sq_neg) _
      fun x hx => ?_
    obtain ⟨y, rfl⟩ := hx
    exact ⟨Θ y, (hc y).symm⟩
  have hproj : LinearMap.IsProj (LinearMap.range f) f := by
    refine ⟨fun x => LinearMap.mem_range_self f x, fun x hx => ?_⟩
    obtain ⟨y, rfl⟩ := hx
    ext1
    rw [hf, toLpLin_apply, toLpLin_apply, mulVec_mulVec, hP.idem]
  have htr : (P 0).trace = Module.finrank ℂ (LinearMap.range f) := by
    rw [← hproj.trace, hf, toEuclideanLin_eq_toLin_orthonormal, trace_toLin_eq]
  obtain ⟨r, hr⟩ := heven
  exact ⟨r, fun k => by rw [hP.trace_eq k 0, htr, hr, two_mul]⟩

end IsKramersFamily

/-! ### Gapped Hamiltonians -/

variable {H : ℝ × ℝ → Matrix n n ℂ} {μ : ℝ}

/-- **The filled states of a gapped Hamiltonian with time reversal symmetry**,
`W H̄(k) W† = H(-k)`, form a band with time reversal symmetry. -/
theorem isTimeReversalBand_filledBand (hH : IsGappedHamiltonian H μ) (hW : Wᴴ * W = 1)
    (hsq : W * W.map (starRingEnd ℂ) = -1)
    (hs : ∀ k, W * (H k).map (starRingEnd ℂ) * Wᴴ = H (-k)) :
    IsTimeReversalBand W hH.filledBand where
  toIsBand := hH.isBand
  unitary := hW
  sq_neg := hsq
  symm k := by
    have h : ((H k).map (starRingEnd ℂ)).IsHermitian := (hH.isHermitian k).map _ fun _ => rfl
    have h' := isHermitian_mul_mul_conjTranspose W h
    have e : ∀ (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian), A = B →
        spectralProjection A hA μ = spectralProjection B hB μ := by
      rintro A _ hA hB rfl
      rfl
    rw [IsGappedHamiltonian.filledBand, IsGappedHamiltonian.filledBand,
      ← spectralProjection_map_conj (hH.isHermitian k) h,
      ← spectralProjection_unitary_conj h hW h']
    exact e _ _ _ _ (hs k)

/-- **Time reversal symmetry forbids a Hall effect**: the Hall conductance of a gapped system
with time reversal symmetry vanishes. -/
theorem hallConductivity_eq_zero_of_timeReversal (hH : IsGappedHamiltonian H μ)
    (hW : Wᴴ * W = 1) (hsq : W * W.map (starRingEnd ℂ) = -1)
    (hs : ∀ k, W * (H k).map (starRingEnd ℂ) * Wᴴ = H (-k)) (e ħ : ℝ) :
    hallConductivity e ħ H hH.eigenvectors hH.energies hH.filled = 0 := by
  rw [hH.hallConductivity_eq,
    (isTimeReversalBand_filledBand hH hW hsq hs).chernNumber_eq_zero, mul_zero]

end PhysicsMath.CondensedMatter.QuantumSpinHall
