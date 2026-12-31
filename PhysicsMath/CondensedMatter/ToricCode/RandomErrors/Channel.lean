module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhysicsMath.CondensedMatter.ToricCode.RandomErrors.Decoder
public import PhysicsMath.QuantumMechanics.Channels.TraceDistance

/-!
# Noise, measurement and correction as one channel

The stored state is a ground state of the toric code on a two-dimensional complex. First every
qubit is flipped with the probability `p` (the noise applies `Z^e` for a random chain `e`), then
the syndrome `s` of the stars is measured, and then the chain `dec s` of the decoder is applied.
Together this is a channel `N`. On a state of the code, `N ρ = (1 - P) ρ + (rest of trace P)`, where
`P` is the probability that the decoder fails. So `N ρ` and `ρ` differ in the trace distance by at
most `P`: whatever one measures, the probabilities of the outcomes change by at most `P`.

## Physical assumptions
None beyond the postulates of quantum mechanics. The inputs of the model: the flips of different
qubits are independent and of the same probability, the syndrome is measured perfectly and the
correction is applied perfectly.

## Main definitions
- `SyndromeCorrection d B P`: errors `U e`, measured through projections `Π s`
- `Complex2.zCorrection`, `Complex2.xCorrection`: `Z` errors measured by the stars, and `X` errors
  measured by the plaquettes
- `SyndromeCorrection.channel`: the noise, the measurement and the correction

## Main results
- `SyndromeCorrection.isChannel_channel`, `SyndromeCorrection.channel_apply`
- `SyndromeCorrection.traceDistance_le`
- `traceDistance_zCorrection_le`, `traceDistance_xCorrection_le`

## Not covered
Faulty measurements and faulty gates (fault tolerance), and errors of both kinds at once.

## References
- E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*, J. Math. Phys.
  **43**, 4452 (2002), doi 10.1063/1.1499754
-/

@[expose] public section

open Matrix Finset
open scoped InnerProductSpace ComplexOrder

namespace PhysicsMath.CondensedMatter.ToricCode

open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Channels
  PhysicsMath.QuantumMechanics.MixedStates PhysicsMath.QuantumMechanics.Foundations

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]

/-- A family of errors `U e` of the qubits, a measurement of their syndrome `d e` with the
projections `Π s`, and a code `P` on which the chains of `B` act trivially. -/
structure SyndromeCorrection (d : Matrix V E (ZMod 2)) (B : Submodule (ZMod 2) (E → ZMod 2))
    (P : QubitOp E) where
  /-- The error of the chain `e`. -/
  U : (E → ZMod 2) → QubitOp E
  /-- The projection on the outcome `s` of the measurement. -/
  proj : (V → ZMod 2) → QubitOp E
  /-- The errors are Hermitian. -/
  isHermitian_U : ∀ e, (U e)ᴴ = U e
  /-- The errors multiply as their chains add. -/
  U_mul : ∀ a b, U a * U b = U (a + b)
  /-- The empty chain is no error. -/
  U_zero : U 0 = 1
  /-- The outcomes are described by projections. -/
  isHermitian_proj : ∀ s, (proj s)ᴴ = proj s
  /-- Projections square to themselves. -/
  proj_mul_self : ∀ s, proj s * proj s = proj s
  /-- Some outcome occurs. -/
  sum_proj : ∑ s, proj s = 1
  /-- On the code the measurement finds the syndrome of the error. -/
  proj_mul_U_mul : ∀ s e, proj s * U e * P = if s = d *ᵥ e then U e * P else 0
  /-- The chains of `B` act trivially on the code. -/
  U_mul_code : ∀ z ∈ B, U z * P = P
  /-- The code is described by an orthogonal projection. -/
  isStarProjection_code : IsStarProjection P

namespace SyndromeCorrection

variable {d : Matrix V E (ZMod 2)} {B : Submodule (ZMod 2) (E → ZMod 2)} {P : QubitOp E}
  (S : SyndromeCorrection d B P) (dec : (V → ZMod 2) → E → ZMod 2) {p : ℝ}

/-- The Kraus operator for the error `e` and the outcome `s` of the measurement:
`√(prob e) U(dec s) Π_s U(e)`. -/
noncomputable def kraus (p : ℝ) (x : (V → ZMod 2) × (E → ZMod 2)) : QubitOp E :=
  (√(chainWeight p x.2) : ℂ) • (S.U (dec x.1) * S.proj x.1 * S.U x.2)

/-- The random errors, the measurement of the syndrome and the correction, as one map. -/
noncomputable def channel (p : ℝ) :
    SuperOp (EuclideanSpace ℂ (E → ZMod 2)) (EuclideanSpace ℂ (E → ZMod 2)) :=
  krausMap fun x => Complex2.toHilbert (S.kraus dec p x)

private theorem U_mul_self (e : E → ZMod 2) : S.U e * S.U e = 1 := by
  rw [S.U_mul, add_self_binary, S.U_zero]

private theorem sum_conjTranspose_mul_kraus (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∑ x, (S.kraus dec p x)ᴴ * S.kraus dec p x = 1 := by
  have h : ∀ s e, (S.kraus dec p (s, e))ᴴ * S.kraus dec p (s, e)
      = (chainWeight p e : ℂ) • (S.U e * S.proj s * S.U e) := by
    intro s e
    have hsq : star (√(chainWeight p e) : ℂ) * √(chainWeight p e) = chainWeight p e := by
      rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (chainWeight_nonneg h0 h1 e)]
    have hU : ∀ A : QubitOp E, S.U (dec s) * (S.U (dec s) * A) = A := fun A => by
      rw [← mul_assoc, S.U_mul_self, one_mul]
    have hproj : ∀ A : QubitOp E, S.proj s * (S.proj s * A) = S.proj s * A := fun A => by
      rw [← mul_assoc, S.proj_mul_self]
    rw [kraus, conjTranspose_smul, smul_mul_smul_comm, hsq, conjTranspose_mul, conjTranspose_mul,
      S.isHermitian_U, S.isHermitian_U, S.isHermitian_proj]
    simp only [mul_assoc, hU, hproj]
  rw [Fintype.sum_prod_type_right]
  have h2 : ∀ e : E → ZMod 2, ∑ s, (S.kraus dec p (s, e))ᴴ * S.kraus dec p (s, e)
      = (chainWeight p e : ℂ) • 1 := by
    intro e
    simp only [h]
    rw [← smul_sum, ← sum_mul, ← mul_sum, S.sum_proj, mul_one, S.U_mul_self]
  simp only [h2]
  rw [← sum_smul, ← Complex.ofReal_sum, sum_chainWeight, Complex.ofReal_one, one_smul]

/-- **Noise, measurement and correction form a channel.** -/
theorem isChannel_channel (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsChannel (S.channel dec p) := by
  refine isChannel_krausMap _ ?_
  have hadj : ∀ A : QubitOp E, (Complex2.toHilbert A).adjoint = Complex2.toHilbert Aᴴ :=
    fun A => (map_star Complex2.toHilbert A).symm
  simp only [hadj, ← ContinuousLinearMap.mul_def, ← map_mul, ← map_sum]
  rw [S.sum_conjTranspose_mul_kraus dec h0 h1, map_one]

private theorem kraus_mul_code (p : ℝ) (s : V → ZMod 2) (e : E → ZMod 2) :
    S.kraus dec p (s, e) * P
      = if s = d *ᵥ e then
          (√(chainWeight p e) : ℂ) • (S.U (e + dec (d *ᵥ e)) * P)
        else 0 := by
  have h : S.kraus dec p (s, e) * P
      = (√(chainWeight p e) : ℂ) • (S.U (dec s) * (S.proj s * S.U e * P)) := by
    simp only [kraus, smul_mul_assoc, mul_assoc]
  rw [h, S.proj_mul_U_mul]
  split_ifs with hs
  · rw [← mul_assoc, S.U_mul, add_comm (dec s), hs]
  · rw [mul_zero, smul_zero]

/-- **The action on a state of the code**: `N ρ = ∑_e prob(e) U(z) ρ U(z)`, where `z` is the closed
chain that is left after the correction. -/
theorem channel_apply (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (ρ : DensityOperator (EuclideanSpace ℂ (E → ZMod 2)))
    (hρ : IsCodeState (Complex2.toHilbert P) ρ) :
    S.channel dec p ρ.op
      = ∑ e, (chainWeight p e : ℂ) • (Complex2.toHilbert (S.U (e + dec (d *ᵥ e))) * ρ.op
          * Complex2.toHilbert (S.U (e + dec (d *ᵥ e)))) := by
  set Q := Complex2.toHilbert P with hQ
  have hQs : star Q = Q := (S.isStarProjection_code.map Complex2.toHilbert).isSelfAdjoint
  have hUs : ∀ b : E → ZMod 2,
      star (Complex2.toHilbert (S.U b)) = Complex2.toHilbert (S.U b) := fun b => by
    rw [← map_star, star_eq_conjTranspose, S.isHermitian_U]
  have hconj : ∀ K : EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2),
      K * ρ.op * star K = (K * Q) * ρ.op * star (K * Q) := fun K => by
    conv_lhs => rw [← hρ]
    simp only [star_mul, hQs, mul_assoc]
  have hterm : ∀ s e, Complex2.toHilbert (S.kraus dec p (s, e)) * ρ.op
        * star (Complex2.toHilbert (S.kraus dec p (s, e)))
      = if s = d *ᵥ e then
          (chainWeight p e : ℂ) • (Complex2.toHilbert (S.U (e + dec (d *ᵥ e))) * ρ.op
            * Complex2.toHilbert (S.U (e + dec (d *ᵥ e))))
        else 0 := by
    intro s e
    rw [hconj, hQ, ← map_mul, S.kraus_mul_code]
    split_ifs
    · rw [map_smul, map_mul, ← hQ, star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        smul_smul, ← hconj, hUs, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (chainWeight_nonneg h0 h1 e)]
    · rw [map_zero, zero_mul, zero_mul]
  have hsum : S.channel dec p ρ.op
      = ∑ x, Complex2.toHilbert (S.kraus dec p x) * ρ.op
          * star (Complex2.toHilbert (S.kraus dec p x)) := by
    rw [channel, krausMap_apply]
    rfl
  rw [hsum, Fintype.sum_prod_type_right]
  simp only [hterm, sum_ite_eq', mem_univ, ite_true]

/-- **The state after the correction** is `(1 - q) ρ + τ` with a positive operator `τ` of trace
`q`, the probability that error plus correction is not in `B`. -/
theorem channel_apply_eq_add [DecidablePred (· ∈ B)] (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (ρ : DensityOperator (EuclideanSpace ℂ (E → ZMod 2)))
    (hρ : IsCodeState (Complex2.toHilbert P) ρ) :
    ∃ τ : EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2), τ.IsPositive
      ∧ tr τ = (∑ e : E → ZMod 2 with e + dec (d *ᵥ e) ∉ B, chainWeight p e : ℝ)
      ∧ S.channel dec p ρ.op
        = ((1 - ∑ e : E → ZMod 2 with e + dec (d *ᵥ e) ∉ B, chainWeight p e : ℝ) : ℂ) • ρ.op
          + τ := by
  set Z : (E → ZMod 2) → EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2) :=
    fun e => Complex2.toHilbert (S.U (e + dec (d *ᵥ e))) with hZ
  have hZs : ∀ e, star (Z e) = Z e := fun e => by
    simp only [hZ]
    rw [← map_star, star_eq_conjTranspose, S.isHermitian_U]
  have hZZ : ∀ e, Z e * Z e = 1 := fun e => by
    simp only [hZ]
    rw [← map_mul, S.U_mul_self, map_one]
  set bad := univ.filter fun e : E → ZMod 2 => e + dec (d *ᵥ e) ∉ B with hbad
  refine ⟨∑ e ∈ bad, (chainWeight p e : ℂ) • (Z e * ρ.op * Z e), ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.isPositive_sum _ fun e _ => ?_
    have h := ρ.isPositive.conj_adjoint (Z e)
    rw [← ContinuousLinearMap.star_eq_adjoint, hZs] at h
    exact h.smul_of_nonneg (Complex.zero_le_real.2 (chainWeight_nonneg h0 h1 e))
  · have htr : ∀ e, tr (Z e * ρ.op * Z e) = 1 := fun e => by
      rw [tr_mul_comm, ← mul_assoc, hZZ, one_mul, ρ.tr_op]
    simp only [tr_sum, tr_smul, htr, mul_one, Complex.ofReal_sum]
  · have hgood : ∀ e, e + dec (d *ᵥ e) ∈ B → Z e * ρ.op * Z e = ρ.op := by
      intro e he
      have hZP : Z e * Complex2.toHilbert P = Complex2.toHilbert P := by
        simp only [hZ]
        rw [← map_mul, S.U_mul_code _ he]
      have hZρ : Z e * ρ.op = ρ.op := by
        conv_lhs => rw [← hρ]
        rw [← mul_assoc, ← mul_assoc, hZP]
        exact hρ
      have h := congrArg star hZρ
      rw [star_mul, hZs, ρ.isPositive.isSelfAdjoint.star_eq] at h
      rw [hZρ, h]
    have hsum : ∑ e ∈ univ.filter (fun e => e + dec (d *ᵥ e) ∈ B),
        (chainWeight p e : ℂ) • (Z e * ρ.op * Z e)
          = ((1 - ∑ e ∈ bad, chainWeight p e : ℝ) : ℂ) • ρ.op := by
      have h : (1 - ∑ e ∈ bad, chainWeight p e : ℝ)
          = ∑ e ∈ univ.filter (fun e => e + dec (d *ᵥ e) ∈ B), chainWeight p e := by
        rw [← sum_chainWeight (E := E) p, hbad,
          ← sum_filter_add_sum_filter_not univ (fun e => e + dec (d *ᵥ e) ∈ B),
          add_sub_cancel_right]
      rw [h, Complex.ofReal_sum, sum_smul]
      exact sum_congr rfl fun e he => by rw [hgood e (mem_filter.1 he).2]
    rw [S.channel_apply dec h0 h1 ρ hρ,
      ← sum_filter_add_sum_filter_not univ (fun e => e + dec (d *ᵥ e) ∈ B), ← hbad]
    exact congrArg (· + _) hsum

/-- **The distance from the stored state is at most the probability** that error plus correction
is not in `B`. -/
theorem traceDistance_le [DecidablePred (· ∈ B)] (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (ρ : DensityOperator (EuclideanSpace ℂ (E → ZMod 2)))
    (hρ : IsCodeState (Complex2.toHilbert P) ρ) :
    traceDistance ((S.isChannel_channel dec h0 h1).apply ρ) ρ
      ≤ ∑ e : E → ZMod 2 with e + dec (d *ᵥ e) ∉ B, chainWeight p e := by
  classical
  set N := (S.isChannel_channel dec h0 h1).apply ρ with hN
  have hne : (probDiff N ρ '' {Q | IsEffect Q}).Nonempty :=
    ⟨_, 0, ⟨ContinuousLinearMap.isPositive_zero,
      by rw [sub_zero]; exact ContinuousLinearMap.isPositive_one⟩, rfl⟩
  refine csSup_le hne ?_
  rintro x ⟨Q, hQ, rfl⟩
  set Z : (E → ZMod 2) → EuclideanSpace ℂ (E → ZMod 2) →L[ℂ] EuclideanSpace ℂ (E → ZMod 2) :=
    fun e => Complex2.toHilbert (S.U (e + dec (d *ᵥ e))) with hZ
  -- the state after the error `e` and the correction
  have hZs : ∀ e, star (Z e) = Z e := fun e => by
    simp only [hZ]
    rw [← map_star, star_eq_conjTranspose, S.isHermitian_U]
  have hZZ : ∀ e, Z e * Z e = 1 := fun e => by
    simp only [hZ]
    rw [← map_mul, S.U_mul_self, map_one]
  have hpos : ∀ e, (Z e * ρ.op * Z e).IsPositive := fun e => by
    have h := ρ.isPositive.conj_adjoint (Z e)
    rwa [← ContinuousLinearMap.star_eq_adjoint, hZs] at h
  have htr : ∀ e, tr (Z e * ρ.op * Z e) = 1 := fun e => by
    rw [tr_mul_comm, ← mul_assoc, hZZ, one_mul, ρ.tr_op]
  let σ : (E → ZMod 2) → DensityOperator (EuclideanSpace ℂ (E → ZMod 2)) := fun e =>
    ⟨Z e * ρ.op * Z e, hpos e, htr e⟩
  have hmix : N.expectation Q = ∑ e, chainWeight p e * (σ e).expectation Q := by
    have hNop : N.op = ∑ e, (chainWeight p e : ℂ) • (σ e).op :=
      S.channel_apply dec h0 h1 ρ hρ
    simp only [DensityOperator.expectation, hNop, sum_mul, smul_mul_assoc, tr_sum, tr_smul,
      Complex.re_sum, Complex.re_ofReal_mul]
  have hgood : ∀ e, e + dec (d *ᵥ e) ∈ B → (σ e).expectation Q = ρ.expectation Q := by
    intro e he
    have hZP : Z e * Complex2.toHilbert P = Complex2.toHilbert P := by
      simp only [hZ]
      rw [← map_mul, S.U_mul_code _ he]
    have hZρ : Z e * ρ.op = ρ.op := by
      conv_lhs => rw [← hρ]
      rw [← mul_assoc, ← mul_assoc, hZP]
      exact hρ
    have hρZ : ρ.op * Z e = ρ.op := by
      have h := congrArg star hZρ
      rwa [star_mul, hZs, ρ.isPositive.isSelfAdjoint.star_eq] at h
    have h : (σ e).op = ρ.op := by
      change Z e * ρ.op * Z e = ρ.op
      rw [hZρ, hρZ]
    rw [DensityOperator.expectation, DensityOperator.expectation, h]
  have hbounds : ∀ τ : DensityOperator (EuclideanSpace ℂ (E → ZMod 2)),
      0 ≤ τ.expectation Q ∧ τ.expectation Q ≤ 1 := fun τ => by
    refine ⟨τ.expectation_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.2 hQ.isPositive),
      ?_⟩
    have h := τ.expectation_nonneg
      (ContinuousLinearMap.nonneg_iff_isPositive.2 hQ.isPositive_one_sub)
    have h1 : τ.expectation 1 = 1 := by
      rw [DensityOperator.expectation, mul_one, τ.tr_op, Complex.one_re]
    rw [τ.expectation_sub, h1] at h
    linarith
  have hsum : probDiff N ρ Q
      = ∑ e, chainWeight p e * ((σ e).expectation Q - ρ.expectation Q) := by
    rw [probDiff, hmix]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_chainWeight, one_mul]
  rw [hsum, sum_filter]
  refine sum_le_sum fun e _ => ?_
  split_ifs with he
  · rw [hgood e he, sub_self, mul_zero]
  · refine mul_le_of_le_one_right (chainWeight_nonneg h0 h1 e) ?_
    have h2 := (hbounds (σ e)).2
    have h3 := (hbounds ρ).1
    linarith

end SyndromeCorrection

/-! ### The toric code -/

namespace Complex2

variable {F : Type*} [Fintype F] [DecidableEq F] (C : Complex2 V E F)

omit [Fintype F] [DecidableEq F] in
/-- A flip `Z^b` changes the syndrome of the stars by `∂b`. -/
theorem starProj_mul_zOp (s : V → ZMod 2) (b : E → ZMod 2) :
    C.starProj s * zOp b = zOp b * C.starProj (s + C.d1 *ᵥ b) := by
  rw [starProj, starProj, smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum]
  refine congrArg _ (sum_congr rfl fun g _ => ?_)
  have h : xOp (g ᵥ* C.d1) * zOp b = binSign (g ⬝ᵥ C.d1 *ᵥ b) • (zOp b * xOp (g ᵥ* C.d1)) := by
    rw [zOp_mul_xOp, ← dotProduct_mulVec, smul_smul, binSign_mul_self, one_smul]
  rw [smul_mul_assoc, mul_smul_comm, h, smul_smul, add_dotProduct, dotProduct_comm (C.d1 *ᵥ b),
    AddChar.map_add_eq_mul]

omit [Fintype V] [DecidableEq V] in
/-- A flip `X^a` changes the syndrome of the plaquettes by `δa`. -/
theorem plaqProj_mul_xOp (t : F → ZMod 2) (a : E → ZMod 2) :
    C.plaqProj t * xOp a = xOp a * C.plaqProj (t + C.dual.d1 *ᵥ a) := by
  rw [plaqProj, plaqProj, smul_mul_assoc, mul_smul_comm, sum_mul, mul_sum]
  refine congrArg _ (sum_congr rfl fun f _ => ?_)
  have h : zOp (C.d2 *ᵥ f) * xOp a
      = binSign (f ⬝ᵥ C.dual.d1 *ᵥ a) • (xOp a * zOp (C.d2 *ᵥ f)) := by
    rw [zOp_mul_xOp, dotProduct_mulVec a, dotProduct_comm f]
    change _ = binSign ((C.d2ᵀ *ᵥ a) ⬝ᵥ f) • _
    rw [mulVec_transpose]
  rw [smul_mul_assoc, mul_smul_comm, h, smul_smul, add_dotProduct,
    dotProduct_comm (C.dual.d1 *ᵥ a), AddChar.map_add_eq_mul]

omit [Fintype F] [DecidableEq E] [DecidableEq F] in
theorem isHermitian_starProj (s : V → ZMod 2) : (C.starProj s)ᴴ = C.starProj s := by
  rw [starProj, conjTranspose_smul, conjTranspose_sum, star_inv₀, star_pow, star_ofNat]
  exact congrArg _ (sum_congr rfl fun g _ => by
    rw [conjTranspose_smul, conjTranspose_xOp, star_binSign])

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem isHermitian_plaqProj (t : F → ZMod 2) : (C.plaqProj t)ᴴ = C.plaqProj t := by
  rw [plaqProj, conjTranspose_smul, conjTranspose_sum, star_inv₀, star_pow, star_ofNat]
  exact congrArg _ (sum_congr rfl fun f _ => by
    rw [conjTranspose_smul, conjTranspose_zOp, star_binSign])

omit [Fintype V] [DecidableEq V] in
private theorem add_eq_zero_iff_eq (s x : V → ZMod 2) : s + x = 0 ↔ s = x := by
  rw [eq_comm, eq_add_binary_iff, zero_add, eq_comm]

/-- **`Z` errors** on the toric code, measured by the stars. -/
noncomputable def zCorrection : SyndromeCorrection C.d1 C.boundaries C.groundProj where
  U := zOp
  proj s := C.starProj s
  isHermitian_U := conjTranspose_zOp
  U_mul := zOp_mul
  U_zero := zOp_zero
  isHermitian_proj s := C.isHermitian_starProj s
  proj_mul_self s := by rw [C.starProj_mul_starProj, ite_eq_left rfl]
  sum_proj := C.sum_starProj
  proj_mul_U_mul s e := by
    have hg : C.groundProj = C.starProj 0 * C.plaqProj 0 := rfl
    rw [C.starProj_mul_zOp, mul_assoc, hg, ← mul_assoc (C.starProj _), C.starProj_mul_starProj]
    by_cases hs : s = C.d1 *ᵥ e
    · rw [ite_eq_left ((add_eq_zero_iff_eq _ _).2 hs), ite_eq_left hs]
    · rw [ite_eq_right ((add_eq_zero_iff_eq _ _).not.2 hs), ite_eq_right hs, zero_mul, mul_zero]
  U_mul_code := by
    rintro _ ⟨f, rfl⟩
    exact C.zOp_mul_groundProj f
  isStarProjection_code := C.isStarProjection_groundProj

/-- **`X` errors** on the toric code, measured by the plaquettes. -/
noncomputable def xCorrection :
    SyndromeCorrection C.dual.d1 C.dual.boundaries C.groundProj where
  U := xOp
  proj t := C.plaqProj t
  isHermitian_U := conjTranspose_xOp
  U_mul := xOp_mul
  U_zero := xOp_zero
  isHermitian_proj t := C.isHermitian_plaqProj t
  proj_mul_self t := by rw [C.plaqProj_mul_plaqProj, ite_eq_left rfl]
  sum_proj := C.sum_plaqProj
  proj_mul_U_mul t a := by
    have hg : C.groundProj = C.plaqProj 0 * C.starProj 0 := C.starProj_commute_plaqProj 0 0
    rw [C.plaqProj_mul_xOp, mul_assoc, hg, ← mul_assoc (C.plaqProj _), C.plaqProj_mul_plaqProj]
    have h : t + C.dual.d1 *ᵥ a = 0 ↔ t = C.dual.d1 *ᵥ a := by
      rw [eq_comm, eq_add_binary_iff, zero_add, eq_comm]
    by_cases ht : t = C.dual.d1 *ᵥ a
    · rw [ite_eq_left (h.2 ht), ite_eq_left ht]
    · rw [ite_eq_right (h.not.2 ht), ite_eq_right ht, zero_mul, mul_zero]
  U_mul_code a ha := by
    rw [C.dual_boundaries] at ha
    obtain ⟨g, rfl⟩ := ha
    exact C.xOp_mul_groundProj g
  isStarProjection_code := C.isStarProjection_groundProj

/-- **`Z` errors and their correction**: the state after the random flips, the measurement and the
correction differs from the stored one by at most the probability of failure. -/
theorem traceDistance_zCorrection_le (dec : (V → ZMod 2) → E → ZMod 2) {p : ℝ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) (ρ : DensityOperator (EuclideanSpace ℂ (E → ZMod 2)))
    (hρ : IsCodeState (Complex2.toHilbert C.groundProj) ρ) :
    traceDistance ((C.zCorrection.isChannel_channel dec h0 h1).apply ρ) ρ
      ≤ failureProbability C dec p := by
  classical
  exact C.zCorrection.traceDistance_le dec h0 h1 ρ hρ

/-- **The same for `X` errors**, with the failure probability of the dual complex. -/
theorem traceDistance_xCorrection_le (dec : (F → ZMod 2) → E → ZMod 2) {p : ℝ}
    (h0 : 0 ≤ p) (h1 : p ≤ 1) (ρ : DensityOperator (EuclideanSpace ℂ (E → ZMod 2)))
    (hρ : IsCodeState (Complex2.toHilbert C.groundProj) ρ) :
    traceDistance ((C.xCorrection.isChannel_channel dec h0 h1).apply ρ) ρ
      ≤ failureProbability C.dual dec p := by
  classical
  exact C.xCorrection.traceDistance_le dec h0 h1 ρ hρ

end Complex2

end PhysicsMath.CondensedMatter.ToricCode
