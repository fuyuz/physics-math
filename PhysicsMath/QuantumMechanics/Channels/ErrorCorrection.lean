module

public import PhysicsMath.QuantumMechanics.Channels.Measurement

/-!
# Quantum error correction: the Knill–Laflamme theorem

A quantum code is a subspace of the Hilbert space, given by its projection `P`. Noise is a channel
with Kraus operators `E a`. The noise can be undone on the code, by a further physical operation,
exactly if `P (E a)† (E b) P = α a b • P` for some numbers `α a b`: the environment learns nothing
about which code state was stored.

## Main definitions
- `IsCodeState P ρ`: `ρ` is supported on the code
- `IsCorrectable P E`: some channel restores every code state after the noise

## Main results
- `exists_smul_of_recovery`: a recovery inverts each error on the code
- `knill_condition_of_isCorrectable`: necessity
- `isCorrectable_of_knill_condition`: sufficiency, with an explicit recovery channel
- `isCorrectable_iff`: the **Knill–Laflamme theorem**

## Not covered
Approximate error correction, errors that accumulate in time, faulty recovery operations, and
infinite dimensions.

## References
- E. Knill, R. Laflamme, *Theory of quantum error-correcting codes*, Phys. Rev. A 55, 900 (1997)
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, Theorem 10.1
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder ComplexConjugate

namespace PhysicsMath.QuantumMechanics.Channels

open Foundations Mathematics MixedStates MixedStates.DensityOperator InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ι : Type*} [Fintype ι]

/-- The state `ρ` is supported on the code with projection `P`. -/
def IsCodeState (P : Op H) (ρ : DensityOperator H) : Prop := P * ρ.op * P = ρ.op

/-- The errors with Kraus operators `E a` can be corrected on the code `P`: there is a channel `R`
with `R (∑ a, E a ρ (E a)†) = ρ` for every code state `ρ`. -/
def IsCorrectable (P : Op H) (E : ι → Op H) : Prop :=
  ∃ R : SuperOp H H, IsChannel R ∧ ∀ ρ : DensityOperator H, IsCodeState P ρ →
    R (krausMap E ρ.op) = ρ.op

/-- **A recovery inverts each error on the code**: if the channel with the Kraus operators `V k`
restores every code state after the errors `E a`, then each `V k (E a)` is a multiple of the
identity on the code. -/
theorem exists_smul_of_recovery {P : Op H} (hP : IsStarProjection P) {E : ι → Op H}
    {κ : Type*} [Fintype κ] {V : κ → H →L[ℂ] H}
    (hcorr : ∀ ρ : DensityOperator H, IsCodeState P ρ → krausMap V (krausMap E ρ.op) = ρ.op)
    (k : κ) (a : ι) : ∃ c : ℂ, V k * E a * P = c • P := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hPadj : P.adjoint = P := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hP.isSelfAdjoint.star_eq]
  have hpure : ∀ ψ : H, P ψ = ψ →
      ∑ j : κ × ι, rankOne ℂ (V j.1 (E j.2 ψ)) (V j.1 (E j.2 ψ)) = rankOne ℂ ψ ψ := by
    intro ψ hψ
    have hrank : krausMap V (krausMap E (rankOne ℂ ψ ψ)) = rankOne ℂ ψ ψ := by
      by_cases h0 : ψ = 0
      · simp [h0]
      have hn : (‖ψ‖ : ℂ) ≠ 0 := by simpa using h0
      let φ : State H := ⟨(‖ψ‖ : ℂ)⁻¹ • ψ, by
        rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
          inv_mul_cancel₀ (by simpa using h0)]⟩
      have hφ : P φ.vec = φ.vec := by simp [φ, hψ]
      have hstate : krausMap V (krausMap E (rankOne ℂ φ.vec φ.vec))
          = rankOne ℂ φ.vec φ.vec := by
        refine hcorr (ofState φ) ?_
        change P * rankOne ℂ φ.vec φ.vec * P = rankOne ℂ φ.vec φ.vec
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, comp_rankOne,
          rankOne_comp, hPadj, hφ]
      have hsq : rankOne ℂ ψ ψ = ((‖ψ‖ : ℂ) * ‖ψ‖) • rankOne ℂ φ.vec φ.vec := by
        have hv : ψ = (‖ψ‖ : ℂ) • φ.vec := by simp [φ, smul_smul, hn]
        refine ContinuousLinearMap.ext fun x => ?_
        conv_lhs => rw [hv]
        simp only [_root_.smul_apply, rankOne_apply, inner_smul_left, Complex.conj_ofReal,
          smul_smul]
        congr 1
        ring
      rw [hsq, map_smul, map_smul, hstate]
    conv_rhs => rw [← hrank]
    rw [krausMap_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [krausMap_apply, ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [rankOne_comp, comp_rankOne, ContinuousLinearMap.adjoint_adjoint]
  have hv : ∀ ψ ∈ LinearMap.range (P : H →ₗ[ℂ] H), ∃ c : ℂ, (V k * E a) ψ = c • ψ := by
    rintro ψ ⟨x, rfl⟩
    have hψ : P (P x) = P x := by rw [← mul_apply_eq_comp, hPP]
    exact exists_eq_smul_of_sum_rankOne_eq (fun j : κ × ι => V j.1 (E j.2 (P x))) (P x)
      (hpure (P x) hψ) (k, a)
  obtain ⟨c, hc⟩ := exists_forall_eq_smul ((V k * E a : Op H) : H →ₗ[ℂ] H) _ hv
  exact ⟨c, ContinuousLinearMap.ext fun x => hc (P x) ⟨x, rfl⟩⟩

/-- **Necessity**: if the errors can be corrected, then `P (E a)† (E b) P = α a b • P`. -/
theorem knill_condition_of_isCorrectable {P : Op H} (hP : IsStarProjection P) {E : ι → Op H}
    (h : IsCorrectable P E) : ∃ α : ι → ι → ℂ, ∀ a b,
      P * (E a).adjoint * E b * P = α a b • P := by
  obtain ⟨R, hR, hcorr⟩ := h
  obtain ⟨n, V, hV, rfl⟩ := (isChannel_iff_kraus R).mp hR
  have hPP : P * P = P := hP.isIdempotentElem.eq
  -- each `V k (E a)` is a multiple of the identity on the code
  have hc := fun k a => exists_smul_of_recovery hP hcorr k a
  choose c hc using hc
  refine ⟨fun a b => ∑ k, conj (c k a) * c k b, fun a b => ?_⟩
  have h1 : P * (E a).adjoint * E b * P = ∑ k, star (V k * E a * P) * (V k * E b * P) := by
    have hV' : ∑ k, star (V k) * V k = 1 := hV
    have : ∀ k, star (V k * E a * P) * (V k * E b * P)
        = P * star (E a) * (star (V k) * V k) * E b * P := fun k => by
      simp only [star_mul, hP.isSelfAdjoint.star_eq, mul_assoc]
    simp only [this, ← Finset.sum_mul, ← Finset.mul_sum, hV', mul_one]
    rfl
  rw [h1, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hc, hc, star_smul, hP.isSelfAdjoint.star_eq, smul_mul_smul_comm, hPP]
  rfl

omit [FiniteDimensional ℂ H] in
/-- **Errors with orthogonal images of the code** are multiples of partial isometries on it: if
`P (F k)† (F l) P = δ k l • d l • P`, then `F k P = √(d k) W k` with `(W k)† (W l) = δ k l • P`
for the errors that occur, `d k ≠ 0`, and `W k = 0` for the others. -/
private theorem exists_partialIsometry_of_orthogonal_errors {κ : Type*} [DecidableEq κ]
    {P : Op H} (hP : IsStarProjection P) (F : κ → Op H) {d : κ → ℝ} (hd0 : ∀ k, 0 ≤ d k)
    (hPFP : ∀ k l, P * star (F k) * F l * P = (if k = l then (d l : ℂ) else 0) • P) :
    ∃ W : κ → Op H, (∀ k, W k * P = W k) ∧ (∀ k, d k = 0 → W k = 0)
      ∧ (∀ k, (√(d k) : ℂ) • W k = F k * P)
      ∧ ∀ k l, star (W k) * W l = (if k = l ∧ d l ≠ 0 then (1 : ℂ) else 0) • P := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hPs : star P = P := hP.isSelfAdjoint.star_eq
  set W : κ → Op H := fun k => ((√(d k))⁻¹ : ℂ) • (F k * P) with hW
  have hsqrt : ∀ k, (√(d k) : ℂ) * √(d k) = d k := fun k => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd0 k)]
  have hne : ∀ k, d k ≠ 0 → (√(d k) : ℂ) ≠ 0 := fun k h0 => by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero (hd0 k)]
    exact h0
  refine ⟨W, fun k => ?_, fun k h0 => by simp [hW, h0], fun k => ?_, fun k l => ?_⟩
  · simp only [hW, smul_mul_assoc, mul_assoc, hPP]
  · by_cases h0 : d k = 0
    · have hz : star (F k * P) * (F k * P) = 0 := by
        rw [star_mul, hPs, ← mul_assoc, hPFP, ite_eq_left rfl, h0, Complex.ofReal_zero, zero_smul]
      rw [ContinuousLinearMap.star_eq_adjoint] at hz
      have hFP : F k * P = 0 := by
        refine ContinuousLinearMap.ext fun x => ?_
        have := congrArg (fun S : Op H => ⟪x, S x⟫_ℂ) hz
        change ⟪x, (F k * P).adjoint ((F k * P) x)⟫_ℂ = ⟪x, (0 : H)⟫_ℂ at this
        rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right, inner_self_eq_zero] at this
        exact this
      simp [h0, hFP]
    · simp only [hW, smul_smul, mul_inv_cancel₀ (hne k h0), one_smul]
  · have h : star (W k) * W l
        = ((√(d k))⁻¹ * (√(d l))⁻¹ : ℂ) • (P * star (F k) * F l * P) := by
      simp only [hW, star_smul, star_mul, hPs, smul_mul_assoc, mul_smul_comm, smul_smul,
        star_inv₀, RCLike.star_def, Complex.conj_ofReal, mul_assoc]
      simp only [Complex.ofReal_inv]
      rw [mul_comm]
    rw [h, hPFP, smul_smul]
    congr 1
    by_cases hkl : k = l
    · subst hkl
      by_cases h0 : d k = 0
      · simp [h0]
      have := hne k h0
      rw [ite_eq_left rfl, ite_eq_left ⟨rfl, h0⟩, Complex.ofReal_inv, ← hsqrt]
      field_simp
    · simp [hkl]

/-- **One channel undoes all partial isometries with orthogonal images**: it applies `(W k)†` and
sends everything outside the images to the unit vector `ψ`. The indices `k` with `s k` false stand
for vanishing operators. -/
private theorem exists_channel_undoing {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Op H}
    (hP : IsStarProjection P) {W : κ → Op H} {s : κ → Prop} [DecidablePred s]
    (hWP : ∀ k, W k * P = W k) (hW0 : ∀ k, ¬s k → W k = 0)
    (hWW : ∀ k l, star (W k) * W l = (if k = l ∧ s l then (1 : ℂ) else 0) • P)
    {ψ : H} (hψ1 : ‖ψ‖ = 1) :
    ∃ R : SuperOp H H, IsChannel R ∧ ∀ ρ : DensityOperator H, IsCodeState P ρ →
      ∀ k, s k → R (W k * ρ.op * star (W k)) = ρ.op := by
  classical
  have hPP : P * P = P := hP.isIdempotentElem.eq
  set Q : Op H := 1 - ∑ k, W k * star (W k) with hQ
  have hWWW : ∀ k l, W k * star (W k) * W l = if k = l then W l else 0 := by
    intro k l
    rw [mul_assoc, hWW, mul_smul_comm, hWP]
    by_cases hkl : k = l
    · subst hkl
      by_cases h0 : s k
      · simp [h0]
      · simp [hW0 k h0]
    · simp [hkl]
  have hQW : ∀ l, Q * W l = 0 := fun l => by
    rw [hQ, sub_mul, one_mul, Finset.sum_mul]
    simp only [hWWW, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  have hQs : star Q = Q := by
    simp only [hQ, star_sub, star_one, star_sum, star_mul, star_star]
  have hQQ : Q * Q = Q := by
    conv_lhs => arg 2; rw [hQ]
    rw [mul_sub, mul_one, Finset.mul_sum]
    simp only [← mul_assoc, hQW, zero_mul, Finset.sum_const_zero, sub_zero]
  set b := stdOrthonormalBasis ℂ H with hb
  set R : κ ⊕ Fin (Module.finrank ℂ H) → Op H :=
    Sum.elim (fun k => star (W k)) (fun j => rankOne ℂ ψ (b j) * Q) with hR
  have hRR : ∑ r, (R r).adjoint ∘L R r = 1 := by
    have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hψ1]
      simp
    have hrest : ∑ j, star (rankOne ℂ ψ (b j) * Q) * (rankOne ℂ ψ (b j) * Q) = Q := by
      have h : ∀ j, star (rankOne ℂ ψ (b j) * Q) * (rankOne ℂ ψ (b j) * Q)
          = Q * rankOne ℂ (b j) (b j) * Q := fun j => by
        have h' : star (rankOne ℂ ψ (b j)) * rankOne ℂ ψ (b j) = rankOne ℂ (b j) (b j) := by
          rw [ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne, ContinuousLinearMap.mul_def,
            rankOne_comp_rankOne, hψψ, one_smul]
        rw [star_mul, hQs, mul_assoc, ← mul_assoc (star _), h', mul_assoc]
      simp only [h, ← Finset.sum_mul, ← Finset.mul_sum, b.sum_rankOne_eq_id,
        ← ContinuousLinearMap.one_def, mul_one, hQQ]
    change ∑ r, star (R r) * R r = 1
    rw [Fintype.sum_sum_type]
    simp only [hR, Sum.elim_inl, Sum.elim_inr, star_star, hrest]
    rw [hQ, add_sub_cancel]
  refine ⟨krausMap R, isChannel_krausMap R hRR, fun ρ hρ k hk => ?_⟩
  -- on the image of `W k` only the operator `(W k)†` acts, and it returns `ρ`
  have hterm : ∀ r, R r * (W k * ρ.op * star (W k)) * star (R r)
      = if r = Sum.inl k then ρ.op else 0 := by
    rintro (l | j)
    · have h3 : R (Sum.inl l) * (W k * ρ.op * star (W k)) * star (R (Sum.inl l))
          = (star (W l) * W k) * ρ.op * (star (W k) * W l) := by
        simp only [hR, Sum.elim_inl, star_star, mul_assoc]
      rw [h3, hWW l k, hWW k l]
      by_cases hlk : l = k
      · subst hlk
        simp only [hk, and_self, ite_true, one_smul]
        rw [show P * ρ.op * P = ρ.op from hρ]
      · have hne : (Sum.inl l : κ ⊕ Fin (Module.finrank ℂ H)) ≠ Sum.inl k :=
          fun h => hlk (Sum.inl_injective h)
        rw [ite_eq_right hne]
        simp [hlk]
    · have h4 : R (Sum.inr j) * W k = 0 := by
        simp only [hR, Sum.elim_inr, mul_assoc, hQW, mul_zero]
      rw [ite_eq_right Sum.inr_ne_inl]
      simp only [← mul_assoc, h4, zero_mul]
  have e : krausMap R (W k * ρ.op * star (W k))
      = ∑ r, R r * (W k * ρ.op * star (W k)) * star (R r) := by
    rw [krausMap_apply]
    exact Finset.sum_congr rfl fun r _ => (mul_assoc _ _ _).symm
  rw [e]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A recovery channel for errors `F k` whose images of the code are orthogonal,
`P (F k)† (F l) P = δ k l • d l • P`, with `∑ k, d k = 1`: it undoes each error, and sends
everything outside their images to the unit vector `ψ`. The errors `E a` only have to act on code
states as the errors `F k` do. -/
private theorem isCorrectable_of_orthogonal_errors {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Op H} (hP : IsStarProjection P) {E : ι → Op H} (F : κ → Op H) {d : κ → ℝ}
    (hd0 : ∀ k, 0 ≤ d k)
    (hPFP : ∀ k l, P * star (F k) * F l * P = (if k = l then (d l : ℂ) else 0) • P)
    (htot : ∑ k, (d k : ℂ) = 1) {ψ : H} (hψ1 : ‖ψ‖ = 1)
    (hrot : ∀ ρ : DensityOperator H, IsCodeState P ρ →
      krausMap E ρ.op = ∑ k, F k * ρ.op * star (F k)) : IsCorrectable P E := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  obtain ⟨W, hWP, hW0, hsW, hWW⟩ := exists_partialIsometry_of_orthogonal_errors hP F hd0 hPFP
  obtain ⟨R, hR, hundo⟩ := exists_channel_undoing hP (s := fun k => d k ≠ 0) hWP
    (fun k h => hW0 k (not_not.1 h)) hWW hψ1
  refine ⟨R, hR, fun ρ hρ => ?_⟩
  have hPρ : P * ρ.op = ρ.op := by
    conv_lhs => rw [← hρ]
    rw [← mul_assoc, ← mul_assoc, hPP]
    exact hρ
  have hFρ : ∀ k, F k * ρ.op = (√(d k) : ℂ) • (W k * ρ.op) := fun k => by
    rw [← smul_mul_assoc, hsW, mul_assoc, hPρ]
  have hsplit : ∀ k, F k * ρ.op * star (F k) = (d k : ℂ) • (W k * ρ.op * star (W k)) := fun k => by
    have h2 : ρ.op * star (F k) = (√(d k) : ℂ) • (ρ.op * star (W k)) := by
      have := congrArg star (hFρ k)
      simpa only [star_mul, star_smul, ρ.isPositive.isSelfAdjoint.star_eq, RCLike.star_def,
        Complex.conj_ofReal] using this
    rw [hFρ, smul_mul_assoc, mul_assoc, h2, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hd0 k), ← mul_assoc]
  have hterm : ∀ k, R (F k * ρ.op * star (F k)) = (d k : ℂ) • ρ.op := fun k => by
    rw [hsplit, map_smul]
    by_cases h0 : d k = 0
    · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
    · rw [hundo ρ hρ k h0]
  rw [hrot ρ hρ, map_sum]
  simp only [hterm]
  rw [← Finset.sum_smul, htot, one_smul]

/-- Mixing a family of operators with the coefficients of an orthonormal basis of `ℂ^ι` does not
change the sum of a bilinear expression over the family. -/
private theorem sum_orthonormalBasis_mix [DecidableEq ι] {κ M : Type*} [Fintype κ]
    [AddCommMonoid M] [Module ℂ M] (u : OrthonormalBasis κ ℂ (EuclideanSpace ℂ ι))
    (f : ι → ι → M) : ∑ k, ∑ a, ∑ c, (u k a * conj (u k c)) • f a c = ∑ a, f a a := by
  have hδ : ∀ a c, ∑ k, u k a * conj (u k c) = if a = c then 1 else 0 := fun a c => by
    have h := u.sum_inner_mul_inner (EuclideanSpace.basisFun ι ℂ a)
      (EuclideanSpace.basisFun ι ℂ c)
    rw [(EuclideanSpace.basisFun ι ℂ).inner_eq_ite] at h
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using h
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hδ, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- **Sufficiency**: if `P (E a)† (E b) P = α a b • P`, there is a recovery channel. -/
theorem isCorrectable_of_knill_condition {P : Op H} (hP : IsStarProjection P) {E : ι → Op H}
    (hE : P * (∑ a, (E a).adjoint ∘L E a) * P = P) {α : ι → ι → ℂ}
    (hα : ∀ a b, P * (E a).adjoint * E b * P = α a b • P) : IsCorrectable P E := by
  classical
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hPs : star P = P := hP.isSelfAdjoint.star_eq
  by_cases hP0 : P = 0
  · refine ⟨krausMap fun _ : Unit => (1 : Op H), isChannel_krausMap _ ?_, fun ρ hρ => ?_⟩
    · simp [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def]
    · have h0 : ρ.op = 0 := by
        rw [← hρ, hP0, zero_mul, zero_mul]
      rw [h0, map_zero, map_zero]
  -- a unit vector of the code
  obtain ⟨ψ, hψ, hψ1⟩ : ∃ ψ : H, P ψ = ψ ∧ ‖ψ‖ = 1 := by
    obtain ⟨x, hx⟩ : ∃ x, P x ≠ 0 := by
      by_contra h
      push Not at h
      exact hP0 (ContinuousLinearMap.ext h)
    refine ⟨(‖P x‖ : ℂ)⁻¹ • P x, ?_, ?_⟩
    · rw [map_smul, ← mul_apply_eq_comp, hPP]
    · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (by simpa using hx)]
  -- diagonalise the Gram matrix of the vectors `E a ψ`
  set T : EuclideanSpace ℂ ι →L[ℂ] H :=
    ∑ a, rankOne ℂ (E a ψ) (EuclideanSpace.basisFun ι ℂ a) with hT
  have hTu : ∀ u : EuclideanSpace ℂ ι, T u = ∑ a, u a • E a ψ := fun u => by
    simp [hT, rankOne_apply, EuclideanSpace.inner_single_left]
  have hsym : (T.adjoint ∘L T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).IsSymmetric :=
    (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSelfAdjoint.isSymmetric
  set u := hsym.eigenvectorBasis (n := Fintype.card ι) finrank_euclideanSpace with hu
  set d : Fin (Fintype.card ι) → ℝ :=
    hsym.eigenvalues (n := Fintype.card ι) finrank_euclideanSpace with hd
  -- the errors in the new basis
  set F : Fin (Fintype.card ι) → Op H := fun k => ∑ a, u k a • E a with hF
  have hFψ : ∀ k, F k ψ = T (u k) := fun k => by
    rw [hTu]
    simp [hF]
  have hFF : ∀ k l, ⟪F k ψ, F l ψ⟫_ℂ = if k = l then (d l : ℂ) else 0 := fun k l => by
    rw [hFψ, hFψ, ← ContinuousLinearMap.adjoint_inner_right]
    have h : T.adjoint (T (u l)) = (d l : ℂ) • u l :=
      hsym.apply_eigenvectorBasis finrank_euclideanSpace l
    rw [h, inner_smul_right, u.inner_eq_ite, mul_ite, mul_one, mul_zero]
  have hdnorm : ∀ k, d k = ‖F k ψ‖ ^ 2 := fun k => by
    have h := hFF k k
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K] at h
    exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h.symm)
  have hd0 : ∀ k, 0 ≤ d k := fun k => by rw [hdnorm]; positivity
  have hPEP : ∀ a b, P * star (E a) * E b * P = ⟪E a ψ, E b ψ⟫_ℂ • P := by
    intro a b
    have h1 : ⟪E a ψ, E b ψ⟫_ℂ = α a b := by
      have h2 : (P * (E a).adjoint * E b * P) ψ = α a b • ψ := by
        rw [hα, _root_.smul_apply, hψ]
      have h3 : ⟪ψ, (P * (E a).adjoint * E b * P) ψ⟫_ℂ = ⟪E a ψ, E b ψ⟫_ℂ := by
        change ⟪ψ, P ((E a).adjoint (E b (P ψ)))⟫_ℂ = _
        have hsymm := hP.isSelfAdjoint.isSymmetric ψ ((E a).adjoint (E b ψ))
        simp only [ContinuousLinearMap.coe_coe] at hsymm
        rw [hψ, ← hsymm, hψ, ContinuousLinearMap.adjoint_inner_right]
      rw [← h3, h2, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ1]
      simp
    rw [h1, ← hα]
    rfl
  have hPFP : ∀ k l, P * star (F k) * F l * P = (if k = l then (d l : ℂ) else 0) • P := by
    intro k l
    have hexp : P * star (F k) * F l * P
        = ∑ a, ∑ b, (conj (u k a) * u l b) • (P * star (E a) * E b * P) := by
      simp only [hF, star_sum, star_smul, Finset.mul_sum, Finset.sum_mul, smul_mul_assoc,
        mul_smul_comm, Finset.smul_sum, smul_smul, RCLike.star_def]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
    have hin : ⟪F k ψ, F l ψ⟫_ℂ = ∑ a, ∑ b, conj (u k a) * u l b * ⟪E a ψ, E b ψ⟫_ℂ := by
      simp only [hF, _root_.sum_apply, _root_.smul_apply, sum_inner, inner_sum, inner_smul_left,
        inner_smul_right, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hexp, ← hFF, hin, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun b _ => by rw [hPEP, smul_smul]
  -- the errors `F k` act as the errors `E a` do
  have hmix : ∀ X : Op H, ∑ k, F k * X * star (F k) = ∑ a, E a * X * star (E a) := fun X => by
    rw [← sum_orthonormalBasis_mix u fun a c => E a * X * star (E c)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hF, star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, RCLike.star_def, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by rw [mul_comm]
  have hmix' : ∑ k, star (F k) * F k = ∑ a, star (E a) * E a := by
    rw [← sum_orthonormalBasis_mix u fun a c => star (E c) * E a]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hF, star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, RCLike.star_def, Finset.smul_sum, smul_smul]
  have htot : ∑ k, (d k : ℂ) = 1 := by
    have h : ⟪ψ, (∑ a, (E a).adjoint ∘L E a) ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      have h' := congrArg (fun S : Op H => ⟪ψ, S ψ⟫_ℂ) hE
      have hsymm := hP.isSelfAdjoint.isSymmetric ψ ((∑ a, (E a).adjoint ∘L E a) ψ)
      simp only [ContinuousLinearMap.coe_coe] at hsymm
      simp only [mul_apply_eq_comp, hψ] at h'
      rwa [← hsymm, hψ] at h'
    have hadj : ∑ a, (E a).adjoint ∘L E a = ∑ k, star (F k) * F k := by
      simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] at hmix'
      exact hmix'.symm
    rw [hadj] at h
    simp only [_root_.sum_apply, mul_apply_eq_comp, inner_sum,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] at h
    rw [inner_self_eq_norm_sq_to_K (x := ψ), hψ1] at h
    simpa only [hFF, ite_true, map_one, one_pow] using h
  refine isCorrectable_of_orthogonal_errors hP F hd0 hPFP htot hψ1 fun ρ _ => ?_
  rw [hmix, krausMap_apply]
  rfl

/-- **Knill–Laflamme theorem**: the errors of a channel with Kraus operators `E a` can be corrected
on the code with projection `P` if and only if `P (E a)† (E b) P = α a b • P`. The errors only need
to preserve the trace of code states, `P (∑ (E a)† (E a)) P = P`. -/
theorem isCorrectable_iff {P : Op H} (hP : IsStarProjection P) {E : ι → Op H}
    (hE : P * (∑ a, (E a).adjoint ∘L E a) * P = P) :
    IsCorrectable P E ↔ ∃ α : ι → ι → ℂ, ∀ a b, P * (E a).adjoint * E b * P = α a b • P :=
  ⟨knill_condition_of_isCorrectable hP, fun ⟨_, hα⟩ => isCorrectable_of_knill_condition hP hE hα⟩

end PhysicsMath.QuantumMechanics.Channels
