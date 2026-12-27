module

public import Mathlib.LinearAlgebra.Lagrange
public import PhysicsMath.QuantumMechanics.Entropy.Composite

/-!
# Pure states of composite systems, purification and the Araki–Lieb inequality

If the whole is in a pure state, the two reduced states have the same nonzero eigenvalues, with
the same multiplicities, and hence the same entropy (the content of the Schmidt decomposition).
Every density operator is the reduced state of a pure state of a larger system. Together with
subadditivity this gives the **Araki–Lieb inequality** `|S(A) - S(B)| ≤ S(AB)`.

The entropy of a part can exceed that of the whole, which is impossible for classical
probability distributions; see `Examples/BellState`.

## Restriction: finite dimensions
Both Hilbert spaces are finite-dimensional.

## Main definitions
- `purification ρ`: a state of `H ⊗ H` with reduced state `ρ`

## Main results
- `filter_eigenvalues_reducedFst_eq`: the nonzero eigenvalues of the reduced states of a pure
  state agree
- `vonNeumannEntropy_reducedFst_eq_reducedSnd`: `S(A) = S(B)` for pure states
- `reducedFst_purification`: every density operator has a purification
- `abs_vonNeumannEntropy_sub_le`: **Araki–Lieb**

## References
- H. Araki, E. H. Lieb, *Entropy inequalities*, Commun. Math. Phys. **18**, 160 (1970)
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*, §2.5, §11.3
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct ComplexOrder
open Real InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Entropy

open Foundations Composite MixedStates MixedStates.DensityOperator
  StatisticalMechanics.Canonical

variable {H K : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  [CompleteSpace K]

/-! ### Spectra from the traces of powers -/

omit [CompleteSpace H] in
/-- `Tr (ρⁿ) = ∑ i, λᵢⁿ`. -/
theorem tr_pow (ρ : DensityOperator H) (n : ℕ) :
    tr (ρ.op ^ n) = ((∑ i, ρ.eigenvalues i ^ n : ℝ) : ℂ) := by
  have h : ∀ i, (ρ.op ^ n) (ρ.eigenvectorBasis i)
      = ((ρ.eigenvalues i : ℂ) ^ n) • ρ.eigenvectorBasis i := fun i => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp, ρ.op_apply_eigenvectorBasis, map_smul, ih, smul_smul,
        ← pow_succ']
  rw [tr_eq_sum_inner ρ.eigenvectorBasis, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K, ρ.eigenvectorBasis.norm_eq_one,
    Complex.ofReal_pow]
  simp

omit [CompleteSpace H] [CompleteSpace K] in
/-- Two density operators with the same traces of powers have the same sums `∑ f(λ)` over their
eigenvalues, for every `f` with `f 0 = 0`. -/
theorem sum_comp_eigenvalues_eq {ρ : DensityOperator H} {σ : DensityOperator K}
    (h : ∀ n, tr (ρ.op ^ (n + 1)) = tr (σ.op ^ (n + 1))) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f (ρ.eigenvalues i) = ∑ j, f (σ.eigenvalues j) := by
  classical
  have hpow : ∀ n, ∑ i, ρ.eigenvalues i ^ (n + 1) = ∑ j, σ.eigenvalues j ^ (n + 1) := fun n => by
    have := h n
    rw [tr_pow, tr_pow] at this
    exact_mod_cast this
  set s : Finset ℝ := insert 0 (Finset.univ.image ρ.eigenvalues ∪
    Finset.univ.image σ.eigenvalues) with hs
  set p := Lagrange.interpolate s id f with hp
  have heval : ∀ x ∈ s, p.eval x = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node f Function.injective_id.injOn hx
  have h0 : p.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, heval 0 (Finset.mem_insert_self _ _), hf]
  have hsum : ∀ {m : ℕ} (w : Fin m → ℝ), ∑ i, p.eval (w i)
      = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ∑ i, w i ^ k := fun w => by
    simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_comm
  have hρ : ∑ i, f (ρ.eigenvalues i) = ∑ i, p.eval (ρ.eigenvalues i) :=
    Finset.sum_congr rfl fun i _ => (heval _ (by simp [hs])).symm
  have hσ : ∑ j, f (σ.eigenvalues j) = ∑ j, p.eval (σ.eigenvalues j) :=
    Finset.sum_congr rfl fun i _ => (heval _ (by simp [hs])).symm
  rw [hρ, hσ, hsum, hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases k with
  | zero => rw [h0, zero_mul, zero_mul]
  | succ n => rw [hpow]

/-! ### The reduced states of a pure state -/

section Schmidt

variable (ψ : State (H ⊗[ℂ] K))

/-- The vectors `φᵢ` in `ψ = ∑ i, eᵢ ⊗ φᵢ`, where `eᵢ` are the eigenvectors of the first
reduced state. -/
private noncomputable def partner (i : Fin (Module.finrank ℂ H)) : K :=
  (tmulLeft (H₂ := K) ((ofState ψ).reducedFst.eigenvectorBasis i)).adjoint ψ.vec

private theorem sum_tmul_partner :
    ∑ i, (ofState ψ).reducedFst.eigenvectorBasis i ⊗ₜ[ℂ] partner ψ i = ψ.vec := by
  have h := congrArg (fun T : H ⊗[ℂ] K →L[ℂ] H ⊗[ℂ] K => T ψ.vec)
    (sum_tmulLeft_conj (ofState ψ).reducedFst.eigenvectorBasis (1 : K →L[ℂ] K))
  simp only [ContinuousLinearMap.lTensor_one, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    one_apply_eq_self] at h
  exact h

private theorem inner_partner (i j : Fin (Module.finrank ℂ H)) :
    ⟪partner ψ i, partner ψ j⟫_ℂ
      = if i = j then ((ofState ψ).reducedFst.eigenvalues i : ℂ) else 0 := by
  classical
  set e := (ofState ψ).reducedFst.eigenvectorBasis with he
  have h1 := tr_reducedFst_mul (ofState ψ) (rankOne ℂ (e i) (e j))
  rw [tr_mul_rankOne, tr_ofState_mul] at h1
  have h2 : (rankOne ℂ (e i) (e j)).rTensor K ψ.vec = e i ⊗ₜ[ℂ] partner ψ j := by
    conv_lhs => rw [← sum_tmul_partner ψ]
    rw [map_sum, Finset.sum_eq_single j]
    · rw [ContinuousLinearMap.rTensor_tmul, rankOne_apply, ← he, e.inner_eq_one, one_smul]
    · intro k _ hk
      rw [ContinuousLinearMap.rTensor_tmul, rankOne_apply, ← he, e.inner_eq_zero hk.symm,
        zero_smul, TensorProduct.zero_tmul]
    · exact fun hj => absurd (Finset.mem_univ j) hj
  have h3 : ⟪ψ.vec, e i ⊗ₜ[ℂ] partner ψ j⟫_ℂ = ⟪partner ψ i, partner ψ j⟫_ℂ := by
    conv_lhs => rw [← sum_tmul_partner ψ]
    rw [sum_inner, Finset.sum_eq_single i]
    · rw [TensorProduct.inner_tmul, ← he, e.inner_eq_one, one_mul]
    · intro k _ hk
      rw [TensorProduct.inner_tmul, ← he, e.inner_eq_zero hk, zero_mul]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  rw [h2, h3, he, (ofState ψ).reducedFst.op_apply_eigenvectorBasis, inner_smul_right, ← he,
    e.inner_eq_ite] at h1
  rw [← h1]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

private theorem reducedSnd_eq_sum :
    (ofState ψ).reducedSnd.op = ∑ i, rankOne ℂ (partner ψ i) (partner ψ i) := by
  classical
  refine eq_of_tr_mul_eq fun B => ?_
  set e := (ofState ψ).reducedFst.eigenvectorBasis with he
  have h : B.lTensor H ψ.vec = ∑ i, e i ⊗ₜ[ℂ] B (partner ψ i) := by
    conv_lhs => rw [← sum_tmul_partner ψ]
    simp only [map_sum, ContinuousLinearMap.lTensor_tmul, ← he]
  rw [tr_reducedSnd_mul, tr_ofState_mul, h, Finset.sum_mul, tr_sum]
  conv_lhs => rw [← sum_tmul_partner ψ]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i, TensorProduct.inner_tmul, ← he, e.inner_eq_one, one_mul,
    tr_mul_comm, tr_mul_rankOne]
  · intro k _ hk
    rw [TensorProduct.inner_tmul, ← he, e.inner_eq_zero hk.symm, zero_mul]
  · exact fun hi => absurd (Finset.mem_univ i) hi

private theorem tr_reducedSnd_pow (n : ℕ) :
    tr ((ofState ψ).reducedSnd.op ^ (n + 1)) = tr ((ofState ψ).reducedFst.op ^ (n + 1)) := by
  classical
  have happly : ∀ j, (ofState ψ).reducedSnd.op (partner ψ j)
      = ((ofState ψ).reducedFst.eigenvalues j : ℂ) • partner ψ j := fun j => by
    rw [reducedSnd_eq_sum, _root_.sum_apply, Finset.sum_eq_single j]
    · rw [rankOne_apply, inner_partner, ite_eq_left rfl]
    · intro k _ hk
      rw [rankOne_apply, inner_partner, ite_eq_right hk, zero_smul]
    · exact fun hj => absurd (Finset.mem_univ j) hj
  have hpow : ∀ (m : ℕ) j, ((ofState ψ).reducedSnd.op ^ m) (partner ψ j)
      = (((ofState ψ).reducedFst.eigenvalues j : ℂ) ^ m) • partner ψ j := fun m j => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_apply_eq_comp, happly, map_smul, ih, smul_smul, ← pow_succ']
  rw [tr_pow (ofState ψ).reducedFst, pow_succ]
  conv_lhs => arg 1; arg 2; rw [reducedSnd_eq_sum]
  rw [Finset.mul_sum, tr_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tr_mul_rankOne, hpow, inner_smul_right, inner_partner, ite_eq_left rfl, Complex.ofReal_pow,
    ← pow_succ]

/-- **For a pure state of the whole, `∑ f(λ)` over the eigenvalues is the same for both parts**,
for every `f` with `f 0 = 0`. -/
theorem sum_comp_eigenvalues_reducedFst (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f ((ofState ψ).reducedFst.eigenvalues i)
      = ∑ j, f ((ofState ψ).reducedSnd.eigenvalues j) :=
  sum_comp_eigenvalues_eq (fun n => (tr_reducedSnd_pow ψ n).symm) f hf

/-- The two reduced states of a pure state have the same nonzero eigenvalues, with the same
multiplicities. -/
theorem filter_eigenvalues_reducedFst_eq :
    (Finset.univ.val.map (ofState ψ).reducedFst.eigenvalues).filter (· ≠ 0)
      = (Finset.univ.val.map (ofState ψ).reducedSnd.eigenvalues).filter (· ≠ 0) := by
  classical
  refine Multiset.ext.mpr fun c => ?_
  by_cases hc : c = 0
  · rw [Multiset.count_filter_of_neg (by simpa using hc),
      Multiset.count_filter_of_neg (by simpa using hc)]
  rw [Multiset.count_filter_of_pos (by simpa using hc),
    Multiset.count_filter_of_pos (by simpa using hc)]
  have hcount : ∀ {m : ℕ} (w : Fin m → ℝ),
      ((Multiset.count c (Finset.univ.val.map w) : ℕ) : ℝ) = ∑ i, if w i = c then 1 else 0 := by
    intro m w
    rw [Finset.sum_boole, Multiset.count_map, Finset.card_def, Finset.filter_val]
    simp only [eq_comm]
  have h := sum_comp_eigenvalues_reducedFst ψ (fun x => if x = c then 1 else 0)
    (ite_eq_right (Ne.symm hc))
  rw [← hcount, ← hcount] at h
  exact_mod_cast h

/-- **For a pure state of the whole, the two parts have the same entropy.** -/
theorem vonNeumannEntropy_reducedFst_eq_reducedSnd :
    vonNeumannEntropy (ofState ψ).reducedFst = vonNeumannEntropy (ofState ψ).reducedSnd :=
  sum_comp_eigenvalues_reducedFst ψ negMulLog negMulLog_zero

end Schmidt

/-! ### Purification -/

variable (ρ : DensityOperator H)

/-- The vector `∑ i, √λᵢ eᵢ ⊗ eᵢ`, the vector of `purification ρ`. -/
noncomputable def purificationVec : H ⊗[ℂ] H :=
  ∑ i, (√(ρ.eigenvalues i) : ℂ) • ρ.eigenvectorBasis i ⊗ₜ[ℂ] ρ.eigenvectorBasis i

omit [CompleteSpace H] in
private theorem inner_purificationVec_rTensor (A : H →L[ℂ] H) :
    ⟪purificationVec ρ, A.rTensor H (purificationVec ρ)⟫_ℂ = tr (ρ.op * A) := by
  classical
  have h : ∀ k : ℂ, ∀ x y : H ⊗[ℂ] H, ⟪k • x, y⟫_ℂ = starRingEnd ℂ k * ⟪x, y⟫_ℂ :=
    fun k x y => inner_smul_left x y k
  have h' : ∀ k : ℂ, ∀ x y : H ⊗[ℂ] H, ⟪x, k • y⟫_ℂ = k * ⟪x, y⟫_ℂ :=
    fun k x y => inner_smul_right x y k
  rw [tr_mul_comm, tr_eq_sum_inner ρ.eigenvectorBasis, purificationVec, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [h, map_smul, h', Complex.conj_ofReal, ContinuousLinearMap.rTensor_tmul,
      TensorProduct.inner_tmul, ρ.eigenvectorBasis.inner_eq_one, mul_one, ← mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (ρ.eigenvalues_nonneg i), mul_apply_eq_comp,
      ρ.op_apply_eigenvectorBasis, map_smul, inner_smul_right]
  · intro j _ hj
    rw [h, map_smul, h', ContinuousLinearMap.rTensor_tmul, TensorProduct.inner_tmul,
      ρ.eigenvectorBasis.inner_eq_zero hj.symm, mul_zero, mul_zero, mul_zero]
  · exact fun hi => absurd (Finset.mem_univ i) hi

/-- **A purification** of `ρ`: the state `∑ i, √λᵢ eᵢ ⊗ eᵢ` of two copies of the system. -/
noncomputable def purification : State (H ⊗[ℂ] H) :=
  ⟨purificationVec ρ, by
    have h := inner_purificationVec_rTensor ρ 1
    rw [ContinuousLinearMap.rTensor_one, one_apply_eq_self, mul_one, ρ.tr_op] at h
    rw [@norm_eq_sqrt_re_inner ℂ, h]
    simp⟩

/-- **Every density operator is the reduced state of a pure state.** -/
theorem reducedFst_purification : (ofState (purification ρ)).reducedFst = ρ := by
  refine (reducedFst_unique _ _ fun A => ?_).symm
  rw [tr_ofState_mul]
  exact (inner_purificationVec_rTensor ρ A).symm

/-! ### The Araki–Lieb inequality -/

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [CompleteSpace G]

omit [CompleteSpace H] in
/-- Exchanging the two parts exchanges the reduced states. -/
theorem reducedFst_unitaryTransform_comm (ρ : DensityOperator (H ⊗[ℂ] K)) :
    (unitaryTransform (TensorProduct.commIsometry ℂ H K) ρ).reducedFst = ρ.reducedSnd := by
  refine DensityOperator.ext (eq_of_tr_mul_eq fun A => ?_)
  rw [tr_reducedFst_mul, tr_reducedSnd_mul]
  refine tr_unitaryTransform_mul _ _ _ _ fun v => ?_
  induction v using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

omit [CompleteSpace K] in
/-- Exchanging the two parts exchanges the reduced states. -/
theorem reducedSnd_unitaryTransform_comm (ρ : DensityOperator (H ⊗[ℂ] K)) :
    (unitaryTransform (TensorProduct.commIsometry ℂ H K) ρ).reducedSnd = ρ.reducedFst := by
  refine DensityOperator.ext (eq_of_tr_mul_eq fun A => ?_)
  rw [tr_reducedSnd_mul, tr_reducedFst_mul]
  refine tr_unitaryTransform_mul _ _ _ _ fun v => ?_
  induction v using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem vonNeumannEntropy_le_of_pure {R : Type*} [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] [FiniteDimensional ℂ R] [CompleteSpace R]
    (Ψ : State ((H ⊗[ℂ] K) ⊗[ℂ] R)) :
    vonNeumannEntropy (ofState Ψ).reducedFst.reducedFst
      ≤ vonNeumannEntropy (ofState Ψ).reducedFst.reducedSnd
        + vonNeumannEntropy (ofState Ψ).reducedFst := by
  set ρ := (ofState Ψ).reducedFst with hρ
  set U := TensorProduct.assocIsometry ℂ H K R
  set Φ : State (H ⊗[ℂ] (K ⊗[ℂ] R)) := ⟨U Ψ.vec, by rw [U.norm_map, Ψ.norm_vec]⟩
    with hΦ
  have htr : ∀ (A : H ⊗[ℂ] (K ⊗[ℂ] R) →L[ℂ] H ⊗[ℂ] (K ⊗[ℂ] R))
      (B : (H ⊗[ℂ] K) ⊗[ℂ] R →L[ℂ] (H ⊗[ℂ] K) ⊗[ℂ] R),
      (∀ v, A (U v) = U (B v)) → tr ((ofState Φ).op * A) = tr ((ofState Ψ).op * B) := by
    intro A B h
    rw [tr_ofState_mul, tr_ofState_mul, hΦ]
    exact (congrArg _ (h Ψ.vec)).trans (U.inner_map_map _ _)
  have h1 : (ofState Φ).reducedFst = ρ.reducedFst := by
    refine DensityOperator.ext (eq_of_tr_mul_eq fun A => ?_)
    rw [tr_reducedFst_mul, tr_reducedFst_mul]
    conv_rhs => rw [hρ, tr_reducedFst_mul]
    refine htr _ _ fun v => ?_
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x z =>
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul x y => simp [U]
  have h2 : (ofState Φ).reducedSnd.reducedFst = ρ.reducedSnd := by
    refine DensityOperator.ext (eq_of_tr_mul_eq fun B => ?_)
    rw [tr_reducedFst_mul, tr_reducedSnd_mul, tr_reducedSnd_mul]
    conv_rhs => rw [hρ, tr_reducedFst_mul]
    refine htr _ _ fun v => ?_
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x z =>
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul x y => simp [U]
  have h3 : (ofState Φ).reducedSnd.reducedSnd = (ofState Ψ).reducedSnd := by
    refine DensityOperator.ext (eq_of_tr_mul_eq fun C => ?_)
    rw [tr_reducedSnd_mul, tr_reducedSnd_mul, tr_reducedSnd_mul]
    refine htr _ _ fun v => ?_
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x z =>
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul x y => simp [U]
  have hwhole : vonNeumannEntropy ρ = vonNeumannEntropy (ofState Ψ).reducedSnd := by
    rw [hρ, vonNeumannEntropy_reducedFst_eq_reducedSnd]
  rw [← h1, vonNeumannEntropy_reducedFst_eq_reducedSnd, ← h2, hwhole, ← h3]
  exact vonNeumannEntropy_le_add _

/-- One half of the Araki–Lieb inequality: `S(A) ≤ S(B) + S(AB)`. -/
theorem vonNeumannEntropy_reducedFst_le (ρ : DensityOperator (H ⊗[ℂ] K)) :
    vonNeumannEntropy ρ.reducedFst
      ≤ vonNeumannEntropy ρ.reducedSnd + vonNeumannEntropy ρ := by
  have h := vonNeumannEntropy_le_of_pure (purification ρ)
  rwa [reducedFst_purification] at h

/-- **Araki–Lieb inequality**: `|S(A) - S(B)| ≤ S(AB)`. -/
theorem abs_vonNeumannEntropy_sub_le (ρ : DensityOperator (H ⊗[ℂ] K)) :
    |vonNeumannEntropy ρ.reducedFst - vonNeumannEntropy ρ.reducedSnd|
      ≤ vonNeumannEntropy ρ := by
  have h1 := vonNeumannEntropy_reducedFst_le ρ
  have h2 := vonNeumannEntropy_reducedFst_le
    (unitaryTransform (TensorProduct.commIsometry ℂ H K) ρ)
  rw [reducedFst_unitaryTransform_comm, reducedSnd_unitaryTransform_comm,
    vonNeumannEntropy_unitaryTransform] at h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

end PhysicsMath.QuantumMechanics.Entropy
