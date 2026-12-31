module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhysicsMath.CondensedMatter.ToricCode.Indistinguishability
public import PhysicsMath.QuantumMechanics.QuantumCodes.Recovery

/-!
# Codes in many qubits: distance and correction

A code is the range of an orthogonal projection `P` on the space of the qubits on a finite set `E`.
It has the **distance** `d` or more if `P O P = c P` for every operator `O` on fewer than `d`
qubits (the condition of Knill and Laflamme). It is enough to check this for the Pauli operators.
Such a code corrects every noise whose errors act on fewer than `d/2` qubits each, and for `d = 3`
one and the same recovery corrects every channel that acts on one unknown qubit.

## Physical assumptions
None beyond the postulates of quantum mechanics. Noise on the stored qubits is given by its Kraus
operators, and the recovery is a perfect physical operation: these are models, inputs.

## Main definitions
- `HasCodeDistance P d`
- `CorrectsOneQubit P`: one recovery undoes any noise on any one qubit
- `randomPauli x`: the noise that applies a random Pauli operator to one random qubit

## Main results
- `hasCodeDistance_of_pauli`: it is enough to check the Pauli operators
- `isCorrectable_of_knill`: the theorem of Knill and Laflamme for matrices
- `HasCodeDistance.isCorrectable`
- `HasCodeDistance.exists_recovery_one_qubit`: **the discretization of errors** (Shor)
- `hasCodeDistance_three_of_isCorrectable`: conversely, correcting random Pauli errors on one
  qubit needs the distance three
- `not_smul_of_anticommute`: two anticommuting operators that preserve the code are not numbers
  on it

## Not covered
Approximate correction, faulty recovery, errors that accumulate in time.

## References
- E. Knill, R. Laflamme, *Theory of quantum error-correcting codes*, Phys. Rev. A **55**, 900
  (1997), doi 10.1103/PhysRevA.55.900
- P. W. Shor, *Scheme for reducing decoherence in quantum computer memory*, Phys. Rev. A **52**,
  R2493 (1995), doi 10.1103/PhysRevA.52.R2493
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.QuantumMechanics.QuantumCodes

open Mathematics ManyBody Channels CondensedMatter.ToricCode

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The code with the projection `P` has the **distance** `d` or more: every operator on fewer than
`d` qubits is a number on the code. -/
def HasCodeDistance (P : QubitOp E) (d : ℕ) : Prop :=
  ∀ S : Finset E, #S < d → ∀ O : QubitOp E, IsSupportedOn S O → ∃ c : ℂ, P * O * P = c • P

/-- **One recovery corrects any one qubit**: there is a channel `R` that restores every state of
the code `P` after every channel, given by Kraus operators `K i`, that acts on a single qubit,
whichever qubit it is. -/
def CorrectsOneQubit (P : QubitOp E) : Prop :=
  ∃ R : Channels.SuperOp (EuclideanSpace ℂ (E → ZMod 2)) (EuclideanSpace ℂ (E → ZMod 2)),
    IsChannel R ∧ ∀ (q : E) (n : ℕ) (K : Fin n → QubitOp E), (∀ i, IsSupportedOn {q} (K i)) →
      ∑ i, (K i)ᴴ * K i = 1 →
      ∀ ρ, IsCodeState (Complex2.toHilbert P) ρ →
        R (krausMap (fun i => Complex2.toHilbert (K i)) ρ.op) = ρ.op

/-- The dimension of the code, the range of `P`, is the trace of `P`. -/
theorem finrank_range_eq_trace {P : QubitOp E} (hP : IsIdempotentElem P) :
    (Module.finrank ℂ (LinearMap.range (Complex2.toHilbert P).toLinearMap) : ℂ) = P.trace := by
  have h : IsIdempotentElem (toLpLin 2 2 P) := by
    change toLpLin 2 2 P * toLpLin 2 2 P = toLpLin 2 2 P
    rw [Module.End.mul_eq_comp, ← toLpLin_mul_same, hP.eq]
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ h).trace
  have h2 : LinearMap.trace ℂ (EuclideanSpace ℂ (E → ZMod 2)) (toLpLin 2 2 P) = P.trace := by
    rw [toLpLin_eq_toLin, trace_toLin_eq]
  rw [h2] at ht
  rw [ht]
  rfl

/-- It is enough to check the condition for the Pauli operators. -/
theorem hasCodeDistance_of_pauli {P : QubitOp E} {d : ℕ}
    (h : ∀ S : Finset E, #S < d → ∀ a b : E → ZMod 2, VanishesOn a S → VanishesOn b S →
      ∃ c : ℂ, P * pauliOp a b * P = c • P) : HasCodeDistance P d := by
  intro S hS O hO
  have key : ∀ a b : E → ZMod 2, ∃ c : ℂ, P * (pauliCoeff O a b • pauliOp a b) * P = c • P := by
    intro a b
    by_cases hc : pauliCoeff O a b = 0
    · exact ⟨0, by rw [hc, zero_smul, mul_zero, zero_mul, zero_smul]⟩
    obtain ⟨ha, hb⟩ := isSupportedOn_iff_pauliCoeff.1 hO a b hc
    obtain ⟨c, h'⟩ := h S hS a b ha hb
    exact ⟨pauliCoeff O a b * c, by rw [mul_smul_comm, smul_mul_assoc, h', smul_smul]⟩
  choose c hc using key
  refine ⟨∑ a, ∑ b, c a b, ?_⟩
  conv_lhs => rw [← sum_pauliCoeff_smul O]
  simp only [mul_sum, sum_mul, hc, sum_smul]

/-- **The theorem of Knill and Laflamme for matrices**: errors `K i` with
`P (K i)† (K j) P = α i j P`, which preserve the trace of code states, can be corrected. -/
theorem isCorrectable_of_knill {ι : Type*} [Fintype ι] {P : QubitOp E} (hP : IsStarProjection P)
    {K : ι → QubitOp E} (htr : P * (∑ i, (K i)ᴴ * K i) * P = P)
    (h : ∀ i j, ∃ c : ℂ, P * ((K i)ᴴ * K j) * P = c • P) :
    IsCorrectable (Complex2.toHilbert P) fun i => Complex2.toHilbert (K i) := by
  choose α hα using h
  have hadj : ∀ i, (Complex2.toHilbert (K i)).adjoint = Complex2.toHilbert (K i)ᴴ := fun i =>
    (map_star Complex2.toHilbert (K i)).symm
  refine isCorrectable_of_knill_condition (hP.map Complex2.toHilbert) (α := α) ?_
    fun i j => ?_
  · simp only [hadj, ← ContinuousLinearMap.mul_def, ← map_mul, ← map_sum]
    rw [htr]
  · rw [hadj, ← map_mul, ← map_mul, ← map_mul, mul_assoc P, hα, map_smul]

/-- A code of distance `d` corrects every noise whose errors act on fewer than `d/2` qubits
each. -/
theorem HasCodeDistance.isCorrectable {P : QubitOp E} {d : ℕ} (hd : HasCodeDistance P d)
    (hP : IsStarProjection P) {ι : Type*} [Fintype ι] (K : ι → QubitOp E) (S : ι → Finset E)
    (hK : ∀ i, IsSupportedOn (S i) (K i)) (hS : ∀ i, 2 * #(S i) < d)
    (htr : P * (∑ i, (K i)ᴴ * K i) * P = P) :
    IsCorrectable (Complex2.toHilbert P) fun i => Complex2.toHilbert (K i) := by
  refine isCorrectable_of_knill hP htr fun i j => ?_
  refine hd (S i ∪ S j) ?_ _ ?_
  · have h1 := card_union_le (S i) (S j)
    have h2 := hS i
    have h3 := hS j
    omega
  · have hi : IsSupportedOn (S i ∪ S j) (K i)ᴴ := by
      rw [← star_eq_conjTranspose]
      exact ((hK i).mono subset_union_left).star
    exact hi.mul ((hK j).mono subset_union_right)

/-! ### Errors on one qubit -/

omit [Fintype E] in
/-- The string with the bit `x` at the qubit `q` and zeros elsewhere vanishes outside `{q}`. -/
theorem vanishesOn_single (q : E) (x : ZMod 2) : VanishesOn (Pi.single q x) {q} :=
  fun _ he => Pi.single_eq_of_ne (M := fun _ => ZMod 2) (mem_singleton.not.1 he) x

/-- The noise with the Kraus operators `4^{-1/2} |E|^{-1/2} X^x Z^z` on one qubit `q`: a random
Pauli operator, possibly the identity, on a random qubit. -/
noncomputable def randomPauli (k : E × ZMod 2 × ZMod 2) : QubitOp E :=
  (√(4 * Fintype.card E : ℝ) : ℂ)⁻¹ • pauliOp (Pi.single k.1 k.2.1) (Pi.single k.1 k.2.2)

private theorem sqrt_inv_mul_sqrt_inv (x : ℝ) (hx : 0 ≤ x) :
    star ((√x : ℂ)⁻¹) * (√x : ℂ)⁻¹ = (x : ℂ)⁻¹ := by
  rw [star_inv₀, RCLike.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hx]

/-- Random Pauli errors preserve the trace. -/
theorem sum_randomPauli [Nonempty E] :
    ∑ k : E × ZMod 2 × ZMod 2, (randomPauli k)ᴴ * randomPauli k = 1 := by
  have h : ∀ k : E × ZMod 2 × ZMod 2, (randomPauli k)ᴴ * randomPauli k
      = ((4 * Fintype.card E : ℝ) : ℂ)⁻¹ • (1 : QubitOp E) := fun k => by
    have hu := Unitary.star_mul_self_of_mem
      (pauliOp_mem_unitary (Pi.single k.1 k.2.1) (Pi.single k.1 k.2.2))
    rw [star_eq_conjTranspose] at hu
    rw [randomPauli, conjTranspose_smul, smul_mul_smul_comm, hu,
      sqrt_inv_mul_sqrt_inv _ (by positivity)]
  have hn : (Fintype.card E : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [sum_congr rfl fun k _ => h k, sum_const, card_univ, Fintype.card_prod, Fintype.card_prod,
    ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have h4 : ((Fintype.card E * (2 * 2) : ℕ) : ℂ) * ((4 * Fintype.card E : ℝ) : ℂ)⁻¹ = 1 := by
    push_cast
    field_simp
  rw [h4, one_smul]

/-- An operator on the single qubit `q` is a combination of the errors `randomPauli`. -/
theorem exists_eq_sum_randomPauli {q : E} {A : QubitOp E}
    (hA : IsSupportedOn {q} A) : ∃ c : E × ZMod 2 × ZMod 2 → ℂ, A = ∑ k, c k • randomPauli k := by
  have : Nonempty E := ⟨q⟩
  have hn : (√(4 * Fintype.card E : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Fintype.card E := Nat.cast_pos.2 Fintype.card_pos
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero (by positivity)]
    positivity
  refine ⟨fun k => if k.1 = q then
    (√(4 * Fintype.card E : ℝ) : ℂ) * pauliCoeff A (Pi.single q k.2.1) (Pi.single q k.2.2)
    else 0, ?_⟩
  have hsingle : ∀ a : E → ZMod 2, VanishesOn a {q} → a = Pi.single q (a q) := fun a ha => by
    funext e
    by_cases he : e = q
    · subst he
      rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne he, ha e (mem_singleton.not.2 he)]
  have hrhs : ∑ k : E × ZMod 2 × ZMod 2, (if k.1 = q then
        (√(4 * Fintype.card E : ℝ) : ℂ) * pauliCoeff A (Pi.single q k.2.1) (Pi.single q k.2.2)
        else 0) • randomPauli k
      = ∑ x : ZMod 2 × ZMod 2, pauliCoeff A (Pi.single q x.1) (Pi.single q x.2)
          • pauliOp (Pi.single q x.1) (Pi.single q x.2) := by
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single q]
    · refine sum_congr rfl fun x _ => ?_
      rw [ite_eq_left rfl, randomPauli, smul_smul, mul_right_comm, mul_inv_cancel₀ hn, one_mul]
    · intro e he
      exact sum_eq_zero fun x _ => by rw [ite_eq_right he, zero_smul]
  rw [hrhs]
  conv_lhs => rw [← sum_pauliCoeff_smul A]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun x : ZMod 2 × ZMod 2 =>
    ((Pi.single q x.1 : E → ZMod 2), (Pi.single q x.2 : E → ZMod 2))) ?_ _ _ ?_ fun _ => rfl
  · intro x y h
    have h1 := congrFun (congrArg Prod.fst h) q
    have h2 := congrFun (congrArg Prod.snd h) q
    simp only [Pi.single_eq_same] at h1 h2
    exact Prod.ext h1 h2
  · intro p hp
    by_cases hc : pauliCoeff A p.1 p.2 = 0
    · rw [hc, zero_smul]
    obtain ⟨ha, hb⟩ := isSupportedOn_iff_pauliCoeff.1 hA p.1 p.2 hc
    exact absurd ⟨(p.1 q, p.2 q), Prod.ext (hsingle _ ha).symm (hsingle _ hb).symm⟩ hp

/-- A code of distance three corrects the random Pauli errors on one qubit. -/
theorem HasCodeDistance.isCorrectable_randomPauli [Nonempty E] {P : QubitOp E}
    (hd : HasCodeDistance P 3) (hP : IsStarProjection P) :
    IsCorrectable (Complex2.toHilbert P) fun k : E × ZMod 2 × ZMod 2 =>
      Complex2.toHilbert (randomPauli k) := by
  refine hd.isCorrectable hP randomPauli (fun k => {k.1}) (fun k => ?_) (fun k => ?_) ?_
  · exact (isSupportedOn_pauliOp (vanishesOn_single _ _) (vanishesOn_single _ _)).smul _
  · rw [card_singleton]
    norm_num
  · rw [sum_randomPauli, mul_one, hP.isIdempotentElem.eq]

/-- **The discretization of errors** (Shor): a code of distance three has one recovery that
restores every code state after *any* noise on *any* one qubit. -/
theorem HasCodeDistance.exists_recovery_one_qubit {P : QubitOp E}
    (hd : HasCodeDistance P 3) (hP : IsStarProjection P) : CorrectsOneQubit P := by
  rcases isEmpty_or_nonempty E with h | h
  · -- there is no qubit: the identity is a recovery
    exact ⟨krausMap fun _ : Unit => 1,
      isChannel_krausMap _ (by simp [ContinuousLinearMap.one_def]), fun q => isEmptyElim q⟩
  obtain ⟨R, hR, hcorr⟩ := hd.isCorrectable_randomPauli hP
  refine ⟨R, hR, fun q n K hK htr ρ hρ => ?_⟩
  choose c hc using fun i => exists_eq_sum_randomPauli (hK i)
  refine recovery_of_linearCombinations (hP.map Complex2.toHilbert) hR hcorr c
    (fun i => ?_) ?_ ρ hρ
  · conv_lhs => rw [hc i]
    simp only [map_sum, map_smul, sum_mul, smul_mul_assoc]
  · have hadj : ∀ i, (Complex2.toHilbert (K i)).adjoint = Complex2.toHilbert (K i)ᴴ := fun i =>
      (map_star Complex2.toHilbert (K i)).symm
    simp only [hadj, ← ContinuousLinearMap.mul_def, ← map_mul, ← map_sum]
    rw [htr, mul_one, hP.isIdempotentElem.eq]

/-! ### What correction requires -/

omit [Fintype E] in
/-- A Pauli operator on at most two qubits is, up to a factor, a product of two Pauli operators on
one qubit. -/
theorem exists_two_singles {S : Finset E} [Nonempty E] (hS : #S < 3) {a b : E → ZMod 2}
    (ha : VanishesOn a S) (hb : VanishesOn b S) :
    ∃ q r : E, a = Pi.single q (a q) + Pi.single r (if q = r then 0 else a r)
      ∧ b = Pi.single q (b q) + Pi.single r (if q = r then 0 else b r) := by
  obtain ⟨q, r, hqr⟩ : ∃ q r : E, S ⊆ {q, r} := by
    have h : #S = 0 ∨ #S = 1 ∨ #S = 2 := by omega
    rcases h with h | h | h
    · exact ⟨Classical.arbitrary E, Classical.arbitrary E, by simp [card_eq_zero.1 h]⟩
    · obtain ⟨q, hq⟩ := card_eq_one.1 h
      exact ⟨q, q, by simp [hq]⟩
    · obtain ⟨q, r, -, hq⟩ := card_eq_two.1 h
      exact ⟨q, r, hq.subset⟩
  have key : ∀ f : E → ZMod 2, VanishesOn f S →
      f = Pi.single q (f q) + Pi.single r (if q = r then 0 else f r) := by
    intro f hf
    funext e
    rw [Pi.add_apply]
    by_cases heq : e = q
    · subst heq
      rw [Pi.single_eq_same]
      by_cases h : e = r
      · subst h
        rw [ite_eq_left rfl, Pi.single_zero, Pi.zero_apply, add_zero]
      · rw [Pi.single_eq_of_ne h, add_zero]
    · rw [Pi.single_eq_of_ne heq, zero_add]
      by_cases her : e = r
      · subst her
        rw [Pi.single_eq_same, ite_eq_right (Ne.symm heq)]
      · rw [Pi.single_eq_of_ne her, hf e]
        intro he
        rcases mem_insert.1 (hqr he) with h | h
        exacts [heq h, her (mem_singleton.1 h)]
  exact ⟨q, r, key a ha, key b hb⟩

/-- **Conversely**: a code that corrects the random Pauli errors on one qubit has the distance
three. -/
theorem hasCodeDistance_three_of_isCorrectable {P : QubitOp E}
    (hP : IsStarProjection P)
    (h : IsCorrectable (Complex2.toHilbert P) fun k : E × ZMod 2 × ZMod 2 =>
      Complex2.toHilbert (randomPauli k)) : HasCodeDistance P 3 := by
  rcases isEmpty_or_nonempty E with hE | hE
  · -- there is no qubit: every operator is a number
    intro S _ O _
    have hO : O = O 0 0 • (1 : QubitOp E) := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
    refine ⟨O 0 0, ?_⟩
    conv_lhs => rw [hO]
    rw [mul_smul_comm, mul_one, smul_mul_assoc, hP.isIdempotentElem.eq]
  obtain ⟨α, hα⟩ := knill_condition_of_isCorrectable (hP.map Complex2.toHilbert) h
  refine hasCodeDistance_of_pauli fun S hS a b ha hb => ?_
  obtain ⟨q, r, ha', hb'⟩ := exists_two_singles hS ha hb
  set k : E × ZMod 2 × ZMod 2 := (q, a q, b q) with hk
  set l : E × ZMod 2 × ZMod 2 := (r, if q = r then 0 else a r, if q = r then 0 else b r) with hl
  have h1 : P * ((randomPauli k)ᴴ * randomPauli l) * P = α k l • P := by
    have h2 := hα k l
    have hadj : (Complex2.toHilbert (randomPauli k)).adjoint
        = Complex2.toHilbert (randomPauli k)ᴴ := (map_star Complex2.toHilbert _).symm
    rw [hadj, ← map_mul, ← map_mul, ← map_mul, ← map_smul] at h2
    rw [← mul_assoc]
    exact Complex2.toHilbert.injective h2
  have hn : (0 : ℝ) < 4 * Fintype.card E := by
    have : (0 : ℝ) < Fintype.card E := Nat.cast_pos.2 Fintype.card_pos
    positivity
  -- the product of the two errors is a multiple of `X^a Z^b`
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℂ, s ≠ 0 ∧ (randomPauli k)ᴴ * randomPauli l = s • pauliOp a b := by
    set x : E → ZMod 2 := Pi.single q (a q)
    set z : E → ZMod 2 := Pi.single q (b q)
    have hadj : (pauliOp x z)ᴴ = binSign (x ⬝ᵥ z) • pauliOp x z := by
      rw [pauliOp, conjTranspose_mul, conjTranspose_xOp, conjTranspose_zOp, zOp_mul_xOp]
    refine ⟨star ((√(4 * Fintype.card E : ℝ) : ℂ)⁻¹) * (√(4 * Fintype.card E : ℝ) : ℂ)⁻¹
      * (binSign (x ⬝ᵥ z)
        * binSign (Pi.single r (if q = r then 0 else a r) ⬝ᵥ z)), ?_, ?_⟩
    · rw [sqrt_inv_mul_sqrt_inv _ hn.le]
      have hu : ∀ y : ZMod 2, binSign y ≠ 0 := fun y hy => by
        simpa [hy] using binSign_mul_self y
      exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.2 hn.ne'))
        (mul_ne_zero (hu _) (hu _))
    · rw [randomPauli, randomPauli, conjTranspose_smul, smul_mul_smul_comm, hk, hl, hadj,
        smul_mul_assoc, pauliOp_mul, ← ha', ← hb', smul_smul, smul_smul, mul_assoc]
  refine ⟨s⁻¹ * α k l, ?_⟩
  rw [hs, mul_smul_comm, smul_mul_assoc] at h1
  rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hs0, one_smul]

/-! ### Operators that are not numbers on the code -/

/-- If two invertible operators preserve the code and anticommute, the first is not a number on
the code: it acts on the stored state. -/
theorem not_smul_of_anticommute {P L M : QubitOp E} (hP : IsStarProjection P) (hP0 : P ≠ 0)
    (hL : Commute L P) (hM : Commute M P) (hLu : L ∈ unitary (QubitOp E))
    (hMu : M ∈ unitary (QubitOp E)) (hanti : L * M = -(M * L)) (c : ℂ) :
    P * L * P ≠ c • P := by
  intro h
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hLP : L * P = c • P := by
    rw [← h, ← hL.eq, mul_assoc, hPP]
  have h1 : M * L * P = c • (M * P) := by rw [mul_assoc, hLP, mul_smul_comm]
  have h2 : L * M * P = c • (M * P) := by
    rw [mul_assoc, hM.eq, ← mul_assoc, hLP, smul_mul_assoc, ← hM.eq]
  rw [hanti, neg_mul, h1] at h2
  have h3 : (2 : ℂ) • (c • (M * P)) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h2]
    exact neg_add_cancel _
  have h4 : c • P = 0 := by
    have h5 := congrArg (star M * ·) ((smul_eq_zero.1 h3).resolve_left two_ne_zero)
    simpa only [mul_smul_comm, ← mul_assoc, Unitary.star_mul_self_of_mem hMu, one_mul,
      mul_zero] using h5
  have h6 : L * P = 0 := hLP.trans h4
  have h7 := congrArg (star L * ·) h6
  simp only [← mul_assoc, Unitary.star_mul_self_of_mem hLu, one_mul, mul_zero] at h7
  exact hP0 h7

end PhysicsMath.QuantumMechanics.QuantumCodes
