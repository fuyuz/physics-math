module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PhysicsMath.CondensedMatter.ToricCode.Indistinguishability
public import PhysicsMath.QuantumMechanics.Entropy.Basic

/-!
# The entanglement entropy of the toric code

Split the edges into a region `A` and its complement `B`. The reduced state of `A` in a loop state
has a flat spectrum, and its entropy is `log |G| - log |G_A| - log |G_B|`, where `G` is the group
of sets of edges flipped by products of stars, and `G_A`, `G_B` are its members inside `A` and
inside `B`: it counts the independent products of stars that cross the boundary.

If the edges have two ends, the complex is connected, and both `A` and `B` are connected, the
entropy is `(n - 1) log 2`, where `n` is the number of vertices on the boundary. The term `n log 2`
is the area law; the constant `- log 2` is the **topological entanglement entropy**.

## Physical assumptions
None beyond the postulates of quantum mechanics.

## Main definitions
- `reducedMatrix ψ A`: the reduced density matrix of the edges in `A`
- `reducedState ψ A`: the same as a density operator
- `regionVertices A`: the vertices that are ends of edges in `A`

## Main results
- `inner_onSites_eq_trace`: `ψ` and `reducedMatrix ψ A` give the same expectation values on `A`
- `vonNeumannEntropy_reducedState_loopState`: the entropy in terms of the groups of stars
- `entropy_eq_card_boundary`: **`S = (n - 1) log 2`**
- `reducedMatrix_eq_of_noLogical`: on a set without logical operators all ground states have the
  same reduced state

## Not covered
Concrete regions, for which see `EntropyRegions.lean`, and the combinations of entropies of several
regions by which Kitaev and Preskill, and Levin and Wen, isolate the constant.

## References
- A. Kitaev, J. Preskill, *Topological entanglement entropy*, Phys. Rev. Lett. 96, 110404 (2006)
- M. Levin, X.-G. Wen, *Detecting topological order in a ground state wave function*,
  Phys. Rev. Lett. 96, 110405 (2006)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder InnerProductSpace

namespace PhysicsMath.CondensedMatter.ToricCode

open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.ManyBody
  PhysicsMath.QuantumMechanics.MixedStates PhysicsMath.QuantumMechanics.Entropy
  PhysicsMath.StatisticalMechanics.Canonical

variable {E : Type*} [Fintype E] [DecidableEq E]

/-! ### Reduced states -/

omit [Fintype E] in
private theorem splitConfig_symm_of_mem {A : Finset E}
    (i : Inside (fun _ : E => ZMod 2) A) (p : Outside (fun _ : E => ZMod 2) A) {e : E}
    (h : e ∈ A) : (splitConfig (Q := fun _ : E => ZMod 2) A).symm (i, p) e = i ⟨e, h⟩ :=
  dite_eq_left h

omit [Fintype E] in
private theorem splitConfig_symm_of_notMem {A : Finset E}
    (i : Inside (fun _ : E => ZMod 2) A) (p : Outside (fun _ : E => ZMod 2) A) {e : E}
    (h : e ∉ A) : (splitConfig (Q := fun _ : E => ZMod 2) A).symm (i, p) e = p ⟨e, h⟩ :=
  dite_eq_right h

/-- The amplitudes of `ψ` as a matrix from the outside of `A` to the inside. -/
noncomputable def amplitudes (ψ : (E → ZMod 2) → ℂ) (A : Finset E) :
    Matrix (Inside (fun _ : E => ZMod 2) A) (Outside (fun _ : E => ZMod 2) A) ℂ :=
  Matrix.of fun i p => ψ ((splitConfig A).symm (i, p))

/-- The reduced density matrix of the edges in `A`: the partial trace of `|ψ⟩⟨ψ|`. -/
noncomputable def reducedMatrix (ψ : (E → ZMod 2) → ℂ) (A : Finset E) :
    Matrix (Inside (fun _ : E => ZMod 2) A) (Inside (fun _ : E => ZMod 2) A) ℂ :=
  amplitudes ψ A * (amplitudes ψ A)ᴴ

/-- The reduced matrix gives the expectation values of all operators of `A`. -/
theorem inner_onSites_eq_trace (ψ : (E → ZMod 2) → ℂ) (A : Finset E)
    (m : Matrix (Inside (fun _ : E => ZMod 2) A) (Inside (fun _ : E => ZMod 2) A) ℂ) :
    star ψ ⬝ᵥ (onSites (Q := fun _ : E => ZMod 2) A m *ᵥ ψ)
      = (reducedMatrix ψ A * m).trace := by
  have hsum : ∀ f : (E → ZMod 2) → ℂ,
      ∑ σ, f σ = ∑ p, ∑ i, f ((splitConfig (Q := fun _ : E => ZMod 2) A).symm (i, p)) :=
    fun f => by
      rw [← Equiv.sum_comp (splitConfig (Q := fun _ : E => ZMod 2) A).symm f,
        Fintype.sum_prod_type_right]
  have happly : ∀ i j p q, onSites (Q := fun _ : E => ZMod 2) A m
      ((splitConfig A).symm (i, p)) ((splitConfig A).symm (j, q))
      = if p = q then m i j else 0 := by
    intro i j p q
    have hc : (∀ x ∉ A, (splitConfig (Q := fun _ : E => ZMod 2) A).symm (i, p) x
        = (splitConfig (Q := fun _ : E => ZMod 2) A).symm (j, q) x) ↔ p = q := by
      refine ⟨fun h => funext fun x => ?_, fun h x hx => ?_⟩
      · have := h x x.2
        rwa [splitConfig_symm_of_notMem i p x.2, splitConfig_symm_of_notMem j q x.2] at this
      · rw [splitConfig_symm_of_notMem i p hx, splitConfig_symm_of_notMem j q hx, h]
    have hi : ∀ (k : Inside (fun _ : E => ZMod 2) A) (r : Outside (fun _ : E => ZMod 2) A),
        (fun x : {x // x ∈ A} => (splitConfig (Q := fun _ : E => ZMod 2) A).symm (k, r) x) = k :=
      fun k r => funext fun x => splitConfig_symm_of_mem k r x.2
    rw [onSites_apply, hi, hi]
    simp only [hc]
  have hmv : ∀ i p, (onSites (Q := fun _ : E => ZMod 2) A m *ᵥ ψ) ((splitConfig A).symm (i, p))
      = ∑ j, m i j * ψ ((splitConfig A).symm (j, p)) := by
    intro i p
    rw [mulVec, dotProduct, hsum]
    simp only [happly, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, mem_univ, ite_true]
  rw [dotProduct, hsum, sum_comm]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, reducedMatrix, amplitudes, of_apply,
    conjTranspose_apply, Pi.star_apply, hmv, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => by ring

/-- The reduced state of a normalized wave function. -/
noncomputable def reducedState (ψ : (E → ZMod 2) → ℂ) (A : Finset E)
    (hψ : star ψ ⬝ᵥ ψ = 1) :
    DensityOperator (EuclideanSpace ℂ (Inside (fun _ : E => ZMod 2) A)) where
  op := toEuclideanCLM (𝕜 := ℂ) (reducedMatrix ψ A)
  isPositive := by
    rw [← ContinuousLinearMap.isPositive_toLinearMap_iff, coe_toEuclideanCLM_eq_toEuclideanLin,
      isPositive_toEuclideanLin_iff]
    exact posSemidef_self_mul_conjTranspose _
  tr_op := by
    have h : (reducedMatrix ψ A).trace = 1 := by
      have := inner_onSites_eq_trace ψ A 1
      rw [map_one, one_mulVec, mul_one, hψ] at this
      exact this.symm
    rw [tr, coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanLin_eq_toLin_orthonormal,
      trace_toLin_eq, h]

/-- A density operator with `ρ² = c ρ` has the entropy `- log c`: its spectrum is flat. -/
theorem vonNeumannEntropy_of_mul_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (ρ : DensityOperator H) {c : ℝ}
    (h : ρ.op * ρ.op = (c : ℂ) • ρ.op) : vonNeumannEntropy ρ = -Real.log c := by
  have hev : ∀ i, ρ.eigenvalues i = 0 ∨ ρ.eigenvalues i = c := fun i => by
    have h1 := congrArg (· (ρ.eigenvectorBasis i)) h
    simp only [mul_apply_eq_comp, _root_.smul_apply, ρ.op_apply_eigenvectorBasis, map_smul,
      smul_smul] at h1
    have h2 := smul_left_injective ℂ (ρ.eigenvectorBasis.toBasis.ne_zero i) (by simpa using h1)
    have h3 : ρ.eigenvalues i * ρ.eigenvalues i = c * ρ.eigenvalues i := by exact_mod_cast h2
    rcases eq_or_ne (ρ.eigenvalues i) 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (mul_right_cancel₀ h0 h3)
  have hterm : ∀ i, Real.negMulLog (ρ.eigenvalues i) = ρ.eigenvalues i * -Real.log c := fun i => by
    rcases hev i with h0 | h0 <;> rw [h0, Real.negMulLog]
    · rw [neg_zero, zero_mul, zero_mul]
    · rw [neg_mul_comm]
  simp only [vonNeumannEntropy, entropy, hterm, ← sum_mul, ρ.sum_eigenvalues, one_mul]

/-! ### Loop states -/

/-- A string of all edges, restricted to the inside of `A`. -/
def restrictInside (A : Finset E) (a : E → ZMod 2) : Inside (fun _ : E => ZMod 2) A :=
  fun e => a e.1

/-- A string of the inside of `A`, extended by zero. -/
def extendInside (A : Finset E) (i : Inside (fun _ : E => ZMod 2) A) : E → ZMod 2 :=
  fun e => if h : e ∈ A then i ⟨e, h⟩ else 0

namespace Complex2

variable {V F : Type*} [Fintype V] (C : Complex2 V E F)

/-- The products of stars that flip edges of `A` only, as sets of flipped edges. -/
def coboundariesIn (A : Finset E) : Submodule (ZMod 2) (E → ZMod 2) where
  carrier := {a | a ∈ C.coboundaries ∧ VanishesOn a A}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun e he => by
    rw [Pi.add_apply, ha.2 e he, hb.2 e he, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  smul_mem' c _ ha := ⟨Submodule.smul_mem _ c ha.1, fun e he => by
    rw [Pi.smul_apply, ha.2 e he, smul_zero]⟩

/-- The configurations of `A` compatible with a given one, as many as there are products of
stars inside `A`. -/
private theorem card_filter_coboundaries (A : Finset E) (i : Inside (fun _ : E => ZMod 2) A)
    [DecidablePred fun j => extendInside A (i + j) ∈ C.coboundaries] :
    #(univ.filter fun j => extendInside A (i + j) ∈ C.coboundaries)
      = Nat.card (C.coboundariesIn A) := by
  have hres : ∀ a : E → ZMod 2, VanishesOn a A →
      extendInside A (restrictInside A a) = a := fun a ha => funext fun e => by
    by_cases h : e ∈ A
    · simp [extendInside, restrictInside, h]
    · simp [extendInside, h, ha e h]
  have hext : ∀ j : Inside (fun _ : E => ZMod 2) A,
      restrictInside A (extendInside A j) = j := fun j => funext fun e => by
    simp [restrictInside, extendInside, e.2]
  have h2 : ∀ x y : Inside (fun _ : E => ZMod 2) A, x + (x + y) = y := fun x y =>
    funext fun e => by
      change x e + (x e + y e) = y e
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  let f : {j // extendInside A (i + j) ∈ C.coboundaries} ≃ C.coboundariesIn A :=
    { toFun := fun j => ⟨_, j.2, fun e he => dite_eq_right he⟩
      invFun := fun a => ⟨i + restrictInside A a.1, by
        rw [h2, hres a.1 a.2.2]
        exact a.2.1⟩
      left_inv := fun j => Subtype.ext (by
        change i + restrictInside A (extendInside A (i + j.1)) = j.1
        rw [hext, h2])
      right_inv := fun a => Subtype.ext (by
        change extendInside A (i + (i + restrictInside A a.1)) = a.1
        rw [h2, hres a.1 a.2.2]) }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr f]

/-- The normalized loop state of `γ`. -/
noncomputable def normalizedLoopState (γ : E → ZMod 2) : (E → ZMod 2) → ℂ :=
  ((√(Nat.card C.coboundaries))⁻¹ : ℂ) • C.loopState γ

theorem star_dotProduct_normalizedLoopState (γ : E → ZMod 2) :
    star (C.normalizedLoopState γ) ⬝ᵥ C.normalizedLoopState γ = 1 := by
  classical
  have hcard : ∑ σ, (starRingEnd ℂ) (C.loopState γ σ) * C.loopState γ σ
      = Nat.card C.coboundaries := by
    have h : ∀ σ, (starRingEnd ℂ) (C.loopState γ σ) * C.loopState γ σ
        = if σ + γ ∈ C.coboundaries then 1 else 0 := fun σ => by
      rw [loopState]
      split_ifs <;> simp
    simp only [h]
    refine (Equiv.sum_comp (Equiv.addRight γ) fun σ =>
      if σ ∈ C.coboundaries then (1 : ℂ) else 0).trans ?_
    rw [sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpos : (0 : ℝ) < Nat.card C.coboundaries := Nat.cast_pos.2 Nat.card_pos
  have hsq : (√(Nat.card C.coboundaries) : ℂ) * √(Nat.card C.coboundaries)
      = Nat.card C.coboundaries := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, Complex.ofReal_natCast]
  rw [normalizedLoopState, star_smul, smul_dotProduct, dotProduct_smul, smul_smul,
    smul_eq_mul, dotProduct]
  simp only [Pi.star_apply, hcard, star_inv₀, RCLike.star_def, Complex.conj_ofReal]
  rw [← mul_inv, hsq, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]

/-- The configurations outside `A` that are compatible with one inside: none, or as many as
there are products of stars outside `A`. -/
private theorem sum_filter_coset (γ : E → ZMod 2) (A : Finset E)
    (i : Inside (fun _ : E => ZMod 2) A) [DecidablePred (· ∈ C.coboundaries)] :
    (∑ p, if (splitConfig (Q := fun _ : E => ZMod 2) A).symm (i, p) + γ ∈ C.coboundaries
        then (1 : ℂ) else 0) = 0
      ∨ (∑ p, if (splitConfig (Q := fun _ : E => ZMod 2) A).symm (i, p) + γ ∈ C.coboundaries
        then (1 : ℂ) else 0) = Nat.card (C.coboundariesIn Aᶜ) := by
  classical
  set join := (splitConfig (Q := fun _ : E => ZMod 2) A).symm with hjoin
  have hin : ∀ (i p) (e : E) (h : e ∈ A), join (i, p) e = i ⟨e, h⟩ :=
    fun i p e h => splitConfig_symm_of_mem i p h
  have hout : ∀ (i p) (e : E) (h : e ∉ A), join (i, p) e = p ⟨e, h⟩ :=
    fun i p e h => splitConfig_symm_of_notMem i p h
  by_cases h : ∃ p, join (i, p) + γ ∈ C.coboundaries
  swap
  · exact Or.inl (sum_eq_zero fun p _ => ite_eq_right fun hp => h ⟨p, hp⟩)
  obtain ⟨p₀, hp₀⟩ := h
  refine Or.inr ?_
  have hiff : ∀ p, join (i, p) + γ ∈ C.coboundaries
      ↔ join (i, p) + join (i, p₀) ∈ C.coboundariesIn Aᶜ := by
    intro p
    have hv : VanishesOn (join (i, p) + join (i, p₀)) Aᶜ := fun e he => by
      have hA : e ∈ A := by simpa using he
      rw [Pi.add_apply, hin _ _ e hA, hin _ _ e hA, CharTwo.add_self_eq_zero]
    have he : join (i, p) + γ = (join (i, p₀) + γ) + (join (i, p) + join (i, p₀)) := by
      have key : ∀ x y g : ZMod 2, x + g = y + g + (x + y) := by decide
      exact funext fun e => key _ _ _
    rw [he, C.coboundaries.add_mem_iff_right hp₀]
    exact ⟨fun h => ⟨h, hv⟩, fun h => h.1⟩
  have hvan : ∀ a ∈ C.coboundariesIn Aᶜ,
      join (i, fun e => join (i, p₀) e + a e) = join (i, p₀) + a := by
    intro a ha
    funext e
    by_cases hA : e ∈ A
    · rw [Pi.add_apply, hin _ _ e hA, hin _ _ e hA, ha.2 e (by simpa using hA), add_zero]
    · rw [Pi.add_apply, hout _ _ e hA]
  have h2 : ∀ x y : E → ZMod 2, x + y + x = y := fun x y => by
    rw [add_right_comm, add_self_binary, zero_add]
  let f : {p // join (i, p) + join (i, p₀) ∈ C.coboundariesIn Aᶜ} ≃ C.coboundariesIn Aᶜ :=
    { toFun := fun p => ⟨_, p.2⟩
      invFun := fun a => ⟨fun e => join (i, p₀) e + a.1 e, by
        rw [hvan a.1 a.2, h2]
        exact a.2⟩
      left_inv := fun p => Subtype.ext (funext fun e => by
        have key : ∀ x y : ZMod 2, y + (x + y) = x := by decide
        change join (i, p₀) e + (join (i, p.1) e + join (i, p₀) e) = p.1 e
        rw [key, hout _ _ e e.2])
      right_inv := fun a => Subtype.ext (by
        change join (i, fun e => join (i, p₀) e + a.1 e) + join (i, p₀) = a.1
        rw [hvan a.1 a.2, h2]) }
  simp only [hiff, sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr f]

/-- The reduced matrix of a loop state satisfies `ρ² = (|G_A| |G_B| / |G|) ρ`. -/
theorem reducedMatrix_loopState_mul_self (γ : E → ZMod 2) (A : Finset E) :
    reducedMatrix (C.loopState γ) A * reducedMatrix (C.loopState γ) A
      = ((Nat.card (C.coboundariesIn A) : ℂ) * Nat.card (C.coboundariesIn Aᶜ))
        • reducedMatrix (C.loopState γ) A := by
  classical
  set join := (splitConfig (Q := fun _ : E => ZMod 2) A).symm with hjoin
  have hin : ∀ (i p) (e : E) (h : e ∈ A), join (i, p) e = i ⟨e, h⟩ :=
    fun i p e h => splitConfig_symm_of_mem i p h
  have hout : ∀ (i p) (e : E) (h : e ∉ A), join (i, p) e = p ⟨e, h⟩ :=
    fun i p e h => splitConfig_symm_of_notMem i p h
  have hfirst : ∀ i j p, (join (i, p) + γ ∈ C.coboundaries) →
      (join (j, p) + γ ∈ C.coboundaries ↔ extendInside A (i + j) ∈ C.coboundaries) := by
    intro i j p h
    have he : join (j, p) + γ = (join (i, p) + γ) + extendInside A (i + j) := by
      funext e
      have key : ∀ x y g : ZMod 2, y + g = x + g + (x + y) := by decide
      by_cases hA : e ∈ A
      · simp only [Pi.add_apply, hin _ _ e hA, extendInside, dite_eq_left hA]
        exact key _ _ _
      · simp only [Pi.add_apply, hout _ _ e hA, extendInside, dite_eq_right hA, add_zero]
    rw [he, C.coboundaries.add_mem_iff_right h]
  set d := fun i => ∑ p, if join (i, p) + γ ∈ C.coboundaries then (1 : ℂ) else 0 with hd
  have hρ : ∀ i j, reducedMatrix (C.loopState γ) A i j
      = if extendInside A (i + j) ∈ C.coboundaries then d i else 0 := by
    intro i j
    have h : ∀ p, C.loopState γ (join (i, p)) * star (C.loopState γ (join (j, p)))
        = if extendInside A (i + j) ∈ C.coboundaries
          then (if join (i, p) + γ ∈ C.coboundaries then (1 : ℂ) else 0) else 0 := by
      intro p
      simp only [loopState]
      by_cases h1 : join (i, p) + γ ∈ C.coboundaries
      · simp only [h1, ite_true, one_mul, hfirst i j p h1]
        split_ifs <;> simp
      · simp [h1]
    simp only [reducedMatrix, Matrix.mul_apply, amplitudes, of_apply, conjTranspose_apply,
      ← hjoin, h, hd, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hdd : ∀ i, d i = 0 ∨ d i = Nat.card (C.coboundariesIn Aᶜ) :=
    fun i => C.sum_filter_coset γ A i
  have hsame : ∀ i j, extendInside A (i + j) ∈ C.coboundaries → d j = d i := by
    intro i j h
    refine sum_congr rfl fun p _ => ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    constructor
    · intro hj
      rw [add_comm i] at h
      exact (hfirst j i p hj).2 h
    · exact fun hi => (hfirst i j p hi).2 h
  ext i k
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ j, reducedMatrix (C.loopState γ) A i j * reducedMatrix (C.loopState γ) A j k
      = if extendInside A (i + j) ∈ C.coboundaries
        then d i * reducedMatrix (C.loopState γ) A i k else 0 := by
    intro j
    rw [hρ i j]
    split_ifs with h
    swap
    · rw [zero_mul]
    have hiff : extendInside A (j + k) ∈ C.coboundaries
        ↔ extendInside A (i + k) ∈ C.coboundaries := by
      have he : extendInside A (j + k)
          = extendInside A (i + j) + extendInside A (i + k) := by
        funext e
        have key : ∀ x y z : ZMod 2, y + z = x + y + (x + z) := by decide
        by_cases hA : e ∈ A
        · simp only [extendInside, Pi.add_apply, dite_eq_left hA]
          exact key _ _ _
        · simp only [extendInside, Pi.add_apply, dite_eq_right hA, add_zero]
      rw [he, C.coboundaries.add_mem_iff_right h]
    rw [hρ j k, hρ i k, hsame i j h]
    simp only [hiff]
  simp only [hterm]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, C.card_filter_coboundaries, nsmul_eq_mul]
  rcases hdd i with h0 | h0
  · rw [hρ i k, h0]
    simp
  · rw [h0]
    ring

/-- **The entanglement entropy of a loop state** is `log |G| - log |G_A| - log |G_B|`: the
independent products of stars that cross the boundary, times `log 2`. -/
theorem vonNeumannEntropy_reducedState_loopState (γ : E → ZMod 2) (A : Finset E) :
    vonNeumannEntropy (reducedState (C.normalizedLoopState γ) A
        (C.star_dotProduct_normalizedLoopState γ))
      = Real.log (Nat.card C.coboundaries) - Real.log (Nat.card (C.coboundariesIn A))
        - Real.log (Nat.card (C.coboundariesIn Aᶜ)) := by
  have hpos : ∀ W : Submodule (ZMod 2) (E → ZMod 2), (0 : ℝ) < Nat.card W := fun W =>
    Nat.cast_pos.2 Nat.card_pos
  set N : ℝ := (Nat.card C.coboundaries : ℝ) with hN
  have hN0 : 0 < N := hpos _
  have hρ : reducedMatrix (C.normalizedLoopState γ) A
      = (N : ℂ)⁻¹ • reducedMatrix (C.loopState γ) A := by
    have hs : (√N : ℂ) * √N = N := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hN0.le]
    have hamp : amplitudes (C.normalizedLoopState γ) A
        = (√N : ℂ)⁻¹ • amplitudes (C.loopState γ) A := by
      ext i p
      simp only [amplitudes, normalizedLoopState, of_apply, Matrix.smul_apply, Pi.smul_apply,
        hN]
    rw [reducedMatrix, hamp, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_inv₀, RCLike.star_def, Complex.conj_ofReal, ← mul_inv, hs, reducedMatrix]
  rw [vonNeumannEntropy_of_mul_self _ (c := Nat.card (C.coboundariesIn A)
    * Nat.card (C.coboundariesIn Aᶜ) / N)]
  · rw [Real.log_div (mul_ne_zero (hpos _).ne' (hpos _).ne') hN0.ne',
      Real.log_mul (hpos _).ne' (hpos _).ne']
    ring
  · simp only [reducedState]
    rw [← map_mul, ← map_smul, hρ, Matrix.smul_mul, Matrix.mul_smul,
      C.reducedMatrix_loopState_mul_self, smul_smul, smul_smul, smul_smul]
    refine congrArg _ (congrArg (· • _) ?_)
    push_cast
    ring

/-! ### The boundary of a region -/

variable [DecidableEq V]

open Classical in
/-- The vertices that are ends of edges in `A`. -/
noncomputable def regionVertices (A : Finset E) : Finset V :=
  univ.filter fun v => ∃ e ∈ A, C.d1 v e ≠ 0

omit [DecidableEq E] [DecidableEq V] in
theorem mem_regionVertices (A : Finset E) (v : V) :
    v ∈ C.regionVertices A ↔ ∃ e ∈ A, C.d1 v e ≠ 0 := by
  classical
  simp [regionVertices]

/-- The number of products of stars inside `A`, if the rest of the edges is connected: all sets of
vertices on whose indicator the coboundary vanishes outside `A` are constant there. -/
private theorem natCard_coboundariesIn (A : Finset E) (hends : (1 : V → ZMod 2) ᵥ* C.d1 = 0)
    (hker : ∀ g : V → ZMod 2, g ᵥ* C.d1 = 0 → ∀ v w, g v = g w)
    (hB : ∀ g : V → ZMod 2, VanishesOn (g ᵥ* C.d1) A →
      ∀ v ∈ C.regionVertices Aᶜ, ∀ w ∈ C.regionVertices Aᶜ, g v = g w)
    (hne : (C.regionVertices Aᶜ).Nonempty) :
    Nat.card (C.coboundariesIn A) * 2 ^ #(C.regionVertices Aᶜ)
      = 2 ^ Fintype.card V := by
  set T := C.regionVertices Aᶜ with hT
  obtain ⟨v₀, hv₀⟩ := hne
  -- the sets of vertices that are constant on `T`
  set W : Submodule (ZMod 2) (V → ZMod 2) :=
    { carrier := {g | ∀ v ∈ T, g v = g v₀}
      add_mem' := fun ha hb v hv => by rw [Pi.add_apply, Pi.add_apply, ha v hv, hb v hv]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c _ ha v hv => by rw [Pi.smul_apply, Pi.smul_apply, ha v hv] } with hW
  have hmemW : ∀ g, g ∈ W ↔ VanishesOn (g ᵥ* C.d1) A := by
    intro g
    refine ⟨fun hg e he => ?_, fun hg v hv => hB g hg v hv v₀ hv₀⟩
    have h : ∀ v, g v * C.d1 v e = g v₀ * C.d1 v e := fun v => by
      by_cases hv : C.d1 v e = 0
      · rw [hv, mul_zero, mul_zero]
      · rw [hg v ((C.mem_regionVertices _ _).2 ⟨e, mem_compl.2 he, hv⟩)]
    have h1 : ∑ v, C.d1 v e = 0 := by
      have := congrFun hends e
      simpa [vecMul, dotProduct] using this
    change ∑ v, g v * C.d1 v e = 0
    rw [sum_congr rfl fun v _ => h v, ← mul_sum, h1, mul_zero]
  -- `W` consists of a constant on `T` and arbitrary values elsewhere
  have hWcard : Nat.card W * 2 ^ #T = 2 ^ Fintype.card V * 2 := by
    let f : W ≃ ZMod 2 × ({v // v ∉ T} → ZMod 2) :=
      { toFun := fun g => (g.1 v₀, fun v => g.1 v)
        invFun := fun p => ⟨fun v => if h : v ∈ T then p.1 else p.2 ⟨v, h⟩, fun v hv => by
          simp only [dite_eq_left hv, dite_eq_left hv₀]⟩
        left_inv := fun g => Subtype.ext (funext fun v => by
          by_cases h : v ∈ T
          · simp only [dite_eq_left h, g.2 v h]
          · simp only [dite_eq_right h])
        right_inv := fun p => Prod.ext (by simp only [dite_eq_left hv₀])
          (funext fun v => by simp only [dite_eq_right v.2]) }
    rw [Nat.card_congr f, Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_coe, mul_assoc,
      ← pow_add, Nat.sub_add_cancel (card_le_univ T), mul_comm]
  -- the coboundary maps `W` onto the products of stars inside `A`, with kernel the constants
  set φ : W →ₗ[ZMod 2] (E → ZMod 2) := C.d1.vecMulLinear.comp W.subtype with hφ
  have hrange : LinearMap.range φ = C.coboundariesIn A := by
    ext a
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨⟨g.1, rfl⟩, (hmemW g.1).1 g.2⟩
    · rintro ⟨⟨g, rfl⟩, hv⟩
      exact ⟨⟨g, (hmemW g).2 hv⟩, rfl⟩
  have hkerφ : Nat.card (LinearMap.ker φ) = 2 := by
    have hconst : ∀ c : ZMod 2, (fun _ : V => c) ᵥ* C.d1 = 0 := fun c => by
      have h : (fun _ : V => c) = c • (1 : V → ZMod 2) := funext fun _ => (mul_one c).symm
      rw [h, smul_vecMul, hends, smul_zero]
    let f : LinearMap.ker φ ≃ ZMod 2 :=
      { toFun := fun g => g.1.1 v₀
        invFun := fun c => ⟨⟨fun _ => c, fun _ _ => rfl⟩, hconst c⟩
        left_inv := fun g => Subtype.ext (Subtype.ext (funext fun v =>
          hker g.1.1 g.2 v₀ v))
        right_inv := fun _ => rfl }
    rw [Nat.card_congr f, Nat.card_zmod]
  have h := natCard_ker_mul_natCard_range φ
  rw [hkerφ, hrange] at h
  rw [← h, mul_assoc, mul_comm 2] at hWcard
  refine Nat.eq_of_mul_eq_mul_right two_pos ?_
  rw [← hWcard, mul_assoc]

/-- **The area law with the topological correction**: for a connected region `A` with a connected
complement, the entanglement entropy of a loop state is `(n - 1) log 2`, where `n` is the number
of vertices on the boundary. -/
theorem entropy_eq_card_boundary (γ : E → ZMod 2) (A : Finset E)
    (hends : (1 : V → ZMod 2) ᵥ* C.d1 = 0)
    (hker : ∀ g : V → ZMod 2, g ᵥ* C.d1 = 0 → ∀ v w, g v = g w)
    (hA : ∀ g : V → ZMod 2, VanishesOn (g ᵥ* C.d1) Aᶜ →
      ∀ v ∈ C.regionVertices A, ∀ w ∈ C.regionVertices A, g v = g w)
    (hB : ∀ g : V → ZMod 2, VanishesOn (g ᵥ* C.d1) A →
      ∀ v ∈ C.regionVertices Aᶜ, ∀ w ∈ C.regionVertices Aᶜ, g v = g w)
    (hneA : (C.regionVertices A).Nonempty) (hneB : (C.regionVertices Aᶜ).Nonempty) :
    vonNeumannEntropy (reducedState (C.normalizedLoopState γ) A
        (C.star_dotProduct_normalizedLoopState γ))
      = ((#(C.regionVertices A ∩ C.regionVertices Aᶜ) : ℝ) - 1) * Real.log 2 := by
  have h1 := C.natCard_coboundariesIn A hends hker hB hneB
  have h2 := C.natCard_coboundariesIn Aᶜ hends hker (by rwa [compl_compl])
    (by rwa [compl_compl])
  rw [compl_compl] at h2
  have h3 : Nat.card C.coboundaries * 2 = 2 ^ Fintype.card V := by
    have h := natCard_ker_mul_natCard_range C.d1.vecMulLinear
    have hk : Nat.card (LinearMap.ker C.d1.vecMulLinear) = 2 := by
      obtain ⟨v₀, -⟩ := hneA
      have hconst : ∀ c : ZMod 2, (fun _ : V => c) ᵥ* C.d1 = 0 := fun c => by
        have h : (fun _ : V => c) = c • (1 : V → ZMod 2) := funext fun _ => (mul_one c).symm
        rw [h, smul_vecMul, hends, smul_zero]
      let f : LinearMap.ker C.d1.vecMulLinear ≃ ZMod 2 :=
        { toFun := fun g => g.1 v₀
          invFun := fun c => ⟨fun _ => c, hconst c⟩
          left_inv := fun g => Subtype.ext (funext fun v => hker g.1 g.2 v₀ v)
          right_inv := fun _ => rfl }
      rw [Nat.card_congr f, Nat.card_zmod]
    rw [hk, Nat.card_eq_fintype_card (α := V → ZMod 2), Fintype.card_fun, ZMod.card] at h
    rw [mul_comm]
    exact h
  have hcover : ∀ v, v ∈ C.regionVertices A ∨ v ∈ C.regionVertices Aᶜ := by
    intro v
    by_contra hc
    rw [not_or, C.mem_regionVertices, C.mem_regionVertices] at hc
    obtain ⟨v₀, hv₀⟩ := hneA
    have h0 : Pi.single v 1 ᵥ* C.d1 = 0 := by
      rw [single_one_vecMul]
      funext e
      by_contra he
      by_cases heA : e ∈ A
      · exact hc.1 ⟨e, heA, he⟩
      · exact hc.2 ⟨e, mem_compl.2 heA, he⟩
    have h1 := hker _ h0 v v₀
    have hne : v₀ ≠ v := fun h => hc.1 (h ▸ (C.mem_regionVertices _ _).1 hv₀)
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
    exact one_ne_zero h1
  have h4 : #(C.regionVertices A) + #(C.regionVertices Aᶜ)
      = Fintype.card V + #(C.regionVertices A ∩ C.regionVertices Aᶜ) := by
    rw [← card_union_add_card_inter]
    congr 1
    rw [← card_univ]
    exact congrArg card (eq_univ_of_forall fun v => mem_union.2 (hcover v))
  have hlog : ∀ (a b c : ℕ), a * 2 ^ b = 2 ^ c → Real.log a = ((c : ℝ) - b) * Real.log 2 := by
    intro a b c h
    have h' : (a : ℝ) * 2 ^ b = 2 ^ c := by exact_mod_cast h
    have ha : (a : ℝ) ≠ 0 := left_ne_zero_of_mul (h'.trans_ne (pow_ne_zero c two_ne_zero))
    have := congrArg Real.log h'
    rw [Real.log_mul ha (pow_ne_zero _ two_ne_zero), Real.log_pow, Real.log_pow] at this
    linear_combination this
  rw [C.vonNeumannEntropy_reducedState_loopState, hlog _ 1 (Fintype.card V) (by rwa [pow_one]),
    hlog _ _ _ h1, hlog _ _ _ h2]
  have h4' := congrArg (Nat.cast (R := ℝ)) h4
  push_cast at h4' ⊢
  linear_combination Real.log 2 * h4'

/-! ### Independence of the ground state -/

omit [DecidableEq V] in
/-- On a set without logical operators all normalized ground states have the same reduced
state, hence the same entanglement entropy. -/
theorem reducedMatrix_eq_of_noLogical {F : Type*} [Fintype F]
    (C : Complex2 V E F) {A : Finset E} (hA : C.NoLogical A) {φ ψ : (E → ZMod 2) → ℂ}
    (hφ : C.HasSyndrome φ 0 0) (hψ : C.HasSyndrome ψ 0 0) (hφ1 : star φ ⬝ᵥ φ = 1)
    (hψ1 : star ψ ⬝ᵥ ψ = 1) : reducedMatrix φ A = reducedMatrix ψ A := by
  classical
  refine ext_iff_trace_mul_right.2 fun m => ?_
  obtain ⟨c, hc⟩ := C.inner_mulVec_of_noLogical hA (isSupportedOn_onSites m)
  rw [← inner_onSites_eq_trace, ← inner_onSites_eq_trace, hc φ φ hφ hφ, hc ψ ψ hψ hψ, hφ1,
    hψ1]

end Complex2

end PhysicsMath.CondensedMatter.ToricCode
