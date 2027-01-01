module

public import PhysicsMath.QuantumMechanics.QuantumCircuits.EntanglementGrowth
public import PhysicsMath.QuantumMechanics.QuantumCircuits.LightConeCorrelations

/-!
# Exact approach to equilibrium in dual-unitary circuits

A chain in a pure state in which neighbours form maximally entangled pairs evolves under a
brickwork circuit of dual-unitary gates. The first layer in time is staggered with respect to the
pairs. Then, at time `t`, **every interval of at most `2t` sites** (away from the ends of the chain)
**is exactly in the state of maximal entropy** `1/d^ℓ`, the state of infinite temperature: a closed
system in a pure state reaches equilibrium locally and exactly. Before that time the entanglement
grows at the largest rate that a circuit of this geometry allows: for the left part of `m` sites
`S = min (m, t + 1) · log d` (`EntanglementGrowth` bounds the growth by `2 log d` for every second
layer).

The initial state and the gates are inputs that describe the system; no new physical assumption is
used.

## Main definitions
- `IsBellPair z w ψ`: the sites `z` and `w` form a maximally entangled pair in `ψ`
- `IsBellPaired r χ`: the pairs `(z, z + 1)` with `z ≡ r (mod 2)` are such pairs
- `bellChain r q₀`: such a state, with the unpaired sites in the basis state `q₀`

## Main results
- `isBellPaired_bellChain`: the states of `IsBellPaired` exist
- `reducedMatrix_interval_eq`, `entanglementEntropy_interval_eq`: **an interval of `ℓ ≤ 2t` sites
  has the reduced state `1/d^ℓ` and the entropy `ℓ log d`**
- `entanglementEntropy_leftPart_eq`: `S = min (m, t + 1) log d` for the left part of the chain

The sites are `0, …, N - 1`; the layer `t - 1` of the circuit is the first in time and has the
parity `π + t - 1`, the pairs have the parity `π + t`.

## Not covered
Rényi entropies of other initial states (the solvable states of Piroli et al.), intervals that
touch an end of the chain, and the growth of the entropy of an interval before `t = ℓ/2`.

## References
- L. Piroli, B. Bertini, J. I. Cirac, T. Prosen, *Exact dynamics in dual-unitary quantum
  circuits*, Phys. Rev. B **101**, 094304 (2020)
- B. Bertini, P. Kos, T. Prosen, *Entanglement spreading in a minimal model of maximal many-body
  quantum chaos*, Phys. Rev. X **9**, 021033 (2019)
-/

@[expose] public section

open Matrix Finset Real
open scoped Kronecker

namespace PhysicsMath.QuantumMechanics.QuantumCircuits

open Foundations ManyBody Mathematics

variable {Λ α : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype α] [DecidableEq α]

/-! ### Maximally entangled pairs -/

/-- In the vector `ψ` the sites `z` and `w` form a **maximally entangled pair** `∑_q |q q⟩`, not
entangled with the other sites: an operator on `z` acts like its transpose on `w`. -/
def IsBellPair (z w : Λ) (ψ : (Λ → α) → ℂ) : Prop :=
  ∀ i j : α, onSite (Q := fun _ : Λ => α) z (single i j 1) *ᵥ ψ
    = onSite (Q := fun _ : Λ => α) w (single j i 1) *ᵥ ψ

theorem IsBellPair.symm {z w : Λ} {ψ : (Λ → α) → ℂ} (h : IsBellPair z w ψ) :
    IsBellPair w z ψ := fun i j => (h j i).symm

omit [DecidableEq α] in
private theorem dotProduct_mulVec_conjTranspose (A B : SiteOp Λ α) (ψ φ : (Λ → α) → ℂ) :
    star (A *ᵥ ψ) ⬝ᵥ (B *ᵥ φ) = star ψ ⬝ᵥ ((Aᴴ * B) *ᵥ φ) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

private theorem conjTranspose_onSite_single (z : Λ) (i j : α) :
    (onSite (Q := fun _ : Λ => α) z (single i j 1))ᴴ
      = onSite (Q := fun _ : Λ => α) z (single j i 1) := by
  rw [← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose, conjTranspose_single, star_one]

/-- **A partner outside the support**: if `z` and `w` form a maximally entangled pair and `O` does
not act on `w`, then the mean value of `O` is that of its partial trace over `z`, divided by
`d`. -/
theorem dotProduct_siteTrace_of_bellPair {z w : Λ} (hzw : z ≠ w) {ψ : (Λ → α) → ℂ}
    (hψ : IsBellPair z w ψ) {O : SiteOp Λ α}
    (hO : ∀ m : Matrix α α ℂ, Commute (onSite (Q := fun _ : Λ => α) w m) O) :
    star ψ ⬝ᵥ (siteTrace z O *ᵥ ψ) = Fintype.card α * (star ψ ⬝ᵥ (O *ᵥ ψ)) := by
  set E : α → α → SiteOp Λ α := fun i j => onSite (Q := fun _ : Λ => α) z (single i j 1) with hE
  set F : α → α → SiteOp Λ α := fun i j => onSite (Q := fun _ : Λ => α) w (single i j 1) with hF
  have hFE : ∀ a b i j, Commute (F a b) (E i j) := fun a b i j =>
    commute_onSite_of_ne hzw.symm _ _
  have hFB : ∀ a b i j, Commute (F a b) (siteBlock z O i j) := fun a b i j =>
    Commute.sum_right _ _ _ fun k _ => ((hFE a b k i).mul_right (hO _)).mul_right (hFE a b j k)
  have hEB : ∀ a b i j, Commute (E a b) (siteBlock z O i j) := fun a b i j =>
    commute_siteBlock z O i j _
  have key : ∀ i j k, star ψ ⬝ᵥ ((E i j * siteBlock z O i j) *ᵥ ψ)
      = if j = i then star ψ ⬝ᵥ ((E k k * siteBlock z O i j) *ᵥ ψ) else 0 := by
    intro i j k
    set B := siteBlock z O i j with hB
    have h1 : E i j = E i k * E k j := by
      rw [hE]
      simp only [onSite_single_mul, ite_true]
    have h2 : star ψ ⬝ᵥ ((E i j * B) *ᵥ ψ) = star (F i k *ᵥ ψ) ⬝ᵥ ((E k j * B) *ᵥ ψ) := by
      rw [show F i k *ᵥ ψ = E k i *ᵥ ψ from (hψ k i).symm, dotProduct_mulVec_conjTranspose,
        hE, conjTranspose_onSite_single, ← Matrix.mul_assoc]
      exact congrArg (fun X => star ψ ⬝ᵥ ((X * B) *ᵥ ψ)) h1
    have h3 : Commute (F k i) (E k j * B) := (hFE k i k j).mul_right (hFB k i i j)
    have hF' : ∀ a b, onSite (Q := fun _ : Λ => α) w (single a b 1) = F a b := fun _ _ => rfl
    have h4 : star ψ ⬝ᵥ ((E i j * B) *ᵥ ψ) = star ψ ⬝ᵥ ((E k j * E i k * B) *ᵥ ψ) := by
      have hFs : (F i k)ᴴ = F k i := by rw [← hF', conjTranspose_onSite_single, hF']
      rw [h2, dotProduct_mulVec_conjTranspose, hFs, h3.eq,
        ← mulVec_mulVec, show F k i *ᵥ ψ = E i k *ᵥ ψ from (hψ i k).symm, mulVec_mulVec,
        Matrix.mul_assoc (E k j), ← (hEB i k i j).eq, ← Matrix.mul_assoc]
    rw [h4, hE]
    simp only [onSite_single_mul]
    split_ifs with h
    · rfl
    · rw [Matrix.zero_mul, zero_mulVec, dotProduct_zero]
  have hsum : ∀ (f : α → SiteOp Λ α), star ψ ⬝ᵥ ((∑ i, f i) *ᵥ ψ)
      = ∑ i, star ψ ⬝ᵥ (f i *ᵥ ψ) := fun f => by rw [sum_mulVec, dotProduct_sum]
  have hk : ∀ k, star ψ ⬝ᵥ (O *ᵥ ψ) = ∑ i, star ψ ⬝ᵥ ((E k k * siteBlock z O i i) *ᵥ ψ) := by
    intro k
    conv_lhs => rw [← sum_onSite_mul_siteBlock z O]
    rw [hsum]
    refine sum_congr rfl fun i _ => ?_
    rw [hsum]
    change ∑ j, star ψ ⬝ᵥ ((E i j * siteBlock z O i j) *ᵥ ψ) = _
    simp only [key i _ k]
    rw [sum_ite_eq' univ i, ite_eq_left (mem_univ _)]
  have htot : ∑ k, E k k = 1 := sum_onSite_single z
  calc star ψ ⬝ᵥ (siteTrace z O *ᵥ ψ)
      = ∑ i, star ψ ⬝ᵥ (siteBlock z O i i *ᵥ ψ) := by rw [siteTrace_eq_sum_siteBlock, hsum]
    _ = ∑ i, ∑ k, star ψ ⬝ᵥ ((E k k * siteBlock z O i i) *ᵥ ψ) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← hsum, ← sum_mul, htot, one_mul]
    _ = ∑ k : α, star ψ ⬝ᵥ (O *ᵥ ψ) := by
        rw [sum_comm]
        exact sum_congr rfl fun k _ => (hk k).symm
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- If the partial trace over one site of a pair vanishes and `O` does not act on the other, the
mean value of `O` vanishes. -/
theorem dotProduct_eq_zero_of_bellPair [Nonempty α] {z w : Λ} (hzw : z ≠ w) {ψ : (Λ → α) → ℂ}
    (hψ : IsBellPair z w ψ) {O : SiteOp Λ α}
    (hO : ∀ m : Matrix α α ℂ, Commute (onSite (Q := fun _ : Λ => α) w m) O)
    (h0 : siteTrace z O = 0) : star ψ ⬝ᵥ (O *ᵥ ψ) = 0 := by
  have h := dotProduct_siteTrace_of_bellPair hzw hψ hO
  rw [h0, zero_mulVec, dotProduct_zero, eq_comm, mul_eq_zero] at h
  exact h.resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-! ### Operators on intervals -/

/-- The matrix elements of the partial trace over one site. -/
theorem siteTrace_apply (x : Λ) (O : SiteOp Λ α) (σ τ : Λ → α) :
    siteTrace x O σ τ
      = if σ x = τ x then ∑ q, O (Function.update σ x q) (Function.update τ x q) else 0 := by
  have hl : ∀ (a : Matrix α α ℂ) (M : SiteOp Λ α) (s t : Λ → α),
      (onSite (Q := fun _ : Λ => α) x a * M) s t
        = ∑ q, a (s x) q * M (Function.update s x q) t := fun a M s t =>
    onSite_mulVec_apply (Q := fun _ : Λ => α) x a (fun s => M s t) s
  have ht : ∀ a : Matrix α α ℂ, (onSite (Q := fun _ : Λ => α) x a)ᵀ
      = onSite (Q := fun _ : Λ => α) x aᵀ := fun a => by
    ext s t
    simp only [transpose_apply, onSite_apply, eq_comm]
  have hr : ∀ (a : Matrix α α ℂ) (M : SiteOp Λ α) (s t : Λ → α),
      (M * onSite (Q := fun _ : Λ => α) x a) s t
        = ∑ q, M s (Function.update t x q) * a q (t x) := fun a M s t => by
    have h : (M * onSite (Q := fun _ : Λ => α) x a) s t
        = (onSite (Q := fun _ : Λ => α) x aᵀ * Mᵀ) t s := by
      rw [← ht, ← transpose_mul, transpose_apply]
    rw [h, hl]
    exact sum_congr rfl fun q _ => by rw [transpose_apply, transpose_apply, mul_comm]
  have h : ∀ i j, (onSite (Q := fun _ : Λ => α) x (single i j 1) * O
        * onSite (Q := fun _ : Λ => α) x (single j i 1)) σ τ
      = if i = σ x then (if i = τ x then O (Function.update σ x j) (Function.update τ x j) else 0)
        else 0 := by
    intro i j
    rw [hr, sum_eq_single j]
    · rw [hl, sum_eq_single j]
      · simp only [single_apply, ite_and, ite_true]
        split_ifs <;> simp
      · intro q _ hq
        rw [single_apply_of_col_ne _ _ (Ne.symm hq), zero_mul]
      · simp
    · intro q _ hq
      rw [single_apply_of_row_ne (Ne.symm hq), mul_zero]
    · simp
  simp only [siteTrace, Matrix.sum_apply, h, sum_ite_irrel, sum_const_zero, sum_ite_eq',
    mem_univ, ite_true]

/-- The partial trace over `x` of an operator on `X` is an operator on `X` without `x`. -/
theorem isSupportedOn_siteTrace {x : Λ} {X : Finset Λ} {O : SiteOp Λ α} (hx : x ∈ X)
    (hO : IsSupportedOn X O) : IsSupportedOn (X.erase x) (siteTrace x O) := by
  obtain ⟨a, rfl⟩ := hO
  set glue : Inside (fun _ : Λ => α) (X.erase x) → α → Inside (fun _ : Λ => α) X :=
    fun i q z => if h : z.1 = x then q else i ⟨z.1, mem_erase.2 ⟨h, z.2⟩⟩ with hglue
  refine ⟨Matrix.of fun i j => ∑ q, a (glue i q) (glue j q), ?_⟩
  ext σ τ
  have hres : ∀ (s : Λ → α) q, (fun z : {z // z ∈ X} => Function.update s x q z)
      = glue (fun z => s z) q := by
    intro s q
    funext ⟨z, hz⟩
    by_cases h : z = x
    · subst h
      simp [hglue]
    · simp [hglue, h]
  have hout : ∀ q, (∀ z ∉ X, Function.update σ x q z = Function.update τ x q z)
      ↔ ∀ z ∉ X, σ z = τ z := fun q => forall₂_congr fun z hz => by
    have h : z ≠ x := fun e => hz (e ▸ hx)
    rw [Function.update_of_ne h, Function.update_of_ne h]
  have herase : (∀ z ∉ X.erase x, σ z = τ z) ↔ σ x = τ x ∧ ∀ z ∉ X, σ z = τ z := by
    constructor
    · intro h
      exact ⟨h x (notMem_erase _ _), fun z hz => h z fun hc => hz (mem_of_mem_erase hc)⟩
    · intro h z hz
      by_cases hzx : z = x
      · rw [hzx]
        exact h.1
      · exact h.2 z fun hc => hz (mem_erase.2 ⟨hzx, hc⟩)
  rw [siteTrace_apply, onSites_apply]
  simp only [onSites_apply, hres, hout, herase, ite_and, of_apply, sum_ite_irrel,
    sum_const_zero]

/-- The trace of `a ⊗ 1`. -/
theorem trace_onSites (X : Finset Λ)
    (a : Matrix (Inside (fun _ : Λ => α) X) (Inside (fun _ : Λ => α) X) ℂ) :
    (onSites (Q := fun _ : Λ => α) X a).trace
      = a.trace * Fintype.card (Outside (fun _ : Λ => α) X) := by
  have h : (onSites (Q := fun _ : Λ => α) X a).trace
      = (a ⊗ₖ (1 : Matrix (Outside (fun _ : Λ => α) X) (Outside (fun _ : Λ => α) X) ℂ)).trace :=
    Equiv.sum_comp (splitConfig X)
      fun i => (a ⊗ₖ (1 : Matrix (Outside (fun _ : Λ => α) X) (Outside (fun _ : Λ => α) X) ℂ)) i i
  rw [h, trace_kronecker, trace_one]

/-- A traceless operator that acts on no site vanishes. -/
private theorem eq_zero_of_isSupportedOn_empty [Nonempty α] {O : SiteOp Λ α}
    (hO : IsSupportedOn ∅ O) (htr : O.trace = 0) : O = 0 := by
  obtain ⟨a, rfl⟩ := hO
  have : Unique (Inside (fun _ : Λ => α) ∅) :=
    ⟨⟨fun z => absurd z.2 (notMem_empty _)⟩, fun f => funext fun z => absurd z.2 (notMem_empty _)⟩
  rw [trace_onSites, mul_eq_zero] at htr
  have h0 := htr.resolve_right (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have ha : a = 0 := by
    ext i j
    rw [Subsingleton.elim i default, Subsingleton.elim j default]
    simpa [Matrix.trace] using h0
  rw [ha, map_zero]

/-! ### The chain -/

variable {N : ℕ}

/-- **The initial state**: the neighbours `(z, z + 1)` with `z ≡ r (mod 2)` form maximally
entangled pairs, and there is no entanglement across a cut between two pairs. -/
structure IsBellPaired (r : ℕ) (χ : State (EuclideanSpace ℂ (Config fun _ : Fin N => α))) :
    Prop where
  /-- Neighbours form maximally entangled pairs. -/
  pair : ∀ z w : Fin N, z.val % 2 = r % 2 → w.val = z.val + 1 → IsBellPair z w ⇑χ.vec
  /-- A cut that splits no pair carries no entanglement. -/
  unentangled : ∀ m, m % 2 = r % 2 → entanglementEntropy χ (leftPart N m) = 0

variable (G : BrickGates α)

/-- The gates of the later layers. -/
def BrickGates.tail : BrickGates α := ⟨fun k => G.U (k + 1), fun k => G.U_mem (k + 1)⟩

private theorem brickwork_succ_eq_cons (p t : ℕ) :
    (brickwork G p (t + 1) : List (Gate (Fin N) α))
      = brickLayer G 0 p ++ brickwork G.tail (p + 1) t := by
  rw [brickwork, brickwork, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  have h : ∀ k, (brickLayer G (k + 1) (p + (k + 1)) : List (Gate (Fin N) α))
      = brickLayer G.tail k (p + 1 + k) := fun k => by
    have e : p + (k + 1) = p + 1 + k := by omega
    rw [e]
    rfl
  simp only [Nat.succ_eq_add_one, h, Nat.add_zero]

/-- The sites `u, …, v - 1`. -/
def interval (N u v : ℕ) : Finset (Fin N) := {y | u ≤ y.val ∧ y.val < v}

@[simp] theorem mem_interval {u v : ℕ} {y : Fin N} :
    y ∈ interval N u v ↔ u ≤ y.val ∧ y.val < v := by
  simp [interval]

variable {G} [Nonempty α] (hG : ∀ k x, IsDualUnitary (G.U k x))
variable {χ : State (EuclideanSpace ℂ (Config fun _ : Fin N => α))}

include hG in
/-- An operator that ends on the right at `x`, the first leg of its first gate, with `tr_x O = 0`
has no mean value. -/
private theorem mean_eq_zero_right {r p t : ℕ} (hχ : IsBellPaired r χ) (hr : r % 2 = (p + t) % 2)
    (x : Fin N) (hx : x.val % 2 = p % 2) (ht : x.val + t + 1 < N) {Y : Finset (Fin N)}
    (hY : ∀ y ∈ Y, y.val ≤ x.val) {O : SiteOp (Fin N) α} (hO : IsSupportedOn Y O)
    (h0 : siteTrace x O = 0) :
    star ⇑χ.vec ⬝ᵥ (heisenberg (brickwork G p t) O *ᵥ ⇑χ.vec) = 0 := by
  have hray := isLightRay_right G p t x hx (by omega : x.val + t < N)
  have hO0 : IsSupportedOn ({y : Fin N | y.val ≤ x.val + 0} : Finset (Fin N)) O :=
    hO.mono fun y hy => mem_filter.2 ⟨mem_univ _, by simpa using hY y hy⟩
  have h1 := siteTrace_lightRay hray (fun k _ => hG _ _) hO0
  have e0 : (⟨min (x.val + 0) (N - 1), by omega⟩ : Fin N) = x :=
    Fin.ext (show min (x.val + 0) (N - 1) = x.val by omega)
  set z : Fin N := ⟨x.val + t, by omega⟩ with hz
  set w : Fin N := ⟨x.val + t + 1, ht⟩ with hw
  have et : (⟨min (x.val + t) (N - 1), by omega⟩ : Fin N) = z :=
    Fin.ext (show min (x.val + t) (N - 1) = x.val + t by omega)
  rw [e0, et, h0, ← zero_smul ℂ (1 : SiteOp (Fin N) α), heisenberg_smul_one, zero_smul] at h1
  have hsupp := hray.isSupportedOn hO0
  refine dotProduct_eq_zero_of_bellPair (z := z) (w := w) (by simp [hz, hw, Fin.ext_iff])
    (hχ.pair z w (show (x.val + t) % 2 = r % 2 by omega) rfl)
    (commute_onSite_of_notMem hsupp ?_) h1
  simp [hw]

include hG in
/-- The mirror image: an operator that ends on the left at `x`, the second leg of its first gate,
with `tr_x O = 0` has no mean value. -/
private theorem mean_eq_zero_left {r p t : ℕ} (hχ : IsBellPaired r χ) (hr : r % 2 = (p + t) % 2)
    (x : Fin N) (hx : x.val % 2 = (p + 1) % 2) (ht : t + 1 ≤ x.val) {Y : Finset (Fin N)}
    (hY : ∀ y ∈ Y, x.val ≤ y.val) {O : SiteOp (Fin N) α} (hO : IsSupportedOn Y O)
    (h0 : siteTrace x O = 0) :
    star ⇑χ.vec ⬝ᵥ (heisenberg (brickwork G p t) O *ᵥ ⇑χ.vec) = 0 := by
  have hray := isLightRay_left G p t x hx (by omega : t ≤ x.val)
  have hO0 : IsSupportedOn ({y : Fin N | x.val - 0 ≤ y.val} : Finset (Fin N)) O :=
    hO.mono fun y hy => mem_filter.2 ⟨mem_univ _, by simpa using hY y hy⟩
  have h1 := siteTrace_lightRay hray (fun k _ => isDualUnitary_swapLegs (hG _ _)) hO0
  have e0 : (⟨x.val - 0, by omega⟩ : Fin N) = x := Fin.ext (Nat.sub_zero _)
  set z : Fin N := ⟨x.val - t, by omega⟩ with hz
  set w : Fin N := ⟨x.val - t - 1, by omega⟩ with hw
  rw [e0, h0, ← zero_smul ℂ (1 : SiteOp (Fin N) α), heisenberg_smul_one, zero_smul] at h1
  have hsupp := hray.isSupportedOn hO0
  refine dotProduct_eq_zero_of_bellPair (z := z) (w := w)
    (by simp only [hz, hw, ne_eq, Fin.ext_iff]; omega)
    (hχ.pair w z (show (x.val - t - 1) % 2 = r % 2 by omega)
      (show x.val - t = x.val - t - 1 + 1 by omega)).symm
    (commute_onSite_of_notMem hsupp ?_) h1
  simp only [mem_filter, mem_univ, true_and, hw]
  omega

/-- Splitting off the part of `O` that is traceless on the site `x`: to show that `⟨O⟩ = 0` for
all traceless `O` on `X` it suffices to treat those with `tr_x O = 0`, if the claim holds for
`X` without `x`. -/
private theorem forall_mean_eq_zero_of_erase {f : SiteOp (Fin N) α →ₗ[ℂ] ℂ} {X : Finset (Fin N)}
    {x : Fin N} (hx : x ∈ X)
    (h1 : ∀ O : SiteOp (Fin N) α, IsSupportedOn X O → siteTrace x O = 0 → f O = 0)
    (h2 : ∀ O : SiteOp (Fin N) α, IsSupportedOn (X.erase x) O → O.trace = 0 → f O = 0)
    (O : SiteOp (Fin N) α) (hO : IsSupportedOn X O) (htr : O.trace = 0) : f O = 0 := by
  set c : ℂ := (Fintype.card α : ℂ)⁻¹ with hc
  have hd : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set P := c • siteTrace x O with hP
  have hPs : IsSupportedOn (X.erase x) P := (isSupportedOn_siteTrace hx hO).smul c
  have hPtr : P.trace = 0 := by
    rw [hP, trace_smul, trace_siteTrace, htr, mul_zero, smul_zero]
  have hPx : siteTrace x P = siteTrace x O := by
    rw [siteTrace_of_commute (commute_onSite_of_notMem hPs (notMem_erase _ _)), hP, smul_smul,
      hc, mul_inv_cancel₀ hd, one_smul]
  have hsub : siteTrace x (O - P) = 0 := by
    have h : siteTrace x (O - P) = siteTrace x O - siteTrace x P := by
      have e : O - P = O + (-1 : ℂ) • P := by module
      have hadd : ∀ A B : SiteOp (Fin N) α,
          siteTrace x (A + B) = siteTrace x A + siteTrace x B := fun A B => by
        simp only [siteTrace, mul_add, add_mul, sum_add_distrib]
      rw [e, hadd, siteTrace_smul]
      module
    rw [h, hPx, sub_self]
  have hOP : IsSupportedOn X (O - P) := by
    have e : O - P = O + (-1 : ℂ) • P := by module
    rw [e]
    exact hO.add ((hPs.mono (erase_subset _ _)).smul _)
  have h3 := h1 (O - P) hOP hsub
  rw [map_sub, h2 P hPs hPtr, sub_zero] at h3
  exact h3

include hG in
/-- **Every traceless operator of an interval of at most `2t` sites has the mean value zero** at
time `t`. -/
theorem dotProduct_heisenberg_interval_eq_zero {r p t u v : ℕ} (hχ : IsBellPaired r χ)
    (hr : r % 2 = (p + t) % 2) (hl : v ≤ u + 2 * t) (hu : t + 1 ≤ u) (hv : v + t < N)
    {O : SiteOp (Fin N) α} (hO : IsSupportedOn (interval N u v) O) (htr : O.trace = 0) :
    star ⇑χ.vec ⬝ᵥ (heisenberg (brickwork G p t) O *ᵥ ⇑χ.vec) = 0 := by
  induction t generalizing G p u v O with
  | zero =>
    have h : interval N u v = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      rw [mem_interval] at hy
      omega
    rw [h] at hO
    rw [eq_zero_of_isSupportedOn_empty hO htr, brickwork_zero, heisenberg_nil, zero_mulVec,
      dotProduct_zero]
  | succ t ih =>
    induction hn : v - u using Nat.strong_induction_on generalizing u v O with
    | _ n ihn =>
      rcases le_or_gt v u with huv | huv
      · have h : interval N u v = ∅ := by
          refine eq_empty_of_forall_notMem fun y hy => ?_
          rw [mem_interval] at hy
          omega
        rw [h] at hO
        rw [eq_zero_of_isSupportedOn_empty hO htr, ← zero_smul ℂ (1 : SiteOp (Fin N) α),
          heisenberg_smul_one, zero_smul, zero_mulVec, dotProduct_zero]
      have hx : v - 1 < N := by omega
      have hy : u < N := by omega
      set x : Fin N := ⟨v - 1, hx⟩ with hxdef
      set y : Fin N := ⟨u, hy⟩ with hydef
      have hxI : x ∈ interval N u v := by
        rw [mem_interval]
        exact ⟨show u ≤ v - 1 by omega, show v - 1 < v by omega⟩
      have hyI : y ∈ interval N u v := by
        rw [mem_interval]
        exact ⟨le_rfl, huv⟩
      have ex : (interval N u v).erase x = interval N u (v - 1) := by
        ext z
        simp only [mem_erase, mem_interval, hxdef, ne_eq, Fin.ext_iff]
        omega
      have ey : (interval N u v).erase y = interval N (u + 1) v := by
        ext z
        simp only [mem_erase, mem_interval, hydef, ne_eq, Fin.ext_iff]
        omega
      -- the mean value as a linear functional
      let f : (ρ : ℕ) → (H : BrickGates α) → (s : ℕ) → SiteOp (Fin N) α →ₗ[ℂ] ℂ :=
        fun ρ H s =>
          { toFun := fun A => star ⇑χ.vec ⬝ᵥ (heisenberg (brickwork H ρ s) A *ᵥ ⇑χ.vec)
            map_add' := fun A B => by
              simp only [heisenberg_eq, mul_add, add_mul, add_mulVec, dotProduct_add]
            map_smul' := fun c A => by
              simp only [heisenberg_eq, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec,
                dotProduct_smul, RingHom.id_apply] }
      by_cases h1 : (v - 1) % 2 = p % 2
      · refine forall_mean_eq_zero_of_erase (f := f p G (t + 1)) hxI (fun A hA h0 => ?_)
          (fun A hA hA0 => ?_) O hO htr
        · exact mean_eq_zero_right hG hχ hr x h1 (show v - 1 + (t + 1) + 1 < N by omega)
            (fun z hz => by
              rw [mem_interval] at hz
              exact show z.val ≤ v - 1 by omega) hA h0
        · rw [ex] at hA
          exact ihn (v - 1 - u) (by omega) (by omega) hu (by omega) hA hA0 rfl
      by_cases h2 : u % 2 = (p + 1) % 2
      · refine forall_mean_eq_zero_of_erase (f := f p G (t + 1)) hyI (fun A hA h0 => ?_)
          (fun A hA hA0 => ?_) O hO htr
        · exact mean_eq_zero_left hG hχ hr y h2 hu
            (fun z hz => by
              rw [mem_interval] at hz
              exact hz.1) hA h0
        · rw [ey] at hA
          exact ihn (v - (u + 1)) (by omega) (by omega) (by omega) hv hA hA0 rfl
      -- the interval fits the first layer: apply it, and peel both ends
      have hlayer : IsSupportedOn (interval N u v) (heisenberg (brickLayer G 0 p) O) := by
        refine isSupportedOn_heisenberg_layer (isLayer_brickLayer G _ _) hO subset_rfl
          fun g hg hd z hz => ?_
        obtain ⟨w, hw, hwπ, rfl⟩ := (mem_brickLayer G).1 hg
        obtain ⟨z', hz', h⟩ := Finset.not_disjoint_iff.1 hd
        rw [mem_sites_gate] at hz hz'
        rw [mem_interval] at h ⊢
        omega
      have hsplit : heisenberg (brickwork G p (t + 1)) O
          = heisenberg (brickwork G.tail (p + 1) t) (heisenberg (brickLayer G 0 p) O) := by
        rw [brickwork_succ_eq_cons, heisenberg_append]
      rw [hsplit]
      have htr' : (heisenberg (brickLayer G 0 p) O).trace = 0 := by rw [trace_heisenberg, htr]
      have hG' : ∀ k x, IsDualUnitary (G.tail.U k x) := fun k x => hG _ _
      have hr' : r % 2 = (p + 1 + t) % 2 := by omega
      have ex' : (interval N u (v - 1)).erase y = interval N (u + 1) (v - 1) := by
        ext z
        simp only [mem_erase, mem_interval, hydef, ne_eq, Fin.ext_iff]
        omega
      refine forall_mean_eq_zero_of_erase (f := f (p + 1) G.tail t) hxI (fun A hA h0 => ?_)
        (fun A hA hA0 => ?_) _ hlayer htr'
      · exact mean_eq_zero_right hG' hχ hr' x (show (v - 1) % 2 = (p + 1) % 2 by omega)
          (show v - 1 + t + 1 < N by omega)
          (fun z hz => by
            rw [mem_interval] at hz
            exact show z.val ≤ v - 1 by omega) hA h0
      · rw [ex] at hA
        have hyI' : y ∈ interval N u (v - 1) := by
          rw [mem_interval]
          exact ⟨le_rfl, show u < v - 1 by omega⟩
        refine forall_mean_eq_zero_of_erase (f := f (p + 1) G.tail t) hyI' (fun B hB h0 => ?_)
          (fun B hB hB0 => ?_) A hA hA0
        · exact mean_eq_zero_left hG' hχ hr' y (show u % 2 = (p + 1 + 1) % 2 by omega)
            (show t + 1 ≤ u by omega)
            (fun z hz => by
              rw [mem_interval] at hz
              exact hz.1) hB h0
        · rw [ex'] at hB
          exact ih (G := G.tail) hG' hr' (by omega) (by omega) (by omega) hB hB0

include hG in
private theorem interval_forall {r p t u v : ℕ} (hχ : IsBellPaired r χ)
    (hr : r % 2 = (p + t) % 2) (hl : v ≤ u + 2 * t) (hu : t + 1 ≤ u) (hv : v + t < N)
    (m : Matrix (Inside (fun _ : Fin N => α) (interval N u v))
      (Inside (fun _ : Fin N => α) (interval N u v)) ℂ) (hm : m.trace = 0) :
    star ⇑(applyCircuit (brickwork G p t) χ).vec
      ⬝ᵥ (onSites (Q := fun _ : Fin N => α) (interval N u v) m
        *ᵥ ⇑(applyCircuit (brickwork G p t) χ).vec) = 0 := by
  rw [dotProduct_applyCircuit]
  exact dotProduct_heisenberg_interval_eq_zero hG hχ hr hl hu hv (isSupportedOn_onSites m)
    (by rw [trace_onSites, hm, zero_mul])

include hG in
/-- **Local equilibrium, exactly**: at time `t` the reduced state of an interval of at most `2t`
sites is `1/d^ℓ`. -/
theorem reducedMatrix_interval_eq {r p t u v : ℕ} (hχ : IsBellPaired r χ)
    (hr : r % 2 = (p + t) % 2) (hl : v ≤ u + 2 * t) (hu : t + 1 ≤ u) (hv : v + t < N) :
    reducedMatrix (Q := fun _ : Fin N => α) ⇑(applyCircuit (brickwork G p t) χ).vec
        (interval N u v)
      = (Fintype.card (Inside (fun _ : Fin N => α) (interval N u v)) : ℂ)⁻¹ • 1 :=
  reducedMatrix_eq_of_forall _ _ fun m hm => interval_forall hG hχ hr hl hu hv m hm

include hG in
/-- The entropy of such an interval is the largest possible one, `ℓ log d`. -/
theorem entanglementEntropy_interval_eq {r p t u v : ℕ} (hχ : IsBellPaired r χ)
    (hr : r % 2 = (p + t) % 2) (hl : v ≤ u + 2 * t) (hu : t + 1 ≤ u) (hv : v + t < N) :
    entanglementEntropy (applyCircuit (brickwork G p t) χ) (interval N u v)
      = (interval N u v).card * log (Fintype.card α) :=
  entanglementEntropy_eq_of_forall _ _ fun m hm => interval_forall hG hχ hr hl hu hv m hm

/-! ### The growth of the entropy of the left part -/

omit [Nonempty α] in
private theorem entanglementEntropy_leftPart_zero
    (ψ : State (EuclideanSpace ℂ (Config fun _ : Fin N => α))) [Nonempty α] :
    entanglementEntropy ψ (leftPart N 0) = 0 := by
  have h : leftPart N 0 = ∅ := by
    ext y
    simp
  rw [h, entanglementEntropy_eq_of_forall ψ ∅ fun m hm => ?_, card_empty, Nat.cast_zero, zero_mul]
  have h0 : onSites (Q := fun _ : Fin N => α) ∅ m = 0 :=
    eq_zero_of_isSupportedOn_empty (isSupportedOn_onSites m) (by rw [trace_onSites, hm, zero_mul])
  rw [h0, zero_mulVec, dotProduct_zero]

omit [Nonempty α] in
private theorem siteTrace_onSites_insert {x : Fin N} {X : Finset (Fin N)} (hx : x ∉ X)
    (M : Matrix (Inside (fun _ : Fin N => α) X × α) (Inside (fun _ : Fin N => α) X × α) ℂ) :
    siteTrace x (onSites (Q := fun _ : Fin N => α) (insert x X)
        (M.submatrix (siteSplit hx) (siteSplit hx)))
      = onSites X (traceSnd M) := by
  have hM : M = ∑ p, ∑ q, M p q • (single p.1 q.1 (1 : ℂ) ⊗ₖ single p.2 q.2 (1 : ℂ)) := by
    conv_lhs => rw [matrix_eq_sum_single M]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [single_kronecker_single, mul_one, smul_single, smul_eq_mul, mul_one]
  have key : ∀ (a : Matrix (Inside (fun _ : Fin N => α) X) (Inside (fun _ : Fin N => α) X) ℂ)
      (b : Matrix α α ℂ),
      siteTrace x (onSites (Q := fun _ : Fin N => α) (insert x X)
          ((a ⊗ₖ b).submatrix (siteSplit hx) (siteSplit hx)))
        = onSites X (traceSnd (a ⊗ₖ b)) := fun a b => by
    rw [onSites_insert_kronecker, siteTrace_mul_of_commute_left
      (commute_onSite_of_notMem (isSupportedOn_onSites a) hx), siteTrace_onSite,
      traceSnd_kronecker, map_smul, Matrix.mul_smul, Matrix.mul_one]
  set L : Matrix (Inside (fun _ : Fin N => α) X × α) (Inside (fun _ : Fin N => α) X × α) ℂ
      →ₗ[ℂ] SiteOp (Fin N) α :=
    { toFun := fun M => siteTrace x (onSites (Q := fun _ : Fin N => α) (insert x X)
        (M.submatrix (siteSplit hx) (siteSplit hx))) - onSites X (traceSnd M)
      map_add' := fun A B => by
        have h1 : traceSnd (A + B) = traceSnd A + traceSnd B := by
          ext i j
          simp only [traceSnd_apply, Matrix.add_apply, sum_add_distrib]
        have h2 : (A + B).submatrix (siteSplit hx) (siteSplit hx)
            = A.submatrix (siteSplit hx) (siteSplit hx)
              + B.submatrix (siteSplit hx) (siteSplit hx) := rfl
        have h3 : ∀ C D : SiteOp (Fin N) α,
            siteTrace x (C + D) = siteTrace x C + siteTrace x D := fun C D => by
          simp only [siteTrace, mul_add, add_mul, sum_add_distrib]
        rw [h1, h2, map_add, map_add, h3]
        abel
      map_smul' := fun c A => by
        have h1 : traceSnd (c • A) = c • traceSnd A := by
          ext i j
          simp only [traceSnd_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
        have h2 : (c • A).submatrix (siteSplit hx) (siteSplit hx)
            = c • A.submatrix (siteSplit hx) (siteSplit hx) := rfl
        rw [h1, h2, map_smul, map_smul, siteTrace_smul, RingHom.id_apply, smul_sub] }
  have hL : L M = 0 := by
    rw [hM]
    simp only [map_sum, map_smul]
    refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
    rw [show L (single p.1 q.1 (1 : ℂ) ⊗ₖ single p.2 q.2 (1 : ℂ)) = 0 from
      sub_eq_zero.2 (key _ _), smul_zero]
  exact sub_eq_zero.1 hL

/-- **The entropy grows at the largest rate**: for a cut that is crossed by a gate of the last
layer, `S = min (m, t + 1) · log d`. -/
theorem entanglementEntropy_leftPart_eq {r p t m : ℕ} (hG : ∀ k x, IsDualUnitary (G.U k x))
    (hχ : IsBellPaired r χ) (hr : r % 2 = (p + t) % 2) (hm : (m + 1) % 2 = p % 2)
    (hN : m + t < N) :
    entanglementEntropy (applyCircuit (brickwork G p t) χ) (leftPart N m)
      = (min m (t + 1) : ℕ) * log (Fintype.card α) := by
  induction t generalizing G p m with
  | zero =>
    rcases m with - | m
    · rw [entanglementEntropy_leftPart_zero, Nat.zero_min, Nat.cast_zero, zero_mul]
    have hx : m < N := by omega
    set x : Fin N := ⟨m, hx⟩ with hxdef
    have hxX : x ∉ leftPart N m := by simp [hxdef]
    have hins : leftPart N (m + 1) = insert x (leftPart N m) := by
      ext y
      simp only [mem_leftPart, mem_insert, hxdef, Fin.ext_iff]
      omega
    have hmin : min (m + 1) (0 + 1) = 1 := by omega
    rw [brickwork_zero, applyCircuit_nil, hins, hmin, Nat.cast_one, one_mul,
      entanglementEntropy_insert_of_forall χ hxX fun M hM => ?_,
      hχ.unentangled m (by omega), zero_add]
    have h := mean_eq_zero_right hG hχ hr x (show m % 2 = p % 2 by omega)
      (show m + 0 + 1 < N by omega) (Y := leftPart N (m + 1))
      (fun y hy => by
        rw [mem_leftPart] at hy
        exact show y.val ≤ m by omega)
      (O := onSites (insert x (leftPart N m)) (M.submatrix (siteSplit hxX) (siteSplit hxX)))
      (by rw [hins]; exact isSupportedOn_onSites _)
      (by rw [siteTrace_onSites_insert, hM, map_zero])
    exact h
  | succ t ih =>
    rcases m with - | m
    · rw [entanglementEntropy_leftPart_zero, Nat.zero_min, Nat.cast_zero, zero_mul]
    have hx : m < N := by omega
    set x : Fin N := ⟨m, hx⟩ with hxdef
    have hxX : x ∉ leftPart N m := by simp [hxdef]
    have hins : leftPart N (m + 1) = insert x (leftPart N m) := by
      ext y
      simp only [mem_leftPart, mem_insert, hxdef, Fin.ext_iff]
      omega
    have hmin : min (m + 1) (t + 1 + 1) = min m (t + 1) + 1 := by omega
    rw [hins, entanglementEntropy_insert_of_forall _ hxX fun M hM => ?_]
    swap
    · rw [dotProduct_applyCircuit]
      refine mean_eq_zero_right hG hχ hr x (show m % 2 = p % 2 by omega)
        (show m + (t + 1) + 1 < N by omega) (Y := leftPart N (m + 1))
        (fun y hy => by
          rw [mem_leftPart] at hy
          exact show y.val ≤ m by omega) (by rw [hins]; exact isSupportedOn_onSites _)
        (by rw [siteTrace_onSites_insert, hM, map_zero])
    have hlayer : entanglementEntropy (applyCircuit (brickwork G p (t + 1)) χ) (leftPart N m)
        = entanglementEntropy (applyCircuit (brickwork G.tail (p + 1) t) χ) (leftPart N m) := by
      rw [brickwork_succ_eq_cons, applyCircuit_append]
      refine entanglementEntropy_applyCircuit_of_not_crosses _ fun g hg => ?_
      obtain ⟨w, hw, hwπ, rfl⟩ := (mem_brickLayer G).1 hg
      rw [crosses_leftPart_iff]
      omega
    have hind := ih (G := G.tail) (p := p + 1) (m := m) (fun k x => hG _ _) (by omega) (by omega)
      (by omega)
    rw [hlayer, hind, hmin]
    push_cast
    ring

/-! ### The initial state exists -/

omit [Nonempty α]

/-- The configurations of the product of pairs: equal states on the sites of a pair, and `q₀` on
the sites without partner. -/
def IsPairConfig (N r : ℕ) (q₀ : α) (σ : Fin N → α) : Prop :=
  (∀ z w : Fin N, z.val % 2 = r % 2 → w.val = z.val + 1 → σ z = σ w)
    ∧ ∀ z : Fin N, (z.val = 0 ∧ r % 2 = 1) ∨ (z.val % 2 = r % 2 ∧ z.val + 1 = N) → σ z = q₀

instance (N r : ℕ) (q₀ : α) : DecidablePred (IsPairConfig N r q₀) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- The unnormalized vector of the product of pairs. -/
noncomputable def bellVec (N r : ℕ) (q₀ : α) :
    EuclideanSpace ℂ (Config fun _ : Fin N => α) :=
  WithLp.toLp 2 fun σ => if IsPairConfig N r q₀ σ then 1 else 0

omit [Fintype α] in
theorem bellVec_ne_zero (N r : ℕ) (q₀ : α) : bellVec N r q₀ ≠ 0 := by
  intro h
  have h1 := congrArg (fun v => v fun _ => q₀) h
  have hc : IsPairConfig N r q₀ fun _ => q₀ := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  simp [bellVec, hc] at h1

/-- The **product of maximally entangled pairs** `(z, z + 1)`, `z ≡ r (mod 2)`, with the sites
without partner in the state `q₀`. -/
noncomputable def bellChain (N r : ℕ) (q₀ : α) :
    State (EuclideanSpace ℂ (Config fun _ : Fin N => α)) :=
  ⟨(‖bellVec N r q₀‖ : ℂ)⁻¹ • bellVec N r q₀, by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (bellVec_ne_zero N r q₀))]⟩

private theorem bellChain_apply (N r : ℕ) (q₀ : α) (σ : Fin N → α) :
    (bellChain N r q₀).vec σ
      = (‖bellVec N r q₀‖ : ℂ)⁻¹ * if IsPairConfig N r q₀ σ then 1 else 0 := rfl

omit [Fintype α] [DecidableEq α] in
private theorem isPairConfig_update_iff {r : ℕ} {q₀ : α} {z w : Fin N} (hz : z.val % 2 = r % 2)
    (hw : w.val = z.val + 1) (σ : Fin N → α) {i j : α} (hi : σ z = i) (hj : σ w = j) :
    IsPairConfig N r q₀ (Function.update σ z j) ↔ IsPairConfig N r q₀ (Function.update σ w i) := by
  have hzw : z ≠ w := fun h => by
    rw [h] at hw
    omega
  set τ := Function.update σ z j with hτ
  set τ' := Function.update σ w i with hτ'
  have hoff : ∀ y, y ≠ z → y ≠ w → τ y = τ' y := fun y h1 h2 => by
    rw [hτ, hτ', Function.update_of_ne h1, Function.update_of_ne h2]
  have h1 : τ z = j := Function.update_self ..
  have h2 : τ w = j := by rw [hτ, Function.update_of_ne hzw.symm, hj]
  have h3 : τ' z = i := by rw [hτ', Function.update_of_ne hzw, hi]
  have h4 : τ' w = i := Function.update_self ..
  -- the sites of the pair are partners of each other only
  have hpair : ∀ a b : Fin N, a.val % 2 = r % 2 → b.val = a.val + 1 →
      (a = z ∧ b = w) ∨ (a ≠ z ∧ a ≠ w ∧ b ≠ z ∧ b ≠ w) := by
    intro a b ha hb
    simp only [ne_eq, Fin.ext_iff]
    omega
  have hfree : ∀ a : Fin N, (a.val = 0 ∧ r % 2 = 1) ∨ (a.val % 2 = r % 2 ∧ a.val + 1 = N) →
      a ≠ z ∧ a ≠ w := by
    intro a ha
    have := w.isLt
    simp only [ne_eq, Fin.ext_iff]
    omega
  refine and_congr (forall₂_congr fun a b => forall₂_congr fun ha hb => ?_)
    (forall₂_congr fun a ha => ?_)
  · rcases hpair a b ha hb with ⟨rfl, rfl⟩ | ⟨ha1, ha2, hb1, hb2⟩
    · rw [h1, h2, h3, h4]
      exact iff_of_true rfl rfl
    · rw [hoff a ha1 ha2, hoff b hb1 hb2]
  · rw [hoff a (hfree a ha).1 (hfree a ha).2]

private theorem isBellPair_bellChain {r : ℕ} (q₀ : α) {z w : Fin N} (hz : z.val % 2 = r % 2)
    (hw : w.val = z.val + 1) : IsBellPair z w ⇑(bellChain N r q₀).vec := by
  intro i j
  funext σ
  rw [onSite_mulVec_apply, onSite_mulVec_apply]
  simp only [single_apply, ite_and, ite_mul, one_mul, zero_mul, sum_ite_irrel, sum_const_zero,
    sum_ite_eq, mem_univ, ite_true]
  have hzw : z ≠ w := fun h => by
    rw [h] at hw
    omega
  -- the amplitudes vanish unless the sites of the pair agree
  have hL : σ w ≠ j → (bellChain N r q₀).vec (Function.update σ z j) = 0 := fun h => by
    rw [bellChain_apply, ite_eq_right, mul_zero]
    intro hc
    have := hc.1 z w hz hw
    rw [Function.update_self, Function.update_of_ne hzw.symm] at this
    exact h this.symm
  have hR : σ z ≠ i → (bellChain N r q₀).vec (Function.update σ w i) = 0 := fun h => by
    rw [bellChain_apply, ite_eq_right, mul_zero]
    intro hc
    have := hc.1 z w hz hw
    rw [Function.update_self, Function.update_of_ne hzw] at this
    exact h this
  by_cases hi : i = σ z
  · by_cases hj : j = σ w
    · rw [ite_eq_left hi, ite_eq_left hj, bellChain_apply, bellChain_apply]
      simp only [isPairConfig_update_iff hz hw σ hi.symm hj.symm]
    · rw [ite_eq_left hi, ite_eq_right hj, hL (Ne.symm hj)]
  · rw [ite_eq_right hi]
    split_ifs
    · rw [hR (Ne.symm hi)]
    · rfl

private theorem entanglementEntropy_bellChain {r m : ℕ} (q₀ : α) (hm : m % 2 = r % 2) :
    entanglementEntropy (bellChain N r q₀) (leftPart N m) = 0 := by
  set X := leftPart N m with hX
  set glue := fun (a : Inside (fun _ : Fin N => α) X) (p : Outside (fun _ : Fin N => α) X) =>
    (splitConfig (Q := fun _ : Fin N => α) X).symm (a, p) with hglue
  have hin : ∀ a p (y : Fin N) (h : y ∈ X), glue a p y = a ⟨y, h⟩ := fun a p y h => dite_eq_left h
  have hout : ∀ a p (y : Fin N) (h : y ∉ X), glue a p y = p ⟨y, h⟩ := fun a p y h => dite_eq_right h
  set a₀ : Inside (fun _ : Fin N => α) X := fun _ => q₀ with ha₀
  set p₀ : Outside (fun _ : Fin N => α) X := fun _ => q₀ with hp₀
  -- no pair is split by the cut, so the constraints factorize
  have hsplit : ∀ a p, IsPairConfig N r q₀ (glue a p)
      ↔ IsPairConfig N r q₀ (glue a p₀) ∧ IsPairConfig N r q₀ (glue a₀ p) := by
    intro a p
    have hside : ∀ z w : Fin N, z.val % 2 = r % 2 → w.val = z.val + 1 →
        (z ∈ X ∧ w ∈ X) ∨ (z ∉ X ∧ w ∉ X) := by
      intro z w hz hw
      simp only [hX, mem_leftPart]
      omega
    have h1 : ∀ z (h : z ∈ X), glue a p z = glue a p₀ z ∧ glue a₀ p z = q₀ := fun z h =>
      ⟨by rw [hin _ _ _ h, hin _ _ _ h], hin _ _ _ h⟩
    have h2 : ∀ z (h : z ∉ X), glue a p z = glue a₀ p z ∧ glue a p₀ z = q₀ := fun z h =>
      ⟨by rw [hout _ _ _ h, hout _ _ _ h], hout _ _ _ h⟩
    unfold IsPairConfig
    constructor
    · intro h
      refine ⟨⟨fun z w hz hw => ?_, fun z hz => ?_⟩, ⟨fun z w hz hw => ?_, fun z hz => ?_⟩⟩
      · rcases hside z w hz hw with ⟨hzX, hwX⟩ | ⟨hzX, hwX⟩
        · rw [← (h1 z hzX).1, ← (h1 w hwX).1]
          exact h.1 z w hz hw
        · rw [(h2 z hzX).2, (h2 w hwX).2]
      · by_cases hzX : z ∈ X
        · rw [← (h1 z hzX).1]
          exact h.2 z hz
        · exact (h2 z hzX).2
      · rcases hside z w hz hw with ⟨hzX, hwX⟩ | ⟨hzX, hwX⟩
        · rw [(h1 z hzX).2, (h1 w hwX).2]
        · rw [← (h2 z hzX).1, ← (h2 w hwX).1]
          exact h.1 z w hz hw
      · by_cases hzX : z ∈ X
        · exact (h1 z hzX).2
        · rw [← (h2 z hzX).1]
          exact h.2 z hz
    · rintro ⟨ha, hp⟩
      refine ⟨fun z w hz hw => ?_, fun z hz => ?_⟩
      · rcases hside z w hz hw with ⟨hzX, hwX⟩ | ⟨hzX, hwX⟩
        · rw [(h1 z hzX).1, (h1 w hwX).1]
          exact ha.1 z w hz hw
        · rw [(h2 z hzX).1, (h2 w hwX).1]
          exact hp.1 z w hz hw
      · by_cases hzX : z ∈ X
        · rw [(h1 z hzX).1]
          exact ha.2 z hz
        · rw [(h2 z hzX).1]
          exact hp.2 z hz
  refine entanglementEntropy_eq_zero_of_product _ X
    (fun a => (‖bellVec N r q₀‖ : ℂ)⁻¹ * if IsPairConfig N r q₀ (glue a p₀) then 1 else 0)
    (fun p => if IsPairConfig N r q₀ (glue a₀ p) then 1 else 0) fun a p => ?_
  change (bellChain N r q₀).vec (glue a p) = _
  simp only [bellChain_apply, hsplit a p, ite_and]
  split_ifs <;> simp

/-- **The states of `IsBellPaired` exist**: the product of maximally entangled pairs. -/
theorem isBellPaired_bellChain (N r : ℕ) (q₀ : α) : IsBellPaired r (bellChain N r q₀) :=
  ⟨fun _ _ hz hw => isBellPair_bellChain q₀ hz hw, fun _ hm => entanglementEntropy_bellChain q₀ hm⟩

end PhysicsMath.QuantumMechanics.QuantumCircuits
