module

public import PhysicsMath.QuantumMechanics.QuantumCircuits.EntanglementGrowth
public import PhysicsMath.QuantumMechanics.QuantumCircuits.SitePartialTrace

/-!
# Maximally entangled pairs

Two sites form a maximally entangled pair in a vector `ψ` if an operator on one of them acts on
`ψ` like its transpose on the other. Then an observable that does not act on the partner has a mean
value that is given by its partial trace: nothing can be learned from one half of a pair. A chain
in which neighbours form such pairs exists. The states are inputs that describe the system; no new
physical assumption is used.

## Main definitions
- `IsBellPair z w ψ`: the sites `z` and `w` form a maximally entangled pair in `ψ`
- `IsBellPaired r χ`: the pairs `(z, z + 1)` with `z ≡ r (mod 2)` are such pairs
- `bellChain N r q₀`: such a state, with the unpaired sites in the basis state `q₀`

## Main results
- `dotProduct_siteTrace_of_bellPair`: `⟨tr_z O⟩ = d ⟨O⟩` if `O` does not act on the partner
- `isBellPaired_bellChain`: **the states of `IsBellPaired` exist**

## Not covered
Pairs in another basis (`(1 ⊗ u) ∑ |q q⟩`) and the solvable states of Piroli et al.

## References
- L. Piroli, B. Bertini, J. I. Cirac, T. Prosen, *Exact dynamics in dual-unitary quantum
  circuits*, Phys. Rev. B **101**, 094304 (2020)
-/

@[expose] public section

open Matrix Finset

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

variable {N : ℕ}

/-- **The initial state**: the neighbours `(z, z + 1)` with `z ≡ r (mod 2)` form maximally
entangled pairs, and there is no entanglement across a cut between two pairs. -/
structure IsBellPaired (r : ℕ) (χ : State (EuclideanSpace ℂ (Config fun _ : Fin N => α))) :
    Prop where
  /-- Neighbours form maximally entangled pairs. -/
  pair : ∀ z w : Fin N, z.val % 2 = r % 2 → w.val = z.val + 1 → IsBellPair z w ⇑χ.vec
  /-- A cut that splits no pair carries no entanglement. -/
  unentangled : ∀ m, m % 2 = r % 2 → entanglementEntropy χ (leftPart N m) = 0

/-! ### The initial state exists -/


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

omit [Fintype α] [DecidableEq α] in
/-- A set of sites that splits no pair separates the constraints of the pairs. -/
private theorem isPairConfig_iff_piecewise {r : ℕ} (q₀ : α) (X : Finset (Fin N))
    (hX : ∀ z w : Fin N, z.val % 2 = r % 2 → w.val = z.val + 1 → (z ∈ X ↔ w ∈ X))
    (σ : Fin N → α) :
    IsPairConfig N r q₀ σ ↔ IsPairConfig N r q₀ (X.piecewise σ fun _ => q₀)
      ∧ IsPairConfig N r q₀ (X.piecewise (fun _ => q₀) σ) := by
  have key : ∀ z w : Fin N, z.val % 2 = r % 2 → w.val = z.val + 1 → (σ z = σ w
      ↔ X.piecewise σ (fun _ => q₀) z = X.piecewise σ (fun _ => q₀) w
        ∧ X.piecewise (fun _ => q₀) σ z = X.piecewise (fun _ => q₀) σ w) := by
    intro z w hz hw
    by_cases h : z ∈ X
    · simp [h, (hX z w hz hw).1 h]
    · simp [h, mt (hX z w hz hw).2 h]
  have one : ∀ z : Fin N, σ z = q₀ ↔ X.piecewise σ (fun _ => q₀) z = q₀
      ∧ X.piecewise (fun _ => q₀) σ z = q₀ := by
    intro z
    by_cases h : z ∈ X <;> simp [h]
  constructor
  · intro h
    exact ⟨⟨fun z w hz hw => ((key z w hz hw).1 (h.1 z w hz hw)).1,
        fun z hz => ((one z).1 (h.2 z hz)).1⟩,
      ⟨fun z w hz hw => ((key z w hz hw).1 (h.1 z w hz hw)).2,
        fun z hz => ((one z).1 (h.2 z hz)).2⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun z w hz hw => (key z w hz hw).2 ⟨h1.1 z w hz hw, h2.1 z w hz hw⟩,
      fun z hz => (one z).2 ⟨h1.2 z hz, h2.2 z hz⟩⟩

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
  have hside : ∀ z w : Fin N, z.val % 2 = r % 2 → w.val = z.val + 1 → (z ∈ X ↔ w ∈ X) := by
    intro z w hz hw
    simp only [hX, mem_leftPart]
    omega
  have hsplit : ∀ a p, IsPairConfig N r q₀ (glue a p)
      ↔ IsPairConfig N r q₀ (glue a p₀) ∧ IsPairConfig N r q₀ (glue a₀ p) := by
    intro a p
    have e1 : X.piecewise (glue a p) (fun _ => q₀) = glue a p₀ := funext fun y => by
      by_cases h : y ∈ X
      · rw [piecewise_eq_of_mem _ _ _ h, hin _ _ _ h, hin _ _ _ h]
      · rw [piecewise_eq_of_notMem _ _ _ h, hout _ _ _ h]
    have e2 : X.piecewise (fun _ => q₀) (glue a p) = glue a₀ p := funext fun y => by
      by_cases h : y ∈ X
      · rw [piecewise_eq_of_mem _ _ _ h, hin _ _ _ h]
      · rw [piecewise_eq_of_notMem _ _ _ h, hout _ _ _ h, hout _ _ _ h]
    rw [isPairConfig_iff_piecewise q₀ X hside (glue a p), e1, e2]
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
