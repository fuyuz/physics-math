module

public import PhysicsMath.CondensedMatter.ToricCode.Entanglement
public import PhysicsMath.CondensedMatter.ToricCode.Torus

/-!
# The area law for rectangles on the torus

The region of the edges of an `a × b` block of faces, on an `L₁ × L₂` torus with `a + 2 ≤ L₁` and
`b + 2 ≤ L₂`, is connected, and so is its complement. Its boundary consists of `2 (a + b)`
vertices, so that the entanglement entropy of every normalized ground state loop state is
`(2 (a + b) - 1) log 2`: the area law together with the constant `- log 2`. The four edges around
a face have the entropy `3 log 2` on every torus of size at least `2 × 2`.

## Physical assumptions
None beyond the postulates of quantum mechanics.

## Main definitions
- `blockRegion a b`: the edges of the `a × b` block of faces at the origin

## Main results
- `torus_entropy_eq_card_boundary`: on the torus only the region has to be checked
- `blockRegion_one_one`: the block of one face consists of the four edges around it
- `card_blockRegion_boundary`: the boundary of the block has `2 (a + b)` vertices
- `entropy_blockRegion`: **`S = (2 (a + b) - 1) log 2`**
- `entropy_face`: `S = 3 log 2` for the four edges around a face

## Not covered
Other shapes of regions, translated blocks, blocks as wide as the torus, blocks of more than one
face that are one narrower than the torus, and the combinations of entropies of several regions by
which Kitaev and Preskill, and Levin and Wen, isolate the constant.

## References
- A. Kitaev, J. Preskill, *Topological entanglement entropy*, Phys. Rev. Lett. 96, 110404 (2006)
- M. Levin, X.-G. Wen, *Detecting topological order in a ground state wave function*,
  Phys. Rev. Lett. 96, 110405 (2006)
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.CondensedMatter.ToricCode

open PhysicsMath.QuantumMechanics.Entropy

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-- On the torus every edge has two ends and the lattice is connected, so that the area law only
asks for a connected region with a connected complement. -/
theorem torus_entropy_eq_card_boundary (γ : TorusEdge L₁ L₂ → ZMod 2)
    (A : Finset (TorusEdge L₁ L₂))
    (hA : ∀ g : TorusVertex L₁ L₂ → ZMod 2, VanishesOn (g ᵥ* (torus L₁ L₂).d1) Aᶜ →
      ∀ v ∈ (torus L₁ L₂).regionVertices A, ∀ w ∈ (torus L₁ L₂).regionVertices A, g v = g w)
    (hB : ∀ g : TorusVertex L₁ L₂ → ZMod 2, VanishesOn (g ᵥ* (torus L₁ L₂).d1) A →
      ∀ v ∈ (torus L₁ L₂).regionVertices Aᶜ, ∀ w ∈ (torus L₁ L₂).regionVertices Aᶜ, g v = g w)
    (hneA : ((torus L₁ L₂).regionVertices A).Nonempty)
    (hneB : ((torus L₁ L₂).regionVertices Aᶜ).Nonempty) :
    vonNeumannEntropy (reducedState ((torus L₁ L₂).normalizedLoopState γ) A
        ((torus L₁ L₂).star_dotProduct_normalizedLoopState γ))
      = ((#((torus L₁ L₂).regionVertices A ∩ (torus L₁ L₂).regionVertices Aᶜ) : ℝ) - 1)
        * Real.log 2 :=
  (torus L₁ L₂).entropy_eq_card_boundary γ A torus_one_vecMul_d1
    (fun _ h => torus_eq_of_vecMul_d1_eq_zero h) hA hB hneA hneB

/-! ### Coordinates -/

/-- The vertex with the coordinates `x`, `y`. -/
private def point (x y : ℕ) : TorusVertex L₁ L₂ := (x, y)

private theorem point_val (v : TorusVertex L₁ L₂) : point v.1.val v.2.val = v :=
  Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)

omit [NeZero L₁] [NeZero L₂] in
private theorem val_point_fst {x : ℕ} (hx : x < L₁) (y : ℕ) :
    (point x y : TorusVertex L₁ L₂).1.val = x := ZMod.val_natCast_of_lt hx

omit [NeZero L₁] [NeZero L₂] in
private theorem val_point_snd (x : ℕ) {y : ℕ} (hy : y < L₂) :
    (point x y : TorusVertex L₁ L₂).2.val = y := ZMod.val_natCast_of_lt hy

omit [NeZero L₁] [NeZero L₂] in
private theorem point_add_fst (x y : ℕ) :
    (point x y : TorusVertex L₁ L₂) + torusStep 0 = point (x + 1) y :=
  Prod.ext (Nat.cast_succ x).symm (add_zero _)

omit [NeZero L₁] [NeZero L₂] in
private theorem point_add_snd (x y : ℕ) :
    (point x y : TorusVertex L₁ L₂) + torusStep 1 = point x (y + 1) :=
  Prod.ext (add_zero _) (Nat.cast_succ y).symm

omit [NeZero L₂] in
/-- One step in the first direction raises the coordinate, or returns to zero. -/
private theorem val_add_fst (v : TorusVertex L₁ L₂) (h : 1 < L₁) :
    ((v + torusStep 0).1.val = v.1.val + 1 ∨ (v + torusStep 0).1.val = 0 ∧ v.1.val + 1 = L₁)
      ∧ (v + torusStep 0).2.val = v.2.val := by
  have : Fact (1 < L₁) := ⟨h⟩
  refine ⟨?_, by simp [torusStep]⟩
  have h1 : (v + torusStep 0).1.val = (v.1.val + 1) % L₁ := by
    simp [torusStep, ZMod.val_add, ZMod.val_one]
  have h2 := ZMod.val_lt v.1
  rcases (Nat.succ_le_of_lt h2).lt_or_eq with h3 | h3
  · exact Or.inl (h1.trans (Nat.mod_eq_of_lt h3))
  · refine Or.inr ⟨h1.trans ?_, h3⟩
    rw [show v.1.val + 1 = L₁ from h3, Nat.mod_self]

omit [NeZero L₁] in
private theorem val_add_snd (v : TorusVertex L₁ L₂) (h : 1 < L₂) :
    ((v + torusStep 1).2.val = v.2.val + 1 ∨ (v + torusStep 1).2.val = 0 ∧ v.2.val + 1 = L₂)
      ∧ (v + torusStep 1).1.val = v.1.val := by
  have : Fact (1 < L₂) := ⟨h⟩
  refine ⟨?_, by simp [torusStep]⟩
  have h1 : (v + torusStep 1).2.val = (v.2.val + 1) % L₂ := by
    simp [torusStep, ZMod.val_add, ZMod.val_one]
  have h2 := ZMod.val_lt v.2
  rcases (Nat.succ_le_of_lt h2).lt_or_eq with h3 | h3
  · exact Or.inl (h1.trans (Nat.mod_eq_of_lt h3))
  · refine Or.inr ⟨h1.trans ?_, h3⟩
    rw [show v.2.val + 1 = L₂ from h3, Nat.mod_self]

/-- A vertex is an end of an edge iff it is its tail or its head. -/
private theorem torus_d1_ne_zero_iff (h₁ : 1 < L₁) (h₂ : 1 < L₂) (w : TorusVertex L₁ L₂)
    (e : TorusEdge L₁ L₂) :
    (torus L₁ L₂).d1 w e ≠ 0 ↔ w = e.1 ∨ w = e.1 + torusStep e.2 := by
  have : Fact (1 < L₁) := ⟨h₁⟩
  have : Fact (1 < L₂) := ⟨h₂⟩
  have hstep : (torusStep e.2 : TorusVertex L₁ L₂) ≠ 0 := by
    unfold torusStep
    split_ifs
    · exact fun h => one_ne_zero (Prod.ext_iff.1 h).1
    · exact fun h => one_ne_zero (Prod.ext_iff.1 h).2
  have hne : e.1 ≠ e.1 + torusStep e.2 := fun h => hstep (left_eq_add.1 h)
  have h : (torus L₁ L₂).d1 w e
      = (Pi.single e.1 1 : TorusVertex L₁ L₂ → ZMod 2) w
        + (Pi.single (e.1 + torusStep e.2) 1 : TorusVertex L₁ L₂ → ZMod 2) w := rfl
  rw [h]
  by_cases h1 : w = e.1
  · subst h1
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero]
    exact iff_of_true one_ne_zero (Or.inl rfl)
  by_cases h2 : w = e.1 + torusStep e.2
  · subst h2
    rw [Pi.single_eq_same, Pi.single_eq_of_ne h1, zero_add]
    exact iff_of_true one_ne_zero (Or.inr rfl)
  rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero]
  exact iff_of_false (not_not_intro rfl) (not_or.2 ⟨h1, h2⟩)

/-! ### The block -/

/-- The edges of the `a × b` block of faces with the lower left corner at the origin. -/
def blockRegion (a b : ℕ) : Finset (TorusEdge L₁ L₂) :=
  univ.filter fun e => if e.2 = 0 then e.1.1.val < a ∧ e.1.2.val ≤ b
    else e.1.1.val ≤ a ∧ e.1.2.val < b

private theorem mem_blockRegion_fst (a b : ℕ) (v : TorusVertex L₁ L₂) :
    (v, 0) ∈ blockRegion a b ↔ v.1.val < a ∧ v.2.val ≤ b := by
  simp [blockRegion]

private theorem mem_blockRegion_snd (a b : ℕ) (v : TorusVertex L₁ L₂) :
    (v, 1) ∈ blockRegion a b ↔ v.1.val ≤ a ∧ v.2.val < b := by
  simp [blockRegion]

variable {a b : ℕ}

/-- The vertices of the block. -/
private theorem mem_regionVertices_block (ha : 1 ≤ a) (hb : 1 ≤ b) (hL₁ : a + 1 ≤ L₁)
    (hL₂ : b + 1 ≤ L₂) (v : TorusVertex L₁ L₂) :
    v ∈ (torus L₁ L₂).regionVertices (blockRegion a b) ↔ v.1.val ≤ a ∧ v.2.val ≤ b := by
  have h₁ : 1 < L₁ := by omega
  have h₂ : 1 < L₂ := by omega
  rw [Complex2.mem_regionVertices]
  constructor
  · rintro ⟨⟨u, i⟩, he, hv⟩
    rw [torus_d1_ne_zero_iff h₁ h₂] at hv
    dsimp only at hv
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [mem_blockRegion_fst] at he
      rcases hv with rfl | rfl
      · exact ⟨he.1.le, he.2⟩
      · have := val_add_fst u h₁
        omega
    · rw [mem_blockRegion_snd] at he
      rcases hv with rfl | rfl
      · exact ⟨he.1, he.2.le⟩
      · have := val_add_snd u h₂
        omega
  · rintro ⟨hx, hy⟩
    rcases hx.lt_or_eq with h | h
    · exact ⟨(v, 0), (mem_blockRegion_fst _ _ _).2 ⟨h, hy⟩,
        (torus_d1_ne_zero_iff h₁ h₂ _ _).2 (Or.inl rfl)⟩
    · have hv : point (a - 1) v.2.val + torusStep 0 = v := by
        rw [point_add_fst, Nat.sub_add_cancel ha, ← h, point_val]
      refine ⟨(point (a - 1) v.2.val, 0), (mem_blockRegion_fst _ _ _).2 ?_,
        (torus_d1_ne_zero_iff h₁ h₂ _ _).2 (Or.inr hv.symm)⟩
      rw [val_point_fst (by omega), val_point_snd _ (ZMod.val_lt _)]
      omega

/-- The vertices of the complement: all but the inner vertices of the block. -/
private theorem mem_regionVertices_compl_block (ha : 1 ≤ a) (hb : 1 ≤ b) (hL₁ : a + 1 ≤ L₁)
    (hL₂ : b + 1 ≤ L₂) (v : TorusVertex L₁ L₂) :
    v ∈ (torus L₁ L₂).regionVertices (blockRegion a b)ᶜ
      ↔ ¬((0 < v.1.val ∧ v.1.val < a) ∧ 0 < v.2.val ∧ v.2.val < b) := by
  have h₁ : 1 < L₁ := by omega
  have h₂ : 1 < L₂ := by omega
  have hx := ZMod.val_lt v.1
  have hy := ZMod.val_lt v.2
  rw [Complex2.mem_regionVertices]
  constructor
  · rintro ⟨⟨u, i⟩, he, hv⟩ hin
    rw [mem_compl] at he
    rw [torus_d1_ne_zero_iff h₁ h₂] at hv
    dsimp only at hv
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · refine he ((mem_blockRegion_fst _ _ _).2 ?_)
      rcases hv with rfl | rfl
      · omega
      · have := val_add_fst u h₁
        omega
    · refine he ((mem_blockRegion_snd _ _ _).2 ?_)
      rcases hv with rfl | rfl
      · omega
      · have := val_add_snd u h₂
        omega
  · intro h
    have out : ∀ e : TorusEdge L₁ L₂, e ∉ blockRegion a b → (v = e.1 ∨ v = e.1 + torusStep e.2) →
        ∃ e ∈ (blockRegion a b)ᶜ, (torus L₁ L₂).d1 v e ≠ 0 := fun e he hv =>
      ⟨e, mem_compl.2 he, (torus_d1_ne_zero_iff h₁ h₂ _ _).2 hv⟩
    by_cases hxa : a ≤ v.1.val
    · exact out (v, 0) (by rw [mem_blockRegion_fst]; omega) (Or.inl rfl)
    by_cases hyb : b ≤ v.2.val
    · exact out (v, 1) (by rw [mem_blockRegion_snd]; omega) (Or.inl rfl)
    by_cases hx0 : v.1.val = 0
    · have hv : point (L₁ - 1) v.2.val + torusStep 0 = v := by
        rw [point_add_fst, Nat.sub_add_cancel h₁.le]
        conv_rhs => rw [← point_val v, hx0]
        exact Prod.ext ((ZMod.natCast_self L₁).trans Nat.cast_zero.symm) rfl
      refine out (point (L₁ - 1) v.2.val, 0) ?_ (Or.inr hv.symm)
      rw [mem_blockRegion_fst, val_point_fst (by omega)]
      omega
    · have hy0 : v.2.val = 0 := by omega
      have hv : point v.1.val (L₂ - 1) + torusStep 1 = v := by
        rw [point_add_snd, Nat.sub_add_cancel h₂.le]
        conv_rhs => rw [← point_val v, hy0]
        exact Prod.ext rfl ((ZMod.natCast_self L₂).trans Nat.cast_zero.symm)
      refine out (point v.1.val (L₂ - 1), 1) ?_ (Or.inr hv.symm)
      rw [mem_blockRegion_snd, val_point_snd _ (by omega)]
      omega

/-! ### Connectedness -/

omit [NeZero L₁] [NeZero L₂] in
/-- A function is constant on a path on which it does not change from step to step. -/
private theorem eq_zero_of_step {α : Type*} (f : ℕ → α) {n : ℕ}
    (h : ∀ k < n, f (k + 1) = f k) {k : ℕ} (hk : k ≤ n) : f k = f 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [h k (by omega), ih (by omega)]

private theorem eq_of_coboundary_eq_zero {g : TorusVertex L₁ L₂ → ZMod 2}
    {e : TorusEdge L₁ L₂} (h : (g ᵥ* (torus L₁ L₂).d1) e = 0) :
    g (e.1 + torusStep e.2) = g e.1 := by
  rw [torus_vecMul_d1, CharTwo.add_eq_zero] at h
  exact h.symm

/-- The block is connected. -/
private theorem blockRegion_connected (hL₁ : a + 1 ≤ L₁) (hL₂ : b + 1 ≤ L₂)
    {g : TorusVertex L₁ L₂ → ZMod 2}
    (hg : VanishesOn (g ᵥ* (torus L₁ L₂).d1) (blockRegion a b)ᶜ) {v : TorusVertex L₁ L₂}
    (hx : v.1.val ≤ a) (hy : v.2.val ≤ b) : g v = g (point 0 0) := by
  have hstep : ∀ e ∈ blockRegion a b, g (e.1 + torusStep e.2) = g e.1 := fun e he =>
    eq_of_coboundary_eq_zero (hg e fun h => mem_compl.1 h he)
  have hrow : g (point v.1.val 0) = g (point 0 0) := by
    refine eq_zero_of_step (fun k => g (point k 0)) (n := a) (fun k hk => ?_) hx
    have h := hstep (point k 0, 0) (by
      rw [mem_blockRegion_fst, val_point_fst (by omega), val_point_snd _ (by omega)]
      omega)
    rwa [point_add_fst] at h
  have hcol : g (point v.1.val v.2.val) = g (point v.1.val 0) := by
    refine eq_zero_of_step (fun k => g (point v.1.val k)) (n := b) (fun k hk => ?_) hy
    have h := hstep (point v.1.val k, 1) (by
      rw [mem_blockRegion_snd, val_point_fst (by omega), val_point_snd _ (by omega)]
      omega)
    rwa [point_add_snd] at h
  rw [point_val] at hcol
  exact hcol.trans hrow

/-- The complement of the block is connected: every vertex of it is joined to the vertex
`(a + 1, b + 1)`. -/
private theorem compl_blockRegion_connected (hL₁ : a + 2 ≤ L₁) (hL₂ : b + 2 ≤ L₂)
    {g : TorusVertex L₁ L₂ → ZMod 2}
    (hg : VanishesOn (g ᵥ* (torus L₁ L₂).d1) (blockRegion a b)) {v : TorusVertex L₁ L₂}
    (hv : ¬((0 < v.1.val ∧ v.1.val < a) ∧ 0 < v.2.val ∧ v.2.val < b)) :
    g v = g (point (a + 1) (b + 1)) := by
  have hstep : ∀ e ∉ blockRegion a b, g (e.1 + torusStep e.2) = g e.1 := fun e he =>
    eq_of_coboundary_eq_zero (hg e he)
  -- a row outside the block
  have row : ∀ y, b < y → y < L₂ → ∀ x < L₁, g (point x y) = g (point 0 y) := by
    intro y hby hy x hx
    refine eq_zero_of_step (fun k => g (point k y)) (n := L₁ - 1) (fun k _ => ?_) (by omega)
    have h := hstep (point k y, 0) (by rw [mem_blockRegion_fst, val_point_snd _ hy]; omega)
    rwa [point_add_fst] at h
  -- a column outside the block
  have col : ∀ x, a < x → x < L₁ → ∀ y < L₂, g (point x y) = g (point x 0) := by
    intro x hax hx y hy
    refine eq_zero_of_step (fun k => g (point x k)) (n := L₂ - 1) (fun k _ => ?_) (by omega)
    have h := hstep (point x k, 1) (by rw [mem_blockRegion_snd, val_point_fst hx]; omega)
    rwa [point_add_snd] at h
  have outRow : ∀ y, b < y → y < L₂ → ∀ x < L₁, g (point x y) = g (point (a + 1) (b + 1)) := by
    intro y hby hy x hx
    rw [row y hby hy x hx, ← row y hby hy (a + 1) (by omega),
      col (a + 1) (by omega) (by omega) y hy,
      ← col (a + 1) (by omega) (by omega) (b + 1) (by omega)]
  have outCol : ∀ x, a < x → x < L₁ → ∀ y < L₂, g (point x y) = g (point (a + 1) (b + 1)) := by
    intro x hax hx y hy
    rw [col x hax hx y hy, ← col x hax hx (b + 1) (by omega)]
    exact outRow (b + 1) (by omega) (by omega) x hx
  have hx := ZMod.val_lt v.1
  have hy := ZMod.val_lt v.2
  by_cases hxa : a < v.1.val
  · rw [← point_val v]
    exact outCol _ hxa hx _ hy
  by_cases hyb : b < v.2.val
  · rw [← point_val v]
    exact outRow _ hyb hy _ hx
  -- a vertex on the boundary of the block is one step from the outside
  by_cases hxa' : v.1.val = a
  · have h := hstep (v, 0) (by rw [mem_blockRegion_fst]; omega)
    rw [← point_val v, point_add_fst] at h
    rw [← point_val v, ← h]
    exact outCol _ (by omega) (by omega) _ hy
  by_cases hyb' : v.2.val = b
  · have h := hstep (v, 1) (by rw [mem_blockRegion_snd]; omega)
    rw [← point_val v, point_add_snd] at h
    rw [← point_val v, ← h]
    exact outRow _ (by omega) (by omega) _ hx
  by_cases hx0 : v.1.val = 0
  · have h := hstep (point (L₁ - 1) v.2.val, 0) (by
      rw [mem_blockRegion_fst, val_point_fst (by omega)]
      omega)
    have h0 : point (L₁ - 1) v.2.val + torusStep 0 = v := by
      rw [point_add_fst, Nat.sub_add_cancel (by omega : 1 ≤ L₁)]
      conv_rhs => rw [← point_val v, hx0]
      exact Prod.ext ((ZMod.natCast_self L₁).trans Nat.cast_zero.symm) rfl
    rw [h0] at h
    exact h.trans (outCol _ (by omega) (by omega) _ hy)
  · have hy0 : v.2.val = 0 := by omega
    have h := hstep (point v.1.val (L₂ - 1), 1) (by
      rw [mem_blockRegion_snd, val_point_snd _ (by omega)]
      omega)
    have h0 : point v.1.val (L₂ - 1) + torusStep 1 = v := by
      rw [point_add_snd, Nat.sub_add_cancel (by omega : 1 ≤ L₂)]
      conv_rhs => rw [← point_val v, hy0]
      exact Prod.ext rfl ((ZMod.natCast_self L₂).trans Nat.cast_zero.symm)
    rw [h0] at h
    exact h.trans (outRow _ (by omega) (by omega) _ hx)

/-! ### The boundary and the entropy -/

omit [NeZero L₁] [NeZero L₂] in
private theorem card_filter_val {n : ℕ} [NeZero n] (s : Finset ℕ) (hs : ∀ k ∈ s, k < n) :
    #(univ.filter fun x : ZMod n => x.val ∈ s) = #s := by
  refine card_bij' (fun x _ => x.val) (fun k _ => (k : ZMod n))
    (fun x hx => (mem_filter.1 hx).2) (fun k hk => ?_)
    (fun x _ => ZMod.natCast_zmod_val x) fun k hk => ZMod.val_natCast_of_lt (hs k hk)
  rw [mem_filter_univ, ZMod.val_natCast_of_lt (hs k hk)]
  exact hk

/-- The boundary of the `a × b` block has `2 (a + b)` vertices. -/
theorem card_blockRegion_boundary (ha : 1 ≤ a) (hb : 1 ≤ b) (hL₁ : a + 1 ≤ L₁)
    (hL₂ : b + 1 ≤ L₂) :
    #((torus L₁ L₂).regionVertices (blockRegion a b)
        ∩ (torus L₁ L₂).regionVertices (blockRegion a b)ᶜ) = 2 * (a + b) := by
  set P : Finset (TorusVertex L₁ L₂) :=
    (univ.filter fun x : ZMod L₁ => x.val ∈ range (a + 1))
      ×ˢ (univ.filter fun y : ZMod L₂ => y.val ∈ range (b + 1)) with hP
  set Q : Finset (TorusVertex L₁ L₂) :=
    (univ.filter fun x : ZMod L₁ => x.val ∈ Ioo 0 a)
      ×ˢ (univ.filter fun y : ZMod L₂ => y.val ∈ Ioo 0 b) with hQ
  have h : (torus L₁ L₂).regionVertices (blockRegion a b)
      ∩ (torus L₁ L₂).regionVertices (blockRegion a b)ᶜ = P \ Q := by
    ext v
    rw [mem_inter, mem_regionVertices_block ha hb hL₁ hL₂,
      mem_regionVertices_compl_block ha hb hL₁ hL₂, mem_sdiff, hP, hQ]
    simp only [mem_product, mem_filter_univ, mem_range, mem_Ioo, Nat.lt_succ_iff]
  have hQP : Q ⊆ P := fun v hv => by
    simp only [hP, hQ, mem_product, mem_filter_univ, mem_range, mem_Ioo] at hv ⊢
    omega
  have hcP : #P = (a + 1) * (b + 1) := by
    rw [hP, card_product, card_filter_val, card_filter_val, card_range, card_range]
    all_goals intro k hk; rw [mem_range] at hk; omega
  have hcQ : #Q = (a - 1) * (b - 1) := by
    rw [hQ, card_product, card_filter_val, card_filter_val, Nat.card_Ioo, Nat.card_Ioo,
      Nat.sub_zero, Nat.sub_zero]
    all_goals intro k hk; rw [mem_Ioo] at hk; omega
  rw [h, card_sdiff_of_subset hQP, hcP, hcQ]
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hb
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  refine Nat.sub_eq_of_eq_add ?_
  ring

/-- The entropy of a block whose complement is connected. -/
private theorem entropy_blockRegion_of_connected (γ : TorusEdge L₁ L₂ → ZMod 2) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hL₁ : a + 1 ≤ L₁) (hL₂ : b + 1 ≤ L₂)
    (hcompl : ∀ g : TorusVertex L₁ L₂ → ZMod 2,
      VanishesOn (g ᵥ* (torus L₁ L₂).d1) (blockRegion a b) →
      ∀ v ∈ (torus L₁ L₂).regionVertices (blockRegion a b)ᶜ,
        ∀ w ∈ (torus L₁ L₂).regionVertices (blockRegion a b)ᶜ, g v = g w) :
    vonNeumannEntropy (reducedState ((torus L₁ L₂).normalizedLoopState γ) (blockRegion a b)
        ((torus L₁ L₂).star_dotProduct_normalizedLoopState γ))
      = (2 * ((a : ℝ) + b) - 1) * Real.log 2 := by
  have hA := mem_regionVertices_block (L₁ := L₁) (L₂ := L₂) ha hb hL₁ hL₂
  have hB := mem_regionVertices_compl_block (L₁ := L₁) (L₂ := L₂) ha hb hL₁ hL₂
  have h0 : (point 0 0 : TorusVertex L₁ L₂).1.val = 0 ∧
      (point 0 0 : TorusVertex L₁ L₂).2.val = 0 :=
    ⟨val_point_fst (NeZero.pos L₁) 0, val_point_snd 0 (NeZero.pos L₂)⟩
  rw [torus_entropy_eq_card_boundary γ (blockRegion a b) ?_ hcompl
      ⟨point 0 0, (hA _).2 (by omega)⟩ ⟨point 0 0, (hB _).2 (by omega)⟩,
    card_blockRegion_boundary ha hb hL₁ hL₂]
  · push_cast
    ring
  · intro g hg v hv w hw
    rw [hA] at hv hw
    rw [blockRegion_connected hL₁ hL₂ hg hv.1 hv.2, blockRegion_connected hL₁ hL₂ hg hw.1 hw.2]

/-- **The area law with the topological constant**: the entanglement entropy of an `a × b` block
of faces is `(2 (a + b) - 1) log 2`. -/
theorem entropy_blockRegion (γ : TorusEdge L₁ L₂ → ZMod 2) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hL₁ : a + 2 ≤ L₁) (hL₂ : b + 2 ≤ L₂) :
    vonNeumannEntropy (reducedState ((torus L₁ L₂).normalizedLoopState γ) (blockRegion a b)
        ((torus L₁ L₂).star_dotProduct_normalizedLoopState γ))
      = (2 * ((a : ℝ) + b) - 1) * Real.log 2 := by
  refine entropy_blockRegion_of_connected γ ha hb (by omega) (by omega)
    fun g hg v hv w hw => ?_
  rw [mem_regionVertices_compl_block ha hb (by omega) (by omega)] at hv hw
  rw [compl_blockRegion_connected hL₁ hL₂ hg hv, compl_blockRegion_connected hL₁ hL₂ hg hw]

/-! ### A single face -/

/-- The block of one face consists of the four edges around the face at the origin. -/
theorem blockRegion_one_one (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) :
    (blockRegion 1 1 : Finset (TorusEdge L₁ L₂))
      = {((0, 0), 0), ((0, 1), 0), ((0, 0), 1), ((1, 0), 1)} := by
  have : Fact (1 < L₁) := ⟨h₁⟩
  have : Fact (1 < L₂) := ⟨h₂⟩
  have le_one : ∀ {n : ℕ} [Fact (1 < n)] (x : ZMod n), x.val ≤ 1 ↔ x = 0 ∨ x = 1 := by
    intro n _ x
    have : NeZero n := ⟨(zero_lt_one.trans Fact.out).ne'⟩
    have h1 : x.val = 1 ↔ x = 1 := by
      rw [← (ZMod.val_injective n).eq_iff, ZMod.val_one]
    rw [Nat.le_one_iff_eq_zero_or_eq_one, ZMod.val_eq_zero, h1]
  ext ⟨⟨x, y⟩, i⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [mem_blockRegion_fst, Nat.lt_one_iff, ZMod.val_eq_zero, le_one]
    simp only [mem_insert, mem_singleton, Prod.mk.injEq, zero_ne_one, and_true, and_false,
      or_false]
    tauto
  · rw [mem_blockRegion_snd, Nat.lt_one_iff, ZMod.val_eq_zero, le_one]
    simp only [mem_insert, mem_singleton, Prod.mk.injEq, one_ne_zero, and_true, and_false,
      false_or]
    tauto

/-- The complement of a single face is connected already on a `2 × 2` torus: the corners of the
face are joined around the torus, so that no coboundary is left on the four edges. -/
private theorem coboundary_eq_zero_of_compl_face (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂)
    {g : TorusVertex L₁ L₂ → ZMod 2}
    (hg : VanishesOn (g ᵥ* (torus L₁ L₂).d1) (blockRegion 1 1)) :
    g ᵥ* (torus L₁ L₂).d1 = 0 := by
  have hstep : ∀ e ∉ blockRegion 1 1, g (e.1 + torusStep e.2) = g e.1 := fun e he =>
    eq_of_coboundary_eq_zero (hg e he)
  have row : ∀ y < L₂, g (point 1 y) = g (point 0 y) := by
    intro y hy
    have h : g (point (L₁ - 1 + 1) y) = g (point (0 + 1) y) := by
      refine eq_zero_of_step (fun k => g (point (k + 1) y)) (n := L₁ - 1) (fun k hk => ?_) le_rfl
      have h := hstep (point (k + 1) y, 0) (by
        rw [mem_blockRegion_fst, val_point_fst (by omega)]
        omega)
      rwa [point_add_fst] at h
    have h0 : (point L₁ y : TorusVertex L₁ L₂) = point 0 y :=
      Prod.ext ((ZMod.natCast_self L₁).trans Nat.cast_zero.symm) rfl
    rw [Nat.sub_add_cancel (by omega : 1 ≤ L₁), h0] at h
    exact h.symm
  have col : ∀ x < L₁, g (point x 1) = g (point x 0) := by
    intro x hx
    have h : g (point x (L₂ - 1 + 1)) = g (point x (0 + 1)) := by
      refine eq_zero_of_step (fun k => g (point x (k + 1))) (n := L₂ - 1) (fun k hk => ?_) le_rfl
      have h := hstep (point x (k + 1), 1) (by
        rw [mem_blockRegion_snd, val_point_snd _ (by omega)]
        omega)
      rwa [point_add_snd] at h
    have h0 : (point x L₂ : TorusVertex L₁ L₂) = point x 0 :=
      Prod.ext rfl ((ZMod.natCast_self L₂).trans Nat.cast_zero.symm)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ L₂), h0] at h
    exact h.symm
  funext ⟨v, i⟩
  by_cases he : (v, i) ∈ blockRegion 1 1
  swap
  · exact hg _ he
  rw [torus_vecMul_d1, Pi.zero_apply, CharTwo.add_eq_zero]
  dsimp only
  rw [← point_val v]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [mem_blockRegion_fst] at he
    rw [point_add_fst, Nat.lt_one_iff.1 he.1]
    exact (row _ (ZMod.val_lt _)).symm
  · rw [mem_blockRegion_snd] at he
    rw [point_add_snd, Nat.lt_one_iff.1 he.2]
    exact (col _ (ZMod.val_lt _)).symm

/-- The four edges around a face have the entanglement entropy `3 log 2`, on every torus of size
at least `2 × 2`. -/
theorem entropy_face (γ : TorusEdge L₁ L₂ → ZMod 2) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) :
    vonNeumannEntropy (reducedState ((torus L₁ L₂).normalizedLoopState γ) (blockRegion 1 1)
        ((torus L₁ L₂).star_dotProduct_normalizedLoopState γ))
      = 3 * Real.log 2 := by
  rw [entropy_blockRegion_of_connected γ le_rfl le_rfl h₁ h₂ fun g hg v _ w _ =>
    torus_eq_of_vecMul_d1_eq_zero (coboundary_eq_zero_of_compl_face h₁ h₂ hg) v w, Nat.cast_one]
  ring

end PhysicsMath.CondensedMatter.ToricCode
