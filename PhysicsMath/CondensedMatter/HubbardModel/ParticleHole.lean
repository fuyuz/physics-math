module

public import PhysicsMath.CondensedMatter.HubbardModel.Basic

/-!
# Particle-hole transformation of one spin: attraction and repulsion

A lattice is bipartite if it has two sublattices, `ε_x = ±1`, and hopping only between them. There
the exchange of particles and holes of the down electrons, `c_{x↓} → ε_x c†_{x↓}`, is a unitary
transformation that takes the Hubbard Hamiltonian with the interaction `U` into the one with `-U`
and a multiple of the number of up electrons. Attraction and repulsion are two views of the same
model.

## Physical assumptions
Those of `HubbardModel/Basic.lean`.

## Main definitions
- `IsBipartiteHopping t ε`: `ε = ±1`, and `t_xy ≠ 0` only if `ε_x ε_y = -1`
- `particleHole ε`: the unitary, a product of one Majorana operator of each down mode

## Main results
- `particleHole_mem_unitary`
- `particleHole_conj_up`, `particleHole_conj_down`
- `particleHole_conj_hubbard`: `V H_U V† = H_{-U} + U N_↑`

## References
- C. N. Yang, S. C. Zhang, *SO4 symmetry in a Hubbard model*, Mod. Phys. Lett. B **4**, 759 (1990)
- E. H. Lieb, *Two theorems on the Hubbard model*, Phys. Rev. Lett. **62**, 1201 (1989)
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics

variable {N : ℕ}

/-- **A bipartite lattice**: the sites carry signs `ε = ±1`, and there is hopping only between
sites of opposite sign. -/
structure IsBipartiteHopping (t : Matrix (Fin N) (Fin N) ℝ) (ε : Fin N → ℝ) : Prop where
  sign : ∀ x, ε x = 1 ∨ ε x = -1
  hop : ∀ x y, t x y ≠ 0 → ε x * ε y = -1

/-- The Majorana operator of the mode `(x, ↓)` that fits the sign `ε_x`. -/
noncomputable def holeGate (ε : Fin N → ℝ) (x : Fin N) : HubbardOp N :=
  majorana (if ε x = 1 then Sum.inl (mode (x, 1)) else Sum.inr (mode (x, 1)))

/-- **The particle-hole transformation** of the down electrons. -/
noncomputable def particleHole (ε : Fin N → ℝ) : HubbardOp N :=
  ((List.finRange N).map (holeGate ε)).prod

private theorem isHermitian_gate (ε : Fin N → ℝ) (x : Fin N) : (holeGate ε x)ᴴ = holeGate ε x :=
  isHermitian_majorana _

private theorem gate_mul_self (ε : Fin N → ℝ) (x : Fin N) : holeGate ε x * holeGate ε x = 1 :=
  majorana_mul_self _

theorem particleHole_mem_unitary (ε : Fin N → ℝ) : particleHole ε ∈ unitary (HubbardOp N) := by
  refine list_prod_mem fun V hV => ?_
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hV
  rw [Unitary.mem_iff, star_eq_conjTranspose, isHermitian_gate, gate_mul_self]
  exact ⟨rfl, rfl⟩

/-- A Majorana operator anticommutes with the operators of the other modes. -/
private theorem gate_mul_other (ε : Fin N → ℝ) (x : Fin N) {p : Fin N × Fin 2} (hp : p ≠ (x, 1)) :
    holeGate ε x * electron p = -(electron p * holeGate ε x) := by
  have h1 : annihilate (mode (x, 1)) * electron p = -(electron p * annihilate (mode (x, 1))) :=
    eq_neg_of_add_eq_zero_left (annihilate_anticomm _ _)
  have h2 : (annihilate (mode (x, 1)))ᴴ * electron p
      = -(electron p * (annihilate (mode (x, 1)))ᴴ) := by
    refine eq_neg_of_add_eq_zero_right ?_
    exact (isAnticommuting_electron.anticomm_create p (x, 1)).trans (ite_eq_right hp)
  rw [holeGate]
  split_ifs
  · simp only [majorana, add_mul, mul_add, h1, h2, neg_add]
  · simp only [majorana, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, h1, h2, ← smul_neg]
    congr 1
    abel

/-- A Majorana operator turns the annihilator of its mode into a creator. -/
private theorem gate_mul_self_mode {ε : Fin N → ℝ} {x : Fin N} (hε : ε x = 1 ∨ ε x = -1) :
    holeGate ε x * electron (x, 1) = (ε x : ℂ) • ((electron (x, 1))ᴴ * holeGate ε x) := by
  have h0 : electron (x, 1) * electron (x, 1) = (0 : HubbardOp N) :=
    isAnticommuting_electron.mul_self _
  have h0' : (electron (x, 1))ᴴ * (electron (x, 1))ᴴ = (0 : HubbardOp N) :=
    isAnticommuting_electron.create_mul_create_self _
  unfold electron at h0 h0' ⊢
  unfold holeGate
  rcases hε with h | h
  · rw [ite_eq_left h, h, Complex.ofReal_one, one_smul]
    simp only [majorana, add_mul, mul_add, h0, h0', zero_add, add_zero]
  · rw [ite_eq_right (by rw [h]; norm_num), h, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
    simp only [majorana, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, h0, h0', sub_zero,
      zero_sub, smul_neg, neg_neg]

private theorem prod_mul_other (ε : Fin N → ℝ) {p : Fin N × Fin 2} :
    ∀ l : List (Fin N), (∀ x ∈ l, p ≠ (x, 1)) →
      (l.map (holeGate ε)).prod * electron p
        = (-1 : ℂ) ^ l.length • (electron p * (l.map (holeGate ε)).prod)
  | [], _ => by simp
  | x :: l, h => by
    rw [List.map_cons, List.prod_cons, mul_assoc,
      prod_mul_other ε l fun y hy => h y (List.mem_cons_of_mem _ hy), mul_smul_comm, ← mul_assoc,
      gate_mul_other ε x (h x List.mem_cons_self), neg_mul, mul_assoc, List.length_cons, pow_succ,
      mul_neg_one, neg_smul, smul_neg]

private theorem prod_mul_mode {ε : Fin N → ℝ} {y : Fin N} (hε : ε y = 1 ∨ ε y = -1) :
    ∀ l : List (Fin N), l.Nodup → y ∈ l →
      (l.map (holeGate ε)).prod * electron (y, 1)
        = (-((-1 : ℂ) ^ l.length * ε y)) • ((electron (y, 1))ᴴ * (l.map (holeGate ε)).prod)
  | [], _, h => absurd h List.not_mem_nil
  | x :: l, hl, h => by
    obtain ⟨hx, hl'⟩ := List.nodup_cons.1 hl
    rcases eq_or_ne x y with rfl | hxy
    · rw [List.map_cons, List.prod_cons, mul_assoc,
        prod_mul_other ε l fun z hz e => hx (by rwa [(Prod.mk.inj e).1]), mul_smul_comm,
        ← mul_assoc, gate_mul_self_mode hε, smul_mul_assoc, smul_smul, mul_assoc,
        List.length_cons, pow_succ, mul_neg_one, neg_mul, neg_neg]
    · have hyl : y ∈ l := (List.mem_cons.1 h).resolve_left (Ne.symm hxy)
      have hne : (y, (1 : Fin 2)) ≠ (x, 1) := fun e => hxy (Prod.mk.inj e).1.symm
      have hc : holeGate ε x * (electron (y, 1))ᴴ = -((electron (y, 1))ᴴ * holeGate ε x) := by
        have h1 := congrArg conjTranspose (gate_mul_other ε x hne)
        rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul, isHermitian_gate] at h1
        rw [h1, neg_neg]
      rw [List.map_cons, List.prod_cons, mul_assoc, prod_mul_mode hε l hl' hyl, mul_smul_comm,
        ← mul_assoc, hc, neg_mul, mul_assoc, smul_neg, ← neg_smul, List.length_cons, pow_succ]
      congr 1
      ring

theorem particleHole_adjoint_mul (ε : Fin N → ℝ) :
    (particleHole ε)ᴴ * particleHole ε = 1 :=
  Unitary.star_mul_self_of_mem (particleHole_mem_unitary ε)

theorem particleHole_mul_adjoint (ε : Fin N → ℝ) :
    particleHole ε * (particleHole ε)ᴴ = 1 :=
  Unitary.mul_star_self_of_mem (particleHole_mem_unitary ε)

/-- `V A = (V A V†) V`. -/
theorem particleHole_intertwine (ε : Fin N → ℝ) (A : HubbardOp N) :
    particleHole ε * A = particleHole ε * A * (particleHole ε)ᴴ * particleHole ε := by
  rw [Matrix.mul_assoc (particleHole ε * A), particleHole_adjoint_mul, Matrix.mul_one]

/-- Conjugation by the particle-hole transformation is multiplicative. -/
theorem particleHole_conj_mul (ε : Fin N → ℝ) (A B : HubbardOp N) :
    particleHole ε * (A * B) * (particleHole ε)ᴴ
      = particleHole ε * A * (particleHole ε)ᴴ * (particleHole ε * B * (particleHole ε)ᴴ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (particleHole ε)ᴴ (particleHole ε), particleHole_adjoint_mul,
    Matrix.one_mul]

/-- The image of a creator is the adjoint of the image of the annihilator. -/
theorem particleHole_conj_create (ε : Fin N → ℝ) (p : Fin N × Fin 2) (c : ℂ)
    (A : HubbardOp N) (h : particleHole ε * electron p * (particleHole ε)ᴴ = c • A) :
    particleHole ε * (electron p)ᴴ * (particleHole ε)ᴴ = star c • Aᴴ := by
  have h' := congrArg conjTranspose h
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    conjTranspose_smul] at h'

private theorem conj_eq_of_intertwine {V A B : HubbardOp N} (hV : V ∈ unitary (HubbardOp N))
    (h : V * A = B * V) : V * A * Vᴴ = B := by
  rw [h, mul_assoc, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hV, mul_one]

/-- The up electrons only change their common sign. -/
theorem particleHole_conj_up (ε : Fin N → ℝ) (x : Fin N) :
    particleHole ε * electron (x, 0) * (particleHole ε)ᴴ = (-1 : ℂ) ^ N • electron (x, 0) := by
  refine conj_eq_of_intertwine (particleHole_mem_unitary ε) ?_
  rw [particleHole, prod_mul_other ε _ fun y _ e => zero_ne_one (Prod.mk.inj e).2,
    List.length_finRange, smul_mul_assoc]

/-- **The down electrons turn into holes**: `c_{x↓} → ε_x c†_{x↓}`, up to a common sign. -/
theorem particleHole_conj_down {ε : Fin N → ℝ} (hε : ∀ x, ε x = 1 ∨ ε x = -1) (x : Fin N) :
    particleHole ε * electron (x, 1) * (particleHole ε)ᴴ
      = (-((-1 : ℂ) ^ N * ε x)) • (electron (x, 1))ᴴ := by
  refine conj_eq_of_intertwine (particleHole_mem_unitary ε) ?_
  rw [particleHole, prod_mul_mode (hε x) _ (List.nodup_finRange N) (List.mem_finRange x),
    List.length_finRange, smul_mul_assoc]

private theorem neg_one_pow_mul_self (N : ℕ) : (-1 : ℂ) ^ N * (-1) ^ N = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

private theorem conj_hop_up (ε : Fin N → ℝ) (x y : Fin N) :
    particleHole ε * ((electron (x, 0))ᴴ * electron (y, 0)) * (particleHole ε)ᴴ
      = (electron (x, 0))ᴴ * electron (y, 0) := by
  rw [particleHole_conj_mul,
    particleHole_conj_create ε (x, 0) _ _ (particleHole_conj_up ε x), particleHole_conj_up,
    smul_mul_smul_comm, star_pow, star_neg, star_one, neg_one_pow_mul_self, one_smul]

private theorem conj_hop_down {ε : Fin N → ℝ} (hε : ∀ x, ε x = 1 ∨ ε x = -1) (x y : Fin N) :
    particleHole ε * ((electron (x, 1))ᴴ * electron (y, 1)) * (particleHole ε)ᴴ
      = ((ε x * ε y : ℝ) : ℂ) • (electron (x, 1) * (electron (y, 1))ᴴ) := by
  rw [particleHole_conj_mul,
    particleHole_conj_create ε (x, 1) _ _ (particleHole_conj_down hε x),
    particleHole_conj_down hε, conjTranspose_conjTranspose, smul_mul_smul_comm]
  congr 1
  rw [star_neg, star_mul', star_pow, star_neg, star_one, Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_mul]
  linear_combination ((ε x : ℂ) * ε y) * neg_one_pow_mul_self N

private theorem conj_sum {ι : Type*} (V : HubbardOp N) (s : Finset ι) (f : ι → HubbardOp N) :
    V * (∑ i ∈ s, f i) * Vᴴ = ∑ i ∈ s, V * f i * Vᴴ := by
  rw [Matrix.mul_sum, Matrix.sum_mul]

private theorem conj_smul (V A : HubbardOp N) (c : ℂ) : V * (c • A) * Vᴴ = c • (V * A * Vᴴ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

private theorem conj_kinetic {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm) {ε : Fin N → ℝ}
    (hb : IsBipartiteHopping t ε) :
    particleHole ε * kinetic t * (particleHole ε)ᴴ = kinetic t := by
  have hdown : ∀ x y, (t x y : ℂ)
      • (particleHole ε * ((electron (x, 1))ᴴ * electron (y, 1)) * (particleHole ε)ᴴ)
      = (t y x : ℂ) • ((electron (y, 1))ᴴ * electron (x, 1)) := by
    intro x y
    rw [conj_hop_down hb.sign, ht.apply x y]
    rcases eq_or_ne (t x y) 0 with h0 | h0
    · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
    have hxy : x ≠ y := by
      rintro rfl
      have := hb.hop x x h0
      nlinarith [mul_self_nonneg (ε x)]
    have h1 : electron (x, 1) * (electron (y, 1))ᴴ
        = -((electron (y, 1))ᴴ * electron (x, 1)) := by
      rw [isAnticommuting_electron.annihilate_mul_create,
        ite_eq_right fun e => hxy (Prod.mk.inj e).1, zero_sub]
    rw [hb.hop x y h0, h1, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, neg_neg]
  rw [kinetic_eq_sum, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
  simp only [Fin.sum_univ_two, sum_add_distrib]
  rw [Matrix.mul_add, Matrix.add_mul]
  simp only [conj_sum, conj_smul, conj_hop_up, hdown]
  congr 1
  exact sum_comm

private theorem conj_density_up (ε : Fin N → ℝ) (x : Fin N) :
    particleHole ε * density (x, 0) * (particleHole ε)ᴴ = density (x, 0) :=
  conj_hop_up ε x x

private theorem conj_density_down {ε : Fin N → ℝ} (hε : ∀ x, ε x = 1 ∨ ε x = -1) (x : Fin N) :
    particleHole ε * density (x, 1) * (particleHole ε)ᴴ = 1 - density (x, 1) := by
  have h : ε x * ε x = 1 := by
    rcases hε x with h | h <;> rw [h] <;> norm_num
  rw [density, conj_hop_down hε, h, Complex.ofReal_one, one_smul,
    isAnticommuting_electron.annihilate_mul_create, ite_eq_left rfl]

/-- **Attraction and repulsion are two views of the same model**: on a bipartite lattice the
particle-hole transformation of the down electrons takes `H_U` into `H_{-U} + U N_↑`. -/
theorem particleHole_conj_hubbard {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm) {ε : Fin N → ℝ}
    (hb : IsBipartiteHopping t ε) (U : ℝ) :
    particleHole ε * hubbard t U * (particleHole ε)ᴴ
      = hubbard t (-U) + (U : ℂ) • spinNumber 0 := by
  have hI : particleHole ε * interaction N * (particleHole ε)ᴴ
      = spinNumber 0 - interaction N := by
    simp only [interaction, spinNumber, Matrix.mul_sum, Matrix.sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [particleHole_conj_mul, conj_density_up, conj_density_down hb.sign, mul_sub,
      mul_one]
  rw [hubbard, hubbard, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    conj_kinetic ht hb, hI, Complex.ofReal_neg]
  module

end PhysicsMath.CondensedMatter.HubbardModel
