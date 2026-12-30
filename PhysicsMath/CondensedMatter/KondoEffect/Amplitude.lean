module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import PhysicsMath.CondensedMatter.HubbardModel.Basic

/-!
# Scattering of one electron off an impurity in a Fermi sea, to second order

Levels `ε_q`, each for two spin directions, are filled for `q ∈ F`. An impurity with the states
`i : ι` scatters the electrons by

`V = ∑_{a,b} c†_a c_b ⊗ M_{ab}`,

where `a`, `b` run over the modes `(q, σ)` and `M_{ab}` acts on the impurity. An electron in the
mode `g` above the Fermi sea scatters into the mode `g'` of the same energy `E`. The first-order
amplitude is `⟨s'| M_{g'g} |s⟩`, and the second-order one, `⟨f| V (E_i - H₀)⁻¹ V |i⟩` with the sum
over the intermediate states of an energy different from that of `|i⟩`, is

`∑_{m, ε_m ≠ E} ⟨s'| (M_{g'm} M_{mg} if m is empty, M_{mg} M_{g'm} if m is filled) |s⟩ / (E - ε_m)`.

Either the electron passes through an empty mode, or an electron of a filled mode goes first: **the
order of the two impurity operators is opposite**. If they commute, the occupations drop out.

## Physical assumptions
Electrons are fermions (`HubbardModel/Basic.lean`). The Hamiltonian `H₀ + V` is an input that
describes the system; the second-order amplitude is that of the perturbation series, whose
convergence is not discussed.

## Main definitions
- `levelHamiltonian ε`, `scatteringOp M`, `reducedResolvent ε E₀`
- `scatteringState F g s`: the electron in the mode `g` above the Fermi sea, the impurity in `s`

## Main results
- `levelHamiltonian_mulVec_particle`: the initial state is an eigenstate of the band
- `first_order_amplitude`, `second_order_amplitude`

## References
- J. Kondo, *Resistance Minimum in Dilute Magnetic Alloys*, Prog. Theor. Phys. 32, 37 (1964)
-/

@[expose] public section

open Matrix Finset
open scoped Kronecker

namespace PhysicsMath.CondensedMatter.KondoEffect

open PhysicsMath.CondensedMatter.HubbardModel PhysicsMath.CondensedMatter.TopologicalChains

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : Fin n → ℝ} {F : Finset (Fin n)}
  {M : Fin n × Fin 2 → Fin n × Fin 2 → Matrix ι ι ℂ}

/-! ### The operators -/
/-- The energy of the electrons of the basis state `S` in the levels `ε`. -/
def levelEnergy (ε : Fin n → ℝ) (S : ModeSet n) : ℝ := ∑ j ∈ S, ε (finProdFinEquiv.symm j).1

/-- The Hamiltonian of the band, `∑_{qσ} ε_q c†_{qσ} c_{qσ}`. -/
def levelHamiltonian (ε : Fin n → ℝ) : HubbardOp n :=
  ∑ a : Fin n × Fin 2, (ε a.1 : ℂ) • density a

/-- The band Hamiltonian is diagonal in the occupation basis. -/
theorem levelHamiltonian_eq_diagonal (ε : Fin n → ℝ) :
    levelHamiltonian ε = diagonal fun S => (levelEnergy ε S : ℂ) := by
  have h : ∀ S : ModeSet n, levelEnergy ε S
      = ∑ a : Fin n × Fin 2, if mode a ∈ S then ε a.1 else 0 := by
    intro S
    rw [levelEnergy, ← univ_inter S, ← sum_ite_mem,
      ← finProdFinEquiv.sum_comp fun j => if j ∈ S then ε (finProdFinEquiv.symm j).1 else 0]
    exact sum_congr rfl fun a _ => by simp [mode]
  ext S T
  simp only [levelHamiltonian, density_eq_diagonal, Matrix.sum_apply, Matrix.smul_apply,
    diagonal_apply]
  split_ifs
  · rw [h S, Complex.ofReal_sum]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  · simp

/-- The scattering `∑_{ab} c†_a c_b ⊗ M_ab`. -/
def scatteringOp (M : Fin n × Fin 2 → Fin n × Fin 2 → Matrix ι ι ℂ) :
    Matrix (ModeSet n × ι) (ModeSet n × ι) ℂ :=
  ∑ a, ∑ b, ((electron a)ᴴ * electron b) ⊗ₖ M a b

/-- `(E₀ - H₀)⁻¹` on the states of an energy different from `E₀`, and `0` on the others. -/
noncomputable def reducedResolvent (ε : Fin n → ℝ) (E₀ : ℝ) :
    Matrix (ModeSet n × ι) (ModeSet n × ι) ℂ :=
  diagonal fun x => if levelEnergy ε x.1 = E₀ then 0 else ((E₀ - levelEnergy ε x.1 : ℝ) : ℂ)⁻¹

/-- The product of a state of the electrons and a state of the impurity. -/
def tensorKet (u : ModeSet n → ℂ) (w : ι → ℂ) : ModeSet n × ι → ℂ := fun x => u x.1 * w x.2

/-- An electron in the mode `g` above the Fermi sea of the levels `F`, and the impurity in the
state `s`. -/
def scatteringState (F : Finset (Fin n)) (g : Fin n × Fin 2) (s : ι) : ModeSet n × ι → ℂ :=
  tensorKet ((electron g)ᴴ *ᵥ occupationKet (pairedSet F)) (Pi.single s 1)

/-! ### Products -/
omit [DecidableEq ι] in
private theorem kronecker_mulVec_tensorKet (A : HubbardOp n) (B : Matrix ι ι ℂ)
    (u : ModeSet n → ℂ) (w : ι → ℂ) :
    (A ⊗ₖ B) *ᵥ tensorKet u w = tensorKet (A *ᵥ u) (B *ᵥ w) := by
  funext x
  simp only [mulVec, dotProduct, tensorKet, kroneckerMap_apply, Fintype.sum_prod_type,
    sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

omit [DecidableEq ι] in
private theorem scatteringOp_mulVec_tensorKet (u : ModeSet n → ℂ) (w : ι → ℂ) :
    scatteringOp M *ᵥ tensorKet u w
      = ∑ a, ∑ b, tensorKet (((electron a)ᴴ * electron b) *ᵥ u) (M a b *ᵥ w) := by
  simp only [scatteringOp, sum_mulVec, kronecker_mulVec_tensorKet]

private theorem star_tensorKet_single_dotProduct (u v : ModeSet n → ℂ) (s : ι) (w : ι → ℂ) :
    star (tensorKet u (Pi.single s 1)) ⬝ᵥ tensorKet v w = (star u ⬝ᵥ v) * w s := by
  simp only [dotProduct, tensorKet, Pi.star_apply, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_eq_single s]
  · rw [Pi.single_eq_same, mul_one, mul_assoc]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, mul_zero, star_zero, zero_mul]
  · simp

/-! ### The operators of two modes on basis states -/
private theorem annihilate_create_ket {a : Fin n × Fin 2} {S : ModeSet n} (h : mode a ∉ S) :
    electron a *ᵥ ((electron a)ᴴ *ᵥ occupationKet S) = occupationKet S := by
  rw [conjTranspose_electron_mulVec_ket, ite_eq_right h, mulVec_smul, electron_mulVec_ket,
    ite_eq_left (mem_insert_self _ _), erase_insert h, smul_smul, jwSign_insert_self,
    jwSign_mul_self, one_smul]

private theorem create_annihilate_ket {a : Fin n × Fin 2} {S : ModeSet n} (h : mode a ∈ S) :
    (electron a)ᴴ *ᵥ (electron a *ᵥ occupationKet S) = occupationKet S := by
  rw [electron_mulVec_ket, ite_eq_left h, mulVec_smul, conjTranspose_electron_mulVec_ket,
    ite_eq_right (notMem_erase _ _), insert_erase h, smul_smul, jwSign_erase_self,
    jwSign_mul_self, one_smul]

private theorem hop_ket (a b : Fin n × Fin 2) (S : ModeSet n) :
    ((electron a)ᴴ * electron b) *ᵥ occupationKet S
      = if mode b ∈ S ∧ mode a ∉ S.erase (mode b) then
          (jwSign (mode b) S * jwSign (mode a) (S.erase (mode b)))
            • occupationKet (insert (mode a) (S.erase (mode b)))
        else 0 := by
  rw [← mulVec_mulVec, electron_mulVec_ket]
  by_cases hb : mode b ∈ S
  swap
  · rw [ite_eq_right hb, mulVec_zero, ite_eq_right fun h => hb h.1]
  rw [ite_eq_left hb, mulVec_smul, conjTranspose_electron_mulVec_ket]
  by_cases ha : mode a ∈ S.erase (mode b)
  · rw [ite_eq_left ha, smul_zero, ite_eq_right fun h => h.2 ha]
  · rw [ite_eq_right ha, ite_eq_left ⟨hb, ha⟩, smul_smul]

/-- A hop changes the energy by the difference of the levels. -/
private theorem resolvent_hop (a b : Fin n × Fin 2) {S : ModeSet n} {E₀ : ℝ} (w : ι → ℂ) :
    reducedResolvent ε E₀ *ᵥ
        tensorKet (((electron a)ᴴ * electron b) *ᵥ occupationKet S) w
      = (if levelEnergy ε S + ε a.1 - ε b.1 = E₀ then 0
          else ((E₀ - (levelEnergy ε S + ε a.1 - ε b.1) : ℝ) : ℂ)⁻¹)
        • tensorKet (((electron a)ᴴ * electron b) *ᵥ occupationKet S) w := by
  funext x
  rw [reducedResolvent, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : tensorKet (((electron a)ᴴ * electron b) *ᵥ occupationKet S) w x = 0
  · rw [h, mul_zero, mul_zero]
  have hx : levelEnergy ε x.1 = levelEnergy ε S + ε a.1 - ε b.1 := by
    have h1 := left_ne_zero_of_mul h
    rw [hop_ket] at h1
    split_ifs at h1 with hc
    swap
    · exact absurd rfl h1
    have h2 : x.1 = insert (mode a) (S.erase (mode b)) := by
      by_contra hne
      exact h1 (by rw [Pi.smul_apply, occupationKet, Pi.single_eq_of_ne hne, smul_zero])
    have hmode : ∀ c : Fin n × Fin 2, ε (finProdFinEquiv.symm (mode c)).1 = ε c.1 := fun c => by
      rw [mode, Equiv.symm_apply_apply]
    rw [h2, levelEnergy, sum_insert hc.2, hmode, levelEnergy, ← add_sum_erase S _ hc.1, hmode]
    ring
  rw [hx]

private theorem levelEnergy_create {g : Fin n × Fin 2} {S : ModeSet n} (h : mode g ∉ S) :
    levelEnergy ε (insert (mode g) S) = levelEnergy ε S + ε g.1 := by
  rw [levelEnergy, sum_insert h, mode, Equiv.symm_apply_apply, add_comm, levelEnergy]

/-- The electrons of the initial state have the energy of the Fermi sea plus that of the
electron. -/
theorem levelHamiltonian_mulVec_particle {g : Fin n × Fin 2} (hg : g.1 ∉ F) :
    levelHamiltonian ε *ᵥ ((electron g)ᴴ *ᵥ occupationKet (pairedSet F))
      = ((levelEnergy ε (pairedSet F) + ε g.1 : ℝ) : ℂ)
        • ((electron g)ᴴ *ᵥ occupationKet (pairedSet F)) := by
  have h : mode g ∉ pairedSet F := by rwa [mode_mem_pairedSet]
  rw [conjTranspose_electron_mulVec_ket, ite_eq_right h, mulVec_smul,
    levelHamiltonian_eq_diagonal, occupationKet, diagonal_mulVec_single, mul_one,
    levelEnergy_create h]
  simp only [← Pi.single_smul, smul_eq_mul]
  congr 1
  ring

/-! ### The matrix elements of two hops -/
/-- A nonzero matrix element of a hop between basis states moves one electron. -/
private theorem of_ket_dotProduct_hop_ne_zero {a b : Fin n × Fin 2} {S T : ModeSet n}
    (h : star (occupationKet T) ⬝ᵥ (((electron a)ᴴ * electron b) *ᵥ occupationKet S) ≠ 0) :
    (∀ c, c ∈ S → c ∉ T → c = mode b) ∧ ∀ c, c ∈ T → c ∉ S → c = mode a := by
  rw [star_occupationKet_dotProduct, hop_ket] at h
  split_ifs at h with hc
  swap
  · exact absurd rfl h
  have hT : T = insert (mode a) (S.erase (mode b)) := by
    by_contra hne
    exact h (by rw [Pi.smul_apply, occupationKet, Pi.single_eq_of_ne hne, smul_zero])
  subst hT
  refine ⟨fun c hS hT => ?_, fun c hT hS => ?_⟩
  · by_contra hne
    exact hT (mem_insert_of_mem (mem_erase.2 ⟨hne, hS⟩))
  · exact (mem_insert.1 hT).resolve_right fun h => hS (mem_of_mem_erase h)

private theorem particle_eq {g : Fin n × Fin 2} (hg : g.1 ∉ F) :
    (electron g)ᴴ *ᵥ occupationKet (pairedSet F)
      = jwSign (mode g) (pairedSet F) • occupationKet (insert (mode g) (pairedSet F)) := by
  rw [conjTranspose_electron_mulVec_ket, ite_eq_right (by rwa [mode_mem_pairedSet])]

private theorem star_particle_dotProduct_self {g : Fin n × Fin 2} (hg : g.1 ∉ F) :
    star ((electron g)ᴴ *ᵥ occupationKet (pairedSet F))
      ⬝ᵥ ((electron g)ᴴ *ᵥ occupationKet (pairedSet F)) = 1 := by
  rw [particle_eq hg, star_smul, smul_dotProduct, dotProduct_smul, star_occupationKet_dotProduct,
    occupationKet, Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, star_jwSign,
    jwSign_mul_self]

/-- Two hops through an empty mode `c`, after which the electron of the mode `g` has moved on:
the only way is `g → c → g'`. -/
private theorem two_hop_particle {g' c : Fin n × Fin 2} (hg' : g'.1 ∉ F)
    (hcF : c.1 ∉ F) (hcg : c ≠ g') (a b : Fin n × Fin 2) :
    star ((electron g')ᴴ *ᵥ occupationKet (pairedSet F))
        ⬝ᵥ (((electron a)ᴴ * electron b) *ᵥ ((electron c)ᴴ *ᵥ occupationKet (pairedSet F)))
      = if a = g' ∧ b = c then 1 else 0 := by
  have hg'P : mode g' ∉ pairedSet F := by rwa [mode_mem_pairedSet]
  have hcP : mode c ∉ pairedSet F := by rwa [mode_mem_pairedSet]
  have hmode : ∀ x y : Fin n × Fin 2, mode x = mode y ↔ x = y := fun x y =>
    finProdFinEquiv.injective.eq_iff
  split_ifs with h
  · rw [h.1, h.2, ← mulVec_mulVec, annihilate_create_ket hcP,
      star_particle_dotProduct_self hg']
  by_contra hne
  rw [particle_eq hcF, particle_eq hg', mulVec_smul, dotProduct_smul, star_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul] at hne
  have hm := of_ket_dotProduct_hop_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
  have hb := hm.1 (mode c) (mem_insert_self _ _) (by
    rw [mem_insert, not_or]
    exact ⟨mt (hmode _ _).1 hcg, hcP⟩)
  have ha := hm.2 (mode g') (mem_insert_self _ _) (by
    rw [mem_insert, not_or]
    exact ⟨mt (hmode _ _).1 hcg.symm, hg'P⟩)
  exact h ⟨((hmode _ _).1 ha).symm, ((hmode _ _).1 hb).symm⟩

/-- Two hops that begin with an electron of a filled mode `d`, which goes into the empty mode
`c`: the only way is `d → c = g'`, then `g → d`, with the opposite sign. -/
private theorem two_hop_hole {g g' c d : Fin n × Fin 2} (hg : g.1 ∉ F) (hg' : g'.1 ∉ F)
    (hgg : g ≠ g') (hcd : c ≠ d) (hcg : c ≠ g) (hcF : c.1 ∉ F) (hdF : d.1 ∈ F)
    (a b : Fin n × Fin 2) :
    star ((electron g')ᴴ *ᵥ occupationKet (pairedSet F))
        ⬝ᵥ (((electron a)ᴴ * electron b) *ᵥ (((electron c)ᴴ * electron d)
          *ᵥ ((electron g)ᴴ *ᵥ occupationKet (pairedSet F))))
      = -if a = d ∧ b = g ∧ c = g' then 1 else 0 := by
  set P := pairedSet F with hP
  have hgP : mode g ∉ P := by rwa [hP, mode_mem_pairedSet]
  have hg'P : mode g' ∉ P := by rwa [hP, mode_mem_pairedSet]
  have hdP : mode d ∈ P := by rwa [hP, mode_mem_pairedSet]
  have hmode : ∀ x y : Fin n × Fin 2, mode x = mode y ↔ x = y := fun x y =>
    finProdFinEquiv.injective.eq_iff
  have hfe := particle_eq hg'
  have hie := particle_eq hg
  have hnorm := star_particle_dotProduct_self hg'
  rw [← hP] at hfe hie hnorm
  have hdg : d ≠ g := fun h => hg (h ▸ hdF)
  have hw : mode d ∈ insert (mode g) P ∧ mode c ∉ (insert (mode g) P).erase (mode d) := by
    refine ⟨mem_insert_of_mem hdP, fun h => ?_⟩
    rcases mem_insert.1 (mem_of_mem_erase h) with h | h
    · exact hcg ((hmode _ _).1 h)
    · exact hcF ((mode_mem_pairedSet c F).1 h)
  have hcP : mode c ∉ P := by rwa [hP, mode_mem_pairedSet]
  by_cases h : a = d ∧ b = g ∧ c = g'
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [ite_eq_left ⟨rfl, rfl, rfl⟩]
    set u := occupationKet P with hu
    have hbu : electron b *ᵥ (electron a *ᵥ u) = 0 := by
      rw [hu, electron_mulVec_ket a, ite_eq_left hdP, mulVec_smul, electron_mulVec_ket b,
        ite_eq_right fun h => hgP (mem_of_mem_erase h), smul_zero]
    have hnum : (electron a)ᴴ *ᵥ (electron a *ᵥ u) = u := create_annihilate_ket hdP
    have hgv : electron b *ᵥ ((electron b)ᴴ *ᵥ (electron a *ᵥ u)) = electron a *ᵥ u := by
      have h := congrArg (· *ᵥ (electron a *ᵥ u))
        (isAnticommuting_electron.annihilate_mul_create b b)
      simp only [ite_eq_left, sub_mulVec, one_mulVec, ← mulVec_mulVec] at h
      rw [h, hbu, mulVec_zero, sub_zero]
    have swap : ∀ (p q : Fin n × Fin 2), p ≠ q → ∀ v : ModeSet n → ℂ,
        electron p *ᵥ ((electron q)ᴴ *ᵥ v) = -((electron q)ᴴ *ᵥ (electron p *ᵥ v)) := by
      intro p q hpq v
      have h := congrArg (· *ᵥ v) (isAnticommuting_electron.annihilate_mul_create p q)
      simpa only [ite_eq_right hpq, zero_sub, neg_mulVec, ← mulVec_mulVec] using h
    have cc : ∀ (p q : Fin n × Fin 2) (v : ModeSet n → ℂ),
        (electron p)ᴴ *ᵥ ((electron q)ᴴ *ᵥ v) = -((electron q)ᴴ *ᵥ ((electron p)ᴴ *ᵥ v)) := by
      intro p q v
      have h := congrArg (· *ᵥ v) (eq_neg_of_add_eq_zero_left
        (isAnticommuting_electron.anticomm_conjTranspose p q))
      simpa only [neg_mulVec, ← mulVec_mulVec] using h
    have main : ((electron a)ᴴ * electron b) *ᵥ (((electron c)ᴴ * electron a)
        *ᵥ ((electron b)ᴴ *ᵥ u)) = -((electron c)ᴴ *ᵥ u) := by
      simp only [← mulVec_mulVec]
      rw [swap a b hdg, mulVec_neg, mulVec_neg, mulVec_neg, swap b c hgg, mulVec_neg, neg_neg,
        hgv, cc a c, hnum]
    rw [main, dotProduct_neg, hnorm]
  · rw [ite_eq_right h, neg_zero]
    by_contra hne
    rw [hie, mulVec_smul, hop_ket, ite_eq_left hw, hfe] at hne
    simp only [mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul] at hne
    have hm := of_ket_dotProduct_hop_ne_zero (right_ne_zero_of_mul
      (right_ne_zero_of_mul (right_ne_zero_of_mul hne)))
    have hgW : mode g ∈ insert (mode c) ((insert (mode g) P).erase (mode d)) :=
      mem_insert_of_mem (mem_erase.2 ⟨mt (hmode _ _).1 hdg.symm, mem_insert_self _ _⟩)
    have hgT : mode g ∉ insert (mode g') P := by
      rw [mem_insert, not_or]
      exact ⟨mt (hmode _ _).1 hgg, hgP⟩
    have hb := hm.1 _ hgW hgT
    have hdW : mode d ∉ insert (mode c) ((insert (mode g) P).erase (mode d)) := by
      rw [mem_insert, not_or]
      exact ⟨mt (hmode _ _).1 hcd.symm, notMem_erase _ _⟩
    have ha := hm.2 _ (mem_insert_of_mem hdP) hdW
    by_cases hcg'' : c = g'
    · exact h ⟨((hmode _ _).1 ha).symm, ((hmode _ _).1 hb).symm, hcg''⟩
    have hcT : mode c ∉ insert (mode g') P := by
      rw [mem_insert, not_or]
      exact ⟨mt (hmode _ _).1 hcg'', hcP⟩
    have hb' := hm.1 _ (mem_insert_self _ _) hcT
    exact hcg ((hmode _ _).1 (hb'.trans hb.symm))

/-- The matrix element of two hops from the mode `g` to the mode `g'`, for a first hop `d → c`
that changes the energy: the electron passes through an empty mode `c`, or an electron of a filled
mode `d` goes first, with the opposite sign. -/
private theorem two_hop_element {g g' c d : Fin n × Fin 2} (hg : g.1 ∉ F) (hg' : g'.1 ∉ F)
    (hgg : g ≠ g') (hcd : c ≠ d) (hcg : ε g'.1 = ε g.1) (hE : ε c.1 ≠ ε d.1)
    (a b : Fin n × Fin 2) :
    star ((electron g')ᴴ *ᵥ occupationKet (pairedSet F))
        ⬝ᵥ (((electron a)ᴴ * electron b) *ᵥ (((electron c)ᴴ * electron d)
          *ᵥ ((electron g)ᴴ *ᵥ occupationKet (pairedSet F))))
      = (if a = g' ∧ b = c then if d = g then if c.1 ∉ F then 1 else 0 else 0 else 0)
        - if a = d ∧ b = g then if c = g' then if d.1 ∈ F then 1 else 0 else 0 else 0 := by
  set P := pairedSet F with hP
  have hgP : mode g ∉ P := by rwa [hP, mode_mem_pairedSet]
  have hg'P : mode g' ∉ P := by rwa [hP, mode_mem_pairedSet]
  have hP' : ∀ x : Fin n × Fin 2, mode x ∈ P ↔ x.1 ∈ F := fun x => mode_mem_pairedSet x F
  have hmode : ∀ x y : Fin n × Fin 2, mode x = mode y ↔ x = y := fun x y =>
    finProdFinEquiv.injective.eq_iff
  have hie := particle_eq hg
  rw [← hP] at hie
  -- the first hop
  by_cases hw : mode d ∈ insert (mode g) P ∧ mode c ∉ (insert (mode g) P).erase (mode d)
  swap
  · have h0 : ((electron c)ᴴ * electron d) *ᵥ ((electron g)ᴴ *ᵥ occupationKet P) = 0 := by
      rw [hie, mulVec_smul, hop_ket, ite_eq_right hw, smul_zero]
    have z1 : (if d = g then if c.1 ∉ F then (1 : ℂ) else 0 else 0) = 0 := by
      split_ifs with h1 h2
      exacts [rfl, absurd ⟨h1 ▸ mem_insert_self _ _, fun h => by
        rcases mem_insert.1 (mem_of_mem_erase h) with h | h
        · exact hcd (((hmode _ _).1 h).trans h1.symm)
        · exact h2 ((hP' c).1 h)⟩ hw, rfl]
    have z2 : (if c = g' then if d.1 ∈ F then (1 : ℂ) else 0 else 0) = 0 := by
      split_ifs with h1 h2
      exacts [absurd ⟨mem_insert_of_mem ((hP' d).2 h2), fun h => by
        rw [h1] at h
        rcases mem_insert.1 (mem_of_mem_erase h) with h | h
        · exact hgg ((hmode _ _).1 h).symm
        · exact hg'P h⟩ hw, rfl, rfl]
    rw [h0, mulVec_zero, dotProduct_zero, z1, z2, ite_self, ite_self, sub_zero]
  have hcS : mode c ∉ insert (mode g) P := fun h =>
    hw.2 (mem_erase.2 ⟨mt (hmode _ _).1 hcd, h⟩)
  have hcg' : c ≠ g := fun h => hcS (h ▸ mem_insert_self _ _)
  have hcF : c.1 ∉ F := fun h => hcS (mem_insert_of_mem ((hP' c).2 h))
  rcases mem_insert.1 hw.1 with hdg | hdP
  · -- the electron passes through the empty mode `c`
    obtain rfl := (hmode _ _).1 hdg
    have hdF : d.1 ∉ F := hg
    have hcg'' : c ≠ g' := fun h => hE (by rw [h, hcg])
    have hfirst : ((electron c)ᴴ * electron d) *ᵥ ((electron d)ᴴ *ᵥ occupationKet P)
        = (electron c)ᴴ *ᵥ occupationKet P := by
      rw [← mulVec_mulVec, annihilate_create_ket hgP]
    have h2 : (if a = d ∧ b = d then if c = g' then if d.1 ∈ F then (1 : ℂ) else 0 else 0 else 0)
        = 0 := by simp [hdF]
    rw [hfirst, h2, sub_zero, ite_eq_left rfl, ite_eq_left hcF,
      two_hop_particle hg' hcF hcg'']
  · -- an electron of the filled mode `d` goes first
    have hdF : d.1 ∈ F := (hP' d).1 hdP
    have hdg : d ≠ g := fun h => hg (h ▸ hdF)
    have h1 : (if a = g' ∧ b = c then if d = g then if c.1 ∉ F then (1 : ℂ) else 0 else 0 else 0)
        = 0 := by simp [hdg]
    rw [h1, zero_sub, ite_eq_left hdF, two_hop_hole hg hg' hgg hcd hcg' hcF hdF]
    simp only [ite_and]

/-! ### The amplitudes -/
private theorem mulVec_mulVec_single (A B : Matrix ι ι ℂ) (s s' : ι) :
    (A *ᵥ (B *ᵥ Pi.single s 1)) s' = (A * B) s' s := by
  rw [mulVec_mulVec, mulVec_single_one, col_apply]

/-- **The first-order amplitude** of the scattering from the mode `g` into another mode `g'` is the
matrix element of the impurity operator. -/
theorem first_order_amplitude {g g' : Fin n × Fin 2} (hg : g.1 ∉ F) (hg' : g'.1 ∉ F)
    (hgg : g ≠ g') (s s' : ι) :
    star (scatteringState F g' s') ⬝ᵥ (scatteringOp M *ᵥ scatteringState F g s)
      = M g' g s' s := by
  set P := pairedSet F with hP
  have hgP : mode g ∉ P := by rwa [hP, mode_mem_pairedSet]
  have hg'P : mode g' ∉ P := by rwa [hP, mode_mem_pairedSet]
  have hmode : ∀ x y : Fin n × Fin 2, mode x = mode y ↔ x = y := fun x y =>
    finProdFinEquiv.injective.eq_iff
  have key : ∀ a b : Fin n × Fin 2,
      star ((electron g')ᴴ *ᵥ occupationKet P) ⬝ᵥ
          (((electron a)ᴴ * electron b) *ᵥ ((electron g)ᴴ *ᵥ occupationKet P))
        = if a = g' ∧ b = g then 1 else 0 := by
    intro a b
    split_ifs with h
    · rw [h.1, h.2, ← mulVec_mulVec, annihilate_create_ket hgP,
        star_particle_dotProduct_self hg']
    by_contra hne
    rw [particle_eq hg, particle_eq hg', mulVec_smul, dotProduct_smul, star_smul,
      smul_dotProduct, smul_eq_mul, smul_eq_mul] at hne
    have hm := of_ket_dotProduct_hop_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul hne))
    have hb := hm.1 (mode g) (mem_insert_self _ _) (by
      rw [mem_insert, not_or]
      exact ⟨mt (hmode _ _).1 hgg, hgP⟩)
    have ha := hm.2 (mode g') (mem_insert_self _ _) (by
      rw [mem_insert, not_or]
      exact ⟨mt (hmode _ _).1 hgg.symm, hg'P⟩)
    exact h ⟨((hmode _ _).1 ha).symm, ((hmode _ _).1 hb).symm⟩
  rw [scatteringState, scatteringState, scatteringOp_mulVec_tensorKet]
  simp only [dotProduct_sum, star_tensorKet_single_dotProduct, mulVec_single_one, col_apply,
    ← hP, key, ite_mul, one_mul, zero_mul, ite_and, sum_ite_irrel, sum_const_zero,
    sum_ite_eq', mem_univ, ite_true]

/-- **The second-order amplitude** of the scattering from the mode `g` into the mode `g'` of the
same energy. -/
theorem second_order_amplitude {g g' : Fin n × Fin 2} (hg : g.1 ∉ F) (hg' : g'.1 ∉ F)
    (hgg : g ≠ g') (hE : ε g'.1 = ε g.1) (s s' : ι) :
    star (scatteringState F g' s') ⬝ᵥ (scatteringOp M *ᵥ
        (reducedResolvent ε (levelEnergy ε (pairedSet F) + ε g.1) *ᵥ
          (scatteringOp M *ᵥ scatteringState F g s)))
      = ∑ m : Fin n × Fin 2, if ε m.1 = ε g.1 then 0
          else ((ε g.1 - ε m.1 : ℝ) : ℂ)⁻¹
            * (if m.1 ∈ F then M m g * M g' m else M g' m * M m g) s' s := by
  set P := pairedSet F with hP
  have hgP : mode g ∉ P := by rwa [hP, mode_mem_pairedSet]
  set G : Fin n × Fin 2 → Fin n × Fin 2 → ℂ := fun c d =>
    if ε c.1 = ε d.1 then 0 else ((ε d.1 - ε c.1 : ℝ) : ℂ)⁻¹ with hG
  set vi := (electron g)ᴴ *ᵥ occupationKet P with hvi
  set vf := (electron g')ᴴ *ᵥ occupationKet P with hvf
  -- the resolvent on the intermediate states
  have hres : reducedResolvent ε (levelEnergy ε P + ε g.1) *ᵥ
        (scatteringOp M *ᵥ scatteringState F g s)
      = ∑ c, ∑ d, G c d • tensorKet (((electron c)ᴴ * electron d) *ᵥ vi)
          (M c d *ᵥ Pi.single s 1) := by
    rw [scatteringState, scatteringOp_mulVec_tensorKet]
    simp only [mulVec_sum, ← hP, ← hvi]
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    have hsmul : ∀ (z : ℂ) (u : ModeSet n → ℂ) (w : ι → ℂ),
        tensorKet (z • u) w = z • tensorKet u w := fun z u w => by
      funext x
      simp only [tensorKet, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hvi, particle_eq hg, mulVec_smul, hsmul, mulVec_smul, resolvent_hop, smul_comm]
    congr 1
    simp only [← hP]
    have h1 : (levelEnergy ε (insert (mode g) P) + ε c.1 - ε d.1 = levelEnergy ε P + ε g.1)
        ↔ ε c.1 = ε d.1 := by
      rw [levelEnergy_create hgP]
      constructor <;> intro h <;> linarith
    have h2 : levelEnergy ε P + ε g.1 - (levelEnergy ε (insert (mode g) P) + ε c.1 - ε d.1)
        = ε d.1 - ε c.1 := by
      rw [levelEnergy_create hgP]
      ring
    simp only [h1, h2, hG]
  have hterm : ∀ c d, G c d * (∑ a, ∑ b,
        (star vf ⬝ᵥ (((electron a)ᴴ * electron b) *ᵥ (((electron c)ᴴ * electron d) *ᵥ vi)))
          * (M a b * M c d) s' s)
      = G c d * (if d = g then if c.1 ∉ F then (M g' c * M c g) s' s else 0 else 0)
        - G c d * (if c = g' then if d.1 ∈ F then (M d g * M g' d) s' s else 0 else 0) := by
    intro c d
    by_cases h : ε c.1 = ε d.1
    · simp only [hG, ite_eq_left h, zero_mul, sub_zero]
    have hcd : c ≠ d := fun e => h (by rw [e])
    rw [← mul_sub]
    congr 1
    simp only [hvi, hvf, hP, two_hop_element hg hg' hgg hcd hE h, sub_mul,
      sum_sub_distrib]
    congr 1
    · simp only [ite_and, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq',
        mem_univ, ite_true]
      split_ifs <;> simp_all
    · simp only [ite_and, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq',
        mem_univ, ite_true]
      split_ifs <;> simp_all
  have hsum : star (scatteringState F g' s') ⬝ᵥ (scatteringOp M *ᵥ
        (reducedResolvent ε (levelEnergy ε P + ε g.1) *ᵥ
          (scatteringOp M *ᵥ scatteringState F g s)))
      = ∑ c, ∑ d, G c d * ∑ a, ∑ b,
        (star vf ⬝ᵥ (((electron a)ᴴ * electron b) *ᵥ (((electron c)ᴴ * electron d) *ᵥ vi)))
          * (M a b * M c d) s' s := by
    rw [hres, scatteringState, ← hP, ← hvf]
    simp only [mulVec_sum, mulVec_smul, scatteringOp_mulVec_tensorKet, dotProduct_sum,
      dotProduct_smul, star_tensorKet_single_dotProduct, mulVec_mulVec_single, smul_eq_mul]
  rw [hsum]
  simp only [hterm, sum_sub_distrib]
  have h1 : ∑ c, ∑ d, G c d * (if d = g then if c.1 ∉ F then (M g' c * M c g) s' s else 0 else 0)
      = ∑ c, G c g * (if c.1 ∉ F then (M g' c * M c g) s' s else 0) := by
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have h2 : ∑ c, ∑ d, G c d * (if c = g' then if d.1 ∈ F then (M d g * M g' d) s' s else 0 else 0)
      = ∑ d, G g' d * (if d.1 ∈ F then (M d g * M g' d) s' s else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [h1, h2, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : ε m.1 = ε g.1
  · simp only [hG, hE, ite_eq_left h, ite_eq_left h.symm, zero_mul, sub_zero]
  have hg1 : G m g = ((ε g.1 - ε m.1 : ℝ) : ℂ)⁻¹ := ite_eq_right h
  have hg2 : G g' m = -((ε g.1 - ε m.1 : ℝ) : ℂ)⁻¹ := by
    have h' : ¬ε g'.1 = ε m.1 := fun e => h (e.symm.trans hE)
    simp only [hG, ite_eq_right h', hE, ← inv_neg, ← Complex.ofReal_neg, neg_sub]
  rw [hg1, hg2, ite_eq_right h]
  by_cases hm : m.1 ∈ F
  · rw [ite_eq_left hm, ite_eq_left hm, ite_eq_right (not_not.2 hm), mul_zero, zero_sub, neg_mul,
      neg_neg]
  · rw [ite_eq_right hm, ite_eq_right hm, ite_eq_left hm, mul_zero, sub_zero]

end PhysicsMath.CondensedMatter.KondoEffect
