module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import PhysicsMath.CondensedMatter.GrapheneLayers.Strain
public import PhysicsMath.CondensedMatter.HoneycombModel.Majoranas
public import PhysicsMath.Mathematics.AnticommutingQuadratic

/-!
# The energies of the honeycomb model without flux

With `u = 1` on all links the Hamiltonian of the fermions is `i ∑ M_vw c_(v,0) c_(w,1)`, where `M`
is translation invariant. Its singular values are the numbers
`|J_x e^{iq₁} + J_y e^{iq₂} + J_z|` for the wave numbers `q` of the torus. Hence the eigenvalues
are exactly the numbers `∑_q ± |f(q)|`, and an excitation costs `2 |f(q)|`.

The statements are about the quadratic operator on the whole space of the fermions. “Without flux”
is here a name for `u = 1` on all links; the relation of the `u` to the fluxes `W_v` of `Fluxes` is
not proved.

## Physical assumptions
Those of `Lattice`.

## Main definitions
- `bondAmplitude J q`: the number `f(q)`
- `fluxFreeHamiltonian m J`

## Main results
- `majoranaHamiltonian_mul_of_gauge_one`: on the states with `u = 1` this is the Hamiltonian
- `map_singularValue_bondMatrix`
- `exists_fluxFree_eigenvector_iff`, `neg_sum_le_fluxFree`, `exists_fluxFree_excitation`

## Not covered
That the lowest energy is found without flux (Lieb's theorem), the projection on the physical
states and the parity of the fermions.

## References
- A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Phys. **321**, 2 (2006),
  doi 10.1016/j.aop.2005.10.005
- E. H. Lieb, *Flux phase of the half-filled band*, Phys. Rev. Lett. **73**, 2158 (1994),
  doi 10.1103/PhysRevLett.73.2158
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.HoneycombModel

open Matrix Finset Complex PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.GrapheneLayers
open scoped ComplexConjugate Polynomial

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-- `f(q) = J_x e^{iq₁} + J_y e^{iq₂} + J_z` at the wave number `q_i = 2π q.i / L_i`. -/
noncomputable def bondAmplitude (J : Fin 3 → ℝ) (q : Cell L₁ L₂) : ℂ :=
  strainedFactor (J 2) (J 0) (J 1) (2 * Real.pi * q.1.val / L₁) (2 * Real.pi * q.2.val / L₂)

/-- The matrix of the couplings between the two sublattices. -/
def bondMatrix (J : Fin 3 → ℝ) : Matrix (Cell L₁ L₂) (Cell L₁ L₂) ℝ :=
  Matrix.of fun v w => ∑ γ, if w = v + linkOffset γ then J γ else 0

/-- The plane wave of the wave number `q`. -/
noncomputable def planeWave (q v : Cell L₁ L₂) : ℂ :=
  ZMod.stdAddChar (q.1 * v.1) * ZMod.stdAddChar (q.2 * v.2)

private theorem planeWave_add (q v d : Cell L₁ L₂) :
    planeWave q (v + d) = planeWave q v * planeWave q d := by
  simp only [planeWave, Prod.fst_add, Prod.snd_add, mul_add, AddChar.map_add_eq_mul]
  ring

private theorem conj_planeWave (q v : Cell L₁ L₂) :
    conj (planeWave q v) = planeWave q (-v) := by
  simp only [planeWave, map_mul, Prod.fst_neg, Prod.snd_neg, mul_neg,
    AddChar.map_neg_eq_conj]

private theorem stdAddChar_eq_exp {L : ℕ} [NeZero L] (j : ZMod L) :
    ZMod.stdAddChar j = cexp ((2 * Real.pi * j.val / L : ℝ) * I) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  push_cast
  ring_nf

private theorem sum_bond_planeWave [Fact (1 < L₁)] [Fact (1 < L₂)] (J : Fin 3 → ℝ)
    (q : Cell L₁ L₂) :
    ∑ γ, (J γ : ℂ) * planeWave q (linkOffset γ) = bondAmplitude J q := by
  have h0 : planeWave q (linkOffset 0) = ZMod.stdAddChar q.1 := by
    simp [planeWave, linkOffset]
  have h1 : planeWave q (linkOffset 1) = ZMod.stdAddChar q.2 := by
    simp [planeWave, linkOffset]
  have h2 : planeWave q (linkOffset 2) = 1 := by
    simp [planeWave, linkOffset]
  rw [Fin.sum_univ_three, h0, h1, h2, stdAddChar_eq_exp, stdAddChar_eq_exp, bondAmplitude,
    strainedFactor]
  ring

private theorem sum_planeWave (p : Cell L₁ L₂) :
    ∑ v, planeWave p v = if p = 0 then ((L₁ : ℂ) * L₂) else 0 := by
  have h : ∀ (L : ℕ) [NeZero L] (a : ZMod L),
      ∑ x : ZMod L, ZMod.stdAddChar (a * x) = if a = 0 then (L : ℂ) else 0 := by
    intro L _ a
    simp only [mul_comm a]
    rw [AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar L), ZMod.card]
    push_cast
    rfl
  simp only [planeWave, Fintype.sum_prod_type, ← mul_sum, ← sum_mul, h]
  by_cases h1 : p.1 = 0 <;> by_cases h2 : p.2 = 0 <;> simp [h1, h2, Prod.ext_iff]

/-- The plane waves diagonalize `Mᵀ M`. -/
private theorem gram_mul_planeWaves [Fact (1 < L₁)] [Fact (1 < L₂)] (J : Fin 3 → ℝ) :
    ((bondMatrix (L₁ := L₁) (L₂ := L₂) J)ᴴ * bondMatrix J).map ofRealHom
        * Matrix.of (fun v q => planeWave q v)
      = Matrix.of (fun v q => planeWave q v)
        * diagonal fun q => ((‖bondAmplitude J q‖ ^ 2 : ℝ) : ℂ) := by
  set M : Matrix (Cell L₁ L₂) (Cell L₁ L₂) ℂ := (bondMatrix J).map ofRealHom with hM
  set U : Matrix (Cell L₁ L₂) (Cell L₁ L₂) ℂ := Matrix.of fun v q => planeWave q v with hU
  have hMU : M * U = U * diagonal fun q => bondAmplitude J q := by
    ext v q
    rw [mul_diagonal, Matrix.mul_apply]
    simp only [hM, hU, map_apply, of_apply, bondMatrix, map_sum, sum_mul]
    rw [sum_comm, ← sum_bond_planeWave, mul_sum]
    refine sum_congr rfl fun γ _ => ?_
    simp only [apply_ite ofRealHom, map_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      planeWave_add, ofRealHom_eq_coe]
    ring
  have hMtU : Mᵀ * U = U * diagonal fun q => conj (bondAmplitude J q) := by
    ext v q
    rw [mul_diagonal, Matrix.mul_apply, ← sum_bond_planeWave, map_sum, mul_sum]
    simp only [hM, hU, transpose_apply, map_apply, of_apply, bondMatrix, map_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun γ _ => ?_
    have h : ∀ w : Cell L₁ L₂, (v = w + linkOffset γ) = (w = v - linkOffset γ) := fun w =>
      propext ⟨fun e => (sub_eq_of_eq_add e).symm, fun e => by rw [e, sub_add_cancel]⟩
    simp only [h, apply_ite ofRealHom, map_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ,
      ite_true, map_mul, conj_ofReal, conj_planeWave, ofRealHom_eq_coe]
    rw [sub_eq_add_neg, planeWave_add]
    ring
  have hgram : ((bondMatrix (L₁ := L₁) (L₂ := L₂) J)ᴴ * bondMatrix J).map ofRealHom
      = Mᵀ * M := by
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.map_mul, hM, transpose_map]
  rw [hgram, Matrix.mul_assoc, hMU, ← Matrix.mul_assoc, hMtU, Matrix.mul_assoc,
    diagonal_mul_diagonal]
  refine congrArg _ (congrArg _ (funext fun q => ?_))
  rw [mul_comm, mul_conj, normSq_eq_norm_sq]

private theorem isUnit_planeWaves :
    IsUnit (Matrix.of fun v q : Cell L₁ L₂ => planeWave q v) := by
  set U : Matrix (Cell L₁ L₂) (Cell L₁ L₂) ℂ := Matrix.of fun v q => planeWave q v with hU
  have h : Uᴴ * U = ((L₁ : ℂ) * L₂) • 1 := by
    ext q p
    have hterm : ∀ v, conj (planeWave q v) * planeWave p v = planeWave (p - q) v := fun v => by
      rw [conj_planeWave]
      simp only [planeWave, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, sub_mul,
        mul_neg, sub_eq_add_neg (p.1 * v.1), sub_eq_add_neg (p.2 * v.2),
        AddChar.map_add_eq_mul]
      ring
    simp only [Matrix.mul_apply, conjTranspose_apply, hU, of_apply, star_def, hterm,
      sum_planeWave, sub_eq_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, eq_comm]
  have hN : ((L₁ : ℂ) * L₂) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne L₁)) (Nat.cast_ne_zero.2 (NeZero.ne L₂))
  refine (isUnit_iff_isUnit_det U).2 (isUnit_iff_ne_zero.2 fun h0 => ?_)
  have := congrArg det h
  rw [det_mul, h0, mul_zero, det_smul, det_one, mul_one] at this
  exact pow_ne_zero _ hN this.symm

private theorem roots_prod_X_sub {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    (∏ i, (Polynomial.X - Polynomial.C (a i))).roots = univ.val.map a := by
  rw [← Polynomial.roots_multiset_prod_X_sub_C (univ.val.map a), Multiset.map_map]
  rfl

/-- **The singular values of the couplings are the numbers `|f(q)|`**, with their
multiplicities. -/
theorem map_singularValue_bondMatrix [Fact (1 < L₁)] [Fact (1 < L₂)] (J : Fin 3 → ℝ) :
    univ.val.map (singularValue (bondMatrix (L₁ := L₁) (L₂ := L₂) J))
      = univ.val.map fun q : Cell L₁ L₂ => ‖bondAmplitude J q‖ := by
  set M := bondMatrix (L₁ := L₁) (L₂ := L₂) J with hM
  have hA : (Mᴴ * M).IsHermitian := isHermitian_conjTranspose_mul_self M
  obtain ⟨U, hU⟩ := isUnit_planeWaves (L₁ := L₁) (L₂ := L₂)
  set D : Matrix (Cell L₁ L₂) (Cell L₁ L₂) ℂ :=
    diagonal fun q => ((‖bondAmplitude J q‖ ^ 2 : ℝ) : ℂ) with hD
  have hconj : (Mᴴ * M).map ofRealHom = U.val * D * U⁻¹.val := by
    rw [hU, ← gram_mul_planeWaves J, ← hU, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.mul_one]
  have hchar : ∏ k, (Polynomial.X - Polynomial.C ((hA.eigenvalues k : ℝ) : ℂ))
      = ∏ q : Cell L₁ L₂, (Polynomial.X - Polynomial.C ((‖bondAmplitude J q‖ ^ 2 : ℝ) : ℂ)) := by
    have h : ((Mᴴ * M).map ofRealHom).charpoly = D.charpoly := by
      rw [hconj, coe_units_inv, charpoly_units_conj]
    rw [charpoly_map, hA.charpoly_eq, hD, charpoly_diagonal, Polynomial.map_prod] at h
    simpa only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RCLike.ofReal_real_eq_id,
      id_eq, ofRealHom_eq_coe] using h
  have hroots := congrArg Polynomial.roots hchar
  rw [roots_prod_X_sub, roots_prod_X_sub] at hroots
  have h := congrArg (Multiset.map fun z : ℂ => √z.re) hroots
  simp only [Multiset.map_map, Function.comp_def, ofReal_re, Real.sqrt_sq (norm_nonneg _)] at h
  exact h

/-- Two functions on a finite set that take every value equally often differ by a permutation. -/
private theorem exists_equiv_of_map_eq {ι β : Type*} [Fintype ι] {f g : ι → β}
    (h : univ.val.map f = univ.val.map g) : ∃ e : ι ≃ ι, ∀ i, g (e i) = f i := by
  classical
  have hcard : ∀ y, Fintype.card {i // f i = y} = Fintype.card {i // g i = y} := fun y => by
    have hc : ∀ k : ι → β, Fintype.card {i // k i = y} = (univ.val.map k).count y := fun k => by
      rw [Fintype.card_subtype, Multiset.count_map, card_def, filter_val]
      exact congrArg _ (Multiset.filter_congr fun _ _ => eq_comm)
    rw [hc, hc, h]
  exact ⟨Equiv.ofFiberEquiv fun y => Fintype.equivOfCardEq (hcard y),
    fun i => Equiv.ofFiberEquiv_map _ i⟩

/-! ### The spectrum -/

variable {m : Type*} [Fintype m] [DecidableEq m] {c : Site L₁ L₂ × Fin 4 → Matrix m m ℂ}

omit [NeZero L₁] [NeZero L₂] in
/-- The operators `c` of the two sublattices form a Clifford family. -/
theorem isCliffordFamily_sublattices (hm : IsMajoranaFamily c) (hh : ∀ x, (c x).IsHermitian) :
    IsCliffordFamily (Sum.elim (fun v => c ((v, 0), 3)) fun v => c ((v, 1), 3)) := by
  set e : Cell L₁ L₂ ⊕ Cell L₁ L₂ → Site L₁ L₂ × Fin 4 :=
    Sum.elim (fun v => ((v, 0), 3)) fun v => ((v, 1), 3) with he
  have hfun : (Sum.elim (fun v => c ((v, 0), 3)) fun v => c ((v, 1), 3)) = fun x => c (e x) := by
    funext x
    cases x <;> rfl
  have hinj : e.Injective := by
    rintro (v | v) (w | w) h <;> simp_all
  rw [hfun]
  refine ⟨fun x => hh _, fun x y => ?_⟩
  split_ifs with h
  · rw [h, hm.mul_self, one_add_one_eq_two]
  · rw [hm.anticomm _ _ (hinj.ne h), neg_add_cancel]

/-- **The Hamiltonian without flux**: `i ∑ J_γ c_(v,0) c_(v + d_γ, 1)`. -/
def fluxFreeHamiltonian (c : Site L₁ L₂ × Fin 4 → Matrix m m ℂ) (J : Fin 3 → ℝ) :
    Matrix m m ℂ :=
  I • ∑ γ, (J γ : ℂ) • ∑ v : Cell L₁ L₂, c ((v, 0), 3) * c ((v + linkOffset γ, 1), 3)

/-- On the states on which all `u` are `1`, the Hamiltonian of the spins written with the
fermions is the Hamiltonian without flux. -/
theorem majoranaHamiltonian_mul_of_gauge_one (hm : IsMajoranaFamily c) (J : Fin 3 → ℝ)
    {P : Matrix m m ℂ} (hP : ∀ γ v, gaugeBond c γ v * P = P) :
    majoranaHamiltonian c J * P = fluxFreeHamiltonian c J * P := by
  rw [majoranaHamiltonian_mul_of_gauge hm J (fun _ _ => 1) fun γ v => by rw [one_smul, hP]]
  simp only [one_smul, fluxFreeHamiltonian]

omit [DecidableEq m] in
private theorem fluxFreeHamiltonian_eq_biQuadratic (J : Fin 3 → ℝ) :
    fluxFreeHamiltonian c J = biQuadratic
      (Sum.elim (fun v => c ((v, 0), 3)) fun v => c ((v, 1), 3)) (bondMatrix J) := by
  rw [fluxFreeHamiltonian, biQuadratic]
  refine congrArg (I • ·) (Eq.symm ?_)
  simp only [bondMatrix, of_apply, Sum.elim_inl, Sum.elim_inr, ofReal_sum, sum_smul,
    apply_ite ofReal, ofReal_zero, ite_smul, zero_smul, smul_sum]
  calc _ = ∑ v : Cell L₁ L₂, ∑ γ, (J γ : ℂ)
        • (c ((v, 0), 3) * c ((v + linkOffset γ, 1), 3)) := by
        refine sum_congr rfl fun v _ => ?_
        rw [sum_comm]
        simp only [sum_ite_eq', mem_univ, ite_true]
    _ = _ := sum_comm

/-- **The eigenvalues without flux are exactly the numbers `∑_q ± |f(q)|`.** -/
theorem exists_fluxFree_eigenvector_iff [Fact (1 < L₁)] [Fact (1 < L₂)] [Nonempty m]
    (hm : IsMajoranaFamily c) (hh : ∀ x, (c x).IsHermitian) (J : Fin 3 → ℝ) (μ : ℂ) :
    (∃ ψ : m → ℂ, ψ ≠ 0 ∧ fluxFreeHamiltonian c J *ᵥ ψ = μ • ψ)
      ↔ ∃ ε : Cell L₁ L₂ → ℝ, (∀ q, ε q = 1 ∨ ε q = -1)
        ∧ μ = ((∑ q, ε q * ‖bondAmplitude J q‖ : ℝ) : ℂ) := by
  obtain ⟨P, b, h⟩ := exists_isModeDecomposition (isCliffordFamily_sublattices hm hh)
    (bondMatrix J)
  obtain ⟨e, he⟩ := exists_equiv_of_map_eq (map_singularValue_bondMatrix (L₁ := L₁) (L₂ := L₂) J)
  have hsum : ∀ ε : Cell L₁ L₂ → ℝ, ∑ k, ε (e k) * singularValue (bondMatrix J) k
      = ∑ q, ε q * ‖bondAmplitude J q‖ := fun ε => by
    simp only [← he]
    exact e.sum_comp fun q => ε q * ‖bondAmplitude J q‖
  rw [fluxFreeHamiltonian_eq_biQuadratic, h.exists_eigenvector_iff]
  constructor
  · rintro ⟨ε, hε, rfl⟩
    refine ⟨fun q => ε (e.symm q), fun q => hε _, ?_⟩
    rw [← hsum]
    simp only [e.symm_apply_apply]
  · rintro ⟨ε, hε, rfl⟩
    exact ⟨fun k => ε (e k), fun k => hε _, by rw [hsum]⟩

/-- **No energy lies below `-∑_q |f(q)|`.** -/
theorem neg_sum_le_fluxFree [Fact (1 < L₁)] [Fact (1 < L₂)] (hm : IsMajoranaFamily c)
    (hh : ∀ x, (c x).IsHermitian) (J : Fin 3 → ℝ) {E : ℝ} {ψ : m → ℂ} (h0 : ψ ≠ 0)
    (hE : fluxFreeHamiltonian c J *ᵥ ψ = (E : ℂ) • ψ) :
    -∑ q : Cell L₁ L₂, ‖bondAmplitude J q‖ ≤ E := by
  obtain ⟨P, b, h⟩ := exists_isModeDecomposition (isCliffordFamily_sublattices hm hh)
    (bondMatrix J)
  rw [fluxFreeHamiltonian_eq_biQuadratic] at hE
  have := h.neg_sum_le (singularValue_nonneg _) h0 hE
  rwa [sum_eq_multiset_sum, map_singularValue_bondMatrix, ← sum_eq_multiset_sum] at this

/-- **An excitation costs `2 |f(q)|`**: for every `q` there is an eigenstate of the energy
`2 |f(q)|` above the lowest one, `-∑_p |f(p)|`. -/
theorem exists_fluxFree_excitation [Fact (1 < L₁)] [Fact (1 < L₂)] [Nonempty m]
    (hm : IsMajoranaFamily c) (hh : ∀ x, (c x).IsHermitian) (J : Fin 3 → ℝ) (q : Cell L₁ L₂) :
    ∃ (E : ℝ) (ψ φ : m → ℂ), ψ ≠ 0 ∧ φ ≠ 0 ∧ fluxFreeHamiltonian c J *ᵥ ψ = (E : ℂ) • ψ
      ∧ fluxFreeHamiltonian c J *ᵥ φ = ((E + 2 * ‖bondAmplitude J q‖ : ℝ) : ℂ) • φ
      ∧ E = -∑ p : Cell L₁ L₂, ‖bondAmplitude J p‖ := by
  set A : Cell L₁ L₂ → ℝ := fun p => ‖bondAmplitude J p‖ with hA
  set ε : Cell L₁ L₂ → ℝ := Function.update (fun _ => -1) q 1 with hε
  have h1 := (exists_fluxFree_eigenvector_iff hm hh J ((-∑ p, A p : ℝ) : ℂ)).2
    ⟨fun _ => -1, fun _ => Or.inr rfl, by simp [hA, sum_neg_distrib]⟩
  have h2 := (exists_fluxFree_eigenvector_iff hm hh J ((∑ p, ε p * A p : ℝ) : ℂ)).2
    ⟨ε, fun p => by
      rcases eq_or_ne p q with rfl | hp
      · simp [hε]
      · simp [hε, hp], rfl⟩
  have hsum : ∑ p, ε p * A p = -∑ p, A p + 2 * A q := by
    have h : ∀ p, ε p * A p = -A p + if p = q then 2 * A q else 0 := fun p => by
      rcases eq_or_ne p q with rfl | hp
      · rw [hε, Function.update_self, ite_eq_left rfl]
        ring
      · rw [hε, Function.update_of_ne hp, ite_eq_right hp, neg_one_mul, add_zero]
    simp only [h, sum_add_distrib, sum_neg_distrib, sum_ite_eq', mem_univ, ite_true]
  obtain ⟨ψ, hψ0, hψ⟩ := h1
  obtain ⟨φ, hφ0, hφ⟩ := h2
  rw [hsum] at hφ
  exact ⟨_, ψ, φ, hψ0, hφ0, hψ, hφ, rfl⟩

end PhysicsMath.CondensedMatter.HoneycombModel
