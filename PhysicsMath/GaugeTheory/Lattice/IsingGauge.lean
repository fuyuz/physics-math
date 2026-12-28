module

public import Mathlib.Topology.Order.MonotoneConvergence
public import PhysicsMath.GaugeTheory.Lattice.Box
public import PhysicsMath.Mathematics.GriffithsInequalities

/-!
# The gauge theory of Ising spins

The gauge group `ℤ₂ = ℤˣ`: a spin `±1` on every edge, and the energy of a plaquette is given by the
product of its four spins (Wegner's model). Its Wilson loops are correlations of a ferromagnetic
spin system, so Griffiths' inequalities apply: they are nonnegative, they increase with `β` and
with the size of the lattice, and therefore have a limit in infinitely large boxes.

The duality with the Ising model in three dimensions and the perimeter law at weak coupling are not
proved here.

## Physical assumptions
Those of `Lattice/Basic.lean`.

## Main definitions
- `signRep`: the representation `u ↦ u` of `ℤ₂`
- `LatticeEmbedding`: one lattice as a part of another
- `boxEmbedding`: a box as a part of a larger box

## Main results
- `expectation_wilsonLoop_sign`: the Wilson loop as a correlation of the spins
- `expectation_wilsonLoop_mono`: it increases with `β`
- `expectation_wilsonLoop_le_of_embedding`: it increases with the lattice
- `exists_tendsto_wilsonLoop`: the limit of infinitely large boxes exists

## References
- F. J. Wegner, *Duality in generalized Ising models and phase transitions without local order
  parameters*, J. Math. Phys. 12, 2259 (1971)
- R. Balian, J. M. Drouffe, C. Itzykson, *Gauge fields on a lattice. II. Gauge-invariant Ising
  model*, Phys. Rev. D 11, 2098 (1975)
-/

@[expose] public section

open Real MeasureTheory Matrix Finset Filter Topology PhysicsMath.Mathematics

namespace PhysicsMath.GaugeTheory.Lattice

/-- The group `ℤ₂` with its discrete σ-algebra is a Borel space. -/
instance : BorelSpace ℤˣ := by
  have : MeasurableSingletonClass ℤˣ :=
    ⟨fun u => ⟨{(u : ℤ)}, MeasurableSet.singleton _, by
      ext v
      exact Units.val_inj⟩⟩
  exact ⟨by rw [borel_eq_top_of_discrete]; exact (MeasurableSpace.ext fun s =>
    ⟨fun _ => trivial, fun _ => (Set.toFinite s).measurableSet⟩)⟩

/-- The representation of `ℤ₂` by the numbers `±1`. -/
def signRep : ℤˣ →* unitaryGroup (Fin 1) ℂ where
  toFun u := ⟨(signValue u : ℂ) • 1, by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [mem_unitaryGroup_iff]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := by
    refine Subtype.ext ?_
    change (signValue (u * v) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      = ((signValue u : ℂ) • 1) * ((signValue v : ℂ) • 1)
    rw [smul_mul_smul_comm, one_mul, map_mul, Complex.ofReal_mul]

theorem repMatrix_signRep (u : ℤˣ) : repMatrix signRep u = (signValue u : ℂ) • 1 := rfl

theorem character_signRep (u : ℤˣ) : character signRep u = signValue u := by
  simp [character, repMatrix_signRep, trace_smul]

theorem continuous_signRep : Continuous signRep := continuous_of_discreteTopology

/-- The element `-1` acts as the primitive second root of unity, so the area law of
`AreaLaw.lean` applies with `n = 2`. -/
theorem repMatrix_signRep_neg_one : repMatrix signRep (-1) = (-1 : ℂ) • 1 := by
  simp [repMatrix_signRep]

theorem boltzmann_signRep (β : ℝ) (u : ℤˣ) :
    boltzmann signRep β u = exp β * exp (β * signValue u) := by
  rw [boltzmann, character_signRep, ← exp_add]
  congr 1
  simp
  ring

/-! ### Wilson loops as spin correlations -/

variable {V E P : Type*}

/-- The holonomy along a path as a character of the group of spin configurations. -/
def holonomyChar (l : List (E × Bool)) : (E → ℤˣ) →* ℤˣ where
  toFun U := holonomy U l
  map_one' := by
    induction l with
    | nil => simp
    | cons s l ih => simp [ih, stepValue]
  map_mul' U U' := by
    induction l with
    | nil => simp
    | cons s l ih =>
      simp only [holonomy_cons, ih]
      have h : stepValue (U * U') s = stepValue U s * stepValue U' s := by
        rcases s with ⟨e, _ | _⟩ <;> simp [stepValue, mul_comm]
      rw [h, mul_mul_mul_comm]

variable [Fintype E] [Fintype P] [DecidableEq E]

/-- **The Wilson loop is a correlation of a ferromagnetic spin system**, with the coupling `β` on
every plaquette. -/
theorem expectation_wilsonLoop_sign (Λ : PlaquetteLattice V E P) (β : ℝ)
    (C : List (E × Bool)) :
    expectation signRep Λ β (wilsonLoop signRep C)
      = (characterExpect (fun _ : P => β) (fun p => holonomyChar (Λ.boundary p))
          fun U => signValue (holonomyChar C U) : ℝ) := by
  set K : P → ℝ := fun _ => β with hK
  set χ : P → (E → ℤˣ) →* ℤˣ := fun p => holonomyChar (Λ.boundary p) with hχ
  have hw : ∀ U, weight signRep Λ β U = exp β ^ Fintype.card P * characterWeight K χ U :=
    fun U => by
      simp only [weight, boltzmann_signRep, prod_mul_distrib, prod_const, card_univ,
        characterWeight, exp_sum, hK, hχ, holonomyChar, MonoidHom.coe_mk, OneHom.coe_mk]
  have hc : exp β ^ Fintype.card P ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
  have hcard : (Fintype.card (E → ℤˣ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hZ : partition signRep Λ β = (Fintype.card (E → ℤˣ) : ℝ)⁻¹
      * (exp β ^ Fintype.card P * ∑ U, characterWeight K χ U) := by
    rw [partition, integral_haarPi_eq_sum, smul_eq_mul]
    simp only [hw, ← mul_sum]
  have hnum : ∫ U, weight signRep Λ β U • wilsonLoop signRep C U ∂haarPi ℤˣ E
      = (((Fintype.card (E → ℤˣ) : ℝ)⁻¹ * (exp β ^ Fintype.card P
        * ∑ U, signValue (holonomyChar C U) * characterWeight K χ U) : ℝ) : ℂ) := by
    rw [integral_haarPi_eq_sum, Complex.real_smul]
    simp only [hw, wilsonLoop, character_signRep, Complex.real_smul, holonomyChar,
      MonoidHom.coe_mk, OneHom.coe_mk, mul_sum]
    push_cast
    exact sum_congr rfl fun U _ => by ring
  rw [expectation, hnum, hZ, Complex.real_smul, ← Complex.ofReal_mul, characterExpect]
  congr 1
  have hS : ∑ U, characterWeight K χ U ≠ 0 := sum_characterWeight_pos.ne'
  field_simp

/-- **First Griffiths inequality**: Wilson loops are nonnegative. -/
theorem expectation_wilsonLoop_sign_nonneg (Λ : PlaquetteLattice V E P) {β : ℝ} (hβ : 0 ≤ β)
    (C : List (E × Bool)) : 0 ≤ (expectation signRep Λ β (wilsonLoop signRep C)).re := by
  rw [expectation_wilsonLoop_sign, Complex.ofReal_re]
  exact characterExpect_nonneg (fun _ => hβ) _

/-- **Second Griffiths inequality**: Wilson loops increase with `β`. -/
theorem expectation_wilsonLoop_mono (Λ : PlaquetteLattice V E P) {β β' : ℝ} (hβ : 0 ≤ β)
    (h : β ≤ β') (C : List (E × Bool)) :
    (expectation signRep Λ β (wilsonLoop signRep C)).re
      ≤ (expectation signRep Λ β' (wilsonLoop signRep C)).re := by
  simp only [expectation_wilsonLoop_sign, Complex.ofReal_re]
  exact characterExpect_mono (fun _ => hβ) (fun _ => h) _

theorem expectation_wilsonLoop_sign_le_one (Λ : PlaquetteLattice V E P) (β : ℝ)
    (C : List (E × Bool)) : (expectation signRep Λ β (wilsonLoop signRep C)).re ≤ 1 := by
  rw [expectation_wilsonLoop_sign, Complex.ofReal_re]
  refine (characterExpect_mono_fun (g := fun _ => 1) fun U => ?_).trans_eq
    (characterExpect_const 1)
  rcases signValue_eq_or (holonomyChar C U) with h | h <;> rw [h]
  norm_num

/-! ### Larger lattices -/

/-- `Λ` as a part of `Λ'`: injective maps of edges and plaquettes that respect the boundaries. -/
structure LatticeEmbedding {V' E' P' : Type*} (Λ : PlaquetteLattice V E P)
    (Λ' : PlaquetteLattice V' E' P') where
  /-- The edge of the larger lattice. -/
  edge : E → E'
  /-- The plaquette of the larger lattice. -/
  plaquette : P → P'
  edge_injective : Function.Injective edge
  plaquette_injective : Function.Injective plaquette
  /-- The boundaries agree. -/
  boundary_plaquette : ∀ p,
    Λ'.boundary (plaquette p) = (Λ.boundary p).map (Prod.map edge id)

/-- A path of the smaller lattice in the larger one. -/
def LatticeEmbedding.path {V' E' P' : Type*} {Λ : PlaquetteLattice V E P}
    {Λ' : PlaquetteLattice V' E' P'} (f : LatticeEmbedding Λ Λ') (l : List (E × Bool)) :
    List (E' × Bool) :=
  l.map (Prod.map f.edge id)

omit [Fintype E] [DecidableEq E] in
/-- The sum of a function that only depends on some of the spins. -/
private theorem sum_comp_injective {E' : Type*} [Fintype E] [Fintype E'] [DecidableEq E]
    [DecidableEq E'] {f : E → E'} (hf : Function.Injective f) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ F : (E → ℤˣ) → ℝ, ∑ U : E' → ℤˣ, F (U ∘ f) = c * ∑ U, F U := by
  classical
  set p : E' → Prop := fun e => e ∈ Set.range f with hp
  set g : E ≃ Subtype p := Equiv.ofInjective f hf
  refine ⟨Fintype.card ({e // ¬p e} → ℤˣ), Nat.cast_ne_zero.mpr Fintype.card_ne_zero,
    fun F => ?_⟩
  set h : (E' → ℤˣ) ≃ (E → ℤˣ) × ({e // ¬p e} → ℤˣ) :=
    (Equiv.piEquivPiSubtypeProd p fun _ => ℤˣ).trans
      ((g.symm.arrowCongr (Equiv.refl _)).prodCongr (Equiv.refl _)) with hh
  have hcomp : ∀ U : E' → ℤˣ, U ∘ f = (h U).1 := fun U => rfl
  simp only [hcomp]
  rw [Equiv.sum_comp h fun z => F z.1, Fintype.sum_prod_type]
  simp [mul_sum]

/-- **Wilson loops increase with the lattice**: a second consequence of Griffiths' second
inequality, since the smaller lattice is the larger one with some couplings switched off. -/
theorem expectation_wilsonLoop_le_of_embedding {V' E' P' : Type*} [Fintype E'] [Fintype P']
    [DecidableEq E'] {Λ : PlaquetteLattice V E P} {Λ' : PlaquetteLattice V' E' P'}
    (f : LatticeEmbedding Λ Λ') {β : ℝ} (hβ : 0 ≤ β) (C : List (E × Bool)) :
    (expectation signRep Λ β (wilsonLoop signRep C)).re
      ≤ (expectation signRep Λ' β (wilsonLoop signRep (f.path C))).re := by
  classical
  simp only [expectation_wilsonLoop_sign, Complex.ofReal_re]
  set K₀ : P' → ℝ := fun p' => if p' ∈ univ.image f.plaquette then β else 0 with hK₀
  have hK₀0 : ∀ p', 0 ≤ K₀ p' := fun p' => by
    rw [hK₀]
    dsimp only
    split_ifs
    exacts [hβ, le_rfl]
  have hK₀le : ∀ p', K₀ p' ≤ β := fun p' => by
    rw [hK₀]
    dsimp only
    split_ifs
    exacts [le_rfl, hβ]
  have hpath : ∀ (l : List (E × Bool)) (U : E' → ℤˣ),
      holonomyChar (f.path l) U = holonomyChar l (U ∘ f.edge) := fun l U => by
    simp only [holonomyChar, MonoidHom.coe_mk, OneHom.coe_mk, holonomy, LatticeEmbedding.path,
      List.map_map]
    rfl
  have hweight : ∀ U : E' → ℤˣ,
      characterWeight K₀ (fun p => holonomyChar (Λ'.boundary p)) U
        = characterWeight (fun _ : P => β) (fun p => holonomyChar (Λ.boundary p))
          (U ∘ f.edge) := fun U => by
    unfold characterWeight
    congr 1
    simp only [hK₀, ite_mul, zero_mul]
    rw [sum_ite_mem, univ_inter, sum_image fun p _ q _ h => f.plaquette_injective h]
    exact sum_congr rfl fun p _ => by
      rw [f.boundary_plaquette, ← LatticeEmbedding.path, hpath]
  refine le_trans (le_of_eq ?_) (characterExpect_mono hK₀0 hK₀le (holonomyChar (f.path C)))
  obtain ⟨c, hc, hsum⟩ := sum_comp_injective f.edge_injective
  unfold characterExpect
  simp only [hweight, hpath]
  rw [hsum fun U => signValue (holonomyChar C U)
      * characterWeight (fun _ : P => β) (fun p => holonomyChar (Λ.boundary p)) U,
    hsum (characterWeight (fun _ : P => β) fun p => holonomyChar (Λ.boundary p)),
    mul_div_mul_left _ _ hc]

/-! ### The limit of large boxes -/

namespace Box

variable {d L L' : ℕ} (s : Fin d → ℕ) (hs : ∀ i, s i + L ≤ L')

/-- The site `x + s` of the larger box. -/
def translate (x : Site d L) : Site d L' := fun i => ⟨x i + s i, by
  have := hs i
  omega⟩

theorem translate_injective : Function.Injective (translate s hs) := fun x y h =>
  funext fun i => Fin.ext <| by
    have := congrArg (fun z : Site d L' => (z i : ℕ)) h
    simp only [translate] at this
    omega

private theorem translate_shift (x : Site d L) (μ : Fin d) (h : (x μ : ℕ) < L) :
    shift (translate s hs x) μ = translate s hs (shift x μ) := by
  refine funext fun i => Fin.ext ?_
  have h' : (translate s hs x μ : ℕ) < L' := by
    have := hs μ
    simp only [translate]
    omega
  rcases eq_or_ne i μ with rfl | hi
  · rw [val_shift_apply_self _ h']
    simp only [translate, val_shift_apply_self x h]
    omega
  · simp only [translate, shift_apply_of_ne _ hi]

/-- The box of side `L`, moved by `s`, as a part of the box of side `L'`. -/
def boxEmbedding : LatticeEmbedding (boxLattice d L) (boxLattice d L') where
  edge e := ⟨(translate s hs e.1.1, e.1.2), by
    have h := e.2
    have := hs e.1.2
    simp only [translate]
    omega⟩
  plaquette p := ⟨(translate s hs p.1.1, p.1.2.1, p.1.2.2), p.2.1, by
    have h := p.2.2.1
    have := hs p.1.2.1
    simp only [translate]
    omega, by
    have h := p.2.2.2
    have := hs p.1.2.2
    simp only [translate]
    omega⟩
  edge_injective e e' h := by
    have h1 := congrArg (fun e : Edge d L' => e.1.1) h
    have h2 := congrArg (fun e : Edge d L' => e.1.2) h
    exact Subtype.ext (Prod.ext (translate_injective s hs h1) h2)
  plaquette_injective p p' h := by
    have h1 := congrArg (fun p : Plaquette d L' => p.1.1) h
    have h2 := congrArg (fun p : Plaquette d L' => p.1.2) h
    exact Subtype.ext (Prod.ext (translate_injective s hs h1) h2)
  boundary_plaquette p := by
    have h := shift_apply_lt p
    simp only [boxLattice, plaquetteBoundary, List.map_cons, List.map_nil, Prod.map, id_eq,
      translate_shift s hs p.1.1 _ p.2.2.1, translate_shift s hs p.1.1 _ p.2.2.2]

/-- **The thermodynamic limit of the Wilson loop** exists: for a path `C` in a box of side `L`,
the expectation value in the boxes of side `L + 2 n` around it converges as `n → ∞`. -/
theorem exists_tendsto_wilsonLoop {β : ℝ} (hβ : 0 ≤ β) (C : List (Edge d L × Bool)) :
    ∃ w : ℝ, Tendsto (fun n => (expectation signRep (boxLattice d (L + 2 * n)) β
      (wilsonLoop signRep ((boxEmbedding (fun _ => n) (L := L) (L' := L + 2 * n)
        fun _ => by omega).path C))).re) atTop (𝓝 w) := by
  refine ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => ?_)
    ⟨1, fun _ ⟨n, hn⟩ => hn ▸ expectation_wilsonLoop_sign_le_one _ _ _⟩⟩
  set f := boxEmbedding (d := d) (L := L + 2 * n) (L' := L + 2 * (n + 1)) (fun _ => 1)
    (fun _ => by omega) with hf
  refine (expectation_wilsonLoop_le_of_embedding f hβ _).trans_eq ?_
  have hpath : ∀ (h : ∀ _ : Fin d, n + L ≤ L + 2 * n)
      (h' : ∀ _ : Fin d, n + 1 + L ≤ L + 2 * (n + 1)),
      f.path ((boxEmbedding (fun _ => n) h).path C) = (boxEmbedding (fun _ => n + 1) h').path C := by
    intro h h'
    simp only [LatticeEmbedding.path, List.map_map]
    refine List.map_congr_left fun e _ => ?_
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun i => Fin.ext ?_) rfl)) rfl
    simp only [hf, boxEmbedding, translate, Function.comp_apply, Prod.map, id_eq]
    omega
  rw [hpath]

end Box

end PhysicsMath.GaugeTheory.Lattice
