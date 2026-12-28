module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PhysicsMath.Mathematics.CompactGroupHaar
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Gibbs

/-!
# Lattice gauge theory: gauge fields on the edges of a lattice

Wilson's model. A gauge field assigns an element `U_e` of a compact group `G` to every oriented edge
`e` of a finite lattice. The group acts on `ℂᴺ` through a continuous unitary representation `ρ`.
The holonomy `U_p` of a plaquette `p` is the ordered product of the `U_e` around its boundary, and
the Wilson action is `S(U) = ∑_p Re tr (1 - ρ(U_p))`.

## Physical assumptions
The group, the representation, the lattice and the action describe the system; they are inputs.
The state is the probability measure `exp (-(β/N) S(U)) ∏ dU_e / Z`, with `dU_e` the Haar
probability measure. This is the canonical distribution of statistical mechanics for the energy
`S` and the product Haar measure as reference measure, at inverse temperature `β/N`
(`isEquilibrium_wilson`). It therefore rests on the principle of maximum entropy of
`StatisticalMechanics/GrandCanonical/Postulates.lean`, and no further postulate is made here.

The reading of this measure as a Euclidean quantum field theory, with `β` the inverse coupling and
the Wilson loop as the probe of the energy of static charges, is the usual physical interpretation.
It is not derived here: no transfer matrix, Hilbert space or continuum limit is constructed.

## Main definitions
- `PlaquetteLattice`: edges between vertices, and plaquettes with a closed path as boundary
- `holonomy`, `gauge`: the ordered product along a path, and the gauge transformation
- `wilsonLoop`, `wilsonAction`, `boltzmann`, `expectation`

## Main results
- `holonomy_gauge`: the holonomy from `x` to `y` transforms as `g_x h g_y⁻¹`
- `wilsonLoop_gauge`, `wilsonAction_gauge`, `expectation_gauge`: gauge invariance
- `isEquilibrium_wilson`: the measure is the state of maximal entropy

## References
- K. G. Wilson, *Confinement of quarks*, Phys. Rev. D 10, 2445 (1974)
- J. B. Kogut, *An introduction to lattice gauge theory and spin systems*,
  Rev. Mod. Phys. 51, 659 (1979)
- E. Seiler, *Gauge Theories as a Problem of Constructive Quantum Field Theory and Statistical
  Mechanics*, Lecture Notes in Physics 159 (1982)
-/

@[expose] public section

open Real MeasureTheory Matrix PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics

namespace PhysicsMath.GaugeTheory.Lattice

variable {V E P G : Type*}

/-! ### Paths -/

section Paths

variable (src tgt : E → V)

/-- The vertex where the oriented edge `s` starts; `s.2 = false` means against the edge. -/
def stepSrc (s : E × Bool) : V := if s.2 then src s.1 else tgt s.1

/-- The vertex where the oriented edge `s` ends. -/
def stepTgt (s : E × Bool) : V := if s.2 then tgt s.1 else src s.1

/-- `l` is a path of oriented edges from `x` to `y`. -/
def IsPath : V → V → List (E × Bool) → Prop
  | x, y, [] => x = y
  | x, y, s :: l => stepSrc src tgt s = x ∧ IsPath (stepTgt src tgt s) y l

/-- A path may be concatenated with a path that starts where it ends. -/
theorem IsPath.append {x y w : V} {l l' : List (E × Bool)} (h : IsPath src tgt x y l)
    (h' : IsPath src tgt y w l') : IsPath src tgt x w (l ++ l') := by
  induction l generalizing x with
  | nil => cases h; exact h'
  | cons s l ih => exact ⟨h.1, ih h.2⟩

/-- The same path traversed backwards. -/
def reversePath (l : List (E × Bool)) : List (E × Bool) := (l.map fun s => (s.1, !s.2)).reverse

theorem IsPath.reverse {x y : V} {l : List (E × Bool)} (h : IsPath src tgt x y l) :
    IsPath src tgt y x (reversePath l) := by
  induction l generalizing x with
  | nil => cases h; rfl
  | cons s l ih =>
    obtain ⟨rfl, h⟩ := h
    have hs : IsPath src tgt (stepTgt src tgt s) (stepSrc src tgt s) [(s.1, !s.2)] := by
      rcases s with ⟨e, _ | _⟩ <;> exact ⟨rfl, rfl⟩
    simpa [reversePath] using (ih h).append src tgt hs

/-- A sequence of steps from `v 0` to `v n`. -/
theorem isPath_ofFn {n : ℕ} (v : ℕ → V) (f : Fin n → E × Bool)
    (hsrc : ∀ i : Fin n, stepSrc src tgt (f i) = v i)
    (htgt : ∀ i : Fin n, stepTgt src tgt (f i) = v (i + 1)) :
    IsPath src tgt (v 0) (v n) (List.ofFn f) := by
  induction n generalizing v with
  | zero => simp [IsPath]
  | succ n ih =>
    rw [List.ofFn_succ]
    refine ⟨hsrc 0, ?_⟩
    rw [htgt 0]
    exact ih (fun k => v (k + 1)) _ (fun i => hsrc i.succ) fun i => htgt i.succ

end Paths

/-- A finite two-dimensional lattice: oriented edges between vertices, and plaquettes whose
boundary is a closed path. Boxes and tori of `ℤ^d` are examples. -/
structure PlaquetteLattice (V E P : Type*) where
  /-- The initial vertex of an edge. -/
  src : E → V
  /-- The final vertex of an edge. -/
  tgt : E → V
  /-- The vertex where the boundary of a plaquette starts. -/
  base : P → V
  /-- The boundary of a plaquette as a path of oriented edges. -/
  boundary : P → List (E × Bool)
  /-- The boundary is closed. -/
  isPath_boundary : ∀ p, IsPath src tgt (base p) (base p) (boundary p)

/-! ### Holonomy and gauge transformations -/

section Holonomy

variable [Group G]

/-- The group element of the oriented edge `s`: `U_e`, or `U_e⁻¹` against the orientation. -/
def stepValue (U : E → G) (s : E × Bool) : G := if s.2 then U s.1 else (U s.1)⁻¹

/-- The ordered product of the gauge field along a path. -/
def holonomy (U : E → G) (l : List (E × Bool)) : G := (l.map (stepValue U)).prod

@[simp] theorem holonomy_nil (U : E → G) : holonomy U [] = 1 := by simp [holonomy]

@[simp] theorem holonomy_cons (U : E → G) (s : E × Bool) (l : List (E × Bool)) :
    holonomy U (s :: l) = stepValue U s * holonomy U l := by simp [holonomy]

theorem holonomy_append (U : E → G) (l l' : List (E × Bool)) :
    holonomy U (l ++ l') = holonomy U l * holonomy U l' := by simp [holonomy]

theorem holonomy_congr {U U' : E → G} {l : List (E × Bool)} (h : ∀ s ∈ l, U s.1 = U' s.1) :
    holonomy U l = holonomy U' l :=
  congrArg List.prod (List.map_congr_left fun s hs => by simp [stepValue, h s hs])

theorem continuous_holonomy [TopologicalSpace G] [IsTopologicalGroup G]
    (l : List (E × Bool)) : Continuous fun U : E → G => holonomy U l := by
  refine continuous_list_prod l fun s _ => ?_
  unfold stepValue
  split <;> fun_prop

theorem holonomy_reversePath (U : E → G) (l : List (E × Bool)) :
    holonomy U (reversePath l) = (holonomy U l)⁻¹ := by
  induction l with
  | nil => simp [reversePath]
  | cons s l ih =>
    have h : reversePath (s :: l) = reversePath l ++ [(s.1, !s.2)] := by simp [reversePath]
    have hs : stepValue U (s.1, !s.2) = (stepValue U s)⁻¹ := by
      rcases s with ⟨e, _ | _⟩ <;> simp [stepValue]
    rw [h, holonomy_append, ih, holonomy_cons, holonomy_cons, holonomy_nil, mul_one, hs,
      _root_.mul_inv_rev]

/-- The gauge transformation `U_e ↦ g_x U_e g_y⁻¹`, for an edge `e` from `x` to `y`. -/
def gauge (src tgt : E → V) (g : V → G) (U : E → G) (e : E) : G :=
  g (src e) * U e * (g (tgt e))⁻¹

/-- The holonomy along a path from `x` to `y` transforms as `g_x h g_y⁻¹`. -/
theorem holonomy_gauge {src tgt : E → V} (g : V → G) (U : E → G) {x y : V}
    {l : List (E × Bool)} (h : IsPath src tgt x y l) :
    holonomy (gauge src tgt g U) l = g x * holonomy U l * (g y)⁻¹ := by
  induction l generalizing x with
  | nil => cases h; simp
  | cons s l ih =>
    obtain ⟨rfl, h⟩ := h
    have hs : stepValue (gauge src tgt g U) s
        = g (stepSrc src tgt s) * stepValue U s * (g (stepTgt src tgt s))⁻¹ := by
      rcases s with ⟨e, _ | _⟩ <;> simp [stepValue, gauge, stepSrc, stepTgt, mul_assoc]
    rw [holonomy_cons, holonomy_cons, ih h, hs]
    group

end Holonomy

/-! ### The representation -/

section Representation

variable [Group G] {N : ℕ} (ρ : G →* unitaryGroup (Fin N) ℂ)

/-- The matrix that represents `g`. -/
def repMatrix (g : G) : Matrix (Fin N) (Fin N) ℂ := ρ g

@[simp] theorem repMatrix_one : repMatrix ρ 1 = 1 := by simp [repMatrix]

theorem repMatrix_mul (g h : G) : repMatrix ρ (g * h) = repMatrix ρ g * repMatrix ρ h := by
  simp [repMatrix]

/-- The character `tr ρ(g)`. -/
def character (g : G) : ℂ := (repMatrix ρ g).trace

/-- The character is a class function. -/
theorem character_conj (h g : G) : character ρ (h * g * h⁻¹) = character ρ g := by
  rw [character, repMatrix_mul, trace_mul_comm, ← repMatrix_mul, inv_mul_cancel_left, character]

theorem norm_character_le (g : G) : ‖character ρ g‖ ≤ N := by
  unfold character trace
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i, ‖(repMatrix ρ g).diag i‖ ≤ 1 := fun i =>
    entry_norm_bound_of_unitary (ρ g).2 i i
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i

theorem continuous_repMatrix [TopologicalSpace G] (hρ : Continuous ρ) :
    Continuous (repMatrix ρ) :=
  continuous_subtypeVal.comp hρ

theorem continuous_character [TopologicalSpace G] (hρ : Continuous ρ) :
    Continuous (character ρ) :=
  (continuous_repMatrix ρ hρ).matrix_trace

/-- The Wilson loop `W_C = tr ρ(U_C)` of the path `C`. -/
def wilsonLoop (C : List (E × Bool)) (U : E → G) : ℂ := character ρ (holonomy U C)

/-- **The Wilson loop of a closed path is gauge invariant.** -/
theorem wilsonLoop_gauge {src tgt : E → V} {x : V} {C : List (E × Bool)}
    (hC : IsPath src tgt x x C) (g : V → G) (U : E → G) :
    wilsonLoop ρ C (gauge src tgt g U) = wilsonLoop ρ C U := by
  rw [wilsonLoop, holonomy_gauge g U hC, character_conj, wilsonLoop]

theorem norm_wilsonLoop_le (C : List (E × Bool)) (U : E → G) : ‖wilsonLoop ρ C U‖ ≤ N :=
  norm_character_le ρ _

theorem continuous_wilsonLoop [TopologicalSpace G] [IsTopologicalGroup G] (hρ : Continuous ρ)
    (C : List (E × Bool)) : Continuous (wilsonLoop (E := E) ρ C) :=
  (continuous_character ρ hρ).comp (continuous_holonomy C)

/-! ### Action and Boltzmann factor -/

/-- The Boltzmann factor `exp (β (1 + Re tr ρ(g) / N))` of a plaquette with holonomy `g`. The
constant in the exponent cancels in expectation values; it makes the factor at least one for
`β ≥ 0`. -/
noncomputable def boltzmann (β : ℝ) (g : G) : ℝ := exp (β * (1 + (character ρ g).re / N))

theorem abs_re_character_div_le (g : G) : |(character ρ g).re / N| ≤ 1 := by
  rw [abs_div, Nat.abs_cast]
  exact div_le_one_of_le₀ ((Complex.abs_re_le_norm _).trans (norm_character_le ρ g))
    N.cast_nonneg

theorem boltzmann_pos (β : ℝ) (g : G) : 0 < boltzmann ρ β g := exp_pos _

theorem one_le_boltzmann {β : ℝ} (hβ : 0 ≤ β) (g : G) : 1 ≤ boltzmann ρ β g := by
  refine one_le_exp (mul_nonneg hβ ?_)
  linarith [(abs_le.mp (abs_re_character_div_le ρ g)).1]

theorem boltzmann_le {β : ℝ} (hβ : 0 ≤ β) (g : G) : boltzmann ρ β g ≤ exp (2 * β) := by
  refine exp_le_exp.mpr ?_
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left
    (by linarith [(abs_le.mp (abs_re_character_div_le ρ g)).2]) hβ

theorem boltzmann_conj (β : ℝ) (h g : G) : boltzmann ρ β (h * g * h⁻¹) = boltzmann ρ β g := by
  rw [boltzmann, character_conj, boltzmann]

theorem continuous_boltzmann [TopologicalSpace G] (hρ : Continuous ρ) (β : ℝ) :
    Continuous (boltzmann ρ β) := by
  have := continuous_character ρ hρ
  unfold boltzmann
  fun_prop

variable [Fintype P] (Λ : PlaquetteLattice V E P)

/-- **Wilson's action** `∑_p Re tr (1 - ρ(U_p))`. -/
def wilsonAction (U : E → G) : ℝ :=
  ∑ p, ((N : ℝ) - (character ρ (holonomy U (Λ.boundary p))).re)

/-- The product of the Boltzmann factors of all plaquettes. -/
noncomputable def weight (β : ℝ) (U : E → G) : ℝ :=
  ∏ p, boltzmann ρ β (holonomy U (Λ.boundary p))

theorem weight_pos (β : ℝ) (U : E → G) : 0 < weight ρ Λ β U :=
  Finset.prod_pos fun _ _ => boltzmann_pos ρ _ _

theorem continuous_weight [TopologicalSpace G] [IsTopologicalGroup G] (hρ : Continuous ρ)
    (β : ℝ) : Continuous (weight ρ Λ β) :=
  continuous_finsetProd _ fun _ _ => (continuous_boltzmann ρ hρ β).comp (continuous_holonomy _)

/-- The action is gauge invariant. -/
theorem wilsonAction_gauge (g : V → G) (U : E → G) :
    wilsonAction ρ Λ (gauge Λ.src Λ.tgt g U) = wilsonAction ρ Λ U :=
  Finset.sum_congr rfl fun p _ => by
    rw [holonomy_gauge g U (Λ.isPath_boundary p), character_conj]

theorem weight_gauge (β : ℝ) (g : V → G) (U : E → G) :
    weight ρ Λ β (gauge Λ.src Λ.tgt g U) = weight ρ Λ β U :=
  Finset.prod_congr rfl fun p _ => by
    rw [holonomy_gauge g U (Λ.isPath_boundary p), boltzmann_conj]

/-- The Boltzmann factors are the exponential of the action, up to a constant. -/
theorem weight_eq_exp (β : ℝ) (U : E → G) :
    weight ρ Λ β U = exp (∑ _p : P, β * (1 + (N : ℝ) / N))
      * exp (-(β / N) * wilsonAction ρ Λ U) := by
  rw [weight, wilsonAction, Finset.mul_sum, ← exp_add, ← Finset.sum_add_distrib, exp_sum]
  exact Finset.prod_congr rfl fun p _ => by rw [boltzmann]; congr 1; ring

end Representation

/-! ### The state -/

section State

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {N : ℕ} (ρ : G →* unitaryGroup (Fin N) ℂ) [Fintype E] [Fintype P] (Λ : PlaquetteLattice V E P)

/-- The partition function `Z = ∫ ∏_p exp (β (1 + Re tr ρ(U_p) / N)) ∏ dU_e`. -/
noncomputable def partition (β : ℝ) : ℝ := ∫ U, weight ρ Λ β U ∂haarPi G E

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The expectation value of the observable `f` in Wilson's measure. -/
noncomputable def expectation (β : ℝ) (f : (E → G) → F) : F :=
  (partition ρ Λ β)⁻¹ • ∫ U, weight ρ Λ β U • f U ∂haarPi G E

variable {ρ}

theorem partition_pos (hρ : Continuous ρ) (β : ℝ) : 0 < partition ρ Λ β := by
  have hc := continuous_weight ρ Λ hρ β
  have h : weight ρ Λ β = fun U => exp (∑ p, β * (1 + (character ρ
      (holonomy U (Λ.boundary p))).re / N)) := funext fun U => (exp_sum _ _).symm
  rw [partition, h]
  exact integral_exp_pos
    (h ▸ hc.integrable_of_hasCompactSupport (.of_compactSpace _))

/-- **Gauge invariance of the product Haar measure.** -/
theorem integral_gauge (src tgt : E → V) (g : V → G) (f : (E → G) → F) :
    ∫ U, f (gauge src tgt g U) ∂haarPi G E = ∫ U, f U ∂haarPi G E :=
  integral_leftRight (fun e => g (src e)) (fun e => (g (tgt e))⁻¹) f

/-- **Gauge invariance of the state.** -/
theorem expectation_gauge (β : ℝ) (g : V → G) (f : (E → G) → F) :
    expectation ρ Λ β (fun U => f (gauge Λ.src Λ.tgt g U)) = expectation ρ Λ β f := by
  unfold expectation
  congr 1
  rw [← integral_gauge Λ.src Λ.tgt g (fun U => weight ρ Λ β U • f U)]
  exact integral_congr_ae (ae_of_all _ fun U => by simp only [weight_gauge])

theorem isGibbsIntegrable_wilson (hρ : Continuous ρ) (β : ℝ) :
    GrandCanonical.IsGibbsIntegrable (haarPi G E) (wilsonAction ρ Λ) β := by
  have hS : Continuous (wilsonAction ρ Λ) := continuous_finsetSum _ fun p _ =>
    continuous_const.sub (Complex.continuous_re.comp
      ((continuous_character ρ hρ).comp (continuous_holonomy _)))
  exact ⟨Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _),
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)⟩

/-- **Wilson's measure is the canonical distribution**: the density
`exp (-(β/N) S) / Z` with respect to the product Haar measure has the largest entropy among all
states with its mean action. -/
theorem isEquilibrium_wilson (hρ : Continuous ρ) (β : ℝ) :
    GrandCanonical.IsEquilibrium (haarPi G E) (wilsonAction ρ Λ)
      (GrandCanonical.expectation (haarPi G E)
        (GrandCanonical.gibbsDensity (haarPi G E) (wilsonAction ρ Λ) (β / N))
        (wilsonAction ρ Λ))
      (GrandCanonical.gibbsDensity (haarPi G E) (wilsonAction ρ Λ) (β / N)) :=
  GrandCanonical.isEquilibrium_gibbsDensity (isGibbsIntegrable_wilson Λ hρ _)

omit [SecondCountableTopology G] in
/-- Expectation values are integrals against that density. -/
theorem expectation_eq_gibbsDensity (β : ℝ) (f : (E → G) → F) :
    expectation ρ Λ β f
      = ∫ U, GrandCanonical.gibbsDensity (haarPi G E) (wilsonAction ρ Λ) (β / N) U • f U
          ∂haarPi G E := by
  set c := exp (∑ _p : P, β * (1 + (N : ℝ) / N)) with hc
  have hZ : partition ρ Λ β
      = c * GrandCanonical.statePartitionFunction (haarPi G E) (wilsonAction ρ Λ) (β / N) := by
    rw [partition, GrandCanonical.statePartitionFunction, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun U => weight_eq_exp ρ Λ β U)
  rw [expectation, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [GrandCanonical.gibbsDensity, smul_smul, hZ, weight_eq_exp ρ Λ β U, ← hc]
  have hc0 : c ≠ 0 := hc ▸ (exp_pos _).ne'
  congr 1
  rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hc0, one_mul]
  exact (div_eq_inv_mul _ _).symm

end State

end PhysicsMath.GaugeTheory.Lattice
