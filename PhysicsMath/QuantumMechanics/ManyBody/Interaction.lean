module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.MetricSpace.Bounded
public import PhysicsMath.QuantumMechanics.ManyBody.Support

/-!
# Interactions and their locality

An *interaction* assigns to every set `Z` of sites a self-adjoint operator `Φ Z` supported on `Z`;
the Hamiltonian is `∑ Z, Φ Z`. The interaction describes a particular system: it is an input, not a
physical law. The sites carry a distance, any (pseudo)metric on the finite set `Λ`; this covers
chains, lattices of any dimension and graphs with their graph distance.

Locality of an interaction is the assumption of the Lieb–Robinson bound. It is the predicate
`IsLocal Φ μ s`: for every site `x`,

  `∑_{Z ∋ x} ‖Φ Z‖ |Z| e^{μ diam Z} ≤ s`.

Every finite lattice system satisfies it for some `s`; its content is that the constants `μ` and
`s` can be chosen **independently of the size of `Λ`**, see `Examples/`. It contains interactions
of finite range and interactions that decay exponentially fast enough.

## Not covered
- The infinite lattice and the thermodynamic limit: `Λ` is finite, only the constants are uniform.
- Unbounded interactions and bosonic sites: each site has a finite basis.
- Interactions that decay like a power of the distance.

## Main definitions
- `Interaction Q`: the interaction `Φ`
- `Interaction.hamiltonian`: `H = ∑ Z, Φ Z`
- `Interaction.IsLocal Φ μ s`: the locality condition
- `Interaction.ofTerms`: the interaction given by a family of local terms
- `Interaction.isLocal_ofTerms`: locality follows from the same bound on the terms

## References
- E. H. Lieb, D. W. Robinson, *The finite group velocity of quantum spin systems*,
  Commun. Math. Phys. 28, 251 (1972)
- M. B. Hastings, T. Koma, *Spectral gap and exponential decay of correlations*,
  Commun. Math. Phys. 265, 781 (2006)
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace PhysicsMath.QuantumMechanics.ManyBody

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]

/-- An interaction of a quantum lattice system. -/
structure Interaction (Q : Λ → Type*) [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)] where
  /-- The part of the Hamiltonian that couples the sites in `Z`. -/
  term : Finset Λ → Op Q
  /-- The term of `Z` acts on the sites in `Z` only. -/
  supported : ∀ Z, IsSupportedOn Z (term Z)
  /-- Each term is an observable. -/
  isSelfAdjoint : ∀ Z, IsSelfAdjoint (term Z)

namespace Interaction

/-- The Hamiltonian `H = ∑ Z, Φ Z`. -/
noncomputable def hamiltonian (Φ : Interaction Q) : selfAdjoint (Op Q) :=
  ⟨∑ Z, Φ.term Z, isSelfAdjoint_sum _ fun Z _ => Φ.isSelfAdjoint Z⟩

/-- The interaction `-Φ`, which generates the evolution backwards in time. -/
def neg (Φ : Interaction Q) : Interaction Q where
  term Z := -Φ.term Z
  supported Z := by simpa using (Φ.supported Z).smul (-1)
  isSelfAdjoint Z := (Φ.isSelfAdjoint Z).neg

/-- The Hamiltonian of `-Φ` is `-H`. -/
theorem hamiltonian_neg (Φ : Interaction Q) : Φ.neg.hamiltonian = -Φ.hamiltonian :=
  Subtype.ext (by simp [hamiltonian, neg])

variable [PseudoMetricSpace Λ]

/-- The weight `|Z| e^{μ diam Z}` of a set of sites: large sets and far-reaching sets count
more. -/
noncomputable def weight (μ : ℝ) (Z : Finset Λ) : ℝ :=
  Z.card * Real.exp (μ * Metric.diam (Z : Set Λ))

omit [Fintype Λ] [DecidableEq Λ] in
/-- The weight is nonnegative. -/
theorem weight_nonneg (μ : ℝ) (Z : Finset Λ) : 0 ≤ weight μ Z := by
  unfold weight
  positivity

/-- **Locality of an interaction** with decay rate `μ` and strength `s`: at every site `x`, the
terms that involve `x` have a total weighted norm at most `s`. -/
def IsLocal (Φ : Interaction Q) (μ s : ℝ) : Prop :=
  ∀ x, ∑ Z with x ∈ Z, ‖Φ.term Z‖ * weight μ Z ≤ s

/-- `-Φ` is as local as `Φ`. -/
theorem IsLocal.neg {Φ : Interaction Q} {μ s : ℝ} (h : Φ.IsLocal μ s) : Φ.neg.IsLocal μ s :=
  fun x => by simpa [Interaction.neg] using h x

/-- A sum of norms of a local interaction is nonnegative, so is its bound. -/
theorem IsLocal.nonneg {Φ : Interaction Q} {μ s : ℝ} (h : Φ.IsLocal μ s) (x : Λ) : 0 ≤ s :=
  (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (weight_nonneg _ _)).trans (h x)

section Terms

variable {K : Type*} [Fintype K]

/-- The interaction given by local terms `h k`, supported on `supp k`: the term of `Z` collects
all `h k` with `supp k = Z`. -/
noncomputable def ofTerms (supp : K → Finset Λ) (h : K → Op Q)
    (hs : ∀ k, IsSupportedOn (supp k) (h k)) (hsa : ∀ k, IsSelfAdjoint (h k)) : Interaction Q where
  term Z := ∑ k with supp k = Z, h k
  supported _ := .sum fun k hk => (mem_filter.1 hk).2 ▸ hs k
  isSelfAdjoint _ := isSelfAdjoint_sum _ fun k _ => hsa k

variable {supp : K → Finset Λ} {h : K → Op Q} {hs : ∀ k, IsSupportedOn (supp k) (h k)}
  {hsa : ∀ k, IsSelfAdjoint (h k)}

omit [PseudoMetricSpace Λ] in
/-- The Hamiltonian of `ofTerms` is the sum of all terms. -/
theorem hamiltonian_ofTerms :
    ((ofTerms supp h hs hsa).hamiltonian : Op Q) = ∑ k, h k :=
  sum_fiberwise univ supp h

/-- The interaction of the terms `h k` is local if the weighted norms of the terms that involve a
site add up to at most `s`. -/
theorem isLocal_ofTerms {μ s : ℝ}
    (hb : ∀ x, ∑ k with x ∈ supp k, ‖h k‖ * weight μ (supp k) ≤ s) :
    (ofTerms supp h hs hsa).IsLocal μ s := by
  intro x
  refine le_trans ?_ (hb x)
  rw [← sum_fiberwise_of_maps_to (t := univ.filter fun Z : Finset Λ => x ∈ Z) (g := supp)
    fun k hk => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hk).2⟩]
  refine sum_le_sum fun Z hZ => ?_
  have hfil : (univ.filter fun k => x ∈ supp k).filter (fun k => supp k = Z)
      = univ.filter fun k => supp k = Z := by
    ext k
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hk => hk ▸ (mem_filter.1 hZ).2
  rw [hfil]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (weight_nonneg _ _)).trans_eq ?_
  rw [sum_mul]
  exact sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]

end Terms

end Interaction

end PhysicsMath.QuantumMechanics.ManyBody
