module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import PhysicsMath.GaugeTheory.Lattice.Basic
public import PhysicsMath.Mathematics.AnchoredSets

/-!
# The area law at strong coupling

Suppose that some element `z` of the gauge group acts in the representation as a primitive `n`-th
root of unity `ω`, as the centre of `SU(N)`, of `ℤ_n` and of `U(1)` does. A *mod-`n` surface*
bounded by a path `C` is an assignment of numbers in `ℤ/n` to the plaquettes whose boundary is the
chain of `C`. If every such surface contains at least `A` plaquettes, then for small `β`

`|⟨W_C⟩| ≤ N · 2^(Δ |C|) · (2^(ℓ Δ) (e^(2β) - 1))^A`,

where every edge lies in at most `Δ` plaquettes and every plaquette has at most `ℓ` edges. The bound
does not depend on the size of the lattice.

The proof expands `∏_p (1 + f_p)`, where `f_p = exp (β (1 + Re tr ρ(U_p)/N)) - 1 ≥ 0`. The
plaquettes of a term that hang together with `C` are integrated against `W_C`; the others are
bounded by the partition function. The integral vanishes unless the former contain a surface,
because a suitable multiplication of the links by powers of `z` changes the loop by a phase and
leaves every plaquette unchanged.

## Physical assumptions
Those of `Lattice/Basic.lean`.

## Main definitions
- `chain`: a path as a `ℤ/n`-valued chain of edges
- `IsSurface`: a `ℤ/n`-valued chain of plaquettes bounded by a path

## Main results
- `integral_wilsonLoop_eq_zero`: without a surface the integral vanishes
- `norm_expectation_wilsonLoop_le`: the area law

## References
- K. G. Wilson, *Confinement of quarks*, Phys. Rev. D 10, 2445 (1974)
- K. Osterwalder, E. Seiler, *Gauge field theories on a lattice*, Ann. Phys. 110, 440 (1978)
- E. Seiler, *Gauge Theories as a Problem of Constructive Quantum Field Theory and Statistical
  Mechanics*, Lecture Notes in Physics 159 (1982)
-/

@[expose] public section

open Real MeasureTheory Matrix Finset PhysicsMath.Mathematics

namespace PhysicsMath.GaugeTheory.Lattice

variable {V E P G : Type*}

/-! ### Chains and surfaces -/

/-- The chain of a path: how often, with sign, it traverses each edge, modulo `n`. -/
def chain [DecidableEq E] (n : ℕ) (l : List (E × Bool)) : E → ZMod n :=
  (l.map fun s => Pi.single s.1 (if s.2 then 1 else -1)).sum

/-- `s` is a surface modulo `n` bounded by the path `C`. -/
def IsSurface [DecidableEq E] [Fintype P] (Λ : PlaquetteLattice V E P) (n : ℕ) (s : P → ZMod n)
    (C : List (E × Bool)) : Prop :=
  ∑ p, s p • chain n (Λ.boundary p) = chain n C

/-- The edges of a path, without orientation. -/
def pathSupport [DecidableEq E] (l : List (E × Bool)) : Finset E := (l.map Prod.fst).toFinset

theorem mem_pathSupport [DecidableEq E] {l : List (E × Bool)} {s : E × Bool} (hs : s ∈ l) :
    s.1 ∈ pathSupport l :=
  List.mem_toFinset.mpr (List.mem_map_of_mem hs)

theorem card_pathSupport_le [DecidableEq E] (l : List (E × Bool)) :
    (pathSupport l).card ≤ l.length :=
  (List.toFinset_card_le _).trans_eq (List.length_map ..)

theorem holonomy_eq_of_eqOn_pathSupport [Group G] [DecidableEq E] {U U' : E → G}
    {l : List (E × Bool)} (h : ∀ e ∈ pathSupport l, U e = U' e) :
    holonomy U l = holonomy U' l :=
  holonomy_congr fun _ hs => h _ (mem_pathSupport hs)

/-! ### A transformation by the centre -/

/-- Multiplying every link by a group element that acts as a phase `χ(δ_e)` multiplies the matrix
of a holonomy by the phase `χ` of its chain. -/
theorem repMatrix_holonomy_mul [Group G] [DecidableEq E] {N n : ℕ}
    {ρ : G →* unitaryGroup (Fin N) ℂ} (χ : AddChar (E → ZMod n) ℂ) {h : E → G}
    (hh : ∀ e, repMatrix ρ (h e) = χ (Pi.single e 1) • 1) (U : E → G) (l : List (E × Bool)) :
    repMatrix ρ (holonomy (fun e => h e * U e) l)
      = χ (chain n l) • repMatrix ρ (holonomy U l) := by
  have hne : ∀ x : E → ZMod n, χ x ≠ 0 := fun x h0 => by
    have h1 := χ.map_add_eq_mul x (-x)
    rw [add_neg_cancel, χ.map_zero_eq_one, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hinv : ∀ e, repMatrix ρ (h e)⁻¹ = χ (-Pi.single e 1) • 1 := fun e => by
    have h1 : repMatrix ρ (h e) * repMatrix ρ (h e)⁻¹ = 1 := by
      rw [← repMatrix_mul, mul_inv_cancel, repMatrix_one]
    rw [hh, smul_mul_assoc, one_mul] at h1
    rw [χ.map_neg_eq_inv, ← h1, inv_smul_smul₀ (hne _)]
  have hstep : ∀ s : E × Bool, repMatrix ρ (stepValue (fun e => h e * U e) s)
      = χ (Pi.single s.1 (if s.2 then 1 else -1)) • repMatrix ρ (stepValue U s) := by
    rintro ⟨e, _ | _⟩
    · simp only [stepValue, Bool.false_eq_true, ite_false, _root_.mul_inv_rev, repMatrix_mul,
        hinv, mul_smul_comm, mul_one, Pi.single_neg]
    · simp only [stepValue, ite_true, repMatrix_mul, hh, smul_mul_assoc, one_mul]
  induction l with
  | nil => simp [chain, χ.map_zero_eq_one]
  | cons s l ih =>
    have hc : chain n (s :: l) = Pi.single s.1 (if s.2 then 1 else -1) + chain n l := by
      simp [chain]
    rw [holonomy_cons, holonomy_cons, repMatrix_mul, repMatrix_mul, ih, hstep, hc,
      χ.map_add_eq_mul, smul_mul_smul_comm]

/-- If `C` bounds no surface made of the plaquettes in `S`, there are phases, realized by group
elements on the links, that change the loop and no plaquette of `S`. -/
theorem exists_addChar_of_not_isSurface [DecidableEq E] [Fintype E] [Fintype P]
    (Λ : PlaquetteLattice V E P) {n : ℕ} [NeZero n] (S : Finset P) (C : List (E × Bool))
    (h : ∀ s : P → ZMod n, (∀ p ∉ S, s p = 0) → ¬IsSurface Λ n s C) :
    ∃ χ : AddChar (E → ZMod n) ℂ,
      χ (chain n C) ≠ 1 ∧ ∀ p ∈ S, χ (chain n (Λ.boundary p)) = 1 := by
  classical
  let bd : (S → ZMod n) →+ (E → ZMod n) :=
    { toFun := fun s => ∑ p : S, s p • chain n (Λ.boundary p)
      map_zero' := by simp
      map_add' := fun a b => by simp [add_smul, sum_add_distrib] }
  have hC : (QuotientAddGroup.mk (chain n C) : (E → ZMod n) ⧸ bd.range) ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff]
    rintro ⟨s, hs⟩
    refine h (fun p => if hp : p ∈ S then s ⟨p, hp⟩ else 0) (fun p hp => dite_eq_right hp) ?_
    rw [IsSurface, ← hs, ← sum_subset (subset_univ S) fun p _ hp => by
      rw [dite_eq_right hp, zero_smul], ← sum_coe_sort S]
    exact sum_congr rfl fun p _ => by rw [dite_eq_left p.2]
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr hC
  refine ⟨ψ.compAddMonoidHom (QuotientAddGroup.mk' bd.range), hψ, fun p hp => ?_⟩
  have hmem : chain n (Λ.boundary p) ∈ bd.range := by
    refine ⟨Pi.single ⟨p, hp⟩ 1, ?_⟩
    change ∑ q : S, (Pi.single ⟨p, hp⟩ 1 : S → ZMod n) q • chain n (Λ.boundary q) = _
    rw [sum_eq_single ⟨p, hp⟩ (fun q _ hq => by rw [Pi.single_eq_of_ne hq, zero_smul])
      (fun h => absurd (mem_univ _) h), Pi.single_eq_same, one_smul]
  rw [AddChar.compAddMonoidHom_apply, QuotientAddGroup.mk'_apply,
    (QuotientAddGroup.eq_zero_iff _).mpr hmem, ψ.map_zero_eq_one]

section Analysis

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {N : ℕ} {ρ : G →* unitaryGroup (Fin N) ℂ} [DecidableEq E] [Fintype E] [Fintype P]
  (Λ : PlaquetteLattice V E P) {n : ℕ} [NeZero n] {z : G} {ω : ℂ}

/-- **The integral of the loop against plaquette functions that contain no surface vanishes.** -/
theorem integral_wilsonLoop_eq_zero (hω : IsPrimitiveRoot ω n) (hz : repMatrix ρ z = ω • 1)
    (S : Finset P) (C : List (E × Bool)) (φ : Matrix (Fin N) (Fin N) ℂ → ℝ)
    (h : ∀ s : P → ZMod n, (∀ p ∉ S, s p = 0) → ¬IsSurface Λ n s C) :
    ∫ U, (∏ p ∈ S, φ (repMatrix ρ (holonomy U (Λ.boundary p)))) • wilsonLoop ρ C U
      ∂haarPi G E = 0 := by
  obtain ⟨χ, hχC, hχS⟩ := exists_addChar_of_not_isSurface Λ S C h
  have hroot : ∀ e : E, ∃ k : ℕ, ω ^ k = χ (Pi.single e 1) := fun e => by
    have h1 : χ (Pi.single e 1) ^ n = 1 := by
      have h0 : n • (Pi.single e 1 : E → ZMod n) = 0 :=
        funext fun x => by simp [nsmul_eq_mul]
      rw [← χ.map_nsmul_eq_pow, h0, χ.map_zero_eq_one]
    obtain ⟨k, _, hk⟩ := hω.eq_pow_of_pow_eq_one h1
    exact ⟨k, hk⟩
  choose k hk using hroot
  have hh : ∀ e, repMatrix ρ (z ^ k e) = χ (Pi.single e 1) • 1 := fun e => by
    have hpow : repMatrix ρ (z ^ k e) = repMatrix ρ z ^ k e := by simp [repMatrix]
    rw [hpow, hz, smul_pow, one_pow, hk]
  set f : (E → G) → ℂ := fun U =>
    (∏ p ∈ S, φ (repMatrix ρ (holonomy U (Λ.boundary p)))) • wilsonLoop ρ C U with hf
  have htrans : ∀ U : E → G, f (fun e => z ^ k e * U e * 1) = χ (chain n C) * f U := fun U => by
    have h1 : ∀ p ∈ S, repMatrix ρ (holonomy (fun e => z ^ k e * U e) (Λ.boundary p))
        = repMatrix ρ (holonomy U (Λ.boundary p)) := fun p hp => by
      rw [repMatrix_holonomy_mul χ hh, hχS p hp, one_smul]
    have h2 : wilsonLoop ρ C (fun e => z ^ k e * U e) = χ (chain n C) * wilsonLoop ρ C U := by
      rw [wilsonLoop, character, repMatrix_holonomy_mul χ hh, trace_smul, smul_eq_mul,
        wilsonLoop, character]
    simp only [hf, mul_one]
    rw [prod_congr rfl fun p hp => congrArg φ (h1 p hp), h2, mul_smul_comm]
  have hI : χ (chain n C) * ∫ U, f U ∂haarPi G E = ∫ U, f U ∂haarPi G E := by
    rw [← integral_const_mul, ← integral_congr_ae (ae_of_all _ htrans)]
    exact integral_leftRight (fun e => z ^ k e) 1 f
  have h0 : (χ (chain n C) - 1) * ∫ U, f U ∂haarPi G E = 0 := by
    rw [sub_mul, one_mul, hI, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hχC)

end Analysis

/-! ### The expansion -/

section Expansion

variable [DecidableEq E] [DecidableEq P] [Fintype P] (Λ : PlaquetteLattice V E P)

/-- The plaquettes whose boundary uses the edge `e`. -/
def plaquettesAt (e : E) : Finset P := univ.filter fun p => e ∈ pathSupport (Λ.boundary p)

/-- Two plaquettes are adjacent if their boundaries share an edge. -/
def Adjacent (p q : P) : Prop :=
  ∃ e ∈ pathSupport (Λ.boundary p), e ∈ pathSupport (Λ.boundary q)

instance : DecidableRel (Adjacent Λ) := fun _ _ => by unfold Adjacent; infer_instance

/-- The plaquettes that touch the path `C`. -/
def touching (C : List (E × Bool)) : Finset P := (pathSupport C).biUnion (plaquettesAt Λ)

/-- The plaquettes that neither touch `C` nor belong or are adjacent to `S`. -/
def farFrom (C : List (E × Bool)) (S : Finset P) : Finset P :=
  univ.filter fun q => q ∉ touching Λ C ∧ q ∉ S ∧ ∀ p ∈ S, ¬Adjacent Λ p q

theorem card_touching_le {Δ : ℕ} (hΔ : ∀ e, (plaquettesAt Λ e).card ≤ Δ)
    (C : List (E × Bool)) : (touching Λ C).card ≤ Δ * C.length := by
  rw [mul_comm]
  exact card_biUnion_le.trans ((sum_le_card_nsmul _ _ Δ fun e _ => hΔ e).trans
    (Nat.mul_le_mul_right _ (card_pathSupport_le C)))

/-- **Resummation**: the sum over all sets of plaquettes, organized by the part that hangs together
with `C`; the other plaquettes are unrestricted among those far from that part. -/
theorem sum_powerset_eq_sum_anchored (C : List (E × Bool)) {M : Type*} [AddCommMonoid M]
    (g : Finset P → M) :
    ∑ S, g S
      = ∑ S₀ ∈ univ.filter (fun S₀ => anchoredPart (Adjacent Λ) (touching Λ C) S₀ = S₀),
          ∑ Q ∈ (farFrom Λ C S₀).powerset, g (S₀ ∪ Q) := by
  set core := anchoredPart (Adjacent Λ) (touching Λ C) with hcore
  rw [← sum_fiberwise_of_maps_to (s := univ) (g := core)
    (t := univ.filter fun S₀ => core S₀ = S₀) (fun S _ => by
      rw [mem_filter_univ, hcore, anchoredPart_anchoredPart])]
  refine sum_congr rfl fun S₀ hS₀ => ?_
  rw [mem_filter_univ] at hS₀
  have hdisj : ∀ Q ∈ (farFrom Λ C S₀).powerset, Disjoint S₀ Q := fun Q hQ =>
    disjoint_right.mpr fun q hq => (mem_filter.mp (mem_powerset.mp hQ hq)).2.2.1
  refine (sum_nbij (S₀ ∪ ·) (fun Q hQ => ?_) (fun Q hQ Q' hQ' h => ?_) (fun S hS => ?_)
    fun _ _ => rfl).symm
  · have hfar := fun q (hq : q ∈ Q) => (mem_filter.mp (mem_powerset.mp hQ hq)).2
    exact mem_filter.mpr ⟨mem_univ _, anchoredPart_union hS₀ (fun q hq => (hfar q hq).1)
      fun p hp q hq => (hfar q hq).2.2 p hp⟩
  · rw [← union_sdiff_cancel_left (hdisj Q hQ), ← union_sdiff_cancel_left (hdisj Q' hQ')]
    exact congrArg (· \ S₀) h
  · rw [coe_filter] at hS
    have hsub : S₀ ⊆ S := hS.2 ▸ anchoredPart_subset
    refine ⟨S \ S₀, mem_coe.mpr (mem_powerset.mpr fun q hq => ?_), union_sdiff_of_subset hsub⟩
    obtain ⟨hqS, hqS₀⟩ := mem_sdiff.mp hq
    refine mem_filter.mpr ⟨mem_univ _, fun hqF => hqS₀ ?_, hqS₀, fun p hp hadj => hqS₀ ?_⟩
    · rw [← hS.2]
      exact mem_anchoredPart.mpr (.root hqF hqS)
    · rw [← hS.2] at hp ⊢
      exact mem_anchoredPart.mpr (.step (mem_anchoredPart.mp hp) hqS hadj)

/-- The number of anchored sets, weighted with `t^|S|`. -/
theorem sum_anchored_le {Δ ℓ : ℕ} (hΔ : ∀ e, (plaquettesAt Λ e).card ≤ Δ)
    (hℓ : ∀ p, (Λ.boundary p).length ≤ ℓ) {t : ℝ} (ht : 0 ≤ t) (htD : t * 2 ^ (ℓ * Δ) ≤ 1)
    (C : List (E × Bool)) :
    ∑ S₀ ∈ univ.filter (fun S₀ => anchoredPart (Adjacent Λ) (touching Λ C) S₀ = S₀), t ^ S₀.card
      ≤ 2 ^ (Δ * C.length) := by
  classical
  have h := sum_pow_card_anchored_le (adj := Adjacent Λ)
    (N := fun p => (pathSupport (Λ.boundary p)).biUnion (plaquettesAt Λ)) (D := ℓ * Δ)
    (fun p q ⟨e, hp, hq⟩ => mem_biUnion.mpr ⟨e, hp, mem_filter.mpr ⟨mem_univ _, hq⟩⟩)
    (fun p => card_biUnion_le.trans ((sum_le_card_nsmul _ _ Δ fun e _ => hΔ e).trans
      (Nat.mul_le_mul_right _ ((card_pathSupport_le _).trans (hℓ p))))) ht htD univ (touching Λ C)
  rw [powerset_univ, inter_univ] at h
  exact h.trans (pow_le_pow_right₀ one_le_two (card_touching_le Λ hΔ C))

end Expansion

/-! ### The bound -/

section Bound

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {N : ℕ} {ρ : G →* unitaryGroup (Fin N) ℂ} [DecidableEq E] [DecidableEq P] [Fintype E]
  [Fintype P] (Λ : PlaquetteLattice V E P) {n : ℕ} [NeZero n] {z : G} {ω : ℂ} {β : ℝ}

/-- The part of a plaquette factor that exceeds one. -/
private noncomputable def excess (ρ : G →* unitaryGroup (Fin N) ℂ)
    (Λ : PlaquetteLattice V E P) (β : ℝ) (p : P) (U : E → G) : ℝ :=
  boltzmann ρ β (holonomy U (Λ.boundary p)) - 1

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompactSpace G]
  [DecidableEq E] [DecidableEq P] [Fintype E] [Fintype P] in
private theorem continuous_excess (hρ : Continuous ρ) (p : P) :
    Continuous (excess ρ Λ β p) :=
  ((continuous_boltzmann ρ hρ β).comp (continuous_holonomy _)).sub continuous_const

/-- The term of the expansion for the part `S₀` that hangs together with `C`. -/
private theorem norm_term_le (hω : IsPrimitiveRoot ω n)
    (hz : repMatrix ρ z = ω • 1) (hβ : 0 ≤ β) (C : List (E × Bool)) (S₀ : Finset P) {A : ℕ}
    (hA : ∀ s : P → ZMod n, IsSurface Λ n s C → A ≤ (univ.filter fun p => s p ≠ 0).card)
    {t : ℝ} (ht : 0 < t) (hu : exp (2 * β) - 1 ≤ t) :
    ‖∫ U, (∏ p ∈ S₀, excess ρ Λ β p U) • wilsonLoop ρ C U ∂haarPi G E‖
      ≤ N * ((exp (2 * β) - 1) / t) ^ A * t ^ S₀.card := by
  set u := exp (2 * β) - 1 with hudef
  have hu0 : 0 ≤ u := sub_nonneg.mpr (one_le_exp (by linarith))
  by_cases h : ∀ s : P → ZMod n, (∀ p ∉ S₀, s p = 0) → ¬IsSurface Λ n s C
  · have h0 := integral_wilsonLoop_eq_zero Λ hω hz S₀ C
      (fun M => exp (β * (1 + M.trace.re / N)) - 1) h
    simp only [excess, boltzmann, character]
    rw [h0, norm_zero]
    positivity
  push Not at h
  obtain ⟨s, hs, hsurf⟩ := h
  have hcard : A ≤ S₀.card := (hA s hsurf).trans <| card_le_card fun p hp => by
    by_contra hp'
    exact (mem_filter.mp hp).2 (hs p hp')
  have hexcess : ∀ p U, 0 ≤ excess ρ Λ β p U ∧ excess ρ Λ β p U ≤ u := fun p U =>
    ⟨sub_nonneg.mpr (one_le_boltzmann ρ hβ _), sub_le_sub_right (boltzmann_le ρ hβ _) _⟩
  have hpt : ∀ U : E → G, ‖(∏ p ∈ S₀, excess ρ Λ β p U) • wilsonLoop ρ C U‖
      ≤ u ^ S₀.card * N := fun U => by
    rw [norm_smul, norm_of_nonneg (prod_nonneg fun p _ => (hexcess p U).1), ← prod_const]
    exact mul_le_mul (prod_le_prod₀ (fun p _ => (hexcess p U).1) fun p _ => (hexcess p U).2)
      (norm_wilsonLoop_le ρ C U) (norm_nonneg _) (prod_nonneg fun _ _ => hu0)
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ hpt)).trans ?_
  have hsplit : u ^ S₀.card = (u / t) ^ S₀.card * t ^ S₀.card := by
    rw [← mul_pow, div_mul_cancel₀ _ ht.ne']
  rw [probReal_univ, mul_one, hsplit, mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (div_nonneg hu0 ht.le) ((div_le_one ht).mpr hu) hcard) N.cast_nonneg)
    (pow_nonneg ht.le _)

/-- The terms with the same part `S₀` add up to the integral for `S₀`, times the partition function
of the plaquettes far from it. -/
private theorem sum_far (hρ : Continuous ρ) (C : List (E × Bool)) (S₀ : Finset P) :
    ∑ Q ∈ (farFrom Λ C S₀).powerset,
        ∫ U, (∏ p ∈ S₀ ∪ Q, excess ρ Λ β p U) • wilsonLoop ρ C U ∂haarPi G E
      = (∫ U, (∏ p ∈ S₀, excess ρ Λ β p U) • wilsonLoop ρ C U ∂haarPi G E)
        * ∫ U, ((∏ q ∈ farFrom Λ C S₀, boltzmann ρ β (holonomy U (Λ.boundary q)) : ℝ) : ℂ)
          ∂haarPi G E := by
  have hint : ∀ S : Finset P, Integrable
      (fun U => (∏ p ∈ S, excess ρ Λ β p U) • wilsonLoop ρ C U) (haarPi G E) := fun S =>
    ((continuous_finsetProd _ fun p _ => continuous_excess Λ hρ p).smul
      (continuous_wilsonLoop ρ hρ C)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_finsetSum _ fun Q _ => hint _,
    ← integral_mul_of_dependsOn (fun e => e ∈ pathSupport C
      ∨ ∃ p ∈ S₀, e ∈ pathSupport (Λ.boundary p))]
  · refine integral_congr_ae (ae_of_all _ fun U => ?_)
    have hprod : ∀ Q ∈ (farFrom Λ C S₀).powerset,
        ∏ p ∈ S₀ ∪ Q, excess ρ Λ β p U
          = (∏ p ∈ S₀, excess ρ Λ β p U) * ∏ p ∈ Q, excess ρ Λ β p U := fun Q hQ =>
      prod_union (disjoint_right.mpr fun q hq =>
        (mem_filter.mp (mem_powerset.mp hQ hq)).2.2.1)
    have hfar : ∑ Q ∈ (farFrom Λ C S₀).powerset, ∏ p ∈ Q, excess ρ Λ β p U
        = ∏ q ∈ farFrom Λ C S₀, boltzmann ρ β (holonomy U (Λ.boundary q)) := by
      rw [← prod_one_add]
      exact prod_congr rfl fun q _ => add_sub_cancel _ _
    simp only
    rw [← sum_smul, sum_congr rfl hprod, ← mul_sum, hfar]
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring
  · intro U U' h
    have hC : wilsonLoop ρ C U = wilsonLoop ρ C U' :=
      congrArg (character ρ) (holonomy_eq_of_eqOn_pathSupport fun e he => h e (.inl he))
    rw [hC]
    refine congrArg (· • wilsonLoop ρ C U') (prod_congr rfl fun p hp => ?_)
    rw [excess, excess,
      holonomy_eq_of_eqOn_pathSupport fun e he => h e (.inr ⟨p, hp, he⟩)]
  · intro U U' h
    refine congrArg Complex.ofReal (prod_congr rfl fun q hq => ?_)
    obtain ⟨hqC, -, hadj⟩ := (mem_filter.mp hq).2
    refine congrArg _ (holonomy_eq_of_eqOn_pathSupport fun e he => h e ?_)
    rintro (heC | ⟨p, hp, hep⟩)
    · exact hqC (mem_biUnion.mpr ⟨e, heC, mem_filter.mpr ⟨mem_univ _, he⟩⟩)
    · exact hadj p hp ⟨e, hep, he⟩

omit [DecidableEq P] in
/-- **The area law at strong coupling.** If every mod-`n` surface bounded by `C` has at least `A`
plaquettes, the Wilson loop is exponentially small in `A`, uniformly in the size of the lattice. -/
theorem norm_expectation_wilsonLoop_le (hρ : Continuous ρ) (hω : IsPrimitiveRoot ω n)
    (hz : repMatrix ρ z = ω • 1) {Δ ℓ : ℕ} (hΔ : ∀ e, (plaquettesAt Λ e).card ≤ Δ)
    (hℓ : ∀ p, (Λ.boundary p).length ≤ ℓ) (hβ : 0 ≤ β)
    (hsmall : 2 ^ (ℓ * Δ) * (exp (2 * β) - 1) ≤ 1) (C : List (E × Bool)) {A : ℕ}
    (hA : ∀ s : P → ZMod n, IsSurface Λ n s C → A ≤ (univ.filter fun p => s p ≠ 0).card) :
    ‖expectation ρ Λ β (wilsonLoop ρ C)‖
      ≤ N * 2 ^ (Δ * C.length) * (2 ^ (ℓ * Δ) * (exp (2 * β) - 1)) ^ A := by
  classical
  set u := exp (2 * β) - 1 with hu
  set t : ℝ := (2 ^ (ℓ * Δ))⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have hut : u ≤ t := by
    rw [ht, ← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact hsmall
  have hq : u / t = 2 ^ (ℓ * Δ) * u := by rw [ht, div_inv_eq_mul, mul_comm]
  have hu0 : 0 ≤ u := sub_nonneg.mpr (one_le_exp (by linarith))
  have hZ := partition_pos Λ hρ β
  have hfar : ∀ S₀ : Finset P,
      ‖∫ U, ((∏ q ∈ farFrom Λ C S₀, boltzmann ρ β (holonomy U (Λ.boundary q)) : ℝ) : ℂ)
        ∂haarPi G E‖ ≤ partition ρ Λ β := fun S₀ => by
    have hc : Continuous fun U : E → G =>
        ∏ q ∈ farFrom Λ C S₀, boltzmann ρ β (holonomy U (Λ.boundary q)) :=
      continuous_finsetProd _ fun _ _ =>
        (continuous_boltzmann ρ hρ β).comp (continuous_holonomy _)
    rw [integral_complex_ofReal, Complex.norm_real, norm_of_nonneg
      (integral_nonneg fun U => prod_nonneg fun _ _ => (boltzmann_pos ρ _ _).le)]
    refine integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((continuous_weight ρ Λ hρ β).integrable_of_hasCompactSupport (.of_compactSpace _))
      fun U => ?_
    exact prod_le_prod_of_subset_of_one_le₀ (subset_univ _)
      (fun _ _ => (boltzmann_pos ρ _ _).le) fun _ _ _ => one_le_boltzmann ρ hβ _
  have hnum : ∫ U, weight ρ Λ β U • wilsonLoop ρ C U ∂haarPi G E
      = ∑ S : Finset P, ∫ U, (∏ p ∈ S, excess ρ Λ β p U) • wilsonLoop ρ C U ∂haarPi G E := by
    rw [← integral_finsetSum]
    · refine integral_congr_ae (ae_of_all _ fun U => ?_)
      simp only
      rw [← sum_smul, ← powerset_univ, ← prod_one_add, weight]
      simp only [excess, add_sub_cancel]
    · exact fun S _ => ((continuous_finsetProd _ fun p _ => continuous_excess Λ hρ p).smul
        (continuous_wilsonLoop ρ hρ C)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmain : ‖∫ U, weight ρ Λ β U • wilsonLoop ρ C U ∂haarPi G E‖
      ≤ partition ρ Λ β * (N * 2 ^ (Δ * C.length) * (u / t) ^ A) := by
    rw [hnum, sum_powerset_eq_sum_anchored Λ C]
    simp only [sum_far Λ hρ]
    refine (norm_sum_le _ _).trans ?_
    have hterm := fun S₀ => mul_le_mul (norm_term_le Λ hω hz hβ C S₀ hA ht0 hut) (hfar S₀)
      (norm_nonneg _) (mul_nonneg (mul_nonneg N.cast_nonneg
        (pow_nonneg (div_nonneg hu0 ht0.le) _)) (pow_nonneg ht0.le _))
    refine (sum_le_sum fun S₀ _ => (norm_mul_le _ _).trans (hterm S₀)).trans ?_
    rw [← sum_mul, ← mul_sum, mul_comm (partition ρ Λ β), mul_right_comm (N : ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ hZ.le
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg)
      (pow_nonneg (div_nonneg hu0 ht0.le) _)
    exact sum_anchored_le Λ hΔ hℓ ht0.le (by rw [ht, inv_mul_cancel₀ (by positivity)]) C
  rw [expectation, norm_smul, norm_inv, norm_of_nonneg hZ.le, inv_mul_le_iff₀ hZ, ← hq]
  exact hmain

end Bound

end PhysicsMath.GaugeTheory.Lattice
