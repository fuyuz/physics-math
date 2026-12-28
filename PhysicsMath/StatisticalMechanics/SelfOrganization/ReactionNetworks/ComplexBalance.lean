module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.BirchPoint
public import PhysicsMath.StatisticalMechanics.SelfOrganization.ReactionNetworks.Kinetics

/-!
# Complex balance excludes rhythms (Horn and Jackson)

A state is **complex balanced** if every complex is produced as fast as it is consumed, and
**detailed balanced** if every reaction has a reverse reaction that runs equally fast. If a network
has a positive complex balanced state `c*`, the free energy
`G(c) = ∑ (c (log (c/c*) - 1) + c*)` does not increase along solutions of the law of mass action,
and stands still only at complex balanced states. Hence no solution is periodic without being
constant, and every positive stoichiometric class contains exactly one positive stationary state.

## Physical assumptions
The law of mass action (`Postulates.lean`). `G` is, up to the factor `RT` and a constant, the free
energy of an ideal mixture; this reading is not used.

## Main definitions
- `Network.IsComplexBalanced`, `Network.IsDetailedBalanced`

## Main results
- `IsDetailedBalanced.isComplexBalanced`
- `ObeysMassAction.hasDerivWithinAt_freeEnergy`, `dissipation_nonpos`,
  `dissipation_eq_zero_iff`, `ObeysMassAction.antitoneOn_freeEnergy`
- `ObeysMassAction.eq_of_periodic`: **no periodic solutions**
- `existsUnique_complexBalanced_in_class`, `isComplexBalanced_of_massActionField_eq_zero`

## Not covered
Convergence to the complex balanced state (for general networks the Global Attractor Conjecture),
and the deficiency zero theorem.

## References
- F. Horn, R. Jackson, *General mass action kinetics*, Arch. Ration. Mech. Anal. **47**, 81 (1972)
- F. Horn, *Necessary and sufficient conditions for complex balancing in chemical kinetics*,
  Arch. Ration. Mech. Anal. **49**, 172 (1972)
-/

@[expose] public section

open Set Real

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

namespace Network

variable {σ ρ : Type*} [Fintype σ] [Fintype ρ] (N : Network σ ρ)

/-- **Complex balance**: for every complex `z`, the reactions that consume it run at the same total
rate as those that produce it. -/
def IsComplexBalanced (c : σ → ℝ) : Prop := by
  classical
  exact ∀ z : σ → ℕ, ∑ r with N.reactant r = z, N.massActionRate c r
    = ∑ r with N.product r = z, N.massActionRate c r

/-- **Detailed balance**: the reactions come in pairs of a reaction and its reverse, and in the
state `c` both run at the same rate. -/
def IsDetailedBalanced (c : σ → ℝ) : Prop :=
  ∃ e : ρ → ρ, Function.Involutive e ∧ ∀ r, N.reactant (e r) = N.product r ∧
    N.product (e r) = N.reactant r ∧ N.massActionRate c (e r) = N.massActionRate c r

variable {N} {c cs : σ → ℝ}

/-- Detailed balance implies complex balance. -/
theorem IsDetailedBalanced.isComplexBalanced (h : N.IsDetailedBalanced c) :
    N.IsComplexBalanced c := by
  classical
  obtain ⟨e, he, h⟩ := h
  intro z
  refine Finset.sum_nbij' e e (fun r hr => ?_) (fun r hr => ?_) (fun r _ => he r)
    (fun r _ => he r) (fun r _ => (h r).2.2.symm)
  · simp only [Finset.mem_univ, true_and, Finset.mem_filter] at hr ⊢
    rw [(h r).2.1, hr]
  · simp only [Finset.mem_univ, true_and, Finset.mem_filter] at hr ⊢
    rw [(h r).1, hr]

/-- Under complex balance, a sum of a function of the complexes over the reactions, weighted with
their rates, is the same for the reactants and the products. -/
theorem IsComplexBalanced.sum_eq (h : N.IsComplexBalanced cs) (f : (σ → ℕ) → ℝ) :
    ∑ r, N.massActionRate cs r * f (N.product r)
      = ∑ r, N.massActionRate cs r * f (N.reactant r) := by
  classical
  set Z : Finset (σ → ℕ) := Finset.univ.image N.reactant ∪ Finset.univ.image N.product with hZ
  have key : ∀ y : ρ → σ → ℕ, (∀ r, y r ∈ Z) → ∑ r, N.massActionRate cs r * f (y r)
      = ∑ z ∈ Z, (∑ r with y r = z, N.massActionRate cs r) * f z := fun y hy => by
    rw [← Finset.sum_fiberwise_of_maps_to fun r _ => hy r]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
  rw [key N.product fun r => by simp [hZ], key N.reactant fun r => by simp [hZ]]
  exact Finset.sum_congr rfl fun z _ => by rw [h z]

variable (N) in
/-- The product `∏ (c_s/c*_s)^{z_s}` of the relative concentrations in the complex `z`. -/
noncomputable def relativeMonomial (cs c : σ → ℝ) (z : σ → ℕ) : ℝ := ∏ s, (c s / cs s) ^ z s

omit [Fintype ρ] in
theorem massActionRate_eq_mul_relativeMonomial (hcs : ∀ s, 0 < cs s) (c : σ → ℝ) (r : ρ) :
    N.massActionRate c r = N.massActionRate cs r * relativeMonomial cs c (N.reactant r) := by
  rw [massActionRate, massActionRate, relativeMonomial, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [← mul_pow, mul_div_cancel₀ _ (hcs s).ne']

/-- Every species of the complex is present. -/
def Present (c : σ → ℝ) (z : σ → ℕ) : Prop := ∀ s, z s ≠ 0 → 0 < c s

theorem relativeMonomial_pos (hcs : ∀ s, 0 < cs s) {z : σ → ℕ} (h : Present c z) :
    0 < relativeMonomial cs c z := by
  refine Finset.prod_pos fun s _ => ?_
  by_cases hz : z s = 0
  · rw [hz, pow_zero]
    exact one_pos
  · exact pow_pos (div_pos (h s hz) (hcs s)) _

theorem relativeMonomial_eq_zero (hc : ∀ s, 0 ≤ c s) {z : σ → ℕ} (h : ¬Present c z) :
    relativeMonomial cs c z = 0 := by
  rw [Present, not_forall] at h
  obtain ⟨s, hs⟩ := h
  rw [Classical.not_imp] at hs
  refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
  rw [le_antisymm (not_lt.mp hs.2) (hc s), zero_div, zero_pow hs.1]

theorem log_relativeMonomial (hcs : ∀ s, 0 < cs s) {z : σ → ℕ} (h : Present c z) :
    log (relativeMonomial cs c z) = ∑ s, (z s : ℝ) * (log (c s) - log (cs s)) := by
  have hne : ∀ s ∈ Finset.univ, (c s / cs s) ^ z s ≠ 0 := fun s _ => by
    by_cases hz : z s = 0
    · rw [hz, pow_zero]
      exact one_ne_zero
    · exact pow_ne_zero _ (div_pos (h s hz) (hcs s)).ne'
  rw [relativeMonomial, log_prod hne]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hz : z s = 0
  · rw [hz, pow_zero, log_one, Nat.cast_zero, zero_mul]
  · rw [log_pow, log_div (h s hz).ne' (hcs s).ne']

variable (N) in
/-- The rate of change `∑ (dc_s/dt) log (c_s/c*_s)` of the free energy. -/
noncomputable def dissipation (cs c : σ → ℝ) : ℝ :=
  ∑ s, N.massActionField c s * (log (c s) - log (cs s))

theorem dissipation_eq_sum (cs c : σ → ℝ) : N.dissipation cs c = ∑ r, N.massActionRate c r
    * ∑ s, N.reactionVector r s * (log (c s) - log (cs s)) := by
  simp only [dissipation, massActionField, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem mul_log_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (log b - log a) ≤ b - a ∧ (a * (log b - log a) = b - a → a = b) := by
  have h1 : a * (log b - log a) = a * log (b / a) := by rw [log_div hb.ne' ha.ne']
  have h2 : b - a = a * (b / a - 1) := by
    rw [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one]
  rw [h1, h2]
  refine ⟨mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb ha)) ha.le, fun h => ?_⟩
  by_contra hab
  have hne : b / a ≠ 1 := fun h' => hab (by rw [(div_eq_one_iff_eq ha.ne').mp h'])
  exact (log_lt_sub_one_of_pos (div_pos hb ha) hne).ne (mul_left_cancel₀ ha.ne' h)

/-- The rate of the free energy is at most `0`, and it vanishes only if both complexes of every
reaction have the same relative concentrations. The state may lie on the boundary of the orthant,
if every reaction has either all or none of its complexes present. -/
theorem dissipation_nonpos_and (hcs : ∀ s, 0 < cs s) (hbal : N.IsComplexBalanced cs)
    (hc : ∀ s, 0 ≤ c s)
    (hcl : ∀ r, Present c (N.reactant r) ↔ Present c (N.product r)) :
    N.dissipation cs c ≤ 0 ∧ (N.dissipation cs c = 0 → ∀ r,
      relativeMonomial cs c (N.product r) = relativeMonomial cs c (N.reactant r)) := by
  set u := relativeMonomial cs c with hu
  set a := N.massActionRate cs with ha
  have ha0 : ∀ r, 0 < a r := fun r => N.massActionRate_pos fun s _ => hcs s
  have hterm : ∀ r, N.massActionRate c r
        * ∑ s, N.reactionVector r s * (log (c s) - log (cs s))
      ≤ a r * (u (N.product r) - u (N.reactant r)) ∧ (N.massActionRate c r
        * ∑ s, N.reactionVector r s * (log (c s) - log (cs s))
      = a r * (u (N.product r) - u (N.reactant r)) → u (N.product r) = u (N.reactant r)) := by
    intro r
    rw [N.massActionRate_eq_mul_relativeMonomial hcs c r, ← ha, ← hu, mul_assoc]
    by_cases h : Present c (N.reactant r)
    · have h' := (hcl r).mp h
      have hlog : ∑ s, N.reactionVector r s * (log (c s) - log (cs s))
          = log (u (N.product r)) - log (u (N.reactant r)) := by
        rw [hu, log_relativeMonomial hcs h', log_relativeMonomial hcs h, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ => by
          rw [reactionVector]
          ring
      have hl := mul_log_sub_le (relativeMonomial_pos hcs h) (relativeMonomial_pos hcs h')
      rw [hlog]
      exact ⟨mul_le_mul_of_nonneg_left hl.1 (ha0 r).le,
        fun e => (hl.2 (mul_left_cancel₀ (ha0 r).ne' e)).symm⟩
    · have h0 : u (N.reactant r) = 0 := relativeMonomial_eq_zero hc h
      have h1 : u (N.product r) = 0 := relativeMonomial_eq_zero hc fun h' => h ((hcl r).mpr h')
      rw [h0, h1, zero_mul, sub_zero, mul_zero]
      exact ⟨le_rfl, fun _ => rfl⟩
  have hzero : ∑ r, a r * (u (N.product r) - u (N.reactant r)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [ha, hbal.sum_eq u, sub_self]
  rw [dissipation_eq_sum]
  refine ⟨(Finset.sum_le_sum fun r _ => (hterm r).1).trans_eq hzero, fun h r => ?_⟩
  exact (hterm r).2 ((Finset.sum_eq_sum_iff_of_le fun r _ => (hterm r).1).mp
    (h.trans hzero.symm) r (Finset.mem_univ r))

/-- Equal relative concentrations on both sides of every reaction give a complex balanced state. -/
theorem isComplexBalanced_of_relativeMonomial (hcs : ∀ s, 0 < cs s) (hbal : N.IsComplexBalanced cs)
    (h : ∀ r, relativeMonomial cs c (N.product r) = relativeMonomial cs c (N.reactant r)) :
    N.IsComplexBalanced c := by
  classical
  intro z
  have h1 : ∑ r with N.reactant r = z, N.massActionRate c r
      = (∑ r with N.reactant r = z, N.massActionRate cs r) * relativeMonomial cs c z := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [N.massActionRate_eq_mul_relativeMonomial hcs c r, (Finset.mem_filter.mp hr).2]
  have h2 : ∑ r with N.product r = z, N.massActionRate c r
      = (∑ r with N.product r = z, N.massActionRate cs r) * relativeMonomial cs c z := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [N.massActionRate_eq_mul_relativeMonomial hcs c r, ← h r, (Finset.mem_filter.mp hr).2]
  rw [h1, h2, hbal z]

/-- A complex balanced state is stationary. -/
theorem IsComplexBalanced.massActionField_eq_zero (h : N.IsComplexBalanced c) :
    N.massActionField c = 0 := by
  funext s
  have h' := h.sum_eq fun z => (z s : ℝ)
  simp only [massActionField, reactionVector, mul_sub, Finset.sum_sub_distrib, h', sub_self,
    Pi.zero_apply]

/-- **The free energy does not increase**: `G' ≤ 0` in every positive state. -/
theorem dissipation_nonpos (hcs : ∀ s, 0 < cs s) (hbal : N.IsComplexBalanced cs)
    (hc : ∀ s, 0 < c s) : N.dissipation cs c ≤ 0 :=
  (dissipation_nonpos_and hcs hbal (fun s => (hc s).le)
    fun _ => iff_of_true (fun s _ => hc s) fun s _ => hc s).1

/-- **The free energy stands still only in complex balanced states.** -/
theorem dissipation_eq_zero_iff (hcs : ∀ s, 0 < cs s) (hbal : N.IsComplexBalanced cs)
    (hc : ∀ s, 0 < c s) : N.dissipation cs c = 0 ↔ N.IsComplexBalanced c := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact isComplexBalanced_of_relativeMonomial hcs hbal <|
      (dissipation_nonpos_and hcs hbal (fun s => (hc s).le)
        fun _ => iff_of_true (fun s _ => hc s) fun s _ => hc s).2 h
  · simp [dissipation, h.massActionField_eq_zero]

/-- In a network with a positive complex balanced state, every positive stationary state is complex
balanced. -/
theorem isComplexBalanced_of_massActionField_eq_zero (hcs : ∀ s, 0 < cs s)
    (hbal : N.IsComplexBalanced cs) (hc : ∀ s, 0 < c s) (h : N.massActionField c = 0) :
    N.IsComplexBalanced c :=
  (dissipation_eq_zero_iff hcs hbal hc).mp (by simp [dissipation, h])

/-- Positive complex balanced states are those with `log (c/c*)` orthogonal to the stoichiometric
subspace. -/
theorem isComplexBalanced_iff_orthogonal (hcs : ∀ s, 0 < cs s) (hbal : N.IsComplexBalanced cs)
    (hc : ∀ s, 0 < c s) : N.IsComplexBalanced c
      ↔ ∀ v ∈ N.stoichiometricSubspace, ∑ s, v s * (log (c s) - log (cs s)) = 0 := by
  have hp : ∀ z : σ → ℕ, Present c z := fun _ s _ => hc s
  constructor
  · intro h v hv
    have hu := (dissipation_nonpos_and hcs hbal (fun s => (hc s).le)
      fun _ => iff_of_true (hp _) (hp _)).2 ((dissipation_eq_zero_iff hcs hbal hc).mpr h)
    refine Submodule.span_induction (p := fun v _ => ∑ s, v s * (log (c s) - log (cs s)) = 0)
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨r, rfl⟩
      have h1 := congrArg log (hu r)
      rw [log_relativeMonomial hcs (hp _), log_relativeMonomial hcs (hp _), ← sub_eq_zero,
        ← Finset.sum_sub_distrib] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun s _ => by
        rw [reactionVector]
        ring
    · simp
    · intro x y _ _ hx hy
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
    · intro a x _ hx
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
  · intro h
    refine isComplexBalanced_of_relativeMonomial hcs hbal fun r => ?_
    refine log_injOn_pos (relativeMonomial_pos hcs (hp _)) (relativeMonomial_pos hcs (hp _)) ?_
    rw [log_relativeMonomial hcs (hp _), log_relativeMonomial hcs (hp _), ← sub_eq_zero,
      ← Finset.sum_sub_distrib, ← h _ (Submodule.subset_span (mem_range_self r))]
    exact Finset.sum_congr rfl fun s _ => by
      rw [reactionVector]
      ring

/-- **Horn and Jackson**: if there is a positive complex balanced state, then every positive
stoichiometric class contains exactly one positive complex balanced state. -/
theorem existsUnique_complexBalanced_in_class (hcs : ∀ s, 0 < cs s)
    (hbal : N.IsComplexBalanced cs) {c₀ : σ → ℝ} (hc₀ : ∀ s, 0 < c₀ s) :
    ∃! c : σ → ℝ, (∀ s, 0 < c s) ∧ c - c₀ ∈ N.stoichiometricSubspace ∧ N.IsComplexBalanced c := by
  refine (existsUnique_congr fun c => ?_).mp
    (existsUnique_birch hcs hc₀ N.stoichiometricSubspace)
  refine and_congr_right fun hc => and_congr_right fun _ => ?_
  exact (isComplexBalanced_iff_orthogonal hcs hbal hc).symm

/-! ### Along solutions -/

namespace ObeysMassAction

variable {x : ℝ → σ → ℝ}

/-- The rate of the free energy along a solution in which every species is either always absent or
always present. -/
private theorem hasDerivWithinAt_relEntropy (hx : N.ObeysMassAction x)
    (hsp : ∀ u, (∀ t ∈ Ici (0 : ℝ), x t u = 0) ∨ ∀ t ∈ Ici (0 : ℝ), 0 < x t u) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ => relEntropy cs (x τ)) (N.dissipation cs (x t)) (Ici 0) t := by
  refine HasDerivWithinAt.fun_sum fun u _ => ?_
  have hu := hasDerivWithinAt_pi.mp (hx t ht) u
  rcases hsp u with h0 | hpos
  · have hz : HasDerivWithinAt (fun τ => x τ u) 0 (Ici 0) t :=
      (hasDerivWithinAt_const t (Ici 0) (0 : ℝ)).congr h0 (h0 t ht)
    have hd : N.massActionField (x t) u = 0 := (uniqueDiffOn_Ici 0 t ht).eq_deriv _ hu hz
    rw [hd, zero_mul]
    exact (hasDerivWithinAt_const t (Ici 0) (cs u)).congr
      (fun τ hτ => by rw [h0 τ hτ, relEntropyTerm_zero]) (by rw [h0 t ht, relEntropyTerm_zero])
  · have h := hasDerivAt_relEntropyTerm (cs u) (hpos t ht).ne'
    refine (h.comp_hasDerivWithinAt (h := fun τ => x τ u) t hu).congr_deriv ?_
    rw [mul_comm]

/-- **The free energy changes at the rate `dissipation`** along positive solutions. -/
theorem hasDerivWithinAt_freeEnergy (cs : σ → ℝ) (hx : N.ObeysMassAction x)
    (h0 : ∀ s, 0 < x 0 s) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ => relEntropy cs (x τ)) (N.dissipation cs (x t)) (Ici 0) t :=
  hx.hasDerivWithinAt_relEntropy
    (fun u => Or.inr fun _ hτ => hx.pos (fun s => (h0 s).le) le_rfl hτ (h0 u)) ht

/-- **The free energy does not increase** along positive solutions. -/
theorem antitoneOn_freeEnergy (hx : N.ObeysMassAction x) (hcs : ∀ s, 0 < cs s)
    (hbal : N.IsComplexBalanced cs) (h0 : ∀ s, 0 < x 0 s) :
    AntitoneOn (fun τ => relEntropy cs (x τ)) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => N.dissipation cs (x t))
    (convex_Ici 0) (fun t ht => (hx.hasDerivWithinAt_freeEnergy cs h0 ht).continuousWithinAt)
    (fun t ht => (hx.hasDerivWithinAt_freeEnergy cs h0 (interior_subset ht)).mono
      interior_subset) fun t ht => ?_
  exact dissipation_nonpos hcs hbal fun s =>
    hx.pos (fun s => (h0 s).le) le_rfl (interior_subset ht) (h0 s)

/-- A species of a periodic solution is either always absent or always present. -/
private theorem absent_or_present_of_periodic (hx : N.ObeysMassAction x) (h0 : ∀ s, 0 ≤ x 0 s)
    {T : ℝ} (hT : 0 < T) (hper : ∀ t, 0 ≤ t → x (t + T) = x t) (u : σ) :
    (∀ t ∈ Ici (0 : ℝ), x t u = 0) ∨ ∀ t ∈ Ici (0 : ℝ), 0 < x t u := by
  refine or_iff_not_imp_left.mpr fun h t ht => ?_
  rw [not_forall] at h
  obtain ⟨t₁, h⟩ := h
  rw [Classical.not_imp] at h
  have hpos : 0 < x t₁ u := lt_of_le_of_ne (hx.nonneg h0 h.1 u) (Ne.symm h.2)
  have hn : ∀ n : ℕ, x (t + n * T) = x t := fun n => by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, add_zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_one_mul, ← add_assoc,
        hper _ (add_nonneg ht (by positivity)), ih]
  obtain ⟨n, hn'⟩ := exists_nat_ge (t₁ / T)
  rw [div_le_iff₀ hT] at hn'
  have ht' : t₁ ≤ t + n * T := hn'.trans (le_add_of_nonneg_left ht)
  have := hx.pos h0 h.1 ht' hpos
  rwa [hn n] at this

/-- **Complex balance excludes rhythms**: with a positive complex balanced state, every periodic
solution with nonnegative concentrations is constant. -/
theorem eq_of_periodic (hx : N.ObeysMassAction x) (hcs : ∀ s, 0 < cs s)
    (hbal : N.IsComplexBalanced cs) (h0 : ∀ s, 0 ≤ x 0 s) {T : ℝ} (hT : 0 < T)
    (hper : ∀ t, 0 ≤ t → x (t + T) = x t) {t : ℝ} (ht : 0 ≤ t) : x t = x 0 := by
  have hsp := hx.absent_or_present_of_periodic h0 hT hper
  have hd := fun s (hs : (0 : ℝ) ≤ s) => hx.hasDerivWithinAt_relEntropy (cs := cs) hsp hs
  have hpres : ∀ s, 0 ≤ s → ∀ z, Present (x s) z ↔ Present (x 0) z := fun s hs z =>
    forall₂_congr fun u _ => by
      rcases hsp u with h | h
      · rw [h s hs, h 0 self_mem_Ici]
      · exact iff_of_true (h s hs) (h 0 self_mem_Ici)
  -- the complexes present at the start stay the same, and so does the support
  have hcl : ∀ r, Present (x 0) (N.reactant r) ↔ Present (x 0) (N.product r) := by
    have h1 : ∀ r, Present (x 0) (N.reactant r) → Present (x 0) (N.product r) := by
      intro r hr u hu
      rcases hsp u with h | h
      swap
      · exact h 0 self_mem_Ici
      have hz : HasDerivWithinAt (fun τ => x τ u) 0 (Ici 0) 0 :=
        (hasDerivWithinAt_const 0 (Ici 0) (0 : ℝ)).congr h (h 0 self_mem_Ici)
      have hf : N.massActionField (x 0) u = 0 := (uniqueDiffOn_Ici 0 0 self_mem_Ici).eq_deriv _
        (hasDerivWithinAt_pi.mp (hx 0 self_mem_Ici) u) hz
      have hterm : ∀ r ∈ Finset.univ,
          0 ≤ N.massActionRate (x 0) r * N.reactionVector r u := fun r' _ => by
        by_cases h' : N.reactant r' u = 0
        · refine mul_nonneg (N.massActionRate_nonneg h0 r') ?_
          rw [reactionVector, h', Nat.cast_zero, sub_zero]
          exact Nat.cast_nonneg _
        · rw [N.massActionRate_eq_zero (h 0 self_mem_Ici) h', zero_mul]
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hf r (Finset.mem_univ r)
      have hre : N.reactant r u = 0 := by
        by_contra h'
        exact (hr u h').ne' (h 0 self_mem_Ici)
      rw [reactionVector, hre, Nat.cast_zero, sub_zero] at h2
      exact absurd ((mul_eq_zero.mp h2).resolve_left (N.massActionRate_pos hr).ne')
        (Nat.cast_ne_zero.mpr hu)
    classical
    set f : (σ → ℕ) → ℝ := fun z => if Present (x 0) z then 1 else 0 with hf
    have hterm : ∀ r ∈ Finset.univ, 0 ≤ N.massActionRate cs r * (f (N.product r)
        - f (N.reactant r)) := fun r _ => by
      refine mul_nonneg (N.massActionRate_nonneg (fun s => (hcs s).le) r) (sub_nonneg.mpr ?_)
      simp only [hf]
      split_ifs with ha hb hb
      exacts [le_rfl, absurd (h1 r ha) hb, zero_le_one, le_rfl]
    have hsum : ∑ r, N.massActionRate cs r * (f (N.product r) - f (N.reactant r)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hbal.sum_eq f, sub_self]
    intro r
    refine ⟨h1 r, fun hp => ?_⟩
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum r (Finset.mem_univ r)
    have h3 := (mul_eq_zero.mp h2).resolve_left
      (N.massActionRate_pos fun s _ => hcs s).ne'
    by_contra hr
    simp only [hf, hp, hr, ite_true, ite_false, sub_zero] at h3
    exact one_ne_zero h3
  have hD := fun s (hs : (0 : ℝ) ≤ s) => dissipation_nonpos_and hcs hbal (hx.nonneg h0 hs)
    fun r => by rw [hpres s hs, hpres s hs, hcl r]
  have hanti : AntitoneOn (fun τ => relEntropy cs (x τ)) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => N.dissipation cs (x t))
      (convex_Ici 0) (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).mono interior_subset) fun s hs => ?_
    exact (hD s (interior_subset hs)).1
  -- a periodic function that does not increase is constant
  have hconst : ∀ s ∈ Ici (0 : ℝ), relEntropy cs (x s) = relEntropy cs (x 0) := by
    intro s hs
    have hn : ∀ n : ℕ, x (n * T) = x 0 := fun n => by
      induction n with
      | zero => rw [Nat.cast_zero, zero_mul]
      | succ n ih => rw [Nat.cast_succ, add_one_mul, hper _ (by positivity), ih]
    obtain ⟨n, hn'⟩ := exists_nat_ge (s / T)
    rw [div_le_iff₀ hT] at hn'
    refine le_antisymm (hanti self_mem_Ici hs hs) ?_
    have := hanti hs (show (0 : ℝ) ≤ n * T by positivity) hn'
    simpa only [hn n] using this
  have hfield : ∀ s ∈ Ici (0 : ℝ), N.massActionField (x s) = 0 := by
    intro s hs
    have hz : HasDerivWithinAt (fun τ => relEntropy cs (x τ)) 0 (Ici 0) s :=
      (hasDerivWithinAt_const s (Ici 0) (relEntropy cs (x 0))).congr hconst (hconst s hs)
    have h0' := (uniqueDiffOn_Ici 0 s hs).eq_deriv _ (hd s hs) hz
    have hu := (hD s hs).2 h0'
    funext u
    have hb := hbal.sum_eq fun z => relativeMonomial cs (x s) z * (z u : ℝ)
    simp only [massActionField, reactionVector, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib,
      N.massActionRate_eq_mul_relativeMonomial hcs (x s), mul_assoc]
    rw [sub_eq_zero, ← hb]
    exact Finset.sum_congr rfl fun r _ => by rw [hu r]
  have hdx : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt x 0 (Ici 0) s := fun s hs =>
    hfield s hs ▸ hx s hs
  exact constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs => (hdx s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hdx s hs.1).mono (Ici_subset_Ici.mpr hs.1)) t ⟨ht, le_rfl⟩

end ObeysMassAction

end Network

end PhysicsMath.StatisticalMechanics.SelfOrganization
