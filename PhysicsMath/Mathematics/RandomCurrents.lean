module

public import Mathlib.Algebra.Order.Sub.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Pi.Interval
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import PhysicsMath.Mathematics.GriffithsInequalities
public import PhysicsMath.Mathematics.SwitchingLemma

/-!
# Connectivity, correlations and clusters of random currents

The sources of a subcurrent describe which vertices are joined by a current, the quotient of sums
over currents is a correlation of the spins, and a sum over two currents factorizes over the
cluster of a vertex. The setting is that of `SwitchingLemma.lean`. No physical assumption is used.

## Main definitions
- `Connected`: two vertices are joined by edges that carry current
- `currentCorr`: the correlation `⟨σ_A⟩`

## Main results
- `sourced_iff_connected`: a subcurrent with sources `{a} ∆ {b}` exists iff `a` and `b` are
  connected
- `currentSum_eq_currentCorr`: `Z_A = ⟨σ_A⟩ Z_∅`
- `pairSum_cluster`: the sum over two currents with a given cluster factorizes

## References
- M. Aizenman, *Geometric analysis of `φ⁴` fields and Ising models*, Commun. Math. Phys. **86**, 1
  (1982)
-/

@[expose] public section

open Finset Real
open scoped ENNReal NNReal symmDiff

namespace PhysicsMath.Mathematics

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (ends : E → V × V)

/-! ### Connectivity -/

/-- Some edge of `F` that carries current joins `u` and `v`. -/
def CurrentAdj (F : Finset E) (n : E → ℕ) (u v : V) : Prop :=
  ∃ e ∈ F, n e ≠ 0 ∧ (ends e = (u, v) ∨ ends e = (v, u))

/-- `u` and `v` are joined by edges of `F` that carry current. -/
def Connected (F : Finset E) (n : E → ℕ) : V → V → Prop :=
  Relation.ReflTransGen (CurrentAdj ends F n)

variable {ends}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem Connected.symm {F : Finset E} {n : E → ℕ} {u v : V} (h : Connected ends F n u v) :
    Connected ends F n v u :=
  Std.Symm.symm (r := Relation.ReflTransGen (CurrentAdj ends F n))
    (self := @Relation.ReflTransGen.stdSymm _ _ ⟨fun _ _ ⟨e, he, hn, h⟩ => ⟨e, he, hn, h.symm⟩⟩)
    _ _ h

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem Connected.trans {F : Finset E} {n : E → ℕ} {u v w : V} (h : Connected ends F n u v)
    (h' : Connected ends F n v w) : Connected ends F n u w :=
  Relation.ReflTransGen.trans h h'

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem Connected.mono {F F' : Finset E} {n n' : E → ℕ} (hF : F ⊆ F')
    (hn : ∀ e ∈ F, n e ≠ 0 → n' e ≠ 0) {u v : V} (h : Connected ends F n u v) :
    Connected ends F' n' u v :=
  Relation.ReflTransGen.mono
    (show CurrentAdj ends F n ≤ CurrentAdj ends F' n' from
      fun _ _ ⟨e, he, h0, h⟩ => ⟨e, hF he, hn e he h0, h⟩) _ _ h

omit [DecidableEq E] in
/-- A current has an even number of sources in every set of vertices that no current leaves. -/
theorem even_card_sources_inter {n : E → ℕ} {C : Finset V}
    (hC : ∀ e, n e ≠ 0 → ((ends e).1 ∈ C ↔ (ends e).2 ∈ C)) :
    Even (sources ends n ∩ C).card := by
  have heven : Even (∑ v ∈ C, ∑ e, if v ∈ edgeSet ends e then n e else 0) := by
    rw [sum_comm]
    refine even_sum _ fun e _ => ?_
    rw [sum_ite_mem, sum_const, smul_eq_mul]
    rcases eq_or_ne (n e) 0 with h0 | h0
    · simp [h0]
    refine Even.mul_right ?_ _
    have h := hC e h0
    by_cases hxy : (ends e).1 = (ends e).2
    · simp [edgeSet, hxy, symmDiff_self]
    have hset : edgeSet ends e = {(ends e).1, (ends e).2} := by
      ext v
      simp only [edgeSet, mem_symmDiff, mem_singleton, mem_insert]
      grind
    by_cases hx : (ends e).1 ∈ C
    · have : C ∩ edgeSet ends e = {(ends e).1, (ends e).2} := by
        rw [hset, inter_eq_right]
        simp [insert_subset_iff, hx, h.mp hx]
      rw [this, card_pair hxy]
      exact even_two
    · have : C ∩ edgeSet ends e = ∅ := by
        rw [hset]
        ext v
        simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
        rintro hv (rfl | rfl)
        exacts [hx hv, hx (h.mpr hv)]
      simp [this]
  rw [even_sum_iff_even_card_odd] at heven
  refine (congrArg Even (congrArg card ?_)).mp heven
  ext v
  simp only [mem_filter, mem_inter, mem_sources, and_comm]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem connected_of_adj_closed [Fintype V] (n : E → ℕ) (u : V)
    [DecidablePred (Connected ends univ n u)] (e : E) (h : n e ≠ 0) :
    (ends e).1 ∈ univ.filter (Connected ends univ n u)
      ↔ (ends e).2 ∈ univ.filter (Connected ends univ n u) := by
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun hu => hu.tail ⟨e, mem_univ _, h, .inl rfl⟩,
    fun hv => hv.tail ⟨e, mem_univ _, h, .inr rfl⟩⟩

omit [DecidableEq E] in
/-- A current has an even number of sources in the cluster of any vertex. -/
theorem even_card_sources_cluster (n : E → ℕ) (u : V) [DecidablePred (Connected ends univ n u)] :
    Even (sources ends n ∩ univ.filter (Connected ends univ n u)).card :=
  even_card_sources_inter (connected_of_adj_closed n u)

omit [DecidableEq E] in
/-- **A current with sources `{a} ∆ {b}` lies below `N` iff `a` and `b` are connected.** -/
theorem sourced_iff_connected (F : Finset E) (N : E → ℕ) (a b : V) :
    Sourced ends F N ({a} ∆ {b}) ↔ Connected ends F N a b := by
  classical
  classical
  constructor
  · rintro ⟨m, hm, hF, hs⟩
    rcases eq_or_ne a b with rfl | hab
    · exact .refl
    suffices Connected ends univ m a b by
      have h' : Connected ends F m a b := by
        have hle : CurrentAdj ends univ m ≤ CurrentAdj ends F m :=
          fun _ _ ⟨e, _, h0, h⟩ => ⟨e, hF e h0, h0, h⟩
        exact Relation.ReflTransGen.mono hle _ _ this
      exact h'.mono subset_rfl fun e _ h0 => by have := hm e; lia
    by_contra hcon
    have h := even_card_sources_cluster (ends := ends) m a
    have : sources ends m ∩ univ.filter (Connected ends univ m a) = {a} := by
      rw [hs]
      ext v
      simp only [mem_inter, mem_symmDiff, mem_singleton, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, hv⟩
        exacts [rfl, absurd hv hcon]
      · rintro rfl
        exact ⟨.inl ⟨rfl, hab⟩, .refl⟩
    rw [this, card_singleton] at h
    exact Nat.not_even_one h
  · intro h
    have key : ∃ m : E → ℕ, (∀ e, m e ≠ 0 → e ∈ F ∧ N e ≠ 0) ∧ sources ends m = {a} ∆ {b} := by
      induction h with
      | refl =>
        exact ⟨0, fun e h => (h rfl).elim, by rw [sources_zero, symmDiff_self, bot_eq_empty]⟩
      | @tail u v _ huv ih =>
        obtain ⟨m, hm, hs⟩ := ih
        obtain ⟨e, he, h0, hends⟩ := huv
        have hsingle : sources ends (Pi.single e 1) = {u} ∆ {v} := by
          have h1 : sources ends (Pi.single e 1) = edgeSet ends e := by
            ext w
            rw [mem_sources, sum_eq_single e (fun f _ hf => by simp [hf]) (by simp)]
            by_cases hw : w ∈ edgeSet ends e <;> simp [hw]
          rw [h1, edgeSet]
          rcases hends with h | h <;> rw [h]
          exact symmDiff_comm _ _
        refine ⟨m + Pi.single e 1, fun f hf => ?_, ?_⟩
        · by_cases hfe : f = e
          · exact hfe ▸ ⟨he, h0⟩
          · exact hm f (by simpa [hfe] using hf)
        · rw [sources_add, hs, hsingle, symmDiff_assoc, symmDiff_symmDiff_cancel_left]
    obtain ⟨m, hm, hs⟩ := key
    refine ⟨fun e => m e % 2, fun e => ?_, fun e he => (hm e (by grind)).1, ?_⟩
    · rcases eq_or_ne (m e) 0 with h | h
      · simp [h]
      · have := (hm e h).2; lia
    · rw [← hs]
      have h : m = (fun e => m e % 2) + ((fun e => m e / 2) + fun e => m e / 2) := by
        funext e; simp only [Pi.add_apply]; lia
      conv_rhs => rw [h]
      rw [sources_add, sources_add, symmDiff_self, symmDiff_bot]

/-! ### The correlations -/

variable (ends)

/-- The correlation `⟨σ_A⟩` in the state with the weight `exp (∑ e, J e σ_x σ_y)`. -/
noncomputable def currentCorr (J : E → ℝ≥0) (A : Finset V) : ℝ :=
  characterExpect (fun e => (J e : ℝ)) (fun e => setChar (edgeSet ends e))
    fun σ => signValue (setChar A σ)

/-- A sum over currents of a product factorizes. -/
private theorem hasSum_prod_fin (k : ℕ) (f : Fin k → ℕ → ℝ) (hf : ∀ i, Summable fun m => ‖f i m‖) :
    Summable (fun n : Fin k → ℕ => ‖∏ i, f i (n i)‖)
      ∧ HasSum (fun n : Fin k → ℕ => ∏ i, f i (n i)) (∏ i, ∑' m, f i m) := by
  induction k with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    have h := hasSum_fintype fun n : Fin 0 → ℕ => ∏ i, f i (n i)
    simp at h ⊢
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (fun i => f i.succ) fun i => hf i.succ
    have he : ∀ p : ℕ × (Fin k → ℕ), ∏ i, f i (Fin.consEquiv (fun _ : Fin (k + 1) => ℕ) p i)
        = f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i) := fun p => by
      rw [Fin.prod_univ_succ]
      simp [Fin.consEquiv]
    have hsn : Summable fun p : ℕ × (Fin k → ℕ) => ‖f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i)‖ :=
      Summable.mul_norm (f := f 0) (g := fun n : Fin k → ℕ => ∏ i : Fin k, f i.succ (n i)) (hf 0) h1
    have hs : HasSum (fun p : ℕ × (Fin k → ℕ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i))
        (∏ i, ∑' m, f i m) := by
      rw [Fin.prod_univ_succ, ← h2.tsum_eq,
        tsum_mul_tsum_of_summable_norm (g := fun n : Fin k → ℕ => ∏ i : Fin k, f i.succ (n i))
          (hf 0) h1]
      exact hsn.of_norm.hasSum
    refine ⟨?_, ?_⟩
    · rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ℕ).summable_iff]
      exact hsn.congr fun p => by rw [Function.comp_apply, he]
    · rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ℕ).hasSum_iff]
      exact hs.congr_fun fun p => he p

omit [DecidableEq E] in
private theorem hasSum_prod_current (f : E → ℕ → ℝ) (hf : ∀ e, Summable fun m => ‖f e m‖) :
    HasSum (fun n : E → ℕ => ∏ e, f e (n e)) (∏ e, ∑' m, f e m) := by
  set φ := (Fintype.equivFin E).symm
  have h := (hasSum_prod_fin (Fintype.card E) (fun i => f (φ i)) fun i => hf _).2
  rw [φ.prod_comp fun e => ∑' m, f e m] at h
  rw [← (φ.arrowCongr (Equiv.refl ℕ)).hasSum_iff]
  refine h.congr_fun fun n => ?_
  rw [Function.comp_apply, ← φ.prod_comp]
  simp [Equiv.arrowCongr_apply]

omit [DecidableEq E] in
/-- The expansion of the Boltzmann factor in currents. -/
private theorem hasSum_characterWeight (J : E → ℝ≥0) (σ : V → ℤˣ) :
    HasSum (fun n : E → ℕ => (∏ e, (J e : ℝ) ^ n e / (n e).factorial)
        * signValue (setChar (sources ends n) σ))
      (characterWeight (fun e => (J e : ℝ)) (fun e => setChar (edgeSet ends e)) σ) := by
  set s : E → ℝ := fun e => signValue (setChar (edgeSet ends e) σ) with hs
  have h := hasSum_prod_current (fun e m => ((J e : ℝ) * s e) ^ m / m.factorial)
    fun e => NormedSpace.norm_expSeries_div_summable _
  have hexp : ∀ x : ℝ, ∑' m : ℕ, x ^ m / m.factorial = Real.exp x := fun x => by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp only [hexp, ← Real.exp_sum] at h
  refine h.congr_fun fun n => ?_
  rw [setChar_sources, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  rw [map_pow, mul_pow, hs]
  ring

omit [DecidableEq E] in
private theorem currentWeight_eq_ofReal (J : E → ℝ≥0) (n : E → ℕ) :
    currentWeight J n = ENNReal.ofReal (∏ e, (J e : ℝ) ^ n e / (n e).factorial) := by
  rw [currentWeight, ENNReal.ofReal_prod_of_nonneg fun e _ => by positivity]
  refine prod_congr rfl fun e _ => ?_
  have h : (0 : ℝ) < (n e).factorial := by exact_mod_cast (n e).factorial_pos
  rw [ENNReal.ofReal_div_of_pos h, ENNReal.ofReal_pow (J e).coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_natCast]

omit [DecidableEq E] in
private theorem currentSum_eq (J : E → ℝ≥0) (A : Finset V) :
    currentSum ends J A = ENNReal.ofReal
      ((∑ σ, signValue (setChar A σ)
          * characterWeight (fun e => (J e : ℝ)) (fun e => setChar (edgeSet ends e)) σ)
        / Fintype.card (V → ℤˣ)) := by
  have hcard : (0 : ℝ) < Fintype.card (V → ℤˣ) := by exact_mod_cast Fintype.card_pos
  have h := hasSum_sum (s := univ) fun σ (_ : σ ∈ univ) =>
    (hasSum_characterWeight ends J σ).mul_left (signValue (setChar A σ))
  have hterm : ∀ n : E → ℕ,
      ∑ σ, signValue (setChar A σ) * ((∏ e, (J e : ℝ) ^ n e / (n e).factorial)
          * signValue (setChar (sources ends n) σ))
        = (Fintype.card (V → ℤˣ) : ℝ)
          * if sources ends n = A then ∏ e, (J e : ℝ) ^ n e / (n e).factorial else 0 := by
    intro n
    have h1 : ∀ σ : V → ℤˣ, signValue (setChar A σ) * signValue (setChar (sources ends n) σ)
        = signValue (setChar (A ∆ sources ends n) σ) := fun σ => by
      rw [← map_mul, ← setChar_mul, MonoidHom.mul_apply]
    simp only [mul_left_comm (signValue (setChar A _)), h1, ← mul_sum, sum_signValue_setChar,
      ← bot_eq_empty, symmDiff_eq_bot, eq_comm (a := A)]
    split_ifs <;> ring
  simp only [hterm] at h
  have h' := h.div_const (Fintype.card (V → ℤˣ) : ℝ)
  simp only [mul_div_cancel_left₀ _ hcard.ne'] at h'
  rw [← h'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg _ h'.summable, currentSum]
  · refine tsum_congr fun n => ?_
    split_ifs
    · exact currentWeight_eq_ofReal J n
    · exact ENNReal.ofReal_zero.symm
  · intro n
    split_ifs
    · positivity
    · exact le_rfl

omit [DecidableEq E] in
theorem currentSum_ne_top (J : E → ℝ≥0) (A : Finset V) : currentSum ends J A ≠ ⊤ := by
  rw [currentSum_eq]; exact ENNReal.ofReal_ne_top

omit [DecidableEq E] in
theorem currentSum_empty_ne_zero (J : E → ℝ≥0) : currentSum ends J ∅ ≠ 0 := by
  have h : currentWeight J (0 : E → ℕ) ≤ currentSum ends J ∅ :=
    (le_tsum _ (0 : E → ℕ)).trans_eq' (by rw [ite_eq_left (sources_zero ends)])
  intro h0
  rw [h0] at h
  simp [currentWeight] at h

omit [DecidableEq E] in
theorem currentCorr_nonneg (J : E → ℝ≥0) (A : Finset V) : 0 ≤ currentCorr ends J A :=
  characterExpect_nonneg (fun e => (J e).2) _

omit [DecidableEq E] in
theorem currentCorr_le_one (J : E → ℝ≥0) (A : Finset V) : currentCorr ends J A ≤ 1 := by
  refine (characterExpect_mono_fun (g := fun _ => 1) fun σ => ?_).trans_eq
    (characterExpect_const _)
  rcases signValue_eq_or (setChar A σ) with h | h <;> rw [h]
  norm_num

omit [DecidableEq E] in
@[simp] theorem currentCorr_empty (J : E → ℝ≥0) : currentCorr ends J ∅ = 1 := by
  simp [currentCorr, setChar]

omit [DecidableEq E] in
/-- Correlations increase with the couplings. -/
theorem currentCorr_mono {J J' : E → ℝ≥0} (h : ∀ e, J e ≤ J' e) (A : Finset V) :
    currentCorr ends J A ≤ currentCorr ends J' A :=
  characterExpect_mono (fun e => (J e).2) (fun e => by exact_mod_cast h e) _

omit [DecidableEq E] in
/-- **The random current representation**: `Z_A = ⟨σ_A⟩ Z_∅`. -/
theorem currentSum_eq_currentCorr (J : E → ℝ≥0) (A : Finset V) :
    currentSum ends J A = ENNReal.ofReal (currentCorr ends J A) * currentSum ends J ∅ := by
  rw [currentSum_eq, currentSum_eq, ← ENNReal.ofReal_mul (currentCorr_nonneg ends J A)]
  congr 1
  have h1 : (setChar (∅ : Finset V)) = 1 := by simp [setChar]
  simp only [currentCorr, characterExpect, h1, MonoidHom.one_apply, map_one, one_mul]
  have h := (sum_characterWeight_pos (K := fun e => (J e : ℝ))
    (χ := fun e => setChar (edgeSet ends e))).ne'
  field_simp

/-! ### Clusters -/

/-- The edges with both ends in `C`. -/
def innerEdges (C : Finset V) : Finset E :=
  univ.filter fun e => (ends e).1 ∈ C ∧ (ends e).2 ∈ C

/-- The couplings of the edges inside `C`. -/
def innerCoupling (C : Finset V) (J : E → ℝ≥0) : E → ℝ≥0 := restrictCoupling (innerEdges ends C) J

open Classical in
/-- The set of vertices connected to `z`. -/
noncomputable def cluster (n : E → ℕ) (z : V) : Finset V := univ.filter (Connected ends univ n z)

variable {ends}

omit [DecidableEq V] [DecidableEq E] in
theorem mem_cluster {n : E → ℕ} {z v : V} :
    v ∈ cluster ends n z ↔ Connected ends univ n z v := by simp [cluster]

omit [DecidableEq E] in
omit [Fintype V] in
private theorem mem_innerEdges {C : Finset V} {e : E} :
    e ∈ innerEdges ends C ↔ (ends e).1 ∈ C ∧ (ends e).2 ∈ C := by simp [innerEdges]

omit [DecidableEq E] in
private theorem sources_subset_of_inner {C : Finset V} {m : E → ℕ}
    (h : ∀ e, m e ≠ 0 → e ∈ innerEdges ends C) : sources ends m ⊆ C := by
  intro v hv
  by_contra hvC
  refine Nat.not_odd_zero ?_
  have h0 : (∑ e, if v ∈ edgeSet ends e then m e else 0) = 0 := by
    refine sum_eq_zero fun e _ => ?_
    split_ifs with he
    swap
    · rfl
    by_contra hm
    have hin := mem_innerEdges.mp (h e hm)
    rw [edgeSet, mem_symmDiff, mem_singleton, mem_singleton] at he
    rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [hvC hin.1, hvC hin.2]
  rw [← h0]
  exact (mem_sources ends).mp hv

omit [Fintype V] in
private theorem currentWeight_inner_eq_zero {C : Finset V} {J : E → ℝ≥0} {m : E → ℕ}
    (h : currentWeight (innerCoupling ends C J) m ≠ 0) (e : E) (he : m e ≠ 0) :
    e ∈ innerEdges ends C := by
  by_contra hC
  exact h (prod_eq_zero (mem_univ e) (by
    simp [innerCoupling, restrictCoupling, hC, he]))

private theorem currentWeight_split {C : Finset V} (J : E → ℝ≥0) {m k : E → ℕ}
    (hm : ∀ e, m e ≠ 0 → e ∈ innerEdges ends C) (hk : ∀ e, k e ≠ 0 → e ∈ innerEdges ends Cᶜ) :
    currentWeight J (m + k)
      = currentWeight (innerCoupling ends C J) m * currentWeight (innerCoupling ends Cᶜ J) k := by
  simp only [currentWeight, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  have hdisj : e ∈ innerEdges ends C → e ∉ innerEdges ends Cᶜ := fun h h' =>
    mem_compl.mp (mem_innerEdges.mp h').1 (mem_innerEdges.mp h).1
  unfold innerCoupling restrictCoupling
  by_cases h1 : e ∈ innerEdges ends C
  · have h2 := hdisj h1
    have hk0 : k e = 0 := by_contra fun h => h2 (hk e h)
    simp [h1, hk0]
  have hm0 : m e = 0 := by_contra fun h => h1 (hm e h)
  by_cases h2 : e ∈ innerEdges ends Cᶜ
  · simp [h2, hm0]
  have hk0 : k e = 0 := by_contra fun h => h2 (hk e h)
  simp [hm0, hk0]

omit [DecidableEq E] in
/-- The sum of two currents has the cluster `C` at `z` iff no current leaves `C` and all of `C` is
connected to `z` inside `C`. -/
private theorem cluster_add_eq_iff {C : Finset V} {z : V} (hz : z ∈ C) {m k : E → ℕ}
    (hm : ∀ e, m e ≠ 0 → e ∈ innerEdges ends C) (hk : ∀ e, k e ≠ 0 → e ∈ innerEdges ends Cᶜ) :
    cluster ends (m + k) z = C ↔ ∀ v ∈ C, Connected ends univ m z v := by
  have hstay : ∀ v, Connected ends univ (m + k) z v → v ∈ C ∧ Connected ends univ m z v := by
    intro v hv
    induction hv with
    | refl => exact ⟨hz, .refl⟩
    | @tail u w _ huw ih =>
      obtain ⟨huC, hu⟩ := ih
      obtain ⟨e, -, h0, hends⟩ := huw
      have hk0 : k e = 0 := by
        by_contra hk0
        have := mem_innerEdges.mp (hk e hk0)
        rcases hends with h | h <;> rw [h] at this
        exacts [mem_compl.mp this.1 huC, mem_compl.mp this.2 huC]
      have hm0 : m e ≠ 0 := by simpa [hk0] using h0
      have := mem_innerEdges.mp (hm e hm0)
      refine ⟨?_, hu.tail ⟨e, mem_univ _, hm0, hends⟩⟩
      rcases hends with h | h <;> rw [h] at this
      exacts [this.2, this.1]
  constructor
  · intro h v hv
    rw [← h, mem_cluster] at hv
    exact (hstay v hv).2
  · intro h
    ext v
    rw [mem_cluster]
    refine ⟨fun hv => (hstay v hv).1, fun hv => ?_⟩
    exact (h v hv).mono subset_rfl fun e _ h0 => by rw [Pi.add_apply]; lia

open Classical in
/-- **The sum over two currents whose sum has a given cluster factorizes** into the currents inside
the cluster and those inside its complement. -/
theorem pairSum_cluster (J : E → ℝ≥0) (A B : Finset V) {C : Finset V} {z : V} (hz : z ∈ C) :
    pairSum ends J J A B (fun N => if cluster ends N z = C then 1 else 0)
      = pairSum ends (innerCoupling ends C J) (innerCoupling ends C J) (A ∩ C) (B ∩ C)
          (fun N => if ∀ v ∈ C, Connected ends univ N z v then 1 else 0)
        * (currentSum ends (innerCoupling ends Cᶜ J) (A \ C)
          * currentSum ends (innerCoupling ends Cᶜ J) (B \ C)) := by
  rw [← pairSum_one ends]
  unfold pairSum
  set f : (E → ℕ) × (E → ℕ) → ℝ≥0∞ := fun p =>
    if sources ends p.1 = A ∩ C ∧ sources ends p.2 = B ∩ C then
      currentWeight (innerCoupling ends C J) p.1 * currentWeight (innerCoupling ends C J) p.2
        * (if ∀ v ∈ C, Connected ends univ (p.1 + p.2) z v then 1 else 0) else 0 with hf
  set g : (E → ℕ) × (E → ℕ) → ℝ≥0∞ := fun p =>
    if sources ends p.1 = A \ C ∧ sources ends p.2 = B \ C then
      currentWeight (innerCoupling ends Cᶜ J) p.1 * currentWeight (innerCoupling ends Cᶜ J) p.2 * 1
    else 0 with hg
  have hmul : (∑' p, f p) * ∑' q, g q
      = ∑' r : ((E → ℕ) × (E → ℕ)) × ((E → ℕ) × (E → ℕ)), f r.1 * g r.2 := by
    rw [← ENNReal.tsum_mul_right]
    symm
    rw [tsum_prod']
    simp only [ENNReal.tsum_mul_left]
  rw [hmul]
  -- On the support of `f` and `g` the currents live on disjoint sets of edges.
  have hsupp : ∀ r : ((E → ℕ) × (E → ℕ)) × ((E → ℕ) × (E → ℕ)), f r.1 * g r.2 ≠ 0 →
      (∀ e, r.1.1 e ≠ 0 → e ∈ innerEdges ends C) ∧ (∀ e, r.1.2 e ≠ 0 → e ∈ innerEdges ends C)
      ∧ (∀ e, r.2.1 e ≠ 0 → e ∈ innerEdges ends Cᶜ)
      ∧ (∀ e, r.2.2 e ≠ 0 → e ∈ innerEdges ends Cᶜ) := by
    intro r hr
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hr
    simp only [hf, hg, ne_eq, ite_eq_right_iff, Classical.not_imp, mul_eq_zero, not_or] at h1 h2
    exact ⟨currentWeight_inner_eq_zero h1.2.1.1, currentWeight_inner_eq_zero h1.2.1.2,
      currentWeight_inner_eq_zero h2.2.1.1, currentWeight_inner_eq_zero h2.2.1.2⟩
  have hdisj : ∀ (m k : E → ℕ), (∀ e, m e ≠ 0 → e ∈ innerEdges ends C) →
      (∀ e, k e ≠ 0 → e ∈ innerEdges ends Cᶜ) →
      (fun e => if e ∈ innerEdges ends C then (m + k) e else 0) = m
      ∧ (fun e => if e ∈ innerEdges ends C then 0 else (m + k) e) = k := by
    intro m k hm hk
    have h : ∀ e, e ∈ innerEdges ends C → k e = 0 := fun e he => by_contra fun h =>
      mem_compl.mp (mem_innerEdges.mp (hk e h)).1 (mem_innerEdges.mp he).1
    constructor <;> funext e <;> by_cases he : e ∈ innerEdges ends C
    · simp [he, h e he]
    · simp only [he, ↓reduceIte]
      exact by_contra fun h' => he (hm e (Ne.symm h'))
    · simp [he, h e he]
    · have hm0 : m e = 0 := by_contra fun h' => he (hm e h')
      simp [he, hm0]
  -- The sources split between `C` and its complement.
  have hsplit : ∀ (m k : E → ℕ), (∀ e, m e ≠ 0 → e ∈ innerEdges ends C) →
      (∀ e, k e ≠ 0 → e ∈ innerEdges ends Cᶜ) → ∀ S : Finset V,
      sources ends (m + k) = S ↔ sources ends m = S ∩ C ∧ sources ends k = S \ C := by
    intro m k hm hk S
    have h1 := sources_subset_of_inner hm
    have h2 := sources_subset_of_inner hk
    rw [sources_add]
    constructor
    · rintro rfl
      constructor <;> ext v <;> have a := @h1 v <;> have b := @h2 v <;>
        simp only [mem_compl] at b <;> simp only [mem_inter, mem_sdiff, mem_symmDiff] <;> tauto
    · rintro ⟨ha, hb⟩
      rw [ha, hb]
      ext v
      simp only [mem_inter, mem_sdiff, mem_symmDiff]
      tauto
  refine tsum_eq_tsum_of_ne_zero_bij (fun r => (r.1.1.1 + r.1.2.1, r.1.1.2 + r.1.2.2)) ?_ ?_ ?_
  · rintro ⟨r, hr⟩ ⟨r', hr'⟩ h
    obtain ⟨a1, a2, a3, a4⟩ := hsupp r hr
    obtain ⟨b1, b2, b3, b4⟩ := hsupp r' hr'
    simp only [Prod.mk.injEq] at h
    have h11 := (hdisj _ _ a1 a3).1
    have h12 := (hdisj _ _ a1 a3).2
    have h21 := (hdisj _ _ a2 a4).1
    have h22 := (hdisj _ _ a2 a4).2
    rw [h.1] at h11 h12
    rw [h.2] at h21 h22
    refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
    · exact h11.symm.trans (hdisj _ _ b1 b3).1
    · exact h21.symm.trans (hdisj _ _ b2 b4).1
    · exact h12.symm.trans (hdisj _ _ b1 b3).2
    · exact h22.symm.trans (hdisj _ _ b2 b4).2
  · rintro ⟨n1, n2⟩ h
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    obtain ⟨⟨hs1, hs2⟩, h⟩ := h
    have hcl : cluster ends (n1 + n2) z = C := by
      by_contra hc
      simp [hc] at h
    rw [ite_eq_left hcl, mul_one] at h
    have hcross : ∀ e, n1 e + n2 e ≠ 0 → e ∈ innerEdges ends C ∨ e ∈ innerEdges ends Cᶜ := by
      intro e he
      have hiff : (ends e).1 ∈ C ↔ (ends e).2 ∈ C := by
        rw [← hcl]
        simp only [mem_cluster]
        exact ⟨fun h => h.tail ⟨e, mem_univ _, he, .inl rfl⟩,
          fun h => h.tail ⟨e, mem_univ _, he, .inr rfl⟩⟩
      rw [mem_innerEdges, mem_innerEdges, mem_compl, mem_compl]
      tauto
    set p : (E → ℕ) → E → ℕ := fun n e => if e ∈ innerEdges ends C then n e else 0 with hp
    set q : (E → ℕ) → E → ℕ := fun n e => if e ∈ innerEdges ends C then 0 else n e with hq
    have hpq : ∀ n, p n + q n = n := fun n => by
      funext e; simp only [hp, hq, Pi.add_apply]; split <;> simp
    have hpin : ∀ n e, p n e ≠ 0 → e ∈ innerEdges ends C := fun n e he => by
      by_contra h'; exact he (ite_eq_right h')
    have hqout : ∀ n : E → ℕ, (∀ e, n e ≠ 0 → n1 e + n2 e ≠ 0) →
        ∀ e, q n e ≠ 0 → e ∈ innerEdges ends Cᶜ := fun n hn e he => by
      simp only [hq] at he
      split at he
      · exact absurd rfl he
      next h' => exact (hcross e (hn e he)).resolve_left h'
    have hq1 := hqout n1 fun e h => by lia
    have hq2 := hqout n2 fun e h => by lia
    obtain ⟨s11, s12⟩ := (hsplit _ _ (hpin n1) hq1 A).mp (by rw [hpq, hs1])
    obtain ⟨s21, s22⟩ := (hsplit _ _ (hpin n2) hq2 B).mp (by rw [hpq, hs2])
    have hconn : ∀ v ∈ C, Connected ends univ (p n1 + p n2) z v := by
      refine (cluster_add_eq_iff hz (k := q n1 + q n2) (fun e he => ?_) fun e he => ?_).mp ?_
      · by_contra h'
        exact he (by simp [hp, h'])
      · rcases Nat.eq_zero_or_pos (q n1 e) with h0 | h0
        · exact hq2 e (by simpa [h0] using he)
        · exact hq1 e h0.ne'
      · have h' : p n1 + p n2 + (q n1 + q n2) = n1 + n2 := by
          conv_rhs => rw [← hpq n1, ← hpq n2]
          abel
        rw [h', hcl]
    refine ⟨⟨((p n1, p n2), (q n1, q n2)), ?_⟩, ?_⟩
    · have hfg : f (p n1, p n2) * g (q n1, q n2)
          = currentWeight J n1 * currentWeight J n2 := by
        simp only [hf, hg]
        rw [ite_eq_left (And.intro s11 s21), ite_eq_left hconn, ite_eq_left (And.intro s12 s22),
          mul_one, mul_one]
        conv_rhs => rw [← hpq n1, ← hpq n2, currentWeight_split J (hpin n1) hq1,
          currentWeight_split J (hpin n2) hq2]
        ring
      change f (p n1, p n2) * g (q n1, q n2) ≠ 0
      rwa [hfg]
    · simp only [hpq]
  · rintro ⟨⟨⟨m1, m2⟩, ⟨k1, k2⟩⟩, hr⟩
    have hne : f (m1, m2) * g (k1, k2) ≠ 0 := hr
    obtain ⟨a1, a2, a3, a4⟩ := hsupp _ hr
    dsimp only at a1 a2 a3 a4 ⊢
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hne
    simp only [hf, hg, ne_eq, ite_eq_right_iff, Classical.not_imp] at h1 h2
    obtain ⟨⟨s11, s21⟩, h1⟩ := h1
    obtain ⟨⟨s12, s22⟩, -⟩ := h2
    have hconn : ∀ v ∈ C, Connected ends univ (m1 + m2) z v := by
      by_contra h
      simp [h] at h1
    have hcl : cluster ends (m1 + k1 + (m2 + k2)) z = C := by
      rw [add_add_add_comm]
      refine (cluster_add_eq_iff hz (fun e he => ?_) fun e he => ?_).mpr hconn
      · rcases Nat.eq_zero_or_pos (m1 e) with h0 | h0
        · exact a2 e (by simpa [h0] using he)
        · exact a1 e h0.ne'
      · rcases Nat.eq_zero_or_pos (k1 e) with h0 | h0
        · exact a4 e (by simpa [h0] using he)
        · exact a3 e h0.ne'
    simp only [hf, hg]
    rw [ite_eq_left ⟨(hsplit _ _ a1 a3 A).mpr ⟨s11, s12⟩, (hsplit _ _ a2 a4 B).mpr ⟨s21, s22⟩⟩,
      ite_eq_left hcl, ite_eq_left (And.intro s11 s21), ite_eq_left hconn,
      ite_eq_left (And.intro s12 s22),
      currentWeight_split J a1 a3, currentWeight_split J a2 a4]
    ring

end PhysicsMath.Mathematics
