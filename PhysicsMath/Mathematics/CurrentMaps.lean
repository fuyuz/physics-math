module

public import PhysicsMath.Mathematics.CurrentInequalities

/-!
# Correlations under maps of graphs

How the correlations of a finite ferromagnet change when the graph is mapped to another one: they
increase when the graph is embedded in a larger one, and when vertices are identified. Both follow
from Griffiths' inequalities. No physical assumption is used.

## Main results
- `currentCorr_le_of_embedding`: a subgraph with smaller couplings has smaller correlations
- `currentCorr_le_identify`: identifying vertices increases the correlations

## References
- R. B. Griffiths, *Correlations in Ising ferromagnets*, J. Math. Phys. **8**, 478 (1967)
-/

@[expose] public section

open Finset Real
open scoped NNReal symmDiff

namespace PhysicsMath.Mathematics

variable {V W E E' : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

omit [Fintype V] in
theorem setChar_pair (a b : V) (σ : V → ℤˣ) : setChar ({a} ∆ {b}) σ = σ a * σ b := by
  rw [← setChar_mul, MonoidHom.mul_apply, setChar_apply, setChar_apply, prod_singleton,
    prod_singleton]

omit [DecidableEq E] [DecidableEq E'] in
/-- **Embedding a graph in a larger one increases the correlations.** The edges of the first graph
with a nonzero coupling form the set `s`; they are mapped injectively by `ψ`, compatibly with the
injective map `φ` of the vertices, to edges with at least as large couplings. -/
theorem currentCorr_le_of_embedding (ends : E → V × V) (ends' : E' → W × W) (J : E → ℝ≥0)
    (J' : E' → ℝ≥0) (φ : V → W) (hφ : Function.Injective φ) (ψ : E → E') (s : Finset E)
    (hψ : Set.InjOn ψ s) (hends : ∀ e ∈ s, ends' (ψ e) = (φ (ends e).1, φ (ends e).2))
    (hle : ∀ e ∈ s, J e ≤ J' (ψ e)) (h0 : ∀ e ∉ s, J e = 0) (a b : V) :
    currentCorr ends J ({a} ∆ {b}) ≤ currentCorr ends' J' ({φ a} ∆ {φ b}) := by
  classical
  -- The couplings of the image, and zero elsewhere.
  set K : E' → ℝ≥0 := fun e' => ∑ e ∈ s with ψ e = e', J e with hK
  have himage : ∀ e ∈ s, K (ψ e) = J e := fun e he => by
    have : s.filter (fun x => ψ x = ψ e) = {e} := by
      ext x
      rw [mem_filter, mem_singleton]
      refine ⟨fun h => hψ h.1 he h.2, fun h => ?_⟩
      subst h
      exact ⟨he, rfl⟩
    rw [hK]; dsimp only
    rw [this, sum_singleton]
  have hzero : ∀ e' ∉ s.image ψ, K e' = 0 := fun e' he' =>
    sum_eq_zero fun e he => by
      rw [mem_filter] at he
      exact absurd (mem_image.mpr ⟨e, he.1, he.2⟩) he'
  have hKJ : ∀ e', K e' ≤ J' e' := fun e' => by
    by_cases h : e' ∈ s.image ψ
    · obtain ⟨e, he, rfl⟩ := mem_image.mp h
      rw [himage e he]; exact hle e he
    · rw [hzero e' h]; exact zero_le
  refine le_trans (le_of_eq ?_) (currentCorr_mono ends' hKJ _)
  set res : (W → ℤˣ) →* (V → ℤˣ) := MonoidHom.mk' (fun σ => σ ∘ φ) fun _ _ => rfl with hres
  have hsurj : Function.Surjective res := fun τ =>
    ⟨Function.extend φ τ 1, funext fun v => hφ.extend_apply _ _ v⟩
  have hres_apply : ∀ (σ : W → ℤˣ) (v : V), res σ v = σ (φ v) := fun _ _ => rfl
  have hw : ∀ σ : W → ℤˣ,
      characterWeight (fun e => (K e : ℝ)) (fun e => setChar (edgeSet ends' e)) σ
        = characterWeight (fun e => (J e : ℝ)) (fun e => setChar (edgeSet ends e)) (res σ) := by
    intro σ
    unfold characterWeight
    refine congrArg _ ?_
    rw [← sum_subset (subset_univ (s.image ψ)) fun e' _ h => by
        simp [hzero e' h],
      ← sum_subset (s₁ := s) (subset_univ s) fun e _ h => by
        simp [h0 e h], sum_image hψ]
    refine sum_congr rfl fun e he => ?_
    dsimp only
    rw [himage e he, edgeSet, edgeSet, hends e he, setChar_pair, setChar_pair, hres_apply,
      hres_apply]
  have hf : ∀ σ : W → ℤˣ, setChar ({φ a} ∆ {φ b}) σ = setChar ({a} ∆ {b}) (res σ) := fun σ => by
    rw [setChar_pair, setChar_pair, hres_apply, hres_apply]
  set c := (univ.filter fun σ => res σ = 1).card with hc
  have hsum : ∀ F : (V → ℤˣ) → ℝ, ∑ σ, F (res σ) = c * ∑ τ, F τ := fun F => by
    rw [← sum_fiberwise univ res, mul_sum]
    refine sum_congr rfl fun τ _ => ?_
    rw [sum_congr rfl (g := fun _ => F τ) fun σ hσ => by rw [(mem_filter.mp hσ).2], sum_const,
      nsmul_eq_mul, hc, MonoidHom.card_fiber_eq_of_mem_range res (hsurj τ) ⟨1, map_one res⟩]
  have hc0 : (c : ℝ) ≠ 0 := by
    have h1 : (1 : W → ℤˣ) ∈ univ.filter (fun σ => res σ = 1) :=
      mem_filter.mpr ⟨mem_univ _, map_one res⟩
    rw [Nat.cast_ne_zero, hc]
    exact (card_pos.mpr ⟨1, h1⟩).ne'
  unfold currentCorr characterExpect
  simp only [hw, hf]
  rw [hsum fun τ => signValue (setChar ({a} ∆ {b}) τ)
      * characterWeight (fun e => (J e : ℝ)) (fun e => setChar (edgeSet ends e)) τ,
    hsum fun τ => characterWeight (fun e => (J e : ℝ)) (fun e => setChar (edgeSet ends e)) τ,
    mul_div_mul_left _ _ hc0]

omit [DecidableEq E] in
/-- **Identifying vertices increases the correlations**: a positive reweighting forces the spins of
identified vertices to agree. -/
theorem currentCorr_le_identify (ends : E → V × V) (J : E → ℝ≥0) (f : V → W)
    (hf : Function.Surjective f) (a b : V) :
    currentCorr ends J ({a} ∆ {b})
      ≤ currentCorr (fun e => (f (ends e).1, f (ends e).2)) J ({f a} ∆ {f b}) := by
  set g := Function.surjInv hf with hg
  have hfg : ∀ w, f (g w) = w := Function.surjInv_eq hf
  set F : (V → ℤˣ) → ℝ := fun σ => ∏ v, (1 + 1 * signValue (setChar ({v} ∆ {g (f v)}) σ)) with hF
  set ext : (W → ℤˣ) → (V → ℤˣ) := fun τ => τ ∘ f with hext
  have hinj : Function.Injective ext := fun τ τ' h => funext fun w => by
    have := congrFun h (g w)
    simpa [hext, hfg] using this
  have hFext : ∀ τ, F (ext τ) = 2 ^ Fintype.card V := fun τ => by
    rw [hF, ← card_univ, ← prod_const]
    refine prod_congr rfl fun v _ => ?_
    rw [setChar_pair]
    change 1 + 1 * signValue (τ (f v) * τ (f (g (f v)))) = 2
    rw [hfg, Int.units_mul_self, signValue_one]
    norm_num
  have hFzero : ∀ σ, σ ∉ Set.range ext → F σ = 0 := by
    intro σ hσ
    by_contra h0
    refine hσ ⟨σ ∘ g, funext fun v => ?_⟩
    have := prod_ne_zero_iff.mp h0 v (mem_univ v)
    rw [setChar_pair] at this
    change σ (g (f v)) = σ v
    rcases Int.units_eq_one_or (σ v) with h1 | h1 <;>
      rcases Int.units_eq_one_or (σ (g (f v))) with h2 | h2 <;> simp [h1, h2] at this ⊢
  set K : E → ℝ := fun e => (J e : ℝ) with hK
  set χ : E → (V → ℤˣ) →* ℤˣ := fun e => setChar (edgeSet ends e) with hχ
  set χ' : E → (W → ℤˣ) →* ℤˣ :=
    fun e => setChar (edgeSet (fun e => (f (ends e).1, f (ends e).2)) e) with hχ'
  have hw : ∀ τ, characterWeight K χ (ext τ) = characterWeight K χ' τ := fun τ => by
    unfold characterWeight
    refine congrArg _ (sum_congr rfl fun e _ => ?_)
    simp only [hχ, hχ', edgeSet, setChar_pair]
    rfl
  have hsum : ∀ h : (V → ℤˣ) → ℝ, ∑ σ, h σ * F σ * characterWeight K χ σ
      = 2 ^ Fintype.card V * ∑ τ, h (ext τ) * characterWeight K χ' τ := by
    intro h
    rw [mul_sum]
    symm
    refine Fintype.sum_of_injective ext hinj _ _ (fun σ hσ => ?_) (fun τ => ?_)
    · rw [hFzero σ hσ, mul_zero, zero_mul]
    · rw [hFext, hw]; ring
  have hFsum : ∑ σ, F σ * characterWeight K χ σ
      = 2 ^ Fintype.card V * ∑ τ, characterWeight K χ' τ := by
    simpa using hsum fun _ => 1
  have hpos : 0 < characterExpect K χ F := by
    refine div_pos ?_ sum_characterWeight_pos
    rw [hFsum]
    exact mul_pos (by positivity) sum_characterWeight_pos
  have h := characterExpect_le_prod (χ := χ) (K := K) (fun e => (J e).2) (setChar ({a} ∆ {b})) univ
    (fun _ => 1) (fun _ => 1) (fun v => setChar ({v} ∆ {g (f v)})) (fun _ _ => zero_le_one)
    (fun _ _ => zero_le_one) (F := F) (fun _ => rfl) hpos
  refine h.trans_eq ?_
  unfold currentCorr characterExpect
  rw [div_div_div_cancel_right₀ sum_characterWeight_pos.ne', hsum, hFsum,
    mul_div_mul_left _ _ (by positivity)]
  congr 1
  refine sum_congr rfl fun τ _ => ?_
  dsimp only
  rw [setChar_pair, setChar_pair]
  rfl

omit [DecidableEq E] in
/-- The correlations depend continuously on the couplings. -/
theorem continuous_currentCorr {X : Type*} [TopologicalSpace X] (ends : E → V × V)
    (J : X → E → ℝ≥0) (hJ : ∀ e, Continuous fun x => J x e) (A : Finset V) :
    Continuous fun x => currentCorr ends (J x) A := by
  unfold currentCorr characterExpect characterWeight
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  exact (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'

omit [DecidableEq E] in
/-- A correlation is positive if one current with these sources has a positive weight. -/
theorem currentCorr_pos_of_edge (ends : E → V × V) (J : E → ℝ≥0) (e : E) (he : J e ≠ 0) :
    0 < currentCorr ends J (edgeSet ends e) := by
  classical
  refine (currentCorr_nonneg ends J _).lt_of_ne fun h => ?_
  have hsum := currentSum_eq_currentCorr ends J (edgeSet ends e)
  rw [← h, ENNReal.ofReal_zero, zero_mul] at hsum
  have hs : sources ends (Pi.single e 1) = edgeSet ends e := by
    ext w
    rw [mem_sources, sum_eq_single e (fun f _ hf => by simp [hf]) (by simp)]
    by_cases hw : w ∈ edgeSet ends e <;> simp [hw]
  have hle : currentWeight J (Pi.single e 1) ≤ currentSum ends J (edgeSet ends e) :=
    (le_tsum _ (Pi.single e 1)).trans_eq' (by rw [ite_eq_left hs])
  rw [hsum, nonpos_iff_eq_zero, currentWeight, prod_eq_zero_iff] at hle
  obtain ⟨f, -, hf⟩ := hle
  rw [ENNReal.div_eq_zero_iff] at hf
  rcases hf with hf | hf
  · have := pow_eq_zero_iff'.mp hf
    by_cases hfe : f = e
    · subst hfe
      exact he (by exact_mod_cast this.1)
    · simp [hfe] at this
  · exact ENNReal.natCast_ne_top _ hf

end PhysicsMath.Mathematics
