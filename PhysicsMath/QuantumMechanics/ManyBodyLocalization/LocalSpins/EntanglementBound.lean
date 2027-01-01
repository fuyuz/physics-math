module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import PhysicsMath.Mathematics.ProductBases
public import PhysicsMath.QuantumMechanics.ManyBodyLocalization.LocalSpins.Basic
public import PhysicsMath.QuantumMechanics.ManyBodyLocalization.ReducedState

/-!
# The entanglement grows at most like the logarithm of the time

The chain of conserved local spins, `H = ∑_Z J_Z σᶻ_Z`, is cut into a left part, the sites
`i < L`, and a right part. Assume that for every `r` the sum of `|J_Z|` over the sets `Z` that
contain sites on both sides and a site on the left at a distance more than `r` from the cut (the
site next to the cut has the distance 1) is at most `J e^{-r/ξ}`. Then for every initial product
state the entanglement entropy of the left part is

`S(t) ≤ log 2 · (ξ log⁺(J |t|) + 2 + 2 / (1 - e^{-2/ξ}))`

for all times, whatever the length of the chain. The sites far from the cut have not yet turned
their phases, so that they are still in their initial states; the entropy is at most the Shannon
entropy of a measurement that looks for the farthest site that is not.

## Physical assumptions
As in `Basic.lean`: no new postulate, `ħ = 1`; the couplings and the initial states of the spins
are inputs.

## Not covered
The matching lower bound `∝ log t` at intermediate times (Bardarson, Pollmann, Moore; Serbyn,
Papić, Abanin); initial states that are not products; that a given interacting Hamiltonian has
conserved local spins (see `Basic.lean`).

## Main definitions
- `productState φ`: the product of the states `φ i` of the sites
- `leftSites L`: the sites `i < L`
- `farCrossing r L`: the sets `Z` that cross the cut and reach more than `r` to its left

## Main results
- `entanglementEntropy_leftSites_le`: the bound above

## References
- M. Serbyn, Z. Papić, D. A. Abanin, *Universal slow growth of entanglement in interacting
  strongly disordered systems*, Phys. Rev. Lett. **110**, 260601 (2013)
- J. H. Bardarson, F. Pollmann, J. E. Moore, *Unbounded growth of entanglement in models of
  many-body localization*, Phys. Rev. Lett. **109**, 017202 (2012)
- D. A. Huse, R. Nandkishore, V. Oganesyan, Phys. Rev. B **90**, 174202 (2014)
-/

@[expose] public section

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumMechanics.ManyBodyLocalization

open Foundations MixedStates MixedStates.DensityOperator Entropy ManyBody ManyBody.Examples
  Mathematics StatisticalMechanics.Canonical

variable {N : ℕ}

/-- The product of the states `φ i` of the sites. -/
noncomputable def productState (φ : Site N → Fin 2 → ℂ) (hφ : ∀ i, ∑ q, ‖φ i q‖ ^ 2 = 1) :
    State (EuclideanSpace ℂ (Config (Spins N))) :=
  ⟨piProductVector φ, norm_piProductVector hφ⟩

/-- The sites `i < L`, left of the cut. -/
def leftSites (N L : ℕ) : Finset (Site N) := univ.filter fun i => i.1 < L

/-- The sets of sites that contain a site right of the cut and a site left of it at a distance
more than `r` from the cut. -/
def farCrossing (N L r : ℕ) : Finset (Finset (Site N)) :=
  univ.filter fun Z => (∃ i ∈ Z, i.1 + r < L) ∧ ∃ j ∈ Z, L ≤ j.1

/-- Gibbs' inequality with weights whose sum is at most one. -/
private theorem entropy_le_neg_sum_mul_log_of_sum_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {p w : ι → ℝ} (hp : IsDistribution p) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i ≤ 1) :
    entropy p ≤ -∑ i, p i * log (w i) := by
  set W := ∑ i, w i with hW
  have hW0 : 0 < W := sum_pos (fun i _ => hw i) univ_nonempty
  have hq : IsDistribution fun i => w i / W :=
    ⟨fun i => (div_pos (hw i) hW0).le, by rw [← sum_div, ← hW, div_self hW0.ne']⟩
  refine (entropy_le_neg_sum_mul_log hp hq fun i h => absurd h (div_pos (hw i) hW0).ne').trans ?_
  have h : ∀ i, p i * log (w i / W) = p i * log (w i) - p i * log W := fun i => by
    rw [log_div (hw i).ne' hW0.ne', mul_sub]
  simp only [h, sum_sub_distrib, ← sum_mul, hp.sum_eq_one, one_mul]
  have := log_nonpos hW0.le hw1
  linarith

/-- A weight on the excitation patterns: if at most `2^n` of them have their farthest excitation
at the distance `n`, then the weights `2^{-(r + 1 + 2 (n - r))}` have a sum of at most one. -/
private theorem sum_half_pow_le {ι : Type*} [Fintype ι] (m : ι → ℕ) (L r : ℕ) (hm : ∀ k, m k ≤ L)
    (hle : (univ.filter fun k => m k ≤ r).card ≤ 2 ^ r)
    (heq : ∀ n, (univ.filter fun k => m k = n).card ≤ 2 ^ n) :
    ∑ k, (1 / 2 : ℝ) ^ (r + 1 + 2 * (m k - r)) ≤ 1 := by
  have hnear : ∑ k with m k ≤ r, (1 / 2 : ℝ) ^ (r + 1 + 2 * (m k - r)) ≤ 1 / 2 := by
    have h : ∀ k ∈ univ.filter (fun k => m k ≤ r),
        (1 / 2 : ℝ) ^ (r + 1 + 2 * (m k - r)) = (1 / 2) ^ (r + 1) := fun k hk => by
      rw [Nat.sub_eq_zero_of_le (mem_filter.1 hk).2, mul_zero, add_zero]
    rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
    have hc : ((univ.filter fun k => m k ≤ r).card : ℝ) ≤ 2 ^ r := by exact_mod_cast hle
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  have hfar : ∑ k with ¬m k ≤ r, (1 / 2 : ℝ) ^ (r + 1 + 2 * (m k - r)) ≤ 1 / 2 := by
    rw [← sum_fiberwise_of_maps_to (t := range L) (g := fun k => m k - (r + 1)) fun k hk => by
      have := (mem_filter.1 hk).2
      have := hm k
      exact mem_range.2 (by omega)]
    have h : ∀ d ∈ range L,
        ∑ k ∈ univ.filter (fun k => ¬m k ≤ r) with m k - (r + 1) = d,
          (1 / 2 : ℝ) ^ (r + 1 + 2 * (m k - r)) ≤ (1 / 2) ^ d / 4 := by
      intro d _
      have hsub : (univ.filter fun k => ¬m k ≤ r).filter (fun k => m k - (r + 1) = d)
          ⊆ univ.filter fun k => m k = r + 1 + d := fun k hk => by
        simp only [mem_filter, mem_univ, true_and] at hk ⊢
        omega
      have hval : ∀ k ∈ (univ.filter fun k => ¬m k ≤ r).filter (fun k => m k - (r + 1) = d),
          (1 / 2 : ℝ) ^ (r + 1 + 2 * (m k - r)) = (1 / 2) ^ (r + 1 + 2 * (d + 1)) := fun k hk => by
        have h := (mem_filter.1 (hsub hk)).2
        congr 1
        omega
      rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
      have hc : (((univ.filter fun k => ¬m k ≤ r).filter
          fun k => m k - (r + 1) = d).card : ℝ) ≤ 2 ^ (r + 1 + d) := by
        exact_mod_cast (card_le_card hsub).trans (heq _)
      refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
      have e : r + 1 + 2 * (d + 1) = (r + 1 + d) + (d + 2) := by omega
      rw [e, pow_add (1 / 2 : ℝ) (r + 1 + d), ← mul_assoc, ← mul_pow, pow_add (1 / 2 : ℝ) d 2]
      norm_num
      ring
    refine (sum_le_sum h).trans ?_
    rw [← sum_div]
    have := sum_geometric_two_le L
    linarith
  rw [← sum_filter_add_sum_filter_not univ fun k => m k ≤ r]
  linarith

/-- The Shannon entropy of a distribution of excitation patterns whose farthest excitation `m k`
is farther than `s` with a probability of at most `ε s`. -/
private theorem entropy_le_of_tail {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    (hp : IsDistribution p) (m : ι → ℕ) (L r : ℕ) (hm : ∀ k, m k ≤ L)
    (hle : (univ.filter fun k => m k ≤ r).card ≤ 2 ^ r)
    (heq : ∀ n, (univ.filter fun k => m k = n).card ≤ 2 ^ n) (ε : ℕ → ℝ)
    (htail : ∀ s, ∑ k with s < m k, p k ≤ ε s) :
    entropy p ≤ log 2 * (r + 1 + 2 * ∑ s ∈ Ico r L, ε s) := by
  refine (entropy_le_neg_sum_mul_log_of_sum_le hp
    (w := fun k => (1 / 2 : ℝ) ^ (r + 1 + 2 * (m k - r))) (fun _ => by positivity)
    (sum_half_pow_le m L r hm hle heq)).trans ?_
  have hlog : ∀ k, p k * log ((1 / 2 : ℝ) ^ (r + 1 + 2 * (m k - r)))
      = -(log 2 * (p k * ((r : ℝ) + 1) + 2 * (p k * ((m k - r : ℕ) : ℝ)))) := fun k => by
    rw [log_pow, one_div, log_inv]
    push_cast
    ring
  have hcount : ∀ k, ((m k - r : ℕ) : ℝ) = ∑ s ∈ Ico r L, if s < m k then 1 else 0 := by
    intro k
    rw [sum_boole]
    have h : (Ico r L).filter (fun s => s < m k) = Ico r (m k) := by
      ext s
      have := hm k
      simp only [mem_filter, mem_Ico]
      omega
    rw [h, Nat.card_Ico]
  have hsum : ∑ k, p k * ((m k - r : ℕ) : ℝ) = ∑ s ∈ Ico r L, ∑ k with s < m k, p k := by
    simp only [hcount, mul_sum, mul_ite, mul_one, mul_zero, sum_filter]
    exact sum_comm
  simp only [hlog, sum_neg_distrib, neg_neg, ← mul_sum, sum_add_distrib, ← sum_mul,
    hp.sum_eq_one, one_mul]
  rw [hsum]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => htail s) zero_le_two) _)
    (log_nonneg one_le_two)

/-- `|e^{-itx} - e^{-ity}| ≤ |t| |x - y|`. -/
private theorem norm_oscillation_sub_le (x y t : ℝ) :
    ‖oscillation x t - oscillation y t‖ ≤ |t| * |x - y| := by
  have h : oscillation x t - oscillation y t
      = oscillation y t * (oscillation (x - y) t - 1) := by
    rw [mul_sub, mul_one, oscillation_mul_oscillation, add_sub_cancel]
  rw [h, norm_mul, norm_oscillation, one_mul, oscillation, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, mul_comm]

/-- The bound for a given distance `r`: if `|t|` times the sum of `|J_Z|` over `farCrossing N L s`
is at most `ε s`, the probability that the farthest site that has left its initial state is farther
than `s` from the cut is at most `ε s ^ 2`, and `S ≤ log 2 · (r + 1 + 2 ∑_{s ≥ r} ε s ^ 2)`. -/
theorem entanglementEntropy_leftSites_le_of_tail (J : Finset (Site N) → ℝ)
    (φ : Site N → Fin 2 → ℂ) (hφ : ∀ i, ∑ q, ‖φ i q‖ ^ 2 = 1) (L r : ℕ)
    {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1 (toObservable (localSpins J).hamiltonian) ψ)
    (h0 : ψ 0 = (productState φ hφ).vec) (t : ℝ)
    (χ : State (EuclideanSpace ℂ (Config (Spins N)))) (hχ : χ.vec = ψ t) (ε : ℕ → ℝ)
    (hε : ∀ s, |t| * ∑ Z ∈ farCrossing N L s, |J Z| ≤ ε s) :
    entanglementEntropy χ (leftSites N L)
      ≤ log 2 * (r + 1 + 2 * ∑ s ∈ Ico r L, ε s ^ 2) := by
  set X := leftSites N L with hX
  have hmemX : ∀ i : Site N, i ∈ X ↔ i.1 < L := fun i => by simp [hX, leftSites]
  -- the initial state is a product of a state of the left and a state of the right part
  set glue := fun (a : Inside (Spins N) X) (p : Outside (Spins N) X) =>
    (splitConfig (Q := Spins N) X).symm (a, p) with hglue
  have hin : ∀ a p (i : {i // i ∈ X}), glue a p i.1 = a i := fun a p i => dite_eq_left i.2
  have hout : ∀ a p (i : {i // i ∉ X}), glue a p i.1 = p i := fun a p i => dite_eq_right i.2
  set φX : {i // i ∈ X} → Fin 2 → ℂ := fun i => φ i.1 with hφX
  set φR : Outside (Spins N) X → ℂ := fun p => ∏ i : {i // i ∉ X}, φ i.1 (p i) with hφR
  have hprod : ∀ a p, ψ 0 (glue a p) = piProductVector φX a * φR p := by
    intro a p
    rw [h0]
    change (∏ i, φ i (glue a p i)) = (∏ i : {i // i ∈ X}, φ i.1 (a i)) * φR p
    rw [← prod_mul_prod_compl X, prod_subtype X (p := fun i => i ∈ X) (fun _ => Iff.rfl),
      prod_subtype Xᶜ (p := fun i => i ∉ X) (fun _ => mem_compl)]
    exact congrArg₂ _ (prod_congr rfl fun i _ => by rw [hin])
      (prod_congr rfl fun i _ => by rw [hout])
  have hR : ∑ p, ‖φR p‖ ^ 2 = 1 := by
    have h := norm_piProductVector (f := fun i : {i // i ∉ X} => φ i.1) fun i => hφ i.1
    have h2 := congrArg (· ^ 2) h
    simp only [EuclideanSpace.norm_sq_eq, one_pow] at h2
    exact h2
  -- the terms inside the left part, inside the right part, and across the cut
  set JL : Finset (Site N) → ℝ := fun Z => if Z ⊆ X then J Z else 0 with hJL
  set JR : Finset (Site N) → ℝ := fun Z => if ¬Z ⊆ X ∧ Disjoint Z X then J Z else 0 with hJR
  set JC : Finset (Site N) → ℝ := fun Z => if ¬Z ⊆ X ∧ ¬Disjoint Z X then J Z else 0 with hJC
  have hsplit : ∀ σ, energy J σ = energy JL σ + energy JR σ + energy JC σ := by
    intro σ
    simp only [energy, ← sum_add_distrib]
    refine sum_congr rfl fun Z _ => ?_
    by_cases h1 : Z ⊆ X
    · simp [hJL, hJR, hJC, h1]
    · by_cases h2 : Disjoint Z X <;> simp [hJL, hJR, hJC, h1, h2]
  set p₀ : Outside (Spins N) X := fun _ => 0 with hp₀
  set a₀ : Inside (Spins N) X := fun _ => 0 with ha₀
  have hEL : ∀ a p, energy JL (glue a p) = energy JL (glue a p₀) := by
    intro a p
    refine sum_congr rfl fun Z _ => ?_
    by_cases hZ : Z ⊆ X
    · rw [zValue_congr fun i hi => (hin a p ⟨i, hZ hi⟩).trans (hin a p₀ ⟨i, hZ hi⟩).symm]
    · simp [hJL, hZ]
  have hER : ∀ a p, energy JR (glue a p) = energy JR (glue a₀ p) := by
    intro a p
    refine sum_congr rfl fun Z _ => ?_
    by_cases hZ : ¬Z ⊆ X ∧ Disjoint Z X
    · rw [zValue_congr fun i hi =>
        (hout a p ⟨i, disjoint_left.1 hZ.2 hi⟩).trans
          (hout a₀ p ⟨i, disjoint_left.1 hZ.2 hi⟩).symm]
    · simp only [hJR, ite_eq_right hZ, zero_mul]
  -- the basis of the measurement
  set f : {i // i ∈ X} → Fin 2 → Fin 2 → ℂ := fun i => complementBasis (φX i) with hf
  set F : Inside (Spins N) X → EuclideanSpace ℂ (Inside (Spins N) X) :=
    fun k => piProductVector fun i => f i (k i) with hF
  have hFo : Orthonormal ℂ F := orthonormal_piProductVector fun i =>
    orthonormal_complementBasis (hφ i.1)
  set b : Inside (Spins N) X → EuclideanSpace ℂ (Inside (Spins N) X) := fun k =>
    WithLp.toLp 2 fun a => oscillation (energy JL (glue a p₀)) (-t) * F k a with hb
  have hphase : ∀ (E t : ℝ), conj (oscillation E t) * oscillation E t = 1 := fun E t => by
    rw [Complex.conj_mul', norm_oscillation, Complex.ofReal_one, one_pow]
  have hbo : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]
    intro k k'
    rw [← orthonormal_iff_ite.1 hFo k k', PiLp.inner_apply, PiLp.inner_apply]
    refine sum_congr rfl fun a _ => ?_
    simp only [RCLike.inner_apply, hb, map_mul]
    linear_combination F k' a * conj (F k a) * hphase (energy JL (glue a p₀)) (-t)
  have hcard : Fintype.card (Inside (Spins N) X)
      = Module.finrank ℂ (EuclideanSpace ℂ (Inside (Spins N) X)) :=
    finrank_euclideanSpace.symm
  set B := (basisOfOrthonormalOfCardEqFinrank hbo hcard).toOrthonormalBasis
    (by rwa [coe_basisOfOrthonormalOfCardEqFinrank]) with hB
  have hBapp : ∀ k, B k = b k := fun k => by
    simp [hB]
  -- the left part in the state of the right part `p`
  set u : Outside (Spins N) X → EuclideanSpace ℂ (Inside (Spins N) X) := fun p =>
    WithLp.toLp 2 fun a => oscillation (energy JC (glue a p)) (-t) * piProductVector φX a with hu
  have hprob : ∀ k, outcomeProb (reducedState χ X) B k
      = ∑ p, ‖φR p‖ ^ 2 * ‖⟪F k, u p⟫_ℂ‖ ^ 2 := by
    intro k
    rw [outcomeProb_reducedState]
    refine sum_congr rfl fun p _ => ?_
    have hamp : ∑ a, conj (B k a) * χ.vec (glue a p)
        = oscillation (energy JR (glue a₀ p)) (-t) * φR p * ⟪F k, u p⟫_ℂ := by
      rw [PiLp.inner_apply, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [hBapp, hχ, apply_evolution J h, hprod, hsplit, hEL a p, hER a p]
      have he : ∀ x y z s : ℝ, oscillation (x + y + z) s
          = oscillation x s * oscillation y s * oscillation z s := fun x y z s => by
        simp only [oscillation, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [he]
      simp only [RCLike.inner_apply, hb, hu, map_mul]
      linear_combination conj (F k a) * oscillation (energy JR (glue a₀ p)) (-t)
        * oscillation (energy JC (glue a p)) (-t) * piProductVector φX a * φR p
        * hphase (energy JL (glue a p₀)) (-t)
    change ‖∑ a, conj (B k a) * χ.vec (glue a p)‖ ^ 2 = _
    rw [hamp, norm_mul, norm_mul, norm_oscillation, one_mul, mul_pow]
  -- the farthest site that is not in its initial state
  set d : Inside (Spins N) X → {i // i ∈ X} → ℕ := fun k i =>
    if k i = 0 then 0 else L - i.1.1 with hd
  set m : Inside (Spins N) X → ℕ := fun k => univ.sup (d k) with hm
  have hlt : ∀ k s, s < m k ↔ ∃ i : {i // i ∈ X}, k i ≠ 0 ∧ i.1.1 + s < L := by
    intro k s
    rw [hm, Finset.lt_sup_iff]
    simp only [mem_univ, true_and, hd]
    refine exists_congr fun i => ?_
    split_ifs with hk
    · simp [hk]
    · simp only [hk, ne_eq, not_false_eq_true, true_and]
      omega
  have hmL : ∀ k, m k ≤ L := fun k => Finset.sup_le fun i _ => by
    simp only [hd]
    split_ifs <;> omega
  have hcount : ∀ n, (univ.filter fun k => m k ≤ n).card ≤ 2 ^ n := by
    intro n
    set S : Finset {i // i ∈ X} := univ.filter fun i => L ≤ i.1.1 + n with hS
    have hScard : S.card ≤ n := by
      have h : S.card ≤ (Ico (L - n) L).card := by
        refine card_le_card_of_injOn (fun i => i.1.1) (fun i hi => ?_) fun i _ j _ hij =>
          Subtype.ext (Subtype.ext hij)
        have h1 : L ≤ i.1.1 + n := (mem_filter.1 hi).2
        have h2 := (hmemX _).1 i.2
        exact mem_Ico.2 ⟨show L - n ≤ i.1.1 by omega, h2⟩
      rw [Nat.card_Ico] at h
      omega
    have hinj : (univ.filter fun k => m k ≤ n).card
        ≤ (univ : Finset (S → Fin 2)).card := by
      refine card_le_card_of_injOn (fun k i => k i.1) (fun _ _ => mem_univ _)
        fun k hk k' hk' hkk => funext fun i => ?_
      by_cases hi : i ∈ S
      · exact congrFun hkk ⟨i, hi⟩
      · have hzero : ∀ k : Inside (Spins N) X, m k ≤ n → k i = 0 := fun k hk => by
          by_contra hc
          refine hk.not_gt ((hlt k n).2 ⟨i, hc, ?_⟩)
          simpa [hS] using hi
        rw [hzero k (mem_filter.1 hk).2, hzero k' (mem_filter.1 hk').2]
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hinj
    exact hinj.trans (Nat.pow_le_pow_right two_pos hScard)
  -- the probability of a far excitation
  have htail : ∀ s, ∑ k with s < m k, outcomeProb (reducedState χ X) B k ≤ ε s ^ 2 := by
    intro s
    set Jr : Finset (Site N) → ℝ := fun Z => if Z ∈ farCrossing N L s then 0 else JC Z with hJr
    set v : Outside (Spins N) X → EuclideanSpace ℂ (Inside (Spins N) X) := fun p =>
      WithLp.toLp 2 fun a => oscillation (energy Jr (glue a p)) (-t) * piProductVector φX a with hv
    have hvan : ∀ p k, s < m k → ⟪F k, v p⟫_ℂ = 0 := by
      intro p k hk
      obtain ⟨i₀, hk0, hi0⟩ := (hlt k s).1 hk
      rw [PiLp.inner_apply]
      have hterm : ∀ a, ⟪F k a, v p a⟫_ℂ = (∏ i, conj (f i (k i) (a i)) * φX i (a i))
          * oscillation (energy Jr (glue a p)) (-t) := fun a => by
        simp only [RCLike.inner_apply, hF, hv, piProductVector_apply, map_prod, prod_mul_distrib]
        ring
      simp only [hterm]
      refine sum_prod_mul_eq_zero (fun i q => conj (f i (k i) q) * φX i q) _ i₀ ?_ fun a q => ?_
      · have h := orthonormal_complementBasis (hφ i₀.1) (k i₀) 0
        rw [ite_eq_right hk0] at h
        exact h
      · refine congrArg (oscillation · (-t)) (sum_congr rfl fun Z _ => ?_)
        by_cases hZ : Jr Z = 0
        · rw [hZ, zero_mul, zero_mul]
        have hi₀Z : i₀.1 ∉ Z := fun hmem => by
          refine hZ ?_
          simp only [hJr]
          split_ifs with hfar
          · rfl
          simp only [hJC]
          split_ifs with hc
          · refine absurd ?_ hfar
            obtain ⟨j, hj, hjX⟩ := not_subset.1 hc.1
            exact mem_filter.2 ⟨mem_univ _, ⟨_, hmem, hi0⟩, j, hj, by rw [hmemX] at hjX; omega⟩
          · rfl
        congr 1
        refine zValue_congr fun j hj => ?_
        by_cases hjX : j ∈ X
        · rw [hin _ p ⟨j, hjX⟩, hin a p ⟨j, hjX⟩, Function.update_of_ne]
          exact fun h => hi₀Z (congrArg Subtype.val h ▸ hj)
        · rw [hout _ p ⟨j, hjX⟩, hout a p ⟨j, hjX⟩]
    have hclose : ∀ p, ‖u p - v p‖ ≤ ε s := by
      intro p
      have hdiff : ∀ a, |energy JC (glue a p) - energy Jr (glue a p)|
          ≤ ∑ Z ∈ farCrossing N L s, |J Z| := by
        intro a
        rw [energy, energy, ← sum_sub_distrib, ← sum_ite_mem_eq (farCrossing N L s)]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Z _ => ?_)
        simp only [hJr]
        split_ifs with hfar
        · rw [zero_mul, sub_zero, abs_mul, abs_zValue, mul_one]
          simp only [hJC]
          split_ifs
          · exact le_rfl
          · rw [abs_zero]
            exact abs_nonneg _
        · rw [sub_self, abs_zero]
      have hε0 : 0 ≤ ε s := (mul_nonneg (abs_nonneg t)
        (sum_nonneg fun _ _ => abs_nonneg _)).trans (hε s)
      have hX1 := norm_piProductVector (f := φX) fun i => hφ i.1
      refine (sq_le_sq₀ (norm_nonneg _) hε0).1 ?_
      have hsq : ε s ^ 2 = ∑ a, (ε s * ‖piProductVector φX a‖) ^ 2 := by
        simp only [mul_pow, ← mul_sum]
        rw [← EuclideanSpace.norm_sq_eq, hX1, one_pow, mul_one]
      rw [hsq, EuclideanSpace.norm_sq_eq]
      refine sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      change ‖oscillation (energy JC (glue a p)) (-t) * piProductVector φX a
        - oscillation (energy Jr (glue a p)) (-t) * piProductVector φX a‖ ≤ _
      rw [← sub_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_oscillation_sub_le _ _ _).trans ?_) (norm_nonneg _)
      rw [abs_neg]
      exact (mul_le_mul_of_nonneg_left (hdiff a) (abs_nonneg _)).trans (hε s)
    have hbessel : ∀ p, ∑ k with s < m k, ‖⟪F k, u p⟫_ℂ‖ ^ 2 ≤ ε s ^ 2 := by
      intro p
      have h : ∀ k ∈ univ.filter (fun k => s < m k),
          ‖⟪F k, u p⟫_ℂ‖ ^ 2 = ‖⟪F k, u p - v p⟫_ℂ‖ ^ 2 := fun k hk => by
        rw [inner_sub_right, hvan p k (mem_filter.1 hk).2, sub_zero]
      rw [sum_congr rfl h]
      exact (hFo.sum_inner_products_le _).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hclose p) 2)
    simp only [hprob]
    rw [sum_comm]
    simp only [← mul_sum]
    refine (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hbessel p) (sq_nonneg _)).trans_eq ?_
    rw [← sum_mul, hR, one_mul]
  exact (vonNeumannEntropy_le_entropy_outcomeProb _ B).trans
    (entropy_le_of_tail (isDistribution_outcomeProb _ _) m L r hmL (hcount r)
      (fun n => (card_le_card fun k hk => mem_filter.2
        ⟨mem_univ _, (mem_filter.1 hk).2.le⟩).trans (hcount n)) _ htail)

/-- **The entanglement grows at most like the logarithm of the time**: if the couplings across the
cut that reach more than `r` to its left have a sum of at most `J₀ e^{-r/ξ}`, then for every
initial product state `S(t) ≤ log 2 · (ξ log⁺(J₀ |t|) + 2 + 2/(1 - e^{-2/ξ}))`, whatever the
length of the chain. -/
theorem entanglementEntropy_leftSites_le (J : Finset (Site N) → ℝ) (φ : Site N → Fin 2 → ℂ)
    (hφ : ∀ i, ∑ q, ‖φ i q‖ ^ 2 = 1) (L : ℕ) {J₀ ξ : ℝ} (hξ : 0 < ξ)
    (hJ : ∀ r : ℕ, ∑ Z ∈ farCrossing N L r, |J Z| ≤ J₀ * exp (-r / ξ))
    {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1 (toObservable (localSpins J).hamiltonian) ψ)
    (h0 : ψ 0 = (productState φ hφ).vec) (t : ℝ)
    (χ : State (EuclideanSpace ℂ (Config (Spins N)))) (hχ : χ.vec = ψ t) :
    entanglementEntropy χ (leftSites N L)
      ≤ log 2 * (ξ * log⁺ (J₀ * |t|) + 2 + 2 / (1 - exp (-2 / ξ))) := by
  have hJ₀ : 0 ≤ J₀ := by
    have h := (sum_nonneg fun _ _ => abs_nonneg _).trans (hJ 0)
    exact nonneg_of_mul_nonneg_left h (exp_pos _)
  set r := ⌈ξ * log⁺ (J₀ * |t|)⌉₊ with hr
  have hr0 : 0 ≤ ξ * log⁺ (J₀ * |t|) := mul_nonneg hξ.le posLog_nonneg
  have hr1 : (r : ℝ) ≤ ξ * log⁺ (J₀ * |t|) + 1 := (Nat.ceil_lt_add_one hr0).le
  have hx : J₀ * |t| ≤ exp (r / ξ) := by
    have h1 : log⁺ (J₀ * |t|) ≤ r / ξ := by
      rw [le_div_iff₀ hξ, mul_comm]
      exact Nat.le_ceil _
    rcases (mul_nonneg hJ₀ (abs_nonneg t)).eq_or_lt with h2 | h2
    · rw [← h2]
      exact (exp_pos _).le
    · refine (exp_log h2).symm.le.trans (exp_le_exp.2 (le_trans ?_ h1))
      exact le_max_right _ _
  set q := exp (-2 / ξ) with hq
  have hq0 : 0 ≤ q := (exp_pos _).le
  have hq1 : q < 1 := by
    rw [hq, exp_lt_one_iff, neg_div]
    exact neg_neg_of_pos (div_pos two_pos hξ)
  have hsum : ∑ s ∈ Ico r L, (|t| * (J₀ * exp (-s / ξ))) ^ 2 ≤ (1 - q)⁻¹ := by
    rw [sum_Ico_eq_sum_range]
    have hterm : ∀ n : ℕ, (|t| * (J₀ * exp (-(r + n : ℕ) / ξ))) ^ 2 ≤ q ^ n := by
      intro n
      have h1 : |t| * (J₀ * exp (-(r + n : ℕ) / ξ)) ≤ exp (-n / ξ) := by
        have e : exp (-(r + n : ℕ) / ξ) = exp (-n / ξ) * exp (-r / ξ) := by
          rw [← exp_add]
          congr 1
          push_cast
          ring
        have e1 : exp (r / ξ) * exp (-r / ξ) = 1 := by
          rw [← exp_add, neg_div, add_neg_cancel, exp_zero]
        have h2 := mul_le_mul_of_nonneg_right hx (exp_pos (-r / ξ)).le
        rw [e1] at h2
        calc |t| * (J₀ * exp (-(r + n : ℕ) / ξ))
            = exp (-n / ξ) * (J₀ * |t| * exp (-r / ξ)) := by rw [e]; ring
          _ ≤ exp (-n / ξ) * 1 := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
          _ = exp (-n / ξ) := mul_one _
      refine (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _)
        (mul_nonneg hJ₀ (exp_pos _).le)) h1 2).trans_eq ?_
      rw [hq, ← exp_natCast_mul, ← exp_natCast_mul]
      congr 1
      push_cast
      ring
    refine (sum_le_sum fun n _ => hterm n).trans ?_
    rw [← tsum_geometric_of_lt_one hq0 hq1]
    exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun n _ => pow_nonneg hq0 n
  refine (entanglementEntropy_leftSites_le_of_tail J φ hφ L r h h0 t χ hχ
    (fun s => |t| * (J₀ * exp (-s / ξ)))
    fun s => mul_le_mul_of_nonneg_left (hJ s) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left ?_ (log_nonneg one_le_two))
  rw [div_eq_mul_inv]
  linarith

end PhysicsMath.QuantumMechanics.ManyBodyLocalization
