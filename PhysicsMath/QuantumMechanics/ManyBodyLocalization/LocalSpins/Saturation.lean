module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import PhysicsMath.Mathematics.TimeAverage
public import PhysicsMath.QuantumMechanics.ManyBodyLocalization.LocalSpins.Dephasing

/-!
# At late times the entanglement is that of a large system, although nothing is transported

Conserved local spins with fields and couplings of pairs, all spins initially along `x`, and a
part `X` of `n` spins with `m` spins outside. The purity of the state of `X` is

`4^{-n} ∑_{s, s' ∈ {±1}ⁿ} ∏_{j ∉ X} cos² (∑_{i ∈ X} J_{ij} (s_i - s'_i) t)`.

If the couplings between `X` and the rest are linearly independent over `ℚ`, the mean of the purity
over all times is `2^{-n} + 2^{-m} - 2^{-n-m}`, that of a random state, and the mean of the
entanglement entropy is at least `-log` of this number, `≥ (min n m - 1) log 2`: it grows with the
size of the system, although no `σᶻ_i` ever changes. With one coupling and two spins the entropy
oscillates between `0` and `log 2`. Without couplings across the cut there is no entanglement.

## Physical assumptions
As in `Basic.lean`: no new postulate, `ħ = 1`.

## Not covered
The time that the saturation takes; couplings of three and more spins; initial states other than
all spins along `x`; fluctuations of the entropy around its mean.

## Main results
- `purity_pairCouplings`: the formula for the purity
- `tendsto_timeAverage_purity`: its mean over all times
- `neg_log_le_liminf_timeAverage_entanglement`, `le_liminf_timeAverage_entanglement`: the mean of
  the entanglement entropy
- `entanglementEntropy_eq_zero_of_no_crossing`: without couplings across the cut
- `entanglementEntropy_two_spins_eq_zero`, `entanglementEntropy_two_spins_eq_log_two`: two spins
- `exists_linearIndependent_couplings`: such couplings exist

## References
- M. Serbyn, Z. Papić, D. A. Abanin, Phys. Rev. Lett. **110**, 260601 (2013)
- J. H. Bardarson, F. Pollmann, J. E. Moore, Phys. Rev. Lett. **109**, 017202 (2012)
-/

@[expose] public section

open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate Topology

namespace PhysicsMath.QuantumMechanics.ManyBodyLocalization

open Foundations MixedStates MixedStates.DensityOperator Entropy ManyBody ManyBody.Examples
  Mathematics

variable {N : ℕ}

/-- The frequency `c_j(a, b) = ∑_{i ∈ X} J_{ij} (a_i - b_i)` of the spin `j` outside `X`, for two
configurations `a`, `b` of `X`. -/
noncomputable def crossFrequency (V : Site N → Site N → ℝ) (X : Finset (Site N))
    (a b : Inside (Spins N) X) (j : {j // j ∉ X}) : ℝ :=
  ∑ i : {i // i ∈ X}, V i.1 j.1 * (spinSign (a i) - spinSign (b i))

/-- The difference of the energies of two configurations that agree outside `X`. -/
private theorem energy_glue_sub (f : Site N → ℝ) {V : Site N → Site N → ℝ}
    (hV : ∀ i j, V i j = V j i) (X : Finset (Site N)) (a b : Inside (Spins N) X) :
    ∃ E : ℝ, ∀ p : Outside (Spins N) X,
      energy (pairCouplings f V) ((splitConfig (Q := Spins N) X).symm (a, p))
        - energy (pairCouplings f V) ((splitConfig (Q := Spins N) X).symm (b, p))
        = E + ∑ j, spinSign (p j) * crossFrequency V X a b j := by
  set glue := fun (a : Inside (Spins N) X) (p : Outside (Spins N) X) =>
    (splitConfig (Q := Spins N) X).symm (a, p) with hglue
  have hin : ∀ a p (i : {i // i ∈ X}), glue a p i.1 = a i := fun a p i => dite_eq_left i.2
  have hout : ∀ a p (i : {i // i ∉ X}), glue a p i.1 = p i := fun a p i => dite_eq_right i.2
  set W : Site N → Site N → ℝ := fun i j => if i = j then 0 else V i j with hW
  have hsplit : ∀ F : Site N → ℝ, ∑ i, F i
      = (∑ i : {i // i ∈ X}, F i.1) + ∑ j : {j // j ∉ X}, F j.1 := by
    intro F
    rw [← sum_add_sum_compl X, sum_subtype X (p := fun i => i ∈ X) (fun _ => Iff.rfl),
      sum_subtype Xᶜ (p := fun i => i ∉ X) (fun _ => mem_compl)]
  -- fields and interactions inside `X`, outside `X`, and across
  set EX : Inside (Spins N) X → ℝ := fun a => (∑ i : {i // i ∈ X}, f i.1 * spinSign (a i))
    + (∑ i : {i // i ∈ X}, ∑ k : {i // i ∈ X},
        W i.1 k.1 * (spinSign (a i) * spinSign (a k))) / 2 with hEX
  set ER : Outside (Spins N) X → ℝ := fun p => (∑ j : {j // j ∉ X}, f j.1 * spinSign (p j))
    + (∑ j : {j // j ∉ X}, ∑ k : {j // j ∉ X},
        W j.1 k.1 * (spinSign (p j) * spinSign (p k))) / 2 with hER
  have henergy : ∀ a p, energy (pairCouplings f V) (glue a p)
      = EX a + ER p + ∑ j : {j // j ∉ X}, ∑ i : {i // i ∈ X},
          V i.1 j.1 * (spinSign (a i) * spinSign (p j)) := by
    intro a p
    have hcross : ∀ (i : {i // i ∈ X}) (j : {j // j ∉ X}), W i.1 j.1 = V i.1 j.1
        ∧ W j.1 i.1 = V i.1 j.1 := by
      intro i j
      have h : i.1 ≠ j.1 := fun h => j.2 (h ▸ i.2)
      simp only [hW, ite_eq_right h, ite_eq_right h.symm, hV j.1 i.1, and_self]
    rw [energy_pairCouplings]
    change _ + (∑ i, ∑ j, W i j * (spinSign (glue a p i) * spinSign (glue a p j))) / 2 = _
    simp only [hsplit, hin, hout, sum_add_distrib, hcross, hEX, hER]
    rw [sum_comm (f := fun (i : {i // i ∈ X}) (j : {j // j ∉ X}) =>
      V i.1 j.1 * (spinSign (a i) * spinSign (p j)))]
    have h : ∑ j : {j // j ∉ X}, ∑ i : {i // i ∈ X},
          V i.1 j.1 * (spinSign (p j) * spinSign (a i))
        = ∑ j : {j // j ∉ X}, ∑ i : {i // i ∈ X},
          V i.1 j.1 * (spinSign (a i) * spinSign (p j)) :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [h]
    ring
  refine ⟨EX a - EX b, fun p => ?_⟩
  change energy (pairCouplings f V) (glue a p) - energy (pairCouplings f V) (glue b p) = _
  have h : ∑ j : {j // j ∉ X}, spinSign (p j) * crossFrequency V X a b j
      = (∑ j : {j // j ∉ X}, ∑ i : {i // i ∈ X}, V i.1 j.1 * (spinSign (a i) * spinSign (p j)))
        - ∑ j : {j // j ∉ X}, ∑ i : {i // i ∈ X},
          V i.1 j.1 * (spinSign (b i) * spinSign (p j)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [crossFrequency, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [henergy, henergy, h]
  ring

/-- `∑_{s = ±1} e^{i s c t} = 2 cos (c t)`, for all spins at once. -/
private theorem sum_oscillation_spins {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ)
    (t : ℝ) :
    ∑ p : ι → Fin 2, oscillation (∑ j, spinSign (p j) * c j) t
      = ∏ j, (2 * cos (c j * t) : ℂ) := by
  have h1 : ∀ p : ι → Fin 2, oscillation (∑ j, spinSign (p j) * c j) t
      = ∏ j, oscillation (spinSign (p j) * c j) t := by
    intro p
    simp only [oscillation, ← Complex.exp_sum]
    congr 1
    push_cast
    simp only [sum_mul]
  have h2 : ∀ j, ∑ q, oscillation (spinSign q * c j) t = 2 * (cos (c j * t) : ℂ) := by
    intro j
    simp only [Fin.sum_univ_two, spinSign_zero, spinSign_one, oscillation]
    rw [Complex.ofReal_cos, Complex.two_cos]
    congr 1 <;> (congr 1; push_cast; ring)
  simp only [h1, ← h2]
  exact (Fintype.prod_sum fun j q => oscillation (spinSign q * c j) t).symm

/-- **The purity** of the state of `X`:
`4^{-n} ∑_{a b} ∏_{j ∉ X} cos² (c_j(a, b) t)`. -/
theorem purity_pairCouplings (f : Site N → ℝ) {V : Site N → Site N → ℝ}
    (hV : ∀ i j, V i j = V j i) (X : Finset (Site N))
    {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1
      (toObservable (localSpins (pairCouplings f V)).hamiltonian) ψ)
    (h0 : ψ 0 = (xState N).vec) (t : ℝ)
    (χ : State (EuclideanSpace ℂ (Config (Spins N)))) (hχ : χ.vec = ψ t) :
    (reducedState χ X).purity
      = (4⁻¹ : ℝ) ^ X.card * ∑ a : Inside (Spins N) X, ∑ b : Inside (Spins N) X,
          ∏ j, cos (crossFrequency V X a b j * t) ^ 2 := by
  set m := Fintype.card {j // j ∉ X} with hm
  have hcard : X.card + m = N := by
    have h : Fintype.card (Site N) = N := by simp
    have hX : Fintype.card {i // i ∈ X} = X.card := Fintype.card_coe X
    rw [hm, Fintype.card_subtype_compl, h, hX]
    exact Nat.add_sub_cancel' ((card_le_univ X).trans_eq h)
  have hρ : ∀ a b, ‖reducedMatrix (⇑χ.vec) X a b‖
      = (2⁻¹ : ℝ) ^ N * (2 ^ m * ∏ j, |cos (crossFrequency V X a b j * t)|) := by
    intro a b
    obtain ⟨E, hE⟩ := energy_glue_sub f hV X a b
    have hterm : ∀ p : Outside (Spins N) X,
        χ.vec ((splitConfig X).symm (a, p)) * conj (χ.vec ((splitConfig X).symm (b, p)))
          = (2⁻¹ : ℂ) ^ N * oscillation E (-t)
            * oscillation (∑ j, spinSign (p j) * crossFrequency V X a b j) (-t) := by
      intro p
      rw [hχ, apply_evolution _ h t ((splitConfig X).symm (a, p)),
        apply_evolution _ h t ((splitConfig X).symm (b, p)), h0, map_mul, conj_oscillation]
      rw [mul_mul_mul_comm, mul_comm ((xState N).vec _), conj_xState_mul_xState, mul_comm,
        mul_assoc]
      -- the two phases combine to one with the difference of the energies
      rw [oscillation_mul_oscillation, ← sub_eq_add_neg, hE, ← oscillation_mul_oscillation,
        ← mul_assoc]
    rw [reducedMatrix_apply]
    simp only [hterm, ← mul_sum]
    rw [sum_oscillation_spins, norm_mul, norm_mul, norm_oscillation, mul_one, norm_pow,
      norm_prod]
    congr 1
    · simp
    rw [hm, ← card_univ, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [norm_mul, RCLike.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, mul_neg, cos_neg]
  have hsq : ∀ a b, ‖reducedMatrix (⇑χ.vec) X a b‖ ^ 2
      = (4⁻¹ : ℝ) ^ X.card * ∏ j, cos (crossFrequency V X a b j * t) ^ 2 := by
    intro a b
    have e : ((2⁻¹ : ℝ) ^ N * 2 ^ m) ^ 2 = 4⁻¹ ^ X.card := by
      have h2 : (2⁻¹ : ℝ) ^ m * 2 ^ m = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
      have hN : (2⁻¹ : ℝ) ^ N = 2⁻¹ ^ X.card * 2⁻¹ ^ m := by rw [← pow_add, hcard]
      rw [hN, mul_assoc, h2, mul_one, ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hρ, ← mul_assoc, mul_pow, e, ← prod_pow]
    simp only [sq_abs]
  rw [purity_reducedState]
  simp only [hsq, ← mul_sum]

/-- The linear independence of the couplings separates the frequencies: for `a ≠ b` the sums
`∑_j s_j c_j(a, b)` differ for different configurations `s` outside `X`. -/
private theorem eq_of_sum_crossFrequency_eq {V : Site N → Site N → ℝ} {X : Finset (Site N)}
    (hind : LinearIndependent ℚ fun c : {i // i ∈ X} × {j // j ∉ X} => V c.1.1 c.2.1)
    {a b : Inside (Spins N) X} (hab : a ≠ b) {p q : Outside (Spins N) X}
    (h : ∑ j, spinSign (p j) * crossFrequency V X a b j
      = ∑ j, spinSign (q j) * crossFrequency V X a b j) : p = q := by
  set s : Fin 2 → ℚ := fun k => if k = 0 then 1 else -1 with hs
  have hcast : ∀ k, (s k : ℝ) = spinSign k := fun k => by
    simp only [hs, spinSign]
    split_ifs <;> simp
  have hsinj : ∀ k l, s k = s l → k = l := fun k l hkl => by
    revert hkl
    fin_cases k <;> fin_cases l <;> norm_num [hs]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hab
  have hzero : ∑ c : {i // i ∈ X} × {j // j ∉ X},
      ((s (a c.1) - s (b c.1)) * (s (p c.2) - s (q c.2))) • V c.1.1 c.2.1 = 0 := by
    have h' := sub_eq_zero.2 h
    rw [← sum_sub_distrib] at h'
    rw [Fintype.sum_prod_type_right, ← h']
    refine sum_congr rfl fun j _ => ?_
    rw [crossFrequency, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Rat.smul_def]
    push_cast [hcast]
    ring
  funext j
  have := Fintype.linearIndependent_iff.1 hind _ hzero (i₀, j)
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd (hsinj _ _ (sub_eq_zero.1 h1)) hi₀
  · exact hsinj _ _ (sub_eq_zero.1 h1)

/-- The mean over all times of the purity. For couplings across the cut that are linearly
independent over `ℚ` it is `2^{-n} + 2^{-m} - 2^{-n-m}`. -/
theorem tendsto_timeAverage_sum_prod_cos_sq {V : Site N → Site N → ℝ} {X : Finset (Site N)}
    (hind : LinearIndependent ℚ fun c : {i // i ∈ X} × {j // j ∉ X} => V c.1.1 c.2.1) :
    Tendsto (timeAverage fun t => (4⁻¹ : ℝ) ^ X.card * ∑ a : Inside (Spins N) X,
        ∑ b : Inside (Spins N) X, ∏ j, cos (crossFrequency V X a b j * t) ^ 2) atTop
      (𝓝 ((2⁻¹ : ℝ) ^ X.card + 2⁻¹ ^ Xᶜ.card - 2⁻¹ ^ N)) := by
  set m := Fintype.card {j // j ∉ X} with hm
  have hn : Fintype.card (Inside (Spins N) X) = 2 ^ X.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hO : Fintype.card (Outside (Spins N) X) = 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hm' : Xᶜ.card = m := by
    rw [hm, Fintype.card_of_subtype Xᶜ fun _ => mem_compl]
  have hcard : X.card + m = N := by
    rw [← hm', card_add_card_compl]
    simp
  set ω : Inside (Spins N) X → Inside (Spins N) X → Outside (Spins N) X → ℝ := fun a b p =>
    ∑ j, spinSign (p j) * crossFrequency V X a b j with hω
  have hsq : ∀ a b t, ∏ j, cos (crossFrequency V X a b j * t) ^ 2
      = ‖∑ p, oscillation (ω a b p) t * (2⁻¹ : ℂ) ^ m‖ ^ 2 := by
    intro a b t
    have h2 : (2 : ℂ) ^ m * 2⁻¹ ^ m = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    rw [← sum_mul, sum_oscillation_spins, prod_mul_distrib, prod_const, card_univ, ← hm,
      mul_right_comm, h2, one_mul, norm_prod, ← prod_pow]
    exact prod_congr rfl fun j _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hc : ∀ x : ℂ, x = (2⁻¹ : ℂ) ^ m → (x * conj x).re = (4⁻¹ : ℝ) ^ m := by
    intro x hx
    rw [hx, map_pow, map_inv₀, Complex.conj_ofNat, ← mul_pow,
      show (2⁻¹ : ℂ) * 2⁻¹ = ((4⁻¹ : ℝ) : ℂ) by push_cast; norm_num,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hmean : ∀ a b, meanSquare univ (ω a b) (fun _ => (2⁻¹ : ℂ) ^ m)
      = if a = b then 1 else (2⁻¹ : ℝ) ^ m := by
    intro a b
    have h4 : (4⁻¹ : ℝ) ^ m = 2⁻¹ ^ m * 2⁻¹ ^ m := by
      rw [← mul_pow]
      norm_num
    have h2 : (2 : ℝ) ^ m * 2⁻¹ ^ m = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    simp only [meanSquare, hc _ rfl, sum_const, nsmul_eq_mul]
    split_ifs with hab
    · have hz : ∀ p, ω a b p = 0 := fun p => by
        simp [hω, crossFrequency, hab]
      simp only [hz, filter_true, sum_const, card_univ, hO, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      rw [h4]
      linear_combination (2 ^ m * (2⁻¹ : ℝ) ^ m + 1) * h2
    · have hf : ∀ p, univ.filter (fun q => ω a b q = ω a b p) = {p} := fun p => by
        ext q
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hq => eq_of_sum_crossFrequency_eq hind hab hq, fun hq => by rw [hq]⟩
      simp only [hf, Finset.card_singleton, Nat.cast_one, one_mul]
      rw [sum_const, card_univ, hO, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [h4]
      linear_combination (2⁻¹ : ℝ) ^ m * h2
  have hint : ∀ a b, Continuous fun t => ∏ j, cos (crossFrequency V X a b j * t) ^ 2 :=
    fun a b => by fun_prop
  have hfun : (timeAverage fun t => (4⁻¹ : ℝ) ^ X.card * ∑ a : Inside (Spins N) X,
        ∑ b : Inside (Spins N) X, ∏ j, cos (crossFrequency V X a b j * t) ^ 2)
      = fun T => (4⁻¹ : ℝ) ^ X.card * ∑ a : Inside (Spins N) X, ∑ b : Inside (Spins N) X,
          timeAverage (fun t => ∏ j, cos (crossFrequency V X a b j * t) ^ 2) T := by
    funext T
    rw [timeAverage_const_mul, timeAverage_sum univ fun a _ => by fun_prop]
    simp only [timeAverage_sum univ fun b _ => hint _ b]
  have hlim : (2⁻¹ : ℝ) ^ X.card + 2⁻¹ ^ Xᶜ.card - 2⁻¹ ^ N
      = (4⁻¹ : ℝ) ^ X.card * ∑ a : Inside (Spins N) X, ∑ b : Inside (Spins N) X,
          if a = b then 1 else (2⁻¹ : ℝ) ^ m := by
    have e : ∀ a b : Inside (Spins N) X, (if a = b then 1 else (2⁻¹ : ℝ) ^ m)
        = 2⁻¹ ^ m + if a = b then 1 - 2⁻¹ ^ m else 0 := fun a b => by
      split_ifs <;> ring
    simp only [e, sum_add_distrib, sum_const, sum_ite_eq, mem_univ, ite_true, card_univ, hn,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h4 : (4⁻¹ : ℝ) ^ X.card = 2⁻¹ ^ X.card * 2⁻¹ ^ X.card := by
      rw [← mul_pow]
      norm_num
    have h2 : (2 : ℝ) ^ X.card * 2⁻¹ ^ X.card = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
    have hN : (2⁻¹ : ℝ) ^ N = 2⁻¹ ^ X.card * 2⁻¹ ^ m := by rw [← pow_add, hcard]
    rw [hm', hN, h4]
    linear_combination (-(2⁻¹ : ℝ) ^ m * (2 ^ X.card * 2⁻¹ ^ X.card + 1)
      - 2⁻¹ ^ X.card * (1 - 2⁻¹ ^ m)) * h2
  rw [hfun, hlim]
  refine (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_).const_mul _
  rw [← hmean]
  simp only [hsq]
  exact tendsto_timeAverage_sq_norm_sum _ _ _

/-- **The mean purity over all times** is that of a random state,
`2^{-n} + 2^{-m} - 2^{-n-m}`, if the couplings between `X` and the other spins are linearly
independent over `ℚ`. -/
theorem tendsto_timeAverage_purity (f : Site N → ℝ) {V : Site N → Site N → ℝ}
    (hV : ∀ i j, V i j = V j i) (X : Finset (Site N))
    (hind : LinearIndependent ℚ fun c : {i // i ∈ X} × {j // j ∉ X} => V c.1.1 c.2.1)
    {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1
      (toObservable (localSpins (pairCouplings f V)).hamiltonian) ψ)
    (h0 : ψ 0 = (xState N).vec) (χ : ℝ → State (EuclideanSpace ℂ (Config (Spins N))))
    (hχ : ∀ t, (χ t).vec = ψ t) :
    Tendsto (timeAverage fun t => (reducedState (χ t) X).purity) atTop
      (𝓝 ((2⁻¹ : ℝ) ^ X.card + 2⁻¹ ^ Xᶜ.card - 2⁻¹ ^ N)) := by
  simp only [purity_pairCouplings f hV X h h0 _ (χ _) (hχ _)]
  exact tendsto_timeAverage_sum_prod_cos_sq hind

/-- **The mean of the entanglement entropy over all times** is at least `-log` of the mean
purity. -/
theorem neg_log_le_liminf_timeAverage_entanglement (f : Site N → ℝ) {V : Site N → Site N → ℝ}
    (hV : ∀ i j, V i j = V j i) (X : Finset (Site N))
    (hind : LinearIndependent ℚ fun c : {i // i ∈ X} × {j // j ∉ X} => V c.1.1 c.2.1)
    {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1
      (toObservable (localSpins (pairCouplings f V)).hamiltonian) ψ)
    (h0 : ψ 0 = (xState N).vec) (χ : ℝ → State (EuclideanSpace ℂ (Config (Spins N))))
    (hχ : ∀ t, (χ t).vec = ψ t) :
    -log ((2⁻¹ : ℝ) ^ X.card + 2⁻¹ ^ Xᶜ.card - 2⁻¹ ^ N)
      ≤ liminf (timeAverage fun t => entanglementEntropy (χ t) X) atTop := by
  set M := (2⁻¹ : ℝ) ^ X.card + 2⁻¹ ^ Xᶜ.card - 2⁻¹ ^ N with hM
  have hM0 : 0 < M := by
    have hle : (2⁻¹ : ℝ) ^ N ≤ 2⁻¹ ^ Xᶜ.card := by
      refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
      exact (card_le_univ _).trans_eq (by simp)
    have : (0 : ℝ) < 2⁻¹ ^ X.card := by positivity
    linarith
  have hP := tendsto_timeAverage_purity f hV X hind h h0 χ hχ
  have hρc : Continuous fun t => (reducedState (χ t) X).op := by
    have hψc : Continuous ψ := h.differentiable.continuous
    have hmc : Continuous fun t => reducedMatrix (⇑(χ t).vec) X := by
      refine continuous_matrix fun a b => ?_
      simp only [reducedMatrix_apply, hχ]
      exact continuous_finsetSum _ fun p _ =>
        ((PiLp.continuous_apply 2 _ _).comp hψc).mul
          (Complex.continuous_conj.comp ((PiLp.continuous_apply 2 _ _).comp hψc))
    have hL : Continuous (toEuclideanCLM (𝕜 := ℂ) (n := Inside (Spins N) X)) :=
      LinearMap.continuous_of_finiteDimensional
        (toEuclideanCLM (𝕜 := ℂ) (n := Inside (Spins N) X)).toAlgEquiv.toLinearMap
    exact hL.comp hmc
  have hSc : Continuous fun t => entanglementEntropy (χ t) X :=
    continuous_vonNeumannEntropy hρc
  have hPc : Continuous fun t => (reducedState (χ t) X).purity := by
    simp only [purity_pairCouplings f hV X h h0 _ (χ _) (hχ _)]
    fun_prop
  -- the tangent of the logarithm at the mean purity
  have hpt : ∀ t, (-log M + 1) - M⁻¹ * (reducedState (χ t) X).purity
      ≤ entanglementEntropy (χ t) X := by
    intro t
    set P := (reducedState (χ t) X).purity with hPdef
    refine le_trans ?_ (neg_log_purity_le_vonNeumannEntropy (reducedState (χ t) X))
    rw [← hPdef]
    have hP0 : 0 < P := by
      rw [hPdef, purity_eq_sum]
      obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero
        ((reducedState (χ t) X).sum_eigenvalues.trans_ne one_ne_zero)
      exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ i, sq_pos_of_ne_zero hi⟩
    have h := log_le_sub_one_of_pos (div_pos hP0 hM0)
    rw [log_div hP0.ne' hM0.ne', div_eq_inv_mul] at h
    linarith
  have hlim : Tendsto (fun T => (-log M + 1)
        - M⁻¹ * timeAverage (fun t => (reducedState (χ t) X).purity) T) atTop
      (𝓝 (-log M)) := by
    have h := (hP.const_mul M⁻¹).const_sub (-log M + 1)
    rwa [inv_mul_cancel₀ hM0.ne', add_sub_cancel_right] at h
  have hle : ∀ᶠ T in atTop, (-log M + 1)
        - M⁻¹ * timeAverage (fun t => (reducedState (χ t) X).purity) T
      ≤ timeAverage (fun t => entanglementEntropy (χ t) X) T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hmono := timeAverage_mono
      (f := fun t => (-log M + 1) - M⁻¹ * (reducedState (χ t) X).purity)
      (continuous_const.sub (continuous_const.mul hPc)) hSc hpt hT.le
    refine le_trans (le_of_eq ?_) hmono
    have hi : IntervalIntegrable (fun t => M⁻¹ * (reducedState (χ t) X).purity)
        MeasureTheory.volume 0 T := (continuous_const.mul hPc).intervalIntegrable _ _
    rw [← timeAverage_const_mul]
    simp only [timeAverage, smul_eq_mul]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hT.ne']
  have hub : ∀ᶠ T in atTop, timeAverage (fun t => entanglementEntropy (χ t) X) T
      ≤ log (Module.finrank ℂ (EuclideanSpace ℂ (Inside (Spins N) X))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine (timeAverage_mono hSc continuous_const
      (fun t => vonNeumannEntropy_le_log_finrank _) hT.le).trans_eq ?_
    exact timeAverage_const _ hT.ne'
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf hle hlim.isBoundedUnder_ge
    (isCoboundedUnder_ge_of_eventually_le atTop hub)

/-- The mean of the entanglement entropy grows with the number of spins of the smaller part:
it is at least `(min n m - 1) log 2`. -/
theorem le_liminf_timeAverage_entanglement (f : Site N → ℝ) {V : Site N → Site N → ℝ}
    (hV : ∀ i j, V i j = V j i) (X : Finset (Site N))
    (hind : LinearIndependent ℚ fun c : {i // i ∈ X} × {j // j ∉ X} => V c.1.1 c.2.1)
    {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1
      (toObservable (localSpins (pairCouplings f V)).hamiltonian) ψ)
    (h0 : ψ 0 = (xState N).vec) (χ : ℝ → State (EuclideanSpace ℂ (Config (Spins N))))
    (hχ : ∀ t, (χ t).vec = ψ t) :
    ((min X.card Xᶜ.card : ℕ) - 1 : ℝ) * log 2
      ≤ liminf (timeAverage fun t => entanglementEntropy (χ t) X) atTop := by
  refine le_trans ?_ (neg_log_le_liminf_timeAverage_entanglement f hV X hind h h0 χ hχ)
  set k := min X.card Xᶜ.card with hk
  set M := (2⁻¹ : ℝ) ^ X.card + 2⁻¹ ^ Xᶜ.card - 2⁻¹ ^ N with hM
  have hpow : ∀ a, k ≤ a → (2⁻¹ : ℝ) ^ a ≤ 2⁻¹ ^ k := fun a ha =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  have hMle : M ≤ 2 * 2⁻¹ ^ k := by
    have h1 := hpow _ (min_le_left X.card Xᶜ.card)
    have h2 := hpow _ (min_le_right X.card Xᶜ.card)
    have h3 : (0 : ℝ) ≤ 2⁻¹ ^ N := by positivity
    rw [hM]
    linarith
  have hM0 : 0 < M := by
    have hle : (2⁻¹ : ℝ) ^ N ≤ 2⁻¹ ^ Xᶜ.card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ((card_le_univ _).trans_eq (by simp))
    have : (0 : ℝ) < 2⁻¹ ^ X.card := by positivity
    linarith
  have h := log_le_log hM0 hMle
  rw [log_mul two_ne_zero (by positivity), log_pow, log_inv] at h
  linarith

/-- **Without couplings across the cut there is no entanglement**, at any time. -/
theorem entanglementEntropy_eq_zero_of_no_crossing (f : Site N → ℝ) {V : Site N → Site N → ℝ}
    (hV : ∀ i j, V i j = V j i) (X : Finset (Site N)) (hX : ∀ i ∈ X, ∀ j ∉ X, V i j = 0)
    {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1
      (toObservable (localSpins (pairCouplings f V)).hamiltonian) ψ)
    (h0 : ψ 0 = (xState N).vec) (t : ℝ)
    (χ : State (EuclideanSpace ℂ (Config (Spins N)))) (hχ : χ.vec = ψ t) :
    entanglementEntropy χ X = 0 := by
  have hc : ∀ a b j, crossFrequency V X a b j = 0 := fun a b j =>
    sum_eq_zero fun i _ => by rw [hX i.1 i.2 j.1 j.2, zero_mul]
  have hp : (reducedState χ X).purity = 1 := by
    rw [purity_pairCouplings f hV X h h0 t χ hχ]
    simp only [hc, zero_mul, cos_zero, one_pow, prod_const_one, sum_const, card_univ,
      nsmul_eq_mul, mul_one]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    push_cast
    rw [← mul_pow, ← mul_pow]
    norm_num
  rw [entanglementEntropy, vonNeumannEntropy_eq_zero_iff]
  exact (purity_eq_one_iff _).1 hp

/-! ### Two spins -/

/-- The purity of one of two coupled spins is `(1 + cos² (2 J t)) / 2`. -/
theorem purity_two_spins (f : Site N → ℝ) {V : Site N → Site N → ℝ} (hV : ∀ i j, V i j = V j i)
    {i j : Site N} {X : Finset (Site N)} (hX : X = {i}) (hXc : Xᶜ = {j})
    {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1
      (toObservable (localSpins (pairCouplings f V)).hamiltonian) ψ)
    (h0 : ψ 0 = (xState N).vec) (t : ℝ)
    (χ : State (EuclideanSpace ℂ (Config (Spins N)))) (hχ : χ.vec = ψ t) :
    (reducedState χ X).purity = (1 + cos (2 * V i j * t) ^ 2) / 2 := by
  have hj : j ∉ X := mem_compl.1 (hXc ▸ mem_singleton_self j)
  have hi : i ∈ X := hX ▸ mem_singleton_self i
  let _u : Unique {i // i ∈ X} :=
    ⟨⟨⟨i, hi⟩⟩, fun y => Subtype.ext (mem_singleton.1 (hX ▸ y.2))⟩
  let _v : Unique {j // j ∉ X} :=
    ⟨⟨⟨j, hj⟩⟩, fun y => Subtype.ext (mem_singleton.1 (hXc ▸ mem_compl.2 y.2))⟩
  have hc : ∀ a b : Inside (Spins N) X, crossFrequency V X a b default
      = V i j * (spinSign (a default) - spinSign (b default)) := fun a b => by
    rw [crossFrequency, Fintype.sum_unique]
    rfl
  have hsum : ∀ F : Fin 2 → ℝ, ∑ a : Inside (Spins N) X, F (a default) = ∑ q, F q := fun F =>
    Equiv.sum_comp (Equiv.funUnique {i // i ∈ X} (Fin 2)) F
  have hsum2 : ∀ F : Fin 2 → Fin 2 → ℝ,
      ∑ a : Inside (Spins N) X, ∑ b : Inside (Spins N) X, F (a default) (b default)
        = ∑ q, ∑ r, F q r := fun F => by
    rw [hsum fun q => ∑ b : Inside (Spins N) X, F q (b default)]
    exact sum_congr rfl fun q _ => hsum (F q)
  have h1 : X.card = 1 := by rw [hX, Finset.card_singleton]
  rw [purity_pairCouplings f hV X h h0 t χ hχ, h1]
  simp only [Fintype.prod_unique, hc]
  rw [hsum2 fun q r => cos (V i j * (spinSign q - spinSign r) * t) ^ 2]
  simp only [Fin.sum_univ_two, spinSign_zero, spinSign_one, sub_self, mul_zero, zero_mul,
    cos_zero]
  have e1 : V i j * (1 - -1) * t = 2 * V i j * t := by ring
  have e2 : V i j * (-1 - 1) * t = -(2 * V i j * t) := by ring
  rw [e1, e2, cos_neg]
  ring

/-- When `cos² (2 J t) = 1`, as at `t = 0`, the two spins are not entangled. -/
theorem entanglementEntropy_two_spins_eq_zero (f : Site N → ℝ) {V : Site N → Site N → ℝ}
    (hV : ∀ i j, V i j = V j i) {i j : Site N} {X : Finset (Site N)} (hX : X = {i})
    (hXc : Xᶜ = {j}) {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1
      (toObservable (localSpins (pairCouplings f V)).hamiltonian) ψ)
    (h0 : ψ 0 = (xState N).vec) {t : ℝ} (ht : cos (2 * V i j * t) ^ 2 = 1)
    (χ : State (EuclideanSpace ℂ (Config (Spins N)))) (hχ : χ.vec = ψ t) :
    entanglementEntropy χ X = 0 := by
  have hp := purity_two_spins f hV hX hXc h h0 t χ hχ
  rw [ht] at hp
  rw [entanglementEntropy, vonNeumannEntropy_eq_zero_iff]
  exact (purity_eq_one_iff _).1 (hp.trans (by norm_num))

/-- When `cos (2 J t) = 0`, the two spins are maximally entangled: `S = log 2`. -/
theorem entanglementEntropy_two_spins_eq_log_two (f : Site N → ℝ) {V : Site N → Site N → ℝ}
    (hV : ∀ i j, V i j = V j i) {i j : Site N} {X : Finset (Site N)} (hX : X = {i})
    (hXc : Xᶜ = {j}) {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1
      (toObservable (localSpins (pairCouplings f V)).hamiltonian) ψ)
    (h0 : ψ 0 = (xState N).vec) {t : ℝ} (ht : cos (2 * V i j * t) = 0)
    (χ : State (EuclideanSpace ℂ (Config (Spins N)))) (hχ : χ.vec = ψ t) :
    entanglementEntropy χ X = log 2 := by
  have hp := purity_two_spins f hV hX hXc h h0 t χ hχ
  rw [ht] at hp
  refine le_antisymm ?_ ?_
  · refine (vonNeumannEntropy_le_log_finrank _).trans_eq ?_
    rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hX,
      Finset.card_singleton, pow_one, Nat.cast_ofNat]
  · refine le_trans (le_of_eq ?_) (neg_log_purity_le_vonNeumannEntropy (reducedState χ X))
    rw [hp, show ((1 : ℝ) + 0 ^ 2) / 2 = 2⁻¹ by norm_num, log_inv, neg_neg]

/-- **Couplings as in `tendsto_timeAverage_purity` exist**: there are symmetric couplings of all
pairs that are linearly independent over `ℚ` across every cut. -/
theorem exists_linearIndependent_couplings (N : ℕ) :
    ∃ V : Site N → Site N → ℝ, (∀ i j, V i j = V j i) ∧ ∀ X : Finset (Site N),
      LinearIndependent ℚ fun c : {i // i ∈ X} × {j // j ∉ X} => V c.1.1 c.2.1 := by
  have hrank : (Fintype.card (Sym2 (Site N)) : Cardinal) < Module.rank ℚ ℝ := by
    rw [Real.rank_rat_real]
    exact Cardinal.nat_lt_continuum _
  obtain ⟨s, hs, hind⟩ := Module.exists_set_linearIndependent_of_lt_rank hrank
  have : Fintype s := (Cardinal.mk_set_lt_aleph0_iff.1
    (hs.trans_lt (Cardinal.natCast_lt_aleph0 (n := _)))).fintype
  have e : Sym2 (Site N) ≃ s := Fintype.equivOfCardEq (by
    rw [Cardinal.mk_fintype] at hs
    exact_mod_cast hs.symm)
  refine ⟨fun i j => (e s(i, j)).1, fun i j => by simp only [Sym2.eq_swap], fun X => ?_⟩
  refine hind.comp (fun c : {i // i ∈ X} × {j // j ∉ X} => e s(c.1.1, c.2.1)) fun c d hcd => ?_
  have h := e.injective hcd
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  · exact absurd (h1 ▸ c.1.2) d.2.2

end PhysicsMath.QuantumMechanics.ManyBodyLocalization
