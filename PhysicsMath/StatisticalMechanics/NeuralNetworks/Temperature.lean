module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import PhysicsMath.Mathematics.Tanhc
public import PhysicsMath.Mathematics.SignSums
public import PhysicsMath.StatisticalMechanics.NeuralNetworks.Hebb

/-!
# Memory at a temperature

With one stored pattern the change of variables `s_i → η_i s_i` turns the network into the
ferromagnet in which every pair of neurons is coupled with the same strength. For finitely many
patterns in a large network, the overlaps `m` are expected to obey `m = ⟨ξ tanh (β ξ·m)⟩`, the mean
over the signs `ξ` that one neuron has in the patterns. This equation has only the solution `m = 0`
for `β ≤ 1`, and a solution along each pattern for `β > 1`: above a temperature the memory is lost.

## Physical assumptions
Those of `NeuralNetworks/Hebb.lean`, with the canonical distribution at the inverse temperature
`β`. The equation `m = ⟨ξ tanh (β ξ·m)⟩` is **taken as the object of study**: it is **not derived**
here from the canonical distribution in the limit `N → ∞`.

## Main definitions
- `meanFieldMap β m`: `μ ↦ ⟨ξ_μ tanh (β ξ·m)⟩`

## Main results
- `isingEnergy_hebb_single`, `canonical_hebb_single`: one pattern is the ferromagnet in disguise
- `eq_zero_of_eq_meanFieldMap`: for `β ≤ 1` the only solution is `m = 0`
- `exists_pos_eq_meanFieldMap_single`: for `β > 1` there is `m > 0` with `m e_μ` a solution

## Not covered
The limit `N → ∞`; the stability and the other solutions of the equation; a number of patterns
proportional to `N` (Amit, Gutfreund and Sompolinsky).

## References
- D. J. Amit, H. Gutfreund, H. Sompolinsky, *Spin-glass models of neural networks*, Phys. Rev. A
  **32**, 1007 (1985), doi 10.1103/PhysRevA.32.1007
-/

@[expose] public section

open Real Finset Filter Set
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.NeuralNetworks

open Mathematics Canonical OrderingDynamics

variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]

/-- **One pattern is the ferromagnet in disguise**: in the variables `η_i s_i` the energy is that
of the network in which all pairs are coupled with the strength `1/N`. -/
theorem isingEnergy_hebb_single (η σ : V → ℤˣ) :
    isingEnergy (hebb fun _ : Unit => η) 0 σ
      = isingEnergy (fun _ _ : V => (Fintype.card V : ℝ)⁻¹) 0 (η * σ) := by
  simp only [isingEnergy, Pi.zero_apply, zero_mul, sum_const_zero, sub_zero]
  refine congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_)
  rw [hebb, ite_eq_right (ne_of_mem_erase hj).symm, Fintype.sum_unique]
  simp only [spin, Pi.mul_apply, map_mul]
  ring

/-- The canonical distributions correspond in the same way. -/
theorem canonical_hebb_single (η σ : V → ℤˣ) (β : ℝ) :
    canonical (isingEnergy (hebb fun _ : Unit => η) 0) β σ
      = canonical (isingEnergy (fun _ _ : V => (Fintype.card V : ℝ)⁻¹) 0) β (η * σ) := by
  have hZ : partitionFunction (isingEnergy (hebb fun _ : Unit => η) 0) β
      = partitionFunction (isingEnergy (fun _ _ : V => (Fintype.card V : ℝ)⁻¹) 0) β := by
    unfold partitionFunction
    simp only [isingEnergy_hebb_single]
    exact Equiv.sum_comp (Equiv.mulLeft η : (V → ℤˣ) ≃ (V → ℤˣ)) fun τ =>
      exp (-β * isingEnergy (fun _ _ : V => (Fintype.card V : ℝ)⁻¹) 0 τ)
  rw [canonical, canonical, hZ, isingEnergy_hebb_single]

/-- The map `m ↦ ⟨ξ tanh (β ξ·m)⟩`, with the mean over all `ξ ∈ {±1}^P` with equal weights. -/
noncomputable def meanFieldMap (β : ℝ) (m : P → ℝ) (μ : P) : ℝ :=
  (∑ ξ : P → ℤˣ, signValue (ξ μ) * tanh (β * ∑ ν, signValue (ξ ν) * m ν))
    / 2 ^ Fintype.card P

/-- The signs of different patterns are uncorrelated. -/
private theorem sum_signValue_mul (μ ν : P) :
    ∑ ξ : P → ℤˣ, signValue (ξ μ) * signValue (ξ ν)
      = if μ = ν then (2 : ℝ) ^ Fintype.card P else 0 := by
  split_ifs with h
  · subst h
    simp [signValue_mul_self]
  have h0 := meanOf_const_spin_mul (V := P) 1 h
  simpa [ExclusionProcesses.meanOf, spin] using h0

private theorem sum_sq_sum_signValue (m : P → ℝ) :
    ∑ ξ : P → ℤˣ, (∑ ν, signValue (ξ ν) * m ν) ^ 2
      = 2 ^ Fintype.card P * ∑ μ, m μ ^ 2 := by
  have h : ∀ μ ν, ∑ ξ : P → ℤˣ, signValue (ξ μ) * m μ * (signValue (ξ ν) * m ν)
      = m μ * m ν * if μ = ν then (2 : ℝ) ^ Fintype.card P else 0 := fun μ ν => by
    rw [← sum_signValue_mul, mul_sum]
    exact sum_congr rfl fun ξ _ => by ring
  simp only [sq, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [sum_comm]
  simp only [h, mul_ite, mul_zero, sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private theorem tanh_lt_self {y : ℝ} (hy : 0 < y) : tanh y < y := by
  have hmono : StrictMonoOn (fun x => x * cosh x - sinh x) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun x hx => ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    have h : HasDerivAt (fun x => x * cosh x - sinh x) (x * sinh x) x :=
      (((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)).congr_deriv (by
        simp only [id_eq]
        ring)
    rw [h.deriv]
    exact mul_pos hx (sinh_pos_iff.2 hx)
  have h := hmono self_mem_Ici hy.le hy
  simp only [zero_mul, sinh_zero, sub_zero] at h
  rw [tanh_eq_sinh_div_cosh, div_lt_iff₀ (cosh_pos y)]
  linarith

private theorem mul_tanh_lt_sq {β x : ℝ} (hβ : β ≤ 1) (hx : x ≠ 0) :
    x * tanh (β * x) < x ^ 2 := by
  wlog h : 0 < x generalizing x with H
  · have := H (neg_ne_zero.2 hx) (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) hx))
    rwa [mul_neg, tanh_neg, neg_mul_neg, neg_sq] at this
  rw [sq]
  refine mul_lt_mul_of_pos_left ?_ h
  rcases lt_or_ge 0 β with hb | hb
  · exact (tanh_lt_self (mul_pos hb h)).trans_le (mul_le_of_le_one_left h.le hβ)
  · have h1 : β * x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb h.le
    have h2 := strictMono_tanh.monotone h1
    rw [tanh_zero] at h2
    exact h2.trans_lt h

/-- **Above the critical temperature there is no memory**: for `β ≤ 1` the only solution of
`m = ⟨ξ tanh (β ξ·m)⟩` is `m = 0`. -/
theorem eq_zero_of_eq_meanFieldMap {β : ℝ} (hβ : β ≤ 1) {m : P → ℝ} (h : m = meanFieldMap β m) :
    m = 0 := by
  set x : (P → ℤˣ) → ℝ := fun ξ => ∑ ν, signValue (ξ ν) * m ν with hx
  have h2 : (0 : ℝ) < 2 ^ Fintype.card P := by positivity
  have hsum : ∑ ξ, x ξ * tanh (β * x ξ) = ∑ ξ, x ξ ^ 2 := by
    rw [sum_sq_sum_signValue]
    have e : ∀ μ, m μ * (2 ^ Fintype.card P * m μ)
        = ∑ ξ : P → ℤˣ, signValue (ξ μ) * m μ * tanh (β * x ξ) := fun μ => by
      have hμ : 2 ^ Fintype.card P * m μ = ∑ ξ : P → ℤˣ, signValue (ξ μ) * tanh (β * x ξ) := by
        conv_lhs => rw [congrFun h μ]
        rw [meanFieldMap, mul_div_cancel₀ _ h2.ne']
      rw [hμ, mul_sum]
      exact sum_congr rfl fun ξ _ => by ring
    have e' : ∑ ξ, x ξ * tanh (β * x ξ)
        = ∑ μ, ∑ ξ : P → ℤˣ, signValue (ξ μ) * m μ * tanh (β * x ξ) := by
      rw [sum_comm]
      exact sum_congr rfl fun ξ _ => by rw [← sum_mul]
    rw [e', mul_sum]
    exact sum_congr rfl fun μ _ => by rw [← e]; ring
  have hle : ∀ ξ, 0 ≤ x ξ ^ 2 - x ξ * tanh (β * x ξ) := fun ξ => by
    rcases eq_or_ne (x ξ) 0 with h0 | h0
    · simp [h0]
    · exact sub_nonneg.2 (mul_tanh_lt_sq hβ h0).le
  have hx0 : ∀ ξ, x ξ = 0 := fun ξ => by
    by_contra hne
    have h1 : ∑ ξ, (x ξ ^ 2 - x ξ * tanh (β * x ξ)) = 0 := by
      rw [sum_sub_distrib, hsum, sub_self]
    have h3 := (sum_eq_zero_iff_of_nonneg fun ξ _ => hle ξ).1 h1 ξ (Finset.mem_univ ξ)
    exact (sub_pos.2 (mul_tanh_lt_sq hβ hne)).ne' h3
  funext μ
  rw [h]
  have e : ∀ ξ : P → ℤˣ, tanh (β * ∑ ν, signValue (ξ ν) * m ν) = 0 := fun ξ => by
    have : ∑ ν, signValue (ξ ν) * m ν = 0 := hx0 ξ
    rw [this, mul_zero, tanh_zero]
  simp [meanFieldMap, e]

/-- For `β > 1` the equation `m = tanh (β m)` has a positive solution. -/
private theorem exists_pos_eq_tanh {β : ℝ} (hβ : 1 < β) : ∃ m : ℝ, 0 < m ∧ m = tanh (β * m) := by
  set f : ℝ → ℝ := fun m => tanh (β * m) - m with hf
  have hd : HasDerivAt f (β - 1) 0 := by
    have hu : HasDerivAt (fun m => β * m) β 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul β
    have h := (((hu.sinh).fun_div hu.cosh (cosh_pos _).ne').sub (hasDerivAt_id (0 : ℝ)))
    have e : f = fun m => sinh (β * m) / cosh (β * m) - id m := by
      funext m
      simp only [hf, tanh_eq_sinh_div_cosh, id_eq]
    rw [e]
    exact h.congr_deriv (by simp)
  obtain ⟨a, ha, hfa⟩ : ∃ a ∈ Ioo (0 : ℝ) 1, 0 < f a := by
    have h := hd.tendsto_slope_zero_right
    have h1 := (h.eventually_const_lt (sub_pos.2 hβ)).and
      (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))
    obtain ⟨a, h2, h3⟩ := h1.exists
    have h0 : f 0 = 0 := by simp [hf]
    rw [zero_add, h0, sub_zero, smul_eq_mul] at h2
    exact ⟨a, h3, pos_of_mul_pos_right h2 (inv_pos.2 h3.1).le⟩
  have hf1 : f 1 < 0 := sub_neg.2 (tanh_lt_one _)
  have hcont : ContinuousOn f (Icc a 1) := by
    have : Continuous f := by
      have e : f = fun m => sinh (β * m) / cosh (β * m) - m := by
        funext m
        simp only [hf, tanh_eq_sinh_div_cosh]
      rw [e]
      exact (Continuous.div (by fun_prop) (by fun_prop) fun m => (cosh_pos _).ne').sub
        continuous_id
    exact this.continuousOn
  obtain ⟨m, hm, e⟩ := intermediate_value_Ioo' ha.2.le hcont
    (show (0 : ℝ) ∈ Ioo (f 1) (f a) from ⟨hf1, hfa⟩)
  exact ⟨m, ha.1.trans hm.1, (sub_eq_zero.1 e).symm⟩

/-- **Below the critical temperature every pattern is remembered**: for `β > 1` there is `m > 0`
such that the overlap `m` with one pattern, and none with the others, solves the equation. -/
theorem exists_pos_eq_meanFieldMap_single {β : ℝ} (hβ : 1 < β) :
    ∃ m : ℝ, 0 < m ∧ ∀ μ : P, Pi.single μ m = meanFieldMap β (Pi.single μ m) := by
  obtain ⟨m, hm, e⟩ := exists_pos_eq_tanh hβ
  refine ⟨m, hm, fun μ => funext fun ν => ?_⟩
  have h1 : ∀ ξ : P → ℤˣ, tanh (β * ∑ κ, signValue (ξ κ) * (Pi.single μ m : P → ℝ) κ)
      = signValue (ξ μ) * m := fun ξ => by
    have : ∑ κ, signValue (ξ κ) * (Pi.single μ m : P → ℝ) κ = signValue (ξ μ) * m := by
      rw [sum_eq_single μ]
      · rw [Pi.single_eq_same]
      · intro κ _ hκ
        rw [Pi.single_eq_of_ne hκ, mul_zero]
      · exact fun h => absurd (Finset.mem_univ μ) h
    rw [this]
    rcases signValue_eq_or (ξ μ) with h | h <;> rw [h]
    · rw [one_mul, ← e]
    · rw [neg_one_mul, mul_neg, tanh_neg, ← e]
  have h2 : meanFieldMap β (Pi.single μ m) ν
      = m * (∑ ξ : P → ℤˣ, signValue (ξ ν) * signValue (ξ μ)) / 2 ^ Fintype.card P := by
    rw [meanFieldMap, mul_sum]
    refine congrArg (· / _) (sum_congr rfl fun ξ _ => ?_)
    rw [h1]
    ring
  rw [h2, sum_signValue_mul, Pi.single_apply]
  split_ifs
  · rw [mul_div_cancel_right₀ _ (pow_ne_zero _ two_ne_zero)]
  · rw [mul_zero, zero_div]

end PhysicsMath.StatisticalMechanics.NeuralNetworks
