module

public import PhysicsMath.Mathematics.Tanhc
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.Glauber

/-!
# Networks of threshold neurons with an energy

A network is a finite set of neurons with two states `s_i = ±1` (firing or silent) and couplings
`J_ij = J_ji` (synapses). The **local field** of a neuron is `h_i = ∑_{j ≠ i} J_ij s_j`, and an
updated neuron takes the sign of `h_i`; it keeps its state if `h_i = 0`. If the neurons are updated
one at a time, the energy `-½ ∑_{i ≠ j} J_ij s_i s_j` of the Ising model decreases, and the network
comes to rest (Hopfield). If all neurons are updated at once, a similar function of two successive
states decreases, and the motion ends in a rest or an oscillation of period two (Goles and Olivos).

## Physical assumptions
The network is an input that describes the system, and a caricature of a nervous system: neurons
have two states, have no dynamics of their own, are coupled symmetrically and without delay, and a
neuron does not act on itself (the diagonal of `J` is ignored). Real synapses are not symmetric.

## Main definitions
- `neuronUpdate J i σ`: the update of one neuron; `IsStable J σ`: no update changes `σ`
- `sequentialMotion J u σ`: neurons are updated one at a time, at time `t` the neuron `u t`
- `parallelUpdate J σ`: all neurons are updated at once; `pairEnergy J σ τ`

## Main results
- `isingEnergy_neuronUpdate_le`, `isingEnergy_neuronUpdate_lt`: the energy does not grow, and
  falls strictly if the neuron changes
- `exists_forall_sequentialMotion_eq`: if every neuron comes up again and again, a stable state is
  reached after finitely many steps
- `pairEnergy_parallelUpdate_le`, `exists_forall_parallelUpdate_period_two`: under parallel updates
  the period divides two after finitely many steps
- `pairNetwork_parallelUpdate`, `pairNetwork_ne`: two coupled neurons oscillate with period two
- `tendsto_glauberRate_atTop`: the rule is Glauber's dynamics at temperature zero, except where
  `h_i = 0`; there Glauber's rate is `½`, whereas the rule keeps the state

## Not covered
Asymmetric couplings, thresholds, neurons with continuous states, delays.

## References
- J. J. Hopfield, *Neural networks and physical systems with emergent collective computational
  abilities*, Proc. Natl. Acad. Sci. USA **79**, 2554 (1982), doi 10.1073/pnas.79.8.2554
- W. A. Little, *The existence of persistent states in the brain*, Math. Biosci. **19**, 101
  (1974), doi 10.1016/0025-5564(74)90031-5
- E. Goles, J. Olivos, *Periodic behaviour of generalized threshold functions*, Discrete Math.
  **30**, 187 (1980), doi 10.1016/0012-365X(80)90121-1
-/

@[expose] public section

open Finset Filter Real
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.NeuralNetworks

open Mathematics OrderingDynamics

variable {V : Type*} [Fintype V] [DecidableEq V] (J : V → V → ℝ)

/-- The **update of the neuron `i`**: it takes the sign of its local field
`∑_{j ≠ i} J_ij s_j`, and keeps its state if the field vanishes. -/
noncomputable def neuronUpdate (i : V) (σ : V → ℤˣ) : V → ℤˣ :=
  if spin σ i * localField J 0 σ i < 0 then flipSpin i σ else σ

/-- A configuration is **stable** if every neuron agrees with its local field, or has none. -/
def IsStable (σ : V → ℤˣ) : Prop := ∀ i, 0 ≤ spin σ i * localField J 0 σ i

/-- The motion in which at time `t` the neuron `u t` is updated, starting from `σ`. -/
noncomputable def sequentialMotion (u : ℕ → V) (σ : V → ℤˣ) : ℕ → V → ℤˣ
  | 0 => σ
  | t + 1 => neuronUpdate J (u t) (sequentialMotion u σ t)

/-- All neurons are updated at once. -/
noncomputable def parallelUpdate (σ : V → ℤˣ) : V → ℤˣ :=
  fun i => if spin σ i * localField J 0 σ i < 0 then -σ i else σ i

/-- The function `-∑_{i ≠ j} J_ij τ_i σ_j` of two successive states `σ`, `τ`. -/
noncomputable def pairEnergy (σ τ : V → ℤˣ) : ℝ := -∑ i, spin τ i * localField J 0 σ i

variable {J}

theorem neuronUpdate_eq_self_iff {i : V} {σ : V → ℤˣ} :
    neuronUpdate J i σ = σ ↔ 0 ≤ spin σ i * localField J 0 σ i := by
  unfold neuronUpdate
  split_ifs with h
  · refine iff_of_false (fun e => ?_) h.not_ge
    have := congrArg (fun τ => spin τ i) e
    simp only [spin_flipSpin_self] at this
    rcases spin_eq_or σ i with hs | hs <;> rw [hs] at this <;> norm_num at this
  · exact iff_of_true rfl (not_lt.1 h)

theorem isStable_iff_forall_neuronUpdate {σ : V → ℤˣ} :
    IsStable J σ ↔ ∀ i, neuronUpdate J i σ = σ :=
  forall_congr' fun _ => neuronUpdate_eq_self_iff.symm

/-- The energy does not grow if one neuron is updated, and falls if it changes. -/
theorem isingEnergy_neuronUpdate_lt (hJ : ∀ i j, J i j = J j i) {i : V} {σ : V → ℤˣ}
    (h : neuronUpdate J i σ ≠ σ) :
    isingEnergy J 0 (neuronUpdate J i σ) < isingEnergy J 0 σ := by
  have hneg : spin σ i * localField J 0 σ i < 0 :=
    not_le.1 (mt neuronUpdate_eq_self_iff.2 h)
  rw [neuronUpdate, ite_eq_left hneg, isingEnergy_flipSpin J 0 hJ]
  linarith

/-- **The energy does not grow** in an update of one neuron. -/
theorem isingEnergy_neuronUpdate_le (hJ : ∀ i j, J i j = J j i) (i : V) (σ : V → ℤˣ) :
    isingEnergy J 0 (neuronUpdate J i σ) ≤ isingEnergy J 0 σ := by
  rcases eq_or_ne (neuronUpdate J i σ) σ with h | h
  · rw [h]
  · exact (isingEnergy_neuronUpdate_lt hJ h).le

/-- **A network with symmetric couplings comes to rest**: if the neurons are updated one at a time
and every neuron comes up again and again, then after finitely many steps the state is stable and
does not change any more. -/
theorem exists_forall_sequentialMotion_eq (hJ : ∀ i j, J i j = J j i) {u : ℕ → V}
    (hu : ∀ i n, ∃ m, n ≤ m ∧ u m = i) (σ : V → ℤˣ) :
    ∃ T τ, IsStable J τ ∧ ∀ t, T ≤ t → sequentialMotion J u σ t = τ := by
  set s := sequentialMotion J u σ with hs
  have hstep : ∀ t, s (t + 1) = neuronUpdate J (u t) (s t) := fun _ => rfl
  have hanti : Antitone fun t => isingEnergy J 0 (s t) :=
    antitone_nat_of_succ_le fun t => by
      rw [hstep]; exact isingEnergy_neuronUpdate_le hJ _ _
  set C := {t | s (t + 1) ≠ s t} with hC
  have key : ∀ a ∈ C, ∀ b, a < b → s b ≠ s a := fun a ha b hab e => by
    have h1 : isingEnergy J 0 (s (a + 1)) < isingEnergy J 0 (s a) :=
      isingEnergy_neuronUpdate_lt hJ ha
    have h2 : isingEnergy J 0 (s b) ≤ isingEnergy J 0 (s (a + 1)) := hanti hab
    rw [e] at h2
    exact (h2.trans_lt h1).false
  have hfin : C.Finite := by
    refine Set.Finite.of_finite_image (f := s) (Set.toFinite _) fun a ha b hb e => ?_
    rcases lt_trichotomy a b with h | h | h
    · exact absurd e.symm (key a ha b h)
    · exact h
    · exact absurd e (key b hb a h)
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have hconst : ∀ t, M + 1 ≤ t → s t = s (M + 1) := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      rw [← ih]
      by_contra h
      have : t ≤ M := hM h
      omega
  refine ⟨M + 1, s (M + 1), isStable_iff_forall_neuronUpdate.2 fun i => ?_, hconst⟩
  obtain ⟨m, hm, rfl⟩ := hu i (M + 1)
  rw [← hconst m hm, ← hstep, hconst (m + 1) (by omega), hconst m hm]

/-! ### Parallel updates -/

theorem spin_parallelUpdate (σ : V → ℤˣ) (i : V) :
    spin (parallelUpdate J σ) i
      = if spin σ i * localField J 0 σ i < 0 then -spin σ i else spin σ i := by
  split_ifs with h
  · have e : parallelUpdate J σ i = -σ i := ite_eq_left h
    unfold spin
    rw [e, signValue_neg]
  · have e : parallelUpdate J σ i = σ i := ite_eq_right h
    unfold spin
    rw [e]

/-- A neuron that has just been updated takes the sign of the field that it saw. -/
theorem sub_spin_parallelUpdate_mul_nonneg (σ τ : V → ℤˣ) (i : V) :
    0 ≤ (spin (parallelUpdate J σ) i - spin τ i) * localField J 0 σ i := by
  rw [spin_parallelUpdate]
  rcases spin_eq_or σ i with hs | hs <;> rcases spin_eq_or τ i with ht | ht <;>
    rw [hs, ht] <;> split_ifs <;> nlinarith

/-- With symmetric couplings the two states enter `pairEnergy` symmetrically. -/
theorem pairEnergy_comm (hJ : ∀ i j, J i j = J j i) (σ τ : V → ℤˣ) :
    pairEnergy J σ τ = pairEnergy J τ σ := by
  have h : ∀ σ τ : V → ℤˣ, ∑ i, spin τ i * localField J 0 σ i
      = ∑ i, ∑ j, if j = i then 0 else J i j * (spin τ i * spin σ j) := fun σ τ => by
    refine sum_congr rfl fun i _ => ?_
    rw [localField, Pi.zero_apply, add_zero, mul_sum, sum_ite, sum_const_zero, zero_add,
      filter_ne']
    exact sum_congr rfl fun j _ => by ring
  rw [pairEnergy, pairEnergy, h, h, sum_comm]
  refine congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij.symm]
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), hJ j i, mul_comm (spin τ j)]

private theorem pairEnergy_step (hJ : ∀ i j, J i j = J j i) (σ : V → ℤˣ) :
    pairEnergy J σ (parallelUpdate J σ)
        - pairEnergy J (parallelUpdate J σ) (parallelUpdate J (parallelUpdate J σ))
      = ∑ i, (spin (parallelUpdate J (parallelUpdate J σ)) i - spin σ i)
          * localField J 0 (parallelUpdate J σ) i := by
  rw [pairEnergy_comm hJ σ]
  simp only [pairEnergy, sub_mul, sum_sub_distrib]
  ring

/-- **The function of two successive states does not grow** under parallel updates. -/
theorem pairEnergy_parallelUpdate_le (hJ : ∀ i j, J i j = J j i) (σ : V → ℤˣ) :
    pairEnergy J (parallelUpdate J σ) (parallelUpdate J (parallelUpdate J σ))
      ≤ pairEnergy J σ (parallelUpdate J σ) := by
  rw [← sub_nonneg, pairEnergy_step hJ]
  exact sum_nonneg fun i _ => sub_spin_parallelUpdate_mul_nonneg _ _ i

/-- A sequence of signs in which each entry is one of the two before it, and which returns to
itself, has a period that divides two. -/
private theorem apply_add_two_eq {x : ℕ → ℤˣ} {a q : ℕ} (hq : 0 < q)
    (h : ∀ t, a ≤ t → x (t + 2) = x t ∨ x (t + 2) = x (t + 1))
    (hper : ∀ t, a ≤ t → x (t + q) = x t) (t : ℕ) (ht : a ≤ t) : x (t + 2) = x t := by
  by_contra hne
  have h1 : x (t + 2) = x (t + 1) := (h t ht).resolve_left hne
  have hconst : ∀ k, x (t + 1 + k) = x (t + 1) ∧ x (t + 1 + k + 1) = x (t + 1) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, h1⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rcases h (t + 1 + k) (by omega) with e | e
      · exact e.trans ih.1
      · exact e.trans ih.2
  refine hne ?_
  rw [h1, ← hper t ht, show t + q = t + 1 + (q - 1) by omega, (hconst _).1]

/-- **Parallel updates end in a period that divides two** (Goles and Olivos): after finitely many
steps the state repeats after two steps. -/
theorem exists_forall_parallelUpdate_period_two (hJ : ∀ i j, J i j = J j i) (σ : V → ℤˣ) :
    ∃ T, ∀ t, T ≤ t → (parallelUpdate J)^[t + 2] σ = (parallelUpdate J)^[t] σ := by
  set s : ℕ → V → ℤˣ := fun t => (parallelUpdate J)^[t] σ with hs
  have hstep : ∀ t, s (t + 1) = parallelUpdate J (s t) := fun t =>
    Function.iterate_succ_apply' _ _ _
  obtain ⟨a, b, hab, e⟩ : ∃ a b, a < b ∧ s a = s b := by
    obtain ⟨a, b, hne, e⟩ := Finite.exists_ne_map_eq_of_infinite s
    rcases hne.lt_or_gt with h | h
    · exact ⟨a, b, h, e⟩
    · exact ⟨b, a, h, e.symm⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hper : ∀ t, a ≤ t → s (t + (q + 1)) = s t := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => exact e.symm
    | succ t _ ih => rw [Nat.succ_add, hstep, ih, ← hstep]
  set L : ℕ → ℝ := fun t => pairEnergy J (s t) (s (t + 1)) with hL
  have hanti : Antitone L := antitone_nat_of_succ_le fun t => by
    simp only [hL, hstep]
    exact pairEnergy_parallelUpdate_le hJ _
  have hLper : ∀ t, a ≤ t → L (t + (q + 1)) = L t := fun t ht => by
    simp only [hL]
    rw [show t + (q + 1) + 1 = t + 1 + (q + 1) by omega, hper t ht, hper (t + 1) (by omega)]
  have hflat : ∀ t, a ≤ t → L (t + 1) = L t := fun t ht =>
    le_antisymm (hanti (Nat.le_succ t))
      ((hLper t ht).symm.le.trans (hanti (show t + 1 ≤ t + (q + 1) by omega)))
  have hkey : ∀ i t, a ≤ t → s (t + 2) i = s t i ∨ s (t + 2) i = s (t + 1) i := by
    intro i t ht
    have h0 : ∑ j, (spin (s (t + 2)) j - spin (s t) j) * localField J 0 (s (t + 1)) j = 0 := by
      have h := pairEnergy_step hJ (s t)
      simp only [← hstep] at h
      rw [← h, sub_eq_zero]
      exact (hflat t ht).symm
    have hi := (sum_eq_zero_iff_of_nonneg fun j _ => by
      rw [hstep (t + 1)]
      exact sub_spin_parallelUpdate_mul_nonneg _ _ j).1 h0 i (mem_univ i)
    have val : ∀ u v : ℤˣ, signValue u - signValue v = 0 → u = v := fun u v h => by
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl <;> first | rfl | norm_num at h
    rcases mul_eq_zero.1 hi with h | h
    · exact .inl (val _ _ h)
    · refine .inr ?_
      rw [hstep (t + 1), parallelUpdate, h, mul_zero, ite_eq_right (lt_irrefl _)]
  refine ⟨a, fun t ht => funext fun i => ?_⟩
  exact apply_add_two_eq (x := fun t => s t i) (Nat.succ_pos q) (hkey i)
    (fun t ht => congrFun (hper t ht) i) t ht

/-! ### Two neurons that oscillate -/

/-- Two neurons coupled with `J = 1`, one firing and one silent, exchange their states. -/
theorem pairNetwork_parallelUpdate :
    parallelUpdate (fun _ _ : Fin 2 => (1 : ℝ)) ![1, -1] = ![-1, 1]
      ∧ parallelUpdate (fun _ _ : Fin 2 => (1 : ℝ)) ![-1, 1] = ![1, -1] := by
  have h0 : (univ.erase 0 : Finset (Fin 2)) = {1} := by decide
  have h1 : (univ.erase 1 : Finset (Fin 2)) = {0} := by decide
  constructor <;> funext i <;> fin_cases i <;>
    simp [parallelUpdate, localField, spin, h0, h1]

/-- The two states of `pairNetwork_parallelUpdate` differ: the period is two, not one. -/
theorem pairNetwork_ne : (![1, -1] : Fin 2 → ℤˣ) ≠ ![-1, 1] := by decide

/-! ### Zero temperature -/

/-- **The rule of the threshold is Glauber's dynamics at temperature zero**: as `β → ∞`, the rate
of the reversal of a neuron tends to `1` if it disagrees with its field and to `0` if it agrees.
Without a field the rate is `½` at all temperatures. -/
theorem tendsto_glauberRate_atTop (J : V → V → ℝ) (i : V) (σ : V → ℤˣ) :
    Tendsto (fun β => glauberRate J 0 β i σ) atTop
      (𝓝 (if spin σ i * localField J 0 σ i < 0 then 1
        else if 0 < spin σ i * localField J 0 σ i then 0 else 1 / 2)) := by
  have hodd : ∀ β, spin σ i * tanh (β * localField J 0 σ i)
      = tanh (β * (spin σ i * localField J 0 σ i)) := fun β => by
    rcases spin_eq_or σ i with h | h <;> rw [h]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, mul_neg, tanh_neg]
  simp only [glauberRate, hodd]
  generalize spin σ i * localField J 0 σ i = x
  rcases lt_trichotomy x 0 with h | rfl | h
  · have : Tendsto (fun β => tanh (β * x)) atTop (𝓝 (-1)) := by
      have h' := (tendsto_tanh_atTop.comp (tendsto_id.atTop_mul_const (neg_pos.2 h))).neg
      refine h'.congr fun β => ?_
      simp [mul_neg, tanh_neg]
    rw [ite_eq_left h]
    have h2 := (this.const_sub 1).div_const 2
    norm_num at h2
    exact h2
  · simp
  · have : Tendsto (fun β => tanh (β * x)) atTop (𝓝 1) :=
      tendsto_tanh_atTop.comp (tendsto_id.atTop_mul_const h)
    rw [ite_eq_right h.not_gt, ite_eq_left h]
    simpa using (this.const_sub 1).div_const 2

end PhysicsMath.StatisticalMechanics.NeuralNetworks
