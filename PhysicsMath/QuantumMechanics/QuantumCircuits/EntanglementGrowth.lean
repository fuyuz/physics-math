module

public import PhysicsMath.QuantumMechanics.QuantumCircuits.Brickwork
public import PhysicsMath.QuantumMechanics.QuantumCircuits.SubsystemEntropy

/-!
# Entanglement grows at most linearly in a circuit

The state of a lattice system with sites of dimension `d` evolves under a circuit of two-site gates.
A gate inside a region `X`, or outside it, does not change the entanglement entropy `S(X)`. A gate
across the boundary changes it by at most `2 log d`. In a brickwork circuit on a chain the cut
between two halves is crossed only by every second layer, so after `t` layers a state without
entanglement across the cut has `S ≤ 2 ⌈t/2⌉ log d`. The circuit is an input; no new physical
assumption is used.

## Main definitions
- `applyCircuit gs χ`: the state after the circuit
- `Gate.Crosses g X`: the gate acts on one site inside and one site outside `X`
- `leftPart N m`: the sites `0, …, m - 1` of the chain

## Main results
- `entanglementEntropy_applyCircuit_of_not_crosses`: gates that do not cross keep the entropy
- `abs_entanglementEntropy_gate_sub_le`: one gate changes it by at most `2 log d`
- `abs_entanglementEntropy_applyCircuit_sub_le`: at most `2 log d` for every gate across the
  boundary
- `entanglementEntropy_brickwork_le`: `S ≤ 2 ⌈t/2⌉ log d` after `t` layers

## Not covered
Rényi entropies, and lower bounds on the entanglement of typical circuits.

## References
- A. Nahum, J. Ruhman, S. Vijay, J. Haah, *Quantum entanglement growth under random unitary
  dynamics*, Phys. Rev. X **7**, 031016 (2017)
-/

@[expose] public section

open Matrix Finset Real
open scoped ComplexOrder

namespace PhysicsMath.QuantumMechanics.QuantumCircuits

open Foundations ManyBody

variable {Λ α : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype α] [DecidableEq α]

/-- The state `C ψ` after the circuit `C`. The last gate of the list acts first. -/
noncomputable def applyCircuit (gs : List (Gate Λ α))
    (χ : State (EuclideanSpace ℂ (Config fun _ : Λ => α))) :
    State (EuclideanSpace ℂ (Config fun _ : Λ => α)) :=
  ⟨toEuclideanCLM (𝕜 := ℂ) (circuitOp gs) χ.vec, by
    have h : toEuclideanCLM (𝕜 := ℂ) (circuitOp gs)
        ∈ unitary (EuclideanSpace ℂ (Config fun _ : Λ => α)
          →L[ℂ] EuclideanSpace ℂ (Config fun _ : Λ => α)) :=
      Unitary.map_mem (toEuclideanCLM (𝕜 := ℂ)) (circuitOp_mem_unitary gs)
    rw [ContinuousLinearMap.norm_map_of_mem_unitary h, χ.norm_vec]⟩

variable (χ : State (EuclideanSpace ℂ (Config fun _ : Λ => α)))

/-- The amplitudes of the evolved state. -/
theorem ofLp_applyCircuit (gs : List (Gate Λ α)) :
    ⇑(applyCircuit gs χ).vec = circuitOp gs *ᵥ ⇑χ.vec := rfl

private theorem state_ext {H : Type*} [NormedAddCommGroup H] {a b : State H} (h : a.vec = b.vec) :
    a = b := by
  cases a
  cases b
  cases h
  rfl

@[simp] theorem applyCircuit_nil : applyCircuit ([] : List (Gate Λ α)) χ = χ := by
  refine state_ext (PiLp.ext fun σ => ?_)
  rw [ofLp_applyCircuit, circuitOp_nil, one_mulVec]

theorem applyCircuit_append (gs hs : List (Gate Λ α)) :
    applyCircuit (gs ++ hs) χ = applyCircuit gs (applyCircuit hs χ) := by
  refine state_ext (PiLp.ext fun σ => ?_)
  rw [ofLp_applyCircuit, ofLp_applyCircuit, ofLp_applyCircuit, circuitOp_append, mulVec_mulVec]

/-- The mean value after the circuit is that of the operator in Heisenberg's picture. -/
theorem dotProduct_applyCircuit (gs : List (Gate Λ α)) (a : SiteOp Λ α) :
    star ⇑(applyCircuit gs χ).vec ⬝ᵥ (a *ᵥ ⇑(applyCircuit gs χ).vec)
      = star ⇑χ.vec ⬝ᵥ (heisenberg gs a *ᵥ ⇑χ.vec) := by
  rw [ofLp_applyCircuit, heisenberg_eq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec, star_eq_conjTranspose, Matrix.mul_assoc]

/-- The operator `a ⊗ 1` determines `a`. -/
theorem onSites_injective [Nonempty α] (X : Finset Λ) :
    Function.Injective (onSites (Q := fun _ : Λ => α) X) := by
  intro a b h
  ext i j
  set p : Outside (fun _ : Λ => α) X := fun _ => Classical.arbitrary α
  have h' := congrFun (congrFun h ((splitConfig X).symm (i, p))) ((splitConfig X).symm (j, p))
  have hi : ∀ i : Inside (fun _ : Λ => α) X,
      (fun z : {z // z ∈ X} => (splitConfig (Q := fun _ : Λ => α) X).symm (i, p) z) = i :=
    fun i => congrArg Prod.fst ((splitConfig X).apply_symm_apply (i, p))
  have ho : ∀ z ∉ X, (splitConfig (Q := fun _ : Λ => α) X).symm (i, p) z
      = (splitConfig X).symm (j, p) z := fun z hz =>
    have e : ∀ i : Inside (fun _ : Λ => α) X, (splitConfig X).symm (i, p) z = p ⟨z, hz⟩ :=
      fun i => congrFun (congrArg Prod.snd ((splitConfig X).apply_symm_apply (i, p))) ⟨z, hz⟩
    (e i).trans (e j).symm
  rwa [onSites_apply, onSites_apply, ite_eq_left ho, ite_eq_left ho, hi, hi] at h'

omit [DecidableEq α] in
private theorem nonempty_config (χ : State (EuclideanSpace ℂ (Config fun _ : Λ => α))) :
    Nonempty (Λ → α) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hv : χ.vec = 0 := Subsingleton.elim _ _
  simpa [hv] using χ.norm_vec

private theorem reducedMatrix_gate_of_disjoint {g : Gate Λ α} {X : Finset Λ}
    (h : Disjoint g.sites X) :
    reducedMatrix (Q := fun _ : Λ => α) ⇑(applyCircuit [g] χ).vec X
      = reducedMatrix (Q := fun _ : Λ => α) ⇑χ.vec X := by
  refine ext_iff_trace_mul_right.2 fun m => ?_
  rw [← dotProduct_onSites_mulVec, ← dotProduct_onSites_mulVec, dotProduct_applyCircuit,
    heisenberg_cons, heisenberg_nil, conj_of_disjoint (isSupportedOn_onSites m) h]

private theorem entanglementEntropy_gate_of_subset {g : Gate Λ α} {X : Finset Λ}
    (h : g.sites ⊆ X) :
    entanglementEntropy (applyCircuit [g] χ) X = entanglementEntropy χ X := by
  obtain ⟨σ⟩ := nonempty_config χ
  have : Nonempty α := ⟨σ g.left⟩
  obtain ⟨w, hw⟩ := g.isSupportedOn_op.mono h
  have hu : wᴴ * w = 1 := by
    refine onSites_injective X ?_
    rw [map_mul, map_one, ← star_eq_conjTranspose, map_star, ← hw, g.star_op_mul_op]
  have hρ : reducedMatrix (Q := fun _ : Λ => α) ⇑(applyCircuit [g] χ).vec X
      = w * reducedMatrix (Q := fun _ : Λ => α) ⇑χ.vec X * wᴴ := by
    refine ext_iff_trace_mul_right.2 fun m => ?_
    rw [← dotProduct_onSites_mulVec, dotProduct_applyCircuit, heisenberg_cons, heisenberg_nil,
      hw, ← map_star, ← map_mul, ← map_mul, dotProduct_onSites_mulVec, star_eq_conjTranspose,
      Matrix.mul_assoc wᴴ, ← Matrix.mul_assoc _ wᴴ, trace_mul_comm, Matrix.mul_assoc m,
      trace_mul_comm m]
    simp only [Matrix.mul_assoc]
  have hpos := posSemidef_reducedMatrix (α := α) (⇑χ.vec) X
  have htr := trace_reducedMatrix χ X
  have hpos' : (w * reducedMatrix (Q := fun _ : Λ => α) ⇑χ.vec X * wᴴ).PosSemidef :=
    hpos.mul_mul_conjTranspose_same w
  have htr' : (w * reducedMatrix (Q := fun _ : Λ => α) ⇑χ.vec X * wᴴ).trace = 1 := by
    rw [trace_mul_cycle, hu, one_mul, htr]
  rw [entanglementEntropy, entanglementEntropy, reducedState_eq_ofMatrix,
    reducedState_eq_ofMatrix χ, ← vonNeumannEntropy_ofMatrix_conj w hu _ hpos htr hpos' htr']
  congr 1
  refine MixedStates.DensityOperator.ext ?_
  exact congrArg (toEuclideanCLM (𝕜 := ℂ)) hρ

/-- A gate **crosses** the boundary of `X` if it acts on one site inside and one outside. -/
def Gate.Crosses (g : Gate Λ α) (X : Finset Λ) : Prop := ¬g.sites ⊆ X ∧ ¬Disjoint g.sites X

instance (g : Gate Λ α) (X : Finset Λ) : Decidable (g.Crosses X) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **A gate inside or outside a region does not change its entanglement entropy.** -/
theorem entanglementEntropy_gate_of_not_crosses {g : Gate Λ α} {X : Finset Λ}
    (h : ¬g.Crosses X) :
    entanglementEntropy (applyCircuit [g] χ) X = entanglementEntropy χ X := by
  rw [Gate.Crosses, not_and_or, not_not, not_not] at h
  rcases h with h | h
  · exact entanglementEntropy_gate_of_subset χ h
  · rw [entanglementEntropy, entanglementEntropy, reducedState_eq_ofMatrix,
      reducedState_eq_ofMatrix χ]
    congr 1
    refine MixedStates.DensityOperator.ext ?_
    exact congrArg (toEuclideanCLM (𝕜 := ℂ)) (reducedMatrix_gate_of_disjoint χ h)

/-- Gates that do not cross the boundary of `X` keep the entanglement entropy of `X`. -/
theorem entanglementEntropy_applyCircuit_of_not_crosses {gs : List (Gate Λ α)} {X : Finset Λ}
    (h : ∀ g ∈ gs, ¬g.Crosses X) :
    entanglementEntropy (applyCircuit gs χ) X = entanglementEntropy χ X := by
  induction gs with
  | nil => rw [applyCircuit_nil]
  | cons g gs ih =>
    rw [← List.singleton_append, applyCircuit_append,
      entanglementEntropy_gate_of_not_crosses _ (h g List.mem_cons_self),
      ih fun k hk => h k (List.mem_cons_of_mem _ hk)]

/-- **One gate changes the entanglement entropy by at most `2 log d`.** -/
theorem abs_entanglementEntropy_gate_sub_le (g : Gate Λ α) (X : Finset Λ) :
    |entanglementEntropy (applyCircuit [g] χ) X - entanglementEntropy χ X|
      ≤ 2 * log (Fintype.card α) := by
  have hlog : 0 ≤ log (Fintype.card α) := log_natCast_nonneg _
  by_cases h : g.Crosses X
  swap
  · rw [entanglementEntropy_gate_of_not_crosses χ h, sub_self, abs_zero]
    positivity
  obtain ⟨x, hxg, hxX⟩ := Finset.not_disjoint_iff.1 h.2
  have hdis : Disjoint g.sites (X.erase x) := by
    obtain ⟨y, hyg, hyX⟩ := Finset.not_subset.1 h.1
    have hxy : x ≠ y := fun e => hyX (e ▸ hxX)
    have hs : g.sites = {x, y} := by
      have hx' := hxg
      have hy' := hyg
      simp only [Gate.sites, mem_insert, mem_singleton] at hx' hy' ⊢
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact absurd rfl hxy
      · rfl
      · rw [pair_comm]
      · exact absurd rfl hxy
    rw [hs, disjoint_insert_left, disjoint_singleton_left]
    exact ⟨notMem_erase _ _, fun hy => hyX (mem_of_mem_erase hy)⟩
  have hinv : entanglementEntropy (applyCircuit [g] χ) (X.erase x)
      = entanglementEntropy χ (X.erase x) :=
    entanglementEntropy_gate_of_not_crosses χ fun hc => hc.2 hdis
  have h1 := abs_entanglementEntropy_insert_sub_le χ (notMem_erase x X)
  have h2 := abs_entanglementEntropy_insert_sub_le (applyCircuit [g] χ) (notMem_erase x X)
  rw [insert_erase hxX] at h1 h2
  rw [hinv] at h2
  rw [abs_sub_le_iff] at h1 h2 ⊢
  exact ⟨by linarith, by linarith⟩

/-- **A circuit changes the entanglement entropy of `X` by at most `2 log d` for every gate that
crosses the boundary.** -/
theorem abs_entanglementEntropy_applyCircuit_sub_le (gs : List (Gate Λ α)) (X : Finset Λ) :
    |entanglementEntropy (applyCircuit gs χ) X - entanglementEntropy χ X|
      ≤ gs.countP (fun g => g.Crosses X) * (2 * log (Fintype.card α)) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [← List.singleton_append, applyCircuit_append, List.countP_append]
    refine (abs_sub_le _ (entanglementEntropy (applyCircuit gs χ) X) _).trans ?_
    rw [Nat.cast_add, add_mul]
    refine add_le_add ?_ ih
    by_cases h : g.Crosses X
    · simpa [h] using abs_entanglementEntropy_gate_sub_le (applyCircuit gs χ) g X
    · rw [entanglementEntropy_gate_of_not_crosses _ h]
      simp [h]

/-! ### The chain -/

variable {N : ℕ}

/-- The sites `0, …, m - 1` of the chain. -/
def leftPart (N m : ℕ) : Finset (Fin N) := {y | y.val < m}

@[simp] theorem mem_leftPart {m : ℕ} {y : Fin N} : y ∈ leftPart N m ↔ y.val < m := by
  simp [leftPart]

variable (G : BrickGates α)

/-- Only the gate on the sites `m - 1`, `m` crosses the cut. -/
theorem crosses_leftPart_iff {k x m : ℕ} (h : x + 1 < N) :
    (G.gate k x h).Crosses (leftPart N m) ↔ x + 1 = m := by
  have hs : (G.gate k x h).sites = {⟨x, Nat.lt_of_succ_lt h⟩, ⟨x + 1, h⟩} := rfl
  rw [Gate.Crosses, hs, insert_subset_iff, singleton_subset_iff, disjoint_insert_left,
    disjoint_singleton_left]
  simp only [mem_leftPart]
  omega

/-- A layer has at most one gate across the cut, and none if the parity does not fit. -/
theorem countP_crosses_brickLayer (k p m : ℕ) :
    (brickLayer G k p : List (Gate (Fin N) α)).countP (fun g => g.Crosses (leftPart N m))
      ≤ if (m + 1) % 2 = p % 2 then 1 else 0 := by
  rw [brickLayer, List.countP_filterMap]
  have key : ∀ x ∈ List.range N, (Option.map (fun g => decide (g.Crosses (leftPart N m)))
      (if h : x % 2 = p % 2 ∧ x + 1 < N then some (G.gate k x h.2) else none)).getD false
        = true →
      (m + 1) % 2 = p % 2 ∧ x = m - 1 := by
    intro x _ hx
    split_ifs at hx with h
    · rw [Option.map_some, Option.getD_some, decide_eq_true_eq, crosses_leftPart_iff] at hx
      omega
    · simp at hx
  split_ifs with hp
  · calc _ ≤ (List.range N).countP (· == m - 1) :=
          List.countP_mono_left fun x hx h => by simpa using (key x hx h).2
      _ ≤ 1 := List.nodup_iff_count_le_one.1 List.nodup_range _
  · exact (List.countP_eq_zero.2 fun x hx h => hp (key x hx h).1).le

/-- The number of gates across the cut after `t` layers is at most `⌈t/2⌉`. -/
theorem countP_crosses_brickwork (p t m : ℕ) :
    (brickwork G p t : List (Gate (Fin N) α)).countP (fun g => g.Crosses (leftPart N m))
      ≤ (t + 1) / 2 := by
  have h : ∀ t, (brickwork G p t : List (Gate (Fin N) α)).countP
      (fun g => g.Crosses (leftPart N m))
      ≤ (t + if (m + 1) % 2 = p % 2 then 1 else 0) / 2 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [brickwork_succ, List.countP_append]
      refine (add_le_add ih (countP_crosses_brickLayer G t (p + t) m)).trans ?_
      split_ifs <;> omega
  refine (h t).trans ?_
  split_ifs <;> omega

/-- **Entanglement grows at most linearly**: if the state has no entanglement across the cut, then
after `t` layers of a brickwork circuit the entropy of the left part is at most
`⌈t/2⌉ · 2 log d`. -/
theorem entanglementEntropy_brickwork_le
    (χ : State (EuclideanSpace ℂ (Config fun _ : Fin N => α))) (p t m : ℕ)
    (h0 : entanglementEntropy χ (leftPart N m) = 0) :
    entanglementEntropy (applyCircuit (brickwork G p t) χ) (leftPart N m)
      ≤ ((t + 1) / 2 : ℕ) * (2 * log (Fintype.card α)) := by
  have h := abs_entanglementEntropy_applyCircuit_sub_le χ (brickwork G p t) (leftPart N m)
  rw [h0, sub_zero] at h
  refine (le_abs_self _).trans (h.trans ?_)
  have hlog : 0 ≤ log (Fintype.card α) := log_natCast_nonneg _
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (countP_crosses_brickwork G p t m))
    (by positivity)

end PhysicsMath.QuantumMechanics.QuantumCircuits
