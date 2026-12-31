module

public import PhysicsMath.CondensedMatter.ToricCode.RandomErrors.Threshold

/-!
# Random `X` errors: the same threshold by duality

Flips `X^e` violate plaquettes, and they are corrected exactly if error plus correction is a
coboundary. This is the problem of `Z` errors on the dual complex. The dual of the square lattice on
the torus is the square lattice again, so the decoder of the smallest weight fails for `X` errors
with the same bound as for `Z` errors.

## Physical assumptions
None beyond the postulates of quantum mechanics. The inputs of the model: the flips of different
qubits are independent and of the same probability, and measurement and correction are perfect.

## Main results
- `failureProbability_reindex`: complexes that differ by the names of their cells
- `failureProbability_torus_dual_le`: the bound for `X` errors

## Not covered
Errors of both kinds that are correlated, faulty syndromes and faulty gates.

## References
- E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*, J. Math. Phys.
  **43**, 4452 (2002), doi 10.1063/1.1499754
-/

@[expose] public section

open Matrix Finset

namespace PhysicsMath.CondensedMatter.ToricCode

open PhysicsMath.Mathematics

/-- **Renaming the edges**: if `σ` maps the syndromes and the boundaries of `C` to those of `C'`,
every decoder of the smallest weight for `C'` gives one for `C` that fails with the same
probability. -/
theorem failureProbability_reindex {V E F F' : Type*} [Fintype V] [Fintype E] [Fintype F]
    [Fintype F'] [DecidableEq E] (C : Complex2 V E F) (C' : Complex2 V E F') (σ : E ≃ E)
    (hd : ∀ e : E → ZMod 2, C'.d1 *ᵥ (e ∘ σ.symm) = C.d1 *ᵥ e)
    (hB : ∀ e : E → ZMod 2, e ∘ σ.symm ∈ C'.boundaries ↔ e ∈ C.boundaries)
    {dec' : (V → ZMod 2) → E → ZMod 2} (hdec : IsMinWeightDecoder C' dec') (p : ℝ) :
    ∃ dec, IsMinWeightDecoder C dec
      ∧ failureProbability C' dec' p = failureProbability C dec p := by
  classical
  have hnorm : ∀ (τ : E ≃ E) (e : E → ZMod 2), hammingNorm (e ∘ τ) = hammingNorm e := by
    intro τ e
    refine card_equiv τ fun x => ?_
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
  have hcomp : ∀ e : E → ZMod 2, (e ∘ σ) ∘ σ.symm = e := fun e => by
    rw [Function.comp_assoc, σ.self_comp_symm, Function.comp_id]
  have hcomp' : ∀ e : E → ZMod 2, (e ∘ σ.symm) ∘ σ = e := fun e => by
    rw [Function.comp_assoc, σ.symm_comp_self, Function.comp_id]
  refine ⟨fun s => dec' s ∘ σ, ⟨fun e => ?_, fun e => ?_⟩, ?_⟩
  · have h := hdec.syndrome (e ∘ σ.symm)
    rw [hd] at h
    rwa [← hd, hcomp]
  · have h := hdec.minimal (e ∘ σ.symm)
    rw [hd] at h
    rwa [hnorm σ, ← hnorm σ.symm e]
  · rw [failureProbability, failureProbability]
    symm
    refine sum_equiv (Equiv.arrowCongr σ (Equiv.refl (ZMod 2))) (fun e => ?_) fun e _ => ?_
    · have h : (e ∘ σ.symm) + dec' (C'.d1 *ᵥ (e ∘ σ.symm))
          = (e + dec' (C.d1 *ᵥ e) ∘ σ) ∘ σ.symm := by
        rw [hd]
        conv_lhs => rw [← hcomp (dec' (C.d1 *ᵥ e))]
        rfl
      simp only [mem_filter, mem_univ, true_and]
      change _ ↔ (e ∘ σ.symm) + dec' (C'.d1 *ᵥ (e ∘ σ.symm)) ∉ C'.boundaries
      rw [h, hB]
    · change chainWeight p e = chainWeight p (e ∘ σ.symm)
      rw [chainWeight, chainWeight, hnorm σ.symm]

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-- The edge of the lattice that the dual edge crosses, after moving the dual lattice by half a
step. -/
def torusDualEdge : TorusEdge L₁ L₂ ≃ TorusEdge L₁ L₂ where
  toFun e := if e.2 = 0 then (e.1 + (1, 0), 1) else (e.1 + (0, 1), 0)
  invFun e := if e.2 = 0 then (e.1 - (0, 1), 1) else (e.1 - (1, 0), 0)
  left_inv := by
    rintro ⟨v, i⟩
    fin_cases i <;> simp
  right_inv := by
    rintro ⟨v, i⟩
    fin_cases i <;> simp

private theorem torus_dual_d1_apply (p : TorusVertex L₁ L₂) (e : TorusEdge L₁ L₂) :
    (torus L₁ L₂).dual.d1 p (torusDualEdge e) = (torus L₁ L₂).d1 p e := by
  have h : ∀ f : TorusEdge L₁ L₂,
      (torus L₁ L₂).dual.d1 p f = ((torus L₁ L₂).d2 *ᵥ Pi.single p 1) f := fun f => by
    rw [mulVec_single_one]
    rfl
  obtain ⟨v, i⟩ := e
  have hsub : ∀ a b : TorusVertex L₁ L₂, (Pi.single p (1 : ZMod 2) : TorusVertex L₁ L₂ → ZMod 2)
      (a - b) = (Pi.single (a) (1 : ZMod 2) : TorusVertex L₁ L₂ → ZMod 2) (p + b) := by
    intro a b
    simp only [Pi.single_apply, sub_eq_iff_eq_add, eq_comm (a := a)]
  change _ = (Pi.single v 1 + Pi.single (v + torusStep i) 1 : TorusVertex L₁ L₂ → ZMod 2) p
  rw [h]
  fin_cases i
  · change ((torus L₁ L₂).d2 *ᵥ Pi.single p 1) (v + (1, 0), 1) = _
    rw [torus_d2_mulVec_one, add_sub_cancel_right]
    simp only [Pi.add_apply, Pi.single_apply, torusStep, eq_comm (a := p)]
    exact add_comm _ _
  · change ((torus L₁ L₂).d2 *ᵥ Pi.single p 1) (v + (0, 1), 0) = _
    rw [torus_d2_mulVec_zero, add_sub_cancel_right]
    simp only [Pi.add_apply, Pi.single_apply, torusStep, eq_comm (a := p)]
    exact add_comm _ _

/-- The syndromes of the dual lattice are those of the lattice. -/
private theorem torus_dual_d1_mulVec (e : TorusEdge L₁ L₂ → ZMod 2) :
    (torus L₁ L₂).dual.d1 *ᵥ (e ∘ torusDualEdge.symm) = (torus L₁ L₂).d1 *ᵥ e := by
  funext p
  simp only [mulVec, dotProduct]
  refine (Equiv.sum_comp torusDualEdge _).symm.trans (sum_congr rfl fun x _ => ?_)
  rw [torus_dual_d1_apply, Function.comp_apply, Equiv.symm_apply_apply]

/-- A boundary of faces, seen on the dual lattice. -/
private theorem torus_dual_d2_mulVec (f : TorusVertex L₁ L₂ → ZMod 2) :
    (torus L₁ L₂).dual.d2 *ᵥ (fun u => f (u - (1, 1)))
      = ((torus L₁ L₂).d2 *ᵥ f) ∘ torusDualEdge.symm := by
  have h : ∀ (g : TorusVertex L₁ L₂ → ZMod 2) (x : TorusEdge L₁ L₂),
      ((torus L₁ L₂).dual.d2 *ᵥ g) x = g x.1 + g (x.1 + torusStep x.2) := fun g x => by
    change ((torus L₁ L₂).d1ᵀ *ᵥ g) x = _
    rw [mulVec_transpose, torus_vecMul_d1]
  funext x
  obtain ⟨e, rfl⟩ := torusDualEdge.surjective x
  rw [Function.comp_apply, Equiv.symm_apply_apply, h]
  obtain ⟨v, i⟩ := e
  have h11 : ((1, 1) : TorusVertex L₁ L₂) = (1, 0) + (0, 1) := by
    rw [Prod.mk_add_mk, add_zero, zero_add]
  fin_cases i
  · change f (v + (1, 0) - (1, 1)) + f (v + (1, 0) + (0, 1) - (1, 1))
      = ((torus L₁ L₂).d2 *ᵥ f) (v, 0)
    have h1 : v + (1, 0) - (1, 1) = v - (0, 1) := by
      rw [h11]
      abel
    have h2 : v + (1, 0) + (0, 1) - (1, 1) = v := by
      rw [h11]
      abel
    rw [torus_d2_mulVec_zero, h1, h2, add_comm]
  · change f (v + (0, 1) - (1, 1)) + f (v + (0, 1) + (1, 0) - (1, 1))
      = ((torus L₁ L₂).d2 *ᵥ f) (v, 1)
    have h1 : v + (0, 1) - (1, 1) = v - (1, 0) := by
      rw [h11]
      abel
    have h2 : v + (0, 1) + (1, 0) - (1, 1) = v := by
      rw [h11]
      abel
    rw [torus_d2_mulVec_one, h1, h2, add_comm]

/-- The boundaries of the dual lattice are those of the lattice. -/
private theorem torus_dual_mem_boundaries (e : TorusEdge L₁ L₂ → ZMod 2) :
    e ∘ torusDualEdge.symm ∈ (torus L₁ L₂).dual.boundaries ↔ e ∈ (torus L₁ L₂).boundaries := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨fun u => g (u + (1, 1)), ?_⟩
    have h := torus_dual_d2_mulVec (fun u => g (u + (1, 1)))
    simp only [sub_add_cancel] at h
    funext x
    have h' := congrFun (h.symm.trans hg) (torusDualEdge x)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, mulVecLin_apply] using h'
  · rintro ⟨f, rfl⟩
    exact ⟨_, torus_dual_d2_mulVec f⟩

/-- **`X` errors**: for `p < 1/36` the decoder of the smallest weight fails with a probability
that is exponentially small in the width of the torus. -/
theorem failureProbability_torus_dual_le {dec : (TorusVertex L₁ L₂ → ZMod 2) →
    TorusEdge L₁ L₂ → ZMod 2} (hdec : IsMinWeightDecoder (torus L₁ L₂).dual dec) {p : ℝ}
    (h0 : 0 ≤ p) (hp : p < 1 / 36) :
    failureProbability (torus L₁ L₂).dual dec p
      ≤ 4 / (3 * (1 - 6 * √p)) * (L₁ * L₂) * (6 * √p) ^ min L₁ L₂ := by
  obtain ⟨dec', h', heq⟩ := failureProbability_reindex (torus L₁ L₂) (torus L₁ L₂).dual
    torusDualEdge torus_dual_d1_mulVec torus_dual_mem_boundaries hdec p
  exact heq ▸ failureProbability_torus_le h' h0 hp

end PhysicsMath.CondensedMatter.ToricCode
