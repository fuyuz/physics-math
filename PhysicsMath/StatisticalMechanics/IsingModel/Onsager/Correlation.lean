module

public import PhysicsMath.Mathematics.CurrentMaps
public import PhysicsMath.Mathematics.TraceProduct
public import PhysicsMath.StatisticalMechanics.IsingModel.FourPoint
public import PhysicsMath.StatisticalMechanics.IsingModel.Onsager.Transfer

/-!
# The two-point function of a box, the torus and the transfer matrix

The free state of the box `[-L, L]²` has smaller correlations than the torus with `M` rows and `N`
columns if `M, N ≥ 2L+1`, since the torus contains the bonds of the box and Griffiths' second
inequality holds. On the torus the correlation of two spins `m` rows apart is

`tr (s V^m s' V^(M-m)) / tr V^M`,

`V` the transfer matrix and `s`, `s'` the multiplications by the two spins. Since the couplings
are equal, either of the two lattice directions can be taken as the one between rows.

## Physical assumptions
The nearest-neighbour ferromagnetic Ising model on a box and on a torus; its Gibbs state is the
canonical distribution.

## Main definitions
- `torusEnds`: the graph of the torus

## Main results
- `twoPoint_box_le_torus`: the box is below the torus
- `torusCorr_mul_trace`: the torus correlation as a trace

## References
- R. B. Griffiths, *Correlations in Ising ferromagnets*, J. Math. Phys. **8**, 478 (1967)
- T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of many
  fermions*, Rev. Mod. Phys. **36**, 856 (1964)
-/

@[expose] public section

namespace PhysicsMath.StatisticalMechanics.IsingModel

open Matrix Finset Real PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.Canonical
open scoped NNReal symmDiff

variable {M N L : ℕ} [NeZero M] [NeZero N] {K : ℝ}

/-- The graph of the torus: from every site one bond to the next row and one to the next
column. -/
def torusEnds (M N : ℕ) [NeZero M] [NeZero N] (e : (Fin M × Fin N) × Fin 2) :
    (Fin M × Fin N) × (Fin M × Fin N) :=
  (e.1, if e.2 = 0 then (e.1.1 + 1, e.1.2) else (e.1.1, e.1.2 + 1))

/-- The box embeds in every torus of side at least `2L+1`, with either lattice direction `κ` as
the one between rows: its free correlations are at most those of the torus. The two columns do not
depend on the number `M` of rows. -/
theorem twoPoint_box_le_torus (hK : 0 ≤ K) (κ : Fin 2) (hN : 2 * L + 1 ≤ N) {x y : Site 2}
    (hx : x ∈ box 2 L) (hy : y ∈ box 2 L) :
    ∃ j j' : Fin N, ∀ (M : ℕ) [NeZero M], 2 * L + 1 ≤ M → ∀ r : Fin M, (r.val : ℤ) = y κ - x κ →
      twoPoint (box 2 L) K x y
        ≤ currentCorr (torusEnds M N) (fun _ => K.toNNReal) ({(0, j)} ∆ {(r, j')}) := by
  open Fin.CommRing in
  refine ⟨((x (κ + 1) : ℤ) : Fin N), ((y (κ + 1) : ℤ) : Fin N), fun M _ hM r hr => ?_⟩
  open Fin.CommRing in
  set φ : box 2 L → Fin M × Fin N := fun z =>
    (((z.1 κ - x κ : ℤ) : Fin M), ((z.1 (κ + 1) : ℤ) : Fin N)) with hφdef
  set ψ : FreeEdge (box 2 L) → (Fin M × Fin N) × Fin 2 := fun e =>
    (φ (freeEnds (box 2 L) e).1, if e.1.2 = κ then 0 else 1) with hψdef
  open Fin.CommRing in
  have hcast : ∀ (n : ℕ) [NeZero n] (a b : ℤ), 2 * L + 1 ≤ n → |a - b| ≤ 2 * L →
      (a : Fin n) = b → a = b := by
    intro n _ a b hn hab h
    have hdvd := (CharP.intCast_eq_intCast (Fin n) n).mp h
    have h0 : b - a = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd hdvd.dvd ?_
      rw [abs_sub_comm]
      omega
    omega
  have hdiff : ∀ z w : box 2 L, ∀ i, |z.1 i - w.1 i| ≤ 2 * L := fun z w i => by
    have hz := abs_le.mp (mem_box.mp z.2 i)
    have hw := abs_le.mp (mem_box.mp w.2 i)
    rw [abs_le]
    omega
  have htwo : ∀ i : Fin 2, i = κ ∨ i = κ + 1 := fun i =>
    (by decide : ∀ k i : Fin 2, i = k ∨ i = k + 1) κ i
  have hκ : κ + 1 ≠ κ := (by decide : ∀ k : Fin 2, k + 1 ≠ k) κ
  have hφ : Function.Injective φ := by
    intro z w h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    have hrow := hcast M _ _ hM (by simpa using hdiff z w κ) h1
    have hcol := hcast N _ _ hN (hdiff z w (κ + 1)) h2
    refine Subtype.ext (funext fun i => ?_)
    rcases htwo i with rfl | rfl
    · omega
    · exact hcol
  have hψ : Set.InjOn ψ (univ : Finset (FreeEdge (box 2 L))) := by
    intro e _ f _ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    have h3 : e.1.1 = f.1.1 := congrArg Subtype.val (hφ h1)
    have h4 : e.1.2 = f.1.2 := by
      simp only [hψdef] at h2
      rcases htwo e.1.2 with he | he <;> rcases htwo f.1.2 with hf | hf <;>
        simp [he, hf, hκ] at h2 ⊢
    exact Subtype.ext (Prod.ext h3 h4)
  have hends : ∀ e ∈ (univ : Finset (FreeEdge (box 2 L))),
      torusEnds M N (ψ e) = (φ (freeEnds (box 2 L) e).1, φ (freeEnds (box 2 L) e).2) := by
    intro e _
    refine Prod.ext rfl ?_
    have hhead : ∀ i, e.1.head i = e.1.1 i + if i = e.1.2 then 1 else 0 := fun i => by
      rw [Bond.head, Pi.add_apply, unitVec, Pi.single_apply]
    open Fin.CommRing in
    rcases htwo e.1.2 with he | he
    · simp only [torusEnds, hψdef, he, ite_true, hφdef, freeEnds, hhead, hκ, ite_false, add_zero]
      congr 1
      push_cast
      ring
    · simp only [torusEnds, hψdef, he, hκ, ite_false, one_ne_zero, hφdef, freeEnds, hhead,
        hκ.symm, ite_true, add_zero]
      congr 1
      push_cast
      ring
  have h := currentCorr_le_of_embedding (freeEnds (box 2 L)) (torusEnds M N)
    (fun _ => K.toNNReal) (fun _ => K.toNNReal) φ hφ ψ univ hψ hends (fun _ _ => le_rfl)
    (fun e he => absurd (mem_univ e) he) ⟨x, hx⟩ ⟨y, hy⟩
  rw [twoPoint_eq_currentCorr hK hx hy]
  refine h.trans_eq ?_
  have h0 : φ ⟨x, hx⟩ = (0, ((x (κ + 1) : ℤ) : Fin N)) := by
    open Fin.CommRing in
    simp only [hφdef, sub_self, Int.cast_zero]
  have h1 : φ ⟨y, hy⟩ = (r, ((y (κ + 1) : ℤ) : Fin N)) := by
    open Fin.CommRing in
    simp only [hφdef, ← hr, Int.cast_natCast, Fin.cast_val_eq_self]
  rw [h0, h1]

/-- The torus correlation as an average over the configurations of the torus. -/
private theorem torusCorr_eq_sum (hK : 0 ≤ K) (p q : Fin M × Fin N) :
    currentCorr (torusEnds M N) (fun _ => K.toNNReal) ({p} ∆ {q})
      = (∑ σ : Fin M → Fin N → ℤˣ, exp (-1 * torusEnergy K K σ)
            * (signValue (σ p.1 p.2) * signValue (σ q.1 q.2)))
        / torusPartitionFunction M N K K := by
  have hw : ∀ σ : Fin M → Fin N → ℤˣ,
      characterWeight (fun _ : (Fin M × Fin N) × Fin 2 => (K.toNNReal : ℝ))
          (fun e => setChar (edgeSet (torusEnds M N) e)) (Function.uncurry σ)
        = exp (-1 * torusEnergy K K σ) := by
    intro σ
    unfold characterWeight torusEnergy
    refine congrArg exp ?_
    rw [neg_one_mul, neg_neg, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Fin.sum_univ_two, edgeSet, torusEnds, ite_true, one_ne_zero, ite_false,
      setChar_pair, map_mul, Function.uncurry_apply_pair, Real.coe_toNNReal K hK]
  unfold currentCorr characterExpect torusPartitionFunction partitionFunction
  rw [← (Equiv.curry (Fin M) (Fin N) ℤˣ).symm.sum_comp,
    ← (Equiv.curry (Fin M) (Fin N) ℤˣ).symm.sum_comp]
  have hc : ∀ σ : Fin M → Fin N → ℤˣ,
      (Equiv.curry (Fin M) (Fin N) ℤˣ).symm σ = Function.uncurry σ := fun _ => rfl
  simp only [hc, hw, setChar_pair, map_mul, mul_comm (exp _)]
  simp only [Function.uncurry]

/-- **The torus correlation of two spins `a + 1` rows apart is a trace**:
`⟨σ_(0 j) σ_(a+1, j')⟩ tr V^M = tr (s_j V^(a+1) s_j' V^(b+1))` with `M = a + b + 2`. -/
theorem torusCorr_mul_trace (hK : 0 ≤ K) (a b : ℕ) (j j' : Fin N) :
    currentCorr (torusEnds (a + 1 + (b + 1)) N) (fun _ => K.toNNReal)
        ({(0, j)} ∆ {(Fin.natAdd (a + 1) 0, j')})
        * (transferMatrix N K K ^ (a + 1 + (b + 1))).trace.re
      = (diagonal (fun T => (rowSpin T j : ℂ)) * transferMatrix N K K ^ (a + 1)
          * diagonal (fun T => (rowSpin T j' : ℂ)) * transferMatrix N K K ^ (b + 1)).trace.re := by
  have hZ : 0 < torusPartitionFunction (a + 1 + (b + 1)) N K K := partitionFunction_pos _ _
  have htr : (diagonal (fun T => (rowSpin T j : ℂ)) * transferMatrix N K K ^ (a + 1)
        * diagonal (fun T => (rowSpin T j' : ℂ)) * transferMatrix N K K ^ (b + 1)).trace
      = ((∑ σ : Fin (a + 1 + (b + 1)) → Fin N → ℤˣ, exp (-1 * torusEnergy K K σ)
          * (signValue (σ 0 j) * signValue (σ (Fin.natAdd (a + 1) 0) j')) : ℝ) : ℂ) := by
    rw [trace_diagonal_pow_diagonal_pow,
      ← (Equiv.piCongrRight fun _ : Fin (a + 1 + (b + 1)) => rowEquiv N).sum_comp,
      Complex.ofReal_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [prod_transferMatrix_apply]
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, signValue_rowEquiv]
    push_cast
    ring
  rw [trace_transferMatrix_pow, Complex.ofReal_re, htr, Complex.ofReal_re, torusCorr_eq_sum hK,
    div_mul_cancel₀ _ hZ.ne']

end PhysicsMath.StatisticalMechanics.IsingModel
