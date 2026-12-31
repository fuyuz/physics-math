module

public import PhysicsMath.ParticlePhysics.Unification.BetaCoefficients

/-!
# The anomalies of the baryon and lepton number currents

The anomaly of the current of a charge `Q` in the field of two gauge generators is proportional to
the trace of `Q T²` over the left-handed fermions (for two different generators its symmetrized
form, which follows by polarization). For one generation of the Standard Model the traces for `B`
and for `L` are equal for every generator `T = (A, W, t)` of `su(3) ⊕ su(2) ⊕ u(1)`:

`tr (B T²) = tr (L T²) = tr W² + t²/2`.

So the current of `B - L` has **no** anomaly in the gauge fields of the Standard Model, and that
of `B + L` has one, for the fields of `SU(2)` and of hypercharge but none for colour
('t Hooft). This is the source of the `(B + L)`-violating reactions used in
`ChemicalEquilibrium.lean`.

## Physical assumptions
The field content of one generation with its hypercharges (the representation of `Anomalies/`) and
the baryon and lepton numbers of the fields are **inputs**. That the anomaly is proportional to
this trace (the triangle diagram) is not derived here.

## Main definitions
- `baryonMatrix`, `leptonMatrix`

## Main results
- `trace_baryonMatrix_mul_sq`, `trace_leptonMatrix_mul_sq`
- `trace_baryon_sub_lepton_mul_sq`: `B - L` has no anomaly
- `exists_baryon_add_lepton_anomaly`
- `trace_baryonMatrix_mul_sq_colour`: no anomaly of `B` in the strong interaction

## Not covered
The anomalies of `B - L` with itself and with gravity, which vanish only with a right-handed
neutrino; the change of `B + L` by `2 N_f` times the winding number of the `SU(2)` field.

## References
- G. 't Hooft, *Symmetry breaking through Bell–Jackiw anomalies*, Phys. Rev. Lett. **37**, 8
  (1976), doi 10.1103/PhysRevLett.37.8
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.GaugeTheory.YangMills

namespace PhysicsMath.ParticlePhysics.BaryonNumber

open Anomalies Unification

/-- The baryon number of the left-handed fields `Q`, `u^c`, `d^c`, `L`, `e^c`. -/
noncomputable def baryonMatrix : Matrix (Generation 3) (Generation 3) ℂ :=
  diagonal (Sum.elim (Sum.elim (fun _ => 1 / 3) fun _ => -(1 / 3))
    (Sum.elim (fun _ => -(1 / 3)) (Sum.elim (fun _ => 0) fun _ => 0)))

/-- The lepton number of the left-handed fields. -/
noncomputable def leptonMatrix : Matrix (Generation 3) (Generation 3) ℂ :=
  diagonal (Sum.elim (Sum.elim (fun _ => 0) fun _ => 0)
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => -1)))

/-- The trace of a block diagonal matrix that is constant on each multiplet, times the square of a
generator. -/
private theorem trace_charge_mul_sq (h : Hypercharges) (X : GaugeLie 3) (q u d l e : ℂ) :
    trace (diagonal (Sum.elim (Sum.elim (fun _ => q) fun _ => u)
        (Sum.elim (fun _ => d) (Sum.elim (fun _ => l) fun _ => e)))
      * smRep 3 h X ^ 2)
      = q * trace (quarkDoubletRep 3 h.q X ^ 2) + u * trace (antiquarkRep 3 h.u X ^ 2)
        + d * trace (antiquarkRep 3 h.d X ^ 2) + l * trace (doubletRep 3 h.l X ^ 2)
        + e * trace (phaseRep 3 (Fin 1) h.e X ^ 2) := by
  simp only [smRep, pow_two, blockSum_apply, ← fromBlocks_diagonal, ← smul_one_eq_diagonal,
    fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, trace_fromBlocks,
    Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]
  ring

/-- **`tr (B T²) = tr W² + t²/2`** for `T = (A, W, t)`: the colour matrices drop out. -/
theorem trace_baryonMatrix_mul_sq (X : GaugeLie 3) :
    trace (baryonMatrix * smRep 3 standardHypercharges X ^ 2)
      = trace (weak X ^ 2) + (abelian X : ℂ) ^ 2 / 2 := by
  rw [baryonMatrix, trace_charge_mul_sq, trace_quarkDoubletRep_sq, trace_antiquarkRep_sq,
    trace_antiquarkRep_sq]
  simp only [standardHypercharges, zero_mul, add_zero, mul_pow, I_sq]
  push_cast
  ring

/-- **`tr (L T²)` is the same.** -/
theorem trace_leptonMatrix_mul_sq (X : GaugeLie 3) :
    trace (leptonMatrix * smRep 3 standardHypercharges X ^ 2)
      = trace (weak X ^ 2) + (abelian X : ℂ) ^ 2 / 2 := by
  rw [leptonMatrix, trace_charge_mul_sq, trace_doubletRep_sq, trace_phaseRep_sq]
  simp only [standardHypercharges, zero_mul, add_zero, zero_add, mul_pow, I_sq,
    Fintype.card_fin]
  push_cast
  ring

/-- **`B - L` has no anomaly** in the gauge fields of the Standard Model. -/
theorem trace_baryon_sub_lepton_mul_sq (X : GaugeLie 3) :
    trace ((baryonMatrix - leptonMatrix) * smRep 3 standardHypercharges X ^ 2) = 0 := by
  rw [Matrix.sub_mul, trace_sub, trace_baryonMatrix_mul_sq, trace_leptonMatrix_mul_sq, sub_self]

/-- **`B` has no anomaly in the strong interaction.** -/
theorem trace_baryonMatrix_mul_sq_colour (X : GaugeLie 3) (hw : weak X = 0)
    (ha : abelian X = 0) : trace (baryonMatrix * smRep 3 standardHypercharges X ^ 2) = 0 := by
  rw [trace_baryonMatrix_mul_sq, hw, ha, zero_pow two_ne_zero, trace_zero, ofReal_zero,
    zero_pow two_ne_zero, zero_div, add_zero]

/-- **`B + L` has an anomaly**, already for the hypercharge. -/
theorem exists_baryon_add_lepton_anomaly :
    ∃ X : GaugeLie 3,
      trace ((baryonMatrix + leptonMatrix) * smRep 3 standardHypercharges X ^ 2) ≠ 0 := by
  refine ⟨(0, 0, 1), ?_⟩
  have hw : weak ((0, 0, 1) : GaugeLie 3) = 0 := rfl
  have ha : abelian ((0, 0, 1) : GaugeLie 3) = 1 := rfl
  rw [Matrix.add_mul, trace_add, trace_baryonMatrix_mul_sq, trace_leptonMatrix_mul_sq, hw, ha,
    zero_pow two_ne_zero, trace_zero, ofReal_one, one_pow, zero_add, add_halves]
  exact one_ne_zero

end PhysicsMath.ParticlePhysics.BaryonNumber
