module

public import PhysicsMath.QuantumMechanics.Nonlocality.BellTheorem
public import PhysicsMath.QuantumMechanics.Nonlocality.Examples.PRBox

/-!
# Local, quantum and no-signalling correlations

For two settings and two outcomes, the three sets of behaviours are strictly nested:

`local ⊊ quantum ⊊ no-signalling`.

The inclusions hold for all finite sets of settings and outcomes (`IsLocal.isQuantum`,
`IsQuantum.isNoSignalling`); that they are strict is shown here for the smallest case. "Quantum"
means: finite-dimensional systems, tensor product (see `Postulates`).

## Main results
- `local_ssubset_quantum`
- `quantum_ssubset_noSignalling`

## References
- N. Brunner, D. Cavalcanti, S. Pironio, V. Scarani, S. Wehner, *Bell nonlocality*, Rev. Mod. Phys.
  86, 419 (2014)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.Nonlocality

/-- **Local ⊊ quantum.** -/
theorem local_ssubset_quantum :
    {p : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2) | IsLocal p}
      ⊂ {p | IsQuantum p} :=
  ⟨fun _ h => IsLocal.isQuantum h,
    fun h => not_isLocal_bellBehaviour (h isQuantum_bellBehaviour)⟩

/-- **Quantum ⊊ no-signalling.** -/
theorem quantum_ssubset_noSignalling :
    {p : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2) | IsQuantum p}
      ⊂ {p | IsBehaviour p ∧ IsNoSignalling p} :=
  ⟨fun _ h => ⟨IsQuantum.isBehaviour h, IsQuantum.isNoSignalling h⟩,
    fun h => not_isQuantum_prBox (h ⟨isBehaviour_prBox, isNoSignalling_prBox⟩)⟩

end PhysicsMath.QuantumMechanics.Nonlocality
