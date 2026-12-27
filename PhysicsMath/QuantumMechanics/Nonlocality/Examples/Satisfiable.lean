module

public import PhysicsMath.QuantumMechanics.Nonlocality.GHZ
public import PhysicsMath.QuantumMechanics.Nonlocality.PeresMermin

/-!
# The assumptions can be satisfied

Examples for the assumptions of `Postulates` that the other files only refute: a local model for
two and for three parties, and a noncontextual value assignment for a system with a single state,
`H = ℂ`. (No-signalling is satisfied by `prBox`, quantum models by `bellBehaviour`.) The
Kochen–Specker theorem shows that there is no value assignment for two qubits.

## Main results
- `isLocal_deterministic`, `isTripartiteLocalModel_const`
- `isNoncontextualValuation_complex`
-/

@[expose] public section

open MeasureTheory

namespace PhysicsMath.QuantumMechanics.Nonlocality

/-- The behaviour in which both parties always obtain the outcome `0` is local. -/
theorem isLocal_deterministic :
    IsLocal (deterministic (A := Fin 2) (B := Fin 2) (fun _ : Fin 2 => 0) fun _ : Fin 2 => 0) := by
  classical
  refine IsDeterministicMixture.isLocal
    (q := fun s => if s = (fun _ => 0, fun _ => 0) then 1 else 0)
    ⟨fun _ => by positivity, by simp, fun _ _ _ _ => ?_⟩
  simp

/-- Three parties that always obtain the outcome `0` have a local model. -/
theorem isTripartiteLocalModel_const :
    IsTripartiteLocalModel (Measure.dirac ()) (fun a _ _ => if a = 0 then 1 else 0)
      (fun b _ _ => if b = 0 then 1 else 0) (fun c _ _ => if c = 0 then 1 else 0)
      (fun a b c _ _ _ => (if a = 0 then 1 else 0) * (if b = 0 then 1 else 0)
        * (if c = 0 then 1 else 0)) := by
  refine ⟨inferInstance, fun _ _ => ⟨measurable_const, measurable_const, measurable_const⟩,
    fun _ _ _ => ⟨by positivity, by positivity, by positivity⟩, fun _ _ => by simp,
    fun _ _ _ _ _ _ => by simp⟩

/-- **A noncontextual value assignment for the one-dimensional system**: the value of an operator
`T` on `ℂ` is the real part of `T 1`. -/
theorem isNoncontextualValuation_complex :
    IsNoncontextualValuation (H := ℂ) fun T => (T 1).re := by
  refine ⟨by simp, by simp, fun S T _ hT _ => ?_⟩
  have h : ∀ R : ℂ →L[ℂ] ℂ, ∀ z, R z = z * R 1 := fun R z => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have him : (T 1).im = 0 := by
    have hs := hT.isSymmetric (1 : ℂ) (1 : ℂ)
    simp [RCLike.inner_apply] at hs
    exact Complex.conj_eq_iff_im.mp hs
  rw [mul_apply_eq_comp, h S, Complex.mul_re, him]
  ring

end PhysicsMath.QuantumMechanics.Nonlocality
