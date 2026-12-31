module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import PhysicsMath.SpaceTime.Minkowski.Nondegenerate

/-!
# Weinberg's soft photons and gravitons: conservation of charge and equivalence principle

A reaction of particles with four-momenta `p_n`, `η_n = 1` for outgoing and `-1` for incoming
ones, `∑ η_n p_n = 0`. The amplitude with one more soft massless particle of momentum `q` is the
amplitude without it times a soft factor. For a photon with polarization `ε` the factor is
`∑ η_n e_n (p_n·ε)/(p_n·q)`; it does not change under `ε → ε + κq` exactly if `∑ η_n e_n = 0`:
**Lorentz invariance requires that the charge is conserved**. For a graviton with a symmetric
`ε_μν` it is `∑ η_n κ_n ε(p_n, p_n)/(p_n·q)`; it does not change under
`ε_μν → ε_μν + q_μ ξ_ν + ξ_μ q_ν` exactly if `∑ η_n κ_n p_n = 0`. For two particles into two with
three linearly independent momenta this and the conservation of momentum force all `κ_n` to be
equal: **the principle of equivalence**.

## Physical assumptions
**The form of the soft factors** (Weinberg), an input that describes the amplitude for the
emission of a soft photon or graviton and is not derived here; **gauge invariance** of the factor,
which for a massless particle of spin one or two follows from Lorentz invariance, as the
polarizations are only defined up to these shifts; conservation of momentum. Units `ħ = c = 1`.

## Main definitions
- `softPhotonFactor η e p q ε`
- `softGravitonFactor η κ p q ε`
- `gaugeShift q ξ`
- `centreOfMassMomentum E k v`

## Main results
- `softPhotonFactor_gauge_iff`: **conservation of charge**
- `softGravitonFactor_gauge_iff`
- `couplings_eq_of_conservation`: **the principle of equivalence**
- `linearIndependent_centreOfMass`: the momenta are independent for a scattering angle other than
  `0` and `π`

## Not covered
The derivation of the soft factors from Feynman rules or from the analyticity of the amplitudes;
the subleading terms.

## References
- S. Weinberg, *Photons and Gravitons in S-Matrix Theory: Derivation of Charge Conservation and
  Equality of Gravitational and Inertial Mass*, Phys. Rev. **135**, B1049 (1964),
  doi 10.1103/PhysRev.135.B1049
-/

@[expose] public section

open Matrix
open scoped Real

namespace PhysicsMath.ParticlePhysics.SoftTheorems

open PhysicsMath.SpaceTime.Minkowski LinearMap

variable {ι : Type*} [Fintype ι] {η e κ : ι → ℝ} {p : ι → FourVector} {q : FourVector}

/-- **The soft factor of a photon**, `∑ η_n e_n (p_n·ε)/(p_n·q)`. -/
noncomputable def softPhotonFactor (η e : ι → ℝ) (p : ι → FourVector) (q ε : FourVector) : ℝ :=
  ∑ n, η n * e n * (minkowski (p n) ε / minkowski (p n) q)

/-- The shift `ε → ε + κq` changes the factor by `κ ∑ η e`. -/
theorem softPhotonFactor_add (hq : ∀ n, minkowski (p n) q ≠ 0) (ε : FourVector) (c : ℝ) :
    softPhotonFactor η e p q (ε + c • q) = softPhotonFactor η e p q ε + c * ∑ n, η n * e n := by
  rw [softPhotonFactor, softPhotonFactor, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_add, map_smul, smul_eq_mul, add_div, mul_div_assoc, div_self (hq n)]
  ring

/-- **Conservation of charge**: the soft factor is gauge invariant exactly if `∑ η_n e_n = 0`. -/
theorem softPhotonFactor_gauge_iff (hq : ∀ n, minkowski (p n) q ≠ 0) :
    (∀ (ε : FourVector) (c : ℝ),
      softPhotonFactor η e p q (ε + c • q) = softPhotonFactor η e p q ε) ↔ ∑ n, η n * e n = 0 := by
  simp only [softPhotonFactor_add hq]
  refine ⟨fun h => ?_, fun h ε c => by rw [h, mul_zero, add_zero]⟩
  simpa using h 0 1

/-! ### Gravitons -/

/-- The change of the polarization `q_μ ξ_ν + ξ_μ q_ν`, as a bilinear form. -/
noncomputable def gaugeShift (q ξ : FourVector) : LinearMap.BilinForm ℝ FourVector :=
  (minkowski q).smulRight (minkowski ξ) + (minkowski ξ).smulRight (minkowski q)

/-- **The soft factor of a graviton**, `∑ η_n κ_n ε(p_n, p_n)/(p_n·q)`. -/
noncomputable def softGravitonFactor (η κ : ι → ℝ) (p : ι → FourVector) (q : FourVector)
    (ε : LinearMap.BilinForm ℝ FourVector) : ℝ :=
  ∑ n, η n * κ n * (ε (p n) (p n) / minkowski (p n) q)

/-- The shift changes the factor by `2 (∑ η κ p)·ξ`. -/
theorem softGravitonFactor_add (hq : ∀ n, minkowski (p n) q ≠ 0)
    (ε : LinearMap.BilinForm ℝ FourVector)
    (ξ : FourVector) :
    softGravitonFactor η κ p q (ε + gaugeShift q ξ)
      = softGravitonFactor η κ p q ε + 2 * minkowski (∑ n, (η n * κ n) • p n) ξ := by
  rw [softGravitonFactor, softGravitonFactor, map_sum, LinearMap.sum_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : gaugeShift q ξ (p n) (p n) = 2 * minkowski (p n) ξ * minkowski (p n) q := by
    simp only [gaugeShift, LinearMap.add_apply, smulRight_apply, LinearMap.smul_apply,
      smul_eq_mul, minkowski_comm q, minkowski_comm ξ]
    ring
  rw [LinearMap.add_apply, LinearMap.add_apply, h, add_div, mul_div_cancel_right₀ _ (hq n),
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- **Gauge invariance of the graviton factor** holds exactly if `∑ η_n κ_n p_n = 0`. -/
theorem softGravitonFactor_gauge_iff (hq : ∀ n, minkowski (p n) q ≠ 0) :
    (∀ ε : LinearMap.BilinForm ℝ FourVector, ε.IsSymm → ∀ ξ : FourVector,
      softGravitonFactor η κ p q (ε + gaugeShift q ξ) = softGravitonFactor η κ p q ε)
      ↔ ∑ n, (η n * κ n) • p n = 0 := by
  simp only [softGravitonFactor_add hq]
  refine ⟨fun h => ?_, fun h ε _ ξ => by rw [h, map_zero, LinearMap.zero_apply, mul_zero,
    add_zero]⟩
  refine eq_of_minkowski_eq fun ξ => ?_
  have h0 := h 0 ⟨fun _ _ => rfl⟩ ξ
  rw [map_zero, LinearMap.zero_apply]
  linarith

/-- **The principle of equivalence**: in a scattering `p₀ + p₁ → p₂ + p₃` with linearly
independent `p₀, p₁, p₂`, gauge invariance `∑ η_n κ_n p_n = 0` forces all couplings to be
equal. -/
theorem couplings_eq_of_conservation {κ : Fin 4 → ℝ} {p : Fin 4 → FourVector}
    (hmom : p 0 + p 1 = p 2 + p 3) (hind : LinearIndependent ℝ ![p 0, p 1, p 2])
    (h : ∑ n, ((![-1, -1, 1, 1] : Fin 4 → ℝ) n * κ n) • p n = 0) (n : Fin 4) : κ n = κ 0 := by
  have h3 : p 3 = p 0 + p 1 - p 2 := by rw [hmom, add_sub_cancel_left]
  have hz : ∑ i, (![κ 3 - κ 0, κ 3 - κ 1, κ 2 - κ 3] : Fin 3 → ℝ) i • ![p 0, p 1, p 2] i = 0 := by
    rw [Fin.sum_univ_four] at h
    simp only [Matrix.cons_val, h3] at h
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val]
    rw [← h]
    module
  have hc := Fintype.linearIndependent_iff.1 hind _ hz
  have h0 := sub_eq_zero.1 (hc 0)
  have h1 := sub_eq_zero.1 (hc 1)
  have h2 := sub_eq_zero.1 (hc 2)
  fin_cases n
  · rfl
  · exact h1.symm.trans h0
  · exact h2.trans h0
  · exact h0

/-- Universal coupling satisfies the condition, by conservation of momentum. -/
theorem sum_universal_coupling (κ₀ : ℝ) (h : ∑ n, η n • p n = 0) :
    ∑ n, (η n * κ₀) • p n = 0 := by
  have e : ∀ n, (η n * κ₀) • p n = κ₀ • (η n • p n) := fun n => by rw [mul_comm, mul_smul]
  rw [Finset.sum_congr rfl fun n _ => e n, ← Finset.smul_sum, h, smul_zero]

/-! ### The centre of momentum frame -/

/-- The four-momentum with the energy `E` and the momentum `k` in the direction `v`. -/
noncomputable def centreOfMassMomentum (E k : ℝ) (v : Fin 3 → ℝ) : FourVector :=
  ![E, k * v 0, k * v 1, k * v 2]

/-- **In the centre of momentum frame the momenta `p₀, p₁, p₂` are linearly independent** for a
scattering angle `θ` with `sin θ ≠ 0`, nonzero momenta and a nonzero total energy. -/
theorem linearIndependent_centreOfMass {E₁ E₂ E₃ k k' θ : ℝ} (hk : k ≠ 0) (hk' : k' ≠ 0)
    (hE : E₁ + E₂ ≠ 0) (hθ : Real.sin θ ≠ 0) :
    LinearIndependent ℝ ![centreOfMassMomentum E₁ k ![0, 0, 1],
      centreOfMassMomentum E₂ (-k) ![0, 0, 1],
      centreOfMassMomentum E₃ k' ![Real.sin θ, 0, Real.cos θ]] := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h3 := congrFun hc 3
  simp only [Fin.sum_univ_three, centreOfMassMomentum, Matrix.cons_val, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_zero, zero_add, Pi.zero_apply, mul_one] at h0 h1 h3
  have c2 : c 2 = 0 := by
    simpa [hk', hθ] using h1
  have c01 : c 0 = c 1 := by
    rw [c2, zero_mul, add_zero] at h3
    have h : (c 0 - c 1) * k = 0 := by linear_combination h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right hk)
  have c0 : c 0 = 0 := by
    rw [c2, zero_mul, add_zero, ← c01, ← mul_add] at h0
    exact (mul_eq_zero.1 h0).resolve_right hE
  intro i
  fin_cases i
  · exact c0
  · exact c01.symm.trans c0
  · exact c2

end PhysicsMath.ParticlePhysics.SoftTheorems
