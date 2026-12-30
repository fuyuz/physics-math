module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import PhysicsMath.Mathematics.SigmaDot

/-!
# Angular correlations in beta decay

The nucleons are at rest, so the hadronic current has the components `g_V χ_f† χ_i` (time) and
`g_A χ_f† σ χ_i` (space) between two-component spinors. The leptons couple as `V - A`, that is,
through their left-handed two-component spinors `u` (electron) and `v` (antineutrino), with the
current `(u†v, -u†σv)`. The amplitude is the product of the two currents,
`g_V (u†v)(χ_f†χ_i) + g_A (u†σv)·(χ_f†σχ_i)`.

The left-handed part of a spinor of energy `E` and momentum `p` is `√(E - σ·p) ξ`, so the sum over
the spin states of the electron is `u u† = E (1 - σ·v_e)` with its velocity `v_e`, and likewise
for the antineutrino. With the initial nucleon polarized, `χ_i χ_i† = (1 + σ·J)/2`, `|J| ≤ 1`, the
sum of `|amplitude|²` over all spins is

`2 E_e E_ν (g_V² + 3g_A²) (1 + a v_e·v_ν + A J·v_e + B J·v_ν)`

with `a = (g_V² - g_A²)/(g_V² + 3g_A²)`, `A = -2(g_A² + g_V g_A)/(g_V² + 3g_A²)` and
`B = 2(g_A² - g_V g_A)/(g_V² + 3g_A²)` (Lee and Yang; Jackson, Treiman and Wyld). In this
convention of sign the neutron has `g_A/g_V ≈ -1.27`.

## Physical assumptions
- **Input that describes a model**: the current-current interaction with the leptons coupling as
  `V - A` and the hadronic current of a nucleon at rest with the real constants `g_V`, `g_A`.
- The rate of a transition is proportional to the sum of `|amplitude|²` over the final spins and
  the average over the initial ones.

## Main definitions
- `betaAmplitude`, `betaSpinSum`, `leftSpinor`, `polarizedSpinor`
- `correlationA`, `correlationAsymmetryA`, `correlationAsymmetryB`

## Main results
- `leftSpinor_mul_conjTranspose`, `polarizedSpinor_mul_conjTranspose`: the spin states exist
- `betaSpinSum_eq`: the angular correlations
- `correlationA_fermi`, `correlationA_gamowTeller`: `a = 1` and `a = -1/3`
- `neutron_correlations`: the coefficients of the neutron

## Not covered
The recoil of the nucleus, the Coulomb field of the nucleus, weak magnetism and the other induced
terms, complex couplings (the correlation `J·(v_e × v_ν)` that violates time reversal).

## References
- T. D. Lee, C. N. Yang, *Question of Parity Conservation in Weak Interactions*, Phys. Rev.
  **104**, 254 (1956), doi 10.1103/PhysRev.104.254
- J. D. Jackson, S. B. Treiman, H. W. Wyld, *Possible Tests of Time Reversal Invariance in Beta
  Decay*, Phys. Rev. **106**, 517 (1957), doi 10.1103/PhysRev.106.517
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics
open scoped Matrix ComplexConjugate

namespace PhysicsMath.NuclearPhysics

variable (gV gA : ℝ)

/-- The **amplitude** of beta decay for a nucleon at rest: the product of the leptonic `V - A`
current of the left-handed spinors `u`, `v` and the hadronic current between the spinors `χf` and
`χi` of the nucleon. -/
noncomputable def betaAmplitude (u v χf χi : Fin 2 → ℂ) : ℂ :=
  gV * (star u ⬝ᵥ v) * (star χf ⬝ᵥ χi)
    + gA * ∑ k, (star u ⬝ᵥ (pauliSigma k *ᵥ v)) * (star χf ⬝ᵥ (pauliSigma k *ᵥ χi))

/-- The sum of `|amplitude|²` over the spin states: `u = Se e_s`, `v = Sν e_t`, `χi = Si e_r` and
the final nucleon `χf = e_f`. -/
noncomputable def betaSpinSum (Se Sν Si : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ s, ∑ t, ∑ f, ∑ r, normSq (betaAmplitude gV gA (fun i => Se i s) (fun i => Sν i t)
    (Pi.single f 1) (fun i => Si i r))

/-- The left-handed spinor matrix `√(E - σ·p) = (E + m - σ·p)/√(2(E + m))` of a fermion of mass
`m`. -/
noncomputable def leftSpinor (E m : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((√(2 * (E + m)))⁻¹ : ℝ) : ℂ) • (((E + m : ℝ) : ℂ) • 1 - sigmaDot p)

/-- The spinor matrix of a nucleon with the polarization `J`, `|J| ≤ 1`. -/
noncomputable def polarizedSpinor (J : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let a := (1 + √(1 - radiusSq J))⁻¹
  (((√(2 * (1 + a ^ 2 * radiusSq J)))⁻¹ : ℝ) : ℂ) • (1 + (a : ℂ) • sigmaDot J)

/-- **The sum over the spin states of a fermion**: `u u† = E - σ·p`. -/
theorem leftSpinor_mul_conjTranspose {E m : ℝ} {p : Fin 3 → ℝ} (h : E ^ 2 = radiusSq p + m ^ 2)
    (hm : 0 < E + m) :
    leftSpinor E m p * (leftSpinor E m p)ᴴ = (E : ℂ) • 1 - sigmaDot p := by
  set c : ℝ := (√(2 * (E + m)))⁻¹ with hc
  have hc2 : (c : ℂ) * c * (2 * (E + m : ℝ)) = 1 := by
    have h1 : c * c * (2 * (E + m)) = 1 := by
      rw [hc, ← mul_inv, Real.mul_self_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
    exact_mod_cast h1
  have hsq : (((E + m : ℝ) : ℂ) • 1 - sigmaDot p) * (((E + m : ℝ) : ℂ) • 1 - sigmaDot p)
      = (2 * (E + m : ℝ) : ℂ) • ((E : ℂ) • 1 - sigmaDot p) := by
    have h1 : (radiusSq p : ℂ) = (E : ℂ) ^ 2 - (m : ℂ) ^ 2 := by
      rw [show radiusSq p = E ^ 2 - m ^ 2 by rw [h]; ring]
      push_cast
      ring
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, sigmaDot_mul_self, h1]
    push_cast
    module
  have hct : (leftSpinor E m p)ᴴ = leftSpinor E m p := by
    rw [leftSpinor, conjTranspose_smul, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      conjTranspose_sigmaDot]
    simp only [Complex.star_def, Complex.conj_ofReal]
  rw [hct, leftSpinor, ← hc, Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, smul_smul, hc2,
    one_smul]

/-- **The density matrix of a polarized nucleon** is `(1 + σ·J)/2`. -/
theorem polarizedSpinor_mul_conjTranspose {J : Fin 3 → ℝ} (hJ : radiusSq J ≤ 1) :
    polarizedSpinor J * (polarizedSpinor J)ᴴ = (2 : ℂ)⁻¹ • (1 + sigmaDot J) := by
  set q := radiusSq J with hq
  have hq0 : 0 ≤ q := radiusSq_nonneg J
  set w := √(1 - q) with hw
  have hw2 : w ^ 2 = 1 - q := Real.sq_sqrt (by linarith)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  set a := (1 + w)⁻¹ with ha
  have ha2 : 2 * a = 1 + a ^ 2 * q := by
    have h1 : (1 + w) ≠ 0 := by positivity
    have h2 : q = 1 - w ^ 2 := by linarith
    rw [ha, h2]
    field_simp
    ring
  set c := (√(2 * (1 + a ^ 2 * q)))⁻¹ with hc
  have hpos : (0 : ℝ) < 1 + a ^ 2 * q := by positivity
  have hc2 : c * c * (1 + a ^ 2 * q) = 2⁻¹ := by
    rw [hc, ← mul_inv, Real.mul_self_sqrt (by positivity), mul_inv, mul_assoc,
      inv_mul_cancel₀ hpos.ne', mul_one]
  have hsq : (1 + (a : ℂ) • sigmaDot J) * (1 + (a : ℂ) • sigmaDot J)
      = ((1 + a ^ 2 * q : ℝ) : ℂ) • (1 + sigmaDot J) := by
    have e : (1 + (a : ℂ) • sigmaDot J) * (1 + (a : ℂ) • sigmaDot J)
        = ((1 + a ^ 2 * q : ℝ) : ℂ) • 1 + ((2 * a : ℝ) : ℂ) • sigmaDot J := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, sigmaDot_mul_self, ← hq]
      push_cast
      module
    rw [e, ha2, smul_add]
  have hct : (polarizedSpinor J)ᴴ = polarizedSpinor J := by
    simp only [polarizedSpinor, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
      conjTranspose_sigmaDot, Complex.star_def, Complex.conj_ofReal]
  have hdef : polarizedSpinor J = (c : ℂ) • (1 + (a : ℂ) • sigmaDot J) := by
    simp only [polarizedSpinor, ← hq, ← hw, ← ha, hc]
  rw [hct, hdef, Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hc2]
  norm_num

/-- The vertices of the amplitude: `1` and the three Pauli matrices. -/
private noncomputable def vertex : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, pauliSigma 0, pauliSigma 1, pauliSigma 2]

private noncomputable def coupling : Fin 4 → ℝ := ![gV, gA, gA, gA]

private theorem conjTranspose_vertex (a : Fin 4) : (vertex a)ᴴ = vertex a := by
  fin_cases a <;> simp [vertex]

private theorem dotProduct_vertex (M S T : Matrix (Fin 2) (Fin 2) ℂ) (s t : Fin 2) :
    star (fun i => S i s) ⬝ᵥ (M *ᵥ fun i => T i t) = (Sᴴ * M * T) s t := by
  simp only [dotProduct, mulVec, Matrix.mul_apply, conjTranspose_apply, Pi.star_apply,
    Fin.sum_univ_two]
  ring

private theorem betaAmplitude_eq (Se Sν Si : Matrix (Fin 2) (Fin 2) ℂ) (s t f r : Fin 2) :
    betaAmplitude gV gA (fun i => Se i s) (fun i => Sν i t) (Pi.single f 1) (fun i => Si i r)
      = ∑ a, (coupling gV gA a : ℂ) * (Seᴴ * vertex a * Sν) s t * (vertex a * Si) f r := by
  have h : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      star (Pi.single f 1) ⬝ᵥ (M *ᵥ fun i => Si i r) = (M * Si) f r := by
    intro M
    fin_cases f <;> simp [dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 := dotProduct_vertex 1 Se Sν s t
  have h2 := h 1
  rw [one_mulVec] at h1 h2
  rw [Matrix.one_mul] at h2
  simp only [betaAmplitude, dotProduct_vertex, h, h1, h2, Fin.sum_univ_four, coupling, vertex,
    Fin.sum_univ_three, Matrix.mul_one, Matrix.one_mul, cons_val]
  ring

/-- A sum over two pairs of indices of a product of two sums factorizes into traces. -/
private theorem sum_mul_conj_eq (c : Fin 4 → ℝ) (X Y : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ s, ∑ t, ∑ f, ∑ r, (∑ a, (c a : ℂ) * X a s t * Y a f r)
        * conj (∑ b, (c b : ℂ) * X b s t * Y b f r)
      = ∑ a, ∑ b, (c a : ℂ) * c b * (X a * (X b)ᴴ).trace * (Y a * (Y b)ᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Fin.sum_univ_four, Fin.sum_univ_two, map_add, map_mul, Complex.conj_ofReal,
    Complex.star_def]
  ring

/-- The spin sum as a product of the traces of the leptons and of the nucleons. -/
private theorem betaSpinSum_eq_trace (Se Sν Si : Matrix (Fin 2) (Fin 2) ℂ) :
    (betaSpinSum gV gA Se Sν Si : ℂ)
      = ∑ a, ∑ b, (coupling gV gA a : ℂ) * coupling gV gA b
        * (vertex a * (Sν * Sνᴴ) * vertex b * (Se * Seᴴ)).trace
        * (vertex a * (Si * Siᴴ) * vertex b).trace := by
  have h : (betaSpinSum gV gA Se Sν Si : ℂ)
      = ∑ a, ∑ b, (coupling gV gA a : ℂ) * coupling gV gA b
        * ((Seᴴ * vertex a * Sν) * (Seᴴ * vertex b * Sν)ᴴ).trace
        * ((vertex a * Si) * (vertex b * Si)ᴴ).trace := by
    rw [← sum_mul_conj_eq]
    simp only [betaSpinSum, ofReal_sum, ← Complex.mul_conj, betaAmplitude_eq]
  rw [h]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e1 : ((Seᴴ * vertex a * Sν) * (Seᴴ * vertex b * Sν)ᴴ).trace
      = (vertex a * (Sν * Sνᴴ) * vertex b * (Se * Seᴴ)).trace := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_vertex,
      Matrix.mul_assoc]
    rw [trace_mul_comm Seᴴ]
    simp only [Matrix.mul_assoc]
  have e2 : (vertex a * Si) * (vertex b * Si)ᴴ = vertex a * (Si * Siᴴ) * vertex b := by
    simp only [conjTranspose_mul, conjTranspose_vertex, Matrix.mul_assoc]
  rw [e1, e2]

/-- The double sum of traces for the three density matrices. -/
private theorem sum_traces (e n : ℝ) (ve vν J : Fin 3 → ℝ) :
    ∑ a, ∑ b, (coupling gV gA a : ℂ) * coupling gV gA b
        * (vertex a * ((n : ℂ) • (1 - sigmaDot vν)) * vertex b
          * ((e : ℂ) • (1 - sigmaDot ve))).trace
        * (vertex a * ((2 : ℂ)⁻¹ • (1 + sigmaDot J)) * vertex b).trace
      = ((2 * e * n * (gV ^ 2 + 3 * gA ^ 2 + (gV ^ 2 - gA ^ 2) * (ve ⬝ᵥ vν)
          - 2 * (gA ^ 2 + gV * gA) * (J ⬝ᵥ ve) + 2 * (gA ^ 2 - gV * gA) * (J ⬝ᵥ vν)) : ℝ)
            : ℂ) := by
  simp only [Fin.sum_univ_four, coupling, vertex, cons_val, sigmaDot, Fin.sum_univ_three,
    pauliSigma, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, empty_val', Fin.reduceEq,
    ite_true, ite_false, dotProduct]
  have h6 : (I : ℂ) ^ 6 = -1 := by
    rw [pow_succ, pow_succ, I_pow_four, one_mul, I_mul_I]
  push_cast
  ring_nf
  simp only [I_sq, I_pow_four, h6]
  ring

/-- **The angular correlations of beta decay** (Lee and Yang; Jackson, Treiman and Wyld). `ve`
and `vν` are the velocities of electron and antineutrino, `J` the polarization of the decaying
nucleon. -/
theorem betaSpinSum_eq {Se Sν Si : Matrix (Fin 2) (Fin 2) ℂ} {Ee Eν : ℝ} {ve vν J : Fin 3 → ℝ}
    (he : Se * Seᴴ = (Ee : ℂ) • (1 - sigmaDot ve))
    (hν : Sν * Sνᴴ = (Eν : ℂ) • (1 - sigmaDot vν))
    (hi : Si * Siᴴ = (2 : ℂ)⁻¹ • (1 + sigmaDot J)) :
    betaSpinSum gV gA Se Sν Si
      = 2 * Ee * Eν * (gV ^ 2 + 3 * gA ^ 2 + (gV ^ 2 - gA ^ 2) * (ve ⬝ᵥ vν)
        - 2 * (gA ^ 2 + gV * gA) * (J ⬝ᵥ ve) + 2 * (gA ^ 2 - gV * gA) * (J ⬝ᵥ vν)) := by
  refine Complex.ofReal_injective ?_
  rw [betaSpinSum_eq_trace, he, hν, hi, sum_traces]

/-- The electron–antineutrino correlation `a`. -/
noncomputable def correlationA : ℝ := (gV ^ 2 - gA ^ 2) / (gV ^ 2 + 3 * gA ^ 2)

/-- The asymmetry `A` of the electrons with respect to the spin of the nucleus. -/
noncomputable def correlationAsymmetryA : ℝ :=
  -(2 * (gA ^ 2 + gV * gA)) / (gV ^ 2 + 3 * gA ^ 2)

/-- The asymmetry `B` of the antineutrinos with respect to the spin of the nucleus. -/
noncomputable def correlationAsymmetryB : ℝ :=
  2 * (gA ^ 2 - gV * gA) / (gV ^ 2 + 3 * gA ^ 2)

/-- The rate `1 + a v_e·v_ν + A J·v_e + B J·v_ν`, the form of Jackson, Treiman and Wyld. -/
theorem betaSpinSum_eq_correlations {Se Sν Si : Matrix (Fin 2) (Fin 2) ℂ} {Ee Eν : ℝ}
    {ve vν J : Fin 3 → ℝ} (h : gV ^ 2 + 3 * gA ^ 2 ≠ 0)
    (he : Se * Seᴴ = (Ee : ℂ) • (1 - sigmaDot ve))
    (hν : Sν * Sνᴴ = (Eν : ℂ) • (1 - sigmaDot vν))
    (hi : Si * Siᴴ = (2 : ℂ)⁻¹ • (1 + sigmaDot J)) :
    betaSpinSum gV gA Se Sν Si
      = 2 * Ee * Eν * (gV ^ 2 + 3 * gA ^ 2) * (1 + correlationA gV gA * (ve ⬝ᵥ vν)
        + correlationAsymmetryA gV gA * (J ⬝ᵥ ve)
        + correlationAsymmetryB gV gA * (J ⬝ᵥ vν)) := by
  rw [betaSpinSum_eq gV gA he hν hi, correlationA, correlationAsymmetryA, correlationAsymmetryB]
  field_simp
  ring

/-- A pure **Fermi** transition has `a = 1`. -/
theorem correlationA_fermi (h : gV ≠ 0) : correlationA gV 0 = 1 := by
  rw [correlationA]
  field_simp
  ring

/-- A pure **Gamow–Teller** transition has `a = -1/3`. -/
theorem correlationA_gamowTeller (h : gA ≠ 0) : correlationA 0 gA = -(1 / 3) := by
  rw [correlationA]
  field_simp
  ring

/-- **The neutron**, `g_A/g_V = -1.27`: `A ≈ -0.117` and `B ≈ 0.99`. -/
theorem neutron_correlations :
    correlationAsymmetryA 1 (-1.27) ∈ Set.Ioo (-0.118 : ℝ) (-0.117) ∧
      correlationAsymmetryB 1 (-1.27) ∈ Set.Ioo (0.987 : ℝ) 0.988 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    norm_num [correlationAsymmetryA, correlationAsymmetryB]

/-- **The rate of a decay of physical leptons**: an electron of mass `me` and momentum `pe` and a
massless antineutrino of momentum `pν`, with the velocities `pe/Ee` and `pν/Eν`. -/
theorem betaSpinSum_leftSpinor {Ee me Eν : ℝ} {pe pν J : Fin 3 → ℝ} (hme : 0 ≤ me) (hEe : 0 < Ee)
    (he : Ee ^ 2 = radiusSq pe + me ^ 2) (hEν : 0 < Eν) (hν : Eν ^ 2 = radiusSq pν)
    (hJ : radiusSq J ≤ 1) :
    betaSpinSum gV gA (leftSpinor Ee me pe) (leftSpinor Eν 0 pν) (polarizedSpinor J)
      = 2 * Ee * Eν * (gV ^ 2 + 3 * gA ^ 2
        + (gV ^ 2 - gA ^ 2) * ((Ee⁻¹ • pe) ⬝ᵥ (Eν⁻¹ • pν))
        - 2 * (gA ^ 2 + gV * gA) * (J ⬝ᵥ (Ee⁻¹ • pe))
        + 2 * (gA ^ 2 - gV * gA) * (J ⬝ᵥ (Eν⁻¹ • pν))) := by
  have key : ∀ (E m : ℝ) (p : Fin 3 → ℝ), 0 < E → 0 ≤ m → E ^ 2 = radiusSq p + m ^ 2 →
      leftSpinor E m p * (leftSpinor E m p)ᴴ = (E : ℂ) • (1 - sigmaDot (E⁻¹ • p)) := by
    intro E m p hE hm h
    rw [leftSpinor_mul_conjTranspose h (by linarith), smul_sub, sigmaDot_smul, smul_smul,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hE.ne', Complex.ofReal_one, one_smul]
  exact betaSpinSum_eq gV gA (key Ee me pe hEe hme he)
    (key Eν 0 pν hEν le_rfl (by rw [hν]; ring)) (polarizedSpinor_mul_conjTranspose hJ)

end PhysicsMath.NuclearPhysics
