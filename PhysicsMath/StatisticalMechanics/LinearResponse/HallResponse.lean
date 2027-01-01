module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhysicsMath.CondensedMatter.ChernInsulators.HallConductance
public import PhysicsMath.StatisticalMechanics.LinearResponse.Kubo
public import PhysicsMath.StatisticalMechanics.LinearResponse.HallResponse.TimeLimits

/-!
# The Hall conductance from linear response

Non-interacting electrons of charge `-e` in a two-dimensional crystal with the Bloch Hamiltonian
`H(k)`, at zero temperature, with a gap at the Fermi energy. A uniform electric field `𝓔` in the
direction `b` is switched on adiabatically from time `0`, `𝓔(s) = 𝓔 e^{η(s - T)}`. It is described
by the vector potential `a(s) = -∫₀ˢ 𝓔(r) dr`, so that the Hamiltonian at the momentum `k` is
`H(k + (e/ħ) a(s))`. Each electron that fills a state `|n⟩` of `H(k)` at time `0` evolves by the
von Neumann equation, and the current at time `T` in the direction `c` is
`-(e/ħ) ∑ₙ Tr (ρₙ(T) ∂_c H(k + (e/ħ) a(T)))`.

`σ_cb` is the coefficient of `𝓔` in this current, so `j_c = σ_cb 𝓔_b`.

## The limits, in this order and for each momentum `k`
1. the derivative at `𝓔 = 0`, of the exact solution, at fixed `η` and `T`;
2. `T → ∞`: the field has been switched on in the infinite past;
3. `η → 0⁺`: adiabatic switching.

In the last limit there remains a term `(e²/(ħ²η)) M_cb(k)` that diverges, where
`M_cb = ∂_c ∂_b ∑ₙ Eₙ(k)` is symmetric: it is the current of a static shift of the momentum. It
drops out of the antisymmetric part `σ_cb - σ_bc`, and its integral over the Brillouin zone
vanishes, so that the limit of `σ_cb(k) - (e²/(ħ²η)) M_cb(k)` integrates to the conductivity.
The limit `η → 0⁺` is taken before the integral over `k`; that the two may be exchanged is **not
proved** here.

## The result and its sign
`∫ d²k/(2π)² σ_xy = -σ` and `∫ d²k/(2π)² σ_yx = +σ`, where `σ` is `hallConductivity` of
`CondensedMatter/ChernInsulators/HallConductance.lean`. The formula taken as the definition there
therefore is the conductivity `σ_yx` (current in `y`, field in `x`), or `-σ_xy`, with the convention
`j_c = σ_cb 𝓔_b`. The sign does not depend on the sign of the charge, which enters as its square.
The quantization is not affected.

## Physical assumptions
Non-interacting electrons, translation invariance, the von Neumann equation, coupling to the field
by `k ↦ k + (e/ħ) a`, and the filled states of `H(k)` as the initial state.

## Main definitions
- `current`: the current of the filled states at time `T`
- `conductivityAt`: its derivative in the field
- `adiabaticConductivity`: the limit `T → ∞`
- `staticResponse`: `M_cb`

## Main results
The first limits are in `HallResponse/FieldDerivative.lean` and `HallResponse/TimeLimits.lean`.
- `hasDerivAt_current`, `tendsto_conductivityAt`: the first two limits
- `tendsto_adiabaticConductivity_xy`, `tendsto_adiabaticConductivity_yx`: the third
- `tendsto_antisymm_adiabaticConductivity`: the antisymmetric part
- `integral_staticResponse`: the diverging term does not contribute
- `integral_hall_eq`: **the Hall conductance**

## Not covered
The thermodynamic limit (the integral over `k` is the definition of the current density), disorder,
interactions, finite temperature.

## Files
`HallResponse/FieldDerivative.lean` (the current and the first limit),
`HallResponse/TimeLimits.lean` (the second and third limits);
this file integrates over the Brillouin zone.

## References
- D. J. Thouless, M. Kohmoto, M. P. Nightingale, M. den Nijs, *Quantized Hall conductance in a
  two-dimensional periodic potential*, Phys. Rev. Lett. **49**, 405 (1982)
- D. Xiao, M.-C. Chang, Q. Niu, *Berry phase effects on electronic properties*, Rev. Mod. Phys.
  **82**, 1959 (2010), sections I and III
-/

@[expose] public section

open Matrix Filter intervalIntegral MeasureTheory Set InnerProductSpace
open scoped Topology InnerProductSpace ComplexConjugate Real Interval

namespace PhysicsMath.StatisticalMechanics.LinearResponse

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {H : ℝ × ℝ → Matrix n n ℂ} {μ : ℝ} (hH : IsGappedHamiltonian H μ)
variable (e ħ η T : ℝ) (k b c : ℝ × ℝ)

/-! ### The integral over the Brillouin zone -/

/-- The trace of `X Y` for an `X` that only connects `S` with its complement. -/
private theorem trace_mul_of_offDiagonal {S : Finset n} {X : Matrix n n ℂ} (Y : Matrix n n ℂ)
    (hX : ∀ a a', (a ∈ S ↔ a' ∈ S) → X a a' = 0) :
    (X * Y).trace = ∑ a ∈ S, ∑ a' ∈ Sᶜ, (X a a' * Y a' a + X a' a * Y a a') := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have h1 : ∀ a, ∑ a', X a a' * Y a' a
      = if a ∈ S then ∑ a' ∈ Sᶜ, X a a' * Y a' a else ∑ a' ∈ S, X a a' * Y a' a := by
    intro a
    split_ifs with ha
    · rw [← Finset.sum_add_sum_compl S, Finset.sum_eq_zero, zero_add]
      intro a' ha'
      rw [hX a a' (iff_of_true ha ha'), zero_mul]
    · rw [← Finset.sum_add_sum_compl S, add_eq_left]
      refine Finset.sum_eq_zero fun a' ha' => ?_
      rw [hX a a' (iff_of_false ha (Finset.mem_compl.1 ha')), zero_mul]
  simp only [h1]
  rw [← Finset.sum_add_sum_compl S]
  have h2 : ∑ a ∈ S, (if a ∈ S then ∑ a' ∈ Sᶜ, X a a' * Y a' a
        else ∑ a' ∈ S, X a a' * Y a' a) = ∑ a ∈ S, ∑ a' ∈ Sᶜ, X a a' * Y a' a :=
    Finset.sum_congr rfl fun a ha => ite_eq_left ha
  have h3 : ∑ a ∈ Sᶜ, (if a ∈ S then ∑ a' ∈ Sᶜ, X a a' * Y a' a
        else ∑ a' ∈ S, X a a' * Y a' a) = ∑ a ∈ S, ∑ a' ∈ Sᶜ, X a' a * Y a a' := by
    rw [Finset.sum_comm (s := S)]
    exact Finset.sum_congr rfl fun a ha => ite_eq_right (Finset.mem_compl.1 ha)
  rw [h2, h3]
  simp only [Finset.sum_add_distrib]

/-- Matrices in the eigenbasis of `H(q)`: products, and the projection on the filled states. -/
private theorem eigenbasis_conj (q : ℝ × ℝ) :
    (∀ A B : Matrix n n ℂ, (hH.eigenvectors q)ᴴ * (A * B) * hH.eigenvectors q
      = ((hH.eigenvectors q)ᴴ * A * hH.eigenvectors q)
        * ((hH.eigenvectors q)ᴴ * B * hH.eigenvectors q)) ∧
    (hH.eigenvectors q)ᴴ * hH.filledBand q * hH.eigenvectors q
      = diagonal (fun a => if a ∈ hH.filled q then 1 else 0) := by
  set U := hH.eigenvectors q with hU
  set S := hH.filled q with hS
  have h := hH.isEigenbasis q
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 h.unitary
  set χ : n → ℂ := fun a => if a ∈ S then 1 else 0 with hχ
  have hQ : Uᴴ * hH.filledBand q * U = diagonal χ := by
    have h1 : hH.filledBand q = U * diagonal χ * Uᴴ := h.proj
    have h2 : Uᴴ * U = 1 := h.unitary
    rw [h1]
    simp only [Matrix.mul_assoc, h2, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have hmul : ∀ A B : Matrix n n ℂ, Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U) := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hU', Matrix.one_mul]
  exact ⟨hmul, hQ⟩

/-- `⟨a|∂P|a'⟩` vanishes within the filled and within the empty states. -/
private theorem deriv_filledBand_apply_eq_zero (q : ℝ × ℝ) (a a' : n)
    (haa : a ∈ hH.filled q ↔ a' ∈ hH.filled q) :
    ((hH.eigenvectors q)ᴴ * matrixDeriv b hH.filledBand q * hH.eigenvectors q) a a' = 0 := by
  set U := hH.eigenvectors q with hU
  set S := hH.filled q with hS
  set χ : n → ℂ := fun a => if a ∈ S then 1 else 0 with hχ
  have hmul : ∀ A B : Matrix n n ℂ, Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U) :=
    (eigenbasis_conj hH q).1
  have hQ : Uᴴ * hH.filledBand q * U = diagonal χ := (eigenbasis_conj hH q).2
  have dP : ∀ i j, DifferentiableAt ℝ (fun x => hH.filledBand x i j) q :=
    fun i j => (hH.isBand.smooth q).differentiableAt two_ne_zero i j
  set X := Uᴴ * matrixDeriv b hH.filledBand q * U with hX
  have hP := hH.isBand
  have hidem : matrixDeriv b hH.filledBand q
      = matrixDeriv b hH.filledBand q * hH.filledBand q
        + hH.filledBand q * matrixDeriv b hH.filledBand q := by
    rw [← matrixDeriv_mul dP dP]
    exact congrArg (fun M => matrixDeriv b M q) (funext fun x => (hP.idem x).symm)
  have hXeq : ∀ a a', X a a' = X a a' * χ a' + χ a * X a a' := by
    intro a a'
    have h1 := congrArg (fun M => (Uᴴ * M * U) a a') hidem
    simp only [Matrix.mul_add, Matrix.add_mul, hmul, hQ, Matrix.add_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul] at h1
    exact h1
  have h1 := hXeq a a'
  by_cases ha : a ∈ S
  · have ha' := haa.1 ha
    simp only [hχ, ha, ha', ite_true, mul_one, one_mul] at h1
    exact left_eq_add.1 h1
  · have ha' : a' ∉ S := fun h => ha (haa.2 h)
    simpa only [hχ, ha, ha', ite_false, mul_zero, zero_mul, add_zero] using h1

/-- Between a filled state `a` and an empty state `a'` the derivative of the projection is given
by that of `H`: `⟨a|∂H|a'⟩ = (E_a - E_a') ⟨a|∂P|a'⟩`, and likewise with the states exchanged. -/
private theorem deriv_hamiltonian_apply (q : ℝ × ℝ) {a a' : n} (ha : a ∈ hH.filled q)
    (ha' : a' ∉ hH.filled q) :
    ((hH.eigenvectors q)ᴴ * matrixDeriv b H q * hH.eigenvectors q) a a'
        = ((bandEnergy hH q a : ℂ) - bandEnergy hH q a')
          * ((hH.eigenvectors q)ᴴ * matrixDeriv b hH.filledBand q * hH.eigenvectors q) a a' ∧
      ((hH.eigenvectors q)ᴴ * matrixDeriv b H q * hH.eigenvectors q) a' a
        = ((bandEnergy hH q a : ℂ) - bandEnergy hH q a')
          * ((hH.eigenvectors q)ᴴ * matrixDeriv b hH.filledBand q * hH.eigenvectors q) a' a := by
  set U := hH.eigenvectors q with hU
  set S := hH.filled q with hS
  set χ : n → ℂ := fun a => if a ∈ S then 1 else 0 with hχ
  have hmul : ∀ A B : Matrix n n ℂ, Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U) :=
    (eigenbasis_conj hH q).1
  have hQ : Uᴴ * hH.filledBand q * U = diagonal χ := (eigenbasis_conj hH q).2
  have dP : ∀ i j, DifferentiableAt ℝ (fun x => hH.filledBand x i j) q :=
    fun i j => (hH.isBand.smooth q).differentiableAt two_ne_zero i j
  set X := Uᴴ * matrixDeriv b hH.filledBand q * U with hX
  have h := hH.isEigenbasis q
  have dH : ∀ i j, DifferentiableAt ℝ (fun x => H x i j) q :=
    fun i j => (hH.smooth q).differentiableAt two_ne_zero i j
  have hDH : Uᴴ * H q * U = diagonal fun a => (bandEnergy hH q a : ℂ) := by
    rw [Matrix.mul_assoc, h.eigen, ← Matrix.mul_assoc, h.unitary, Matrix.one_mul]
    rfl
  have hcom : matrixDeriv b H q * hH.filledBand q + H q * matrixDeriv b hH.filledBand q
      = matrixDeriv b hH.filledBand q * H q + hH.filledBand q * matrixDeriv b H q := by
    rw [← matrixDeriv_mul dH dP, ← matrixDeriv_mul dP dH]
    exact congrArg (fun M => matrixDeriv b M q) (funext fun x => hH.commute_filledBand x)
  have hrel : ∀ a a', (Uᴴ * matrixDeriv b H q * U) a a' * χ a'
        + (bandEnergy hH q a : ℂ) * X a a'
      = X a a' * (bandEnergy hH q a' : ℂ) + χ a * (Uᴴ * matrixDeriv b H q * U) a a' := by
    intro a a'
    have := congrArg (fun M => (Uᴴ * M * U) a a') hcom
    simp only [Matrix.mul_add, Matrix.add_mul, hmul, hQ, hDH, Matrix.add_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    exact this
  have χa : χ a = 1 := by simp [hχ, ha]
  have χa' : χ a' = 0 := by simp [hχ, ha']
  constructor
  · have h1 := hrel a a'
    rw [χa, χa', mul_zero, zero_add, one_mul] at h1
    linear_combination -h1
  · have h1 := hrel a' a
    rw [χa, χa', mul_one, zero_mul, add_zero] at h1
    linear_combination h1

/-- `M_cb = ∂_b tr (P ∂_c H)`, where `P` is the projection on the filled states. -/
theorem staticResponse_eq_fderiv (q : ℝ × ℝ) :
    (staticResponse hH q b c : ℂ)
      = fderiv ℝ (fun x => (hH.filledBand x * matrixDeriv c H x).trace) q b := by
  have hP := hH.isBand
  have hsm : ∀ x, SmoothMatrixAt 1 (matrixDeriv c H) x := fun x =>
    SmoothMatrixAt.matrixDeriv (N := 1)
      (by rw [one_add_one_eq_two]; exact hH.smooth x)
  have dP : ∀ i j, DifferentiableAt ℝ (fun x => hH.filledBand x i j) q :=
    fun i j => (hP.smooth q).differentiableAt two_ne_zero i j
  have dH : ∀ i j, DifferentiableAt ℝ (fun x => H x i j) q :=
    fun i j => (hH.smooth q).differentiableAt two_ne_zero i j
  have dD : ∀ i j, DifferentiableAt ℝ (fun x => matrixDeriv c H x i j) q :=
    fun i j => (hsm q).differentiableAt one_ne_zero i j
  have dPD : ∀ i j, DifferentiableAt ℝ (fun x => (hH.filledBand x * matrixDeriv c H x) i j) q := by
    intro i j
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun l _ => (dP i l).mul (dD l j)
  rw [fderiv_trace dPD, matrixDeriv_mul dP dD, Matrix.trace_add]
  set U := hH.eigenvectors q with hU
  set S := hH.filled q with hS
  have h := hH.isEigenbasis q
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 h.unitary
  set χ : n → ℂ := fun a => if a ∈ S then 1 else 0 with hχ
  have hmul : ∀ A B : Matrix n n ℂ, Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U) :=
    (eigenbasis_conj hH q).1
  have hQ : Uᴴ * hH.filledBand q * U = diagonal χ := (eigenbasis_conj hH q).2
  have htrace : ∀ A : Matrix n n ℂ, A.trace = (Uᴴ * A * U).trace := fun A => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  set X := Uᴴ * matrixDeriv b hH.filledBand q * U with hX
  set Y := Uᴴ * matrixDeriv c H q * U with hY
  -- the trace of `∂P ∂H`
  have hfirst : (matrixDeriv b hH.filledBand q * matrixDeriv c H q).trace
      = ∑ a ∈ S, ∑ a' ∈ Sᶜ, (X a a' * Y a' a + X a' a * Y a a') := by
    rw [htrace, hmul, ← hX, ← hY]
    exact trace_mul_of_offDiagonal Y (deriv_filledBand_apply_eq_zero hH b q)
  have hsecond : (hH.filledBand q * matrixDeriv b (matrixDeriv c H) q).trace
      = ∑ a ∈ S, bandElem hH q (matrixDeriv b (matrixDeriv c H) q) a a := by
    rw [htrace, hmul, hQ]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, hχ, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rfl
  have hHerm : ∀ d : ℝ × ℝ, (matrixDeriv d H q).IsHermitian := fun d =>
    isHermitian_matrixDeriv hH.isHermitian _ _ dH
  have hconj : ∀ d a a', conj (bandElem hH q (matrixDeriv d H q) a a')
      = bandElem hH q (matrixDeriv d H q) a' a := fun d a a' =>
    (Matrix.isHermitian_conjTranspose_mul_mul (hH.eigenvectors q) (hHerm d)).apply a' a
  have hsym : (matrixDeriv b (matrixDeriv c H) q).IsHermitian := by
    refine isHermitian_matrixDeriv (M := matrixDeriv c H) (fun x => ?_) _ _ dD
    exact isHermitian_matrixDeriv hH.isHermitian _ _
      fun i j => (hH.smooth x).differentiableAt two_ne_zero i j
  have hdiagre : ∀ a, ((bandElem hH q (matrixDeriv b (matrixDeriv c H) q) a a).re : ℂ)
      = bandElem hH q (matrixDeriv b (matrixDeriv c H) q) a a := fun a =>
    Complex.conj_eq_iff_re.1
      ((Matrix.isHermitian_conjTranspose_mul_mul (hH.eigenvectors q) hsym).apply a a)
  have hpair : ∀ a ∈ S, ∀ a' ∈ Sᶜ, X a a' * Y a' a + X a' a * Y a a'
      = ((-(2 * ((bandProduct hH q b c a a').re
        / (bandEnergy hH q a' - bandEnergy hH q a))) : ℝ) : ℂ) := by
    intro a ha a' ha'
    have h1 := deriv_hamiltonian_apply hH b q ha (Finset.mem_compl.1 ha')
    have hd : (bandEnergy hH q a : ℂ) - bandEnergy hH q a' ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.2
        (sub_ne_zero.2 (h.gap a ha a' (Finset.mem_compl.1 ha')))
    have hd' : (bandEnergy hH q a' : ℂ) - bandEnergy hH q a ≠ 0 := by
      rw [← neg_sub]
      exact neg_ne_zero.2 hd
    have e1 : X a a' = (Uᴴ * matrixDeriv b H q * U) a a'
        / ((bandEnergy hH q a : ℂ) - bandEnergy hH q a') := by
      rw [eq_div_iff hd, mul_comm]
      exact h1.1.symm
    have e2 : X a' a = (Uᴴ * matrixDeriv b H q * U) a' a
        / ((bandEnergy hH q a : ℂ) - bandEnergy hH q a') := by
      rw [eq_div_iff hd, mul_comm]
      exact h1.2.symm
    have hα : (Uᴴ * matrixDeriv b H q * U) a a' * Y a' a = bandProduct hH q b c a a' := rfl
    have hα' : (Uᴴ * matrixDeriv b H q * U) a' a * Y a a'
        = conj (bandProduct hH q b c a a') := by
      rw [bandProduct, map_mul, hconj, hconj]
      rfl
    have hre : bandProduct hH q b c a a' + conj (bandProduct hH q b c a a')
        = ((2 * (bandProduct hH q b c a a').re : ℝ) : ℂ) := Complex.add_conj _
    rw [e1, e2, div_mul_eq_mul_div, div_mul_eq_mul_div, hα, hα', ← add_div, hre]
    push_cast
    field_simp
    ring
  rw [hfirst, hsecond, staticResponse, ← hS,
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a' ha' => hpair a ha a' ha']
  rw [Complex.ofReal_sub, Complex.ofReal_sum, sub_eq_add_neg, add_comm, Finset.mul_sum,
    Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  simp only [hdiagre]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a' _ => by rw [Complex.ofReal_neg]

/-- **The diverging term does not contribute**: the integral of the static response over the
Brillouin zone vanishes. -/
theorem integral_staticResponse (hb : b = (1, 0) ∨ b = (0, 1)) :
    ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, (staticResponse hH (x, y) b c : ℂ) = 0 := by
  set f := fun q => (hH.filledBand q * matrixDeriv c H q).trace with hf
  have hsm : ∀ q, ContDiffAt ℝ 1 f q := fun q => by
    refine SmoothMatrixAt.trace (SmoothMatrixAt.mul ?_ ?_)
    · exact (hH.isBand.smooth q).of_le one_le_two
    · refine SmoothMatrixAt.matrixDeriv (N := 1) ?_
      rw [one_add_one_eq_two]
      exact hH.smooth q
  have hfc : ContDiff ℝ 1 f := contDiff_iff_contDiffAt.2 hsm
  have hdc : Continuous fun q => fderiv ℝ f q b :=
    (hfc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hline : ∀ q d : ℝ × ℝ, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => f (q + s • d)) (fderiv ℝ f (q + t • d) d) t := fun q d t => by
    have hl : HasDerivAt (fun s : ℝ => q + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add q
    exact ((hsm _).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hl
  -- periodicity
  have hmd : ∀ (v : ℝ × ℝ), (∀ q, H (q + v) = H q) → ∀ q, f (q + v) = f q := by
    intro v hv q
    have h1 : matrixDeriv c H (q + v) = matrixDeriv c H q := by
      ext i j
      rw [matrixDeriv_apply, matrixDeriv_apply, ← fderiv_comp_add_right]
      simp only [hv]
    have h2 : hH.filledBand (q + v) = hH.filledBand q := hH.filledBand_eq_of_eq (hv q)
    simp only [hf, h1, h2]
  have hstat : ∀ q, (staticResponse hH q b c : ℂ) = fderiv ℝ f q b := fun q =>
    staticResponse_eq_fderiv hH b c q
  simp only [hstat]
  have hzero : ∀ (d q : ℝ × ℝ), (∀ q, H (q + (2 * π) • d) = H q) →
      ∫ t in (0 : ℝ)..2 * π, fderiv ℝ f (q + t • d) d = 0 := by
    intro d q hv
    have hcont : Continuous fun t : ℝ => fderiv ℝ f (q + t • d) d :=
      ((hfc.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hline q d t) (hcont.intervalIntegrable _ _),
      hmd _ hv, zero_smul, add_zero, sub_self]
  rcases hb with rfl | rfl
  · have hswap := intervalIntegral_intervalIntegral_swap
      (F := fun x y => fderiv ℝ f (x, y) (1, 0)) (a := 0) (b := 2 * π) (c := 0) (d := 2 * π)
      ((hdc.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
    have h0 : ∀ y : ℝ, ∫ x in (0 : ℝ)..2 * π, fderiv ℝ f (x, y) (1, 0) = 0 := fun y => by
      have h := hzero (1, 0) (0, y) fun q => by
        have e1 : (2 * π) • ((1, 0) : ℝ × ℝ) = (2 * π, 0) := by simp
        rw [e1]
        exact hH.periodic_fst q
      simpa using h
    rw [hswap]
    simp only [h0, intervalIntegral.integral_zero]
  · have h0 : ∀ x : ℝ, ∫ y in (0 : ℝ)..2 * π, fderiv ℝ f (x, y) (0, 1) = 0 := fun x => by
      have h := hzero (0, 1) (x, 0) fun q => by
        have e1 : (2 * π) • ((0, 1) : ℝ × ℝ) = (0, 2 * π) := by simp
        rw [e1]
        exact hH.periodic_snd q
      simpa using h
    simp only [h0, intervalIntegral.integral_zero]

/-- **The Hall conductance.** For each momentum let `L_cb(k)` be the limit of
`σ_cb(k, η) - (e²/(ħ²η)) M_cb(k)` as `η → 0⁺`. Then `L_xy` and `L_yx` exist, and their integrals
over the Brillouin zone with the measure `d²k/(2π)²` are `-σ` and `σ`, where `σ` is the Kubo formula
`hallConductivity`. -/
theorem integral_hall_eq (hħ : ħ ≠ 0) :
    ∃ Lxy Lyx : ℝ × ℝ → ℂ,
      (∀ q, Tendsto (fun η => ((adiabaticConductivity hH e ħ q (0, 1) (1, 0) η
          - e ^ 2 / (ħ ^ 2 * η) * staticResponse hH q (0, 1) (1, 0) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (Lxy q)))
      ∧ (∀ q, Tendsto (fun η => ((adiabaticConductivity hH e ħ q (1, 0) (0, 1) η
          - e ^ 2 / (ħ ^ 2 * η) * staticResponse hH q (1, 0) (0, 1) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (Lyx q)))
      ∧ ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, Lxy (x, y) / (2 * π) ^ 2
          = -hallConductivity e ħ H hH.eigenvectors hH.energies hH.filled
      ∧ ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, Lyx (x, y) / (2 * π) ^ 2
          = hallConductivity e ħ H hH.eigenvectors hH.energies hH.filled := by
  set K := fun q : ℝ × ℝ => Complex.I
    * kuboSum H (hH.eigenvectors q) (hH.energies q) (hH.filled q) q with hK
  have hint : ∀ r : ℂ, ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, r * K (x, y) / (2 * π) ^ 2
      = r * ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, K (x, y) / (2 * π) ^ 2 := by
    intro r
    simp only [mul_div_assoc, intervalIntegral.integral_const_mul]
  have hσ : hallConductivity e ħ H hH.eigenvectors hH.energies hH.filled
      = (e ^ 2 / ħ : ℝ) * ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        K (x, y) / (2 * π) ^ 2 := rfl
  refine ⟨fun q => -(e ^ 2 / ħ : ℝ) * K q, fun q => (e ^ 2 / ħ : ℝ) * K q,
    fun q => tendsto_adiabaticConductivity_xy hH e ħ q hħ,
    fun q => tendsto_adiabaticConductivity_yx hH e ħ q hħ, ?_, ?_⟩
  · rw [hint, hσ, neg_mul]
  · rw [hint, hσ]

end PhysicsMath.StatisticalMechanics.LinearResponse
