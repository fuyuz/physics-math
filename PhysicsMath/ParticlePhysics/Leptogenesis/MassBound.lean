module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PhysicsMath.ParticlePhysics.Leptogenesis.Asymmetry

/-!
# The bound of Davidson and Ibarra

The masses `m_i` of the light neutrinos come from the seesaw formula
`v² y M⁻¹ yᵀ = U diag (m) Uᵀ`. The Yukawa couplings with this property are
`y† = √M R √m U†/v` with a complex orthogonal matrix `R` (Casas and Ibarra), and the asymmetry of
the heavy neutrino `1` is

`ε₁ = -(3M₁/16πv²) (∑ᵢ mᵢ² Im (R₁ᵢ²))/(∑ᵢ mᵢ |R₁ᵢ|²)`, `∑ᵢ R₁ᵢ² = 1`.

Hence **`|ε₁| ≤ (3M₁/16πv²)(m_max - m_min)`**: an asymmetry of a given size needs a heavy neutrino
of at least a certain mass, and there is none for equal light masses. For three neutrinos the
bound cannot be improved.

A decay out of equilibrium, `Γ < H` at the temperature `M₁`, means that the effective mass
`m̃₁ = (y†y)₁₁ v²/M₁ ≥ m_min` is below a fixed value.

## Physical assumptions
Inputs: the seesaw formula for the light masses (`FlavourMixing/Seesaw.lean` derives it for the
light block of the mass matrix), the asymmetry in the limit `M₁ ≪ M_j` (`Asymmetry.lean`), as many
heavy neutrinos as light ones, and for the last part the decay rate `Γ = (y†y)₁₁ M₁/(8π)` and the
expansion rate `H = h M₁²/M_Pl` at the temperature `M₁`.

## Main definitions
- `casasIbarraYukawa v U m M R`
- `heavyDecayRate`, `effectiveNeutrinoMass`

## Main results
- `casasIbarraYukawa_seesaw`, `exists_casasIbarra`: the parametrization
- `heavyAsymmetry_casasIbarra`
- `abs_heavyAsymmetry_casasIbarra_le`, `abs_heavyAsymmetry_le_of_seesaw`: **the bound**
- `le_mass_of_le_abs_asymmetry`
- `tendsto_heavyAsymmetry_saturating`: optimality for three neutrinos
- `heavyDecayRate_lt_iff`, `le_effectiveNeutrinoMass`

## Not covered
The bound for degenerate heavy neutrinos, which does not hold, and flavour effects.

## References
- S. Davidson, A. Ibarra, *A lower bound on the right-handed neutrino mass from leptogenesis*,
  Phys. Lett. B **535**, 25 (2002)
- J. A. Casas, A. Ibarra, *Oscillating neutrinos and μ → e, γ*, Nucl. Phys. B **618**, 171 (2001)
- W. Buchmüller, P. Di Bari, M. Plümacher, *Leptogenesis for pedestrians*, Ann. Phys. **315**,
  305 (2005)
-/

@[expose] public section

open Complex Matrix Filter
open scoped ComplexConjugate Topology

namespace PhysicsMath.ParticlePhysics.Leptogenesis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Yukawa couplings `y = U √m R† √M/v`, that is `y† = √M R √m U†/v`. -/
noncomputable def casasIbarraYukawa (v : ℝ) (U : Matrix ι ι ℂ) (m M : ι → ℝ) (R : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (v : ℂ)⁻¹ • (U * diagonal (fun i => (√(m i) : ℂ)) * Rᴴ * diagonal (fun i => (√(M i) : ℂ)))

variable {v : ℝ} {U R y : Matrix ι ι ℂ} {m M : ι → ℝ}

omit [Fintype ι] in
private theorem conjTranspose_diagonal_ofReal (d : ι → ℝ) :
    (diagonal fun i => (d i : ℂ))ᴴ = diagonal fun i => (d i : ℂ) := by
  rw [diagonal_conjTranspose]
  exact congrArg diagonal (funext fun i => conj_ofReal _)

private theorem diagonal_sqrt_mul_self {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (diagonal fun i => (√(d i) : ℂ)) * diagonal (fun i => (√(d i) : ℂ))
      = diagonal fun i => (d i : ℂ) := by
  rw [diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => by exact_mod_cast Real.mul_self_sqrt (hd i))

/-- `R† R†ᵀ = 1` for an orthogonal `R`. -/
private theorem conjTranspose_mul_transpose (hR : Rᵀ * R = 1) : Rᴴ * (Rᴴ)ᵀ = 1 := by
  have h := congrArg (fun A : Matrix ι ι ℂ => A.map (starRingEnd ℂ)) hR
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
  exact h

/-- **The seesaw formula** holds for these couplings. -/
theorem casasIbarraYukawa_seesaw (hv : v ≠ 0) (U : Matrix ι ι ℂ) (hm : ∀ i, 0 ≤ m i)
    (hM : ∀ i, 0 < M i) (hR : Rᵀ * R = 1) :
    (v : ℂ) ^ 2 • (casasIbarraYukawa v U m M R * diagonal (fun i => (M i : ℂ)⁻¹)
        * (casasIbarraYukawa v U m M R)ᵀ) = U * diagonal (fun i => (m i : ℂ)) * Uᵀ := by
  set Dm : Matrix ι ι ℂ := diagonal fun i => (√(m i) : ℂ) with hDm
  set DM : Matrix ι ι ℂ := diagonal fun i => (√(M i) : ℂ) with hDM
  have h1 : DM * diagonal (fun i => (M i : ℂ)⁻¹) * DM = 1 := by
    rw [hDM, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun i => ?_)
    have h : (√(M i) : ℂ) * √(M i) = M i := by exact_mod_cast Real.mul_self_sqrt (hM i).le
    rw [mul_right_comm, h, mul_inv_cancel₀ (ofReal_ne_zero.2 (hM i).ne')]
  have h2 : Dm * Dm = diagonal fun i => (m i : ℂ) := diagonal_sqrt_mul_self hm
  have key : U * Dm * Rᴴ * DM * diagonal (fun i => (M i : ℂ)⁻¹) * (U * Dm * Rᴴ * DM)ᵀ
      = U * diagonal (fun i => (m i : ℂ)) * Uᵀ := by
    have hT : (U * Dm * Rᴴ * DM)ᵀ = DM * (Rᴴ)ᵀ * Dm * Uᵀ := by
      simp only [transpose_mul, hDm, hDM, diagonal_transpose, Matrix.mul_assoc]
    calc _ = U * Dm * Rᴴ * (DM * diagonal (fun i => (M i : ℂ)⁻¹) * DM) * (Rᴴ)ᵀ * Dm * Uᵀ := by
          rw [hT]
          simp only [Matrix.mul_assoc]
      _ = U * (Dm * Dm) * Uᵀ := by
          rw [h1, Matrix.mul_one, Matrix.mul_assoc (U * Dm), conjTranspose_mul_transpose hR,
            Matrix.mul_one, Matrix.mul_assoc U]
      _ = _ := by rw [h2]
  have hv' : (v : ℂ) ≠ 0 := ofReal_ne_zero.2 hv
  rw [casasIbarraYukawa, ← hDm, ← hDM, transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, smul_smul, key,
    show (v : ℂ) ^ 2 * (v : ℂ)⁻¹ * (v : ℂ)⁻¹ = 1 by field_simp, one_smul]

/-- The matrix `R† = v √m⁻¹ U† y √M⁻¹` of couplings that give the light masses is orthogonal. -/
private theorem casasIbarra_orthogonal (hU : U ∈ unitaryGroup ι ℂ)
    (hm : ∀ i, 0 < m i) (hM : ∀ i, 0 ≤ M i)
    (hy : (v : ℂ) ^ 2 • (y * diagonal (fun i => (M i : ℂ)⁻¹) * yᵀ)
      = U * diagonal (fun i => (m i : ℂ)) * Uᵀ) :
    let Ω := (v : ℂ) • (diagonal (fun i => (√(m i) : ℂ)⁻¹) * Uᴴ * y
      * diagonal (fun i => (√(M i) : ℂ)⁻¹))
    Ω * Ωᵀ = 1 := by
  intro Ω
  set Em : Matrix ι ι ℂ := diagonal fun i => (√(m i) : ℂ)⁻¹ with hEm
  set EM : Matrix ι ι ℂ := diagonal fun i => (√(M i) : ℂ)⁻¹ with hEM
  have hEE : EM * EM = diagonal fun i => (M i : ℂ)⁻¹ := by
    rw [hEM, diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i => ?_)
    rw [← mul_inv]
    exact congrArg _ (by exact_mod_cast Real.mul_self_sqrt (hM i))
  have hEmE : Em * diagonal (fun i => (m i : ℂ)) * Em = 1 := by
    rw [hEm, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun i => ?_)
    have h : (√(m i) : ℂ) * √(m i) = m i := by exact_mod_cast Real.mul_self_sqrt (hm i).le
    have : (√(m i) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (hm i))
    rw [← h]
    field_simp
  have hUU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  have hUT : Uᵀ * (Uᴴ)ᵀ = 1 := by rw [← transpose_mul, hUU, transpose_one]
  have hT : (Em * Uᴴ * y * EM)ᵀ = EM * yᵀ * (Uᴴ)ᵀ * Em := by
    simp only [transpose_mul, hEm, hEM, diagonal_transpose, Matrix.mul_assoc]
  have e : Em * Uᴴ * y * EM * (Em * Uᴴ * y * EM)ᵀ
      = Em * Uᴴ * (y * diagonal (fun i => (M i : ℂ)⁻¹) * yᵀ) * (Uᴴ)ᵀ * Em := by
    rw [hT, ← hEE]
    simp only [Matrix.mul_assoc]
  rw [show Ω = (v : ℂ) • (Em * Uᴴ * y * EM) from rfl, transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, e, ← sq, ← Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.mul_smul,
    hy]
  calc Em * Uᴴ * (U * diagonal (fun i => (m i : ℂ)) * Uᵀ) * (Uᴴ)ᵀ * Em
      = Em * (Uᴴ * U) * diagonal (fun i => (m i : ℂ)) * (Uᵀ * (Uᴴ)ᵀ) * Em := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hUU, hUT, Matrix.mul_one, Matrix.mul_one, hEmE]

/-- The vacuum value does not vanish, if some light neutrino has a mass. -/
private theorem ne_zero_of_seesaw (hU : U ∈ unitaryGroup ι ℂ) (hm : ∀ i, 0 < m i)
    (hy : (v : ℂ) ^ 2 • (y * diagonal (fun i => (M i : ℂ)⁻¹) * yᵀ)
      = U * diagonal (fun i => (m i : ℂ)) * Uᵀ) (j : ι) : v ≠ 0 := by
  intro h0
  rw [h0, ofReal_zero, zero_pow two_ne_zero, zero_smul] at hy
  have hD : Uᴴ * (U * diagonal (fun i => (m i : ℂ)) * Uᵀ) * (Uᵀ)ᴴ
      = diagonal fun i => (m i : ℂ) := by
    have h1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
    have h2 : Uᵀ * (Uᵀ)ᴴ = 1 :=
      mem_unitaryGroup_iff.1 (transpose_mem_unitaryGroup_iff.2 hU)
    rw [Matrix.mul_assoc U, ← Matrix.mul_assoc Uᴴ, h1, Matrix.one_mul, Matrix.mul_assoc, h2,
      Matrix.mul_one]
  rw [← hy, Matrix.mul_zero, Matrix.zero_mul] at hD
  have := congrFun (congrFun hD j) j
  rw [Matrix.zero_apply, diagonal_apply_eq, eq_comm, ofReal_eq_zero] at this
  exact (hm j).ne' this

/-- **All Yukawa couplings that give the light masses are of this form** (Casas and Ibarra), if no
light neutrino is massless. -/
theorem exists_casasIbarra (hU : U ∈ unitaryGroup ι ℂ) (hm : ∀ i, 0 < m i)
    (hM : ∀ i, 0 < M i)
    (hy : (v : ℂ) ^ 2 • (y * diagonal (fun i => (M i : ℂ)⁻¹) * yᵀ)
      = U * diagonal (fun i => (m i : ℂ)) * Uᵀ) :
    ∃ R : Matrix ι ι ℂ, Rᵀ * R = 1 ∧ y = casasIbarraYukawa v U m M R := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
  · exact ⟨1, by rw [transpose_one, Matrix.one_mul], Subsingleton.elim _ _⟩
  have hv := ne_zero_of_seesaw hU hm hy j
  have hΩΩ := casasIbarra_orthogonal hU hm (fun i => (hM i).le) hy
  set Dm : Matrix ι ι ℂ := diagonal fun i => (√(m i) : ℂ) with hDm
  set DM : Matrix ι ι ℂ := diagonal fun i => (√(M i) : ℂ) with hDM
  set Em : Matrix ι ι ℂ := diagonal fun i => (√(m i) : ℂ)⁻¹ with hEm
  set EM : Matrix ι ι ℂ := diagonal fun i => (√(M i) : ℂ)⁻¹ with hEM
  set Ω : Matrix ι ι ℂ := (v : ℂ) • (Em * Uᴴ * y * EM) with hΩ
  have hDE : Dm * Em = 1 := by
    rw [hDm, hEm, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i =>
      mul_inv_cancel₀ (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (hm i))))
  have hEDM : EM * DM = 1 := by
    rw [hDM, hEM, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i =>
      inv_mul_cancel₀ (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (hM i))))
  refine ⟨Ωᴴ, ?_, ?_⟩
  · have h : (Ωᴴ)ᵀ * Ωᴴ = (Ω * Ωᵀ).map (starRingEnd ℂ) := by
      rw [Matrix.map_mul]
      congr 1
    rw [h, hΩΩ, Matrix.map_one _ (map_zero _) (map_one _)]
  · have hUU' : U * Uᴴ = 1 := mem_unitaryGroup_iff.1 hU
    rw [casasIbarraYukawa, conjTranspose_conjTranspose, ← hDm, ← hDM, hΩ, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (ofReal_ne_zero.2 hv), one_smul]
    calc y = (U * Uᴴ) * y * (EM * DM) := by rw [hUU', hEDM, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Dm * Em) * Uᴴ * y * (EM * DM) := by rw [hDE, Matrix.mul_one]
      _ = U * Dm * (Em * Uᴴ * y * EM) * DM := by simp only [Matrix.mul_assoc]

/-- `(y†y)_jk = √(M_j M_k)/v² ∑ᵢ mᵢ R_ji R*_ki`. -/
private theorem conjTranspose_mul_self_apply (hU : U ∈ unitaryGroup ι ℂ) (hm : ∀ i, 0 ≤ m i)
    (v : ℝ) (M : ι → ℝ) (R : Matrix ι ι ℂ) (j k : ι) :
    ((casasIbarraYukawa v U m M R)ᴴ * casasIbarraYukawa v U m M R) j k
      = (√(M j) : ℂ) * √(M k) / (v : ℂ) ^ 2 * ∑ i, (m i : ℂ) * (R j i * conj (R k i)) := by
  set Dm : Matrix ι ι ℂ := diagonal fun i => (√(m i) : ℂ) with hDm
  set DM : Matrix ι ι ℂ := diagonal fun i => (√(M i) : ℂ) with hDM
  have h2 : Dm * Dm = diagonal fun i => (m i : ℂ) := diagonal_sqrt_mul_self hm
  have key : (U * Dm * Rᴴ * DM)ᴴ * (U * Dm * Rᴴ * DM)
      = DM * (R * diagonal (fun i => (m i : ℂ)) * Rᴴ) * DM := by
    have hT : (U * Dm * Rᴴ * DM)ᴴ = DM * R * Dm * Uᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, hDm, hDM,
        conjTranspose_diagonal_ofReal, Matrix.mul_assoc]
    calc _ = DM * R * Dm * (Uᴴ * U) * Dm * Rᴴ * DM := by
          rw [hT]
          simp only [Matrix.mul_assoc]
      _ = DM * (R * (Dm * Dm) * Rᴴ) * DM := by
          rw [show Uᴴ * U = 1 from mem_unitaryGroup_iff'.1 hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2]
  have hc : star ((v : ℂ)⁻¹) * (v : ℂ)⁻¹ = ((v : ℂ) ^ 2)⁻¹ := by
    rw [star_def, map_inv₀, conj_ofReal, ← mul_inv, sq]
  rw [casasIbarraYukawa, ← hDm, ← hDM, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, key, hc, Matrix.smul_apply, hDM, mul_diagonal, diagonal_mul, Matrix.mul_apply,
    smul_eq_mul]
  have e : ∑ i, (R * diagonal fun i => (m i : ℂ)) j i * Rᴴ i k
      = ∑ i, (m i : ℂ) * (R j i * conj (R k i)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [mul_diagonal, conjTranspose_apply, star_def]
      ring
  rw [e]
  ring

/-- `(y†y)₁₁ = M₁ ∑ᵢ mᵢ |R₁ᵢ|²/v²`. -/
theorem casasIbarra_diagonal (hU : U ∈ unitaryGroup ι ℂ) (hm : ∀ i, 0 ≤ m i) (v : ℝ)
    (hM : ∀ i, 0 ≤ M i) (R : Matrix ι ι ℂ) (j : ι) :
    (((casasIbarraYukawa v U m M R)ᴴ * casasIbarraYukawa v U m M R) j j).re
      = M j / v ^ 2 * ∑ i, m i * ‖R j i‖ ^ 2 := by
  have h : (√(M j) : ℂ) * √(M j) = M j := by exact_mod_cast Real.mul_self_sqrt (hM j)
  have e : ∑ i, (m i : ℂ) * (R j i * conj (R j i)) = ((∑ i, m i * ‖R j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_conj, ofReal_mul, Complex.sq_norm]
  rw [conjTranspose_mul_self_apply hU hm, h, e, ← ofReal_pow, ← ofReal_div, ← ofReal_mul,
    ofReal_re]

/-- `∑_j (∑ᵢ aᵢ R*_ji)² = ∑ᵢ aᵢ²` for an orthogonal `R`. -/
private theorem sum_sq_sum_mul_conj (hR : Rᵀ * R = 1) (a : ι → ℂ) :
    ∑ j, (∑ i, a i * conj (R j i)) ^ 2 = ∑ i, a i ^ 2 := by
  set C : Matrix ι ι ℂ := R.map (starRingEnd ℂ) with hC
  have hCC : Cᵀ * C = 1 := by
    have h := congrArg (fun A : Matrix ι ι ℂ => A.map (starRingEnd ℂ)) hR
    simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), transpose_map, ← hC]
      using h
  have h : (C *ᵥ a) ⬝ᵥ (C *ᵥ a) = a ⬝ᵥ a := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hCC, one_mulVec]
  simpa only [dotProduct, mulVec, hC, map_apply, mul_comm (conj _), ← sq] using h

/-- `∑_j (y†y)₁ⱼ² M₁/M_j = (M₁/v²)² ∑ᵢ mᵢ² R₁ᵢ²`: the heavy neutrinos drop out of the sum. -/
private theorem sum_sq_conjTranspose_mul_self (hv : v ≠ 0) (hU : U ∈ unitaryGroup ι ℂ)
    (hm : ∀ i, 0 ≤ m i) (hM : ∀ i, 0 < M i) (hR : Rᵀ * R = 1) (j₀ : ι) :
    let Y := casasIbarraYukawa v U m M R
    ∑ j, (((Yᴴ * Y) j₀ j) ^ 2) * ((M j₀ : ℂ) / M j)
      = (M j₀ : ℂ) ^ 2 / (v : ℂ) ^ 4 * ∑ i, (m i : ℂ) ^ 2 * R j₀ i ^ 2 := by
  intro Y
  have hterm : ∀ j, (((Yᴴ * Y) j₀ j) ^ 2) * ((M j₀ : ℂ) / M j)
      = (M j₀ : ℂ) ^ 2 / (v : ℂ) ^ 4 * (∑ i, (m i : ℂ) * R j₀ i * conj (R j i)) ^ 2 := by
    intro j
    have h0 : (√(M j₀) : ℂ) ^ 2 = M j₀ := by exact_mod_cast Real.sq_sqrt (hM j₀).le
    have hj : (√(M j) : ℂ) ^ 2 = M j := by exact_mod_cast Real.sq_sqrt (hM j).le
    have hMj : (M j : ℂ) ≠ 0 := ofReal_ne_zero.2 (hM j).ne'
    have hv' : (v : ℂ) ≠ 0 := ofReal_ne_zero.2 hv
    simp only [Y, conjTranspose_mul_self_apply hU hm, mul_pow, div_pow, h0, hj, mul_assoc]
    field_simp
  simp only [hterm, ← Finset.mul_sum, sum_sq_sum_mul_conj hR, mul_pow]

/-- **The asymmetry in terms of the light masses**:
`ε₁ = -(3M₁/16πv²) (∑ mᵢ² Im (R₁ᵢ²))/(∑ mᵢ |R₁ᵢ|²)`. -/
theorem heavyAsymmetry_casasIbarra (hv : v ≠ 0) (hU : U ∈ unitaryGroup ι ℂ) (hm : ∀ i, 0 ≤ m i)
    (hM : ∀ i, 0 < M i) (hR : Rᵀ * R = 1) (j₀ : ι) :
    heavyAsymmetry (casasIbarraYukawa v U m M R) M j₀
      = -(3 * M j₀ / (16 * Real.pi * v ^ 2))
        * ((∑ i, m i ^ 2 * (R j₀ i ^ 2).im) / ∑ i, m i * ‖R j₀ i‖ ^ 2) := by
  have htotal := sum_sq_conjTranspose_mul_self hv hU hm hM hR j₀
  set Y := casasIbarraYukawa v U m M R with hY
  have hdiag : ((Yᴴ * Y) j₀ j₀).re = M j₀ / v ^ 2 * ∑ i, m i * ‖R j₀ i‖ ^ 2 := by
    rw [hY, casasIbarra_diagonal hU hm v (fun i => (hM i).le)]
  have him : ∑ j, M j₀ / M j * (((Yᴴ * Y) j₀ j) ^ 2).im
      = M j₀ ^ 2 / v ^ 4 * ∑ i, m i ^ 2 * (R j₀ i ^ 2).im := by
    have h := congrArg Complex.im htotal
    have e : (M j₀ : ℂ) ^ 2 / (v : ℂ) ^ 4 = ((M j₀ ^ 2 / v ^ 4 : ℝ) : ℂ) := by push_cast; ring
    rw [e, im_ofReal_mul, im_sum, im_sum] at h
    have e1 : ∀ j, ((((Yᴴ * Y) j₀ j) ^ 2) * ((M j₀ : ℂ) / M j)).im
        = M j₀ / M j * (((Yᴴ * Y) j₀ j) ^ 2).im := fun j => by
      rw [← ofReal_div, mul_comm, im_ofReal_mul]
    have e2 : ∀ i, ((m i : ℂ) ^ 2 * R j₀ i ^ 2).im = m i ^ 2 * (R j₀ i ^ 2).im := fun i => by
      rw [← ofReal_pow, im_ofReal_mul]
    simpa only [e1, e2] using h
  rw [heavyAsymmetry_eq_sum_univ, him, hdiag]
  have hM0 := (hM j₀).ne'
  rcases eq_or_ne (∑ i, m i * ‖R j₀ i‖ ^ 2) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- `|m² - m₁m₃| ≤ (m₃ - m₁) m` for `m₁ ≤ m ≤ m₃`. -/
private theorem abs_sq_sub_mul_le {a b x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) :
    |x ^ 2 - a * b| ≤ (b - a) * x := by
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hax) (add_nonneg (ha.trans (hax.trans hxb))
      (ha.trans hax))]
  · nlinarith [mul_nonneg (sub_nonneg.2 hxb) (add_nonneg (ha.trans hax) ha)]

/-- **The bound of Davidson and Ibarra**: `|ε₁| ≤ (3M₁/16πv²)(m_max - m_min)`. -/
theorem abs_heavyAsymmetry_casasIbarra_le (hv : v ≠ 0) (hU : U ∈ unitaryGroup ι ℂ)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hml : ∀ i, lo ≤ m i) (hmh : ∀ i, m i ≤ hi)
    (hM : ∀ i, 0 < M i) (hR : Rᵀ * R = 1) (j₀ : ι) :
    |heavyAsymmetry (casasIbarraYukawa v U m M R) M j₀|
      ≤ 3 * M j₀ / (16 * Real.pi * v ^ 2) * (hi - lo) := by
  have hm : ∀ i, 0 ≤ m i := fun i => hlo.trans (hml i)
  have hrow : ∑ i, (R j₀ i ^ 2).im = 0 := by
    have hR' : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
    have h := congrFun (congrFun hR' j₀) j₀
    rw [Matrix.mul_apply, one_apply_eq] at h
    simp only [transpose_apply, ← sq] at h
    rw [← im_sum, h, one_im]
  set n := ∑ i, m i ^ 2 * (R j₀ i ^ 2).im with hn
  set d := ∑ i, m i * ‖R j₀ i‖ ^ 2 with hd
  have hd0 : 0 ≤ d := Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _)
  have hhi : 0 ≤ hi - lo := sub_nonneg.2 ((hml j₀).trans (hmh j₀))
  have hnd : |n| ≤ (hi - lo) * d := by
    have e : n = ∑ i, (m i ^ 2 - lo * hi) * (R j₀ i ^ 2).im := by
      simp only [hn, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow, mul_zero, sub_zero]
    rw [e, hd, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, ← mul_assoc]
    have h1 : |(R j₀ i ^ 2).im| ≤ ‖R j₀ i‖ ^ 2 := (abs_im_le_norm _).trans_eq (norm_pow _ _)
    exact mul_le_mul (abs_sq_sub_mul_le hlo (hml i) (hmh i)) h1 (abs_nonneg _)
      (mul_nonneg hhi (hm i))
  have hc : 0 ≤ 3 * M j₀ / (16 * Real.pi * v ^ 2) := by
    have := (hM j₀).le
    positivity
  rw [heavyAsymmetry_casasIbarra hv hU hm hM hR, ← hn, ← hd, abs_mul, abs_neg, abs_of_nonneg hc,
    abs_div, abs_of_nonneg hd0]
  exact mul_le_mul_of_nonneg_left (div_le_of_le_mul₀ hd0 hhi hnd) hc

/-- **The bound for all Yukawa couplings** that give light neutrinos of nonzero mass through the
seesaw formula. -/
theorem abs_heavyAsymmetry_le_of_seesaw (hU : U ∈ unitaryGroup ι ℂ) {lo hi : ℝ}
    (hml : ∀ i, lo ≤ m i) (hmh : ∀ i, m i ≤ hi) (hm : ∀ i, 0 < m i)
    (hM : ∀ i, 0 < M i)
    (hy : (v : ℂ) ^ 2 • (y * diagonal (fun i => (M i : ℂ)⁻¹) * yᵀ)
      = U * diagonal (fun i => (m i : ℂ)) * Uᵀ) (j₀ : ι) :
    |heavyAsymmetry y M j₀| ≤ 3 * M j₀ / (16 * Real.pi * v ^ 2) * (hi - lo) := by
  have hv := ne_zero_of_seesaw hU hm hy j₀
  obtain ⟨R, hR, rfl⟩ := exists_casasIbarra hU hm hM hy
  refine (abs_heavyAsymmetry_casasIbarra_le hv hU (le_max_right lo 0)
    (fun i => max_le (hml i) (hm i).le) hmh hM hR j₀).trans ?_
  have := (hM j₀).le
  gcongr
  exact le_max_left _ _

/-- **A lower bound on the heavy mass**: an asymmetry of at least `ε₀` needs
`M₁ (m_max - m_min) ≥ 16π v² ε₀/3`. -/
theorem le_mass_of_le_abs_asymmetry (hv : v ≠ 0) (hU : U ∈ unitaryGroup ι ℂ) {lo hi ε₀ : ℝ}
    (hlo : 0 ≤ lo) (hml : ∀ i, lo ≤ m i) (hmh : ∀ i, m i ≤ hi) (hM : ∀ i, 0 < M i)
    (hR : Rᵀ * R = 1) {j₀ : ι}
    (h : ε₀ ≤ |heavyAsymmetry (casasIbarraYukawa v U m M R) M j₀|) :
    16 * Real.pi * v ^ 2 * ε₀ / 3 ≤ M j₀ * (hi - lo) := by
  have h' := h.trans (abs_heavyAsymmetry_casasIbarra_le hv hU hlo hml hmh hM hR j₀)
  have hc : 0 < 16 * Real.pi * v ^ 2 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hc] at h'
  rw [div_le_iff₀ three_pos]
  linarith

/-! ### The bound is optimal -/

/-- A complex rotation in the plane of the first and the third neutrino, with `c² + s² = 1`. -/
def complexRotation13 (c s : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![c, 0, s; 0, 1, 0; -s, 0, c]

theorem complexRotation13_orthogonal {c s : ℂ} (h : c ^ 2 + s ^ 2 = 1) :
    (complexRotation13 c s)ᵀ * complexRotation13 c s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexRotation13, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | linear_combination h | ring

/-- **The bound cannot be improved** for three neutrinos: there are orthogonal matrices
`R t` for which `ε₁` tends to `-(3M₁/16πv²)(m₃ - m₁)`. -/
theorem tendsto_heavyAsymmetry_saturating (hv : v ≠ 0) {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ unitaryGroup (Fin 3) ℂ) {m M : Fin 3 → ℝ} (hm : ∀ i, 0 ≤ m i) (h3 : 0 < m 2)
    (hM : ∀ i, 0 < M i) :
    ∃ R : ℝ → Matrix (Fin 3) (Fin 3) ℂ, (∀ t, (R t)ᵀ * R t = 1) ∧
      Tendsto (fun t => heavyAsymmetry (casasIbarraYukawa v U m M (R t)) M 0) atTop
        (𝓝 (-(3 * M 0 / (16 * Real.pi * v ^ 2)) * (m 2 - m 0))) := by
  have hroot : ∀ z : ℂ, ∃ w : ℂ, w ^ 2 = z := fun z => IsAlgClosed.exists_pow_nat_eq z two_pos
  choose r hr using hroot
  set R : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun t =>
    complexRotation13 (r (1 - t * I)) (r (t * I)) with hR
  have horth : ∀ t, (R t)ᵀ * R t = 1 := fun t =>
    complexRotation13_orthogonal (by rw [hr, hr, sub_add_cancel])
  refine ⟨R, horth, ?_⟩
  have hsq : ∀ z, ‖r z‖ ^ 2 = ‖z‖ := fun z => by rw [← norm_pow, hr]
  have hval : ∀ᶠ t : ℝ in atTop, heavyAsymmetry (casasIbarraYukawa v U m M (R t)) M 0
      = -(3 * M 0 / (16 * Real.pi * v ^ 2))
        * ((m 2 ^ 2 - m 0 ^ 2) / (m 2 + m 0 * √(1 + t⁻¹ ^ 2))) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hn : ∑ i, m i ^ 2 * (R t 0 i ^ 2).im = (m 2 ^ 2 - m 0 ^ 2) * t := by
      simp [hR, complexRotation13, Fin.sum_univ_three, hr]
      ring
    have h1 : ‖(1 : ℂ) - t * I‖ = t * √(1 + t⁻¹ ^ 2) := by
      have e : 1 + t ^ 2 = t ^ 2 * (1 + t⁻¹ ^ 2) := by
        field_simp
        ring
      rw [norm_def, normSq_apply]
      simp only [sub_re, sub_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      rw [show (1 - (t * 0 - 0 * 1)) * (1 - (t * 0 - 0 * 1))
          + (0 - (t * 1 + 0 * 0)) * (0 - (t * 1 + 0 * 0)) = 1 + t ^ 2 by ring, e,
        Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    have hd : ∑ i, m i * ‖R t 0 i‖ ^ 2 = (m 2 + m 0 * √(1 + t⁻¹ ^ 2)) * t := by
      have h2 : ‖(t : ℂ) * I‖ = t := by
        rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg ht.le]
      simp only [hR, complexRotation13, Fin.sum_univ_three, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val, cons_val_fin_one, hsq, h1, h2, norm_zero]
      ring
    rw [heavyAsymmetry_casasIbarra hv hU hm hM (horth t), hn, hd,
      mul_div_mul_right _ _ ht.ne']
  have hlim : Tendsto (fun t : ℝ => (m 2 ^ 2 - m 0 ^ 2) / (m 2 + m 0 * √(1 + t⁻¹ ^ 2))) atTop
      (𝓝 (m 2 - m 0)) := by
    have hs : Tendsto (fun t : ℝ => √(1 + t⁻¹ ^ 2)) atTop (𝓝 1) := by
      have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_add 1
      simpa using h.sqrt
    have hne : m 2 + m 0 * 1 ≠ 0 := by
      have := hm 0
      positivity
    have h := (tendsto_const_nhds (x := m 2 ^ 2 - m 0 ^ 2)).div ((hs.const_mul (m 0)).const_add
      (m 2)) hne
    have e : (m 2 ^ 2 - m 0 ^ 2) / (m 2 + m 0 * 1) = m 2 - m 0 := by
      rw [div_eq_iff hne]
      ring
    rwa [e] at h
  exact (hlim.const_mul _).congr' (hval.mono fun t ht => ht.symm)

/-! ### Out of equilibrium -/

/-- The decay rate `Γ = (y†y)₁₁ M₁/(8π)` of a heavy neutrino (`ħ = c = 1`). -/
noncomputable def heavyDecayRate (y : Matrix ι ι ℂ) (M : ι → ℝ) (j : ι) : ℝ :=
  ((yᴴ * y) j j).re * M j / (8 * Real.pi)

/-- The effective mass `m̃₁ = (y†y)₁₁ v²/M₁`. -/
noncomputable def effectiveNeutrinoMass (v : ℝ) (y : Matrix ι ι ℂ) (M : ι → ℝ) (j : ι) : ℝ :=
  ((yᴴ * y) j j).re * v ^ 2 / M j

omit [DecidableEq ι] in
/-- **Out of equilibrium**: `Γ < H = h M₁²/M_Pl` means `m̃₁ < 8πv² h/M_Pl`. -/
theorem heavyDecayRate_lt_iff (hv : v ≠ 0) {h MPl : ℝ} (hP : 0 < MPl) {j : ι} (hM : 0 < M j) :
    heavyDecayRate y M j < h * M j ^ 2 / MPl
      ↔ effectiveNeutrinoMass v y M j < 8 * Real.pi * v ^ 2 * h / MPl := by
  have hv2 : 0 < v ^ 2 := by positivity
  have e1 : h * M j ^ 2 / MPl - heavyDecayRate y M j
      = M j ^ 2 / (8 * Real.pi * v ^ 2)
        * (8 * Real.pi * v ^ 2 * h / MPl - effectiveNeutrinoMass v y M j) := by
    rw [heavyDecayRate, effectiveNeutrinoMass]
    field_simp
  have hc : 0 < M j ^ 2 / (8 * Real.pi * v ^ 2) := by positivity
  rw [← sub_pos, e1, mul_pos_iff_of_pos_left hc, sub_pos]

/-- **The effective mass is at least the smallest light mass**: `m̃₁ ≥ m_min`. -/
theorem le_effectiveNeutrinoMass (hv : v ≠ 0) (hU : U ∈ unitaryGroup ι ℂ) {lo : ℝ} (hlo : 0 ≤ lo)
    (hml : ∀ i, lo ≤ m i) (hM : ∀ i, 0 < M i) (hR : Rᵀ * R = 1) (j₀ : ι) :
    lo ≤ effectiveNeutrinoMass v (casasIbarraYukawa v U m M R) M j₀ := by
  have hm : ∀ i, 0 ≤ m i := fun i => hlo.trans (hml i)
  have e : effectiveNeutrinoMass v (casasIbarraYukawa v U m M R) M j₀
      = ∑ i, m i * ‖R j₀ i‖ ^ 2 := by
    have := (hM j₀).ne'
    rw [effectiveNeutrinoMass, casasIbarra_diagonal hU hm v (fun i => (hM i).le)]
    field_simp
  have h1 : (1 : ℝ) ≤ ∑ i, ‖R j₀ i‖ ^ 2 := by
    have hR' : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
    have h := congrFun (congrFun hR' j₀) j₀
    rw [Matrix.mul_apply, one_apply_eq] at h
    simp only [transpose_apply, ← sq] at h
    calc (1 : ℝ) = ‖∑ i, R j₀ i ^ 2‖ := by rw [h, norm_one]
      _ ≤ ∑ i, ‖R j₀ i ^ 2‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_pow]
  rw [e]
  calc lo ≤ lo * ∑ i, ‖R j₀ i‖ ^ 2 := le_mul_of_one_le_right hlo h1
    _ = ∑ i, lo * ‖R j₀ i‖ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hml i) (sq_nonneg _)

end PhysicsMath.ParticlePhysics.Leptogenesis
