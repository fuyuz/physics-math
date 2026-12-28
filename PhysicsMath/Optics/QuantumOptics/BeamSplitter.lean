module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Beam splitters: one photon and two photons

A lossless beam splitter or mirror acts on the amplitudes of a photon in two ports by a unitary
`2 × 2` matrix `U`. Two such splitters and a phase give the interferometer of Mach and Zehnder.
For two photons, one entering by each port with the internal states `φ` and `ψ` (time of arrival,
polarization, …), the probability that each output port gets one photon is
`T² + R² - 2 T R |⟨φ|ψ⟩|²`: it vanishes for a balanced splitter and indistinguishable photons
(Hong, Ou and Mandel). For fermions the sign of the last term changes.

## Physical input
The matrix `U` is an input that describes the splitter. A photon in two ports with the further
degrees of freedom `W = ℂ^ι` has a state in `ℂ² ⊗ W`, written with its amplitudes on
`Fin 2 × ι`. Two photons are symmetric (bosons) amplitudes of two such variables, fermions
antisymmetric ones. The probabilities are the squared absolute values of the amplitudes (Born
rule). The splitter acts on the port of each particle and leaves the internal state unchanged.
No new postulate.

## Main definitions
- `transmission U`, `reflection U`
- `balancedSplitter`, `phaseShifter φ`
- `pairAmplitude s u v`: the symmetrized (`s = 1`) or antisymmetrized (`s = -1`) state of two
  particles
- `splitPair U A`: the two-particle amplitude after the splitter
- `coincidenceProbability A`: the probability that each port holds one particle

## Main results
- `transmission_add_reflection`
- `machZehnder_prob`: `(1 ∓ cos φ)/2`
- `coincidenceProbability_bosons`: `T² + R² - 2TR |⟨φ|ψ⟩|²`
- `coincidenceProbability_fermions`: `T² + R² + 2TR |⟨φ|ψ⟩|²`
- `hong_ou_mandel`, `coincidence_balanced_orthogonal`, `coincidence_balanced_fermions`

## Not covered
Losses, dependence of the matrix on the frequency, the field operators of many modes.

## References
- C. K. Hong, Z. Y. Ou, L. Mandel, *Measurement of subpicosecond time intervals between two
  photons by interference*, Phys. Rev. Lett. 59, 2044 (1987)
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate InnerProductSpace

namespace PhysicsMath.Optics.QuantumOptics

/-- The transmission `T = |U₀₀|²` of a beam splitter. -/
noncomputable def transmission (U : Matrix.unitaryGroup (Fin 2) ℂ) : ℝ := ‖U.1 0 0‖ ^ 2

/-- The reflection `R = |U₁₀|²` of a beam splitter. -/
noncomputable def reflection (U : Matrix.unitaryGroup (Fin 2) ℂ) : ℝ := ‖U.1 1 0‖ ^ 2

private theorem column_orthonormal (U : Matrix.unitaryGroup (Fin 2) ℂ) (i j : Fin 2) :
    conj (U.1 0 i) * U.1 0 j + conj (U.1 1 i) * U.1 1 j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) i) j
  rwa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h

private theorem row_orthonormal (U : Matrix.unitaryGroup (Fin 2) ℂ) (i j : Fin 2) :
    U.1 i 0 * conj (U.1 j 0) + U.1 i 1 * conj (U.1 j 1) = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) i) j
  rwa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at h

private theorem mul_conj_eq (z : ℂ) : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **A lossless splitter**: `T + R = 1`. -/
theorem transmission_add_reflection (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    transmission U + reflection U = 1 := by
  have h := column_orthonormal U 0 0
  rw [ite_eq_left rfl, mul_comm, mul_conj_eq, mul_comm, mul_conj_eq] at h
  exact_mod_cast h

/-- The other diagonal element also gives the transmission, the other off-diagonal element the
reflection. -/
theorem norm_sq_diag_eq (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ‖U.1 1 1‖ ^ 2 = transmission U ∧ ‖U.1 0 1‖ ^ 2 = reflection U := by
  have h1 := row_orthonormal U 1 1
  have h2 := row_orthonormal U 0 0
  rw [ite_eq_left rfl, mul_conj_eq, mul_conj_eq] at h1 h2
  have h1' : ‖U.1 1 0‖ ^ 2 + ‖U.1 1 1‖ ^ 2 = 1 := by exact_mod_cast h1
  have h2' : ‖U.1 0 0‖ ^ 2 + ‖U.1 0 1‖ ^ 2 = 1 := by exact_mod_cast h2
  have h3 := transmission_add_reflection U
  unfold transmission reflection at h3 ⊢
  constructor <;> linarith

/-! ### One photon -/

private theorem invSqrtTwo_sq : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat, one_div]

/-- A **balanced beam splitter**, `(1/√2) (1 i; i 1)`. -/
noncomputable def balancedSplitter : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨((Real.sqrt 2 : ℂ))⁻¹ • !![1, Complex.I; Complex.I, 1], by
    rw [Matrix.mem_unitaryGroup_iff]
    have h := invSqrtTwo_sq
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, ← sq, h]
    all_goals first
      | ring1
      | (rw [mul_pow, h, Complex.I_sq]; norm_num)⟩

/-- A phase shift `φ` in the first arm. -/
noncomputable def phaseShifter (φ : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![Complex.exp (φ * Complex.I), 0; 0, 1], by
    rw [Matrix.mem_unitaryGroup_iff]
    have h : Complex.exp (φ * Complex.I) * conj (Complex.exp (φ * Complex.I)) = 1 := by
      rw [mul_conj_eq, Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h]⟩

/-- **The interferometer of Mach and Zehnder**: a photon that enters port `0` of a balanced
splitter, passes the phase `φ` and a second balanced splitter leaves by port `0` with the
probability `(1 - cos φ)/2` and by port `1` with `(1 + cos φ)/2`. -/
theorem machZehnder_prob (φ : ℝ) :
    ‖((balancedSplitter.1 * (phaseShifter φ).1 * balancedSplitter.1) *ᵥ Pi.single 0 1) 0‖ ^ 2
        = (1 - Real.cos φ) / 2
      ∧ ‖((balancedSplitter.1 * (phaseShifter φ).1 * balancedSplitter.1) *ᵥ Pi.single 0 1) 1‖ ^ 2
        = (1 + Real.cos φ) / 2 := by
  have h := invSqrtTwo_sq
  set z := Complex.exp (φ * Complex.I) with hz
  have h0 : ((balancedSplitter.1 * (phaseShifter φ).1 * balancedSplitter.1)
      *ᵥ Pi.single 0 1) 0 = (z - 1) / 2 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    simp [balancedSplitter, phaseShifter, mulVec, dotProduct, Fin.sum_univ_two, ← hz]
    linear_combination (z + Complex.I ^ 2) * h + (1 / 2 : ℂ) * Complex.I_sq
  have h1 : ((balancedSplitter.1 * (phaseShifter φ).1 * balancedSplitter.1)
      *ᵥ Pi.single 0 1) 1 = Complex.I * (z + 1) / 2 := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    simp [balancedSplitter, phaseShifter, mulVec, dotProduct, Fin.sum_univ_two, ← hz]
    linear_combination Complex.I * (z + 1) * h
  have hre : z.re = Real.cos φ := Complex.exp_ofReal_mul_I_re φ
  have him : z.im = Real.sin φ := Complex.exp_ofReal_mul_I_im φ
  have hc := Real.sin_sq_add_cos_sq φ
  rw [h0, h1, norm_div, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat, div_pow,
    div_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, hre, him]
  constructor
  · linear_combination hc / 4
  · linear_combination hc / 4

/-! ### Two photons -/

variable {ι : Type*} [Fintype ι]

/-- The state of one photon in the port `p` with the internal state `φ`. -/
def inPort (p : Fin 2) (φ : EuclideanSpace ℂ ι) : Fin 2 × ι → ℂ :=
  fun x => if x.1 = p then φ x.2 else 0

/-- The symmetrized (`s = 1`, bosons) or antisymmetrized (`s = -1`, fermions) state of two
particles, one in the one-particle state `u` and one in `v`. It is normalized if `u` and `v` are
normalized and orthogonal. -/
noncomputable def pairAmplitude (s : ℂ) (u v : Fin 2 × ι → ℂ) (x y : Fin 2 × ι) : ℂ :=
  ((Real.sqrt 2 : ℂ))⁻¹ * (u x * v y + s * (v x * u y))

/-- The two-particle amplitude after the splitter `U`, which acts on the port of each particle. -/
noncomputable def splitPair (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (A : Fin 2 × ι → Fin 2 × ι → ℂ) (x y : Fin 2 × ι) : ℂ :=
  ∑ k : Fin 2, ∑ l : Fin 2, U.1 x.1 k * U.1 y.1 l * A (k, x.2) (l, y.2)

/-- The probability that one particle is found in each port: the sum of `|A|²` over the
configurations with different ports. -/
noncomputable def coincidenceProbability (A : Fin 2 × ι → Fin 2 × ι → ℂ) : ℝ :=
  ∑ a : ι, ∑ b : ι, (‖A (0, a) (1, b)‖ ^ 2 + ‖A (1, a) (0, b)‖ ^ 2)

private theorem sum_norm_sq (w : EuclideanSpace ℂ ι) (hw : ‖w‖ = 1) :
    ∑ a, ((‖w a‖ ^ 2 : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, hw, one_pow, Complex.ofReal_one]

/-- The sum of `|P φ_a ψ_b + Q ψ_a φ_b|²` for unit vectors. -/
private theorem sum_norm_sq_add (P Q : ℂ) {φ ψ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1)
    (hψ : ‖ψ‖ = 1) :
    ∑ a, ∑ b, ‖P * (φ a * ψ b) + Q * (ψ a * φ b)‖ ^ 2
      = ‖P‖ ^ 2 + ‖Q‖ ^ 2 + 2 * (P * conj Q).re * ‖⟪φ, ψ⟫_ℂ‖ ^ 2 := by
  have hi : ⟪φ, ψ⟫_ℂ = ∑ a, ψ a * conj (φ a) := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ => RCLike.inner_apply _ _
  have hic : conj ⟪φ, ψ⟫_ℂ = ∑ a, φ a * conj (ψ a) := by
    rw [hi, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, Complex.conj_conj, mul_comm]
  have h : ∑ a, ∑ b, (P * (φ a * ψ b) + Q * (ψ a * φ b))
        * conj (P * (φ a * ψ b) + Q * (ψ a * φ b))
      = P * conj P + Q * conj Q
        + (P * conj Q + conj (P * conj Q)) * (⟪φ, ψ⟫_ℂ * conj ⟪φ, ψ⟫_ℂ) := by
    have hpt : ∀ a b, (P * (φ a * ψ b) + Q * (ψ a * φ b))
          * conj (P * (φ a * ψ b) + Q * (ψ a * φ b))
        = P * conj P * ((φ a * conj (φ a)) * (ψ b * conj (ψ b)))
          + Q * conj Q * ((ψ a * conj (ψ a)) * (φ b * conj (φ b)))
          + P * conj Q * ((φ a * conj (ψ a)) * (ψ b * conj (φ b)))
          + conj (P * conj Q) * ((ψ a * conj (φ a)) * (φ b * conj (ψ b))) := by
      intro a b
      simp only [map_add, map_mul, Complex.conj_conj]
      ring
    have h1 : ∑ a, φ a * conj (φ a) = 1 := by
      simp only [mul_conj_eq]
      exact sum_norm_sq φ hφ
    have h2 : ∑ a, ψ a * conj (ψ a) = 1 := by
      simp only [mul_conj_eq]
      exact sum_norm_sq ψ hψ
    simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [h1, h2, ← hi, ← hic]
    ring
  simp only [mul_conj_eq, Complex.add_conj] at h
  have h' : ∑ a, ∑ b, ‖P * (φ a * ψ b) + Q * (ψ a * φ b)‖ ^ 2
      = ‖P‖ ^ 2 + ‖Q‖ ^ 2 + 2 * (P * conj Q).re * ‖⟪φ, ψ⟫_ℂ‖ ^ 2 := by exact_mod_cast h
  exact h'

/-- **Two particles at a beam splitter**, one in each port: the coincidence probability is
`T² + R² - 2 s T R |⟨φ|ψ⟩|²` for the symmetry sign `s = ±1`. -/
theorem coincidenceProbability_pair (U : Matrix.unitaryGroup (Fin 2) ℂ) {s : ℝ} (hs : s ^ 2 = 1)
    {φ ψ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    coincidenceProbability (splitPair U (pairAmplitude s (inPort 0 φ) (inPort 1 ψ)))
      = transmission U ^ 2 + reflection U ^ 2
        - 2 * s * transmission U * reflection U * ‖⟪φ, ψ⟫_ℂ‖ ^ 2 := by
  set P := U.1 0 0 * U.1 1 1 with hP
  set Q := U.1 0 1 * U.1 1 0 with hQ
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have h01 : ∀ a b, splitPair U (pairAmplitude s (inPort 0 φ) (inPort 1 ψ)) (0, a) (1, b)
      = ((Real.sqrt 2 : ℂ))⁻¹ * (P * (φ a * ψ b) + (s * Q) * (ψ a * φ b)) := by
    intro a b
    simp only [splitPair, pairAmplitude, inPort, Fin.sum_univ_two, ↓reduceIte, hP, hQ,
      Fin.reduceEq]
    ring
  have h10 : ∀ a b, splitPair U (pairAmplitude s (inPort 0 φ) (inPort 1 ψ)) (1, a) (0, b)
      = s * splitPair U (pairAmplitude s (inPort 0 φ) (inPort 1 ψ)) (0, b) (1, a) := by
    intro a b
    simp only [splitPair, pairAmplitude, inPort, Fin.sum_univ_two, ↓reduceIte, Fin.reduceEq]
    linear_combination (-((Real.sqrt 2 : ℂ))⁻¹ * (U.1 0 1 * U.1 1 0 * (φ a * ψ b))) * hsC
  have hsn : ‖(s : ℂ)‖ ^ 2 = 1 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hs]
  have hn : ‖((Real.sqrt 2 : ℂ))⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt zero_le_two, one_div]
  have htot : coincidenceProbability
        (splitPair U (pairAmplitude s (inPort 0 φ) (inPort 1 ψ)))
      = ∑ a, ∑ b, ‖P * (φ a * ψ b) + (s * Q) * (ψ a * φ b)‖ ^ 2 := by
    have hsym : ∑ a, ∑ b, ‖splitPair U (pairAmplitude s (inPort 0 φ) (inPort 1 ψ))
          (1, a) (0, b)‖ ^ 2
        = ∑ a, ∑ b, ‖splitPair U (pairAmplitude s (inPort 0 φ) (inPort 1 ψ))
          (0, a) (1, b)‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [h10, norm_mul, mul_pow, hsn, one_mul]
    simp only [coincidenceProbability, Finset.sum_add_distrib]
    rw [hsym, ← two_mul]
    simp only [h01, norm_mul, mul_pow, hn, ← Finset.mul_sum]
    ring
  have hPQ : P * conj (s * Q) = -(s * (transmission U * reflection U : ℝ)) := by
    have horth := column_orthonormal U 0 1
    rw [ite_eq_right zero_ne_one] at horth
    have h00 : U.1 0 0 * conj (U.1 0 0) = (transmission U : ℂ) := mul_conj_eq _
    have h01' : U.1 0 1 * conj (U.1 0 1) = (reflection U : ℂ) := by
      rw [mul_conj_eq, (norm_sq_diag_eq U).2]
    rw [map_mul, Complex.conj_ofReal, hP, hQ, map_mul, Complex.ofReal_mul, ← h00, ← h01']
    linear_combination (s * U.1 0 0 * conj (U.1 0 1)) * horth
  have hPn : ‖P‖ ^ 2 = transmission U ^ 2 := by
    rw [hP, norm_mul, mul_pow, (norm_sq_diag_eq U).1, sq (transmission U), transmission]
  have hQn : ‖(s : ℂ) * Q‖ ^ 2 = reflection U ^ 2 := by
    rw [hQ, norm_mul, mul_pow, hsn, one_mul, norm_mul, mul_pow, (norm_sq_diag_eq U).2,
      sq (reflection U), reflection]
  have hre : (P * conj (s * Q)).re = -(s * (transmission U * reflection U)) := by
    rw [hPQ, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]
  rw [htot, sum_norm_sq_add P (s * Q) hφ hψ, hPn, hQn, hre]
  ring

/-- **Two photons at a beam splitter**: the probability that both outputs detect a photon is
`T² + R² - 2 T R |⟨φ|ψ⟩|²`. -/
theorem coincidenceProbability_bosons (U : Matrix.unitaryGroup (Fin 2) ℂ)
    {φ ψ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    coincidenceProbability (splitPair U (pairAmplitude 1 (inPort 0 φ) (inPort 1 ψ)))
      = transmission U ^ 2 + reflection U ^ 2
        - 2 * transmission U * reflection U * ‖⟪φ, ψ⟫_ℂ‖ ^ 2 := by
  have h := coincidenceProbability_pair U (one_pow 2) hφ hψ
  rwa [Complex.ofReal_one, mul_one] at h

/-- **Two fermions** at a beam splitter: the sign of the interference term is the opposite. -/
theorem coincidenceProbability_fermions (U : Matrix.unitaryGroup (Fin 2) ℂ)
    {φ ψ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    coincidenceProbability (splitPair U (pairAmplitude (-1) (inPort 0 φ) (inPort 1 ψ)))
      = transmission U ^ 2 + reflection U ^ 2
        + 2 * transmission U * reflection U * ‖⟪φ, ψ⟫_ℂ‖ ^ 2 := by
  have h := coincidenceProbability_pair U (neg_one_sq (R := ℝ)) hφ hψ
  rw [Complex.ofReal_neg, Complex.ofReal_one] at h
  rw [h]
  ring

/-- The balanced splitter has `T = R = 1/2`. -/
theorem transmission_reflection_balanced :
    transmission balancedSplitter = 1 / 2 ∧ reflection balancedSplitter = 1 / 2 := by
  have h : ‖((Real.sqrt 2 : ℂ))⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt zero_le_two, one_div]
  constructor
  · simp [transmission, balancedSplitter]
  · simp [reflection, balancedSplitter]

/-- **The effect of Hong, Ou and Mandel**: two photons in the same internal state that enter a
balanced splitter by different ports never leave it by different ports. -/
theorem hong_ou_mandel {φ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1) :
    coincidenceProbability
      (splitPair balancedSplitter (pairAmplitude 1 (inPort 0 φ) (inPort 1 φ))) = 0 := by
  rw [coincidenceProbability_bosons _ hφ hφ, transmission_reflection_balanced.1,
    transmission_reflection_balanced.2, inner_self_eq_norm_sq_to_K, hφ]
  norm_num

/-- Distinguishable photons (orthogonal internal states) give coincidences with the probability
`1/2`, as classical particles. -/
theorem coincidence_balanced_orthogonal {φ ψ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1)
    (hψ : ‖ψ‖ = 1) (h : ⟪φ, ψ⟫_ℂ = 0) :
    coincidenceProbability
      (splitPair balancedSplitter (pairAmplitude 1 (inPort 0 φ) (inPort 1 ψ))) = 1 / 2 := by
  rw [coincidenceProbability_bosons _ hφ hψ, transmission_reflection_balanced.1,
    transmission_reflection_balanced.2, h, norm_zero]
  ring

/-- Two fermions in the same internal state always leave a balanced splitter by different
ports. -/
theorem coincidence_balanced_fermions {φ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1) :
    coincidenceProbability
      (splitPair balancedSplitter (pairAmplitude (-1) (inPort 0 φ) (inPort 1 φ))) = 1 := by
  rw [coincidenceProbability_fermions _ hφ hφ, transmission_reflection_balanced.1,
    transmission_reflection_balanced.2, inner_self_eq_norm_sq_to_K, hφ]
  norm_num

end PhysicsMath.Optics.QuantumOptics
