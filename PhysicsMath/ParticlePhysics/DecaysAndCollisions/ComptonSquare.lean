module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.ComptonAmplitude
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Kinematics

/-!
# The square of the amplitude of Compton scattering

The square of the amplitude, averaged over the two spin states of the incoming electron and the two
polarizations of the incoming photon and summed over those of the outgoing particles, is

`2e⁴ [y/x + x/y + 2m² (1/x - 1/y) + m⁴ (1/x - 1/y)²]`, `x = p·k`, `y = p·k'`.

The sums over the polarizations are taken as `-η_μν`, which is the sum over the two physical
polarizations by gauge invariance (`sum_physical_polarizations`).

## Physical assumptions
The free Dirac equation for the electron and the amplitude `comptonAmplitude`, an input.

## Main definitions
- `comptonSquare`, `comptonPoly`

## Main results
- `comptonSquare_eq`: **the square**
- `comptonSquare_eq_poly`: the square for momenta on the mass shell that do not add up, which the
  golden rule needs off the energy shell
- `comptonSquare_eq_physical`: the same with the two physical polarizations of each photon

## References
- O. Klein, Y. Nishina, *Über die Streuung von Strahlung durch freie Elektronen nach der neuen
  relativistischen Quantendynamik von Dirac*, Z. Phys. **52**, 853 (1929)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §5.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation
open scoped ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The square of the amplitude, averaged over the spins of the incoming electron (spinors `u`)
and the polarizations of the incoming photon, and summed over those of the outgoing particles
(spinors `u'`), with `-η_μν` for the sums over the polarizations. -/
noncomputable def comptonSquare (γ : Fin 4 → Matrix n n ℂ) (e m : ℝ) (p k k' : FourVector)
    (u' u : Fin 2 → n → ℂ) : ℝ :=
  4⁻¹ * ∑ s, ∑ t, ∑ μ, ∑ ν, metricSign μ * metricSign ν
    * normSq (comptonAmplitude γ e m p k k' (unitFour μ) (unitFour ν) (u' s) (u t))

/-- The square of the amplitude for momenta on the mass shell that need not add up,
`p + k ≠ p' + k'`, as a function of the invariants `x = p·k`, `y = p·k'`, `w = k·k'`,
`a = p·p'`, `b = k·p'`, `c = k'·p'`. -/
noncomputable def comptonPoly (e m x y w a b c : ℝ) : ℝ :=
  4⁻¹ * e ^ 4 * (((2 * x)⁻¹) ^ 2 * (32 * (m ^ 2 + x) * (a + b) - 64 * m ^ 2 * (a + b)
      - 16 * (2 * x) * a + 64 * m ^ 2 * (m ^ 2 + x))
    + (-(2 * y)⁻¹) ^ 2 * (32 * (m ^ 2 - y) * (a - c) - 64 * m ^ 2 * (a - c)
      + 16 * (2 * y) * a + 64 * m ^ 2 * (m ^ 2 - y))
    + (2 * x)⁻¹ * -(2 * y)⁻¹ * 2 * (-32 * (m ^ 2 + x - y - w) * a
      + 16 * m ^ 2 * ((m ^ 2 + x) + (m ^ 2 + x - y - w) + (m ^ 2 - y) + (a + b) + a
        + (a - c)) - 32 * m ^ 4))

/-- On the energy shell, `p + k = p' + k'`, the polynomial is
`2e⁴ [y/x + x/y + 2m² (1/x - 1/y) + m⁴ (1/x - 1/y)²]`. -/
theorem comptonPoly_onShell (e m : ℝ) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    comptonPoly e m x y (x - y) (m ^ 2 + x - y) y x
      = 2 * e ^ 4 * (y / x + x / y + 2 * m ^ 2 * (1 / x - 1 / y)
        + m ^ 4 * (1 / x - 1 / y) ^ 2) := by
  rw [comptonPoly]
  field_simp
  ring

/-! ### Traces -/

private theorem trace_two_factors (h : IsClifford γ) (hcard : Fintype.card n = 4)
    (a b : FourVector) (s t : ℝ) :
    ((slash γ a + (s : ℂ) • 1) * (slash γ b + (t : ℂ) • 1)).trace
      = ((4 * minkowski a b + 4 * s * t : ℝ) : ℂ) := by
  have h0 : ∀ c : FourVector, (slash γ c).trace = 0 := fun c => by
    simpa using (trace_prod_slash_of_odd h (l := [c]) (by simp)).1
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, trace_add, trace_smul, trace_one, hcard, h0, smul_eq_mul,
    trace_slash_mul_slash h hcard]
  push_cast
  ring

/-- The trace of the square of one diagram. -/
private theorem trace_direct (h : IsClifford γ) (hcard : Fintype.card n = 4) (m : ℝ)
    (P p p' : FourVector) :
    ∑ μ, ∑ ν, ((metricSign μ * metricSign ν : ℝ) : ℂ)
      * (slash γ (unitFour μ) * (slash γ P + (m : ℂ) • 1) * slash γ (unitFour ν)
        * (slash γ p + (m : ℂ) • 1) * slash γ (unitFour ν) * (slash γ P + (m : ℂ) • 1)
        * slash γ (unitFour μ) * (slash γ p' + (m : ℂ) • 1)).trace
      = ((32 * minkowski P p * minkowski P p' - 64 * m ^ 2 * minkowski P p'
          - 16 * (minkowski P P - m ^ 2) * minkowski p p'
          + 64 * m ^ 2 * (minkowski P P + m ^ 2 - minkowski P p) : ℝ) : ℂ) := by
  set S : Matrix n n ℂ := slash γ P + (m : ℂ) • 1 with hS
  have hC : ∀ q : FourVector, gammaContract γ (slash γ q + (m : ℂ) • 1)
      = slash γ ((-2 : ℝ) • q) + ((4 * m : ℝ) : ℂ) • 1 := by
    intro q
    rw [gammaContract_add, gammaContract_smul, gammaContract_one h, gammaContract_slash h,
      slash_smul, smul_smul, ofReal_mul, mul_comm (m : ℂ)]
    norm_num
  have hsum : ∑ μ, ∑ ν, ((metricSign μ * metricSign ν : ℝ) : ℂ)
      * (slash γ (unitFour μ) * S * slash γ (unitFour ν) * (slash γ p + (m : ℂ) • 1)
        * slash γ (unitFour ν) * S * slash γ (unitFour μ) * (slash γ p' + (m : ℂ) • 1)).trace
      = (S * gammaContract γ (slash γ p + (m : ℂ) • 1) * S
        * gammaContract γ (slash γ p' + (m : ℂ) • 1)).trace := by
    conv_rhs => rw [gammaContract.eq_def γ (slash γ p' + (m : ℂ) • 1), Matrix.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
    have h1 : (S * gammaContract γ (slash γ p + (m : ℂ) • 1) * S
        * (slash γ (unitFour μ) * (slash γ p' + (m : ℂ) • 1) * slash γ (unitFour μ))).trace
        = (slash γ (unitFour μ) * S * gammaContract γ (slash γ p + (m : ℂ) • 1) * S
          * slash γ (unitFour μ) * (slash γ p' + (m : ℂ) • 1)).trace := by
      rw [← Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [h1, gammaContract]
    simp only [Matrix.sum_mul, trace_sum, Finset.mul_sum, Matrix.mul_smul,
      Matrix.smul_mul, trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun ν _ => ?_
    push_cast
    simp only [Matrix.mul_assoc]
    ring
  have hsandwich : S * (slash γ ((-2 : ℝ) • p) + ((4 * m : ℝ) : ℂ) • 1) * S
      = slash γ ((-4 * minkowski P p + 8 * m ^ 2) • P + (2 * (minkowski P P - m ^ 2)) • p)
        + ((4 * m * (minkowski P P + m ^ 2 - minkowski P p) : ℝ) : ℂ) • 1 := by
    have h1 : slash γ P * slash γ p * slash γ P
        = ((2 * minkowski P p : ℝ) : ℂ) • slash γ P - (minkowski P P : ℂ) • slash γ p := by
      rw [eq_sub_of_add_eq (h.slash_mul_slash_add P p), Matrix.sub_mul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_assoc, h.slash_mul_self, Matrix.mul_smul, Matrix.mul_one]
    have h2 : slash γ p * slash γ P
        = ((2 * minkowski P p : ℝ) : ℂ) • 1 - slash γ P * slash γ p :=
      eq_sub_of_add_eq' (h.slash_mul_slash_add P p)
    simp only [hS, slash_smul, slash_add, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, h1, h2, h.slash_mul_self]
    push_cast
    module
  rw [hsum, hC, hC, hsandwich, trace_two_factors h hcard]
  congr 1
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The contraction over both polarizations in the interference term. -/
private theorem sum_contract_interference (h : IsClifford γ) (m : ℝ) (P p : FourVector)
    (SQ : Matrix n n ℂ) :
    ∑ ν, (metricSign ν : ℂ)
        • (gammaContract γ ((slash γ P + (m : ℂ) • 1) * slash γ (unitFour ν)
          * (slash γ p + (m : ℂ) • 1)) * SQ * slash γ (unitFour ν))
      = (-2 : ℂ) • (slash γ p * gammaContract γ (slash γ P * SQ))
    + ((4 * m : ℝ) : ℂ) • (SQ * (slash γ P + slash γ p))
    - ((2 * m ^ 2 : ℝ) : ℂ) • gammaContract γ SQ := by
  set SP : Matrix n n ℂ := slash γ P + (m : ℂ) • 1 with hSP
  set U : Matrix n n ℂ := slash γ p + (m : ℂ) • 1 with hU
  -- the contraction over `μ`
  have hC : ∀ ν, gammaContract γ (SP * slash γ (unitFour ν) * U)
      = (-2 : ℂ) • (slash γ p * slash γ (unitFour ν) * slash γ P)
        + ((4 * m * (minkowski P (unitFour ν) + minkowski p (unitFour ν)) : ℝ) : ℂ) • 1
        - ((2 * m ^ 2 : ℝ) : ℂ) • slash γ (unitFour ν) := by
    intro ν
    have hexp : SP * slash γ (unitFour ν) * U
        = slash γ P * slash γ (unitFour ν) * slash γ p
          + (m : ℂ) • (slash γ P * slash γ (unitFour ν))
          + (m : ℂ) • (slash γ (unitFour ν) * slash γ p)
          + ((m : ℂ) * m) • slash γ (unitFour ν) := by
      simp only [hSP, hU, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      module
    rw [hexp]
    simp only [gammaContract_add, gammaContract_smul, gammaContract_three_slash h,
      gammaContract_two_slash h, gammaContract_slash h, minkowski_comm (unitFour ν) p]
    push_cast
    module
  have hP : ∀ a : FourVector, ∑ ν, ((metricSign ν : ℂ) * (minkowski a (unitFour ν) : ℂ))
      • slash γ (unitFour ν) = slash γ a := by
    intro a
    rw [slash_eq_sum_unitFour a]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have : metricSign ν * (metricSign ν * a ν) = a ν := by
      have h1 := metricSign_mul_self ν
      rw [← mul_assoc, h1, one_mul]
    rw [minkowski_unitFour, ← ofReal_mul, this]
  have h1 : ∀ ν, (metricSign ν : ℂ)
      • (gammaContract γ (SP * slash γ (unitFour ν) * U) * SQ * slash γ (unitFour ν))
      = (-2 : ℂ) • (slash γ p * ((metricSign ν : ℂ)
            • (slash γ (unitFour ν) * (slash γ P * SQ) * slash γ (unitFour ν))))
        + ((4 * m : ℝ) : ℂ) • (SQ
            * (((metricSign ν : ℂ) * (minkowski P (unitFour ν) : ℂ)) • slash γ (unitFour ν)
            + ((metricSign ν : ℂ) * (minkowski p (unitFour ν) : ℂ)) • slash γ (unitFour ν)))
        - ((2 * m ^ 2 : ℝ) : ℂ) • ((metricSign ν : ℂ)
            • (slash γ (unitFour ν) * SQ * slash γ (unitFour ν))) := by
    intro ν
    rw [hC]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc]
    push_cast
    module
  rw [Finset.sum_congr rfl fun ν _ => h1 ν, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum, ← Matrix.mul_sum,
    ← Matrix.mul_sum, Finset.sum_add_distrib, hP, hP]
  rfl

/-- The trace of the interference of the two diagrams. -/
private theorem trace_interference (h : IsClifford γ) (hcard : Fintype.card n = 4) (m : ℝ)
    (P Q p p' : FourVector) :
    ∑ μ, ∑ ν, ((metricSign μ * metricSign ν : ℝ) : ℂ)
      * (slash γ (unitFour μ) * (slash γ P + (m : ℂ) • 1) * slash γ (unitFour ν)
        * (slash γ p + (m : ℂ) • 1) * slash γ (unitFour μ) * (slash γ Q + (m : ℂ) • 1)
        * slash γ (unitFour ν) * (slash γ p' + (m : ℂ) • 1)).trace
      = ((-32 * minkowski P Q * minkowski p p'
          + 16 * m ^ 2 * (minkowski p P + minkowski P Q + minkowski p Q + minkowski P p'
            + minkowski p p' + minkowski Q p') - 32 * m ^ 4 : ℝ) : ℂ) := by
  set SP : Matrix n n ℂ := slash γ P + (m : ℂ) • 1 with hSP
  set SQ : Matrix n n ℂ := slash γ Q + (m : ℂ) • 1 with hSQ
  set U : Matrix n n ℂ := slash γ p + (m : ℂ) • 1 with hU
  set V : Matrix n n ℂ := slash γ p' + (m : ℂ) • 1 with hV
  set Y : Matrix n n ℂ := (-2 : ℂ) • (slash γ p * gammaContract γ (slash γ P * SQ))
    + ((4 * m : ℝ) : ℂ) • (SQ * (slash γ P + slash γ p))
    - ((2 * m ^ 2 : ℝ) : ℂ) • gammaContract γ SQ with hY
  have hsum : ∑ ν, (metricSign ν : ℂ)
      • (gammaContract γ (SP * slash γ (unitFour ν) * U) * SQ * slash γ (unitFour ν)) = Y :=
    sum_contract_interference h m P p SQ
  have htr : ∑ μ, ∑ ν, ((metricSign μ * metricSign ν : ℝ) : ℂ)
      * (slash γ (unitFour μ) * SP * slash γ (unitFour ν) * U * slash γ (unitFour μ) * SQ
        * slash γ (unitFour ν) * V).trace = (Y * V).trace := by
    rw [Finset.sum_comm, ← hsum, Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [gammaContract]
    simp only [Matrix.smul_mul, Matrix.sum_mul, Finset.smul_sum, trace_sum, trace_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    push_cast
    simp only [Matrix.mul_assoc]
    ring
  have hYV : Y = ((4 * m : ℝ) : ℂ) • (slash γ p * slash γ P + slash γ Q * slash γ P
        + slash γ Q * slash γ p)
      + (slash γ ((-8 * minkowski P Q) • p + (4 * m ^ 2) • P + (4 * m ^ 2) • p
          + (4 * m ^ 2) • Q) + ((-8 * m ^ 3 : ℝ) : ℂ) • 1) := by
    have h1 : gammaContract γ (slash γ P * SQ)
        = ((4 * minkowski P Q : ℝ) : ℂ) • 1 - ((2 * m : ℝ) : ℂ) • slash γ P := by
      rw [hSQ, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, gammaContract_add,
        gammaContract_smul, gammaContract_two_slash h, gammaContract_slash h]
      push_cast
      module
    have h2 : gammaContract γ SQ
        = (-2 : ℂ) • slash γ Q + ((4 * m : ℝ) : ℂ) • 1 := by
      rw [hSQ, gammaContract_add, gammaContract_smul, gammaContract_one h,
        gammaContract_slash h]
      push_cast
      module
    rw [hY, h1, h2, hSQ]
    simp only [slash_add, slash_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    push_cast
    module
  have htwo : ∀ a b : FourVector, (slash γ a * slash γ b * V).trace
      = ((4 * m * minkowski a b : ℝ) : ℂ) := by
    intro a b
    rw [hV, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul,
      trace_three_slash h, trace_slash_mul_slash h hcard, zero_add, smul_eq_mul]
    push_cast
    ring
  have hsum4 : ∀ (w : FourVector) (c : ℝ), ((slash γ w + (c : ℂ) • 1) * V).trace
      = ((4 * minkowski w p' + 4 * c * m : ℝ) : ℂ) := fun w c =>
    trace_two_factors h hcard w p' c m
  rw [htr, hYV, Matrix.add_mul, trace_add, Matrix.smul_mul, trace_smul, Matrix.add_mul,
    Matrix.add_mul, trace_add, trace_add, htwo, htwo, htwo, hsum4, smul_eq_mul, ← ofReal_add,
    ← ofReal_add, ← ofReal_mul, ← ofReal_add]
  congr 1
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    minkowski_comm Q P, minkowski_comm Q p]
  ring

/-! ### The square -/

variable {m e : ℝ} {p p' k k' : FourVector} {u u' : Fin 2 → n → ℂ}

/-- The spin sum of one square of the amplitude, with the traces of the two diagrams and their
interference. -/
private theorem sum_spins_normSq (h : IsGammaFamily γ)
    (hu : spinSum γ u = slash γ p + (m : ℂ) • 1) (hu' : spinSum γ u' = slash γ p' + (m : ℂ) • 1)
    (ε' ε : FourVector) :
    ∑ s, ∑ t, ((normSq (comptonAmplitude γ e m p k k' ε' ε (u' s) (u t)) : ℝ) : ℂ)
      = ((e ^ 4 : ℝ) : ℂ)
        * ((((2 * minkowski p k)⁻¹ : ℝ) : ℂ)
            • (slash γ ε' * (slash γ (p + k) + (m : ℂ) • 1) * slash γ ε)
          + ((-(2 * minkowski p k')⁻¹ : ℝ) : ℂ)
            • (slash γ ε * (slash γ (p - k') + (m : ℂ) • 1) * slash γ ε')
          |> fun O => O * (slash γ p + (m : ℂ) • 1) * diracAdjoint γ O
            * (slash γ p' + (m : ℂ) • 1)).trace := by
  set O : Matrix n n ℂ := (((2 * minkowski p k)⁻¹ : ℝ) : ℂ)
      • (slash γ ε' * (slash γ (p + k) + (m : ℂ) • 1) * slash γ ε)
    + ((-(2 * minkowski p k')⁻¹ : ℝ) : ℂ)
      • (slash γ ε * (slash γ (p - k') + (m : ℂ) • 1) * slash γ ε') with hO
  have hamp : ∀ a b : n → ℂ, comptonAmplitude γ e m p k k' ε' ε a b
      = ((e ^ 2 : ℝ) : ℂ) * diracBar γ a O b := by
    intro a b
    rw [comptonAmplitude, comptonTermS, comptonTermU, hO]
    congr 1
    simp only [diracBar, Matrix.mul_add, Matrix.mul_smul, add_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, ofReal_neg]
    ring
  have h1 : ∀ a b : n → ℂ, ((normSq (comptonAmplitude γ e m p k k' ε' ε a b) : ℝ) : ℂ)
      = ((e ^ 4 : ℝ) : ℂ) * (diracBar γ a O b * conj (diracBar γ a O b)) := by
    intro a b
    rw [← mul_conj, hamp, map_mul, conj_ofReal]
    push_cast
    ring
  simp only [h1, ← Finset.mul_sum]
  rw [sum_diracBar_mul_star h, hu, hu']

/-- The spin sum for unit polarizations: the two squares and the interference. -/
private theorem sum_spins_normSq_unitFour (h : IsGammaFamily γ)
    (hu : spinSum γ u = slash γ p + (m : ℂ) • 1) (hu' : spinSum γ u' = slash γ p' + (m : ℂ) • 1)
    (μ ν : Fin 4) :
    ∑ s, ∑ t,
      ((normSq (comptonAmplitude γ e m p k k' (unitFour μ) (unitFour ν) (u' s) (u t)) : ℝ) : ℂ)
      = ((e ^ 4 : ℝ) : ℂ) * ((((2 * minkowski p k)⁻¹ ^ 2 : ℝ) : ℂ)
          * (slash γ (unitFour μ) * (slash γ (p + k) + (m : ℂ) • 1) * slash γ (unitFour ν)
            * (slash γ p + (m : ℂ) • 1) * slash γ (unitFour ν) * (slash γ (p + k) + (m : ℂ) • 1)
            * slash γ (unitFour μ) * (slash γ p' + (m : ℂ) • 1)).trace
        + (((-(2 * minkowski p k')⁻¹) ^ 2 : ℝ) : ℂ)
          * (slash γ (unitFour ν) * (slash γ (p - k') + (m : ℂ) • 1) * slash γ (unitFour μ)
            * (slash γ p + (m : ℂ) • 1) * slash γ (unitFour μ) * (slash γ (p - k') + (m : ℂ) • 1)
            * slash γ (unitFour ν) * (slash γ p' + (m : ℂ) • 1)).trace
        + (((2 * minkowski p k)⁻¹ * -(2 * minkowski p k')⁻¹ : ℝ) : ℂ)
          * ((slash γ (unitFour μ) * (slash γ (p + k) + (m : ℂ) • 1) * slash γ (unitFour ν)
            * (slash γ p + (m : ℂ) • 1) * slash γ (unitFour μ) * (slash γ (p - k') + (m : ℂ) • 1)
            * slash γ (unitFour ν) * (slash γ p' + (m : ℂ) • 1)).trace
          + (slash γ (unitFour ν) * (slash γ (p - k') + (m : ℂ) • 1) * slash γ (unitFour μ)
            * (slash γ p + (m : ℂ) • 1) * slash γ (unitFour ν) * (slash γ (p + k) + (m : ℂ) • 1)
            * slash γ (unitFour μ) * (slash γ p' + (m : ℂ) • 1)).trace)) := by
  have hS : ∀ q : FourVector, diracAdjoint γ (slash γ q + (m : ℂ) • 1)
      = slash γ q + (m : ℂ) • 1 := fun q => by
    rw [diracAdjoint_add, diracAdjoint_slash h, diracAdjoint_smul,
      diracAdjoint_one h.toIsClifford]
  have hadj : ∀ a q b : FourVector,
      diracAdjoint γ (slash γ a * (slash γ q + (m : ℂ) • 1) * slash γ b)
        = slash γ b * (slash γ q + (m : ℂ) • 1) * slash γ a := fun a q b => by
    rw [diracAdjoint_mul h.toIsClifford, diracAdjoint_mul h.toIsClifford, diracAdjoint_slash h,
      diracAdjoint_slash h, hS, Matrix.mul_assoc]
  have hbil : ∀ (a b : ℝ) (X Y X' Y' U V : Matrix n n ℂ),
      (((a : ℂ) • X + (b : ℂ) • Y) * U * ((a : ℂ) • X' + (b : ℂ) • Y') * V).trace
        = ((a ^ 2 : ℝ) : ℂ) * (X * U * X' * V).trace
          + ((b ^ 2 : ℝ) : ℂ) * (Y * U * Y' * V).trace
          + ((a * b : ℝ) : ℂ) * ((X * U * Y' * V).trace + (Y * U * X' * V).trace) := by
    intro a b X Y X' Y' U V
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      trace_add, trace_smul, smul_eq_mul]
    push_cast
    ring
  rw [sum_spins_normSq h hu hu']
  simp only [diracAdjoint_add, diracAdjoint_smul, hadj]
  rw [hbil]
  simp only [Matrix.mul_assoc]

/-- The square of the amplitude for momenta on the mass shell, whether or not they add up. -/
theorem comptonSquare_eq_poly (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (hp : minkowski p p = m ^ 2) (hk : minkowski k k = 0)
    (hk' : minkowski k' k' = 0) (hu : spinSum γ u = slash γ p + (m : ℂ) • 1)
    (hu' : spinSum γ u' = slash γ p' + (m : ℂ) • 1) :
    comptonSquare γ e m p k k' u' u
      = comptonPoly e m (minkowski p k) (minkowski p k') (minkowski k k') (minkowski p p')
        (minkowski k p') (minkowski k' p') := by
  set x := minkowski p k with hx
  set y := minkowski p k' with hy
  set A : ℝ := (2 * x)⁻¹ with hA
  set B : ℝ := -(2 * y)⁻¹ with hB
  set P := p + k with hP
  set Q := p - k' with hQ
  have hexp := fun μ ν => sum_spins_normSq_unitFour (k := k) (k' := k') (e := e) h hu hu' μ ν
  simp only [← hx, ← hy, ← hA, ← hB, ← hP, ← hQ] at hexp
  have hswap : ∀ F : Fin 4 → Fin 4 → ℂ,
      ∑ μ, ∑ ν, ((metricSign μ * metricSign ν : ℝ) : ℂ) * F ν μ
        = ∑ μ, ∑ ν, ((metricSign μ * metricSign ν : ℝ) : ℂ) * F μ ν := by
    intro F
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [mul_comm
      (metricSign ν)]
  have htotal : ((comptonSquare γ e m p k k' u' u : ℝ) : ℂ)
      = 4⁻¹ * ∑ μ, ∑ ν, ((metricSign μ * metricSign ν : ℝ) : ℂ)
        * ∑ s, ∑ t,
          ((normSq (comptonAmplitude γ e m p k k' (unitFour μ) (unitFour ν) (u' s) (u t)) : ℝ)
            : ℂ) := by
    have hcomm : ∀ f : Fin 2 → Fin 2 → Fin 4 → Fin 4 → ℂ,
        ∑ s, ∑ t, ∑ μ, ∑ ν, f s t μ ν = ∑ μ, ∑ ν, ∑ s, ∑ t, f s t μ ν := fun f => by
      simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))
        (t := (Finset.univ : Finset (Fin 4)))]
    rw [comptonSquare]
    simp only [ofReal_mul, ofReal_sum, ofReal_inv, ofReal_ofNat, hcomm, Finset.mul_sum]
  have key : ((comptonSquare γ e m p k k' u' u : ℝ) : ℂ)
      = ((4⁻¹ * e ^ 4 * (A ^ 2 * (32 * minkowski P p * minkowski P p'
            - 64 * m ^ 2 * minkowski P p' - 16 * (minkowski P P - m ^ 2) * minkowski p p'
            + 64 * m ^ 2 * (minkowski P P + m ^ 2 - minkowski P p))
          + B ^ 2 * (32 * minkowski Q p * minkowski Q p'
            - 64 * m ^ 2 * minkowski Q p' - 16 * (minkowski Q Q - m ^ 2) * minkowski p p'
            + 64 * m ^ 2 * (minkowski Q Q + m ^ 2 - minkowski Q p))
          + A * B * ((-32 * minkowski P Q * minkowski p p'
              + 16 * m ^ 2 * (minkowski p P + minkowski P Q + minkowski p Q + minkowski P p'
                + minkowski p p' + minkowski Q p') - 32 * m ^ 4)
            + (-32 * minkowski Q P * minkowski p p'
              + 16 * m ^ 2 * (minkowski p Q + minkowski Q P + minkowski p P + minkowski Q p'
                + minkowski p p' + minkowski P p') - 32 * m ^ 4))) : ℝ) : ℂ) := by
    have h1 := trace_direct h.toIsClifford hcard m P p p'
    have h2 := trace_direct h.toIsClifford hcard m Q p p'
    have h3 := trace_interference h.toIsClifford hcard m P Q p p'
    have h4 := trace_interference h.toIsClifford hcard m Q P p p'
    rw [← hswap] at h2 h4
    rw [htotal]
    simp only [hexp]
    push_cast at h1 h2 h3 h4 ⊢
    rw [← h1, ← h2, ← h3, ← h4]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    ring
  rw [ofReal_injective key]
  have c1 : minkowski k p = x := minkowski_comm _ _
  have c2 : minkowski k' p = y := minkowski_comm _ _
  have c3 : minkowski k' k = minkowski k k' := minkowski_comm _ _
  simp only [comptonPoly, hP, hQ, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    hp, hk, hk', ← hx, ← hy, c1, c2, c3, hA, hB]
  ring

/-- **The square of the amplitude of Compton scattering**, averaged over the initial and summed
over the final spins and polarizations: `2e⁴ [y/x + x/y + 2m² (1/x - 1/y) + m⁴ (1/x - 1/y)²]`
with `x = p·k` and `y = p·k'`. -/
theorem comptonSquare_eq (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (hp : minkowski p p = m ^ 2) (hp' : minkowski p' p' = m ^ 2) (hk : minkowski k k = 0)
    (hk' : minkowski k' k' = 0) (hmom : p + k = p' + k') (hpk : minkowski p k ≠ 0)
    (hpk' : minkowski p k' ≠ 0) (hu : spinSum γ u = slash γ p + (m : ℂ) • 1)
    (hu' : spinSum γ u' = slash γ p' + (m : ℂ) • 1) :
    comptonSquare γ e m p k k' u' u
      = 2 * e ^ 4 * (minkowski p k' / minkowski p k + minkowski p k / minkowski p k'
        + 2 * m ^ 2 * (1 / minkowski p k - 1 / minkowski p k')
        + m ^ 4 * (1 / minkowski p k - 1 / minkowski p k') ^ 2) := by
  obtain ⟨e1, e2, e3⟩ := compton_minkowski hp hp' hk hk' hmom
  have e4 : minkowski p p' = m ^ 2 + minkowski p k - minkowski p k' := by
    have : p' = p + k - k' := by rw [hmom, add_sub_cancel_right]
    rw [this, map_sub, map_add, hp]
  have c3 : minkowski k p' = minkowski p k' := by rw [minkowski_comm, e1]
  have c4 : minkowski k' p' = minkowski p k := by rw [minkowski_comm, e2]
  rw [comptonSquare_eq_poly h hcard hp hk hk' hu hu', e3, e4, c3, c4,
    comptonPoly_onShell e m hpk hpk']

/-- The square with the two physical polarizations of each photon: the same. -/
theorem comptonSquare_eq_physical (h : IsGammaFamily γ) (hp : minkowski p p = m ^ 2)
    (hp' : minkowski p' p' = m ^ 2) (hk : minkowski k k = 0) (hk' : minkowski k' k' = 0)
    (hmom : p + k = p' + k') (hpk : minkowski p k ≠ 0) (hpk' : minkowski p k' ≠ 0)
    (hu : ∀ t, slash γ p *ᵥ u t = (m : ℂ) • u t)
    (hu' : ∀ s, slash γ p' *ᵥ u' s = (m : ℂ) • u' s) {ε ε' : Fin 2 → FourVector}
    (hε : ∀ i j, minkowski (ε i) (ε j) = if i = j then -1 else 0)
    (hε' : ∀ i j, minkowski (ε' i) (ε' j) = if i = j then -1 else 0)
    (htr : ∀ i, minkowski (ε i) k = 0) (htr' : ∀ i, minkowski (ε' i) k' = 0) :
    comptonSquare γ e m p k k' u' u
      = 4⁻¹ * ∑ s, ∑ t, ∑ i, ∑ j,
        normSq (comptonAmplitude γ e m p k k' (ε' i) (ε j) (u' s) (u t)) := by
  rw [comptonSquare]
  congr 1
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
    (sum_physical_polarizations h hp hp' hk hk' hmom hpk hpk' (hu t) (hu' s) hε hε' htr
      htr').symm

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
