module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Contractions
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.MuonPairs
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.NeutrinoElectron

/-!
# The amplitudes of Møller and Bhabha scattering

For two electrons, or an electron and a positron, there are two ways for one photon to be
exchanged, and the two amplitudes are subtracted. With the mass of the electron neglected,

`¼ ∑ |amp|² = 2e⁴ [(s² + u²)/t² + 2s²/(tu) + (s² + t²)/u²]` (Møller),
`¼ ∑ |amp|² = 2e⁴ [(s² + u²)/t² + 2u²/(st) + (u² + t²)/s²]` (Bhabha),

and the second follows from the first by exchanging `s` and `u`. At `90°` the difference of the
two exchanges gives `36 e⁴` for two electrons; their sum would give `4 e⁴`.

## Physical assumptions
The free Dirac equation; the amplitude `exchangeAmplitude` with its relative minus sign, the sign
of the exchange of two fermions, an input.

## Main definitions
- `exchangeAmplitude γ x y u₁ u₂ u₃ u₄`
- `mollerForm s t u`, `bhabhaForm s t u`

## Main results
- `sum_normSq_exchangeAmplitude`: the sum over all spins
- `sum_mollerAmplitude`, `sum_bhabhaAmplitude`: the two formulas
- `bhabhaForm_eq_mollerForm`: **crossing**
- `mollerForm_right_angle`, `sumForm_right_angle`: `36` against `4` at `90°`

## References
- C. Møller, *Zur Theorie des Durchgangs schneller Elektronen durch Materie*, Ann. Phys. **406**,
  531 (1932)
- H. J. Bhabha, *The scattering of positrons by electrons with exchange on Dirac's theory of the
  positron*, Proc. R. Soc. Lond. A **154**, 195 (1936)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation
open scoped ComplexConjugate

variable {m : Type*} [Fintype m] [DecidableEq m] {γ : Fin 4 → Matrix m m ℂ}

/-- The difference of the two exchanges: `x [ū₃ γ^α u₁][ū₄ γ_α u₂] - y [ū₄ γ^α u₁][ū₃ γ_α u₂]`,
where `x`, `y` are the propagators times `e²`. -/
noncomputable def exchangeAmplitude (γ : Fin 4 → Matrix m m ℂ) (x y : ℝ)
    (u₁ u₂ u₃ u₄ : m → ℂ) : ℂ :=
  photonAmplitude γ x u₃ u₁ u₄ u₂ - photonAmplitude γ y u₄ u₁ u₃ u₂

private theorem sum_reorder (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := by
  simp only [Fin.sum_univ_two]
  ring

/-- The square of one exchange, summed over the spins. -/
private theorem sum_normSq_exchange (h : IsGammaFamily γ) (hcard : Fintype.card m = 4)
    {k₁ k₂ k₃ k₄ : Momentum} {u₁ u₂ u₃ u₄ : Fin 2 → m → ℂ}
    (h₁ : IsSpinorPair γ 0 (fourMomentum 0 k₁) u₁)
    (h₂ : IsSpinorPair γ 0 (fourMomentum 0 k₂) u₂)
    (h₃ : IsSpinorPair γ 0 (fourMomentum 0 k₃) u₃)
    (h₄ : IsSpinorPair γ 0 (fourMomentum 0 k₄) u₄) :
    ∑ a, ∑ b, ∑ c, ∑ d, normSq (photonAmplitude γ 1 (u₃ c) (u₁ a) (u₄ d) (u₂ b))
      = 32 * (minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₄)
          * minkowski (fourMomentum 0 k₃) (fourMomentum 0 k₂)
        + minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₂)
          * minkowski (fourMomentum 0 k₃) (fourMomentum 0 k₄)) := by
  have e : ∀ {k : Momentum} {u : Fin 2 → m → ℂ}, IsSpinorPair γ 0 (fourMomentum 0 k) u →
      spinSum γ u = slash γ (fourMomentum 0 k) := fun hu => by
    rw [spinSum_fourMomentum h hcard (by rfl) hu, ofReal_zero, zero_smul, add_zero]
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = fourMomentum 0 k₁ := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a, a = fourMomentum 0 k₂ := ⟨_, rfl⟩
  obtain ⟨a₃, ha₃⟩ : ∃ a, a = fourMomentum 0 k₃ := ⟨_, rfl⟩
  obtain ⟨a₄, ha₄⟩ : ∃ a, a = fourMomentum 0 k₄ := ⟨_, rfl⟩
  apply ofReal_injective
  rw [← ha₁, ← ha₂, ← ha₃, ← ha₄, sum_reorder]
  simp only [photonAmplitude, ofReal_one, one_mul]
  rw [sum_normSq_current_mul_current h]
  have hv := contract_vector a₁ a₃ a₄ a₂ 0
  simp only [ofReal_zero, neg_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at hv
  rw [← hv]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  have hg : ∀ μ : Fin 4, γ μ = (metricSign μ : ℂ) • slash γ (unitFour μ) := fun μ => by
    rw [gamma_eq_smul_slash (γ := γ) μ, unitFour]
  have hm : ∀ ν : Fin 4, (metricSign ν : ℂ) * metricSign ν = 1 := fun ν => by
    rw [← ofReal_mul, show metricSign ν * metricSign ν = 1 by
      fin_cases ν <;> simp [metricSign], ofReal_one]
  have tr : ∀ x y : FourVector, (γ α * slash γ x * γ β * slash γ y).trace
      = ((metricSign α * metricSign β : ℝ) : ℂ)
        * ((4 * (minkowski (unitFour α) x * minkowski (unitFour β) y
          - minkowski (unitFour α) (unitFour β) * minkowski x y
          + minkowski (unitFour α) y * minkowski x (unitFour β)) : ℝ) : ℂ) := by
    intro x y
    have h1 := trace_vector_current h.toIsClifford hcard (unitFour α) (unitFour β) x y 0 0
    simp only [zero_smul, add_zero, mul_zero, zero_mul] at h1
    rw [hg α, hg β, ← h1]
    simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, ofReal_mul]
    ring
  rw [diracAdjoint_gamma h, e h₁, e h₂, e h₃, e h₄, ← ha₁, ← ha₂, ← ha₃, ← ha₄, tr, tr,
    ofReal_mul]
  linear_combination ((metricSign α : ℂ) * metricSign β
    * ((4 * (minkowski (unitFour α) a₁ * minkowski (unitFour β) a₃
      - minkowski (unitFour α) (unitFour β) * minkowski a₁ a₃
      + minkowski (unitFour α) a₃ * minkowski a₁ (unitFour β)) : ℝ) : ℂ)
    * ((4 * (minkowski (unitFour α) a₂ * minkowski (unitFour β) a₄
      - minkowski (unitFour α) (unitFour β) * minkowski a₂ a₄
      + minkowski (unitFour α) a₄ * minkowski a₂ (unitFour β)) : ℝ) : ℂ))
    * ((metricSign β : ℂ) * metricSign β * hm α + hm β)

/-- The contraction of the two exchanges. -/
private theorem contract_interference (h : IsClifford γ) (hcard : Fintype.card m = 4)
    (a b c d : FourVector) :
    ∑ α, ∑ β, ((metricSign α * metricSign β : ℝ) : ℂ)
        * (γ β * slash γ c * γ α * slash γ a * (γ β * slash γ d * γ α) * slash γ b).trace
      = ((-32 * (minkowski a b * minkowski c d) : ℝ) : ℂ) := by
  have hg : ∀ μ : Fin 4, γ μ = (metricSign μ : ℂ) • slash γ (unitFour μ) := fun μ => by
    rw [gamma_eq_smul_slash (γ := γ) μ, unitFour]
  have hm : ∀ ν : Fin 4, (metricSign ν : ℂ) * metricSign ν = 1 := fun ν => by
    rw [← ofReal_mul, show metricSign ν * metricSign ν = 1 by
      fin_cases ν <;> simp [metricSign], ofReal_one]
  have h1 : ∀ α β : Fin 4, ((metricSign α * metricSign β : ℝ) : ℂ)
        * (γ β * slash γ c * γ α * slash γ a * (γ β * slash γ d * γ α) * slash γ b).trace
      = (metricSign β : ℂ) * (slash γ (unitFour β) * slash γ c
        * ((metricSign α : ℂ) • (slash γ (unitFour α)
          * (slash γ a * slash γ (unitFour β) * slash γ d) * slash γ (unitFour α)))
        * slash γ b).trace := by
    intro α β
    rw [hg α, hg β]
    simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_assoc,
      ofReal_mul]
    linear_combination ((metricSign β : ℂ) * metricSign α
      * (slash γ (unitFour β) * (slash γ c * (slash γ (unitFour α) * (slash γ a
        * (slash γ (unitFour β) * (slash γ d * (slash γ (unitFour α) * slash γ b))))))).trace)
      * ((metricSign β : ℂ) * metricSign β * hm α + hm β)
  have h2 : ∀ β : Fin 4, ∑ α, ((metricSign α * metricSign β : ℝ) : ℂ)
        * (γ β * slash γ c * γ α * slash γ a * (γ β * slash γ d * γ α) * slash γ b).trace
      = (-2 : ℂ) * ((metricSign β : ℂ) * (slash γ (unitFour β) * (slash γ c * slash γ d)
        * slash γ (unitFour β) * (slash γ a * slash γ b)).trace) := by
    intro β
    have h3 := gammaContract_three_slash h a (unitFour β) d
    rw [gammaContract] at h3
    simp only [h1]
    rw [← Finset.mul_sum, ← trace_sum, ← Finset.sum_mul, ← Matrix.mul_sum, h3]
    simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc]
    ring
  rw [Finset.sum_comm]
  simp only [h2]
  have h4 := gammaContract_two_slash h c d
  rw [gammaContract] at h4
  have h5 : ∑ β, (metricSign β : ℂ) * (slash γ (unitFour β) * (slash γ c * slash γ d)
        * slash γ (unitFour β) * (slash γ a * slash γ b)).trace
      = (((4 * minkowski c d : ℝ) : ℂ) • (1 : Matrix m m ℂ) * (slash γ a * slash γ b)).trace := by
    rw [← h4, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [← Finset.mul_sum, h5, Matrix.smul_mul, Matrix.one_mul, trace_smul,
    trace_slash_mul_slash h hcard, smul_eq_mul]
  push_cast
  ring

/-- The interference of the two exchanges, summed over the spins. -/
private theorem sum_interference (h : IsGammaFamily γ) (hcard : Fintype.card m = 4)
    {k₁ k₂ k₃ k₄ : Momentum} {u₁ u₂ u₃ u₄ : Fin 2 → m → ℂ}
    (h₁ : IsSpinorPair γ 0 (fourMomentum 0 k₁) u₁)
    (h₂ : IsSpinorPair γ 0 (fourMomentum 0 k₂) u₂)
    (h₃ : IsSpinorPair γ 0 (fourMomentum 0 k₃) u₃)
    (h₄ : IsSpinorPair γ 0 (fourMomentum 0 k₄) u₄) :
    ∑ a, ∑ b, ∑ c, ∑ d, photonAmplitude γ 1 (u₃ c) (u₁ a) (u₄ d) (u₂ b)
        * conj (photonAmplitude γ 1 (u₄ d) (u₁ a) (u₃ c) (u₂ b))
      = ((-32 * (minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₂)
          * minkowski (fourMomentum 0 k₃) (fourMomentum 0 k₄)) : ℝ) : ℂ) := by
  have e : ∀ {k : Momentum} {u : Fin 2 → m → ℂ}, IsSpinorPair γ 0 (fourMomentum 0 k) u →
      spinSum γ u = slash γ (fourMomentum 0 k) := fun hu => by
    rw [spinSum_fourMomentum h hcard (by rfl) hu, ofReal_zero, zero_smul, add_zero]
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = fourMomentum 0 k₁ := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a, a = fourMomentum 0 k₂ := ⟨_, rfl⟩
  obtain ⟨a₃, ha₃⟩ : ∃ a, a = fourMomentum 0 k₃ := ⟨_, rfl⟩
  obtain ⟨a₄, ha₄⟩ : ∃ a, a = fourMomentum 0 k₄ := ⟨_, rfl⟩
  rw [← ha₁, ← ha₂, ← ha₃, ← ha₄, ← contract_interference h.toIsClifford hcard a₁ a₂ a₃ a₄]
  -- expand both amplitudes
  have hexp : ∀ a b c d, photonAmplitude γ 1 (u₃ c) (u₁ a) (u₄ d) (u₂ b)
        * conj (photonAmplitude γ 1 (u₄ d) (u₁ a) (u₃ c) (u₂ b))
      = ∑ α, ∑ β, ((metricSign α * metricSign β : ℝ) : ℂ)
        * ((diracBar γ (u₂ b) (γ β) (u₃ c) * diracBar γ (u₃ c) (γ α) (u₁ a))
          * (diracBar γ (u₁ a) (γ β) (u₄ d) * diracBar γ (u₄ d) (γ α) (u₂ b))) := by
    intro a b c d
    simp only [photonAmplitude, ofReal_one, one_mul, map_sum, map_mul, conj_ofReal,
      conj_diracBar h, diracAdjoint_gamma h]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [ofReal_mul]
    ring
  have hswap : ∀ f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 4 → Fin 4 → ℂ,
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ α, ∑ β, f a b c d α β
        = ∑ α, ∑ β, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d α β := fun f => by
    simp only [Fin.sum_univ_two, ← Finset.sum_add_distrib]
  simp only [hexp]
  rw [hswap]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  have hcd : ∀ a b, ∑ c, diracBar γ (u₂ b) (γ β) (u₃ c) * diracBar γ (u₃ c) (γ α) (u₁ a)
      = diracBar γ (u₂ b) (γ β * slash γ a₃ * γ α) (u₁ a) := fun a b => by
    rw [sum_diracBar_mul_diracBar, e h₃, ← ha₃]
  have hdd : ∀ a b, ∑ d, diracBar γ (u₁ a) (γ β) (u₄ d) * diracBar γ (u₄ d) (γ α) (u₂ b)
      = diracBar γ (u₁ a) (γ β * slash γ a₄ * γ α) (u₂ b) := fun a b => by
    rw [sum_diracBar_mul_diracBar, e h₄, ← ha₄]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  simp only [hcd, hdd]
  rw [Finset.sum_comm]
  simp only [sum_diracBar_mul_diracBar]
  rw [sum_diracBar_self, e h₁, e h₂, ← ha₁, ← ha₂]

/-- **The sum over all spins of the square of the two exchanges**, the four spinors belonging to
the momenta `k₁, …, k₄` of particles without mass. -/
theorem sum_normSq_exchangeAmplitude (h : IsGammaFamily γ) (hcard : Fintype.card m = 4)
    (x y : ℝ) {k₁ k₂ k₃ k₄ : Momentum} {u₁ u₂ u₃ u₄ : Fin 2 → m → ℂ}
    (h₁ : IsSpinorPair γ 0 (fourMomentum 0 k₁) u₁)
    (h₂ : IsSpinorPair γ 0 (fourMomentum 0 k₂) u₂)
    (h₃ : IsSpinorPair γ 0 (fourMomentum 0 k₃) u₃)
    (h₄ : IsSpinorPair γ 0 (fourMomentum 0 k₄) u₄) :
    ∑ a, ∑ b, ∑ c, ∑ d, normSq (exchangeAmplitude γ x y (u₁ a) (u₂ b) (u₃ c) (u₄ d))
      = 32 * (x ^ 2 * (minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₄)
            * minkowski (fourMomentum 0 k₃) (fourMomentum 0 k₂)
          + minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₂)
            * minkowski (fourMomentum 0 k₃) (fourMomentum 0 k₄))
        + y ^ 2 * (minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₃)
            * minkowski (fourMomentum 0 k₄) (fourMomentum 0 k₂)
          + minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₂)
            * minkowski (fourMomentum 0 k₄) (fourMomentum 0 k₃))
        + 2 * x * y * (minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₂)
            * minkowski (fourMomentum 0 k₃) (fourMomentum 0 k₄))) := by
  have hx : ∀ (g : ℝ) (p q r s : m → ℂ),
      photonAmplitude γ g p q r s = (g : ℂ) * photonAmplitude γ 1 p q r s := by
    intro g p q r s
    simp only [photonAmplitude, ofReal_one, one_mul]
  have hsplit : ∀ z w : ℂ, normSq ((x : ℂ) * z - (y : ℂ) * w)
      = x ^ 2 * normSq z + y ^ 2 * normSq w - 2 * x * y * (z * conj w).re := by
    intro z w
    rw [normSq_sub, normSq_mul, normSq_mul, normSq_ofReal, normSq_ofReal, map_mul, conj_ofReal,
      mul_mul_mul_comm, ← ofReal_mul, re_ofReal_mul]
    ring
  have hN1 := sum_normSq_exchange h hcard h₁ h₂ h₃ h₄
  have hN2 : ∑ a, ∑ b, ∑ c, ∑ d, normSq (photonAmplitude γ 1 (u₄ d) (u₁ a) (u₃ c) (u₂ b))
      = 32 * (minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₃)
          * minkowski (fourMomentum 0 k₄) (fourMomentum 0 k₂)
        + minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₂)
          * minkowski (fourMomentum 0 k₄) (fourMomentum 0 k₃)) := by
    rw [← sum_normSq_exchange h hcard h₁ h₂ h₄ h₃]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have hI : ∑ a, ∑ b, ∑ c, ∑ d, (photonAmplitude γ 1 (u₃ c) (u₁ a) (u₄ d) (u₂ b)
        * conj (photonAmplitude γ 1 (u₄ d) (u₁ a) (u₃ c) (u₂ b))).re
      = -32 * (minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₂)
          * minkowski (fourMomentum 0 k₃) (fourMomentum 0 k₄)) := by
    simp only [← re_sum]
    rw [sum_interference h hcard h₁ h₂ h₃ h₄, ofReal_re]
  simp only [exchangeAmplitude, hx x, hx y, hsplit, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hN1, hN2, hI]
  ring

/-! ### The formulas of Møller and Bhabha -/

/-- `2 [(s² + u²)/t² + 2s²/(tu) + (s² + t²)/u²]`. -/
noncomputable def mollerForm (s t u : ℝ) : ℝ :=
  2 * ((s ^ 2 + u ^ 2) / t ^ 2 + 2 * s ^ 2 / (t * u) + (s ^ 2 + t ^ 2) / u ^ 2)

/-- `2 [(s² + u²)/t² + 2u²/(st) + (u² + t²)/s²]`. -/
noncomputable def bhabhaForm (s t u : ℝ) : ℝ :=
  2 * ((s ^ 2 + u ^ 2) / t ^ 2 + 2 * u ^ 2 / (s * t) + (u ^ 2 + t ^ 2) / s ^ 2)

/-- **Crossing**: Bhabha's formula is Møller's with `s` and `u` exchanged. -/
theorem bhabhaForm_eq_mollerForm (s t u : ℝ) : bhabhaForm s t u = mollerForm u t s := by
  simp only [bhabhaForm, mollerForm]
  ring

/-- **At `90°`**, where `t = u = -s/2`, two electrons give `36 e⁴` … -/
theorem mollerForm_right_angle {s : ℝ} (hs : s ≠ 0) :
    mollerForm s (-s / 2) (-s / 2) = 36 := by
  rw [mollerForm]
  field_simp
  ring

/-- … whereas the sum of the two exchanges would give `4 e⁴`. -/
theorem sumForm_right_angle {s : ℝ} (hs : s ≠ 0) :
    2 * ((s ^ 2 + (-s / 2) ^ 2) / (-s / 2) ^ 2 - 2 * s ^ 2 / ((-s / 2) * (-s / 2))
      + (s ^ 2 + (-s / 2) ^ 2) / (-s / 2) ^ 2) = 4 := by
  field_simp
  ring

/-- **Møller's formula**: `k₁, k₂` and `k₃, k₄` are the momenta of the
electrons before and after, with `s = 2 k₁·k₂ = 2 k₃·k₄`, `t = -2 k₁·k₃ = -2 k₄·k₂`,
`u = -2 k₁·k₄ = -2 k₃·k₂` for their four-momenta. -/
theorem sum_mollerAmplitude (h : IsGammaFamily γ) (hcard : Fintype.card m = 4) (e : ℝ)
    {k₁ k₂ k₃ k₄ : Momentum} {s t u : ℝ} (ht : t ≠ 0) (hu : u ≠ 0)
    (h12 : minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₂) = s / 2)
    (h34 : minkowski (fourMomentum 0 k₃) (fourMomentum 0 k₄) = s / 2)
    (h13 : minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₃) = -t / 2)
    (h24 : minkowski (fourMomentum 0 k₄) (fourMomentum 0 k₂) = -t / 2)
    (h14 : minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₄) = -u / 2)
    (h23 : minkowski (fourMomentum 0 k₃) (fourMomentum 0 k₂) = -u / 2)
    {u₁ u₂ u₃ u₄ : Fin 2 → m → ℂ} (h₁ : IsSpinorPair γ 0 (fourMomentum 0 k₁) u₁)
    (h₂ : IsSpinorPair γ 0 (fourMomentum 0 k₂) u₂)
    (h₃ : IsSpinorPair γ 0 (fourMomentum 0 k₃) u₃) (h₄ : IsSpinorPair γ 0 (fourMomentum 0 k₄) u₄) :
    4⁻¹ * ∑ a, ∑ b, ∑ c, ∑ d,
        normSq (exchangeAmplitude γ (e ^ 2 / t) (e ^ 2 / u) (u₁ a) (u₂ b) (u₃ c) (u₄ d))
      = e ^ 4 * mollerForm s t u := by
  have h43 := (minkowski_comm (fourMomentum 0 k₄) (fourMomentum 0 k₃)).trans h34
  rw [sum_normSq_exchangeAmplitude h hcard _ _ h₁ h₂ h₃ h₄]
  simp only [h12, h34, h43, h13, h14, h23, h24, mollerForm]
  field_simp
  ring

/-- **Bhabha's formula**: `k₁`, `k₃` are the momenta of the electron, `k₂`, `k₄` those of the
positron; `v₂`, `v₄` are the spinors of the positron. -/
theorem sum_bhabhaAmplitude (h : IsGammaFamily γ) (hcard : Fintype.card m = 4) (e : ℝ)
    {k₁ k₂ k₃ k₄ : Momentum} {s t u : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (h12 : minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₂) = s / 2)
    (h34 : minkowski (fourMomentum 0 k₃) (fourMomentum 0 k₄) = s / 2)
    (h13 : minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₃) = -t / 2)
    (h24 : minkowski (fourMomentum 0 k₄) (fourMomentum 0 k₂) = -t / 2)
    (h14 : minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₄) = -u / 2)
    (h23 : minkowski (fourMomentum 0 k₃) (fourMomentum 0 k₂) = -u / 2)
    {u₁ v₂ u₃ v₄ : Fin 2 → m → ℂ} (h₁ : IsSpinorPair γ 0 (fourMomentum 0 k₁) u₁)
    (h₂ : IsSpinorPair γ 0 (fourMomentum 0 k₂) v₂)
    (h₃ : IsSpinorPair γ 0 (fourMomentum 0 k₃) u₃) (h₄ : IsSpinorPair γ 0 (fourMomentum 0 k₄) v₄) :
    4⁻¹ * ∑ a, ∑ b, ∑ c, ∑ d,
        normSq (exchangeAmplitude γ (e ^ 2 / t) (e ^ 2 / s) (u₁ a) (v₄ d) (u₃ c) (v₂ b))
      = e ^ 4 * bhabhaForm s t u := by
  have hr : ∑ a, ∑ b, ∑ c, ∑ d,
        normSq (exchangeAmplitude γ (e ^ 2 / t) (e ^ 2 / s) (u₁ a) (v₄ d) (u₃ c) (v₂ b))
      = ∑ a, ∑ b, ∑ c, ∑ d,
        normSq (exchangeAmplitude γ (e ^ 2 / t) (e ^ 2 / s) (u₁ a) (v₄ b) (u₃ c) (v₂ d)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Fin.sum_univ_two]
    ring
  have h42 := (minkowski_comm (fourMomentum 0 k₂) (fourMomentum 0 k₄)).trans h24
  have h32 := (minkowski_comm (fourMomentum 0 k₂) (fourMomentum 0 k₃)).trans h23
  rw [hr, sum_normSq_exchangeAmplitude h hcard _ _ h₁ h₄ h₃ h₂]
  simp only [h12, h34, h13, h14, h23, h32, h42, bhabhaForm]
  field_simp
  ring

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
