module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.StatisticalMechanics.ElectronTransfer.TwoStates

/-!
# The rate of Marcus

With the golden rule for the electron and classical nuclei the rate of a transfer is
`k = (2π/ħ)|J|² p_R(0)`, `p_R` the density of the gap in the first state. For a Gaussian gap this
is `(2π/ħ)|J|² (4πλT)^{-1/2} e^{-(λ + ΔF)²/4λT}`. The barrier `(λ + ΔF)²/4λ` is the height of
the crossing of the two parabolas. The rate grows as the reaction becomes more exergonic only
until `ΔF = -λ`, and falls afterwards (**the inverted region**).

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **The golden rule** for the electron, with the coupling `J` that does not depend on the
  nuclei, and **classical nuclei** that stay in equilibrium in the initial state: the rate is
  `(2π/ħ)|J|²` times the density of the gap at zero. This is an **approximation** for weak
  coupling (`goldenRuleRate`, an input).
- A Gaussian gap for the explicit formula (see `TwoStates.lean`, `OscillatorBath.lean`).
- For the cross relation, a prefactor `Z` that is the same for the three reactions, and the
  reorganization energy of the mixed pair as the mean of the two others.

## Main definitions
- `goldenRuleRate`, `marcusRate`, `marcusBarrier`, `activatedRate`

## Main results
- `goldenRuleRate_detailed_balance`: detailed balance for every distribution of the gap
- `marcus_rates`: **Marcus's rates of both directions**
- `marcusRate_eq_exp_mul_neg`: detailed balance
- `strictMonoOn_marcusRate`, `strictAntiOn_marcusRate`: **the inverted** and the normal region
- `marcus_crossing`, `gapFreeEnergy_crossing_sub_min`, `hasDerivAt_marcusBarrier`
- `marcus_cross_relation`: **the cross relation**

## Not covered
Quantum vibrations, strong coupling (adiabatic reactions).

## References
- R. A. Marcus, *On the Theory of Oxidation-Reduction Reactions Involving Electron Transfer. I*,
  J. Chem. Phys. **24**, 966 (1956), doi 10.1063/1.1742723
- R. A. Marcus, N. Sutin, *Electron transfers in chemistry and biology*, Biochim. Biophys. Acta
  **811**, 265 (1985), doi 10.1016/0304-4173(85)90014-X
- J. R. Miller, L. T. Calcaterra, G. L. Closs, *Intramolecular long-distance electron transfer
  in radical anions. The effects of free energy and solvent on the reaction rates*, J. Am. Chem.
  Soc. **106**, 3047 (1984), doi 10.1021/ja00322a058 (the inverted region in experiment)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace PhysicsMath.StatisticalMechanics.ElectronTransfer

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {H X : Ω → ℝ}
  {hbar J lam T ΔF Z x : ℝ} {v : ℝ≥0}

/-- **The golden rule with classical nuclei**: the rate `(2π/ħ) J² p(0)` for the density `p` of
the gap in the initial state. -/
noncomputable def goldenRuleRate (hbar J : ℝ) (p : ℝ → ℝ) : ℝ := 2 * π / hbar * J ^ 2 * p 0

/-- **Marcus's rate**. -/
noncomputable def marcusRate (hbar J lam T ΔF : ℝ) : ℝ :=
  2 * π / hbar * J ^ 2 * (√(4 * π * lam * T))⁻¹ * exp (-(lam + ΔF) ^ 2 / (4 * lam * T))

/-- **Detailed balance for every distribution of the gap**: if `p` is the density of the gap in
the first state, `p e^{-(x - ΔF)/T}` is the one in the second state, and the two rates have the
ratio `e^{-ΔF/T}`. -/
theorem goldenRuleRate_detailed_balance (hbar J T ΔF : ℝ) (p : ℝ → ℝ) :
    goldenRuleRate hbar J p
      = exp (-ΔF / T) * goldenRuleRate hbar J (fun x => p x * exp (-(x - ΔF) / T)) := by
  have e : exp (-ΔF / T) * exp (-(0 - ΔF) / T) = 1 := by
    rw [← exp_add, ← exp_zero]
    congr 1
    ring
  rw [goldenRuleRate, goldenRuleRate]
  linear_combination -(2 * π / hbar * J ^ 2 * p 0) * e

/-- The golden rule with the Gaussian density of the mean `ΔF + λ` and the variance `2λT`. -/
theorem goldenRuleRate_gaussian (hlam : 0 < lam) (hT : 0 < T) (hv : (v : ℝ) = 2 * lam * T)
    (ΔF : ℝ) :
    goldenRuleRate hbar J (gaussianPDFReal (ΔF + lam) v) = marcusRate hbar J lam T ΔF := by
  have e1 : 2 * π * (v : ℝ) = 4 * π * lam * T := by
    rw [hv]
    ring
  have e2 : -(0 - (ΔF + lam)) ^ 2 / (2 * (v : ℝ)) = -(lam + ΔF) ^ 2 / (4 * lam * T) := by
    rw [hv]
    have := hlam.ne'
    have := hT.ne'
    field_simp
    ring
  simp only [goldenRuleRate, marcusRate, gaussianPDFReal, e1, e2]
  ring

/-- The gap of the reverse reaction: the density of the mean `ΔF - λ` at zero gives the rate with
`-ΔF`. -/
theorem goldenRuleRate_gaussian_reverse (hlam : 0 < lam) (hT : 0 < T)
    (hv : (v : ℝ) = 2 * lam * T) (ΔF : ℝ) :
    goldenRuleRate hbar J (gaussianPDFReal (ΔF - lam) v) = marcusRate hbar J lam T (-ΔF) := by
  rw [← goldenRuleRate_gaussian hlam hT hv, goldenRuleRate, goldenRuleRate, gaussianPDFReal,
    gaussianPDFReal]
  congr 3
  congr 1
  ring

/-- **Marcus's theory**: for a system with two states whose gap is Gaussian in the first one, the
gap has densities in both states, and the golden rule gives Marcus's rates, with the
reorganization energy from the fluctuations of the gap. -/
theorem marcus_rates (hT : 0 < T) (hX : Measurable X)
    (hR : Integrable (fun ω => exp (-H ω / T)) μ)
    (hP : Integrable (fun ω => exp (-(H ω + X ω) / T)) μ) {m : ℝ} (hv : v ≠ 0)
    (hg : (canonicalLaw μ T H).map X = gaussianReal m v)
    (hlam : lam = reorganizationEnergy v T)
    (hΔ : ΔF = configFreeEnergy μ T (H + X) - configFreeEnergy μ T H) (hbar J : ℝ) :
    ∃ pR pP : ℝ → ℝ,
      (canonicalLaw μ T H).map X = volume.withDensity (fun x => ENNReal.ofReal (pR x))
      ∧ (canonicalLaw μ T (H + X)).map X = volume.withDensity (fun x => ENNReal.ofReal (pP x))
      ∧ Continuous pR ∧ Continuous pP
      ∧ goldenRuleRate hbar J pR = marcusRate hbar J lam T ΔF
      ∧ goldenRuleRate hbar J pP = marcusRate hbar J lam T (-ΔF) := by
  have hvr : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hl : 0 < lam := by
    rw [hlam, reorganizationEnergy]
    positivity
  have hv' : (v : ℝ) = 2 * lam * T := by
    rw [hlam, reorganizationEnergy]
    have := hT.ne'
    field_simp
  obtain ⟨hm, hPlaw⟩ := gaussian_gap hT.ne' hX hR hP hg hΔ
  rw [← hlam] at hm hPlaw
  have hc : ∀ m' : ℝ, Continuous (gaussianPDFReal m' v) := fun m' => by
    unfold gaussianPDFReal
    fun_prop
  refine ⟨gaussianPDFReal (ΔF + lam) v, gaussianPDFReal (ΔF - lam) v, ?_, ?_, hc _, hc _,
    goldenRuleRate_gaussian hl hT hv' ΔF, goldenRuleRate_gaussian_reverse hl hT hv' ΔF⟩
  · rw [hg, hm, gaussianReal_of_var_ne_zero _ hv]
    rfl
  · rw [hPlaw, gaussianReal_of_var_ne_zero _ hv]
    rfl

/-- **Detailed balance** of Marcus's rates. -/
theorem marcusRate_eq_exp_mul_neg (hlam : lam ≠ 0) (hT : T ≠ 0) (hbar J ΔF : ℝ) :
    marcusRate hbar J lam T ΔF = exp (-ΔF / T) * marcusRate hbar J lam T (-ΔF) := by
  have e : exp (-(lam + ΔF) ^ 2 / (4 * lam * T))
      = exp (-ΔF / T) * exp (-(lam + -ΔF) ^ 2 / (4 * lam * T)) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  rw [marcusRate, marcusRate, e]
  ring

private theorem marcus_prefactor_pos (hh : 0 < hbar) (hJ : J ≠ 0) (hlam : 0 < lam)
    (hT : 0 < T) : 0 < 2 * π / hbar * J ^ 2 * (√(4 * π * lam * T))⁻¹ := by
  have := sq_pos_of_ne_zero hJ
  positivity

/-- **The inverted region** `ΔF ≤ -λ`: the rate grows with `ΔF`, so a reaction that is more
exergonic is slower. -/
theorem strictMonoOn_marcusRate (hh : 0 < hbar) (hJ : J ≠ 0) (hlam : 0 < lam) (hT : 0 < T) :
    StrictMonoOn (marcusRate hbar J lam T) (Iic (-lam)) := fun a _ b hb h => by
  rw [mem_Iic] at hb
  refine mul_lt_mul_of_pos_left (exp_lt_exp.2 ?_) (marcus_prefactor_pos hh hJ hlam hT)
  refine div_lt_div_of_pos_right (neg_lt_neg ?_) (by positivity)
  nlinarith [mul_pos (sub_pos.2 h) (show 0 < -(2 * lam + a + b) by linarith)]

/-- **The normal region** `ΔF ≥ -λ`: the rate falls as `ΔF` grows, so a reaction that is more
exergonic is faster. With `strictMonoOn_marcusRate` the rate has its maximum at `ΔF = -λ`. -/
theorem strictAntiOn_marcusRate (hh : 0 < hbar) (hJ : J ≠ 0) (hlam : 0 < lam) (hT : 0 < T) :
    StrictAntiOn (marcusRate hbar J lam T) (Ici (-lam)) := fun a ha b _ h => by
  rw [mem_Ici] at ha
  refine mul_lt_mul_of_pos_left (exp_lt_exp.2 ?_) (marcus_prefactor_pos hh hJ hlam hT)
  refine div_lt_div_of_pos_right (neg_lt_neg ?_) (by positivity)
  nlinarith [mul_pos (sub_pos.2 h) (show 0 < 2 * lam + a + b by linarith)]

/-- **The barrier** `(λ + ΔF)²/4λ`. -/
noncomputable def marcusBarrier (lam ΔF : ℝ) : ℝ := (lam + ΔF) ^ 2 / (4 * lam)

/-- **The barrier is the height of the crossing** of the parabolas `λx²` and
`λ(1 - x)² + ΔF`: they cross at one point, and there they have the value of the barrier. -/
theorem marcus_crossing (hlam : lam ≠ 0) (ΔF : ℝ) :
    (lam * x ^ 2 = lam * (1 - x) ^ 2 + ΔF ↔ x = (lam + ΔF) / (2 * lam))
      ∧ lam * ((lam + ΔF) / (2 * lam)) ^ 2 = marcusBarrier lam ΔF := by
  constructor
  · rw [eq_div_iff (mul_ne_zero two_ne_zero hlam)]
    constructor <;> intro h <;> linear_combination h
  · rw [marcusBarrier]
    field_simp
    ring

/-- **The barrier is a free energy**: for the Gaussian gap with the mean `ΔF + λ` and the variance
`2λT`, the free energy of the initial state at the gap zero, where the curves cross, exceeds its
minimum by the barrier. -/
theorem gapFreeEnergy_crossing_sub_min {F : ℝ} (hlam : 0 < lam) (hT : 0 < T)
    (hv : (v : ℝ) = 2 * lam * T) (ΔF : ℝ) :
    gapFreeEnergy F T (gaussianPDFReal (ΔF + lam) v) 0
        - gapFreeEnergy F T (gaussianPDFReal (ΔF + lam) v) (ΔF + lam) = marcusBarrier lam ΔF := by
  rw [gapFreeEnergy_gaussian hlam hT hv, gapFreeEnergy_gaussian hlam hT hv, marcusBarrier]
  ring

/-- **The slope of the barrier** is `(1 + ΔF/λ)/2`. -/
theorem hasDerivAt_marcusBarrier (hlam : lam ≠ 0) (ΔF : ℝ) :
    HasDerivAt (marcusBarrier lam) ((1 + ΔF / lam) / 2) ΔF := by
  refine ((((hasDerivAt_id ΔF).const_add lam).pow 2).div_const (4 * lam)).congr_deriv ?_
  simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  field_simp
  ring

/-- A thermally activated rate `Z e^{-barrier/T}` with Marcus's barrier. -/
noncomputable def activatedRate (Z lam T ΔF : ℝ) : ℝ := Z * exp (-marcusBarrier lam ΔF / T)

/-- Marcus's rate is an activated rate. -/
theorem marcusRate_eq_activatedRate (hbar J lam T ΔF : ℝ) :
    marcusRate hbar J lam T ΔF
      = activatedRate (2 * π / hbar * J ^ 2 * (√(4 * π * lam * T))⁻¹) lam T ΔF := by
  rw [marcusRate, activatedRate, marcusBarrier]
  congr 2
  ring

/-- **The cross relation** of Marcus: for the transfer between two different couples with
`λ₁₂ = (λ₁₁ + λ₂₂)/2`, the same prefactor `Z` and the equilibrium constant `K₁₂ = e^{-ΔF/T}`,
`k₁₂² = k₁₁ k₂₂ K₁₂ f` with `ln f = (ln K₁₂)² / (4 ln(k₁₁ k₂₂ / Z²))`. -/
theorem marcus_cross_relation {l₁ l₂ l₁₂ k₁₁ k₂₂ k₁₂ K f : ℝ} (h1 : 0 < l₁) (h2 : 0 < l₂)
    (hZ : Z ≠ 0) (hT : T ≠ 0) (hl : l₁₂ = (l₁ + l₂) / 2) (h11 : k₁₁ = activatedRate Z l₁ T 0)
    (h22 : k₂₂ = activatedRate Z l₂ T 0) (h12 : k₁₂ = activatedRate Z l₁₂ T ΔF)
    (hK : K = exp (-ΔF / T)) (hf : f = exp (log K ^ 2 / (4 * log (k₁₁ * k₂₂ / Z ^ 2)))) :
    k₁₂ ^ 2 = k₁₁ * k₂₂ * K * f := by
  have hs : 0 < l₁ + l₂ := add_pos h1 h2
  have h0 : ∀ l : ℝ, l ≠ 0 → -marcusBarrier l 0 / T = -l / (4 * T) := fun l hl => by
    rw [marcusBarrier]
    field_simp
    ring
  rw [activatedRate, h0 _ h1.ne'] at h11
  rw [activatedRate, h0 _ h2.ne'] at h22
  have hlog : log (k₁₁ * k₂₂ / Z ^ 2) = -l₁ / (4 * T) + -l₂ / (4 * T) := by
    have e : k₁₁ * k₂₂ / Z ^ 2 = exp (-l₁ / (4 * T) + -l₂ / (4 * T)) := by
      rw [h11, h22, exp_add]
      field_simp
    rw [e, log_exp]
  rw [hlog, hK, log_exp] at hf
  have e : -marcusBarrier l₁₂ ΔF / T + -marcusBarrier l₁₂ ΔF / T
      = -l₁ / (4 * T) + -l₂ / (4 * T) + -ΔF / T
        + (-ΔF / T) ^ 2 / (4 * (-l₁ / (4 * T) + -l₂ / (4 * T))) := by
    have h4 : -l₁ / (4 * T) + -l₂ / (4 * T) = -(l₁ + l₂) / (4 * T) := by ring
    have := hs.ne'
    rw [h4, marcusBarrier, hl]
    field_simp
    ring
  have e' := congrArg exp e
  simp only [exp_add] at e'
  rw [h12, h11, h22, hK, hf, activatedRate]
  linear_combination Z ^ 2 * e'

end PhysicsMath.StatisticalMechanics.ElectronTransfer
