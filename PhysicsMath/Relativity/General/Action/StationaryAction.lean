module

public import PhysicsMath.Relativity.General.Action.Postulates
public import PhysicsMath.Relativity.General.EinsteinEquation

/-!
# Stationary action is equivalent to Einstein's equation

Einstein's equation, which is a postulate in `General/Postulates.lean`, is derived here from the
stationarity of the Einstein–Hilbert action with matter.

## Physical assumptions
- The principle of stationary action, `IsStationaryAction` (from `Action/Postulates.lean`).

## Main results
- `hasDerivAt_totalAction`: the first variation,
  `δS = (1/2κ) ∫ √|det g| (G^ab - Λ g^ab - κ T^ab) h_ab`
- `isStationaryAction_iff_satisfiesEinsteinEquation`: **the action is stationary if and only if
  `G_μν - Λ g_μν = κ T_μν`**, for `κ ≠ 0`
- `isStationaryAction_vacuum_iff`: the vacuum case
- `IsStationaryAction.divergence_stressEnergy`: conservation of energy and momentum

## Not covered
Boundary terms, uniqueness of the action (Lovelock's theorem) and manifolds with several charts.

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §95
-/

@[expose] public section

open scoped Matrix
open MeasureTheory PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.General

variable {n : ℕ} {g : ChartMetric n} {Λ κ : ℝ} {matter : MatterActionChange g}
  {T : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}

/-- The first variation of the gravitational action:
`δS_g = (1/2κ) ∫ √|det g| (G^ab - Λ g^ab) h_ab`. -/
theorem hasDerivAt_gravitationalActionChange (h : g.Variation) :
    HasDerivAt (gravitationalActionChange g Λ κ h)
      (1 / (2 * κ) * ∫ x, g.volumeDensity x
        * ((g.einsteinUpper x - Λ • g.inverse x) * h.toFun x).trace) 0 :=
  ((g.hasDerivAt_hilbertAction h Λ).const_mul (-(1 / (2 * κ)))).congr_deriv (by ring)

/-- `G^ab - Λ g^ab - κ T^ab` is the Einstein equation with both indices raised. -/
private theorem raise_einsteinEquation {x : Fin n → ℝ} (hx : x ∈ g.domain) :
    g.einsteinUpper x - Λ • g.inverse x - κ • (g.inverse x * T x * g.inverse x)
      = g.inverse x * (g.einstein x - Λ • g.toFun x - κ • T x) * g.inverse x := by
  rw [ChartMetric.einsteinUpper, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, g.inverse_mul hx,
    Matrix.one_mul]

private theorem continuousOn_fieldEquation (hT : IsStressEnergy g matter T) (a b : Fin n) :
    ContinuousOn (fun x => (g.einsteinUpper x - Λ • g.inverse x
      - κ • (g.inverse x * T x * g.inverse x)) a b) g.domain :=
  (g.continuousOn_einsteinUpper_sub Λ a b).sub
    ((continuousOn_raise hT.continuousOn a b).const_smul κ)

/-- **The first variation of the total action**:
`δS = (1/2κ) ∫ √|det g| (G^ab - Λ g^ab - κ T^ab) h_ab`. -/
theorem hasDerivAt_totalAction (hT : IsStressEnergy g matter T) (hκ : κ ≠ 0) (h : g.Variation) :
    HasDerivAt (fun ε => gravitationalActionChange g Λ κ h ε + matter h ε)
      (1 / (2 * κ) * ∫ x, g.volumeDensity x * ((g.einsteinUpper x - Λ • g.inverse x
        - κ • (g.inverse x * T x * g.inverse x)) * h.toFun x).trace) 0 := by
  refine ((hasDerivAt_gravitationalActionChange h).add (hT.variation h)).congr_deriv ?_
  have h1 := g.integrable_volumeDensity_mul_trace h (g.continuousOn_einsteinUpper_sub Λ)
  have h2 := g.integrable_volumeDensity_mul_trace h (continuousOn_raise hT.continuousOn)
  have heq : (fun x => g.volumeDensity x * ((g.einsteinUpper x - Λ • g.inverse x
        - κ • (g.inverse x * T x * g.inverse x)) * h.toFun x).trace)
      = fun x => g.volumeDensity x * ((g.einsteinUpper x - Λ • g.inverse x) * h.toFun x).trace
        - κ * (g.volumeDensity x
          * (g.inverse x * T x * g.inverse x * h.toFun x).trace) := funext fun x => by
    rw [Matrix.sub_mul (g.einsteinUpper x - Λ • g.inverse x), Matrix.smul_mul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul]
    ring
  rw [heq, integral_sub h1 (h2.const_mul κ), integral_const_mul]
  field_simp
  ring

/-- **Einstein's equation from stationary action**: a metric that makes the action of gravity and
matter stationary satisfies `G_μν - Λ g_μν = κ T_μν`. -/
theorem IsStationaryAction.satisfiesEinsteinEquation (hs : IsStationaryAction g Λ κ matter)
    (hT : IsStressEnergy g matter T) (hκ : κ ≠ 0) : SatisfiesEinsteinEquation g Λ κ T := by
  intro x hx
  have h0 : g.einsteinUpper x - Λ • g.inverse x - κ • (g.inverse x * T x * g.inverse x) = 0 := by
    refine g.eq_zero_of_integral_trace_mul_variation
      (E := fun y => g.einsteinUpper y - Λ • g.inverse y
        - κ • (g.inverse y * T y * g.inverse y))
      (continuousOn_fieldEquation hT) (fun y hy => ?_) (fun v => ?_) hx
    · rw [raise_einsteinEquation hy, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        g.inverse_transpose hy, Matrix.transpose_sub, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_smul, g.einstein_transpose hy,
        g.transpose_eq hy, (hT.isSymm y hy).eq, Matrix.mul_assoc]
    · have h := (hasDerivAt_totalAction (Λ := Λ) hT hκ v).unique (hs v)
      exact (mul_eq_zero.1 h).resolve_left
        (one_div_ne_zero (mul_ne_zero two_ne_zero hκ))
  rw [raise_einsteinEquation hx] at h0
  have h2 := congrArg (fun M => g.toFun x * M * g.toFun x) h0
  simp only [Matrix.mul_zero, Matrix.zero_mul] at h2
  rw [← sub_eq_zero]
  simpa only [Matrix.mul_assoc, g.inverse_mul hx, Matrix.mul_one, ← Matrix.mul_assoc (g.toFun x),
    g.mul_inverse hx, Matrix.one_mul] using h2

/-- A solution of Einstein's equation makes the action stationary. -/
theorem SatisfiesEinsteinEquation.isStationaryAction (he : SatisfiesEinsteinEquation g Λ κ T)
    (hT : IsStressEnergy g matter T) (hκ : κ ≠ 0) : IsStationaryAction g Λ κ matter := by
  intro h
  refine (hasDerivAt_totalAction (Λ := Λ) hT hκ h).congr_deriv ?_
  refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_))
  change g.volumeDensity x * _ = 0
  by_cases hx : x ∈ g.domain
  · rw [raise_einsteinEquation hx, he x hx, sub_self, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.zero_mul, Matrix.trace_zero, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport fun hh => hx (h.tsupport_subset hh), Matrix.mul_zero,
      Matrix.trace_zero, mul_zero]

/-- **The action of gravity and matter is stationary if and only if Einstein's equation holds**,
where `T` is the stress-energy tensor of the matter action and `κ ≠ 0`. -/
theorem isStationaryAction_iff_satisfiesEinsteinEquation (hT : IsStressEnergy g matter T)
    (hκ : κ ≠ 0) : IsStationaryAction g Λ κ matter ↔ SatisfiesEinsteinEquation g Λ κ T :=
  ⟨fun h => h.satisfiesEinsteinEquation hT hκ, fun h => h.isStationaryAction hT hκ⟩

/-- Without matter the stress-energy tensor vanishes. -/
theorem isStressEnergy_zero (g : ChartMetric n) : IsStressEnergy g (fun _ _ => 0) (fun _ => 0) where
  isSymm _ _ := Matrix.transpose_zero
  continuousOn _ _ := continuousOn_const
  variation h := by
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- **The vacuum case**: the gravitational action alone is stationary if and only if
`G_μν - Λ g_μν = 0`. -/
theorem isStationaryAction_vacuum_iff (hκ : κ ≠ 0) :
    IsStationaryAction g Λ κ (fun _ _ => 0) ↔ SatisfiesEinsteinEquation g Λ κ (fun _ => 0) :=
  isStationaryAction_iff_satisfiesEinsteinEquation (isStressEnergy_zero g) hκ

/-- **Local conservation of energy and momentum** `∇_μ T^μν = 0` follows from stationary action. -/
theorem IsStationaryAction.divergence_stressEnergy (hs : IsStationaryAction g Λ κ matter)
    (hT : IsStressEnergy g matter T) (hκ : κ ≠ 0) {x : Fin n → ℝ} (hx : x ∈ g.domain)
    (ν : Fin n) : g.divergence (fun y => g.inverse y * T y * g.inverse y) x ν = 0 :=
  (hs.satisfiesEinsteinEquation hT hκ).divergence_stressEnergy hκ hx ν

end PhysicsMath.Relativity.General
