module

public import PhysicsMath.Mathematics.LineScattering
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.WaveAsymptotics
public import PhysicsMath.QuantumMechanics.OneDimension.Stationary

/-!
# Scattering by a potential barrier or well in one dimension

The potential vanishes outside `[a, b]` and is continuous on this interval; it may jump at the
ends. For an energy `E = ħ²k²/2m > 0` there is exactly one solution of the stationary
Schrödinger equation with

`ψ = e^{ikx} + r e^{-ikx}` for `x ≤ a`,  `ψ = t e^{ikx}` for `x ≥ b`:

a wave of amplitude `1` comes from the left, a part `r` is reflected and a part `t` passes.

## Physical assumptions
- The time-independent Schrödinger equation with a real potential. The interpretation of
  `|r|²` and `|t|²` as probabilities of reflection and transmission is that of stationary
  scattering theory; it is not derived here from the motion of wave packets.

## Main definitions
- `Scatterer`: the mass of the particle and the potential
- `Scatterer.IsScattering`, `Scatterer.IsScatteringFromRight`
- `Scatterer.rightSolution`: the solution that is `e^{ik(x-b)}` for `x ≥ b`
- `Scatterer.transmission`: the transmission probability `T`

## Main results
- `Scatterer.existsUnique_isScattering`: **there is exactly one scattering solution**
- `Scatterer.IsScattering.normSq_add`: `|r|² + |t|² = 1`
- `Scatterer.IsScattering.normSq_eq_transmission`: `|t|² = T`, where
  `T = 4/(2 + |χ(a)|² + |χ'(a)|²/k²)` with `χ = rightSolution`
- `Scatterer.transmission_pos`, `Scatterer.transmission_le_one`: `0 < T ≤ 1`
- `Scatterer.IsScattering.transmission_reciprocity`: the amplitude `t` is the same for a wave
  from the right
- `Scatterer.IsScatteringFromRight.isLineScatteringWave`: for a continuous potential this is a
  scattering wave of `Mathematics/LineScattering.lean`

## Not covered
Wave packets and the scattering operator in `L²(ℝ)`; potentials with tails; resonances in the
complex `k` plane.

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §25
- P. Deift, E. Trubowitz, *Inverse scattering on the line*, Commun. Pure Appl. Math. **32**, 121
  (1979)
-/

@[expose] public section

open Set MeasureTheory
open scoped ComplexConjugate

namespace PhysicsMath.QuantumMechanics.OneDimension

open Mathematics Complex

/-- A particle and a potential that vanishes outside `[left, right]`. -/
structure Scatterer where
  /-- The mass of the particle. -/
  mass : ℝ
  /-- The mass is positive. -/
  mass_pos : 0 < mass
  /-- The left end of the range of the potential. -/
  left : ℝ
  /-- The right end of the range of the potential. -/
  right : ℝ
  /-- The interval is not reversed. -/
  left_le_right : left ≤ right
  /-- The potential on `[left, right]`; its values outside are not used. -/
  inner : ℝ → ℝ
  /-- It is continuous. A function that is continuous on the interval can be extended. -/
  continuous_inner : Continuous inner

namespace Scatterer

variable (S : Scatterer) (ħ E : ℝ)

/-- The potential: `inner` on `[left, right]`, zero outside. -/
noncomputable def potential : ℝ → ℝ := (Icc S.left S.right).indicator S.inner

/-- The wave number `k = √(2mE)/ħ`. -/
noncomputable def wavenumber : ℝ := √(2 * S.mass * E) / ħ

/-- A solution of the stationary Schrödinger equation in the potential of `S`. -/
def IsState (ψ φ : ℝ → ℂ) : Prop := IsStationaryState S.mass ħ S.potential E ψ φ

/-- **Scattering of a wave from the left**, with reflection amplitude `r` and transmission
amplitude `t`. -/
structure IsScattering (ψ φ : ℝ → ℂ) (r t : ℂ) : Prop where
  /-- `ψ` is a stationary state. -/
  state : S.IsState ħ E ψ φ
  /-- Left of the potential: the incoming and the reflected wave. -/
  left_eq : ∀ x ≤ S.left,
    ψ x = exp (I * S.wavenumber ħ E * x) + r * exp (-(I * S.wavenumber ħ E * x))
  /-- Right of the potential: the transmitted wave. -/
  right_eq : ∀ x, S.right ≤ x → ψ x = t * exp (I * S.wavenumber ħ E * x)

/-- **Scattering of a wave from the right.** -/
structure IsScatteringFromRight (ψ φ : ℝ → ℂ) (r t : ℂ) : Prop where
  /-- `ψ` is a stationary state. -/
  state : S.IsState ħ E ψ φ
  /-- Left of the potential: the transmitted wave. -/
  left_eq : ∀ x ≤ S.left, ψ x = t * exp (-(I * S.wavenumber ħ E * x))
  /-- Right of the potential: the incoming and the reflected wave. -/
  right_eq : ∀ x, S.right ≤ x →
    ψ x = exp (-(I * S.wavenumber ħ E * x)) + r * exp (I * S.wavenumber ħ E * x)

theorem isRegularCoefficient_potential : IsRegularCoefficient S.potential := by
  classical
  have h := (isRegularCoefficient_of_continuous S.continuous_inner).piecewise
    (isRegularCoefficient_of_continuous (q := fun _ => 0) continuous_const)
    (Icc S.left S.right) measurableSet_Icc
  rwa [potential, ← piecewise_eq_indicator]

theorem isRegularCoefficient_coefficient :
    IsRegularCoefficient (waveCoefficient S.mass ħ S.potential E) :=
  isRegularCoefficient_waveCoefficient S.isRegularCoefficient_potential _ _ _

/-- Inside a range on which the potential is the constant `V`, the coefficient of the wave
equation is the constant `2m(V - E)/ħ²`. -/
theorem waveCoefficient_of_inner_eq {V c : ℝ} (hV : ∀ x, S.inner x = V)
    (hc : c = 2 * S.mass / ħ ^ 2 * (V - E)) :
    ∀ x ∈ Ioo S.left S.right, waveCoefficient S.mass ħ S.potential E x = c := fun x hx => by
  rw [hc, waveCoefficient, potential, indicator_of_mem (Ioo_subset_Icc_self hx), hV]

variable {S ħ E} in
/-- On a range on which the potential is the constant `V`, a state and a solution of the equation
with that constant coefficient that have the same data at one end agree on the whole range. -/
theorem IsState.eq_of_inner_eq {ψ φ η ξ : ℝ → ℂ} {V c x₀ : ℝ} (h : S.IsState ħ E ψ φ)
    (h' : IsSecondOrderSolution (fun _ => c) η ξ) (hV : ∀ x, S.inner x = V)
    (hc : c = 2 * S.mass / ħ ^ 2 * (V - E)) (hx₀ : x₀ = S.left ∨ x₀ = S.right)
    (h0 : ψ x₀ = η x₀) (h1 : φ x₀ = ξ x₀) : ∀ x ∈ Icc S.left S.right, ψ x = η x ∧ φ x = ξ x := by
  intro x hx
  have hq := S.isRegularCoefficient_coefficient ħ E
  have hqc := S.waveCoefficient_of_inner_eq ħ E hV hc
  rcases hx₀ with rfl | rfl
  · exact IsSecondOrderSolution.eqOn_Icc_of_eq_left h h' hq hqc h0 h1 x hx
  · have e := IsSecondOrderSolution.eqOn_Icc h h' hq hqc h0 h1
    exact ⟨e.1 hx, e.2 hx⟩

/-- There is a stationary state with given value and derivative at any point. -/
theorem exists_isState (x₀ : ℝ) (y z : ℂ) :
    ∃ ψ φ, S.IsState ħ E ψ φ ∧ ψ x₀ = y ∧ φ x₀ = z := by
  have c : ∀ U : ℝ → ℝ, Continuous U →
      HasSecondOrderSolutions ℂ (waveCoefficient S.mass ħ U E) := fun U hU =>
    hasSecondOrderSolutions_of_continuous (continuous_waveCoefficient hU _ _ _)
  obtain ⟨ψ, φ, h, h0, h1⟩ := (((c (fun _ => 0) continuous_const).piecewise
    (c S.inner S.continuous_inner) S.left).piecewise (c (fun _ => 0) continuous_const)
    S.right) x₀ y z
  refine ⟨ψ, φ, h.congr (countable_singleton S.left) fun x hx => ?_, h0, h1⟩
  rw [mem_singleton_iff] at hx
  have hab := S.left_le_right
  simp only [piecewise, mem_Iic, waveCoefficient, potential, indicator, mem_Icc]
  rcases lt_or_gt_of_ne hx with hxa | hxa
  · rw [ite_eq_left (hxa.le.trans hab), ite_eq_left hxa.le,
      ite_eq_right (fun h => not_le.2 hxa h.1)]
  · by_cases hxb : x ≤ S.right
    · rw [ite_eq_left hxb, ite_eq_right (not_le.2 hxa), ite_eq_left ⟨hxa.le, hxb⟩]
    · rw [ite_eq_right hxb, ite_eq_right (fun h => hxb h.2)]

/-- The stationary state that is `e^{ik(x - b)}` right of the potential, together with its
derivative. -/
noncomputable def rightPair : (ℝ → ℂ) × (ℝ → ℂ) :=
  have h := S.exists_isState ħ E S.right 1 (I * S.wavenumber ħ E)
  (h.choose, h.choose_spec.choose)

/-- The solution `χ` with `χ(b) = 1`, `χ'(b) = ik`. -/
noncomputable def rightSolution : ℝ → ℂ := (S.rightPair ħ E).1

/-- The derivative of `rightSolution`. -/
noncomputable def rightDeriv : ℝ → ℂ := (S.rightPair ħ E).2

theorem isState_rightSolution :
    S.IsState ħ E (S.rightSolution ħ E) (S.rightDeriv ħ E) :=
  (S.exists_isState ħ E S.right 1 _).choose_spec.choose_spec.1

theorem rightSolution_right : S.rightSolution ħ E S.right = 1 :=
  (S.exists_isState ħ E S.right 1 _).choose_spec.choose_spec.2.1

theorem rightDeriv_right : S.rightDeriv ħ E S.right = I * S.wavenumber ħ E :=
  (S.exists_isState ħ E S.right 1 _).choose_spec.choose_spec.2.2

/-- The **transmission probability** `T = 4/(2 + |χ(a)|² + |χ'(a)|²/k²)`. That this is `|t|²`
of the scattering solution is `IsScattering.normSq_eq_transmission`. -/
noncomputable def transmission : ℝ :=
  4 / (2 + normSq (S.rightSolution ħ E S.left)
    + normSq (S.rightDeriv ħ E S.left) / S.wavenumber ħ E ^ 2)

/-- The amplitude of the incoming wave contained in `χ`. -/
noncomputable def incident : ℂ :=
  exp (-(I * S.wavenumber ħ E * S.left)) * (S.rightSolution ħ E S.left
    + S.rightDeriv ħ E S.left / (I * S.wavenumber ħ E)) / 2

/-- The amplitude of the reflected wave contained in `χ`. -/
noncomputable def reflected : ℂ :=
  exp (I * S.wavenumber ħ E * S.left) * (S.rightSolution ħ E S.left
    - S.rightDeriv ħ E S.left / (I * S.wavenumber ħ E)) / 2

theorem transmission_pos : 0 < S.transmission ħ E := by
  have h1 := normSq_nonneg (S.rightSolution ħ E S.left)
  have h2 := div_nonneg (normSq_nonneg (S.rightDeriv ħ E S.left))
    (sq_nonneg (S.wavenumber ħ E))
  exact div_pos four_pos (by linarith)

variable {ħ E}

theorem wavenumber_pos (hħ : 0 < ħ) (hE : 0 < E) : 0 < S.wavenumber ħ E := by
  have := S.mass_pos
  exact div_pos (Real.sqrt_pos.2 (by positivity)) hħ

theorem wavenumber_sq (hE : 0 ≤ E) : S.wavenumber ħ E ^ 2 = 2 * S.mass * E / ħ ^ 2 := by
  have := S.mass_pos
  rw [wavenumber, div_pow, Real.sq_sqrt (by positivity)]

/-- Outside the potential the equation is that of a free particle. -/
theorem coefficient_outside (hE : 0 ≤ E) {x : ℝ} (hx : x ∉ Icc S.left S.right) :
    waveCoefficient S.mass ħ S.potential E x = -S.wavenumber ħ E ^ 2 := by
  rw [waveCoefficient, potential, indicator_of_notMem hx, S.wavenumber_sq hE]
  ring

private theorem eqOn_left {ψ φ : ℝ → ℂ} (h : S.IsState ħ E ψ φ) (hE : 0 ≤ E)
    {α β : ℂ}
    (h0 : ψ S.left = α * exp (I * S.wavenumber ħ E * S.left)
      + β * exp (-(I * S.wavenumber ħ E * S.left)))
    (h1 : φ S.left = I * S.wavenumber ħ E * (α * exp (I * S.wavenumber ħ E * S.left)
      - β * exp (-(I * S.wavenumber ħ E * S.left)))) :
    ∀ x ≤ S.left, ψ x = α * exp (I * S.wavenumber ħ E * x)
      + β * exp (-(I * S.wavenumber ħ E * x)) :=
  fun _ hx => (IsSecondOrderSolution.eqOn_Iic h
    (isSecondOrderSolution_planeWaves (S.wavenumber ħ E) α β)
    (S.isRegularCoefficient_coefficient ħ E)
    (fun _ hy => S.coefficient_outside hE fun m => not_le.2 hy m.1) h0 h1).1 hx

private theorem eqOn_right {ψ φ : ℝ → ℂ} (h : S.IsState ħ E ψ φ) (hE : 0 ≤ E)
    {α β : ℂ}
    (h0 : ψ S.right = α * exp (I * S.wavenumber ħ E * S.right)
      + β * exp (-(I * S.wavenumber ħ E * S.right)))
    (h1 : φ S.right = I * S.wavenumber ħ E * (α * exp (I * S.wavenumber ħ E * S.right)
      - β * exp (-(I * S.wavenumber ħ E * S.right)))) :
    ∀ x, S.right ≤ x → ψ x = α * exp (I * S.wavenumber ħ E * x)
      + β * exp (-(I * S.wavenumber ħ E * x)) :=
  fun _ hx => (IsSecondOrderSolution.eqOn_Ici h
    (isSecondOrderSolution_planeWaves (S.wavenumber ħ E) α β)
    (S.isRegularCoefficient_coefficient ħ E)
    (fun _ hy => S.coefficient_outside hE fun m => not_le.2 hy m.2) h0 h1).1 hx

private theorem exp_mul_exp_neg (z : ℂ) : exp z * exp (-z) = 1 := by
  rw [← exp_add, add_neg_cancel, exp_zero]

private theorem normSq_mul_exp_I (z : ℂ) (a b : ℝ) : normSq (z * exp (I * a * b)) = normSq z := by
  rw [normSq_mul, mul_assoc, ← ofReal_mul, normSq_eq_norm_sq (exp _), mul_comm I,
    norm_exp_ofReal_mul_I, one_pow, mul_one]

private theorem normSq_mul_exp_neg_I (z : ℂ) (a b : ℝ) :
    normSq (z * exp (-(I * a * b))) = normSq z := by
  have e : -(I * a * b) = I * a * ((-b : ℝ) : ℂ) := by rw [ofReal_neg, mul_neg]
  rw [e, normSq_mul_exp_I]

/-- Where a state is a combination of plane waves, its derivative is that of the waves. -/
private theorem deriv_of_eqOn_planeWaves {f f' : ℝ → ℂ} (hf : S.IsState ħ E f f') {k : ℝ}
    {α β : ℂ} {s : Set ℝ} {x : ℝ} (hs : UniqueDiffWithinAt ℝ s x) (hx : x ∈ s)
    (hfs : ∀ y ∈ s, f y = α * exp (I * k * y) + β * exp (-(I * k * y))) :
    f' x = I * k * (α * exp (I * k * x) - β * exp (-(I * k * x))) := by
  have d := (isSecondOrderSolution_planeWaves k α β).hasDerivAt x
  have := (hf.hasDerivAt x).hasDerivWithinAt.congr_of_mem (s := s)
    (f₁ := fun y : ℝ => α * exp (I * k * y) + β * exp (-(I * k * y)))
    (fun y hy => (hfs y hy).symm) hx
  exact hs.eq_deriv _ this d.hasDerivWithinAt

variable (hħ : 0 < ħ) (hE : 0 < E)
include hħ hE

private theorem I_mul_wavenumber_ne_zero : I * (S.wavenumber ħ E : ℂ) ≠ 0 :=
  mul_ne_zero I_ne_zero (ofReal_ne_zero.2 (S.wavenumber_pos hħ hE).ne')

/-- `χ(a)` and `χ'(a)` in terms of the two amplitudes. -/
private theorem rightSolution_left_eq :
    S.rightSolution ħ E S.left = S.incident ħ E * exp (I * S.wavenumber ħ E * S.left)
        + S.reflected ħ E * exp (-(I * S.wavenumber ħ E * S.left)) ∧
      S.rightDeriv ħ E S.left = I * S.wavenumber ħ E
        * (S.incident ħ E * exp (I * S.wavenumber ħ E * S.left)
          - S.reflected ħ E * exp (-(I * S.wavenumber ħ E * S.left))) := by
  have hk := S.I_mul_wavenumber_ne_zero hħ hE
  have e := exp_mul_exp_neg (I * S.wavenumber ħ E * S.left)
  have c : I * (S.wavenumber ħ E : ℂ)
      * (S.rightDeriv ħ E S.left / (I * S.wavenumber ħ E)) = S.rightDeriv ħ E S.left :=
    mul_div_cancel₀ _ hk
  constructor
  · rw [incident, reflected]
    linear_combination -(S.rightSolution ħ E S.left) * e
  · rw [incident, reflected]
    linear_combination -c - I * S.wavenumber ħ E
      * (S.rightDeriv ħ E S.left / (I * S.wavenumber ħ E)) * e

/-- The current of `χ` gives `|incident|² = 1 + |reflected|²`. -/
theorem normSq_incident : normSq (S.incident ħ E) = 1 + normSq (S.reflected ħ E) := by
  have hk := (S.wavenumber_pos hħ hE).ne'
  have cur := IsStationaryState.current_eq (S.isState_rightSolution ħ E) S.left S.right
  obtain ⟨h0, h1⟩ := S.rightSolution_left_eq hħ hE
  have flux : ∀ u v : ℂ, (conj (u + v) * (I * S.wavenumber ħ E * (u - v))).im
      = S.wavenumber ħ E * (normSq u - normSq v) := fun u v => by
    simp only [map_add, mul_im, add_re, add_im, sub_re, sub_im, conj_re, conj_im, mul_re, I_re,
      I_im, ofReal_re, ofReal_im, normSq_apply]
    ring
  have rhs : (conj (1 : ℂ) * (I * S.wavenumber ħ E)).im = S.wavenumber ħ E := by simp
  unfold current at cur
  rw [h0, h1, flux, normSq_mul_exp_I, normSq_mul_exp_neg_I, S.rightSolution_right,
    S.rightDeriv_right, rhs] at cur
  have := mul_left_cancel₀ (div_ne_zero hħ.ne' S.mass_pos.ne') cur
  have key : normSq (S.incident ħ E) - normSq (S.reflected ħ E) = 1 :=
    mul_left_cancel₀ hk (this.trans (mul_one _).symm)
  linarith

theorem incident_ne_zero : S.incident ħ E ≠ 0 := by
  intro h
  have := S.normSq_incident hħ hE
  rw [h, map_zero] at this
  have := normSq_nonneg (S.reflected ħ E)
  linarith

theorem transmission_eq_inv : S.transmission ħ E = (normSq (S.incident ħ E))⁻¹ := by
  have hk := (S.wavenumber_pos hħ hE).ne'
  obtain ⟨h0, h1⟩ := S.rightSolution_left_eq hħ hE
  have hd : normSq (S.rightDeriv ħ E S.left) / S.wavenumber ħ E ^ 2
      = normSq (S.incident ħ E * exp (I * S.wavenumber ħ E * S.left)
        - S.reflected ħ E * exp (-(I * S.wavenumber ħ E * S.left))) := by
    rw [h1, normSq_mul, normSq_mul, normSq_I, one_mul, normSq_ofReal, ← sq]
    field_simp
  rw [transmission, hd, h0, add_assoc, normSq_add, normSq_sub, normSq_mul_exp_I,
    normSq_mul_exp_neg_I]
  have inc := S.normSq_incident hħ hE
  have hpos : 0 < normSq (S.incident ħ E) := normSq_pos.2 (S.incident_ne_zero hħ hE)
  rw [show ∀ x y z : ℝ, 2 + (x + y + z + (x + y - z)) = 2 + 2 * x + 2 * y from
    fun x y z => by ring, show normSq (S.reflected ħ E) = normSq (S.incident ħ E) - 1 by
    linarith, show 2 + 2 * normSq (S.incident ħ E) + 2 * (normSq (S.incident ħ E) - 1)
    = 4 * normSq (S.incident ħ E) by ring]
  field_simp

/-- `0 < T ≤ 1`: the upper bound. -/
theorem transmission_le_one : S.transmission ħ E ≤ 1 := by
  rw [S.transmission_eq_inv hħ hE]
  refine inv_le_one_of_one_le₀ ?_
  rw [S.normSq_incident hħ hE]
  linarith [normSq_nonneg (S.reflected ħ E)]

/-- **Existence** of the scattering solution: `χ` divided by its incoming amplitude. -/
theorem isScattering_rightSolution :
    S.IsScattering ħ E (fun x => (S.incident ħ E)⁻¹ * S.rightSolution ħ E x)
      (fun x => (S.incident ħ E)⁻¹ * S.rightDeriv ħ E x)
      (S.reflected ħ E / S.incident ħ E)
      (exp (-(I * S.wavenumber ħ E * S.right)) / S.incident ħ E) := by
  have hα := S.incident_ne_zero hħ hE
  obtain ⟨h0, h1⟩ := S.rightSolution_left_eq hħ hE
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact IsSecondOrderSolution.map (ContinuousLinearMap.mul ℝ ℂ (S.incident ħ E)⁻¹)
      (S.isState_rightSolution ħ E)
  · rw [S.eqOn_left (S.isState_rightSolution ħ E) hE.le h0 h1 x hx]
    field_simp
  · have e := exp_mul_exp_neg (I * S.wavenumber ħ E * S.right)
    have h := S.eqOn_right (S.isState_rightSolution ħ E) hE.le
      (α := exp (-(I * S.wavenumber ħ E * S.right))) (β := 0)
      (by rw [S.rightSolution_right, zero_mul, add_zero, mul_comm, e])
      (by rw [S.rightDeriv_right, zero_mul, sub_zero,
        mul_comm (exp (-(I * S.wavenumber ħ E * S.right))), e, mul_one]) x hx
    rw [h, zero_mul, add_zero]
    field_simp

/-- **Uniqueness** of the scattering solution. -/
theorem IsScattering.unique {ψ φ : ℝ → ℂ} {r t : ℂ} (h : S.IsScattering ħ E ψ φ r t) :
    ψ = (fun x => (S.incident ħ E)⁻¹ * S.rightSolution ħ E x) ∧
      φ = (fun x => (S.incident ħ E)⁻¹ * S.rightDeriv ħ E x) ∧
      r = S.reflected ħ E / S.incident ħ E ∧
      t = exp (-(I * S.wavenumber ħ E * S.right)) / S.incident ħ E := by
  have hα := S.incident_ne_zero hħ hE
  have e := exp_mul_exp_neg (I * S.wavenumber ħ E * S.right)
  set k := S.wavenumber ħ E with hk
  have hψ : ψ S.right = t * exp (I * k * S.right) := h.right_eq _ le_rfl
  have hφ : φ S.right = I * k * (t * exp (I * k * S.right)) := by
    have d := S.deriv_of_eqOn_planeWaves h.state (k := k) (α := t) (β := 0)
      (uniqueDiffOn_Ici S.right _ self_mem_Ici) self_mem_Ici
      (fun x hx => by rw [zero_mul, add_zero]; exact h.right_eq x hx)
    rwa [zero_mul, sub_zero] at d
  have hsm : S.IsState ħ E (fun x => t * exp (I * k * S.right) * S.rightSolution ħ E x)
      (fun x => t * exp (I * k * S.right) * S.rightDeriv ħ E x) :=
    IsSecondOrderSolution.map (ContinuousLinearMap.mul ℝ ℂ (t * exp (I * k * S.right)))
      (S.isState_rightSolution ħ E)
  obtain ⟨eψ, eφ⟩ := IsStationaryState.ext h.state hsm S.isRegularCoefficient_potential
    (x₀ := S.right) (by rw [hψ, S.rightSolution_right, mul_one])
    (by rw [hφ, S.rightDeriv_right, ← hk, mul_comm])
  -- compare with the wave on the left
  obtain ⟨h0, h1⟩ := S.rightSolution_left_eq hħ hE
  rw [← hk] at h0 h1
  have lψ : ψ S.left = exp (I * k * S.left) + r * exp (-(I * k * S.left)) := h.left_eq _ le_rfl
  have lφ : φ S.left = I * k * (exp (I * k * S.left) - r * exp (-(I * k * S.left))) := by
    have d := S.deriv_of_eqOn_planeWaves h.state (k := k) (α := 1) (β := r)
      (uniqueDiffOn_Iic S.left _ self_mem_Iic) self_mem_Iic
      (fun x hx => by rw [one_mul]; exact h.left_eq x hx)
    rwa [one_mul] at d
  have e0 := congrFun eψ S.left
  have e1 := congrFun eφ S.left
  rw [lψ, h0] at e0
  rw [lφ, h1] at e1
  have hI : I * (k : ℂ) ≠ 0 := S.I_mul_wavenumber_ne_zero hħ hE
  have e1' : exp (I * k * S.left) - r * exp (-(I * k * S.left))
      = t * exp (I * k * S.right) * (S.incident ħ E * exp (I * k * S.left)
        - S.reflected ħ E * exp (-(I * k * S.left))) :=
    mul_left_cancel₀ hI (e1.trans (by ring))
  have ha : t * exp (I * k * S.right) * S.incident ħ E = 1 := by
    refine mul_right_cancel₀ (exp_ne_zero (I * k * S.left)) ?_
    linear_combination (-(e0 + e1') / 2)
  have hb : r = t * exp (I * k * S.right) * S.reflected ħ E := by
    refine mul_right_cancel₀ (exp_ne_zero (-(I * k * S.left))) ?_
    linear_combination ((e0 - e1') / 2)
  have hc : t * exp (I * k * S.right) = (S.incident ħ E)⁻¹ := eq_inv_of_mul_eq_one_left ha
  refine ⟨by rw [eψ, hc], by rw [eφ, hc], by rw [hb, hc, inv_mul_eq_div], ?_⟩
  rw [div_eq_mul_inv, ← hc]
  linear_combination -t * e

/-- **There is exactly one scattering solution** with a wave from the left. -/
theorem existsUnique_isScattering :
    ∃! p : (ℝ → ℂ) × (ℝ → ℂ) × ℂ × ℂ, S.IsScattering ħ E p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  refine ⟨(_, _, _, _), S.isScattering_rightSolution hħ hE, fun p hp => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := IsScattering.unique S hħ hE hp
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

/-- **The transmission probability** of the scattering solution is `|t|² = T`. -/
theorem IsScattering.normSq_eq_transmission {ψ φ : ℝ → ℂ} {r t : ℂ}
    (h : S.IsScattering ħ E ψ φ r t) : normSq t = S.transmission ħ E := by
  have u : normSq (exp (-(I * S.wavenumber ħ E * S.right))) = 1 := by
    simpa using normSq_mul_exp_neg_I 1 (S.wavenumber ħ E) S.right
  rw [(IsScattering.unique S hħ hE h).2.2.2, normSq_div, u, one_div,
    S.transmission_eq_inv hħ hE]

/-- **Conservation of probability**: `|r|² + |t|² = 1`. -/
theorem IsScattering.normSq_add {ψ φ : ℝ → ℂ} {r t : ℂ} (h : S.IsScattering ħ E ψ φ r t) :
    normSq r + normSq t = 1 := by
  have hpos : normSq (S.incident ħ E) ≠ 0 :=
    (normSq_pos.2 (S.incident_ne_zero hħ hE)).ne'
  rw [IsScattering.normSq_eq_transmission S hħ hE h, (IsScattering.unique S hħ hE h).2.2.1,
    normSq_div, S.transmission_eq_inv hħ hE, inv_eq_one_div, ← add_div, add_comm,
    ← S.normSq_incident hħ hE, div_self hpos]

omit hħ hE

/-- The scatterer seen in a mirror. -/
noncomputable def mirror : Scatterer where
  mass := S.mass
  mass_pos := S.mass_pos
  left := -S.right
  right := -S.left
  left_le_right := neg_le_neg S.left_le_right
  inner := fun x => S.inner (-x)
  continuous_inner := S.continuous_inner.comp continuous_neg

theorem mirror_potential (x : ℝ) : S.mirror.potential x = S.potential (-x) := by
  have : x ∈ Icc (-S.right) (-S.left) ↔ -x ∈ Icc S.left S.right := by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases h : x ∈ Icc (-S.right) (-S.left)
  · exact (indicator_of_mem h _).trans (indicator_of_mem (this.1 h) _).symm
  · exact (indicator_of_notMem h _).trans (indicator_of_notMem (mt this.2 h) _).symm

/-- The mirror image of a state. -/
theorem IsState.mirror {ψ φ : ℝ → ℂ} (h : S.IsState ħ E ψ φ) :
    S.mirror.IsState ħ E (fun x => ψ (-x)) fun x => -φ (-x) := by
  have e : (fun x => waveCoefficient S.mass ħ S.potential E (-x))
      = waveCoefficient S.mirror.mass ħ S.mirror.potential E := by
    funext x
    rw [waveCoefficient, waveCoefficient, S.mirror_potential]
    simp only [Scatterer.mirror]
  have := IsSecondOrderSolution.comp_neg h
  rw [e] at this
  exact this

/-- A wave from the right is the mirror image of a wave from the left. -/
theorem isScatteringFromRight_of_mirror {ψ φ : ℝ → ℂ} {r t : ℂ}
    (h : S.mirror.IsScattering ħ E ψ φ r t) :
    S.IsScatteringFromRight ħ E (fun x => ψ (-x)) (fun x => -φ (-x)) r t := by
  have hk : S.mirror.wavenumber ħ E = S.wavenumber ħ E := by simp only [wavenumber, mirror]
  have neg : ∀ x : ℝ, I * S.wavenumber ħ E * ((-x : ℝ) : ℂ) = -(I * S.wavenumber ħ E * x) :=
    fun x => by rw [ofReal_neg, mul_neg]
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · have e : S.mirror.mirror = S := by simp [mirror]
    exact e ▸ h.state.mirror
  · have := h.right_eq (-x) (neg_le_neg hx)
    rwa [hk, neg] at this
  · have := h.left_eq (-x) (neg_le_neg hx)
    rwa [hk, neg, neg_neg] at this

include hħ hE

/-- There is a scattering solution for a wave from the right. -/
theorem exists_isScatteringFromRight :
    ∃ ψ φ r t, S.IsScatteringFromRight ħ E ψ φ r t :=
  ⟨_, _, _, _, S.isScatteringFromRight_of_mirror
    (S.mirror.isScattering_rightSolution hħ hE)⟩

/-- **Reciprocity**: the transmission amplitude is the same for waves from the left and from the
right, also if the potential is not symmetric. -/
theorem IsScattering.transmission_reciprocity {ψ φ η ξ : ℝ → ℂ} {r t r' t' : ℂ}
    (h : S.IsScattering ħ E ψ φ r t) (h' : S.IsScatteringFromRight ħ E η ξ r' t') : t = t' := by
  set k := S.wavenumber ħ E with hk
  have w := IsStationaryState.wronskian_eq h.state h'.state S.left S.right
  have l1 : ψ S.left = exp (I * k * S.left) + r * exp (-(I * k * S.left)) := h.left_eq _ le_rfl
  have l2 : η S.left = t' * exp (-(I * k * S.left)) := h'.left_eq _ le_rfl
  have r1 : ψ S.right = t * exp (I * k * S.right) := h.right_eq _ le_rfl
  have r2 : η S.right = exp (-(I * k * S.right)) + r' * exp (I * k * S.right) :=
    h'.right_eq _ le_rfl
  have d1 := S.deriv_of_eqOn_planeWaves h.state (k := k) (α := 1) (β := r)
    (s := Iic S.left) (x := S.left) (uniqueDiffOn_Iic _ _ self_mem_Iic)
    self_mem_Iic (fun y hy => by rw [one_mul]; exact h.left_eq y hy)
  have d2 := S.deriv_of_eqOn_planeWaves h'.state (k := k) (α := 0) (β := t')
    (s := Iic S.left) (x := S.left) (uniqueDiffOn_Iic _ _ self_mem_Iic)
    self_mem_Iic (fun y hy => by rw [zero_mul, zero_add]; exact h'.left_eq y hy)
  have d3 := S.deriv_of_eqOn_planeWaves h.state (k := k) (α := t) (β := 0)
    (s := Ici S.right) (x := S.right) (uniqueDiffOn_Ici _ _ self_mem_Ici)
    self_mem_Ici (fun y hy => by rw [zero_mul, add_zero]; exact h.right_eq y hy)
  have d4 := S.deriv_of_eqOn_planeWaves h'.state (k := k) (α := r') (β := 1)
    (s := Ici S.right) (x := S.right) (uniqueDiffOn_Ici _ _ self_mem_Ici)
    self_mem_Ici (fun y hy => by rw [one_mul, add_comm]; exact h'.right_eq y hy)
  rw [l1, l2, r1, r2, d1, d2, d3, d4] at w
  have ea := exp_mul_exp_neg (I * k * S.left)
  have eb := exp_mul_exp_neg (I * k * S.right)
  have hI : I * (k : ℂ) ≠ 0 := S.I_mul_wavenumber_ne_zero hħ hE
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hI) ?_
  linear_combination w + 2 * I * k * t' * ea - 2 * I * k * t * eb

omit hħ hE in
/-- **Relation to the scattering on a line** (`Mathematics/LineScattering.lean`): for a continuous
potential, a wave from the right is a scattering wave in the potential `2mV/ħ²` at the frequency
`k`, with the incoming amplitude `1`. There the potential need not have a bounded range; here it
may jump. -/
theorem IsScatteringFromRight.isLineScatteringWave {ψ φ : ℝ → ℂ} {r t : ℂ}
    (h : S.IsScatteringFromRight ħ E ψ φ r t) (hV : Continuous S.potential) (hE : 0 ≤ E) :
    IsLineScatteringWave (fun x => 2 * S.mass / ħ ^ 2 * S.potential x) (S.wavenumber ħ E)
      ψ φ 1 r t := by
  set k := S.wavenumber ħ E with hk
  have eq : ∀ x, HasDerivAt φ
      ((((2 * S.mass / ħ ^ 2 * S.potential x : ℝ) : ℂ) - (k : ℂ) ^ 2) * ψ x) x := fun x => by
    refine (IsSecondOrderSolution.hasDerivAt_deriv h.state
      (continuous_waveCoefficient hV _ _ _) x).congr_deriv ?_
    rw [real_smul, waveCoefficient, ← ofReal_pow, ← ofReal_sub, hk, S.wavenumber_sq hE]
    congr 2
    ring
  have dl : ∀ x ≤ S.left, φ x = -(I * k * (t * exp (-(I * k * x)))) := fun x hx => by
    have d := S.deriv_of_eqOn_planeWaves h.state (k := k) (α := 0) (β := t)
      (uniqueDiffOn_Iic S.left _ hx) hx
      (fun y hy => by rw [zero_mul, zero_add]; exact h.left_eq y hy)
    rw [d, zero_mul, zero_sub, mul_neg]
  have dr : ∀ x, S.right ≤ x → φ x = I * k * (r * exp (I * k * x) - exp (-(I * k * x))) :=
    fun x hx => by
      have d := S.deriv_of_eqOn_planeWaves h.state (k := k) (α := r) (β := 1)
        (uniqueDiffOn_Ici S.right _ hx) hx
        (fun y hy => by rw [one_mul, add_comm]; exact h.right_eq y hy)
      rw [d, one_mul]
  refine ⟨⟨h.state.hasDerivAt, eq⟩, ?_, ?_, ?_, ?_⟩
  all_goals refine tendsto_const_nhds.congr' ?_
  · filter_upwards [Filter.eventually_ge_atTop S.right] with x hx
    rw [h.right_eq x hx, ← hk, one_mul, sub_self]
  · filter_upwards [Filter.eventually_ge_atTop S.right] with x hx
    rw [dr x hx, one_mul, sub_self]
  · filter_upwards [Filter.eventually_le_atBot S.left] with x hx
    rw [h.left_eq x hx, ← hk, sub_self]
  · filter_upwards [Filter.eventually_le_atBot S.left] with x hx
    rw [dl x hx, neg_add_cancel]

end Scatterer

end PhysicsMath.QuantumMechanics.OneDimension
