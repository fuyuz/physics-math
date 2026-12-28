module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import PhysicsMath.QuantumMechanics.OneDimension.BoundStates

/-!
# The deuteron as a square well

Proton and neutron, with reduced mass `m`, attract each other within the distance `R`, where the
potential is `-V₀`. For an s-wave, `u = rψ` solves the Schrödinger equation on the half-line with
`u(0) = 0` (see `hasDerivAt_sWave`). In contrast to the well on the whole line, a bound state
exists only if the well is deep enough: `√(2mV₀) R/ħ > π/2`.

The measured binding energy `2.2246 MeV` with `R = 2.1 fm` requires `33 MeV < V₀ < 35 MeV`, and
the two nucleons are found outside the range of the force with a probability of more than one
half: the deuteron is a very loosely bound system.

## Physical assumptions
- A model: the nuclear force is a central square well, without spin dependence and tensor force.
- The Born rule, `|u(r)|²` as the density of the distance.

## Main definitions
- `sphericalWell m V₀ R`, `IsRadialBoundEnergy m V₀ R ħ E`

## Main results
- `exists_isRadialBoundEnergy_iff`: **a bound state exists exactly for `√(2mV₀) R/ħ > π/2`**
- `isRadialBoundEnergy_iff`: its energy obeys `κ = -q cot qR`
- `probability_outside`: the probability to be outside the range is `sin²(qR)/(1 + κR)`
- `deuteron_depth_exists`, `deuteron_depth_and_probability`: the numbers above

## Not covered
The origin of the nuclear force; the d-wave admixture and the quadrupole moment; the absence of
excited states of the deuteron.

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §33
-/

@[expose] public section

open Set Filter Topology Real MeasureTheory

namespace PhysicsMath.NuclearPhysics

open PhysicsMath.QuantumMechanics.OneDimension PhysicsMath.Mathematics Scatterer

/-- The well `-V₀` on `[0, R]`. -/
def sphericalWell (m : ℝ) (hm : 0 < m) (V₀ R : ℝ) (hR : 0 < R) : Scatterer where
  mass := m
  mass_pos := hm
  left := 0
  right := R
  left_le_right := hR.le
  inner := fun _ => -V₀
  continuous_inner := continuous_const

/-- **A bound s-state** of energy `E`: a nonzero `u` that solves the equation on the line, with
`u(0) = 0` and `u → 0` at infinity. Only the values for `r ≥ 0` have a physical meaning. -/
def IsRadialBoundEnergy (m : ℝ) (hm : 0 < m) (V₀ R : ℝ) (hR : 0 < R) (ħ E : ℝ) : Prop :=
  ∃ u du, (sphericalWell m hm V₀ R hR).IsState ħ E u du ∧ u 0 = 0 ∧ u ≠ 0 ∧
    Tendsto u atTop (𝓝 0)

variable {m V₀ R ħ E : ℝ} {hm : 0 < m} {hR : 0 < R}

/-- The energy of a bound state is negative. -/
theorem IsRadialBoundEnergy.neg (h : IsRadialBoundEnergy m hm V₀ R hR ħ E) (hħ : 0 < ħ) :
    E < 0 := by
  obtain ⟨u, du, hs, -, hne, ht⟩ := h
  exact energy_neg_of_tendsto hs hħ hne ht

/-- The values at `R` of the solution with `u(0) = 0`, from the solution `η` of the equation with
constant coefficient inside. -/
private theorem data_right {u du η ξ : ℝ → ℂ} {c : ℝ}
    (h : (sphericalWell m hm V₀ R hR).IsState ħ E u du)
    (h' : IsSecondOrderSolution (fun _ => c) η ξ) (hc : c = 2 * m / ħ ^ 2 * (-V₀ - E))
    (h0 : u 0 = η 0) (h1 : du 0 = ξ 0) : u R = η R ∧ du R = ξ R := by
  refine IsSecondOrderSolution.eqOn_Icc_of_eq_left h h'
    ((sphericalWell m hm V₀ R hR).isRegularCoefficient_coefficient ħ E) (b := 0) (c := R)
    (fun x hx => ?_) h0 h1 R ⟨hR.le, le_rfl⟩
  have m' : x ∈ Icc (sphericalWell m hm V₀ R hR).left (sphericalWell m hm V₀ R hR).right :=
    Ioo_subset_Icc_self hx
  rw [hc, waveCoefficient, Scatterer.potential, indicator_of_mem m']
  simp only [sphericalWell]

/-- The derivative at `0` of a bound state is not zero. -/
private theorem deriv_zero_ne {u du : ℝ → ℂ} (h : (sphericalWell m hm V₀ R hR).IsState ħ E u du)
    (h0 : u 0 = 0) (hne : u ≠ 0) : du 0 ≠ 0 := fun c => hne (h.eq_zero h0 c)

/-- A bound state of energy `E < 0` exists exactly if `E > -V₀` and
`q cos qR + κ sin qR = 0`. -/
private theorem isRadialBoundEnergy_iff_det (hħ : 0 < ħ) (hE : E < 0) :
    IsRadialBoundEnergy m hm V₀ R hR ħ E ↔
      0 < E + V₀ ∧
        √(2 * m * (E + V₀)) / ħ * cos (√(2 * m * (E + V₀)) / ħ * R)
          + (sphericalWell m hm V₀ R hR).decayConstant ħ E
            * sin (√(2 * m * (E + V₀)) / ħ * R) = 0 := by
  set S := sphericalWell m hm V₀ R hR with hS
  have r : S.right = R := by simp only [hS, sphericalWell]
  set κ := S.decayConstant ħ E with hκd
  have hκ : 0 < κ := decayConstant_pos hħ hE
  set q := √(2 * m * (E + V₀)) / ħ with hqd
  have decay : ∀ u du, S.IsState ħ E u du →
      (Tendsto u atTop (𝓝 0) ↔ du R = -(κ : ℂ) * u R) := fun u du h => by
    rw [tendsto_atTop_iff h hħ hE, r]
  by_cases hV : 0 < E + V₀
  swap
  · refine iff_of_false ?_ fun h => hV h.1
    rintro ⟨u, du, h, h0, hne, ht⟩
    have h2 := (decay u du h).1 ht
    have hd := deriv_zero_ne h h0 hne
    rw [not_lt] at hV
    rcases hV.lt_or_eq with hV | hV
    · set μ := √(2 * m * -(E + V₀)) / ħ with hμd
      have hμ : 0 < μ := div_pos (sqrt_pos.2 (by nlinarith)) hħ
      obtain ⟨e0, e1⟩ := data_right h (isSecondOrderSolution_cosh 0 0 (du 0) hμ.ne')
        (by rw [hμd, div_pow, sq_sqrt (by nlinarith)]; ring) (by simp [h0]) (by simp)
      rw [e0, e1, sub_zero] at h2
      have C := cosh_pos (μ * R)
      have Sp : 0 < sinh (μ * R) := sinh_pos_iff.2 (mul_pos hμ hR)
      have pos : 0 < cosh (μ * R) + κ * (sinh (μ * R) / μ) := by positivity
      refine mul_ne_zero hd (Complex.ofReal_ne_zero.2 pos.ne') ?_
      push_cast at h2 ⊢
      linear_combination h2
    · obtain ⟨e0, e1⟩ := data_right h (isSecondOrderSolution_affine 0 0 (du 0))
        (by rw [show -V₀ - E = 0 by linarith, mul_zero]) (by simp [h0]) (by simp)
      rw [e0, e1, zero_add, sub_zero] at h2
      have pos : 0 < 1 + κ * R := by positivity
      refine mul_ne_zero hd (Complex.ofReal_ne_zero.2 pos.ne') ?_
      push_cast at h2 ⊢
      linear_combination h2
  have hq : 0 < q := div_pos (sqrt_pos.2 (by positivity)) hħ
  have hq2 : -q ^ 2 = 2 * m / ħ ^ 2 * (-V₀ - E) := by
    rw [hqd, div_pow, sq_sqrt (by positivity)]
    ring
  have values : ∀ u du, S.IsState ħ E u du → u 0 = 0 →
      (du R = -(κ : ℂ) * u R ↔ du 0 * ((q * cos (q * R) + κ * sin (q * R) : ℝ) : ℂ) = 0) := by
    intro u du h h0
    obtain ⟨e0, e1⟩ := data_right h (isSecondOrderSolution_cos 0 0 (du 0) hq.ne') hq2
      (by simp [h0]) (by simp)
    have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
    have e : du R - -(κ : ℂ) * u R
        = du 0 * ((q * cos (q * R) + κ * sin (q * R) : ℝ) : ℂ) / q := by
      rw [e0, e1, sub_zero]
      push_cast
      field_simp
      ring
    rw [← sub_eq_zero, e, div_eq_zero_iff, or_iff_left hq']
  rw [and_iff_right hV]
  constructor
  · rintro ⟨u, du, h, h0, hne, ht⟩
    have := (values u du h h0).1 ((decay u du h).1 ht)
    exact Complex.ofReal_eq_zero.1
      ((mul_eq_zero.1 this).resolve_left (deriv_zero_ne h h0 hne))
  · intro e
    obtain ⟨u, du, h, h0, h1⟩ := S.exists_isState ħ E 0 0 1
    refine ⟨u, du, h, h0, fun c => ?_, (decay u du h).2 ((values u du h h0).2 (by
      rw [e, Complex.ofReal_zero, mul_zero]))⟩
    have d := h.hasDerivAt 0
    rw [c, h1] at d
    exact one_ne_zero (d.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ)))

/-- `q² + κ² = 2mV₀/ħ²`. -/
private theorem sq_add_sq (hE : E < 0) (hV : 0 < E + V₀) :
    (√(2 * m * (E + V₀)) / ħ) ^ 2 + (sphericalWell m hm V₀ R hR).decayConstant ħ E ^ 2
      = 2 * m * V₀ / ħ ^ 2 := by
  have h1 : 0 ≤ 2 * m * -E := by nlinarith
  simp only [decayConstant, sphericalWell]
  rw [div_pow, div_pow, sq_sqrt (by positivity), sq_sqrt h1]
  ring

/-- **The energy of a bound state**: `κ = -q cot qR` with `q² + κ² = 2mV₀/ħ²`. -/
theorem isRadialBoundEnergy_iff (hħ : 0 < ħ) (hE : E < 0) :
    IsRadialBoundEnergy m hm V₀ R hR ħ E ↔
      0 < E + V₀ ∧ (sphericalWell m hm V₀ R hR).decayConstant ħ E
        = -(√(2 * m * (E + V₀)) / ħ * cot (√(2 * m * (E + V₀)) / ħ * R)) := by
  rw [isRadialBoundEnergy_iff_det hħ hE]
  refine and_congr_right fun hV => ?_
  set q := √(2 * m * (E + V₀)) / ħ
  set κ := (sphericalWell m hm V₀ R hR).decayConstant ħ E
  have hq : 0 < q := div_pos (sqrt_pos.2 (by positivity)) hħ
  have hκ : 0 < κ := decayConstant_pos hħ hE
  rw [cot_eq_cos_div_sin]
  by_cases hs : sin (q * R) = 0
  · have hc : cos (q * R) ≠ 0 := fun hc => by
      simpa [hs, hc] using sin_sq_add_cos_sq (q * R)
    simp [hs, hc, hq.ne', hκ.ne']
  · rw [add_comm, add_eq_zero_iff_eq_neg, ← mul_div_assoc, ← neg_div, eq_div_iff hs]

/-- **A square well in three dimensions binds only if it is deep enough**:
`√(2mV₀) R/ħ > π/2`. -/
theorem exists_isRadialBoundEnergy_iff (hV : 0 < V₀) (hħ : 0 < ħ) :
    (∃ E, IsRadialBoundEnergy m hm V₀ R hR ħ E) ↔ π / 2 < √(2 * m * V₀) / ħ * R := by
  set Q := √(2 * m * V₀) / ħ with hQ
  have hQ0 : 0 < Q := div_pos (sqrt_pos.2 (by positivity)) hħ
  have hQ2 : Q ^ 2 = 2 * m * V₀ / ħ ^ 2 := by rw [hQ, div_pow, sq_sqrt (by positivity)]
  constructor
  · rintro ⟨E, h⟩
    have hE := h.neg hħ
    obtain ⟨hEV, e⟩ := (isRadialBoundEnergy_iff_det hħ hE).1 h
    set q := √(2 * m * (E + V₀)) / ħ with hqd
    set κ := (sphericalWell m hm V₀ R hR).decayConstant ħ E with hκd
    have hq : 0 < q := div_pos (sqrt_pos.2 (by positivity)) hħ
    have hκ : 0 < κ := decayConstant_pos hħ hE
    have hqQ : q < Q := by
      have := sq_add_sq (m := m) (hm := hm) (V₀ := V₀) (R := R) (hR := hR) (ħ := ħ) hE hEV
      rw [← hqd, ← hκd, ← hQ2] at this
      exact (pow_lt_pow_iff_left₀ hq.le hQ0.le two_ne_zero).1
        (by linarith [pow_pos hκ 2])
    refine lt_of_not_ge fun hc => ?_
    have hz : q * R < π / 2 := (mul_lt_mul_of_pos_right hqQ hR).trans_le hc
    have hz0 : 0 < q * R := mul_pos hq hR
    have c : 0 < cos (q * R) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hz⟩
    have s : 0 < sin (q * R) := sin_pos_of_pos_of_lt_pi hz0 (by linarith [pi_pos])
    have : 0 < q * cos (q * R) + κ * sin (q * R) := by positivity
    linarith
  · intro h
    -- `q = Q cos θ`, `κ = Q sin θ` with `QR cos θ - θ = π/2`
    set g : ℝ → ℝ := fun θ => Q * R * cos θ - θ with hg
    have hgc : Continuous g := (continuous_const.mul continuous_cos).sub continuous_id
    have mem : π / 2 ∈ Ioo (g (π / 2)) (g 0) := by
      have e0 : g 0 = Q * R := by simp [hg]
      have e1 : g (π / 2) = -(π / 2) := by simp [hg]
      rw [e0, e1]
      exact ⟨by linarith [pi_pos], h⟩
    obtain ⟨θ, hθ, hgθ⟩ := intermediate_value_Ioo' (by positivity) hgc.continuousOn mem
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [pi_pos, hθ.2])
    have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hθ.1], hθ.2⟩
    have hE : -(V₀ * sin θ ^ 2) < 0 := neg_neg_of_pos (by positivity)
    have root : ∀ t : ℝ, 0 ≤ t → √(2 * m * (V₀ * t ^ 2)) / ħ = Q * t := by
      intro t ht
      rw [← mul_assoc, sqrt_mul (by positivity), sqrt_sq ht, hQ, div_mul_eq_mul_div]
    refine ⟨-(V₀ * sin θ ^ 2), (isRadialBoundEnergy_iff_det hħ hE).2 ?_⟩
    have hsum : -(V₀ * sin θ ^ 2) + V₀ = V₀ * cos θ ^ 2 := by
      rw [cos_sq']
      ring
    have hκ : (sphericalWell m hm V₀ R hR).decayConstant ħ (-(V₀ * sin θ ^ 2)) = Q * sin θ := by
      simp only [decayConstant, sphericalWell, neg_neg]
      exact root _ hs.le
    rw [hsum, hκ, root _ hc.le]
    refine ⟨by positivity, ?_⟩
    have arg : Q * cos θ * R = π / 2 + θ := by
      have : Q * R * cos θ - θ = π / 2 := hgθ
      linear_combination this
    rw [arg, add_comm (π / 2), cos_add_pi_div_two, sin_add_pi_div_two]
    ring

/-- **The probability to be outside the range of the force** in a bound state is
`sin²(qR)/(1 + κR)`. -/
theorem probability_outside (hħ : 0 < ħ) {u du : ℝ → ℂ}
    (h : (sphericalWell m hm V₀ R hR).IsState ħ E u du) (h0 : u 0 = 0) (hne : u ≠ 0)
    (ht : Tendsto u atTop (𝓝 0)) :
    IntegrableOn (fun x => ‖u x‖ ^ 2) (Ioi 0) ∧
      (∫ x in Ioi R, ‖u x‖ ^ 2) / (∫ x in Ioi 0, ‖u x‖ ^ 2)
        = sin (√(2 * m * (E + V₀)) / ħ * R) ^ 2
          / (1 + (sphericalWell m hm V₀ R hR).decayConstant ħ E * R) := by
  have hb : IsRadialBoundEnergy m hm V₀ R hR ħ E := ⟨u, du, h, h0, hne, ht⟩
  have hE := hb.neg hħ
  obtain ⟨hV, det⟩ := (isRadialBoundEnergy_iff_det hħ hE).1 hb
  set S := sphericalWell m hm V₀ R hR with hS
  have r : S.right = R := by simp only [hS, sphericalWell]
  set κ := S.decayConstant ħ E with hκd
  set q := √(2 * m * (E + V₀)) / ħ with hqd
  have hq : 0 < q := div_pos (sqrt_pos.2 (by positivity)) hħ
  have hκ : 0 < κ := decayConstant_pos hħ hE
  have hq2 : -q ^ 2 = 2 * m / ħ ^ 2 * (-V₀ - E) := by
    rw [hqd, div_pow, sq_sqrt (by positivity)]
    ring
  have hd := deriv_zero_ne h h0 hne
  set c := ‖du 0‖ / q with hc
  have c0 : 0 < c := div_pos (norm_pos_iff.2 hd) hq
  -- inside
  have inner : ∀ x ∈ Icc 0 R, ‖u x‖ ^ 2 = c ^ 2 * sin (q * x) ^ 2 := by
    intro x hx
    have e := (IsSecondOrderSolution.eqOn_Icc_of_eq_left h
      (isSecondOrderSolution_cos 0 0 (du 0) hq.ne')
      (S.isRegularCoefficient_coefficient ħ E) (b := 0) (c := R) (fun y hy => by
        have m' : y ∈ Icc S.left S.right := Ioo_subset_Icc_self hy
        rw [hq2, waveCoefficient, Scatterer.potential, indicator_of_mem m']
        simp only [hS, sphericalWell]) (by simp [h0]) (by simp) x hx).1
    rw [e, sub_zero, zero_mul, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, hc]
    ring
  -- outside
  have slope : du R = -(κ : ℂ) * u R := by
    have := (tendsto_atTop_iff h hħ hE).1 ht
    rwa [r] at this
  have outer : ∀ x ∈ Ioi R, ‖u x‖ ^ 2
      = c ^ 2 * sin (q * R) ^ 2 * exp (2 * κ * R) * exp (-(2 * κ) * x) := by
    intro x hx
    have e := (IsSecondOrderSolution.eqOn_Ici h
      (isSecondOrderSolution_cosh R (u R) (du R) hκ.ne')
      (S.isRegularCoefficient_coefficient ħ E) (b := R)
      (fun y hy => coefficient_outside_neg hE.le fun m' => not_le.2 hy (r ▸ m'.2))
      (by simp) (by simp)).1 (le_of_lt hx)
    have e' : u x = u R * (exp (-(κ * (x - R))) : ℂ) := by
      rw [e, slope, ← cosh_sub_sinh]
      have : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ.ne'
      push_cast
      field_simp
      ring
    rw [e', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_exp, mul_pow,
      inner R ⟨hR.le, le_rfl⟩, ← exp_natCast_mul, mul_assoc (c ^ 2 * sin (q * R) ^ 2), ← exp_add]
    congr 2
    push_cast
    ring
  have iexp : IntegrableOn (fun x => c ^ 2 * sin (q * R) ^ 2 * exp (2 * κ * R)
      * exp (-(2 * κ) * x)) (Ioi R) :=
    Integrable.const_mul (exp_neg_integrableOn_Ioi R (mul_pos two_pos hκ)) _
  have iout : IntegrableOn (fun x => ‖u x‖ ^ 2) (Ioi R) :=
    IntegrableOn.congr_fun iexp (fun x hx => (outer x hx).symm) measurableSet_Ioi
  have iin : IntervalIntegrable (fun x => ‖u x‖ ^ 2) volume 0 R :=
    ((continuous_iff_continuousAt.2 fun x => (h.hasDerivAt x).continuousAt).norm.pow
      2).intervalIntegrable _ _
  have vout : ∫ x in Ioi R, ‖u x‖ ^ 2 = c ^ 2 * sin (q * R) ^ 2 / (2 * κ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi outer, integral_const_mul,
      integral_exp_mul_Ioi (by linarith)]
    have : exp (2 * κ * R) * exp (-(2 * κ) * R) = 1 := by
      rw [← exp_add, neg_mul, add_neg_cancel, exp_zero]
    rw [neg_div_neg_eq, mul_assoc (c ^ 2 * sin (q * R) ^ 2), ← mul_div_assoc (exp _), this,
      mul_one_div]
  have vin : ∫ x in (0 : ℝ)..R, ‖u x‖ ^ 2
      = c ^ 2 * (R / 2 - sin (q * R) * cos (q * R) / (2 * q)) := by
    have e : ∫ x in (0 : ℝ)..R, ‖u x‖ ^ 2 = ∫ x in (0 : ℝ)..R, c ^ 2 * sin (q * x) ^ 2 := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hR.le] at hx
      exact inner x hx
    rw [e, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => sin x ^ 2) hq.ne', integral_sin_sq,
      mul_zero, sin_zero, smul_eq_mul]
    congr 1
    field_simp
    ring
  have split := intervalIntegral.integral_interval_add_Ioi'
    (f := fun x => ‖u x‖ ^ 2) (μ := volume) iin iout
  have itot : IntegrableOn (fun x => ‖u x‖ ^ 2) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hR.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1 iin).union iout
  refine ⟨itot, ?_⟩
  rw [← split, vin, vout]
  have s0 : sin (q * R) ≠ 0 := fun s0 => by
    have : cos (q * R) = 0 := by
      rw [s0, mul_zero, add_zero] at det
      exact (mul_eq_zero.1 det).resolve_left hq.ne'
    simpa [s0, this] using sin_sq_add_cos_sq (q * R)
  have cs : cos (q * R) = -(κ * sin (q * R)) / q := by
    rw [eq_div_iff hq.ne']
    linear_combination det
  have s2 : sin (q * R) ^ 2 * (q ^ 2 + κ ^ 2) = q ^ 2 := by
    have := sin_sq_add_cos_sq (q * R)
    rw [cs, div_pow] at this
    field_simp at this
    linear_combination this
  have total : R / 2 - sin (q * R) * cos (q * R) / (2 * q) + sin (q * R) ^ 2 / (2 * κ)
      = (1 + κ * R) / (2 * κ) := by
    rw [cs]
    rw [mul_comm q R] at s2 ⊢
    field_simp
    linear_combination s2
  have e : c ^ 2 * (R / 2 - sin (q * R) * cos (q * R) / (2 * q))
      + c ^ 2 * sin (q * R) ^ 2 / (2 * κ) = c ^ 2 * ((1 + κ * R) / (2 * κ)) := by
    rw [← total]
    ring
  have : 0 < 1 + κ * R := by positivity
  rw [e]
  field_simp

/-! ### The measured numbers

Units: MeV and fm, with `c = 1`. Then `ħ = 197.327`, the reduced mass is `938.918/2`, the range
is `2.1` and the energy is `-2.2246`. -/

theorem reduced_mass_pos : (0 : ℝ) < 938.918 / 2 := by norm_num

theorem range_pos : (0 : ℝ) < 2.1 := by norm_num

/-- The bound state of the deuteron: energy `-2.2246 MeV` in a well of depth `V₀` MeV. -/
def IsDeuteronDepth (V₀ : ℝ) : Prop :=
  IsRadialBoundEnergy (938.918 / 2) reduced_mass_pos V₀ 2.1 range_pos 197.327 (-2.2246)

private theorem kappa_bounds (V₀ : ℝ) :
    0.486 < (sphericalWell (938.918 / 2) reduced_mass_pos V₀ 2.1 range_pos).decayConstant
        197.327 (-2.2246) * 2.1 ∧
      (sphericalWell (938.918 / 2) reduced_mass_pos V₀ 2.1 range_pos).decayConstant
        197.327 (-2.2246) * 2.1 < 0.487 := by
  simp only [decayConstant, sphericalWell]
  have h1 : (0.2316 : ℝ) * 197.327 < √(2 * (938.918 / 2) * -(-2.2246)) :=
    (lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : √(2 * (938.918 / 2) * -(-2.2246)) < (0.2317 : ℝ) * 197.327 :=
    (sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
  constructor <;> linarith

/-- The function whose zero `w = qR - π/2` gives the ground state is increasing. -/
private theorem depth_function {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (fun w => (π / 2 + w) * sin w - b * cos w) (Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  have hs : sin x < sin y := strictMonoOn_sin ⟨by linarith [hx.1, pi_pos], hx.2⟩
    ⟨by linarith [hy.1, pi_pos], hy.2⟩ hxy
  have hc : cos y < cos x := strictAntiOn_cos ⟨hx.1, by linarith [hx.2, pi_pos]⟩
    ⟨hy.1, by linarith [hy.2, pi_pos]⟩ hxy
  have h0 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos])
  have h1 : (π / 2 + x) * sin x < (π / 2 + y) * sin y :=
    mul_lt_mul'' (by linarith) hs (by linarith [hx.1, pi_pos]) h0
  have h2 := mul_lt_mul_of_pos_left hc hb
  simp only
  linarith

private theorem depth_signs {b : ℝ} (h1 : 0.486 < b) (h2 : b < 0.487) :
    (π / 2 + 0.2393) * sin 0.2393 - b * cos 0.2393 < 0 ∧
      0 < (π / 2 + 0.289) * sin 0.289 - b * cos 0.289 := by
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  constructor
  · have s : sin 0.2393 ≤ 0.2393 := sin_le (by norm_num)
    have c : 1 - 0.2393 ^ 2 / 2 ≤ cos 0.2393 := one_sub_sq_div_two_le_cos
    have s0 : 0 ≤ sin 0.2393 :=
      sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith)
    have m1 : (π / 2 + 0.2393) * sin 0.2393 ≤ 1.8101 * 0.2393 :=
      mul_le_mul (by linarith) s s0 (by norm_num)
    have m2 : 0.486 * (1 - 0.2393 ^ 2 / 2) ≤ b * cos 0.2393 :=
      mul_le_mul h1.le c (by norm_num) (by linarith)
    norm_num at m1 m2 ⊢
    linarith
  · have s : 0.289 - 0.289 ^ 3 / 6 ≤ sin 0.289 := sin_ge_sub_cube (by norm_num)
    have c : cos 0.289 ≤ 1 - 0.289 ^ 2 / 2 + 0.289 ^ 4 * (5 / 96) := by
      have := (abs_le.1 (cos_bound (x := 0.289) (by norm_num [abs_of_nonneg]))).2
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.289)] at this
      linarith
    have c0 : 0 ≤ cos 0.289 :=
      cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have m1 : 1.8597 * (0.289 - 0.289 ^ 3 / 6) ≤ (π / 2 + 0.289) * sin 0.289 :=
      mul_le_mul (by linarith) s (by norm_num) (by linarith)
    have m2 : b * cos 0.289 ≤ 0.487 * (1 - 0.289 ^ 2 / 2 + 0.289 ^ 4 * (5 / 96)) :=
      mul_le_mul h2.le c c0 (by norm_num)
    norm_num at m1 m2 ⊢
    linarith

/-- The determinant condition in terms of `w = qR - π/2`. -/
private theorem isDeuteronDepth_iff (V₀ : ℝ) :
    IsDeuteronDepth V₀ ↔ 0 < -2.2246 + V₀ ∧
      ∀ w, w = √(2 * (938.918 / 2) * (-2.2246 + V₀)) / 197.327 * 2.1 - π / 2 →
        (π / 2 + w) * sin w
          - (sphericalWell (938.918 / 2) reduced_mass_pos V₀ 2.1 range_pos).decayConstant
            197.327 (-2.2246) * 2.1 * cos w = 0 := by
  rw [IsDeuteronDepth, isRadialBoundEnergy_iff_det (by norm_num) (by norm_num)]
  refine and_congr_right fun _ => ?_
  rw [forall_eq]
  set q := √(2 * (938.918 / 2) * (-2.2246 + V₀)) / 197.327
  set κ := (sphericalWell (938.918 / 2) reduced_mass_pos V₀ 2.1 range_pos).decayConstant
    197.327 (-2.2246)
  have e : (π / 2 + (q * 2.1 - π / 2)) * sin (q * 2.1 - π / 2)
      - κ * 2.1 * cos (q * 2.1 - π / 2)
      = -2.1 * (q * cos (q * 2.1) + κ * sin (q * 2.1)) := by
    rw [sin_sub_pi_div_two, cos_sub_pi_div_two]
    ring
  rw [e, mul_eq_zero, or_iff_right (by norm_num)]

/-- **There is a depth between 33 and 35 MeV** that gives the measured binding energy. -/
theorem deuteron_depth_exists : ∃ V₀, 33 < V₀ ∧ V₀ < 35 ∧ IsDeuteronDepth V₀ := by
  set b := (sphericalWell (938.918 / 2) reduced_mass_pos 0 2.1 range_pos).decayConstant
    197.327 (-2.2246) * 2.1 with hb
  obtain ⟨b1, b2⟩ := kappa_bounds 0
  rw [← hb] at b1 b2
  obtain ⟨s1, s2⟩ := depth_signs b1 b2
  have hc : Continuous fun w => (π / 2 + w) * sin w - b * cos w :=
    ((continuous_const.add continuous_id).mul continuous_sin).sub
      (continuous_const.mul continuous_cos)
  obtain ⟨w, hw, e⟩ := intermediate_value_Ioo (by norm_num : (0.2393 : ℝ) ≤ 0.289)
    hc.continuousOn (show (0 : ℝ) ∈ Ioo _ _ from ⟨s1, s2⟩)
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  set z := π / 2 + w with hz
  have z1 : 1.81 < z := by
    have := hw.1
    norm_num at this ⊢
    linarith
  have z2 : z < 1.86 := by
    have := hw.2
    norm_num at this ⊢
    linarith
  set V := (z * 197.327 / 2.1) ^ 2 / 938.918 + 2.2246 with hV
  have eV : V = z ^ 2 * (197.327 ^ 2 / (2.1 ^ 2 * 938.918)) + 2.2246 := by
    rw [hV]
    ring
  have lo : 1.81 ^ 2 < z ^ 2 := pow_lt_pow_left₀ z1 (by norm_num) two_ne_zero
  have hi : z ^ 2 < 1.86 ^ 2 := pow_lt_pow_left₀ z2 (by linarith) two_ne_zero
  have q : √(2 * (938.918 / 2) * (-2.2246 + V)) / 197.327 * 2.1 = z := by
    have : 2 * (938.918 / 2) * (-2.2246 + V) = (z * 197.327 / 2.1) ^ 2 := by
      rw [hV]
      ring
    rw [this, sqrt_sq (by positivity)]
    ring
  refine ⟨V, ?_, ?_, (isDeuteronDepth_iff V).2 ⟨?_, fun w' hw' => ?_⟩⟩
  · rw [eV]
    norm_num at lo ⊢
    linarith
  · rw [eV]
    norm_num at hi ⊢
    linarith
  · rw [eV]
    norm_num
    positivity
  · have : w' = w := by
      rw [hw', q, hz]
      ring
    have same : (sphericalWell (938.918 / 2) reduced_mass_pos V 2.1 range_pos).decayConstant
        197.327 (-2.2246) * 2.1 = b := by
      rw [hb]
      simp only [decayConstant, sphericalWell]
    rw [this, same]
    exact e

/-- **The depth of the potential of the deuteron**: every well of range `2.1 fm` whose ground
state (`qR < π`: no node) has the measured binding energy is between 33 and 35 MeV deep, and in
that state the probability to be outside the range of the force exceeds one half. -/
theorem deuteron_depth_and_probability {V₀ : ℝ} (h : IsDeuteronDepth V₀)
    (hnode : √(2 * (938.918 / 2) * (-2.2246 + V₀)) / 197.327 * 2.1 < π) :
    33 < V₀ ∧ V₀ < 35 ∧ ∀ u du : ℝ → ℂ,
      (sphericalWell (938.918 / 2) reduced_mass_pos V₀ 2.1 range_pos).IsState 197.327 (-2.2246)
        u du → u 0 = 0 → u ≠ 0 → Tendsto u atTop (𝓝 0) →
      1 / 2 < (∫ x in Ioi (2.1 : ℝ), ‖u x‖ ^ 2) / ∫ x in Ioi (0 : ℝ), ‖u x‖ ^ 2 := by
  obtain ⟨hV, det⟩ := (isDeuteronDepth_iff V₀).1 h
  obtain ⟨b1, b2⟩ := kappa_bounds V₀
  set b := (sphericalWell (938.918 / 2) reduced_mass_pos V₀ 2.1 range_pos).decayConstant
    197.327 (-2.2246) * 2.1 with hb
  set z := √(2 * (938.918 / 2) * (-2.2246 + V₀)) / 197.327 * 2.1 with hz
  have e := det (z - π / 2) rfl
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have hz0 : 0 < z := by
    have : 0 < √(2 * (938.918 / 2) * (-2.2246 + V₀)) := sqrt_pos.2 (by positivity)
    positivity
  -- the node condition puts `w` into `(0, π/2)`
  have w0 : 0 < z - π / 2 := by
    refine lt_of_not_ge fun hw => ?_
    have s : sin (z - π / 2) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le hw (by linarith)
    have c : 0 < cos (z - π / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith [pi_pos]⟩
    have h1 : (π / 2 + (z - π / 2)) * sin (z - π / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) s
    have h2 : 0 < b * cos (z - π / 2) := mul_pos (by linarith) c
    linarith
  obtain ⟨s1, s2⟩ := depth_signs b1 b2
  have mono := depth_function (show 0 < b by linarith)
  have mem : z - π / 2 ∈ Icc 0 (π / 2) := ⟨w0.le, by linarith⟩
  have m1 : (0.2393 : ℝ) ∈ Icc 0 (π / 2) := ⟨by norm_num, by norm_num; linarith⟩
  have m2 : (0.289 : ℝ) ∈ Icc 0 (π / 2) := ⟨by norm_num, by norm_num; linarith⟩
  have l1 : 0.2393 < z - π / 2 := (mono.lt_iff_lt m1 mem).1 (s1.trans_eq e.symm)
  have l2 : z - π / 2 < 0.289 := (mono.lt_iff_lt mem m2).1 (e.trans_lt s2)
  have z1 : 1.81 < z := by
    norm_num at l1 ⊢
    linarith
  have z2 : z < 1.86 := by
    norm_num at l2 ⊢
    linarith
  have eV : V₀ = z ^ 2 * (197.327 ^ 2 / (2.1 ^ 2 * 938.918)) + 2.2246 := by
    rw [hz, mul_pow, div_pow, sq_sqrt (by positivity)]
    ring
  have lo : 1.81 ^ 2 < z ^ 2 := pow_lt_pow_left₀ z1 (by norm_num) two_ne_zero
  have hi : z ^ 2 < 1.86 ^ 2 := pow_lt_pow_left₀ z2 hz0.le two_ne_zero
  refine ⟨?_, ?_, fun u du hs h0 hne ht => ?_⟩
  · rw [eV]
    norm_num at lo ⊢
    linarith
  · rw [eV]
    norm_num at hi ⊢
    linarith
  · rw [(probability_outside (by norm_num) hs h0 hne ht).2]
    have arg : sin z = cos (z - π / 2) := by rw [cos_sub_pi_div_two]
    have bR : 1 + (sphericalWell (938.918 / 2) reduced_mass_pos V₀ 2.1
        range_pos).decayConstant 197.327 (-2.2246) * 2.1 = 1 + b := by rw [hb]
    rw [← hz, bR, arg, lt_div_iff₀ (by linarith)]
    have c : 0.958 ≤ cos (z - π / 2) := by
      refine le_trans ?_ one_sub_sq_div_two_le_cos
      have := pow_le_pow_left₀ w0.le l2.le 2
      norm_num at this ⊢
      linarith
    have := pow_le_pow_left₀ (by norm_num) c 2
    norm_num at this b2 ⊢
    linarith

end PhysicsMath.NuclearPhysics
