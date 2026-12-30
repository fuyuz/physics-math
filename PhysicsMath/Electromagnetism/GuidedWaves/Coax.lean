module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Electromagnetism.GuidedWaves.Line
public import PhysicsMath.Optics.Interfaces.Vacuum

/-!
# The coaxial cable

Between two coaxial conducting cylinders with the radii `a < b` the fields
`E = V(t,z) r̂/(r ln(b/a))`, `B = I(t,z) φ̂/(2πr)` satisfy Maxwell's equations exactly if `V` and
`I` obey the equations of a line with `C = 2π/ln(b/a)` and `L = ln(b/a)/(2π)`. So `LC = 1`: the
waves run with the speed of light, and the impedance is `Z = ln(b/a)/(2π)`. The charge per length
of the inner conductor is `CV`, its current is `I`, and the power through a cross section is `VI`.

## Physical assumptions
- **The vacuum Maxwell equations**, `MaxwellAt vacuum`, between the cylinders.
- **Perfectly conducting walls**: `n × E = 0` and `n · B = 0` (`coax_walls`).

Heaviside–Lorentz units with `c = 1`. The cable is along the `z` axis, `x = (t, x, y, z)`.

## Main definitions
- `coaxFieldE a b V`, `coaxFieldB I`
- `coaxInductance a b`, `coaxCapacitance a b`

## Main results
- `maxwellAt_coax_iff`: Maxwell's equations are the equations of the line
- `speed_coax`, `impedance_coax`
- `charge_coax`, `current_coax`, `voltage_coax`, `flux_coax`, `power_coax`

## References
- J. D. Jackson, *Classical Electrodynamics*, §8
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski PhysicsMath.Optics.Interfaces

namespace PhysicsMath.Electromagnetism.GuidedWaves

/-- The electric field `E = V(t,z) r̂/(r ln(b/a))` of a coaxial cable. -/
noncomputable def coaxFieldE (a b : ℝ) (V : (Fin 2 → ℝ) → ℝ) : VectorField ℝ := fun x =>
  ![V ![x 0, x 3] / Real.log (b / a) * (x 1 / (x 1 ^ 2 + x 2 ^ 2)),
    V ![x 0, x 3] / Real.log (b / a) * (x 2 / (x 1 ^ 2 + x 2 ^ 2)), 0]

/-- The magnetic field `B = I(t,z) φ̂/(2πr)` of a coaxial cable. -/
noncomputable def coaxFieldB (I : (Fin 2 → ℝ) → ℝ) : VectorField ℝ := fun x =>
  ![-(I ![x 0, x 3] / (2 * Real.pi) * (x 2 / (x 1 ^ 2 + x 2 ^ 2))),
    I ![x 0, x 3] / (2 * Real.pi) * (x 1 / (x 1 ^ 2 + x 2 ^ 2)), 0]

/-- The inductance per length `L = ln(b/a)/(2π)`. -/
noncomputable def coaxInductance (a b : ℝ) : ℝ := Real.log (b / a) / (2 * Real.pi)

/-- The capacitance per length `C = 2π/ln(b/a)`. -/
noncomputable def coaxCapacitance (a b : ℝ) : ℝ := 2 * Real.pi / Real.log (b / a)

variable {a b : ℝ} {V I : (Fin 2 → ℝ) → ℝ}

/-- The derivatives of a product of a function of `(t, z)` and a function of the transverse
position. -/
private theorem partialDeriv_profile {f : (Fin 2 → ℝ) → ℝ} {x : FourVector}
    (hf : DifferentiableAt ℝ f ![x 0, x 3]) (hx : x 1 ^ 2 + x 2 ^ 2 ≠ 0) (c : ℝ)
    {j : Fin 4} (hj : j = 1 ∨ j = 2) :
    let g := fun y : FourVector => f ![y 0, y 3] / c * (y j / (y 1 ^ 2 + y 2 ^ 2))
    let r := x 1 ^ 2 + x 2 ^ 2
    DifferentiableAt ℝ g x ∧
    partialDeriv 0 g x = partialDeriv 0 f ![x 0, x 3] / c * (x j / r) ∧
    partialDeriv 3 g x = partialDeriv 1 f ![x 0, x 3] / c * (x j / r) ∧
    (∀ k : Fin 4, k = 1 ∨ k = 2 → partialDeriv k g x
      = f ![x 0, x 3] / c * (((if j = k then 1 else 0) * r - x j * (2 * x k)) / r ^ 2)) := by
  intro g r
  set P : FourVector →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 3] with hP
  have eP : ∀ y : FourVector, P y = ![y 0, y 3] := fun y => by
    funext i
    fin_cases i <;> rfl
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 4) x
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 4) x
  have hjj := hasFDerivAt_apply (𝕜 := ℝ) j x
  have hr := (h1.pow 2).add (h2.pow 2)
  have hf' : HasFDerivAt (fun y : FourVector => f ![y 0, y 3])
      ((fderiv ℝ f ![x 0, x 3]).comp P) x := by
    have := (eP x ▸ hf.hasFDerivAt : HasFDerivAt f _ (P x)).comp x P.hasFDerivAt
    simpa only [Function.comp_def, eP] using this
  have h : HasFDerivAt g _ x :=
    (hf'.mul_const c⁻¹).mul (hjj.mul ((hasDerivAt_inv hx).comp_hasFDerivAt x hr))
  have eP0 : P (Pi.single 0 1) = Pi.single 0 1 := by
    rw [eP]
    funext i
    fin_cases i <;> simp
  have eP3 : P (Pi.single 3 1) = Pi.single 1 1 := by
    rw [eP]
    funext i
    fin_cases i <;> simp
  have eP1 : ∀ k : Fin 4, k = 1 ∨ k = 2 → P (Pi.single k 1) = 0 := by
    intro k hk
    rw [eP]
    funext i
    rcases hk with rfl | rfl <;> fin_cases i <;> simp
  refine ⟨h.differentiableAt, ?_, ?_, fun k hk => ?_⟩
  · rw [partialDeriv, h.fderiv]
    rcases hj with rfl | rfl <;> simp [eP0, partialDeriv, r, div_eq_mul_inv] <;> ring
  · rw [partialDeriv, h.fderiv]
    rcases hj with rfl | rfl <;> simp [eP3, partialDeriv, r, div_eq_mul_inv] <;> ring
  · rw [partialDeriv, h.fderiv]
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
      simp [eP1, r, div_eq_mul_inv] <;> field_simp <;> first | exact Or.inl trivial | ring

/-- **Maxwell's equations of the coaxial fields are the equations of the line**, at every point off
the axis. -/
theorem maxwellAt_coax_iff (hlog : Real.log (b / a) ≠ 0) {x : FourVector}
    (hx : x 1 ^ 2 + x 2 ^ 2 ≠ 0) (hV : DifferentiableAt ℝ V ![x 0, x 3])
    (hI : DifferentiableAt ℝ I ![x 0, x 3]) :
    MaxwellAt vacuum (coaxFieldE a b V) (coaxFieldB I) x ↔
      partialDeriv 1 V ![x 0, x 3] = -coaxInductance a b * partialDeriv 0 I ![x 0, x 3] ∧
      partialDeriv 1 I ![x 0, x 3] = -coaxCapacitance a b * partialDeriv 0 V ![x 0, x 3] := by
  set ℓ := Real.log (b / a) with hℓ
  have E1 := partialDeriv_profile hV hx ℓ (j := 1) (Or.inl rfl)
  have E2 := partialDeriv_profile hV hx ℓ (j := 2) (Or.inr rfl)
  have B1 := partialDeriv_profile hI hx (2 * Real.pi) (j := 1) (Or.inl rfl)
  have B2 := partialDeriv_profile hI hx (2 * Real.pi) (j := 2) (Or.inr rfl)
  dsimp only at E1 E2 B1 B2
  have eE0 : (fun y => coaxFieldE a b V y 0)
      = fun y => V ![y 0, y 3] / ℓ * (y 1 / (y 1 ^ 2 + y 2 ^ 2)) := rfl
  have eE1 : (fun y => coaxFieldE a b V y 1)
      = fun y => V ![y 0, y 3] / ℓ * (y 2 / (y 1 ^ 2 + y 2 ^ 2)) := rfl
  have eE2 : (fun y => coaxFieldE a b V y 2) = fun _ => 0 := rfl
  have eB0 : (fun y => coaxFieldB I y 0)
      = fun y => -(I ![y 0, y 3] / (2 * Real.pi) * (y 2 / (y 1 ^ 2 + y 2 ^ 2))) := rfl
  have eB1 : (fun y => coaxFieldB I y 1)
      = fun y => I ![y 0, y 3] / (2 * Real.pi) * (y 1 / (y 1 ^ 2 + y 2 ^ 2)) := rfl
  have eB2 : (fun y => coaxFieldB I y 2) = fun _ => 0 := rfl
  have nB : ∀ k : Fin 4, partialDeriv k
      (fun y : FourVector => -(I ![y 0, y 3] / (2 * Real.pi) * (y 2 / (y 1 ^ 2 + y 2 ^ 2)))) x
      = -partialDeriv k
        (fun y : FourVector => I ![y 0, y 3] / (2 * Real.pi) * (y 2 / (y 1 ^ 2 + y 2 ^ 2))) x :=
    fun k => partialDeriv_neg ..
  have gauss : spatialDiv (coaxFieldE a b V) x = 0 := by
    simp only [spatialDiv, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = 3 from rfl, eE0, eE1, eE2, partialDeriv_const, add_zero]
    rw [E1.2.2.2 1 (Or.inl rfl), E2.2.2.2 2 (Or.inr rfl)]
    simp only [↓reduceIte]
    field_simp
    ring
  have gaussB : spatialDiv (coaxFieldB I) x = 0 := by
    simp only [spatialDiv, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = 3 from rfl, eB0, eB1, eB2, partialDeriv_const, add_zero]
    rw [nB, B2.2.2.2 1 (Or.inl rfl), B1.2.2.2 2 (Or.inr rfl)]
    simp only [Fin.reduceEq, ↓reduceIte]
    ring
  -- the two radial components of each law
  set α := partialDeriv 1 V ![x 0, x 3] + coaxInductance a b * partialDeriv 0 I ![x 0, x 3] with hα
  set β := partialDeriv 1 I ![x 0, x 3] + coaxCapacitance a b * partialDeriv 0 V ![x 0, x 3] with hβ
  set r := x 1 ^ 2 + x 2 ^ 2 with hr
  have amp : ∀ i : Fin 3, spatialCurl (coaxFieldB I) x i
      - partialDeriv 0 (fun y => coaxFieldE a b V y i) x
      = ![-(β / (2 * Real.pi) * (x 1 / r)), -(β / (2 * Real.pi) * (x 2 / r)), 0] i := by
    have hC : coaxCapacitance a b / (2 * Real.pi) = ℓ⁻¹ := by
      rw [coaxCapacitance, ← hℓ]
      field_simp
    have eβ : β / (2 * Real.pi) = partialDeriv 1 I ![x 0, x 3] / (2 * Real.pi)
        + partialDeriv 0 V ![x 0, x 3] / ℓ := by
      rw [hβ, add_div, mul_div_right_comm, hC, inv_mul_eq_div]
    intro i
    fin_cases i <;> simp only [spatialCurl, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, eE0, eE1, eE2, eB0, eB1, eB2, partialDeriv_const,
      zero_sub, sub_zero]
    · rw [B1.2.2.1, E1.2.1, eβ]
      ring
    · rw [nB, B2.2.2.1, E2.2.1, eβ]
      ring
    · rw [nB, B1.2.2.2 1 (Or.inl rfl), B2.2.2.2 2 (Or.inr rfl)]
      simp only [↓reduceIte]
      have hr0 : r ≠ 0 := hx
      field_simp
      rw [hr]
      ring
  have far : ∀ i : Fin 3, spatialCurl (coaxFieldE a b V) x i
      + partialDeriv 0 (fun y => coaxFieldB I y i) x
      = ![-(α / ℓ * (x 2 / r)), α / ℓ * (x 1 / r), 0] i := by
    have hL : coaxInductance a b / ℓ = (2 * Real.pi)⁻¹ := by
      rw [coaxInductance, ← hℓ]
      field_simp
    have eα : α / ℓ = partialDeriv 1 V ![x 0, x 3] / ℓ
        + partialDeriv 0 I ![x 0, x 3] / (2 * Real.pi) := by
      rw [hα, add_div, mul_div_right_comm, hL, inv_mul_eq_div]
    intro i
    fin_cases i <;> simp only [spatialCurl, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, eE0, eE1, eE2, eB0, eB1, eB2, partialDeriv_const,
      zero_sub, sub_zero, add_zero]
    · rw [E2.2.2.1, nB, B2.2.1, eα]
      ring
    · rw [E1.2.2.1, B1.2.1, eα]
      ring
    · rw [E2.2.2.2 1 (Or.inl rfl), E1.2.2.2 2 (Or.inr rfl)]
      simp only [Fin.reduceEq, ↓reduceIte]
      ring
  have zero_of : ∀ γ : ℝ, γ * (x 1 / r) = 0 → γ * (x 2 / r) = 0 → γ = 0 := by
    intro γ h1 h2
    have e : γ * (x 1 / r) * x 1 + γ * (x 2 / r) * x 2 = γ := by
      field_simp
      rw [hr]
    rw [← e, h1, h2, zero_mul, zero_mul, add_zero]
  have goal : (partialDeriv 1 V ![x 0, x 3] = -coaxInductance a b * partialDeriv 0 I ![x 0, x 3] ∧
      partialDeriv 1 I ![x 0, x 3] = -coaxCapacitance a b * partialDeriv 0 V ![x 0, x 3])
      ↔ α = 0 ∧ β = 0 := by
    rw [hα, hβ, neg_mul, neg_mul, ← add_eq_zero_iff_eq_neg, ← add_eq_zero_iff_eq_neg]
  rw [goal]
  constructor
  · intro h
    have am : ∀ i, spatialCurl (coaxFieldB I) x i
        - partialDeriv 0 (fun y => coaxFieldE a b V y i) x = 0 := fun i => by
      have := h.ampere i
      simp only [vacuum, inv_one, one_smul] at this
      exact sub_eq_zero.2 this
    have fa : ∀ i, spatialCurl (coaxFieldE a b V) x i
        + partialDeriv 0 (fun y => coaxFieldB I y i) x = 0 := fun i => by
      rw [h.faraday i, neg_add_cancel]
    have a0 := (amp 0).symm.trans (am 0)
    have a1 := (amp 1).symm.trans (am 1)
    have f0 := (far 0).symm.trans (fa 0)
    have f1 := (far 1).symm.trans (fa 1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_eq_zero] at a0 a1 f0 f1
    have h1 := zero_of _ f1 f0
    have h2 := zero_of _ a0 a1
    exact ⟨(div_eq_zero_iff.1 h1).resolve_right hlog,
      (div_eq_zero_iff.1 h2).resolve_right Real.two_pi_pos.ne'⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by simp only [vacuum, one_smul, gauss], fun i => ?_, gaussB, fun i => ?_⟩
    · simp only [vacuum, inv_one, one_smul]
      refine sub_eq_zero.1 ((amp i).trans ?_)
      fin_cases i <;> simp [h2]
    · refine eq_neg_of_add_eq_zero_left ((far i).trans ?_)
      fin_cases i <;> simp [h1]

/-- `ln(b/a) > 0` for `0 < a < b`. -/
theorem log_radii_pos (ha : 0 < a) (hab : a < b) : 0 < Real.log (b / a) :=
  Real.log_pos ((one_lt_div ha).2 hab)

theorem coaxInductance_pos (ha : 0 < a) (hab : a < b) : 0 < coaxInductance a b :=
  div_pos (log_radii_pos ha hab) Real.two_pi_pos

theorem coaxCapacitance_pos (ha : 0 < a) (hab : a < b) : 0 < coaxCapacitance a b :=
  div_pos Real.two_pi_pos (log_radii_pos ha hab)

theorem coaxInductance_mul_capacitance (ha : 0 < a) (hab : a < b) :
    coaxInductance a b * coaxCapacitance a b = 1 := by
  have := (log_radii_pos ha hab).ne'
  rw [coaxInductance, coaxCapacitance]
  field_simp

/-- The waves on a coaxial cable run with the speed of light. -/
theorem speed_coax (ha : 0 < a) (hab : a < b) :
    speed (coaxInductance a b) (coaxCapacitance a b) = 1 := by
  rw [speed, coaxInductance_mul_capacitance ha hab, Real.sqrt_one, inv_one]

/-- The impedance of a coaxial cable is `Z = ln(b/a)/(2π)`. -/
theorem impedance_coax (ha : 0 < a) (hab : a < b) :
    impedance (coaxInductance a b) (coaxCapacitance a b) = Real.log (b / a) / (2 * Real.pi) := by
  rw [impedance_eq_mul_speed (coaxInductance_pos ha hab) (coaxCapacitance_pos ha hab),
    speed_coax ha hab, mul_one, coaxInductance]

/-- **Perfectly conducting walls**: on every cylinder around the axis, `E` has no tangential and
`B` no radial component. -/
theorem coax_walls (x : FourVector) :
    coaxFieldE a b V x 2 = 0 ∧
    x 1 * coaxFieldE a b V x 1 - x 2 * coaxFieldE a b V x 0 = 0 ∧
    x 1 * coaxFieldB I x 0 + x 2 * coaxFieldB I x 1 = 0 := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [coaxFieldE, coaxFieldB] <;> ring

private theorem coax_components {x : FourVector} {r θ : ℝ} (hr : r ≠ 0) (h1 : x 1 = r * Real.cos θ)
    (h2 : x 2 = r * Real.sin θ) :
    coaxFieldE a b V x 0 = V ![x 0, x 3] / Real.log (b / a) * (Real.cos θ / r) ∧
    coaxFieldE a b V x 1 = V ![x 0, x 3] / Real.log (b / a) * (Real.sin θ / r) ∧
    coaxFieldB I x 0 = -(I ![x 0, x 3] / (2 * Real.pi) * (Real.sin θ / r)) ∧
    coaxFieldB I x 1 = I ![x 0, x 3] / (2 * Real.pi) * (Real.cos θ / r) := by
  have e : x 1 ^ 2 + x 2 ^ 2 = r ^ 2 := by
    rw [h1, h2]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  have q : ∀ u : ℝ, r * u / r ^ 2 = u / r := fun u => by field_simp
  simp only [coaxFieldE, coaxFieldB, Matrix.cons_val_zero, Matrix.cons_val_one, e]
  rw [h1, h2, q, q]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `(e_r · (A e_r/r)) r = A` on a circle. -/
private theorem circle_integrand (A θ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    (Real.cos θ * (A * (Real.cos θ / r)) + Real.sin θ * (A * (Real.sin θ / r))) * r = A := by
  field_simp
  linear_combination A * Real.cos_sq_add_sin_sq θ

/-- **The charge per length** of the inner conductor, `∮ E_r r dθ`, is `CV`. -/
theorem charge_coax (t z : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
        (Real.cos θ * coaxFieldE a b V ![t, r * Real.cos θ, r * Real.sin θ, z] 0
          + Real.sin θ * coaxFieldE a b V ![t, r * Real.cos θ, r * Real.sin θ, z] 1) * r
      = coaxCapacitance a b * V ![t, z] := by
  have e : ∀ θ : ℝ, (Real.cos θ * coaxFieldE a b V ![t, r * Real.cos θ, r * Real.sin θ, z] 0
      + Real.sin θ * coaxFieldE a b V ![t, r * Real.cos θ, r * Real.sin θ, z] 1) * r
      = V ![t, z] / Real.log (b / a) := by
    intro θ
    obtain ⟨h0, h1, -⟩ := coax_components (a := a) (b := b) (V := V) (I := V)
      (x := ![t, r * Real.cos θ, r * Real.sin θ, z]) (θ := θ) hr rfl rfl
    rw [h0, h1]
    exact circle_integrand _ θ hr
  simp only [e, intervalIntegral.integral_const, sub_zero, smul_eq_mul, coaxCapacitance]
  ring

/-- **The current** of the inner conductor, `∮ B_φ r dθ`, is `I`. -/
theorem current_coax (t z : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
        (-Real.sin θ * coaxFieldB I ![t, r * Real.cos θ, r * Real.sin θ, z] 0
          + Real.cos θ * coaxFieldB I ![t, r * Real.cos θ, r * Real.sin θ, z] 1) * r
      = I ![t, z] := by
  have e : ∀ θ : ℝ, (-Real.sin θ * coaxFieldB I ![t, r * Real.cos θ, r * Real.sin θ, z] 0
      + Real.cos θ * coaxFieldB I ![t, r * Real.cos θ, r * Real.sin θ, z] 1) * r
      = I ![t, z] / (2 * Real.pi) := by
    intro θ
    obtain ⟨-, -, h0, h1⟩ := coax_components (a := 1) (b := 1) (V := I) (I := I)
      (x := ![t, r * Real.cos θ, r * Real.sin θ, z]) (θ := θ) hr rfl rfl
    rw [h0, h1]
    refine Eq.trans ?_ (circle_integrand (I ![t, z] / (2 * Real.pi)) θ hr)
    simp only [Matrix.cons_val_zero, Matrix.cons_val]
    ring
  simp only [e, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

/-- **The voltage** between the conductors, `∫_a^b E_r dr`, is `V`. -/
theorem voltage_coax (ha : 0 < a) (hab : a < b) (t z : ℝ) :
    ∫ r in a..b, coaxFieldE a b V ![t, r, 0, z] 0 = V ![t, z] := by
  have e : ∀ r ∈ Set.uIcc a b, coaxFieldE a b V ![t, r, 0, z] 0
      = V ![t, z] / Real.log (b / a) * r⁻¹ := by
    intro r hr
    rw [Set.uIcc_of_le hab.le] at hr
    have hr0 : r ≠ 0 := (ha.trans_le hr.1).ne'
    obtain ⟨h0, -⟩ := coax_components (a := a) (b := b) (V := V) (I := V)
      (x := ![t, r, 0, z]) (θ := 0) (r := r) hr0 (by simp) (by simp)
    simp [h0, Real.cos_zero, one_div]
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul,
    integral_inv_of_pos ha (ha.trans hab), div_mul_cancel₀ _ (log_radii_pos ha hab).ne']

/-- **The magnetic flux** per length between the conductors, `∫_a^b B_φ dr`, is `LI`. -/
theorem flux_coax (ha : 0 < a) (hab : a < b) (t z : ℝ) :
    ∫ r in a..b, coaxFieldB I ![t, r, 0, z] 1 = coaxInductance a b * I ![t, z] := by
  have e : ∀ r ∈ Set.uIcc a b, coaxFieldB I ![t, r, 0, z] 1
      = I ![t, z] / (2 * Real.pi) * r⁻¹ := by
    intro r hr
    rw [Set.uIcc_of_le hab.le] at hr
    have hr0 : r ≠ 0 := (ha.trans_le hr.1).ne'
    obtain ⟨-, -, -, h1⟩ := coax_components (a := a) (b := b) (V := I) (I := I)
      (x := ![t, r, 0, z]) (θ := 0) (r := r) hr0 (by simp) (by simp)
    simp [h1, Real.cos_zero, one_div]
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul,
    integral_inv_of_pos ha (ha.trans hab), coaxInductance]
  ring

/-- **The power** through a cross section, the flux of the Poynting vector `E × B`, is `VI`. -/
theorem power_coax (ha : 0 < a) (hab : a < b) (t z : ℝ) :
    ∫ r in a..b, ∫ θ in (0 : ℝ)..2 * Real.pi,
        (coaxFieldE a b V ![t, r * Real.cos θ, r * Real.sin θ, z] 0
            * coaxFieldB I ![t, r * Real.cos θ, r * Real.sin θ, z] 1
          - coaxFieldE a b V ![t, r * Real.cos θ, r * Real.sin θ, z] 1
            * coaxFieldB I ![t, r * Real.cos θ, r * Real.sin θ, z] 0) * r
      = V ![t, z] * I ![t, z] := by
  have e : ∀ r ∈ Set.uIcc a b, (∫ θ in (0 : ℝ)..2 * Real.pi,
      (coaxFieldE a b V ![t, r * Real.cos θ, r * Real.sin θ, z] 0
          * coaxFieldB I ![t, r * Real.cos θ, r * Real.sin θ, z] 1
        - coaxFieldE a b V ![t, r * Real.cos θ, r * Real.sin θ, z] 1
          * coaxFieldB I ![t, r * Real.cos θ, r * Real.sin θ, z] 0) * r)
      = V ![t, z] * I ![t, z] / Real.log (b / a) * r⁻¹ := by
    intro r hr
    rw [Set.uIcc_of_le hab.le] at hr
    have hr0 : r ≠ 0 := (ha.trans_le hr.1).ne'
    have e : ∀ θ : ℝ, (coaxFieldE a b V ![t, r * Real.cos θ, r * Real.sin θ, z] 0
          * coaxFieldB I ![t, r * Real.cos θ, r * Real.sin θ, z] 1
        - coaxFieldE a b V ![t, r * Real.cos θ, r * Real.sin θ, z] 1
          * coaxFieldB I ![t, r * Real.cos θ, r * Real.sin θ, z] 0) * r
        = V ![t, z] / Real.log (b / a) * I ![t, z] / (2 * Real.pi) * r⁻¹ := by
      intro θ
      obtain ⟨h0, h1, h2, h3⟩ := coax_components (a := a) (b := b) (V := V) (I := I)
        (x := ![t, r * Real.cos θ, r * Real.sin θ, z]) (θ := θ) hr0 rfl rfl
      rw [h0, h1, h2, h3]
      refine Eq.trans ?_ (congrArg (· * r⁻¹)
        (circle_integrand (V ![t, z] / Real.log (b / a) * I ![t, z] / (2 * Real.pi)) θ hr0))
      simp only [Matrix.cons_val_zero, Matrix.cons_val]
      ring
    simp only [e, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul,
    integral_inv_of_pos ha (ha.trans hab), div_mul_cancel₀ _ (log_radii_pos ha hab).ne']

end PhysicsMath.Electromagnetism.GuidedWaves
