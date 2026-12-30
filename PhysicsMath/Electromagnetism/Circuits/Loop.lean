module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.AutonomousUniqueness

/-!
# One loop with an inductance, a resistance and a capacitance

The charge `q` of the capacitor and the current `I = q'` obey `L I' + R I + q/C = U(t)`. The energy
`L I²/2 + q²/(2C)` changes by the power `U I` of the source minus the heat `R I²`. Without a source
the discharge is a damped oscillation for `R² < 4L/C`, critical for `R² = 4L/C` and a sum of two
exponentials for `R² > 4L/C`.

## Physical assumptions
- **Concentrated elements**: a coil with the inductance `L`, a resistor `R` and a capacitor `C`,
  described by one current. This is the quasi-static approximation and an input; see
  `Kirchhoff.lean` for where the loop rule comes from.
- The source `U(t)` is given.

## Main definitions
- `IsLoopMotion L R C U q I`, `loopEnergy L C q I`
- `dampedCharge`, and the three solutions of the discharge

## Main results
- `IsLoopMotion.hasDerivAt_energy`: the balance of energy
- `IsLoopMotion.unique`
- `isLoopMotion_underdamped`, `isLoopMotion_critical`, `isLoopMotion_overdamped`

## References
- J. D. Jackson, *Classical Electrodynamics*
-/

@[expose] public section

open PhysicsMath.Mathematics

namespace PhysicsMath.Electromagnetism.Circuits

variable {L R C : ℝ} {U U₁ q q₁ q₂ I I₁ I₂ : ℝ → ℝ}

/-- Charge and current of a loop with inductance `L`, resistance `R`, capacitance `C` and the
source voltage `U`: `q' = I` and `L I' + R I + q/C = U`. -/
structure IsLoopMotion (L R C : ℝ) (U q I : ℝ → ℝ) : Prop where
  /-- The current is the rate of change of the charge on the capacitor. -/
  charge : ∀ t, HasDerivAt q (I t) t
  /-- The voltages around the loop add up: `L I' + R I + q/C = U`. -/
  voltage : ∀ t, HasDerivAt I ((U t - R * I t - q t / C) / L) t

/-- The energy `L I²/2 + q²/(2C)` of the coil and the capacitor. -/
noncomputable def loopEnergy (L C q I : ℝ) : ℝ :=
  L * I ^ 2 / 2 + q ^ 2 / (2 * C)

/-- **The balance of energy**: the energy grows by the power of the source and decreases by the
heat `R I²`. -/
theorem IsLoopMotion.hasDerivAt_energy (h : IsLoopMotion L R C U q I) (hL : L ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => loopEnergy L C (q s) (I s)) (U t * I t - R * I t ^ 2) t := by
  refine ((((h.voltage t).pow 2).const_mul L |>.div_const 2).add
    (((h.charge t).pow 2).div_const (2 * C))).congr_deriv ?_
  push_cast
  field_simp
  ring

/-- Motions of the same circuit add: the difference of two motions with the sources `U` and `U₁`
is a motion with the source `U - U₁`. -/
theorem IsLoopMotion.sub (h : IsLoopMotion L R C U q I) (h₁ : IsLoopMotion L R C U₁ q₁ I₁) :
    IsLoopMotion L R C (fun t => U t - U₁ t) (fun t => q t - q₁ t) fun t => I t - I₁ t := by
  refine ⟨fun t => (h.charge t).sub (h₁.charge t), fun t =>
    ((h.voltage t).sub (h₁.voltage t)).congr_deriv ?_⟩
  ring

/-- The initial charge and current determine the motion. -/
theorem IsLoopMotion.unique (h₁ : IsLoopMotion L R C U q₁ I₁) (h₂ : IsLoopMotion L R C U q₂ I₂)
    (hq : q₁ 0 = q₂ 0) (hI : I₁ 0 = I₂ 0) : q₁ = q₂ ∧ I₁ = I₂ := by
  set V : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, (-(R * p.2) - p.1 / C) / L) with hV
  have hVc : ContDiff ℝ 1 V :=
    contDiff_snd.prodMk (((contDiff_const.mul contDiff_snd).neg.sub
      (contDiff_fst.div_const C)).div_const L)
  have hd := h₁.sub h₂
  have hsol : ∀ t, HasDerivAt (fun t => (q₁ t - q₂ t, I₁ t - I₂ t))
      (V (q₁ t - q₂ t, I₁ t - I₂ t)) t := fun t => by
    refine (hd.charge t).prodMk ((hd.voltage t).congr_deriv ?_)
    simp only [sub_self, zero_sub, hV]
  have h0 : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => ((0, 0) : ℝ × ℝ)) (V (0, 0)) t := fun t => by
    have : V (0, 0) = 0 := by simp [hV]
    rw [this]
    exact hasDerivAt_const t _
  have := eq_of_hasDerivAt_contDiff hVc hsol h0 (t₀ := 0) (by simp [hq, hI])
  refine ⟨funext fun t => ?_, funext fun t => ?_⟩
  · exact sub_eq_zero.1 (congrArg Prod.fst (congrFun this t))
  · exact sub_eq_zero.1 (congrArg Prod.snd (congrFun this t))

/-! ### The discharge -/

/-- `e^(-γt) (a c(t) + b s(t))`: the form of all discharges. -/
noncomputable def dampedCharge (γ a b : ℝ) (c s : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(γ * t)) * (a * c t + b * s t)

/-- If `c' = κ s` and `s' = c`, the function `dampedCharge` with `κ = γ² - 1/(LC)` solves the loop
without source. -/
private theorem isLoopMotion_of_pair {γ κ a b : ℝ} {c s : ℝ → ℝ} (hL : L ≠ 0)
    (hc : ∀ t, HasDerivAt c (κ * s t) t) (hs : ∀ t, HasDerivAt s (c t) t)
    (hγ : R = 2 * γ * L) (hκ : C⁻¹ = L * (γ ^ 2 - κ)) :
    IsLoopMotion L R C 0 (dampedCharge γ a b c s)
      (dampedCharge γ (b - γ * a) (a * κ - γ * b) c s) := by
  have he : ∀ t, HasDerivAt (fun t => Real.exp (-(γ * t))) (-γ * Real.exp (-(γ * t))) t := by
    intro t
    refine (((hasDerivAt_id' t).const_mul γ).neg.exp).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have key : ∀ a b t, HasDerivAt (dampedCharge γ a b c s)
      (dampedCharge γ (b - γ * a) (a * κ - γ * b) c s t) t := by
    intro a b t
    refine ((he t).mul (((hc t).const_mul a).add ((hs t).const_mul b))).congr_deriv ?_
    simp only [dampedCharge, Pi.add_apply]
    ring
  refine ⟨key a b, fun t => (key _ _ t).congr_deriv ?_⟩
  simp only [dampedCharge, Pi.zero_apply]
  rw [hγ, div_eq_mul_inv (_ * _) C, hκ]
  field_simp
  ring

/-- **The damped oscillation**, for `R² C < 4L`: with `γ = R/(2L)` and
`ω = √(1/(LC) - γ²)`. -/
theorem isLoopMotion_underdamped (hL : L ≠ 0) (q₀ I₀ : ℝ) {γ ω : ℝ} (hγ : γ = R / (2 * L))
    (hω : ω ≠ 0) (hω2 : ω ^ 2 = 1 / (L * C) - γ ^ 2) (hC : C ≠ 0) :
    ∃ q I, IsLoopMotion L R C 0 q I ∧ q 0 = q₀ ∧ I 0 = I₀ ∧
      ∀ t, q t = Real.exp (-(γ * t))
        * (q₀ * Real.cos (ω * t) + (I₀ + γ * q₀) / ω * Real.sin (ω * t)) := by
  have h := isLoopMotion_of_pair (L := L) (R := R) (C := C) (γ := γ) (κ := -ω ^ 2) (a := q₀)
    (b := (I₀ + γ * q₀) / ω * ω) (c := fun t => Real.cos (ω * t))
    (s := fun t => Real.sin (ω * t) / ω) hL
    (fun t => by
      refine (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id' t).const_mul ω)
        |>.congr_deriv ?_
      field_simp)
    (fun t => by
      refine (((Real.hasDerivAt_sin (ω * t)).comp t
        ((hasDerivAt_id' t).const_mul ω)).div_const ω).congr_deriv ?_
      field_simp)
    (by rw [hγ]; field_simp)
    (by rw [sub_neg_eq_add, hω2]; field_simp; ring)
  refine ⟨_, _, h, ?_, ?_, fun t => ?_⟩
  · simp [dampedCharge]
  · simp only [dampedCharge, mul_zero, neg_zero, Real.exp_zero, one_mul, Real.cos_zero,
      Real.sin_zero, zero_div, add_zero, mul_one]
    field_simp
    ring
  · simp only [dampedCharge]
    field_simp

/-- **Critical damping**, `R² C = 4L`. -/
theorem isLoopMotion_critical (hL : L ≠ 0) (hC : C ≠ 0) (q₀ I₀ : ℝ) {γ : ℝ}
    (hγ : γ = R / (2 * L)) (hcrit : γ ^ 2 = 1 / (L * C)) :
    ∃ q I, IsLoopMotion L R C 0 q I ∧ q 0 = q₀ ∧ I 0 = I₀ ∧
      ∀ t, q t = Real.exp (-(γ * t)) * (q₀ + (I₀ + γ * q₀) * t) := by
  have h := isLoopMotion_of_pair (L := L) (R := R) (C := C) (γ := γ) (κ := 0) (a := q₀)
    (b := I₀ + γ * q₀) (c := fun _ => 1) (s := fun t => t) hL
    (fun t => by simpa using hasDerivAt_const t (1 : ℝ)) (fun t => hasDerivAt_id' t)
    (by rw [hγ]; field_simp) (by rw [sub_zero, hcrit]; field_simp)
  refine ⟨_, _, h, ?_, ?_, fun t => ?_⟩
  · simp [dampedCharge]
  · simp [dampedCharge]
  · simp [dampedCharge]

/-- **The aperiodic discharge**, for `R² C > 4L`: with `κ = √(γ² - 1/(LC))`. -/
theorem isLoopMotion_overdamped (hL : L ≠ 0) (hC : C ≠ 0) (q₀ I₀ : ℝ) {γ κ : ℝ}
    (hγ : γ = R / (2 * L)) (hκ : κ ≠ 0) (hκ2 : κ ^ 2 = γ ^ 2 - 1 / (L * C)) :
    ∃ q I, IsLoopMotion L R C 0 q I ∧ q 0 = q₀ ∧ I 0 = I₀ ∧
      ∀ t, q t = Real.exp (-(γ * t))
        * (q₀ * Real.cosh (κ * t) + (I₀ + γ * q₀) / κ * Real.sinh (κ * t)) := by
  have h := isLoopMotion_of_pair (L := L) (R := R) (C := C) (γ := γ) (κ := κ ^ 2) (a := q₀)
    (b := I₀ + γ * q₀) (c := fun t => Real.cosh (κ * t))
    (s := fun t => Real.sinh (κ * t) / κ) hL
    (fun t => by
      refine (Real.hasDerivAt_cosh (κ * t)).comp t ((hasDerivAt_id' t).const_mul κ)
        |>.congr_deriv ?_
      field_simp)
    (fun t => by
      refine (((Real.hasDerivAt_sinh (κ * t)).comp t
        ((hasDerivAt_id' t).const_mul κ)).div_const κ).congr_deriv ?_
      field_simp)
    (by rw [hγ]; field_simp) (by rw [hκ2]; field_simp; ring)
  refine ⟨_, _, h, ?_, ?_, fun t => ?_⟩
  · simp [dampedCharge]
  · simp [dampedCharge]
  · simp only [dampedCharge]
    ring

end PhysicsMath.Electromagnetism.Circuits
