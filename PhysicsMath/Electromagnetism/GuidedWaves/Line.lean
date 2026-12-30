module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.ProductRule

/-!
# Transmission lines

A line with the inductance `L` and the capacitance `C` per length, the resistance `R` of the
conductors and the conductance `G` between them per length obeys the equations of the telegraph,

`∂_z V = -L ∂_t I - R I`, `∂_z I = -C ∂_t V - G V`.

Without losses every solution is `V = F(z - vt) + B(z + vt)`, `I = (F(z - vt) - B(z + vt))/Z`
with `v = 1/√(LC)` and `Z = √(L/C)`. With losses the form of every wave is preserved exactly if
`RC = LG` (Heaviside's condition).
For `heaviside_condition` no sign of the constants is needed.

## Physical assumptions
- **The equations of the line**, `IsLine`, with constant coefficients: the description of the line
  by a voltage and a current. For a coaxial cable `Coax.lean` derives `L` and `C` from the fields.

A point is `x = (t, z)`.

## Main definitions
- `IsLine L C R G V I`
- `speed L C`, `impedance L C`

## Main results
- `isLine_waves`, `IsLine.exists_waves`: the general solution without losses
- `IsLine.energy_balance`: `∂_t (CV² + LI²)/2 + ∂_z (VI) = -(RI² + GV²)`
- `IsLine.telegraph`: the equation of second order
- `isLine_distortionless`, `heaviside_condition`: damping without distortion exactly if `RC = LG`

Not covered: coefficients that depend on the frequency (skin effect).

## References
- J. D. Jackson, *Classical Electrodynamics*, §8.2
-/

@[expose] public section

open PhysicsMath.Mathematics
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.GuidedWaves

/-- A solution of the equations of the line: the voltage `V` and the current `I` as functions of
`(t, z)`. -/
structure IsLine (L C R G : ℝ) (V I : (Fin 2 → ℝ) → ℝ) : Prop where
  differentiable_V : Differentiable ℝ V
  differentiable_I : Differentiable ℝ I
  /-- `∂_z V = -L ∂_t I - R I`. -/
  voltage : ∀ x, partialDeriv 1 V x = -L * partialDeriv 0 I x - R * I x
  /-- `∂_z I = -C ∂_t V - G V`. -/
  current : ∀ x, partialDeriv 1 I x = -C * partialDeriv 0 V x - G * V x

/-- The speed `1/√(LC)` of the waves. -/
noncomputable def speed (L C : ℝ) : ℝ := (√(L * C))⁻¹

/-- The impedance `Z = √(L/C)` of the line. -/
noncomputable def impedance (L C : ℝ) : ℝ := √(L / C)

variable {L C R G : ℝ} {V I : (Fin 2 → ℝ) → ℝ}

theorem speed_pos (hL : 0 < L) (hC : 0 < C) : 0 < speed L C :=
  inv_pos.2 (Real.sqrt_pos.2 (mul_pos hL hC))

theorem impedance_pos (hL : 0 < L) (hC : 0 < C) : 0 < impedance L C :=
  Real.sqrt_pos.2 (div_pos hL hC)

/-- `Z = L v`. -/
theorem impedance_eq_mul_speed (hL : 0 < L) (hC : 0 < C) : impedance L C = L * speed L C := by
  rw [impedance, speed, Real.sqrt_div hL.le, Real.sqrt_mul hL.le]
  have h1 := Real.mul_self_sqrt hL.le
  have h2 := (Real.sqrt_pos.2 hC).ne'
  have h3 := (Real.sqrt_pos.2 hL).ne'
  field_simp
  linear_combination h1

/-- `Z C v = 1`. -/
theorem impedance_mul_capacitance_mul_speed (hL : 0 < L) (hC : 0 < C) :
    impedance L C * C * speed L C = 1 := by
  rw [impedance, speed, Real.sqrt_div hL.le, Real.sqrt_mul hL.le]
  have h1 := Real.mul_self_sqrt hC.le
  have h2 := (Real.sqrt_pos.2 hC).ne'
  have h3 := (Real.sqrt_pos.2 hL).ne'
  field_simp
  linear_combination -h1

/-- The derivatives of a function of the form `e^{-αz} F(z - ct)`. -/
theorem partialDeriv_dampedWave (α c : ℝ) {F : ℝ → ℝ} {x : Fin 2 → ℝ} {F' : ℝ}
    (hF : HasDerivAt F F' (x 1 - c * x 0)) :
    DifferentiableAt ℝ (fun y => Real.exp (-α * y 1) * F (y 1 - c * y 0)) x ∧
    partialDeriv 0 (fun y => Real.exp (-α * y 1) * F (y 1 - c * y 0)) x
      = -c * (Real.exp (-α * x 1) * F') ∧
    partialDeriv 1 (fun y => Real.exp (-α * y 1) * F (y 1 - c * y 0)) x
      = Real.exp (-α * x 1) * (F' - α * F (x 1 - c * x 0)) := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) x
  have he := (h1.const_mul (-α)).exp
  have hw := hF.comp_hasFDerivAt x (h1.sub (h0.const_mul c))
  have h : HasFDerivAt (fun y => Real.exp (-α * y 1) * F (y 1 - c * y 0)) _ x := he.mul hw
  refine ⟨h.differentiableAt, ?_, ?_⟩
  all_goals
    rw [partialDeriv, h.fderiv]
    simp
    ring

/-- **A damped wave to the right and one to the left** solve the equations of a line with
`RC = LG`, without any distortion of their forms. -/
theorem isLine_distortionless (hL : 0 < L) (hC : 0 < C) (h : R * C = L * G) {F B : ℝ → ℝ}
    (hF : Differentiable ℝ F) (hB : Differentiable ℝ B) :
    IsLine L C R G
      (fun x => Real.exp (-(R / impedance L C) * x 1) * F (x 1 - speed L C * x 0)
        + Real.exp (-(-(R / impedance L C)) * x 1) * B (x 1 - -speed L C * x 0))
      (fun x => (Real.exp (-(R / impedance L C) * x 1) * F (x 1 - speed L C * x 0)
        - Real.exp (-(-(R / impedance L C)) * x 1) * B (x 1 - -speed L C * x 0))
          / impedance L C) := by
  set Z := impedance L C with hZ
  set v := speed L C with hv
  have hZ0 : Z ≠ 0 := (impedance_pos hL hC).ne'
  have e1 : Z = L * v := impedance_eq_mul_speed hL hC
  have e2 : Z * C * v = 1 := impedance_mul_capacitance_mul_speed hL hC
  have eG : G = R / Z * (1 / Z) := by
    have : L = Z ^ 2 * C := by
      linear_combination (-L) * e2 + (-(Z * C)) * e1
    field_simp
    have hL' := hL.ne'
    refine mul_left_cancel₀ hL' ?_
    linear_combination (-(Z ^ 2)) * h - R * this
  have dF := fun x : Fin 2 → ℝ => partialDeriv_dampedWave (R / Z) v (x := x) (hF _).hasDerivAt
  have dB := fun x : Fin 2 → ℝ => partialDeriv_dampedWave (-(R / Z)) (-v) (x := x) (hB _).hasDerivAt
  set f := fun y : Fin 2 → ℝ => Real.exp (-(R / Z) * y 1) * F (y 1 - v * y 0) with hf
  set g := fun y : Fin 2 → ℝ => Real.exp (-(-(R / Z)) * y 1) * B (y 1 - -v * y 0) with hg
  have df : Differentiable ℝ f := fun x => (dF x).1
  have dg : Differentiable ℝ g := fun x => (dB x).1
  have eI : (fun x => (f x - g x) / Z) = fun x => Z⁻¹ * (f x - g x) :=
    funext fun x => (inv_mul_eq_div _ _).symm
  have pI : ∀ (i : Fin 2) x, partialDeriv i (fun x => (f x - g x) / Z) x
      = Z⁻¹ * (partialDeriv i f x - partialDeriv i g x) := fun i x => by
    rw [eI, partialDeriv_const_mul Z⁻¹ ((df x).fun_sub (dg x)), partialDeriv_sub (df x) (dg x)]
  refine ⟨df.add dg, ?_, fun x => ?_, fun x => ?_⟩
  · have e : (fun x => (f x - g x) / Z) = fun x => Z⁻¹ * (f x - g x) := eI
    rw [e]
    exact (df.sub dg).const_mul _
  · rw [partialDeriv_add (df x) (dg x), pI, (dF x).2.1, (dF x).2.2, (dB x).2.1, (dB x).2.2]
    have hLv : L * v * Z⁻¹ = 1 := by rw [← e1, mul_inv_cancel₀ hZ0]
    have hZZ : Z * Z⁻¹ = 1 := mul_inv_cancel₀ hZ0
    have hR : R = R / Z * Z := (div_mul_cancel₀ R hZ0).symm
    set ρ := R / Z
    rw [hR]
    set E₁ := Real.exp (-ρ * x 1)
    set E₂ := Real.exp (- -ρ * x 1)
    set a := deriv F (x 1 - v * x 0)
    set b := deriv B (x 1 - -v * x 0)
    linear_combination (-(E₁ * a + E₂ * b)) * hLv
      + ρ * (E₁ * F (x 1 - v * x 0) - E₂ * B (x 1 - -v * x 0)) * hZZ
  · rw [partialDeriv_add (df x) (dg x), pI, (dF x).2.1, (dF x).2.2, (dB x).2.1, (dB x).2.2, eG]
    have hC1 : C * v = Z⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      linear_combination e2
    linear_combination (-(Real.exp (-(R / Z) * x 1) * deriv F (x 1 - v * x 0))
      + Real.exp (-(-(R / Z)) * x 1) * deriv B (x 1 - -v * x 0)) * hC1

/-- **Waves without losses**: every pair of profiles gives a solution, with `V = ZI` for the wave
to the right and `V = -ZI` for the wave to the left. -/
theorem isLine_waves (hL : 0 < L) (hC : 0 < C) {F B : ℝ → ℝ} (hF : Differentiable ℝ F)
    (hB : Differentiable ℝ B) :
    IsLine L C 0 0 (fun x => F (x 1 - speed L C * x 0) + B (x 1 + speed L C * x 0))
      (fun x => (F (x 1 - speed L C * x 0) - B (x 1 + speed L C * x 0)) / impedance L C) := by
  have h := isLine_distortionless (R := 0) (G := 0) hL hC (by ring) hF hB
  simpa only [zero_div, neg_zero, neg_mul, zero_mul, Real.exp_zero, one_mul, sub_neg_eq_add]
    using h

/-- The derivative along a line `z = ξ + ct` in the plane. -/
private theorem hasDerivAt_characteristic {f : (Fin 2 → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (ξ c s : ℝ) :
    HasDerivAt (fun s => f ![s, ξ + c * s])
      (partialDeriv 0 f ![s, ξ + c * s] + c * partialDeriv 1 f ![s, ξ + c * s]) s := by
  have h : HasDerivAt (fun s : ℝ => (![s, ξ + c * s] : Fin 2 → ℝ)) ![1, c] s := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa using hasDerivAt_id' s
    · simpa using ((hasDerivAt_id' s).const_mul c).const_add ξ
  refine ((hf _).hasFDerivAt.comp_hasDerivAt s h).congr_deriv ?_
  rw [fderiv_apply_eq_sum, Fin.sum_univ_two]
  simp

private theorem eq_initial_of_transport {f : (Fin 2 → ℝ) → ℝ} {c : ℝ} (hf : Differentiable ℝ f)
    (h : ∀ x, partialDeriv 0 f x + c * partialDeriv 1 f x = 0) (x : Fin 2 → ℝ) :
    f x = f ![0, x 1 - c * x 0] := by
  have hd := fun s => hasDerivAt_characteristic hf (x 1 - c * x 0) c s
  have hc := is_const_of_deriv_eq_zero (f := fun s => f ![s, x 1 - c * x 0 + c * s])
    (fun s => (hd s).differentiableAt) (fun s => by rw [(hd s).deriv, h]) (x 0) 0
  have e : (![x 0, x 1 - c * x 0 + c * x 0] : Fin 2 → ℝ) = x := by
    funext i
    fin_cases i <;> simp
  simpa only [e, mul_zero, add_zero] using hc

/-- **The general solution of the line without losses** is a wave to the right and a wave to the
left, both with the speed `1/√(LC)`. -/
theorem IsLine.exists_waves (hL : 0 < L) (hC : 0 < C) (h : IsLine L C 0 0 V I) :
    ∃ F B : ℝ → ℝ, Differentiable ℝ F ∧ Differentiable ℝ B ∧
      (∀ x, V x = F (x 1 - speed L C * x 0) + B (x 1 + speed L C * x 0)) ∧
      ∀ x, I x = (F (x 1 - speed L C * x 0) - B (x 1 + speed L C * x 0)) / impedance L C := by
  set Z := impedance L C with hZ
  set v := speed L C with hv
  have hZ0 : Z ≠ 0 := (impedance_pos hL hC).ne'
  have hv0 : v ≠ 0 := (speed_pos hL hC).ne'
  have e1 : Z = L * v := impedance_eq_mul_speed hL hC
  have e2 : Z * C * v = 1 := impedance_mul_capacitance_mul_speed hL hC
  have dV := h.differentiable_V
  have dI := h.differentiable_I
  -- the Riemann invariants `V ± ZI`
  have key : ∀ s : ℝ, s ^ 2 = 1 → ∀ x,
      V x + s * Z * I x = V ![0, x 1 - s * v * x 0] + s * Z * I ![0, x 1 - s * v * x 0] := by
    intro s hs x
    refine eq_initial_of_transport (f := fun y => V y + s * Z * I y) (c := s * v)
      (dV.add (dI.const_mul _)) (fun y => ?_) x
    have p : ∀ i : Fin 2, partialDeriv i (fun y => V y + s * Z * I y) y
        = partialDeriv i V y + s * Z * partialDeriv i I y := fun i => by
      rw [partialDeriv_add (dV y) ((dI y).const_mul _), partialDeriv_const_mul _ (dI y)]
    rw [p, p, h.voltage, h.current]
    linear_combination (-(s ^ 2 * partialDeriv 0 V y)) * e2 + s * partialDeriv 0 I y * e1
      - partialDeriv 0 V y * hs
  have dw : ∀ s : ℝ, Differentiable ℝ fun ξ : ℝ => (V ![0, ξ] + s * Z * I ![0, ξ]) / 2 := by
    intro s
    have hline : Differentiable ℝ fun ξ : ℝ => (![0, ξ] : Fin 2 → ℝ) :=
      differentiable_pi.2 fun i => by
        fin_cases i
        exacts [differentiable_const _, differentiable_id]
    exact ((dV.comp hline).add ((dI.comp hline).const_mul _)).div_const 2
  refine ⟨_, _, dw 1, dw (-1), fun x => ?_, fun x => ?_⟩
  · have h1 := key 1 (by ring) x
    have h2 := key (-1) (by ring) x
    have e : x 1 - -1 * v * x 0 = x 1 + v * x 0 := by ring
    rw [e] at h2
    rw [one_mul v] at h1
    linear_combination h1 / 2 + h2 / 2
  · have h1 := key 1 (by ring) x
    have h2 := key (-1) (by ring) x
    have e : x 1 - -1 * v * x 0 = x 1 + v * x 0 := by ring
    rw [e] at h2
    rw [one_mul v] at h1
    rw [eq_div_iff hZ0]
    linear_combination h1 / 2 - h2 / 2

/-- **Energy**: `∂_t (CV² + LI²)/2 + ∂_z (VI) = -(RI² + GV²)`. Without losses the energy
`(CV² + LI²)/2` per length is conserved, with the flux `VI`. -/
theorem IsLine.energy_balance (h : IsLine L C R G V I) (x : Fin 2 → ℝ) :
    partialDeriv 0 (fun y => (C * V y ^ 2 + L * I y ^ 2) / 2) x
      + partialDeriv 1 (fun y => V y * I y) x = -(R * I x ^ 2 + G * V x ^ 2) := by
  have dV := h.differentiable_V x
  have dI := h.differentiable_I x
  have e : (fun y => (C * V y ^ 2 + L * I y ^ 2) / 2)
      = fun y => C / 2 * (V y * V y) + L / 2 * (I y * I y) := funext fun y => by ring
  rw [e, partialDeriv_add ((dV.fun_mul dV).const_mul _) ((dI.fun_mul dI).const_mul _),
    partialDeriv_const_mul _ (dV.fun_mul dV), partialDeriv_const_mul _ (dI.fun_mul dI),
    partialDeriv_mul dV dV, partialDeriv_mul dI dI, partialDeriv_mul dV dI, h.voltage, h.current]
  ring

/-- **The equation of the telegraph**:
`∂_z² V = LC ∂_t² V + (RC + LG) ∂_t V + RG V`. -/
theorem IsLine.telegraph (h : IsLine L C R G V I) (hI : ContDiff ℝ 2 I) (hV : ContDiff ℝ 2 V)
    (x : Fin 2 → ℝ) :
    partialDeriv 1 (partialDeriv 1 V) x = L * C * partialDeriv 0 (partialDeriv 0 V) x
      + (R * C + L * G) * partialDeriv 0 V x + R * G * V x := by
  have dV := h.differentiable_V
  have dI := h.differentiable_I
  have dV0 : Differentiable ℝ (partialDeriv 0 V) :=
    (contDiff_partialDeriv (n := 1) hV).differentiable one_ne_zero
  have dI0 : Differentiable ℝ (partialDeriv 0 I) :=
    (contDiff_partialDeriv (n := 1) hI).differentiable one_ne_zero
  have e1 : partialDeriv 1 V = fun y => -L * partialDeriv 0 I y - R * I y := funext h.voltage
  have e2 : partialDeriv 1 I = fun y => -C * partialDeriv 0 V y - G * V y := funext h.current
  have m : partialDeriv 1 (partialDeriv 0 I) x
      = -C * partialDeriv 0 (partialDeriv 0 V) x - G * partialDeriv 0 V x := by
    rw [partialDeriv_comm hI, e2, partialDeriv_sub ((dV0 x).const_mul _) ((dV x).const_mul _),
      partialDeriv_const_mul _ (dV0 x), partialDeriv_const_mul _ (dV x)]
  rw [e1, partialDeriv_sub ((dI0 x).const_mul _) ((dI x).const_mul _),
    partialDeriv_const_mul _ (dI0 x), partialDeriv_const_mul _ (dI x), m, h.current]
  ring

/-- **Heaviside's condition is necessary**: if every smooth form `F` can travel along the line as
`V = e^{-αz} F(z - ct)`, with fixed `α` and `c`, then `RC = LG`. -/
theorem heaviside_condition {α c : ℝ}
    (h : ∀ F : ℝ → ℝ, ContDiff ℝ ∞ F → ∃ I, ContDiff ℝ 2 I ∧
      IsLine L C R G (fun x => Real.exp (-α * x 1) * F (x 1 - c * x 0)) I) :
    R * C = L * G := by
  have key : ∀ F F' F'' : ℝ → ℝ, ContDiff ℝ ∞ F → (∀ u, HasDerivAt F (F' u) u) →
      (∀ u, HasDerivAt F' (F'' u) u) →
      F'' 0 - 2 * α * F' 0 + α ^ 2 * F 0
        = L * C * c ^ 2 * F'' 0 - (R * C + L * G) * c * F' 0 + R * G * F 0 := by
    intro F F' F'' hF d1 d2
    obtain ⟨I, hI, hl⟩ := h F hF
    have hV : ContDiff ℝ 2 fun x : Fin 2 → ℝ => Real.exp (-α * x 1) * F (x 1 - c * x 0) := by
      have h1 : ContDiff ℝ 2 fun x : Fin 2 → ℝ => x 1 := contDiff_pi.1 contDiff_id 1
      have h0 : ContDiff ℝ 2 fun x : Fin 2 → ℝ => x 0 := contDiff_pi.1 contDiff_id 0
      exact (contDiff_const.mul h1).exp.mul
        ((hF.of_le (WithTop.coe_le_coe.2 le_top)).comp (h1.sub (contDiff_const.mul h0)))
    have t := hl.telegraph hI hV 0
    have d := fun y : Fin 2 → ℝ => partialDeriv_dampedWave α c (x := y) (d1 (y 1 - c * y 0))
    have d' := fun y : Fin 2 → ℝ => partialDeriv_dampedWave α c (x := y) (d2 (y 1 - c * y 0))
    have e0 : partialDeriv 0 (fun x : Fin 2 → ℝ => Real.exp (-α * x 1) * F (x 1 - c * x 0))
        = fun y : Fin 2 → ℝ => -c * (Real.exp (-α * y 1) * F' (y 1 - c * y 0)) :=
      funext fun y => (d y).2.1
    have e1 : partialDeriv 1 (fun x : Fin 2 → ℝ => Real.exp (-α * x 1) * F (x 1 - c * x 0))
        = fun y : Fin 2 → ℝ => Real.exp (-α * y 1) * F' (y 1 - c * y 0)
          - α * (Real.exp (-α * y 1) * F (y 1 - c * y 0)) := by
      funext y
      rw [(d y).2.2]
      ring
    have z : (0 : Fin 2 → ℝ) 1 - c * (0 : Fin 2 → ℝ) 0 = 0 := by simp
    rw [e1, e0, partialDeriv_sub (d' 0).1 ((d 0).1.const_mul α),
      partialDeriv_const_mul _ (d 0).1, partialDeriv_const_mul _ (d' 0).1, (d' 0).2.1,
      (d' 0).2.2, (d 0).2.2, z] at t
    simp only [Pi.zero_apply, mul_zero, Real.exp_zero, one_mul, sub_self] at t
    linear_combination t
  have h0 := key (fun _ => 1) (fun _ => 0) (fun _ => 0) contDiff_const
    (fun u => hasDerivAt_const u 1) (fun u => hasDerivAt_const u 0)
  have h1 := key (fun u => u) (fun _ => 1) (fun _ => 0) contDiff_id
    (fun u => hasDerivAt_id' u) (fun u => hasDerivAt_const u 1)
  have h2 := key (fun u => u ^ 2) (fun u => 2 * u) (fun _ => 2) (contDiff_id.pow 2)
    (fun u => by simpa using hasDerivAt_pow 2 u)
    (fun u => by simpa using (hasDerivAt_id' u).const_mul 2)
  have hα : α ^ 2 = R * G := by linear_combination h0
  have hα' : 2 * α = (R * C + L * G) * c := by linear_combination -h1
  have hc : L * C * c ^ 2 = 1 := by linear_combination -h2 / 2
  have : (R * C - L * G) ^ 2 = 0 := by
    have e : (R * C + L * G) ^ 2 = 4 * (L * C) * (R * G) := by
      linear_combination (-((R * C + L * G) ^ 2)) * hc
        - L * C * (2 * α + (R * C + L * G) * c) * hα' + 4 * (L * C) * hα
    linear_combination e
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

end PhysicsMath.Electromagnetism.GuidedWaves
