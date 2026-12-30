module

public import PhysicsMath.Mathematics.PrueferAngle
public import PhysicsMath.Mathematics.SecondOrderParameter
public import PhysicsMath.QuantumMechanics.Semiclassics.WentzelKramersBrillouin

/-!
# A particle between two walls: levels and Prüfer's angle

A particle between impenetrable walls at `x = 0` and `x = L` in a potential `V`. Prüfer's angle
`θ` of `(ψ', ψ)` for the solution with `ψ(0) = 0`, `ψ'(0) = 1` counts the zeros of the wave
function and increases strictly with the energy: the oscillation theorem.

## Physical assumptions
- The time-independent Schrödinger equation.
- The potential and the two walls, `ψ(0) = ψ(L) = 0`, are inputs that describe the system.

## Main definitions
- `WalledWell`; `WalledWell.action`: `S(E) = ∫₀^L √(2m(E - V)) dx`
- `WalledWell.HasLevel ħ E n`: there is a wave function of energy `E` with `n` zeros in `(0, L]`
- `WalledWell.IsEigenvalue ħ E`

## Main results
- `WalledWell.hasLevel_iff_endAngle`: a level with `n` zeros is an energy with `θ(L) = nπ`
- `WalledWell.endAngle_strictMono`: `θ(L)` increases strictly with the energy

## Not covered
The completeness of the eigenfunctions.

## References
- A. Sommerfeld, *Zur Quantentheorie der Spektrallinien*, Ann. Phys. **356**, 1 (1916)
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace PhysicsMath.QuantumMechanics.Semiclassics

open Mathematics OneDimension

/-- A particle between two walls at `0` and `width` in a potential with two derivatives. -/
structure WalledWell where
  /-- The mass of the particle. -/
  mass : ℝ
  /-- The mass is positive. -/
  mass_pos : 0 < mass
  /-- The distance of the walls. -/
  width : ℝ
  /-- The walls are apart. -/
  width_pos : 0 < width
  /-- The potential; its values outside `[0, width]` are not used by the levels. -/
  V : ℝ → ℝ
  /-- Its first derivative. -/
  dV : ℝ → ℝ
  /-- Its second derivative. -/
  ddV : ℝ → ℝ
  /-- The potential is continuous. -/
  continuous_V : Continuous V
  /-- `dV` is the derivative between the walls. -/
  hasDerivAt_V : ∀ x ∈ Icc 0 width, HasDerivAt V (dV x) x
  /-- `ddV` is the second derivative between the walls. -/
  hasDerivAt_dV : ∀ x ∈ Icc 0 width, HasDerivAt dV (ddV x) x
  /-- The second derivative is continuous. -/
  continuousOn_ddV : ContinuousOn ddV (Icc 0 width)

namespace WalledWell

/-- A free particle in a box: an example. -/
def box : WalledWell where
  mass := 1
  mass_pos := one_pos
  width := 1
  width_pos := one_pos
  V _ := 0
  dV _ := 0
  ddV _ := 0
  continuous_V := continuous_const
  hasDerivAt_V x _ := hasDerivAt_const x 0
  hasDerivAt_dV x _ := hasDerivAt_const x 0
  continuousOn_ddV := continuousOn_const

variable (W : WalledWell)

/-- The **action** `S(E) = ∫₀^L √(2m(E - V)) dx`. -/
noncomputable def action (E : ℝ) : ℝ := ∫ x in (0 : ℝ)..W.width, √(2 * W.mass * (E - W.V x))

/-- There is a stationary state of energy `E` between the walls that does not vanish. -/
def IsEigenvalue (ħ E : ℝ) : Prop :=
  ∃ ψ φ : ℝ → ℂ, IsStationaryState W.mass ħ W.V E ψ φ ∧ ψ 0 = 0 ∧ ψ W.width = 0 ∧ ψ ≠ 0

/-- There is a stationary state of energy `E` between the walls that has `n` zeros in `(0, L]`,
that is, `n - 1` nodes between the walls. -/
def HasLevel (ħ E : ℝ) (n : ℕ) : Prop :=
  ∃ ψ φ : ℝ → ℂ, IsStationaryState W.mass ħ W.V E ψ φ ∧ ψ 0 = 0 ∧ ψ W.width = 0 ∧ ψ ≠ 0 ∧
    {x | x ∈ Ioc 0 W.width ∧ ψ x = 0}.ncard = n

/-! ### The real solution with `ψ(0) = 0` -/

/-- The real solution with `u(0) = 0`, `u'(0) = 1`, and its derivative. -/
noncomputable def solPair (ħ E : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  have h := hasSecondOrderSolutions_of_continuous (E := ℝ)
    (continuous_waveCoefficient W.continuous_V W.mass ħ E) 0 0 1
  (h.choose, h.choose_spec.choose)

/-- The real solution with `u(0) = 0`, `u'(0) = 1`. -/
noncomputable def sol (ħ E : ℝ) : ℝ → ℝ := (W.solPair ħ E).1

/-- Its derivative. -/
noncomputable def solDeriv (ħ E : ℝ) : ℝ → ℝ := (W.solPair ħ E).2

private theorem sol_spec (ħ E : ℝ) :
    IsSecondOrderSolution (waveCoefficient W.mass ħ W.V E) (W.sol ħ E) (W.solDeriv ħ E) ∧
      W.sol ħ E 0 = 0 ∧ W.solDeriv ħ E 0 = 1 :=
  (hasSecondOrderSolutions_of_continuous (E := ℝ)
    (continuous_waveCoefficient W.continuous_V W.mass ħ E) 0 0 1).choose_spec.choose_spec

theorem isSecondOrderSolution_sol (ħ E : ℝ) :
    IsSecondOrderSolution (waveCoefficient W.mass ħ W.V E) (W.sol ħ E) (W.solDeriv ħ E) :=
  (W.sol_spec ħ E).1

theorem sol_zero (ħ E : ℝ) : W.sol ħ E 0 = 0 := (W.sol_spec ħ E).2.1

theorem solDeriv_zero (ħ E : ℝ) : W.solDeriv ħ E 0 = 1 := (W.sol_spec ħ E).2.2

private theorem isStationaryState_sol (ħ E : ℝ) :
    IsStationaryState W.mass ħ W.V E (fun x => (W.sol ħ E x : ℂ))
      fun x => (W.solDeriv ħ E x : ℂ) :=
  (W.isSecondOrderSolution_sol ħ E).map Complex.ofRealCLM

/-- A state that vanishes at the first wall is a multiple of the real solution. -/
private theorem eq_mul_sol {ħ E : ℝ} {ψ φ : ℝ → ℂ}
    (h : IsStationaryState W.mass ħ W.V E ψ φ) (h0 : ψ 0 = 0) :
    ψ = fun x => φ 0 * (W.sol ħ E x : ℂ) := by
  have h' : IsStationaryState W.mass ħ W.V E (fun x => φ 0 * (W.sol ħ E x : ℂ))
      fun x => φ 0 * (W.solDeriv ħ E x : ℂ) :=
    (W.isStationaryState_sol ħ E).map (ContinuousLinearMap.mul ℝ ℂ (φ 0))
  refine (h.ext h' (isRegularCoefficient_of_continuous W.continuous_V) (x₀ := 0) ?_ ?_).1
  · rw [h0, W.sol_zero, Complex.ofReal_zero, mul_zero]
  · rw [W.solDeriv_zero, Complex.ofReal_one, mul_one]

private theorem zeros_eq {ħ E : ℝ} {ψ φ : ℝ → ℂ} (h : IsStationaryState W.mass ħ W.V E ψ φ)
    (h0 : ψ 0 = 0) (hne : ψ ≠ 0) : ∀ x, ψ x = 0 ↔ W.sol ħ E x = 0 := by
  have e := W.eq_mul_sol h h0
  have c : φ 0 ≠ 0 := fun c => hne (by
    rw [e, c]
    funext x
    rw [zero_mul, Pi.zero_apply])
  intro x
  rw [congrFun e x, mul_eq_zero, Complex.ofReal_eq_zero]
  exact or_iff_right c

/-! ### Prüfer's angle -/

/-- Prüfer's angle of `(ψ', ψ)` at the second wall. -/
noncomputable def endAngle (ħ E : ℝ) : ℝ :=
  prueferAngle (waveCoefficient W.mass ħ W.V E) 1 (W.sol ħ E) (W.solDeriv ħ E) W.width

/-- Zeros of the real solution in terms of Prüfer's angle. -/
theorem pruefer_facts (ħ E : ℝ) :
    (∀ x, Real.sin (prueferAngle (waveCoefficient W.mass ħ W.V E) 1 (W.sol ħ E)
        (W.solDeriv ħ E) x) = 0 ↔ W.sol ħ E x = 0) ∧
      0 < W.endAngle ħ E ∧
      {x | x ∈ Ioc 0 W.width ∧ W.sol ħ E x = 0}.ncard = ⌊W.endAngle ħ E / π⌋₊ := by
  set q := waveCoefficient W.mass ħ W.V E with hq
  have hqc : Continuous q := continuous_waveCoefficient W.continuous_V _ _ _
  have h := W.isSecondOrderSolution_sol ħ E
  set θ := prueferAngle q 1 (W.sol ħ E) (W.solDeriv ħ E) with hθ
  have zero : ∀ x, Real.sin (θ x) = 0 ↔ W.sol ħ E x = 0 := fun x => by
    obtain ⟨ρ, hρ, hu, -⟩ := exists_polar_prueferAngle h hqc (W.sol_zero ħ E)
      (W.solDeriv_zero ħ E) one_pos x
    rw [hu, mul_eq_zero]
    exact (or_iff_right hρ.ne').symm
  have n := ncard_sin_eq_zero (f := θ)
    (f' := prueferRate q 1 (W.sol ħ E) (W.solDeriv ħ E)) (a := W.width)
    (hasDerivAt_prueferAngle h hqc (W.solDeriv_zero ħ E) one_pos)
    (fun x _ hs => by
      rw [rate_eq_cos_sin h hqc (W.sol_zero ħ E) (W.solDeriv_zero ħ E) one_pos]
      exact pos_of_sin_eq_zero (inv_pos.2 one_pos) hs)
    intervalIntegral.integral_same W.width_pos
  refine ⟨zero, n.1, ?_⟩
  simp only [zero] at n
  exact n.2.2

/-- A level with `n` zeros is an energy at which Prüfer's angle at the second wall is `nπ`. -/
theorem hasLevel_iff_endAngle (ħ E : ℝ) (n : ℕ) : W.HasLevel ħ E n ↔ W.endAngle ħ E = n * π := by
  obtain ⟨zero, pos, count⟩ := W.pruefer_facts ħ E
  have at_end : W.sol ħ E W.width = 0 ↔ ∃ k : ℕ, W.endAngle ħ E = k * π := by
    rw [← zero]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
      have hk0 : (0 : ℝ) < k := pos_of_mul_pos_left (hk ▸ pos) Real.pi_pos.le
      have : 0 ≤ k := by exact_mod_cast hk0.le
      lift k to ℕ using this
      refine ⟨k, hk.symm.trans ?_⟩
      rw [Int.cast_natCast]
    · rintro ⟨k, hk⟩
      change Real.sin (W.endAngle ħ E) = 0
      rw [hk, Real.sin_nat_mul_pi]
  have floor : ∀ k : ℕ, W.endAngle ħ E = k * π → ⌊W.endAngle ħ E / π⌋₊ = k := fun k hk => by
    rw [hk, mul_div_cancel_right₀ _ Real.pi_ne_zero, Nat.floor_natCast]
  constructor
  · rintro ⟨ψ, φ, h, h0, hL, hne, hn⟩
    have z := W.zeros_eq h h0 hne
    simp only [z] at hn
    obtain ⟨k, hk⟩ := at_end.1 ((z _).1 hL)
    rw [count, floor k hk] at hn
    rw [hk, hn]
  · intro h
    have hL := at_end.2 ⟨n, h⟩
    have hne : (fun x => (W.sol ħ E x : ℂ)) ≠ 0 := fun e => by
      have e0 : W.sol ħ E = fun _ => 0 := funext fun x => by
        simpa using congrFun e x
      have d := (W.isSecondOrderSolution_sol ħ E).hasDerivAt 0
      rw [e0, W.solDeriv_zero] at d
      exact one_ne_zero (d.unique (hasDerivAt_const 0 0))
    refine ⟨_, _, W.isStationaryState_sol ħ E, by rw [W.sol_zero, Complex.ofReal_zero],
      by rw [hL, Complex.ofReal_zero], hne, ?_⟩
    simp only [Complex.ofReal_eq_zero]
    rw [count, floor n h]

theorem isEigenvalue_iff_exists_hasLevel (ħ E : ℝ) :
    W.IsEigenvalue ħ E ↔ ∃ n, W.HasLevel ħ E n := by
  constructor
  · rintro ⟨ψ, φ, h, h0, hL, hne⟩
    exact ⟨_, ψ, φ, h, h0, hL, hne, rfl⟩
  · rintro ⟨n, ψ, φ, h, h0, hL, hne, -⟩
    exact ⟨ψ, φ, h, h0, hL, hne⟩

/-- Prüfer's angle at the second wall increases strictly with the energy. -/
theorem endAngle_strictMono {ħ : ℝ} (hħ : 0 < ħ) : StrictMono (W.endAngle ħ) := by
  intro E₁ E₂ hE
  have hm := W.mass_pos
  set q₁ := waveCoefficient W.mass ħ W.V E₁ with hq₁
  set q₂ := waveCoefficient W.mass ħ W.V E₂ with hq₂
  have c₁ : Continuous q₁ := continuous_waveCoefficient W.continuous_V _ _ _
  have c₂ : Continuous q₂ := continuous_waveCoefficient W.continuous_V _ _ _
  have lt : ∀ x, q₂ x < q₁ x := fun x => by
    rw [hq₁, hq₂, waveCoefficient, waveCoefficient]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left hE _) (by positivity)
  set θ₁ := prueferAngle q₁ 1 (W.sol ħ E₁) (W.solDeriv ħ E₁) with hθ₁
  set θ₂ := prueferAngle q₂ 1 (W.sol ħ E₂) (W.solDeriv ħ E₂) with hθ₂
  have eq : ∀ (E : ℝ) (x : ℝ), HasDerivAt
      (prueferAngle (waveCoefficient W.mass ħ W.V E) 1 (W.sol ħ E) (W.solDeriv ħ E))
      (1 * Real.cos (prueferAngle (waveCoefficient W.mass ħ W.V E) 1 (W.sol ħ E)
          (W.solDeriv ħ E) x) ^ 2
        + -waveCoefficient W.mass ħ W.V E x
          * Real.sin (prueferAngle (waveCoefficient W.mass ħ W.V E) 1 (W.sol ħ E)
            (W.solDeriv ħ E) x) ^ 2) x := fun E x => by
    have c := continuous_waveCoefficient W.continuous_V W.mass ħ E
    refine (hasDerivAt_prueferAngle (W.isSecondOrderSolution_sol ħ E) c (W.solDeriv_zero ħ E)
      one_pos x).congr_deriv ?_
    rw [rate_eq_cos_sin (W.isSecondOrderSolution_sol ħ E) c (W.sol_zero ħ E)
      (W.solDeriv_zero ħ E) one_pos, inv_one, one_mul (waveCoefficient _ _ _ _ _)]
  have e₁ := eq E₁
  have e₂ := eq E₂
  rw [← hq₁, ← hθ₁] at e₁
  rw [← hq₂, ← hθ₂] at e₂
  have start₁ : θ₁ 0 = 0 := intervalIntegral.integral_same
  have start₂ : θ₂ 0 = 0 := intervalIntegral.integral_same
  have le := le_of_angle_equations (α := 1) (β₁ := fun x => -q₁ x) (β₂ := fun x => -q₂ x)
    (b := 0) (c := W.width) e₁ e₂ c₁.neg (fun x _ => neg_le_neg (lt x).le)
    (start₁.trans start₂.symm).le
  have atL := le W.width ⟨W.width_pos.le, le_rfl⟩
  refine lt_of_le_of_ne atL fun h => ?_
  -- equal angles at the second wall would force equal angles everywhere
  have back : ∀ (f : ℝ → ℝ) (β : ℝ → ℝ),
      (∀ x, HasDerivAt f (1 * Real.cos (f x) ^ 2 + β x * Real.sin (f x) ^ 2) x) →
      ∀ x, HasDerivAt (fun x => -f (W.width - x))
        (1 * Real.cos (-f (W.width - x)) ^ 2
          + β (W.width - x) * Real.sin (-f (W.width - x)) ^ 2) x := fun f β hf x => by
    refine ((hf (W.width - x)).comp_const_sub W.width x).fun_neg.congr_deriv ?_
    rw [neg_neg, Real.cos_neg, Real.sin_neg, neg_sq]
  have rev := le_of_angle_equations (α := 1) (β₁ := fun x => -q₁ (W.width - x))
    (β₂ := fun x => -q₂ (W.width - x)) (b := 0) (c := W.width)
    (back θ₁ (fun x => -q₁ x) e₁) (back θ₂ (fun x => -q₂ x) e₂)
    (c₁.comp (continuous_const.sub continuous_id)).neg
    (fun x _ => neg_le_neg (lt _).le) (by
      rw [sub_zero]
      exact neg_le_neg h.ge)
  have same : ∀ x ∈ Icc 0 W.width, θ₁ x = θ₂ x := fun x hx => by
    have h' := rev (W.width - x) ⟨sub_nonneg.2 hx.2, sub_le_self _ hx.1⟩
    simp only [sub_sub_cancel] at h'
    exact le_antisymm (le x hx) (neg_le_neg_iff.1 h')
  have sin0 : ∀ x ∈ Ioo 0 W.width, Real.sin (θ₂ x) = 0 := fun x hx => by
    have ev : θ₁ =ᶠ[nhds x] θ₂ := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact same y (Ioo_subset_Icc_self hy)
    have d := (e₁ x).unique ((e₂ x).congr_of_eventuallyEq ev)
    rw [same x (Ioo_subset_Icc_self hx)] at d
    have : (q₁ x - q₂ x) * Real.sin (θ₂ x) ^ 2 = 0 := by linear_combination -d
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 this).resolve_left (sub_pos.2 (lt x)).ne')
  -- but the angle increases where its sine vanishes
  have hc : Continuous θ₂ := continuous_iff_continuousAt.2 fun x => (e₂ x).continuousAt
  have h0 : Real.sin (θ₂ 0) = 0 := by rw [start₂, Real.sin_zero]
  have hmid : W.width / 2 ∈ Ioo 0 W.width := ⟨half_pos W.width_pos, half_lt_self W.width_pos⟩
  have c1 : Real.cos (θ₂ (W.width / 2)) ^ 2 = 1 := by
    rw [Real.cos_sq', sin0 _ hmid, zero_pow two_ne_zero, sub_zero]
  have d0 : HasDerivAt (fun x => Real.sin (θ₂ x)) (Real.cos (θ₂ (W.width / 2)))
      (W.width / 2) := by
    refine (e₂ (W.width / 2)).sin.congr_deriv ?_
    rw [sin0 _ hmid, c1, zero_pow two_ne_zero, mul_zero, add_zero, mul_one, mul_one]
  have ev : (fun x => Real.sin (θ₂ x)) =ᶠ[nhds (W.width / 2)] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with y hy
    exact sin0 y hy
  have zero := d0.unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ev)
  rw [zero, zero_pow two_ne_zero] at c1
  exact zero_ne_one c1

end WalledWell

end PhysicsMath.QuantumMechanics.Semiclassics
