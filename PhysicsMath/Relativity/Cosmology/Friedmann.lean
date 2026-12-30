module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhysicsMath.Relativity.Cosmology.FLRW
public import PhysicsMath.Relativity.General.EinsteinEquation

/-!
# The Friedmann equations

Einstein's equation for the Friedmann–Lemaître–Robertson–Walker metric filled with a perfect fluid
at rest in the coordinates.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`).

## Inputs
The symmetric form of the metric (`flrwMetric`), and the matter: a perfect fluid
`T_μν = (ε + p) u_μ u_ν - p g_μν` with the energy density `ε(x⁰)`, the pressure `p(x⁰)` and the
comoving velocity `u = (1, 0, 0, 0)`; later an equation of state `p = w ε`.

## Main results
- `satisfiesEinsteinEquation_flrwMetric_iff`: Einstein's equation ↔ the two Friedmann equations
- `hasDerivAt_energyDensity`: the continuity equation `ε' = -3 (a'/a) (ε + p)`
- `second_of_first_of_continuity`: the converse where `a' ≠ 0`
- `FriedmannEquations.acceleration`: `a''/a = -κ (ε + 3p)/6 + Λ/3`
- `mul_rpow_eq_of_equationOfState`: `ε a^(3 (1 + w))` is constant

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §111, §112
- R. M. Wald, *General Relativity*, §5.2
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.Cosmology

/-- The stress-energy tensor `T_μν = (ε + p) u_μ u_ν - p g_μν` of a **perfect fluid** with the
energy density `ε`, the pressure `p` and the velocity `u^μ`, normalized by `g_μν u^μ u^ν = 1`. -/
noncomputable def perfectFluid {n : ℕ} (g : ChartMetric n) (energyDensity pressure : ℝ)
    (u y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (energyDensity + pressure) • Matrix.vecMulVec (g.toFun y *ᵥ u) (g.toFun y *ᵥ u)
    - pressure • g.toFun y

/-- The stress-energy tensor of a perfect fluid at rest in the coordinates of `flrwMetric`, with
the energy density `ε(x⁰)` and the pressure `p(x⁰)`. -/
noncomputable def comovingFluid (a : ScaleFactor) (k : ℝ) (ε p : ℝ → ℝ) (y : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  perfectFluid (flrwMetric a k) (ε (y 0)) (p (y 0)) (Pi.single 0 1) y

/-- The **Friedmann equations** at the time `t`, with `x⁰ = c · time` as the variable:
`3 (a'² + k)/a² - Λ = κ ε` and `2 a''/a + (a'² + k)/a² - Λ = -κ p`. -/
structure FriedmannEquations (a : ScaleFactor) (k cosmologicalConstant coupling : ℝ)
    (ε p : ℝ → ℝ) (t : ℝ) : Prop where
  /-- The first Friedmann equation, the `00` component of Einstein's equation. -/
  first : 3 * (deriv a.toFun t ^ 2 + k) / a.toFun t ^ 2 - cosmologicalConstant = coupling * ε t
  /-- The second Friedmann equation, the spatial components of Einstein's equation. -/
  second : 2 * deriv (deriv a.toFun) t / a.toFun t + (deriv a.toFun t ^ 2 + k) / a.toFun t ^ 2
    - cosmologicalConstant = -(coupling * p t)

variable {a : ScaleFactor} {k Λ κ w t : ℝ} {ε p : ℝ → ℝ} {y : Fin 4 → ℝ} {s : Set ℝ}

/-- In the rest frame `T = diag(ε, -p g_11, -p g_22, -p g_33)`. -/
theorem comovingFluid_eq (a : ScaleFactor) (k : ℝ) (ε p : ℝ → ℝ) (y : Fin 4 → ℝ) :
    comovingFluid a k ε p y
      = Matrix.diagonal fun i => if i = 0 then ε (y 0) else -p (y 0) * flrwDiagonal a k i y := by
  have hu : (flrwMetric a k).toFun y *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    rw [flrwMetric_toFun]
    ext i
    rw [Matrix.mulVec_diagonal]
    fin_cases i <;> simp [flrwDiagonal]
  rw [comovingFluid, perfectFluid, hu, flrwMetric_toFun]
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 0
    · subst hi
      simp [Matrix.vecMulVec_apply]
    · simp [Matrix.vecMulVec_apply, hi]
  · have : (Pi.single 0 1 : Fin 4 → ℝ) i * (Pi.single 0 1 : Fin 4 → ℝ) j = 0 := by
      by_cases hi : i = 0
      · subst hi
        simp [Ne.symm hij]
      · simp [hi]
    simp [Matrix.vecMulVec_apply, hij, this]

/-- **Einstein's equation is equivalent to the Friedmann equations** for a comoving perfect fluid in
a Friedmann–Lemaître–Robertson–Walker spacetime. -/
theorem satisfiesEinsteinEquation_flrwMetric_iff :
    SatisfiesEinsteinEquation (flrwMetric a k) Λ κ (comovingFluid a k ε p)
      ↔ ∀ t ∈ a.times, FriedmannEquations a k Λ κ ε p t := by
  have key : ∀ y ∈ flrwDomain a k,
      ((flrwMetric a k).einstein y - Λ • (flrwMetric a k).toFun y = κ • comovingFluid a k ε p y
        ↔ FriedmannEquations a k Λ κ ε p (y 0)) := by
    intro y hy
    rw [einstein_flrwMetric hy, flrwMetric_toFun, comovingFluid_eq, ← Matrix.diagonal_smul,
      ← Matrix.diagonal_smul, Matrix.diagonal_sub, Matrix.diagonal_eq_diagonal_iff]
    constructor
    · intro h
      have h00 := h 0
      have h11 := h 1
      simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, flrwDiagonal_zero, mul_one] at h00
      simp only [Fin.reduceEq, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at h11
      refine ⟨h00, mul_right_cancel₀ (flrwDiagonal_ne_zero hy 1) ?_⟩
      linear_combination h11
    · intro h i
      by_cases hi : i = 0
      · subst hi
        simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, flrwDiagonal_zero, mul_one]
        exact h.first
      · simp only [ite_eq_right hi, Pi.smul_apply, smul_eq_mul]
        linear_combination flrwDiagonal a k i y * h.second
  constructor
  · intro h t ht
    obtain ⟨y, hy, rfl⟩ := exists_mem_flrwDomain a k ht
    exact (key y hy).1 (h y hy)
  · exact fun h y hy => (key y hy).2 (h _ hy.1)

/-- The derivative of the left-hand side of the first Friedmann equation. -/
theorem hasDerivAt_first (a : ScaleFactor) (k Λ : ℝ) (ht : t ∈ a.times) :
    HasDerivAt (fun t => 3 * (deriv a.toFun t ^ 2 + k) / a.toFun t ^ 2 - Λ)
      (6 * (deriv a.toFun t / a.toFun t) * (deriv (deriv a.toFun) t / a.toFun t
        - (deriv a.toFun t ^ 2 + k) / a.toFun t ^ 2)) t := by
  have ha := a.ne_zero ht
  refine (((((a.hasDerivAt_deriv ht).fun_pow 2).add_const k).const_mul 3).fun_div
    ((a.hasDerivAt ht).fun_pow 2) (pow_ne_zero 2 ha)).sub_const Λ |>.congr_deriv ?_
  push_cast
  field_simp
  ring

/-- **The continuity equation** `ε' + 3 (a'/a) (ε + p) = 0` follows from the Friedmann equations
near the time `t`. That `ε` is differentiable is part of the conclusion. -/
theorem hasDerivAt_energyDensity_of_eventually
    (h : ∀ᶠ s in 𝓝 t, FriedmannEquations a k Λ κ ε p s) (hκ : κ ≠ 0) (ht : t ∈ a.times) :
    HasDerivAt ε (-3 * (deriv a.toFun t / a.toFun t) * (ε t + p t)) t := by
  have heq : (fun t => κ⁻¹ * (3 * (deriv a.toFun t ^ 2 + k) / a.toFun t ^ 2 - Λ))
      =ᶠ[𝓝 t] ε := h.mono fun s hs => by
    simp only [hs.first, inv_mul_cancel_left₀ hκ]
  refine (((hasDerivAt_first a k Λ ht).const_mul κ⁻¹).congr_of_eventuallyEq heq.symm).congr_deriv ?_
  have h1 := h.self_of_nhds.first
  have h2 := h.self_of_nhds.second
  have h3 : deriv (deriv a.toFun) t / a.toFun t - (deriv a.toFun t ^ 2 + k) / a.toFun t ^ 2
      = -(κ * (ε t + p t)) / 2 := by
    linear_combination (1 / 2 : ℝ) * h2 - (1 / 2 : ℝ) * h1
  rw [h3]
  field_simp
  ring

/-- The continuity equation for a solution of the Friedmann equations at all times of the model. -/
theorem hasDerivAt_energyDensity (h : ∀ t ∈ a.times, FriedmannEquations a k Λ κ ε p t)
    (hκ : κ ≠ 0) (ht : t ∈ a.times) :
    HasDerivAt ε (-3 * (deriv a.toFun t / a.toFun t) * (ε t + p t)) t :=
  hasDerivAt_energyDensity_of_eventually
    (Filter.eventually_of_mem (a.isOpen_times.mem_nhds ht) h) hκ ht

/-- **The second Friedmann equation from the first one and continuity**, where `a' ≠ 0`. The
first one is needed near the time `t` only. -/
theorem second_of_first_of_continuity
    (h : ∀ᶠ s in 𝓝 t, 3 * (deriv a.toFun s ^ 2 + k) / a.toFun s ^ 2 - Λ = κ * ε s)
    (ht : t ∈ a.times)
    (hc : HasDerivAt ε (-3 * (deriv a.toFun t / a.toFun t) * (ε t + p t)) t)
    (ha' : deriv a.toFun t ≠ 0) :
    FriedmannEquations a k Λ κ ε p t := by
  refine ⟨h.self_of_nhds, ?_⟩
  have heq : (fun t => κ * ε t)
      =ᶠ[𝓝 t] fun t => 3 * (deriv a.toFun t ^ 2 + k) / a.toFun t ^ 2 - Λ :=
    h.mono fun s hs => hs.symm
  have hu := ((hasDerivAt_first a k Λ ht).congr_of_eventuallyEq heq).unique (hc.const_mul κ)
  have hH : deriv a.toFun t / a.toFun t ≠ 0 := div_ne_zero ha' (a.ne_zero ht)
  have h3 : deriv (deriv a.toFun) t / a.toFun t - (deriv a.toFun t ^ 2 + k) / a.toFun t ^ 2
      = -(κ * (ε t + p t)) / 2 := by
    refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) hH) ?_
    rw [hu]
    ring
  linear_combination 2 * h3 + h.self_of_nhds

/-- The Friedmann equations only see the values of `ε` and `p` at the time `t`. -/
theorem FriedmannEquations.congr {ε' p' : ℝ → ℝ} (h : FriedmannEquations a k Λ κ ε p t)
    (hε : ε t = ε' t) (hp : p t = p' t) : FriedmannEquations a k Λ κ ε' p' t :=
  ⟨hε ▸ h.first, hp ▸ h.second⟩

/-- **The acceleration equation** `a''/a = -κ (ε + 3 p)/6 + Λ/3`. -/
theorem FriedmannEquations.acceleration (h : FriedmannEquations a k Λ κ ε p t) :
    deriv (deriv a.toFun) t / a.toFun t = -(κ * (ε t + 3 * p t)) / 6 + Λ / 3 := by
  linear_combination (1 / 2 : ℝ) * h.second - (1 / 6 : ℝ) * h.first

/-- With `ε + 3 p ≥ 0`, `Λ ≤ 0` and `κ ≥ 0` the expansion does not accelerate. -/
theorem FriedmannEquations.deriv_deriv_nonpos (h : FriedmannEquations a k Λ κ ε p t)
    (ht : t ∈ a.times) (hκ : 0 ≤ κ) (hΛ : Λ ≤ 0) (hmatter : 0 ≤ ε t + 3 * p t) :
    deriv (deriv a.toFun) t ≤ 0 := by
  have hacc := h.acceleration
  rw [div_eq_iff (a.ne_zero ht)] at hacc
  rw [hacc]
  refine mul_nonpos_of_nonpos_of_nonneg ?_ (a.pos t ht).le
  linarith [mul_nonneg hκ hmatter]

/-! ### Equations of state -/

/-- The continuity equation with `p = w ε` gives `ε a^(3 (1 + w)) = const` on every interval of
times. -/
theorem mul_rpow_eq_of_equationOfState (hs : IsOpen s) (hs' : IsPreconnected s)
    (hsa : s ⊆ a.times)
    (hc : ∀ t ∈ s, HasDerivAt ε (-3 * (deriv a.toFun t / a.toFun t) * (ε t + w * ε t)) t)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    ε t₁ * a.toFun t₁ ^ (3 * (1 + w)) = ε t₂ * a.toFun t₂ ^ (3 * (1 + w)) := by
  have hd : ∀ t ∈ s, HasDerivAt (fun t => ε t * a.toFun t ^ (3 * (1 + w))) 0 t := fun t ht => by
    have ha := a.ne_zero (hsa ht)
    refine ((hc t ht).fun_mul ((a.hasDerivAt (hsa ht)).rpow_const (p := 3 * (1 + w))
      (Or.inl ha))).congr_deriv ?_
    rw [Real.rpow_sub_one ha]
    field_simp
    ring
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) h₁ h₂

/-- For a fluid with `p = w ε` that solves Einstein's equation, `ε a^(3 (1 + w))` is constant on
every interval of times. -/
theorem mul_rpow_eq_of_satisfiesEinsteinEquation
    (h : SatisfiesEinsteinEquation (flrwMetric a k) Λ κ (comovingFluid a k ε fun t => w * ε t))
    (hκ : κ ≠ 0) (hs : IsOpen s) (hs' : IsPreconnected s) (hsa : s ⊆ a.times)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    ε t₁ * a.toFun t₁ ^ (3 * (1 + w)) = ε t₂ * a.toFun t₂ ^ (3 * (1 + w)) :=
  mul_rpow_eq_of_equationOfState (ε := ε) (w := w) hs hs' hsa
    (fun _ ht => hasDerivAt_energyDensity (satisfiesEinsteinEquation_flrwMetric_iff.1 h) hκ
      (hsa ht)) h₁ h₂

end PhysicsMath.Relativity.Cosmology
