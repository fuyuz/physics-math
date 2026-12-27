module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.ClassicalMechanics.Lagrangian.NaturalLagrangian
public import PhysicsMath.ClassicalMechanics.Lagrangian.StationaryAction

/-!
# Central forces and Kepler's second law

A particle moving under a force that points along the line to the origin, during an open interval
of times. The angular momentum is conserved, the motion stays in a plane through the centre, and
the areal velocity is constant.

In any dimension the angular momentum per unit mass is the antisymmetric operator
`wedge x v : a ↦ ⟪x, a⟫ v - ⟪v, a⟫ x`, that is, the bivector `x ∧ v`. Its squared norm is
`arealSq x v = ‖x‖²‖v‖² - ⟪x, v⟫²`. In three dimensions these are the vector `x × v` and
`‖x × v‖²`.

## Physical assumptions
- The principle of stationary action on an open set of times, `IsStationaryOn` (from
  `Lagrangian/Postulates.lean`).

The system itself is an input: a particle described by `L = m‖v‖²/2 - V(x)` with a central force.

## Main results
- `newton_of_isStationaryOn`: stationary paths satisfy `m a = F(x)`
- `wedge_eq`: conservation of angular momentum
- `arealVelocity_eq`: **Kepler's second law**, the areal velocity is constant
- `exists_mem_span`: the motion stays in a plane through the centre
- `cross_eq`, `arealVelocity_eq_norm_cross`: the same in three dimensions with `x × v`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §9, §14
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.Kepler

open Newtonian Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The bivector `x ∧ v`, as the antisymmetric operator `a ↦ ⟪x, a⟫ v - ⟪v, a⟫ x`. For a
particle at `x` with velocity `v` it is the angular momentum per unit mass. -/
def wedge (x v a : E) : E := ⟪x, a⟫_ℝ • v - ⟪v, a⟫_ℝ • x

/-- The squared norm `‖x‖²‖v‖² - ⟪x, v⟫²` of the bivector `x ∧ v`. The angular momentum of a
particle of mass `m` has the magnitude `m √(arealSq x v)`. -/
def arealSq (x v : E) : ℝ := ‖x‖ ^ 2 * ‖v‖ ^ 2 - ⟪x, v⟫_ℝ ^ 2

/-- The **areal velocity**: the area that the line from the centre to the particle sweeps out per
unit time, `√(‖x‖²‖v‖² - ⟪x, v⟫²)/2`. -/
noncomputable def arealVelocity (x v : E) : ℝ := √(arealSq x v) / 2

/-- `arealSq` is not negative (the Cauchy–Schwarz inequality). -/
theorem arealSq_nonneg (x v : E) : 0 ≤ arealSq x v := by
  have h := abs_real_inner_le_norm x v
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at h2
  exact sub_nonneg.2 h2

/-- The squared norm of `x ∧ v` in terms of the operator `wedge x v`. -/
theorem inner_wedge_self (x v : E) : ⟪wedge x v x, v⟫_ℝ = arealSq x v := by
  simp only [wedge, arealSq, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm x v]
  ring

/-- The force of the system `S` is **central**: it points along the line through the origin. -/
def IsCentral [CompleteSpace E] (S : ConservativeSystem E) : Prop :=
  ∀ x ∈ S.domain, ∃ c : ℝ, S.force x = c • x

/-- A stationary path has a velocity at every time of `s`. -/
theorem hasDerivAt_of_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {x : ℝ → F} {s : Set ℝ} {t : ℝ} (hs : IsOpen s) (hx : ContDiffOn ℝ 2 x s)
    (ht : t ∈ s) :
    HasDerivAt x (deriv x t) t :=
  ((hx.contDiffAt (hs.mem_nhds ht)).differentiableAt two_ne_zero).hasDerivAt

/-- A stationary path has an acceleration at every time of `s`. -/
theorem hasDerivAt_deriv_of_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {x : ℝ → F} {s : Set ℝ} {t : ℝ} (hs : IsOpen s) (hx : ContDiffOn ℝ 2 x s)
    (ht : t ∈ s) :
    HasDerivAt (deriv x) (deriv (deriv x) t) t := by
  have hv : ContDiffOn ℝ 1 (deriv x) s := hx.deriv_of_isOpen hs (by norm_num)
  exact ((hv.contDiffAt (hs.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt

section Newton

variable [CompleteSpace E] {S : ConservativeSystem E} {hV : ContDiffOn ℝ 2 S.potential S.domain}
variable {x : ℝ → E} {s : Set ℝ} {t : ℝ}

/-- **Newton's second law** `m a = F(x)` along a stationary path of `L = T - V`, together with the
derivatives that it refers to. -/
theorem newton_of_isStationaryOn (hx : IsStationaryOn (natural S hV) s x) (ht : t ∈ s) :
    x t ∈ S.domain ∧ HasDerivAt x (deriv x t) t
      ∧ HasDerivAt (deriv x) (deriv (deriv x) t) t
      ∧ S.mass • deriv (deriv x) t = S.force (x t) := by
  obtain ⟨hc, hmem, h⟩ :=
    (solvesEulerLagrangeOn_natural_iff S hV hx.isOpen x).1 hx.solvesEulerLagrangeOn
  exact ⟨hmem t ht, hasDerivAt_of_contDiffOn hx.isOpen hc ht,
    hasDerivAt_deriv_of_contDiffOn hx.isOpen hc ht, h t ht⟩

/-- Under a central force the acceleration is parallel to the position. -/
theorem exists_acceleration_eq_smul (hS : IsCentral S) (hx : IsStationaryOn (natural S hV) s x)
    (ht : t ∈ s) : ∃ c : ℝ, deriv (deriv x) t = c • x t := by
  obtain ⟨hmem, -, -, h⟩ := newton_of_isStationaryOn hx ht
  obtain ⟨c, hc⟩ := hS _ hmem
  refine ⟨S.mass⁻¹ * c, ?_⟩
  rw [mul_smul, ← hc, ← h, inv_smul_smul₀ S.mass_pos.ne']

end Newton

/-- A function with derivative zero at every time of an open interval is constant on it. -/
theorem eq_of_hasDerivAt_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s) (hf : ∀ t ∈ s, HasDerivAt f 0 t)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) : f t₁ = f t₂ :=
  hs.is_const_of_deriv_eq_zero hs'
    (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hf t ht).deriv)
    h₁ h₂

variable [CompleteSpace E] {S : ConservativeSystem E}
  {hV : ContDiffOn ℝ 2 S.potential S.domain} {x : ℝ → E} {s : Set ℝ}

/-- **Conservation of angular momentum** under a central force: the bivector `x ∧ v` is the same at
any two times of an open interval. -/
theorem wedge_eq (hS : IsCentral S) (hx : IsStationaryOn (natural S hV) s x)
    (hs : IsPreconnected s) {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) (a : E) :
    wedge (x t₁) (deriv x t₁) a = wedge (x t₂) (deriv x t₂) a := by
  refine eq_of_hasDerivAt_zero (f := fun t => wedge (x t) (deriv x t) a) hx.isOpen hs
    (fun t ht => ?_) h₁ h₂
  obtain ⟨-, hd, hdd, -⟩ := newton_of_isStationaryOn hx ht
  obtain ⟨c, hc⟩ := exists_acceleration_eq_smul hS hx ht
  have h := ((hd.inner ℝ (hasDerivAt_const t a)).fun_smul hdd).fun_sub
    ((hdd.inner ℝ (hasDerivAt_const t a)).fun_smul hd)
  refine h.congr_deriv ?_
  simp only [hc, inner_zero_right, zero_add, real_inner_smul_left]
  module

/-- The squared norm of `x ∧ v` is conserved under a central force. -/
theorem arealSq_eq (hS : IsCentral S) (hx : IsStationaryOn (natural S hV) s x)
    (hs : IsPreconnected s) {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    arealSq (x t₁) (deriv x t₁) = arealSq (x t₂) (deriv x t₂) := by
  have key : ∀ t ∈ s, HasDerivAt (fun t => arealSq (x t) (deriv x t)) 0 t := by
    intro t ht
    obtain ⟨-, hd, hdd, -⟩ := newton_of_isStationaryOn hx ht
    obtain ⟨c, hc⟩ := exists_acceleration_eq_smul hS hx ht
    have h := ((hd.inner ℝ hd).fun_mul (hdd.inner ℝ hdd)).fun_sub ((hd.inner ℝ hdd).fun_pow 2)
    have h' : HasDerivAt (fun t => arealSq (x t) (deriv x t)) _ t :=
      h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
        simp only [arealSq, real_inner_self_eq_norm_sq])
    refine h'.congr_deriv ?_
    simp only [hc, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (x t) (deriv x t)]
    ring
  exact eq_of_hasDerivAt_zero hx.isOpen hs key h₁ h₂

/-- **Kepler's second law**: under a central force the areal velocity is constant. -/
theorem arealVelocity_eq (hS : IsCentral S) (hx : IsStationaryOn (natural S hV) s x)
    (hs : IsPreconnected s) {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    arealVelocity (x t₁) (deriv x t₁) = arealVelocity (x t₂) (deriv x t₂) := by
  rw [arealVelocity, arealVelocity, arealSq_eq hS hx hs h₁ h₂]

omit [CompleteSpace E] in
/-- If `x ∧ v ≠ 0`, then `x` is a combination of the values of `wedge x v`. -/
theorem smul_arealSq_left (x v : E) :
    arealSq x v • x = ⟪x, v⟫_ℝ • wedge x v x - ‖x‖ ^ 2 • wedge x v v := by
  simp only [wedge, arealSq, real_inner_self_eq_norm_sq, real_inner_comm x v]
  module

/-- **The motion stays in a plane through the centre**: there are two vectors whose span contains
the position at every time. The particle must not pass through the centre, which matters only if the
angular momentum is zero. Then the motion even stays on a line. -/
theorem exists_mem_span (hS : IsCentral S) (hx : IsStationaryOn (natural S hV) s x)
    (hs : IsPreconnected s) (h0 : ∀ t ∈ s, x t ≠ 0) :
    ∃ a b : E, ∀ t ∈ s, x t ∈ Submodule.span ℝ {a, b} := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨0, 0, fun t ht => ht.elim⟩
  have hwedge : ∀ t ∈ s, ∀ a : E, wedge (x t) (deriv x t) a
      ∈ Submodule.span ℝ {x t₀, deriv x t₀} := by
    intro t ht a
    rw [wedge_eq hS hx hs ht ht₀]
    exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  by_cases hD : arealSq (x t₀) (deriv x t₀) = 0
  swap
  · refine ⟨x t₀, deriv x t₀, fun t ht => ?_⟩
    have hDt : arealSq (x t) (deriv x t) ≠ 0 := by rwa [arealSq_eq hS hx hs ht ht₀]
    have h := smul_arealSq_left (x t) (deriv x t)
    rw [← inv_smul_smul₀ hDt (x t), h]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (hwedge t ht _))
      (Submodule.smul_mem _ _ (hwedge t ht _)))
  · -- no angular momentum: the direction of the position is constant
    have hdir : ∀ t ∈ s, HasDerivAt (fun r => ‖x r‖⁻¹ • x r) 0 t := by
      intro t ht
      obtain ⟨-, hd, -, -⟩ := newton_of_isStationaryOn hx ht
      have hn : ‖x t‖ ≠ 0 := norm_ne_zero_iff.2 (h0 t ht)
      have hDt : arealSq (x t) (deriv x t) = 0 := by rw [arealSq_eq hS hx hs ht ht₀, hD]
      have hw : ‖x t‖ ^ 2 • deriv x t = ⟪x t, deriv x t⟫_ℝ • x t := by
        rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
        have : ⟪‖x t‖ ^ 2 • deriv x t - ⟪x t, deriv x t⟫_ℝ • x t,
            ‖x t‖ ^ 2 • deriv x t - ⟪x t, deriv x t⟫_ℝ • x t⟫_ℝ
            = ‖x t‖ ^ 2 * arealSq (x t) (deriv x t) := by
          simp only [arealSq, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
            real_inner_smul_left, real_inner_smul_right, real_inner_comm (x t) (deriv x t)]
          ring
        rw [this, hDt, mul_zero]
      have hsq : HasDerivAt (fun r => ‖x r‖ ^ 2) (2 * ⟪x t, deriv x t⟫_ℝ) t := hd.norm_sq
      have hnorm : HasDerivAt (fun r => ‖x r‖) (⟪x t, deriv x t⟫_ℝ / ‖x t‖) t := by
        have h := hsq.sqrt (pow_ne_zero 2 hn)
        simp only [Real.sqrt_sq (norm_nonneg _)] at h
        exact h.congr_deriv (by field_simp)
      refine ((hnorm.fun_inv hn).fun_smul hd).congr_deriv ?_
      have hv : deriv x t = (⟪x t, deriv x t⟫_ℝ / ‖x t‖ ^ 2) • x t := by
        rw [div_eq_inv_mul, mul_smul, ← hw, inv_smul_smul₀ (pow_ne_zero 2 hn)]
      conv_lhs => arg 1; arg 2; rw [hv]
      rw [smul_smul, ← add_smul]
      convert zero_smul ℝ (x t) using 2
      field_simp
      ring
    refine ⟨x t₀, x t₀, fun t ht => ?_⟩
    have heq := eq_of_hasDerivAt_zero hx.isOpen hs hdir ht ht₀
    have hn : ‖x t‖ ≠ 0 := norm_ne_zero_iff.2 (h0 t ht)
    rw [Set.pair_eq_singleton, ← smul_inv_smul₀ hn (x t), heq]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-! ### Three dimensions -/

/-- The cross product in three-dimensional Euclidean space. -/
noncomputable def cross (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)

/-- `‖x × v‖² = ‖x‖²‖v‖² - ⟪x, v⟫²` (Lagrange's identity). -/
theorem norm_cross_sq (a b : EuclideanSpace ℝ (Fin 3)) : ‖cross a b‖ ^ 2 = arealSq a b := by
  simp only [cross, arealSq, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, cross_apply,
    Fin.sum_univ_three]
  simp
  ring

/-- In three dimensions the areal velocity is `‖x × v‖/2`. -/
theorem arealVelocity_eq_norm_cross (a b : EuclideanSpace ℝ (Fin 3)) :
    arealVelocity a b = ‖cross a b‖ / 2 := by
  rw [arealVelocity, ← norm_cross_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **Conservation of angular momentum** in three dimensions: under a central force `x × v` is
constant. -/
theorem cross_eq {S : ConservativeSystem (EuclideanSpace ℝ (Fin 3))}
    {hV : ContDiffOn ℝ 2 S.potential S.domain} {x : ℝ → EuclideanSpace ℝ (Fin 3)} (hS : IsCentral S)
    (hx : IsStationaryOn (natural S hV) s x) (hs : IsPreconnected s) {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s)
    (h₂ : t₂ ∈ s) : cross (x t₁) (deriv x t₁) = cross (x t₂) (deriv x t₂) := by
  have key : ∀ (y w : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
      (cross y w) i = wedge y w (EuclideanSpace.single (i + 1) 1) (i + 2) := by
    intro y w i
    fin_cases i <;> simp [cross, wedge, cross_apply, EuclideanSpace.inner_single_right] <;> ring
  ext i
  rw [key, key, wedge_eq hS hx hs h₁ h₂]

end PhysicsMath.ClassicalMechanics.Kepler
