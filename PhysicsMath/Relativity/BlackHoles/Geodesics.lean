module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.PseudoRiemannian.Coordinates
public import PhysicsMath.Relativity.General.Examples.Schwarzschild
public import PhysicsMath.Relativity.General.LocalGeodesic

/-!
# Geodesics of the Schwarzschild spacetime

Geodesics in the exterior region `r > r_s` of `schwarzschildMetric`, in the coordinates
`(t, r, θ, φ)` with `t = x⁰ = c · time`. They are stated for pieces of worldlines (`IsGeodesicOn`);
a whole worldline (`IsGeodesic`) is the case `s = univ`.

## Physical assumptions
- Free fall is motion of stationary action, `IsFreeFallOn` (`General/Postulates.lean`); on an open
  set of parameter values this is the geodesic equation (`isFreeFallOn_iff_isGeodesicOn`). Bodies
  have `g_μν u^μ u^ν > 0`, light has `g_μν u^μ u^ν = 0`.
- The metric is an input; that it solves the vacuum Einstein equation is
  `satisfiesEinsteinEquation_schwarzschildMetric`.

## Main results
- `geodesicTerm_schwarzschildMetric`: the geodesic equation
- `energy_eq`, `angularMomentum_eq`: the conserved `E = (1 - r_s/r) t'` and `L = r² sin² θ φ'`
- `equatorial`: motion that is tangent to the equatorial plane stays in it
- `radial_equation`: `r'² + V(r) = E²` with `V = (1 - r_s/r) (η + L²/r²)`, `η = g_μν u^μ u^ν`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §101
- R. M. Wald, *General Relativity*, §6.3
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.BlackHoles

/-- The geodesic term of a diagonal metric:
`Γ^a_{bc} v^b v^c = (2 v^a v^b ∂_b h_a - (v^b)² ∂_a h_b) / (2 h_a)`. -/
theorem geodesicTerm_ofDiagonal {n : ℕ} {U : Set (Fin n → ℝ)} {hU : IsOpen U}
    {h : Fin n → (Fin n → ℝ) → ℝ} {hh : ∀ a, ContDiffOn ℝ ∞ (h a) U}
    {hne : ∀ y ∈ U, ∀ a, h a y ≠ 0} {y : Fin n → ℝ} (hy : y ∈ U) (v : Fin n → ℝ) (a : Fin n) :
    geodesicTerm (ChartMetric.ofDiagonal U hU h hh hne) y v a
      = (2 * v a * ∑ b, v b * partialDeriv b (h a) y
          - ∑ b, v b ^ 2 * partialDeriv a (h b) y) / (2 * h a y) := by
  have hrow : ∀ b, ((ChartMetric.ofDiagonal U hU h hh hne).christoffel y b *ᵥ v) a
      = (v a * partialDeriv b (h a) y
          + (if a = b then ∑ c, v c * partialDeriv c (h a) y else 0)
          - v b * partialDeriv a (h b) y) / (2 * h a y) := by
    intro b
    simp only [Matrix.mulVec, dotProduct, ChartMetric.christoffel_ofDiagonal hy, div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    congr 1
    simp only [sub_mul, add_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp only [mul_comm]
  simp only [geodesicTerm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hrow, mul_div_assoc']
  rw [← Finset.sum_div]
  congr 1
  simp only [mul_sub, mul_add, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have h1 : ∑ b, v b * (v a * partialDeriv b (h a) y)
      = v a * ∑ b, v b * partialDeriv b (h a) y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ b, v b * (v b * partialDeriv a (h b) y)
      = ∑ b, v b ^ 2 * partialDeriv a (h b) y :=
    Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h2]
  ring

variable {rs : ℝ} {hrs : 0 ≤ rs} {y : Fin 4 → ℝ} {x : ℝ → Fin 4 → ℝ} {s : Set ℝ} {l l₀ l₁ l₂ : ℝ}

/-- In the exterior region `r`, `r - r_s`, `1 - r_s/r` and `sin θ` do not vanish. -/
theorem ne_zero_of_mem (hrs : 0 ≤ rs) (hy : y ∈ schwarzschildDomain rs) :
    y 1 ≠ 0 ∧ y 1 - rs ≠ 0 ∧ 1 - rs / y 1 ≠ 0 ∧ Real.sin (y 2) ≠ 0 := by
  have h1 : 0 < y 1 := lt_of_le_of_lt hrs hy.1
  have h2 : y 1 - rs ≠ 0 := (sub_pos.2 hy.1).ne'
  refine ⟨h1.ne', h2, ?_, (Real.sin_pos_of_pos_of_lt_pi hy.2.1 hy.2.2).ne'⟩
  rw [one_sub_div h1.ne']
  exact div_ne_zero h2 h1.ne'

/-- `d/dr (1 - r_s/r) = r_s/r²`. -/
theorem hasDerivAt_lapse (rs : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => 1 - rs / r) (rs / r ^ 2) r := by
  refine (((hasDerivAt_inv hr).const_mul rs).const_sub 1).congr_deriv ?_
  field_simp

/-- **The geodesic equation** of the Schwarzschild metric: the term `Γ^μ_{αβ} v^α v^β`. -/
theorem geodesicTerm_schwarzschildMetric (hrs : 0 ≤ rs) (hy : y ∈ schwarzschildDomain rs)
    (v : Fin 4 → ℝ) :
    geodesicTerm (schwarzschildMetric rs hrs) y v
      = ![rs / (y 1 * (y 1 - rs)) * v 0 * v 1,
          rs * (y 1 - rs) / (2 * y 1 ^ 3) * v 0 ^ 2 - rs / (2 * y 1 * (y 1 - rs)) * v 1 ^ 2
            - (y 1 - rs) * (v 2 ^ 2 + Real.sin (y 2) ^ 2 * v 3 ^ 2),
          2 / y 1 * v 1 * v 2 - Real.sin (y 2) * Real.cos (y 2) * v 3 ^ 2,
          2 / y 1 * v 1 * v 3 + 2 * (Real.cos (y 2) / Real.sin (y 2)) * v 2 * v 3] := by
  obtain ⟨h1, h2, h3, h4⟩ := ne_zero_of_mem hrs hy
  have hf := hasDerivAt_lapse rs h1
  have hf' : HasDerivAt (fun r : ℝ => -(1 - rs / r)⁻¹) (rs / (y 1 - rs) ^ 2) (y 1) := by
    refine (hf.fun_inv h3).neg.congr_deriv ?_
    field_simp
  have hr : HasDerivAt (fun r : ℝ => -r ^ 2) (-(2 * y 1)) (y 1) := by
    refine (hasDerivAt_pow 2 (y 1)).neg.congr_deriv ?_
    ring
  have hsin : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2) (2 * Real.sin (y 2) * Real.cos (y 2))
      (y 2) := by
    refine ((Real.hasDerivAt_sin (y 2)).pow 2).congr_deriv ?_
    ring
  have d0 : ∀ c, partialDeriv c (schwarzschildDiagonal rs 0) y
      = if c = 1 then rs / y 1 ^ 2 else 0 :=
    fun c => partialDeriv_coord (F := fun r => 1 - rs / r) (k := 1) hf c
  have d1 : ∀ c, partialDeriv c (schwarzschildDiagonal rs 1) y
      = if c = 1 then rs / (y 1 - rs) ^ 2 else 0 :=
    fun c => partialDeriv_coord (F := fun r => -(1 - rs / r)⁻¹) (k := 1) hf' c
  have d2 : ∀ c, partialDeriv c (schwarzschildDiagonal rs 2) y
      = if c = 1 then -(2 * y 1) else 0 :=
    fun c => partialDeriv_coord (F := fun r => -r ^ 2) (k := 1) hr c
  have d3 : ∀ c, partialDeriv c (schwarzschildDiagonal rs 3) y
      = (if c = 1 then -(2 * y 1) else 0) * Real.sin (y 2) ^ 2
        + -y 1 ^ 2 * (if c = 2 then 2 * Real.sin (y 2) * Real.cos (y 2) else 0) :=
    fun c => partialDeriv_coord_mul (F := fun r => -r ^ 2) (G := fun θ => Real.sin θ ^ 2)
      (i := 1) (j := 2) hr hsin c
  have e0 : schwarzschildDiagonal rs 0 y = 1 - rs / y 1 := rfl
  have e1 : schwarzschildDiagonal rs 1 y = -(1 - rs / y 1)⁻¹ := rfl
  have e2 : schwarzschildDiagonal rs 2 y = -y 1 ^ 2 := rfl
  have e3 : schwarzschildDiagonal rs 3 y = -y 1 ^ 2 * Real.sin (y 2) ^ 2 := rfl
  ext a
  rw [schwarzschildMetric, geodesicTerm_ofDiagonal hy]
  fin_cases a <;>
    simp [Fin.sum_univ_four, d0, d1, d2, d3, e0, e1, e2, e3] <;> field_simp <;> ring

/-- `g_μν v^μ v^ν` in the Schwarzschild metric. -/
theorem metric_schwarzschildMetric (y v : Fin 4 → ℝ) :
    v ⬝ᵥ ((schwarzschildMetric rs hrs).toFun y *ᵥ v)
      = (1 - rs / y 1) * v 0 ^ 2 - (1 - rs / y 1)⁻¹ * v 1 ^ 2
        - y 1 ^ 2 * (v 2 ^ 2 + Real.sin (y 2) ^ 2 * v 3 ^ 2) := by
  have hg : (schwarzschildMetric rs hrs).toFun y
      = Matrix.diagonal fun a => schwarzschildDiagonal rs a y := rfl
  rw [hg]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four, schwarzschildDiagonal,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The **energy** per unit mass `E = (1 - r_s/r) dt/dλ`, in units of `c²` when `λ = c τ`. -/
noncomputable def energy (rs : ℝ) (x : ℝ → Fin 4 → ℝ) (l : ℝ) : ℝ :=
  (1 - rs / x l 1) * deriv x l 0

/-- The **angular momentum** about the axis, per unit mass, `L = r² sin² θ dφ/dλ`. -/
noncomputable def angularMomentum (x : ℝ → Fin 4 → ℝ) (l : ℝ) : ℝ :=
  x l 1 ^ 2 * Real.sin (x l 2) ^ 2 * deriv x l 3

/-- The coordinates of a geodesic are differentiable. -/
theorem hasDerivAt_coordinate (hx : IsGeodesicOn (schwarzschildMetric rs hrs) x s) (hl : l ∈ s)
    (a : Fin 4) : HasDerivAt (fun l => x l a) (deriv x l a) l :=
  hasDerivAt_pi.1 (hx.differentiableAt l hl).hasDerivAt a

/-- The geodesic equation for one coordinate. -/
theorem hasDerivAt_velocity (hx : IsGeodesicOn (schwarzschildMetric rs hrs) x s) (hl : l ∈ s)
    (a : Fin 4) :
    HasDerivAt (fun l => deriv x l a)
      (-geodesicTerm (schwarzschildMetric rs hrs) (x l) (deriv x l) a) l :=
  hasDerivAt_pi.1 (hx.equation l hl) a

private theorem constant_of_hasDerivAt_zero {f : ℝ → ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (h : ∀ l ∈ s, HasDerivAt f 0 l) (h₁ : l₁ ∈ s) (h₂ : l₂ ∈ s) : f l₁ = f l₂ :=
  hs.is_const_of_deriv_eq_zero hs' (fun l hl => (h l hl).differentiableAt.differentiableWithinAt)
    (fun l hl => (h l hl).deriv) h₁ h₂

/-- **Conservation of energy**. -/
theorem energy_eq (hx : IsGeodesicOn (schwarzschildMetric rs hrs) x s) (hs : IsOpen s)
    (hs' : IsPreconnected s) (h₁ : l₁ ∈ s) (h₂ : l₂ ∈ s) : energy rs x l₁ = energy rs x l₂ := by
  refine constant_of_hasDerivAt_zero hs hs' (fun l hl => ?_) h₁ h₂
  have hy := hx.mem_domain l hl
  obtain ⟨hr, hrr, -, -⟩ := ne_zero_of_mem hrs hy
  have hf := (hasDerivAt_lapse rs hr).comp l (hasDerivAt_coordinate hx hl 1)
  refine (hf.fun_mul (hasDerivAt_velocity hx hl 0)).congr_deriv ?_
  rw [geodesicTerm_schwarzschildMetric hrs hy]
  simp only [Matrix.cons_val_zero, Function.comp_apply]
  field_simp
  ring

/-- **Conservation of angular momentum**. -/
theorem angularMomentum_eq (hx : IsGeodesicOn (schwarzschildMetric rs hrs) x s) (hs : IsOpen s)
    (hs' : IsPreconnected s) (h₁ : l₁ ∈ s) (h₂ : l₂ ∈ s) :
    angularMomentum x l₁ = angularMomentum x l₂ := by
  refine constant_of_hasDerivAt_zero hs hs' (fun l hl => ?_) h₁ h₂
  have hy := hx.mem_domain l hl
  obtain ⟨hr, -, -, hsin⟩ := ne_zero_of_mem hrs hy
  have h := (((hasDerivAt_coordinate hx hl 1).fun_pow 2).fun_mul
    ((hasDerivAt_coordinate hx hl 2).sin.fun_pow 2)).fun_mul (hasDerivAt_velocity hx hl 3)
  refine h.congr_deriv ?_
  rw [geodesicTerm_schwarzschildMetric hrs hy]
  simp only [Matrix.cons_val]
  push_cast
  field_simp
  ring

/-- **Motion that is tangent to the equatorial plane stays in it**: if `θ = π/2` and `θ' = 0` at
one point of a geodesic, then `θ = π/2` everywhere. The proof uses that
`r⁴ θ'² + L²/sin² θ` is conserved. -/
theorem equatorial (hx : IsGeodesicOn (schwarzschildMetric rs hrs) x s) (hs : IsOpen s)
    (hs' : IsPreconnected s) (h₀ : l₀ ∈ s) (hθ : x l₀ 2 = Real.pi / 2) (hθ' : deriv x l₀ 2 = 0)
    (hl : l ∈ s) : x l 2 = Real.pi / 2 := by
  set L := angularMomentum x l₀ with hL
  set Q : ℝ → ℝ := fun l => x l 1 ^ 4 * deriv x l 2 ^ 2 + L ^ 2 / Real.sin (x l 2) ^ 2 with hQ
  have hQ' : ∀ l ∈ s, HasDerivAt Q 0 l := fun l hl => by
    have hy := hx.mem_domain l hl
    obtain ⟨hr, -, -, hsin⟩ := ne_zero_of_mem hrs hy
    have h := (((hasDerivAt_coordinate hx hl 1).fun_pow 4).fun_mul
      ((hasDerivAt_velocity hx hl 2).fun_pow 2)).fun_add
      ((hasDerivAt_const l (L ^ 2)).fun_div ((hasDerivAt_coordinate hx hl 2).sin.fun_pow 2)
        (pow_ne_zero 2 hsin))
    refine h.congr_deriv ?_
    have hLl : L = angularMomentum x l := angularMomentum_eq hx hs hs' h₀ hl
    rw [geodesicTerm_schwarzschildMetric hrs hy, hLl, angularMomentum]
    simp only [Matrix.cons_val]
    push_cast
    field_simp
    ring
  have hQ0 : Q l₀ = L ^ 2 := by simp [hQ, hθ, hθ']
  -- the velocity `θ'` vanishes on all of `s`
  have hzero : ∀ l ∈ s, deriv x l 2 = 0 := fun l hl => by
    have hy := hx.mem_domain l hl
    obtain ⟨hr, -, -, hsin⟩ := ne_zero_of_mem hrs hy
    have h : Q l = L ^ 2 := (constant_of_hasDerivAt_zero hs hs' hQ' hl h₀).trans hQ0
    have hle : L ^ 2 ≤ L ^ 2 / Real.sin (x l 2) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_of_le_one_right (sq_nonneg L) (Real.sin_sq_le_one _)
    have h4 : 0 ≤ x l 1 ^ 4 * deriv x l 2 ^ 2 := by positivity
    have h5 : x l 1 ^ 4 * deriv x l 2 ^ 2 = 0 := le_antisymm (by simp only [hQ] at h; linarith) h4
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 h5).resolve_left (pow_ne_zero 4 hr))
  have h := constant_of_hasDerivAt_zero (f := fun l => x l 2) hs hs'
    (fun l hl => hzero l hl ▸ hasDerivAt_coordinate hx hl 2) hl h₀
  exact h.trans hθ

/-- The **effective potential** `V(r) = (1 - r_s/r) (η + L²/r²)` of the radial motion, with
`η = g_μν u^μ u^ν`: `η = 1` for a body with proper time as parameter, `η = 0` for light. -/
noncomputable def effectivePotential (rs η L r : ℝ) : ℝ := (1 - rs / r) * (η + L ^ 2 / r ^ 2)

/-- **The radial equation** `(dr/dλ)² + V(r) = E²` for motion in the equatorial plane. -/
theorem radial_equation (hx : IsGeodesicOn (schwarzschildMetric rs hrs) x s) (hs : IsOpen s)
    (hs' : IsPreconnected s) (h₀ : l₀ ∈ s) (hθ : x l₀ 2 = Real.pi / 2) (hθ' : deriv x l₀ 2 = 0)
    {η : ℝ} (hη : deriv x l₀ ⬝ᵥ ((schwarzschildMetric rs hrs).toFun (x l₀) *ᵥ deriv x l₀) = η)
    (hl : l ∈ s) :
    deriv x l 1 ^ 2 + effectivePotential rs η (angularMomentum x l₀) (x l 1)
      = energy rs x l₀ ^ 2 := by
  have hy := hx.mem_domain l hl
  obtain ⟨hr, hrr, hf, -⟩ := ne_zero_of_mem hrs hy
  have hθl : x l 2 = Real.pi / 2 := equatorial hx hs hs' h₀ hθ hθ' hl
  have hθl' : deriv x l 2 = 0 := by
    have heq : (fun l => x l 2) =ᶠ[𝓝 l] fun _ => Real.pi / 2 :=
      Filter.eventuallyEq_of_mem (hs.mem_nhds hl) fun t ht => equatorial hx hs hs' h₀ hθ hθ' ht
    exact (hasDerivAt_coordinate hx hl 2).unique
      ((hasDerivAt_const l (Real.pi / 2)).congr_of_eventuallyEq heq)
  have hn := (hx.metric_velocity_eq hs hs' hl h₀).trans hη
  rw [metric_schwarzschildMetric, hθl, hθl', Real.sin_pi_div_two] at hn
  rw [energy_eq hx hs hs' h₀ hl, angularMomentum_eq hx hs hs' h₀ hl, ← hn]
  simp only [effectivePotential, energy, angularMomentum, hθl, Real.sin_pi_div_two]
  field_simp
  ring

end PhysicsMath.Relativity.BlackHoles
