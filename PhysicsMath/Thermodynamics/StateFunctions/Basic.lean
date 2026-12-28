module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Derivatives at constant ..., for two degrees of freedom

The states of the system are the points of a set in `ℝ × ℝ`, in arbitrary coordinates, and every
quantity (temperature, pressure, volume, ...) is a function of them. "The derivative of `f` with
respect to `g` at constant `h`" then does not depend on the coordinates: it is the quotient
`∂(f, h) / ∂(g, h)` of two Jacobian determinants. Pure analysis; no physical assumption is used.

## Main definitions
- `partialFst f`, `partialSnd f`: the partial derivatives with respect to the two coordinates
- `jacobian f g`: the Jacobian determinant `∂(f, g)`, the coefficient of `df ∧ dg`
- `derivAtConst f g h`: `(∂f/∂g)_h`

## Main results
- `hasDerivAt_comp_of_const`: along a curve on which `h` is constant,
  `df/dt = (∂f/∂g)_h dg/dt`
- `derivAtConst_fst`, `derivAtConst_snd`: in coordinates `(g, h)`, `(∂f/∂g)_h` is the partial
  derivative

## References
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed., §7.5
  (reduction of derivatives by Jacobians)
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Thermodynamics.StateFunctions

variable {f g h : ℝ × ℝ → ℝ} {x : ℝ × ℝ} {Ω : Set (ℝ × ℝ)}

/-- The partial derivative of `f` with respect to the first coordinate. -/
noncomputable def partialFst (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := fderiv ℝ f x (1, 0)

/-- The partial derivative of `f` with respect to the second coordinate. -/
noncomputable def partialSnd (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := fderiv ℝ f x (0, 1)

/-- The Jacobian determinant `∂(f, g)` with respect to the coordinates of the states. -/
noncomputable def jacobian (f g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  partialFst f x * partialSnd g x - partialSnd f x * partialFst g x

/-- `(∂f/∂g)_h`, the derivative of `f` with respect to `g` at constant `h`, defined as
`∂(f, h) / ∂(g, h)`. It is meaningful where `g` and `h` are independent, `∂(g, h) ≠ 0`; elsewhere
it is zero if `∂(g, h) = 0`, by the convention of division in Lean. See
`hasDerivAt_comp_of_const` for its meaning. -/
noncomputable def derivAtConst (f g h : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  jacobian f h x / jacobian g h x

theorem fderiv_apply_eq_partial (f : ℝ × ℝ → ℝ) (x v : ℝ × ℝ) :
    fderiv ℝ f x v = v.1 * partialFst f x + v.2 * partialSnd f x := by
  have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  rfl

/-- The first partial derivative is the derivative in the first coordinate with the second one
held fixed. -/
theorem partialFst_eq_of_hasDerivAt {d : ℝ} (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun t => f (t, x.2)) d x.1) : partialFst f x = d :=
  (hf.hasFDerivAt.comp_hasDerivAt x.1
    ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))).unique hd

/-- The second partial derivative is the derivative in the second coordinate with the first one
held fixed. -/
theorem partialSnd_eq_of_hasDerivAt {d : ℝ} (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun v => f (x.1, v)) d x.2) : partialSnd f x = d :=
  (hf.hasFDerivAt.comp_hasDerivAt x.2
    ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))).unique hd

theorem jacobian_swap (f g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : jacobian g f x = -jacobian f g x := by
  simp only [jacobian]; ring

@[simp]
theorem jacobian_self (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : jacobian f f x = 0 := by
  simp only [jacobian]; ring

theorem fderiv_eq_of_eqOn (hΩ : IsOpen Ω) (hfg : Set.EqOn f g Ω) (hx : x ∈ Ω) :
    fderiv ℝ f x = fderiv ℝ g x :=
  (hfg.eventuallyEq_of_mem (hΩ.mem_nhds hx)).fderiv_eq

/-- If `f` is the first coordinate, then `df = dx₁`. -/
theorem partial_of_eqOn_fst (hΩ : IsOpen Ω) (hf : Set.EqOn f Prod.fst Ω) (hx : x ∈ Ω) :
    partialFst f x = 1 ∧ partialSnd f x = 0 := by
  simp [partialFst, partialSnd, fderiv_eq_of_eqOn hΩ hf hx, fderiv_fst]

/-- If `f` is the second coordinate, then `df = dx₂`. -/
theorem partial_of_eqOn_snd (hΩ : IsOpen Ω) (hf : Set.EqOn f Prod.snd Ω) (hx : x ∈ Ω) :
    partialFst f x = 0 ∧ partialSnd f x = 1 := by
  simp [partialFst, partialSnd, fderiv_eq_of_eqOn hΩ hf hx, fderiv_snd]

/-- In coordinates `(g, h)`, the derivative `(∂f/∂g)_h` is the first partial derivative. -/
theorem derivAtConst_fst (hΩ : IsOpen Ω) (hg : Set.EqOn g Prod.fst Ω)
    (hh : Set.EqOn h Prod.snd Ω) (hx : x ∈ Ω) : derivAtConst f g h x = partialFst f x := by
  simp [derivAtConst, jacobian, partial_of_eqOn_fst hΩ hg hx, partial_of_eqOn_snd hΩ hh hx]

/-- In coordinates `(h, g)`, the derivative `(∂f/∂g)_h` is the second partial derivative. -/
theorem derivAtConst_snd (hΩ : IsOpen Ω) (hg : Set.EqOn g Prod.snd Ω)
    (hh : Set.EqOn h Prod.fst Ω) (hx : x ∈ Ω) : derivAtConst f g h x = partialSnd f x := by
  simp [derivAtConst, jacobian, partial_of_eqOn_snd hΩ hg hx, partial_of_eqOn_fst hΩ hh hx]

/-- A nonzero Jacobian implies that its second function is differentiable. -/
theorem differentiableAt_of_jacobian_ne_zero (hJ : jacobian g h x ≠ 0) :
    DifferentiableAt ℝ h x := by
  by_contra hn
  exact hJ (by simp [jacobian, partialFst, partialSnd, fderiv_zero_of_not_differentiableAt hn])

/-- Two continuously differentiable functions whose product vanishes on an open set are dependent
there: their Jacobian is zero. -/
theorem jacobian_eq_zero_of_mul_eq_zero (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω)
    (hg : ContDiffOn ℝ 1 g Ω) (h : ∀ y ∈ Ω, f y * g y = 0) (hx : x ∈ Ω) :
    jacobian f g x = 0 := by
  by_contra hJ
  have cf : ContinuousAt (fderiv ℝ f) x :=
    (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).continuousAt (hΩ.mem_nhds hx)
  have cg : ContinuousAt (fderiv ℝ g) x :=
    (hg.continuousOn_fderiv_of_isOpen hΩ le_rfl).continuousAt (hΩ.mem_nhds hx)
  have hc : ContinuousAt (jacobian f g) x :=
    ((cf.clm_apply continuousAt_const).mul (cg.clm_apply continuousAt_const)).sub
      ((cf.clm_apply continuousAt_const).mul (cg.clm_apply continuousAt_const))
  have hg0 : ∀ y ∈ Ω, jacobian f g y ≠ 0 → g y = 0 := by
    intro y hy hJy
    by_contra hgy
    have hf0 : f =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(hg.continuousOn.continuousAt (hΩ.mem_nhds hy)).eventually_ne hgy,
        hΩ.mem_nhds hy] with z hz hzΩ
      exact (mul_eq_zero.1 (h z hzΩ)).resolve_right hz
    exact hJy (by simp [jacobian, partialFst, partialSnd, hf0.fderiv_eq])
  have hg' : g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hc.eventually_ne hJ, hΩ.mem_nhds hx] with y hy hyΩ
    exact hg0 y hyΩ hy
  exact hJ (by simp [jacobian, partialFst, partialSnd, hg'.fderiv_eq])

/-- The meaning of `derivAtConst`: along a curve `γ` of states on which `h` is constant, and where
`g` and `h` are independent, `d(f ∘ γ)/dt = (∂f/∂g)_h d(g ∘ γ)/dt`. -/
theorem hasDerivAt_comp_of_const {γ : ℝ → ℝ × ℝ} {γ' : ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (hf : DifferentiableAt ℝ f (γ t))
    (hconst : ∀ᶠ τ in 𝓝 t, h (γ τ) = h (γ t)) (hJ : jacobian g h (γ t) ≠ 0) :
    HasDerivAt (fun τ => f (γ τ)) (derivAtConst f g h (γ t) * fderiv ℝ g (γ t) γ') t := by
  have hh := differentiableAt_of_jacobian_ne_zero hJ
  have hh0 : fderiv ℝ h (γ t) γ' = 0 :=
    (hh.hasFDerivAt.comp_hasDerivAt t hγ).unique
      ((hasDerivAt_const t (h (γ t))).congr_of_eventuallyEq hconst)
  refine (hf.hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv ?_
  rw [derivAtConst, div_mul_eq_mul_div, eq_div_iff hJ]
  rw [fderiv_apply_eq_partial] at hh0
  rw [fderiv_apply_eq_partial, fderiv_apply_eq_partial g]
  simp only [jacobian]
  linear_combination
    (partialFst g (γ t) * partialSnd f (γ t) - partialSnd g (γ t) * partialFst f (γ t)) * hh0

end PhysicsMath.Thermodynamics.StateFunctions
