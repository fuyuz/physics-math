module

public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.CondensedMatter.Micromagnetism.Basic
public import PhysicsMath.CondensedMatter.Micromagnetism.SphereProfile
public import PhysicsMath.Mathematics.GlobalFlow
public import PhysicsMath.Mathematics.LinearODENonvanishing
public import PhysicsMath.Mathematics.LinearODEUnique
public import PhysicsMath.Mathematics.ScalarAutonomousODE

/-!
# A magnetic moment in an axial field with a current of spins: the exact solutions

A moment in the field `B_z = B + B_K m_z` along its easy axis `e_z` (an applied field `B` and a
uniaxial anisotropy), with the torque `a m × (m × e_z)` of a current of spins (Slonczewski, Berger).
Every solution that does not start at a pole is

  `m = (cos ψ / cosh u, sin ψ / cosh u, tanh u)`,
  `u' = (α γ (B + B_K tanh u) - a) / (1 + α²)`,  `ψ = ψ₀ + (a t + u - u₀) / α`.

Without current and anisotropy this is precession about the field with slow alignment.

## Physical assumptions
The equation of Landau, Lifshitz and Gilbert (`Basic.lean`), the energy of the moment (field and
uniaxial anisotropy) and the form of the torque of the current are inputs that describe the model.
The size of the torque `a` is taken to be independent of the direction of `m`.

Not covered: a torque with an angular dependence, a field-like torque, noise, and a current in a
moment whose length changes.

## Main definitions
- `axialField B BK`, `spinTorque a`, `IsAxialSolution γ α B BK a x`

## Main results
- `IsAxialSolution.hasDerivAt_z`: `(1 + α²) ṁ_z = (αγ(B + B_K m_z) - a)(1 - m_z²)`
- `isAxialSolution_sphereProfile`, `exists_isAxialSolution`: the solutions
- `IsAxialSolution.exists_eq_sphereProfile`: every solution off the poles has this form

## References
- J. C. Slonczewski, *Current-driven excitation of magnetic multilayers*,
  J. Magn. Magn. Mater. **159**, L1 (1996)
- L. Berger, *Emission of spin waves by a magnetic multilayer traversed by a current*,
  Phys. Rev. B **54**, 9353 (1996)
-/

@[expose] public section

open Real Matrix Set PhysicsMath.Mathematics
open scoped NNReal

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- The field `(B + B_K m_z) e_z`: an applied field `B` along the easy axis and the field of a
uniaxial anisotropy. -/
def axialField (B BK : ℝ) (m : Fin 3 → ℝ) : Fin 3 → ℝ := ![0, 0, B + BK * m 2]

/-- The torque `a m × (m × e_z)` of a current of spins polarized along `e_z`. -/
def spinTorque (a : ℝ) (m : Fin 3 → ℝ) : Fin 3 → ℝ := a • (m ⨯₃ (m ⨯₃ ![0, 0, 1]))

/-- A solution of the equation of motion of a moment in an axial field with a current. -/
def IsAxialSolution (γ α B BK a : ℝ) (x : ℝ → Fin 3 → ℝ) : Prop :=
  IsMomentSolution γ α (axialField B BK) (spinTorque a) x

variable {γ α B BK a : ℝ} {x : ℝ → Fin 3 → ℝ}

theorem dotProduct_spinTorque (a : ℝ) (m : Fin 3 → ℝ) : m ⬝ᵥ spinTorque a m = 0 := by
  rw [spinTorque, dotProduct_smul, dot_self_cross, smul_zero]

/-- The right-hand side of the equation solved for the velocity, for a unit vector. -/
private theorem resolved_rhs (γ α B BK a : ℝ) {m : Fin 3 → ℝ} (hm : m ⬝ᵥ m = 1) :
    (-γ • (m ⨯₃ axialField B BK m) + spinTorque a m)
        + α • (m ⨯₃ (-γ • (m ⨯₃ axialField B BK m) + spinTorque a m))
      = ![-(m 2 * (α * γ * (B + BK * m 2) - a)) * m 0 - (γ * (B + BK * m 2) + α * a) * m 1,
          -(m 2 * (α * γ * (B + BK * m 2) - a)) * m 1 + (γ * (B + BK * m 2) + α * a) * m 0,
          (α * γ * (B + BK * m 2) - a) * (1 - m 2 ^ 2)] := by
  simp only [dotProduct, Fin.sum_univ_three] at hm
  funext i
  fin_cases i <;>
    simp only [axialField, spinTorque, cross_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Fin.reduceFinMk, cons_val]
  · linear_combination (-(α * a * m 1)) * hm
  · linear_combination (α * a * m 0) * hm
  · linear_combination (α * γ * (B + BK * m 2) - a) * hm

/-- **The equation for `m_z`**: `(1 + α²) ṁ_z = (αγ(B + B_K m_z) - a)(1 - m_z²)`. -/
theorem IsAxialSolution.hasDerivAt_z (h : IsAxialSolution γ α B BK a x) (h1 : x 0 ⬝ᵥ x 0 = 1)
    (t : ℝ) : HasDerivAt (fun t => x t 2)
      ((α * γ * (B + BK * x t 2) - a) * (1 - x t 2 ^ 2) / (1 + α ^ 2)) t := by
  obtain ⟨v, hv, hg⟩ := h t
  have hm : x t ⬝ᵥ x t = 1 :=
    (IsMomentSolution.dotProduct_self_eq h (dotProduct_spinTorque a) t 0).trans h1
  refine (hasDerivAt_pi.1 hv 2).congr_deriv ?_
  rw [eq_div_iff (by positivity), mul_comm]
  have h2 := congrFun ((gilbertAt_iff_resolved hm (dotProduct_spinTorque _ _)).1 hg) 2
  rw [resolved_rhs γ α B BK a hm] at h2
  exact h2

/-- A solution that does not start at a pole never reaches one. -/
theorem IsAxialSolution.z_mem_Ioo (h : IsAxialSolution γ α B BK a x) (h1 : x 0 ⬝ᵥ x 0 = 1)
    (h0 : x 0 2 ∈ Ioo (-1) 1) (t : ℝ) : x t 2 ∈ Ioo (-1) 1 := by
  have hz : Continuous fun t => x t 2 := (continuous_apply 2).comp (IsMomentSolution.continuous h)
  have key : ∀ s : ℝ, s ^ 2 = 1 → 1 - s * x t 2 ≠ 0 := fun s hs => by
    refine ne_zero_of_hasDerivAt_mul (s := univ) (u := fun t => 1 - s * x t 2)
      (c := fun t => -(s * (α * γ * (B + BK * x t 2) - a) * (1 + s * x t 2) / (1 + α ^ 2)))
      isOpen_univ convex_univ (by fun_prop) (fun t _ => ?_) (mem_univ 0) (mem_univ t) ?_
    · refine (((h.hasDerivAt_z h1 t).const_mul s).const_sub 1).congr_deriv ?_
      have : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp
      linear_combination (-(s * x t 2 ^ 2 * (α * γ * (B + BK * x t 2) - a))) * hs
    · intro h2
      have h3 : x 0 2 ^ 2 = 1 := by linear_combination (-(s * x 0 2) - 1) * h2 - x 0 2 ^ 2 * hs
      nlinarith [h0.1, h0.2]
  have hle : x t 2 ^ 2 ≤ 1 := by
    have hm : x t ⬝ᵥ x t = 1 :=
      (IsMomentSolution.dotProduct_self_eq h (dotProduct_spinTorque a) t 0).trans h1
    simp only [dotProduct, Fin.sum_univ_three] at hm
    nlinarith [mul_self_nonneg (x t 0), mul_self_nonneg (x t 1)]
  have h2 := key 1 (one_pow 2)
  have h3 := key (-1) (neg_one_sq)
  rw [one_mul] at h2
  rw [neg_one_mul, sub_neg_eq_add] at h3
  refine ⟨lt_of_le_of_ne (by nlinarith) ?_, lt_of_le_of_ne (by nlinarith) ?_⟩
  · intro e
    exact h3 (by rw [← e, add_neg_cancel])
  · intro e
    exact h2 (by rw [e, sub_self])

/-- The rate `u' = (αγ(B + B_K tanh u) - a)/(1 + α²)` of the Mercator coordinate of `m_z`. -/
noncomputable def axialRate (γ α B BK a u : ℝ) : ℝ :=
  (α * γ * (B + BK * Real.tanh u) - a) / (1 + α ^ 2)

/-- **The explicit solutions**: `sphereProfile u (ψ₀ + (a t + u - u₀)/α)` solves the equation of
motion if `u' = axialRate u`. -/
theorem isAxialSolution_sphereProfile (hα : α ≠ 0) {u : ℝ → ℝ}
    (hu : ∀ t, HasDerivAt u (axialRate γ α B BK a (u t)) t) (ψ₀ u₀ : ℝ) :
    IsAxialSolution γ α B BK a fun t => sphereProfile (u t) (ψ₀ + (a * t + u t - u₀) / α) := by
  intro t
  have hψ := (((((hasDerivAt_id t).const_mul a).add (hu t)).sub_const u₀).div_const α).const_add ψ₀
  refine ⟨_, hasDerivAt_sphereProfile (hu t) hψ, ?_⟩
  rw [gilbertAt_iff_resolved (sphereProfile_dotProduct_self _ _) (dotProduct_spinTorque _ _)]
  rw [resolved_rhs γ α B BK a (sphereProfile_dotProduct_self _ _)]
  set ψ := ψ₀ + (a * t + u t - u₀) / α
  have h1 : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
  have h2 := one_sub_tanh_sq (u t)
  funext i
  fin_cases i <;>
    simp only [sphereProfile, sphereProfileDu, sphereProfileDpsi, axialRate, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, Fin.reduceFinMk, cons_val]
  · field_simp
    ring
  · field_simp
    ring
  · rw [h2]
    field_simp
    ring

theorem lipschitzWith_axialRate (γ α B BK a : ℝ) :
    LipschitzWith ‖α * γ * BK / (1 + α ^ 2)‖₊ (axialRate γ α B BK a) := by
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  have h := lipschitzWith_tanh.dist_le_mul y z
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
  have e : axialRate γ α B BK a y - axialRate γ α B BK a z
      = α * γ * BK / (1 + α ^ 2) * (Real.tanh y - Real.tanh z) := by
    simp only [axialRate]
    ring
  rw [coe_nnNorm, Real.norm_eq_abs, Real.dist_eq, e, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- The Mercator coordinate has a solution from every initial value. -/
theorem exists_axialRate_solution (γ α B BK a u₀ : ℝ) :
    ∃ u : ℝ → ℝ, u 0 = u₀ ∧ ∀ t, HasDerivAt u (axialRate γ α B BK a (u t)) t :=
  exists_hasDerivAt_of_lipschitzWith (lipschitzWith_axialRate γ α B BK a) u₀

/-- Off the poles the Mercator coordinate `artanh z` obeys `u' = axialRate u`. -/
private theorem IsAxialSolution.hasDerivAt_artanh_z (h : IsAxialSolution γ α B BK a x)
    (h1 : x 0 ⬝ᵥ x 0 = 1) (hz : ∀ t, x t 2 ∈ Ioo (-1) 1) (t : ℝ) :
    HasDerivAt (fun s => artanh (x s 2)) (axialRate γ α B BK a (artanh (x t 2))) t := by
  have he : (fun s => artanh (x s 2)) =ᶠ[nhds t]
      fun s => 1 / 2 * log ((1 + x s 2) / (1 - x s 2)) :=
    Filter.Eventually.of_forall fun s => artanh_eq_half_log (Ioo_subset_Icc_self (hz s))
  have hp : 0 < 1 + x t 2 := by linarith [(hz t).1]
  have hq : 0 < 1 - x t 2 := by linarith [(hz t).2]
  have hz1 : 0 < 1 - x t 2 ^ 2 := by nlinarith [(hz t).1, (hz t).2]
  have hd := h.hasDerivAt_z h1 t
  have := (((hd.const_add 1).div (hd.const_sub 1) hq.ne').log
    (div_pos hp hq).ne').const_mul (1 / 2)
  refine (this.congr_of_eventuallyEq he).congr_deriv ?_
  simp only [Pi.div_apply, axialRate, Real.tanh_artanh (hz t)]
  have h2 : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The horizontal components `w = x + i y` obey a linear equation whose coefficient depends only
on the component along the axis. -/
private theorem IsAxialSolution.hasDerivAt_transverse (h : IsAxialSolution γ α B BK a x)
    (h1 : x 0 ⬝ᵥ x 0 = 1) (t : ℝ) :
    HasDerivAt (fun s => (⟨x s 0, x s 1⟩ : ℂ))
      ((⟨-(x t 2 * (α * γ * (B + BK * x t 2) - a)) / (1 + α ^ 2),
        (γ * (B + BK * x t 2) + α * a) / (1 + α ^ 2)⟩ : ℂ) * ⟨x t 0, x t 1⟩) t := by
  obtain ⟨v, hv, hg⟩ := h t
  have hm : x t ⬝ᵥ x t = 1 :=
    (IsMomentSolution.dotProduct_self_eq h (dotProduct_spinTorque a) t 0).trans h1
  have hr := (gilbertAt_iff_resolved hm (dotProduct_spinTorque _ _)).1 hg
  rw [resolved_rhs γ α B BK a hm] at hr
  have hr0 := congrFun hr 0
  have hr1 := congrFun hr 1
  simp only [Pi.smul_apply, smul_eq_mul, cons_val] at hr0 hr1
  have hA : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
  have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.1 hv 0)).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.1 hv 1)).mul_const
      Complex.I)
  have e : (fun s => (⟨x s 0, x s 1⟩ : ℂ))
      = fun s => (x s 0 : ℂ) + (x s 1 : ℂ) * Complex.I := by
    funext s
    apply Complex.ext <;> simp
  rw [e]
  refine hd.congr_deriv ?_
  apply Complex.ext
  · simp [Complex.mul_re]
    field_simp
    linear_combination hr0
  · simp [Complex.mul_im]
    field_simp
    linear_combination hr1

/-- **Every solution off the poles** has the explicit form. -/
theorem IsAxialSolution.exists_eq_sphereProfile (hα : α ≠ 0)
    (h : IsAxialSolution γ α B BK a x) (h1 : x 0 ⬝ᵥ x 0 = 1) (h0 : x 0 2 ∈ Ioo (-1) 1) :
    ∃ u : ℝ → ℝ, ∃ ψ₀ : ℝ, (∀ t, HasDerivAt u (axialRate γ α B BK a (u t)) t) ∧
      ∀ t, x t = sphereProfile (u t) (ψ₀ + (a * t + u t - u 0) / α) := by
  have hm : ∀ t, x t ⬝ᵥ x t = 1 := fun t =>
    (IsMomentSolution.dotProduct_self_eq h (dotProduct_spinTorque a) t 0).trans h1
  have hz := h.z_mem_Ioo h1 h0
  set u : ℝ → ℝ := fun t => artanh (x t 2) with hu
  have htu : ∀ t, x t 2 = Real.tanh (u t) := fun t => (Real.tanh_artanh (hz t)).symm
  have hud : ∀ t, HasDerivAt u (axialRate γ α B BK a (u t)) t :=
    fun t => h.hasDerivAt_artanh_z h1 hz t
  obtain ⟨ψ₀, hψ₀⟩ := eq_sphereProfile_of_unit (hm 0) (htu 0)
  refine ⟨u, ψ₀, hud, fun t => ?_⟩
  set y : ℝ → Fin 3 → ℝ := fun t => sphereProfile (u t) (ψ₀ + (a * t + u t - u 0) / α) with hy
  have hys : IsAxialSolution γ α B BK a y := isAxialSolution_sphereProfile hα hud ψ₀ (u 0)
  have hy0 : y 0 = x 0 := by
    rw [hψ₀, hy]
    simp
  -- the two horizontal components solve the same linear equation
  set w : (ℝ → Fin 3 → ℝ) → ℝ → ℂ := fun x t => ⟨x t 0, x t 1⟩ with hw
  set c : ℝ → ℂ := fun t =>
    ⟨-(x t 2 * (α * γ * (B + BK * x t 2) - a)) / (1 + α ^ 2),
      (γ * (B + BK * x t 2) + α * a) / (1 + α ^ 2)⟩ with hc
  have hwd : ∀ z : ℝ → Fin 3 → ℝ, IsAxialSolution γ α B BK a z → z 0 ⬝ᵥ z 0 = 1 →
      (∀ t, z t 2 = x t 2) → ∀ t, HasDerivAt (w z) (c t * w z t) t := by
    intro z hzs hz1 hz2 t
    have := hzs.hasDerivAt_transverse hz1 t
    rw [hz2 t] at this
    exact this
  have hy2 : ∀ t, y t 2 = x t 2 := fun t => by
    rw [htu t]
    rfl
  have hxz : Continuous fun t => x t 2 := (continuous_apply 2).comp (IsMomentSolution.continuous h)
  have hcc : Continuous c := by
    have e : c = fun t => ((-(x t 2 * (α * γ * (B + BK * x t 2) - a)) / (1 + α ^ 2) : ℝ) : ℂ)
        + (((γ * (B + BK * x t 2) + α * a) / (1 + α ^ 2) : ℝ) : ℂ) * Complex.I := by
      funext t
      apply Complex.ext <;> simp only [hc, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add]
    rw [e]
    fun_prop
  have heq : w x = w y := eq_of_hasDerivAt_linear (A := fun t => ContinuousLinearMap.mul ℝ ℂ (c t))
    ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp hcc) (hwd x h h1 fun _ => rfl)
    (hwd y hys (sphereProfile_dotProduct_self _ _) hy2) (by simp only [hw, hy0])
  have he := congrFun heq t
  funext i
  fin_cases i
  · exact congrArg Complex.re he
  · exact congrArg Complex.im he
  · exact (hy2 t).symm

/-- From every unit vector off the poles there is a solution. -/
theorem exists_isAxialSolution (hα : α ≠ 0) {m₀ : Fin 3 → ℝ} (h1 : m₀ ⬝ᵥ m₀ = 1)
    (h0 : m₀ 2 ∈ Ioo (-1) 1) : ∃ x, x 0 = m₀ ∧ IsAxialSolution γ α B BK a x := by
  obtain ⟨u, hu0, hu⟩ := exists_axialRate_solution γ α B BK a (artanh (m₀ 2))
  obtain ⟨ψ₀, hψ₀⟩ := eq_sphereProfile_of_unit h1 (Real.tanh_artanh h0).symm
  refine ⟨_, ?_, isAxialSolution_sphereProfile hα hu ψ₀ (artanh (m₀ 2))⟩
  simp only [mul_zero, hu0, zero_add, sub_self, zero_div, add_zero]
  exact hψ₀.symm

end PhysicsMath.CondensedMatter.Micromagnetism
