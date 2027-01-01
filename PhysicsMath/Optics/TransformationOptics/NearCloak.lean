module

public import PhysicsMath.Mathematics.PlaneRealParts
public import PhysicsMath.Optics.TransformationOptics.Conduction

/-!
# Almost perfect cloaks for static fields in the plane

The unit disk with the conductivity `1` and in its middle a disk of radius `ρ < 1` with **any**
constant conductivity `σ > 0`. For the potential `Re(c e^{inθ})` on the boundary the current at the
boundary is `n λ_n` times it, with `λ_n = (1 - κρ^{2n})/(1 + κρ^{2n})` and `κ = (1-σ)/(1+σ)`.
Without the small disk `λ_n = 1`, and `|λ_n - 1| ≤ 2ρ²/(1-ρ²)` for `n ≥ 1`, whatever `σ` is.
`ExpandedCloak.lean` turns this into a shell around a large region.

## Physical assumptions
Stationary conduction in the plane: `∇·(σ∇u) = 0` as in `Transformation.lean`, with continuity of
the potential and of the normal current at the surfaces between materials. The **conductivities**
are inputs that describe the system.

Not covered: the uniqueness of these potentials for the given boundary values, boundary values
that are not trigonometric polynomials, contents whose conductivity varies in space, waves (Kohn,
Shen, Vogelius, Weinstein treat general contents).

## Main definitions
- `dtnFactor`, `diskPotential`, `ringPotential`

## Main results
- `conductionAt_diskPotential`, `conductionAt_ringPotential`, `diskPotential_ray_eq`,
  `flux_continuity`, `ringPotential_boundary`, `deriv_ringPotential`: the solution and the current
- `abs_dtnFactor_sub_one_le`: the bound, independent of `σ`

## References
- R. V. Kohn, H. Shen, M. S. Vogelius, M. I. Weinstein, *Cloaking via change of variables in
  electric impedance tomography*, Inverse Problems **24**, 015016 (2008)
-/

@[expose] public section

open Complex Matrix Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open scoped Topology ComplexConjugate

namespace PhysicsMath.Optics.TransformationOptics

variable {ρ σ t θ : ℝ} {n : ℕ} {s : Finset ℕ} {c : ℕ → ℂ} {y : Fin 2 → ℝ}

/-! ### Potentials with constant conductivity -/

/-- The real part of a holomorphic function solves the conduction equation with a constant
conductivity. -/
theorem conductionAt_re_holomorphic {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (σ : ℝ) (hy : planeCoord y ∈ U) :
    ConductionAt (fun _ => σ • 1) (fun y => (f (planeCoord y)).re) y := by
  have hn : ∀ᶠ z in 𝓝 y, planeCoord z ∈ U :=
    planeCoord.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hy)
  have d1 : ∀ z, planeCoord z ∈ U → HasDerivAt f (deriv f (planeCoord z)) (planeCoord z) :=
    fun z hz => (hf _ hz).differentiableAt.hasDerivAt
  have d2 : HasDerivAt (deriv f) (deriv (deriv f) (planeCoord y)) (planeCoord y) :=
    (hf.deriv _ hy).differentiableAt.hasDerivAt
  have hflux : conductionFlux (fun _ => σ • 1) (fun y => (f (planeCoord y)).re)
      =ᶠ[𝓝 y] fun z => ![σ * (deriv f (planeCoord z)).re, σ * (I * deriv f (planeCoord z)).re] := by
    filter_upwards [hn] with z hz
    have h := partialDeriv_re_planeCoord (d1 z hz)
    funext i
    rw [conductionFlux, matVec_smul, matVec_one]
    fin_cases i <;> simp [h.2.1, h.2.2]
  have p0 := partialDeriv_re_planeCoord (f := fun w => (σ : ℂ) * deriv f w) (d2.const_mul (σ : ℂ))
  have p1 := partialDeriv_re_planeCoord (f := fun w => (σ : ℂ) * (I * deriv f w))
    ((d2.const_mul I).const_mul (σ : ℂ))
  simp only [re_ofReal_mul] at p0 p1
  have hg : DifferentiableAt ℝ (fun z => ![σ * (deriv f (planeCoord z)).re,
      σ * (I * deriv f (planeCoord z)).re]) y := by
    refine differentiableAt_pi.2 fun i => ?_
    fin_cases i
    exacts [p0.1, p1.1]
  refine ⟨hn.mono fun z hz => (partialDeriv_re_planeCoord (d1 z hz)).1,
    hg.congr_of_eventuallyEq hflux, ?_⟩
  have e : fieldDiv (conductionFlux (fun _ => σ • 1) fun y => (f (planeCoord y)).re) y
      = partialDeriv 0 (fun z => σ * (deriv f (planeCoord z)).re) y
        + partialDeriv 1 (fun z => σ * (I * deriv f (planeCoord z)).re) y := by
    rw [fieldDiv, Fin.sum_univ_two]
    have h0 := hflux.fun_comp (· 0)
    have h1 := hflux.fun_comp (· 1)
    simp only [Function.comp_def, cons_val_zero, cons_val_one, cons_val_fin_one] at h0 h1
    rw [partialDeriv, partialDeriv, h0.fderiv_eq, h1.fderiv_eq]
    rfl
  rw [e, p0.2.1, p1.2.2]
  simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, mul_im]
  simp

/-- The ratio `κ = (1 - σ)/(1 + σ)` of the conductivities. -/
noncomputable def contrast (σ : ℝ) : ℝ := (1 - σ) / (1 + σ)

/-- The coefficient `β = 1/(1 + κρ^{2n})` of `rⁿ` in the ring. -/
noncomputable def ringCoefficient (ρ σ : ℝ) (n : ℕ) : ℝ := (1 + contrast σ * ρ ^ (2 * n))⁻¹

/-- The factor `λ_n = (1 - κρ^{2n})/(1 + κρ^{2n})` of the current at the boundary. -/
noncomputable def dtnFactor (ρ σ : ℝ) (n : ℕ) : ℝ :=
  (1 - contrast σ * ρ ^ (2 * n)) / (1 + contrast σ * ρ ^ (2 * n))

/-- The potential in the small disk, `Σ Re(c_n α_n zⁿ)` with `α_n = 2β_n/(1 + σ)`. -/
noncomputable def diskPotential (ρ σ : ℝ) (s : Finset ℕ) (c : ℕ → ℂ) (y : Fin 2 → ℝ) : ℝ :=
  (∑ n ∈ s, c n * (2 * ringCoefficient ρ σ n / (1 + σ) : ℝ) * planeCoord y ^ n).re

/-- The potential in the ring, `Σ Re(β_n c_n zⁿ + γ_n c̄_n z⁻ⁿ)` with `γ_n = κβ_nρ^{2n}`. -/
noncomputable def ringPotential (ρ σ : ℝ) (s : Finset ℕ) (c : ℕ → ℂ) (y : Fin 2 → ℝ) : ℝ :=
  (∑ n ∈ s, (c n * (ringCoefficient ρ σ n : ℝ) * planeCoord y ^ n
    + conj (c n) * (contrast σ * ringCoefficient ρ σ n * ρ ^ (2 * n) : ℝ)
      * (planeCoord y ^ n)⁻¹)).re

/-- The potential solves the conduction equation in the small disk. -/
theorem conductionAt_diskPotential (ρ σ : ℝ) (s : Finset ℕ) (c : ℕ → ℂ) (y : Fin 2 → ℝ) :
    ConductionAt (fun _ => σ • 1) (diskPotential ρ σ s c) y :=
  conductionAt_re_holomorphic (f := fun z => ∑ n ∈ s,
      c n * (2 * ringCoefficient ρ σ n / (1 + σ) : ℝ) * z ^ n) isOpen_univ
    (fun _ _ => Finset.analyticAt_fun_sum s fun _ _ => analyticAt_const.mul (analyticAt_id.pow _))
    σ (Set.mem_univ _)

/-- The potential solves the conduction equation with `σ = 1` away from the middle. -/
theorem conductionAt_ringPotential (ρ σ : ℝ) (s : Finset ℕ) (c : ℕ → ℂ) (hy : y ≠ 0) :
    ConductionAt (fun _ => 1) (ringPotential ρ σ s c) y := by
  have h := conductionAt_re_holomorphic (y := y) (f := fun z => ∑ n ∈ s,
      (c n * (ringCoefficient ρ σ n : ℝ) * z ^ n
        + conj (c n) * (contrast σ * ringCoefficient ρ σ n * ρ ^ (2 * n) : ℝ) * (z ^ n)⁻¹))
    (U := {0}ᶜ) isOpen_compl_singleton
    (fun z hz => Finset.analyticAt_fun_sum s fun _ _ =>
      (analyticAt_const.mul (analyticAt_id.pow _)).add
        (analyticAt_const.mul ((analyticAt_id.pow _).inv (pow_ne_zero _ hz)))) 1 (by
      intro h0
      refine hy (funext fun i => ?_)
      rw [Set.mem_singleton_iff, planeCoord_apply] at h0
      have hr := congrArg re h0
      have hi := congrArg im h0
      simp at hr hi
      fin_cases i
      exacts [hr, hi])
  rwa [one_smul] at h

/-! ### Along a ray -/

/-- The point at the distance `t` from the middle in the direction `θ`. -/
noncomputable def planePoint (t θ : ℝ) : Fin 2 → ℝ := ![t * Real.cos θ, t * Real.sin θ]

/-- The boundary value `Re(c e^{inθ})` of one mode. -/
noncomputable def angularMode (c : ℂ) (n : ℕ) (θ : ℝ) : ℝ := (c * exp (I * (n * θ : ℝ))).re

private theorem planeCoord_planePoint_pow (t θ : ℝ) (n : ℕ) :
    planeCoord (planePoint t θ) ^ n = (t ^ n : ℝ) * exp (I * (n * θ : ℝ)) := by
  have h : planeCoord (planePoint t θ) = t * exp (I * θ) := by
    rw [planeCoord_apply, mul_comm I (θ : ℂ), exp_mul_I]
    simp [planePoint]
    ring
  rw [h, mul_pow, ← exp_natCast_mul, ofReal_pow]
  push_cast
  ring_nf

theorem diskPotential_planePoint (t θ : ℝ) :
    diskPotential ρ σ s c (planePoint t θ)
      = ∑ n ∈ s, 2 * ringCoefficient ρ σ n / (1 + σ) * t ^ n * angularMode (c n) n θ := by
  rw [diskPotential, re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [planeCoord_planePoint_pow, angularMode,
    show ∀ a b x e : ℂ, a * b * (x * e) = b * x * (a * e) by intros; ring, ← ofReal_mul,
    re_ofReal_mul]

theorem ringPotential_planePoint (t θ : ℝ) :
    ringPotential ρ σ s c (planePoint t θ)
      = ∑ n ∈ s, ringCoefficient ρ σ n
          * (t ^ n + contrast σ * ρ ^ (2 * n) * (t ^ n)⁻¹) * angularMode (c n) n θ := by
  rw [ringPotential, re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hconj : conj (c n) * (exp (I * (n * θ : ℝ)))⁻¹ = conj (c n * exp (I * (n * θ : ℝ))) := by
    rw [map_mul, ← exp_neg, ← exp_conj, map_mul, conj_I, conj_ofReal, neg_mul]
  have e1 : c n * (ringCoefficient ρ σ n : ℝ) * planeCoord (planePoint t θ) ^ n
      = ((ringCoefficient ρ σ n * t ^ n : ℝ) : ℂ) * (c n * exp (I * (n * θ : ℝ))) := by
    rw [planeCoord_planePoint_pow]
    push_cast
    ring
  have e2 : conj (c n) * (contrast σ * ringCoefficient ρ σ n * ρ ^ (2 * n) : ℝ)
        * (planeCoord (planePoint t θ) ^ n)⁻¹
      = ((contrast σ * ringCoefficient ρ σ n * ρ ^ (2 * n) * (t ^ n)⁻¹ : ℝ) : ℂ)
        * conj (c n * exp (I * (n * θ : ℝ))) := by
    rw [planeCoord_planePoint_pow, mul_inv, ← hconj, ofReal_mul _ (t ^ n)⁻¹, ofReal_inv]
    ring
  rw [e1, e2, add_re, re_ofReal_mul, re_ofReal_mul, conj_re, angularMode]
  ring

/-! ### The conditions at the two circles -/

private theorem one_add_contrast_pos (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hσ : 0 < σ) (n : ℕ) :
    0 < 1 + contrast σ * ρ ^ (2 * n) := by
  have h1 : 0 ≤ ρ ^ (2 * n) := pow_nonneg hρ _
  have h2 : ρ ^ (2 * n) ≤ 1 := pow_le_one₀ hρ hρ1
  have h3 : -1 < contrast σ := by
    rw [contrast, lt_div_iff₀ (by linarith)]
    linarith
  have h4 : 0 < 1 + contrast σ := by linarith
  rcases le_or_gt 0 (contrast σ) with h | h
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg h h1)
  · have := mul_le_mul_of_nonpos_left h2 h.le
    linarith

/-- The potential is continuous at the small circle. -/
theorem diskPotential_ray_eq (hρ : 0 < ρ) (hσ : 0 < σ) (θ : ℝ) :
    diskPotential ρ σ s c (planePoint ρ θ) = ringPotential ρ σ s c (planePoint ρ θ) := by
  rw [diskPotential_planePoint, ringPotential_planePoint]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hp : ρ ^ n ≠ 0 := pow_ne_zero _ hρ.ne'
  have hs : (1 : ℝ) + σ ≠ 0 := by linarith
  have e : ρ ^ (2 * n) * (ρ ^ n)⁻¹ = ρ ^ n := by
    rw [two_mul, pow_add, mul_inv_cancel_right₀ hp]
  have k : 1 + contrast σ = 2 / (1 + σ) := by
    rw [contrast]
    field_simp
    ring
  rw [mul_assoc (contrast σ), e]
  linear_combination (-(ringCoefficient ρ σ n * ρ ^ n * angularMode (c n) n θ)) * k

theorem hasDerivAt_ringPotential (ht : t ≠ 0) (θ : ℝ) :
    HasDerivAt (fun t => ringPotential ρ σ s c (planePoint t θ))
      (∑ n ∈ s, ringCoefficient ρ σ n
        * (n * t ^ (n - 1) + contrast σ * ρ ^ (2 * n) * (-(n * t ^ (n - 1)) / (t ^ n) ^ 2))
        * angularMode (c n) n θ) t := by
  simp only [ringPotential_planePoint]
  refine HasDerivAt.fun_sum fun n _ => ?_
  exact (((hasDerivAt_pow n t).add (((hasDerivAt_pow n t).inv (pow_ne_zero n ht)).const_mul
    _)).const_mul _).mul_const _

theorem hasDerivAt_diskPotential (t θ : ℝ) :
    HasDerivAt (fun t => diskPotential ρ σ s c (planePoint t θ))
      (∑ n ∈ s, 2 * ringCoefficient ρ σ n / (1 + σ) * (n * t ^ (n - 1))
        * angularMode (c n) n θ) t := by
  simp only [diskPotential_planePoint]
  exact HasDerivAt.fun_sum fun n _ => ((hasDerivAt_pow n t).const_mul _).mul_const _

/-- The normal current is continuous at the small circle: `σ ∂_r u` inside equals `∂_r u`
outside. -/
theorem flux_continuity (hρ : 0 < ρ) (hσ : 0 < σ) (θ : ℝ) :
    σ * deriv (fun t => diskPotential ρ σ s c (planePoint t θ)) ρ
      = deriv (fun t => ringPotential ρ σ s c (planePoint t θ)) ρ := by
  rw [(hasDerivAt_diskPotential ρ θ).deriv, (hasDerivAt_ringPotential hρ.ne' θ).deriv,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hp : ρ ^ n ≠ 0 := pow_ne_zero _ hρ.ne'
  have hs : (1 : ℝ) + σ ≠ 0 := by linarith
  have e : ρ ^ (2 * n) * (-(n * ρ ^ (n - 1)) / (ρ ^ n) ^ 2) = -(n * ρ ^ (n - 1)) := by
    rw [mul_comm 2, pow_mul, mul_div_cancel₀ _ (pow_ne_zero 2 hp)]
  have k : 1 - contrast σ = 2 * σ / (1 + σ) := by
    rw [contrast]
    field_simp
    ring
  rw [mul_assoc (contrast σ), e]
  linear_combination
    (-(ringCoefficient ρ σ n * (n * ρ ^ (n - 1)) * angularMode (c n) n θ)) * k

/-- **The potential on the boundary** is `Σ Re(c_n e^{inθ})`. -/
theorem ringPotential_boundary (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hσ : 0 < σ) (θ : ℝ) :
    ringPotential ρ σ s c (planePoint 1 θ) = ∑ n ∈ s, angularMode (c n) n θ := by
  rw [ringPotential_planePoint]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [one_pow, inv_one, mul_one, ringCoefficient,
    inv_mul_cancel₀ (one_add_contrast_pos hρ hρ1 hσ n).ne', one_mul]

/-- **The current at the boundary** is `Σ n λ_n Re(c_n e^{inθ})`. Without the small disk it is
`Σ n Re(c_n e^{inθ})`. -/
theorem deriv_ringPotential (θ : ℝ) :
    deriv (fun t => ringPotential ρ σ s c (planePoint t θ)) 1
      = ∑ n ∈ s, n * dtnFactor ρ σ n * angularMode (c n) n θ := by
  rw [(hasDerivAt_ringPotential one_ne_zero θ).deriv]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [dtnFactor, ringCoefficient]
  simp only [one_pow, mul_one, div_one]
  ring

/-- **Whatever the conductivity of the small disk**, every coefficient of the current changes by a
relative amount at most `2ρ²/(1-ρ²)`. -/
theorem abs_dtnFactor_sub_one_le (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hσ : 0 < σ) (hn : 1 ≤ n) :
    |dtnFactor ρ σ n - 1| ≤ 2 * ρ ^ 2 / (1 - ρ ^ 2) := by
  have hden := one_add_contrast_pos hρ hρ1.le hσ n
  have hk : |contrast σ| ≤ 1 := by
    rw [contrast, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + σ), div_le_one (by linarith)]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hx0 : 0 ≤ ρ ^ (2 * n) := pow_nonneg hρ _
  have hx : ρ ^ (2 * n) ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ hρ1.le (by omega)
  have h2 : 0 < 1 - ρ ^ 2 := sub_pos.2 (pow_lt_one₀ hρ hρ1 two_ne_zero)
  have hkx : |contrast σ * ρ ^ (2 * n)| ≤ ρ ^ (2 * n) := by
    rw [abs_mul, abs_of_nonneg hx0]
    exact mul_le_of_le_one_left hx0 hk
  have e : dtnFactor ρ σ n - 1
      = -2 * (contrast σ * ρ ^ (2 * n)) / (1 + contrast σ * ρ ^ (2 * n)) := by
    rw [dtnFactor, div_sub_one hden.ne']
    ring
  rw [e, abs_div, abs_mul, abs_of_pos hden, abs_neg, abs_two]
  refine div_le_div₀ (mul_nonneg two_pos.le (sq_nonneg ρ))
    (mul_le_mul_of_nonneg_left (hkx.trans hx) two_pos.le) h2 ?_
  linarith [neg_le_of_abs_le hkx]

end PhysicsMath.Optics.TransformationOptics
