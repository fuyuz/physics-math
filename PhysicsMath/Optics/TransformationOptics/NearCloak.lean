module

public import PhysicsMath.Mathematics.PlaneRealParts
public import PhysicsMath.Mathematics.RadialMaps
public import PhysicsMath.Optics.TransformationOptics.Transformation

/-!
# Almost perfect cloaks for static fields in the plane

The unit disk with the conductivity `1` and in its middle a disk of radius `ρ < 1` with **any**
constant conductivity `σ > 0`. For the potential `Re(c e^{inθ})` on the boundary the current at the
boundary is `n λ_n` times it, with `λ_n = (1 - κρ^{2n})/(1 + κρ^{2n})` and `κ = (1-σ)/(1+σ)`.
Without the small disk `λ_n = 1`, and `|λ_n - 1| ≤ 2ρ²/(1-ρ²)` for `n ≥ 1`, whatever `σ` is. A map
of the disk that is the identity on the boundary and expands the small disk to radius `1/2` turns
this into a shell around a disk of radius `1/2` in which an object of any constant conductivity
changes the measurements at the boundary only by a relative amount of order `ρ²`.

## Physical assumptions
Stationary conduction in the plane: `∇·(σ∇u) = 0` as in `Transformation.lean`, with continuity of
the potential and of the normal current at the surfaces between materials. The **conductivities**
are inputs that describe the system.

Not covered: the uniqueness of these potentials for the given boundary values, boundary values
that are not trigonometric polynomials, contents whose conductivity varies in space, waves (Kohn,
Shen, Vogelius, Weinstein treat general contents). The map is smooth only away from `|x| = ρ`,
where conditions of continuity take its place.

## Main definitions
- `dtnFactor`, `diskPotential`, `ringPotential`
- `expandedMaterial`, `expandedDiskPotential`, `expandedRingPotential`

## Main results
- `conductionAt_diskPotential`, `conductionAt_ringPotential`, `diskPotential_ray_eq`,
  `flux_continuity`, `ringPotential_boundary`, `deriv_ringPotential`: the solution and the current
- `abs_dtnFactor_sub_one_le`: the bound, independent of `σ`
- `conductionAt_expandedRingPotential`, `conductionAt_expandedDiskPotential`,
  `expanded_continuity`, `expanded_flux_continuity`, `expanded_boundary`: the near cloak
- `Deformation.same_measurements`: different conductivities with the same measurements

## References
- R. V. Kohn, H. Shen, M. S. Vogelius, M. I. Weinstein, *Cloaking via change of variables in
  electric impedance tomography*, Inverse Problems **24**, 015016 (2008)
- A. Greenleaf, M. Lassas, G. Uhlmann, *On nonuniqueness for Calderón's inverse problem*, Math.
  Res. Lett. **10**, 685 (2003)
-/

@[expose] public section

open Complex Matrix Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open scoped Topology ComplexConjugate

namespace PhysicsMath.Optics.TransformationOptics

variable {ρ σ t θ : ℝ} {n : ℕ} {s : Finset ℕ} {c : ℕ → ℂ} {y : Fin 2 → ℝ}

/-! ### Potentials with constant conductivity -/

/-- The real part of a holomorphic function solves the conduction equation with a constant
conductivity. -/
private theorem conductionAt_re {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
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
  conductionAt_re (f := fun z => ∑ n ∈ s,
      c n * (2 * ringCoefficient ρ σ n / (1 + σ) : ℝ) * z ^ n) isOpen_univ
    (fun _ _ => Finset.analyticAt_fun_sum s fun _ _ => analyticAt_const.mul (analyticAt_id.pow _))
    σ (Set.mem_univ _)

/-- The potential solves the conduction equation with `σ = 1` away from the middle. -/
theorem conductionAt_ringPotential (ρ σ : ℝ) (s : Finset ℕ) (c : ℕ → ℂ) (hy : y ≠ 0) :
    ConductionAt (fun _ => 1) (ringPotential ρ σ s c) y := by
  have h := conductionAt_re (y := y) (f := fun z => ∑ n ∈ s,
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

private theorem hasDerivAt_ringPotential (ht : t ≠ 0) (θ : ℝ) :
    HasDerivAt (fun t => ringPotential ρ σ s c (planePoint t θ))
      (∑ n ∈ s, ringCoefficient ρ σ n
        * (n * t ^ (n - 1) + contrast σ * ρ ^ (2 * n) * (-(n * t ^ (n - 1)) / (t ^ n) ^ 2))
        * angularMode (c n) n θ) t := by
  simp only [ringPotential_planePoint]
  refine HasDerivAt.fun_sum fun n _ => ?_
  exact (((hasDerivAt_pow n t).add (((hasDerivAt_pow n t).inv (pow_ne_zero n ht)).const_mul
    _)).const_mul _).mul_const _

private theorem hasDerivAt_diskPotential (t θ : ℝ) :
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

/-! ### The near cloak -/

/-- The radius `1/2 + (r - ρ)/(2(1 - ρ))` of the image of the circle of radius `r ≥ ρ`. -/
noncomputable def expandProfile (ρ r : ℝ) : ℝ := 1 / 2 + (r - ρ) / (2 * (1 - ρ))

/-- The radius `ρ + 2(1 - ρ)(s - 1/2)` that is taken to the radius `s`. -/
noncomputable def shrinkProfile (ρ s : ℝ) : ℝ := ρ + 2 * (1 - ρ) * (s - 1 / 2)

/-- The material of the shell `1/2 < |w| < 1`, with `h = shrinkProfile ρ |w|`: the conductivity
`h/(2(1-ρ)|w|)` along the radius and its reciprocal across it. It does not depend on `σ`. -/
noncomputable def expandedMaterial (ρ : ℝ) (w : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  radialMatrix (shrinkProfile ρ (radius w) / (radius w * (2 * (1 - ρ))))
    (radius w * (2 * (1 - ρ)) / shrinkProfile ρ (radius w)) w

/-- The potential in the shell. -/
noncomputable def expandedRingPotential (ρ σ : ℝ) (s : Finset ℕ) (c : ℕ → ℂ)
    (w : Fin 2 → ℝ) : ℝ :=
  ringPotential ρ σ s c (radialMap (shrinkProfile ρ) w)

/-- The potential in the disk of radius `1/2`. -/
noncomputable def expandedDiskPotential (ρ σ : ℝ) (s : Finset ℕ) (c : ℕ → ℂ)
    (w : Fin 2 → ℝ) : ℝ :=
  diskPotential ρ σ s c ((2 * ρ) • w)

private theorem hasDerivAt_expandProfile (ρ r : ℝ) :
    HasDerivAt (expandProfile ρ) (1 / (2 * (1 - ρ))) r := by
  unfold expandProfile
  simpa using
    (((hasDerivAt_id' r).sub_const ρ).div_const (2 * (1 - ρ))).const_add (1 / 2)

private theorem hasDerivAt_shrinkProfile (ρ r : ℝ) :
    HasDerivAt (shrinkProfile ρ) (2 * (1 - ρ)) r := by
  exact ((((hasDerivAt_id' r).sub_const (1 / 2)).const_mul (2 * (1 - ρ))).const_add ρ).congr_deriv
    (mul_one _)

private theorem lt_shrinkProfile {r : ℝ} (hρ1 : ρ < 1) (hr : 1 / 2 < r) :
    ρ < shrinkProfile ρ r :=
  lt_add_of_pos_right ρ (mul_pos (mul_pos two_pos (sub_pos.2 hρ1)) (sub_pos.2 hr))

private theorem expandProfile_shrinkProfile (hρ1 : ρ < 1) (r : ℝ) :
    expandProfile ρ (shrinkProfile ρ r) = r := by
  have := (sub_pos.2 hρ1).ne'
  rw [expandProfile, shrinkProfile]
  field_simp
  ring

/-- The map of the shell is a change of coordinates. -/
private theorem isChangeAt_expand (hρ : 0 < ρ) (hρ1 : ρ < 1) {w : Fin 2 → ℝ}
    (hw : 1 / 2 < radius w) :
    IsChangeAt (radialMap (expandProfile ρ)) (radialMap (shrinkProfile ρ)) w := by
  have key : ∀ z : Fin 2 → ℝ, 1 / 2 < radius z →
      radialMap (expandProfile ρ) (radialMap (shrinkProfile ρ) z) = z ∧
        DifferentiableAt ℝ (radialMap (expandProfile ρ)) (radialMap (shrinkProfile ρ) z) ∧
        DifferentiableAt ℝ (radialMap (shrinkProfile ρ)) z ∧
        (jacobian (radialMap (expandProfile ρ)) (radialMap (shrinkProfile ρ) z)).det ≠ 0 := by
    intro z hz
    have hz0 : z ≠ 0 := ne_zero_of_radius_pos (by linarith)
    have hh : 0 < shrinkProfile ρ (radius z) := hρ.trans (lt_shrinkProfile hρ1 hz)
    have hx : radius (radialMap (shrinkProfile ρ) z) = shrinkProfile ρ (radius z) :=
      radius_radialMap hz0 hh.le
    have hx0 : radialMap (shrinkProfile ρ) z ≠ 0 := ne_zero_of_radius_pos (hx ▸ hh)
    have hcd : ∀ a : ℝ, ContDiffAt ℝ 1 (expandProfile ρ) a := fun a =>
      contDiffAt_const.add ((contDiffAt_id.sub contDiffAt_const).div_const _)
    refine ⟨radialMap_radialMap hz0 hh (expandProfile_shrinkProfile hρ1 _),
      (contDiffAt_radialMap hx0 (hcd _)).differentiableAt one_ne_zero,
      (contDiffAt_radialMap (m := 1) hz0 (contDiffAt_const.add (contDiffAt_const.mul
        (contDiffAt_id.sub contDiffAt_const)))).differentiableAt one_ne_zero, ?_⟩
    rw [jacobian_radialMap hx0 (hasDerivAt_expandProfile ρ _), det_radialMatrix_two hx0, hx,
      expandProfile_shrinkProfile hρ1]
    have := sub_pos.2 hρ1
    exact mul_ne_zero (one_div_ne_zero (by positivity))
      (div_ne_zero (by linarith) hh.ne')
  refine ⟨contDiffAt_radialMap (ne_zero_of_radius_pos (by linarith))
    (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))), ?_⟩
  exact ((isOpen_lt continuous_const continuous_radius).eventually_mem hw).mono key

private theorem transformMaterial_expand (hρ : 0 < ρ) (hρ1 : ρ < 1) {w : Fin 2 → ℝ}
    (hw : 1 / 2 < radius w) :
    transformMaterial (radialMap (expandProfile ρ)) (radialMap (shrinkProfile ρ)) (fun _ => 1) w
      = expandedMaterial ρ w := by
  have hr : 0 < radius w := by linarith
  have hw0 : w ≠ 0 := ne_zero_of_radius_pos hr
  have hh : 0 < shrinkProfile ρ (radius w) := hρ.trans (lt_shrinkProfile hρ1 hw)
  have hk : 0 < 2 * (1 - ρ) := mul_pos two_pos (sub_pos.2 hρ1)
  have hx : radius (radialMap (shrinkProfile ρ) w) = shrinkProfile ρ (radius w) :=
    radius_radialMap hw0 hh.le
  have hx0 : radialMap (shrinkProfile ρ) w ≠ 0 := ne_zero_of_radius_pos (hx ▸ hh)
  rw [transformMaterial_one, jacobian_radialMap hx0 (hasDerivAt_expandProfile ρ _), hx,
    expandProfile_shrinkProfile hρ1, radialMatrix_radialMap hw0 hh, det_radialMatrix_two hw0,
    transpose_radialMatrix, radialMatrix_mul hw0, expandedMaterial, radialMatrix, radialMatrix,
    smul_add, smul_smul, smul_smul]
  generalize shrinkProfile ρ (radius w) = h at hh ⊢
  generalize 2 * (1 - ρ) = k at hk ⊢
  congr 2
  · field_simp
  · field_simp

/-- The potential solves the conduction equation in the shell. -/
theorem conductionAt_expandedRingPotential (hρ : 0 < ρ) (hρ1 : ρ < 1) (σ : ℝ) (s : Finset ℕ)
    (c : ℕ → ℂ) {w : Fin 2 → ℝ} (hw : 1 / 2 < radius w) :
    ConductionAt (expandedMaterial ρ) (expandedRingPotential ρ σ s c) w := by
  have hh : 0 < shrinkProfile ρ (radius w) := hρ.trans (lt_shrinkProfile hρ1 hw)
  have hw0 : w ≠ 0 := ne_zero_of_radius_pos (by linarith)
  have hx0 : radialMap (shrinkProfile ρ) w ≠ 0 :=
    ne_zero_of_radius_pos ((radius_radialMap hw0 hh.le).symm ▸ hh)
  have h := (conductionAt_ringPotential ρ σ s c hx0).transform_two
    (isChangeAt_expand hρ hρ1 hw)
  have he : expandedMaterial ρ =ᶠ[𝓝 w]
      transformMaterial (radialMap (expandProfile ρ)) (radialMap (shrinkProfile ρ))
        fun _ => 1 := by
    filter_upwards [(isOpen_lt continuous_const continuous_radius).eventually_mem hw] with z hz
    exact (transformMaterial_expand hρ hρ1 hz).symm
  have hf : conductionFlux (expandedMaterial ρ) (expandedRingPotential ρ σ s c)
      =ᶠ[𝓝 w] conductionFlux (transformMaterial (radialMap (expandProfile ρ))
        (radialMap (shrinkProfile ρ)) fun _ => 1) (expandedRingPotential ρ σ s c) := by
    filter_upwards [he] with z hz
    rw [conductionFlux, conductionFlux, hz]
  refine ⟨h.differentiable_u, h.differentiable_flux.congr_of_eventuallyEq hf, ?_⟩
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h.div_flux
  have hi := hf.fun_comp (· i)
  simp only [Function.comp_def] at hi
  rw [partialDeriv, partialDeriv, hi.fderiv_eq]
  rfl

/-- The potential solves the conduction equation in the disk of radius `1/2`, where the
conductivity is still the constant `σ`. -/
theorem conductionAt_expandedDiskPotential (ρ σ : ℝ) (s : Finset ℕ) (c : ℕ → ℂ)
    (w : Fin 2 → ℝ) : ConductionAt (fun _ => σ • 1) (expandedDiskPotential ρ σ s c) w := by
  have e : expandedDiskPotential ρ σ s c = fun y => (∑ n ∈ s,
      c n * (2 * ringCoefficient ρ σ n / (1 + σ) : ℝ)
        * (((2 * ρ : ℝ) : ℂ) * planeCoord y) ^ n).re := by
    funext y
    rw [expandedDiskPotential, diskPotential, map_smul, real_smul]
  rw [e]
  exact conductionAt_re (f := fun z => ∑ n ∈ s,
      c n * (2 * ringCoefficient ρ σ n / (1 + σ) : ℝ) * (((2 * ρ : ℝ) : ℂ) * z) ^ n)
    isOpen_univ (fun _ _ => Finset.analyticAt_fun_sum s fun _ _ =>
      analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).pow _)) σ (Set.mem_univ _)

private theorem expandedRing_ray (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    expandedRingPotential ρ σ s c (planePoint r θ)
      = ringPotential ρ σ s c (planePoint (shrinkProfile ρ r) θ) := by
  have hrad : radius (planePoint r θ) = r := by
    have : radiusSq (planePoint r θ) = r ^ 2 := by
      simp only [radiusSq, planePoint, Fin.sum_univ_two, cons_val_zero, cons_val_one,
        cons_val_fin_one]
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [radius, this, Real.sqrt_sq hr.le]
  have e : radialMap (shrinkProfile ρ) (planePoint r θ) = planePoint (shrinkProfile ρ r) θ := by
    rw [radialMap, hrad]
    funext i
    fin_cases i <;> simp [planePoint] <;> field_simp
  rw [expandedRingPotential, e]

private theorem expandedDisk_ray (r θ : ℝ) :
    expandedDiskPotential ρ σ s c (planePoint r θ)
      = diskPotential ρ σ s c (planePoint (2 * ρ * r) θ) := by
  have e : (2 * ρ) • planePoint r θ = planePoint (2 * ρ * r) θ := by
    funext i
    fin_cases i <;> simp [planePoint] <;> ring
  rw [expandedDiskPotential, e]

private theorem shrinkProfile_half (ρ : ℝ) : shrinkProfile ρ (1 / 2) = ρ := by
  simp [shrinkProfile]

private theorem shrinkProfile_one (ρ : ℝ) : shrinkProfile ρ 1 = 1 := by
  rw [shrinkProfile]
  ring

/-- The potential is continuous at `|w| = 1/2`. -/
theorem expanded_continuity (hρ : 0 < ρ) (hσ : 0 < σ) (θ : ℝ) :
    expandedDiskPotential ρ σ s c (planePoint (1 / 2) θ)
      = expandedRingPotential ρ σ s c (planePoint (1 / 2) θ) := by
  have e : 2 * ρ * (1 / 2) = ρ := by ring
  rw [expandedDisk_ray, expandedRing_ray θ one_half_pos, shrinkProfile_half, e]
  exact diskPotential_ray_eq hρ hσ θ

private theorem deriv_expandedRing (θ : ℝ) {r : ℝ} (hr : 0 < r)
    (hh : 0 < shrinkProfile ρ r) :
    deriv (fun r => expandedRingPotential ρ σ s c (planePoint r θ)) r
      = deriv (fun t => ringPotential ρ σ s c (planePoint t θ)) (shrinkProfile ρ r)
        * (2 * (1 - ρ)) := by
  have he : (fun r => expandedRingPotential ρ σ s c (planePoint r θ))
      =ᶠ[𝓝 r] fun r => ringPotential ρ σ s c (planePoint (shrinkProfile ρ r) θ) := by
    filter_upwards [eventually_gt_nhds hr,
      (hasDerivAt_shrinkProfile ρ r).continuousAt.eventually_const_lt hh] with x hx _
    exact expandedRing_ray θ hx
  rw [he.deriv_eq]
  have h := (hasDerivAt_ringPotential (ρ := ρ) (σ := σ) (s := s) (c := c) hh.ne' θ)
  rw [h.deriv]
  exact (h.comp r (hasDerivAt_shrinkProfile ρ r)).deriv

/-- The normal current is continuous at `|w| = 1/2`: the radial conductivity of the shell times
`∂_r u` equals `σ ∂_r u` of the disk. -/
theorem expanded_flux_continuity (hρ : 0 < ρ) (hρ1 : ρ < 1) (hσ : 0 < σ) (θ : ℝ) :
    shrinkProfile ρ (1 / 2) / (1 / 2 * (2 * (1 - ρ)))
        * deriv (fun r => expandedRingPotential ρ σ s c (planePoint r θ)) (1 / 2)
      = σ * deriv (fun r => expandedDiskPotential ρ σ s c (planePoint r θ)) (1 / 2) := by
  have e : 2 * ρ * (1 / 2) = ρ := by ring
  have hd : deriv (fun r => expandedDiskPotential ρ σ s c (planePoint r θ)) (1 / 2)
      = deriv (fun t => diskPotential ρ σ s c (planePoint t θ)) ρ * (2 * ρ) := by
    have h := (hasDerivAt_diskPotential (ρ := ρ) (σ := σ) (s := s) (c := c) (2 * ρ * (1 / 2)) θ)
    have h1 : HasDerivAt (fun r : ℝ => 2 * ρ * r) (2 * ρ) (1 / 2) := by
      simpa using (hasDerivAt_id' (1 / 2 : ℝ)).const_mul (2 * ρ)
    rw [e] at h
    simp only [expandedDisk_ray]
    rw [h.deriv]
    rw [← e] at h
    have h2 := h.comp (1 / 2) h1
    rw [e] at h2
    exact h2.deriv
  rw [hd, deriv_expandedRing θ one_half_pos ((shrinkProfile_half ρ).symm ▸ hρ),
    shrinkProfile_half, ← flux_continuity hρ hσ]
  have := (sub_pos.2 hρ1).ne'
  field_simp

/-- **The same measurements at the boundary**: on `|w| = 1` the potential and the normal current of
the near cloak are those of the small disk, `ringPotential_boundary` and
`deriv_ringPotential`. -/
theorem expanded_boundary (hρ1 : ρ < 1) (θ : ℝ) :
    expandedRingPotential ρ σ s c (planePoint 1 θ) = ringPotential ρ σ s c (planePoint 1 θ) ∧
      shrinkProfile ρ 1 / (1 * (2 * (1 - ρ)))
          * deriv (fun r => expandedRingPotential ρ σ s c (planePoint r θ)) 1
        = deriv (fun t => ringPotential ρ σ s c (planePoint t θ)) 1 := by
  have h1 : 0 < shrinkProfile ρ 1 := (shrinkProfile_one ρ).symm ▸ one_pos
  constructor
  · rw [expandedRing_ray θ one_pos, shrinkProfile_one]
  · rw [deriv_expandedRing θ one_pos h1, shrinkProfile_one]
    have := (sub_pos.2 hρ1).ne'
    field_simp

/-! ### Different conductivities with the same measurements -/

/-- **A deformation that is the identity near the boundary** changes neither the potential nor the
current there, although it changes the conductivity inside. With `ConductionAt.transform_two` or
`transform_three` the transformed potential solves the transformed equation. -/
theorem Deformation.same_measurements {m : ℕ} {Ω Ω' U : Set (Fin m → ℝ)}
    (d : Deformation Ω Ω') (hU : IsOpen U) (hΩ : U ⊆ Ω) (hid : ∀ x ∈ U, d.toFun x = x)
    (κ : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) (u : (Fin m → ℝ) → ℝ) {y : Fin m → ℝ}
    (hy : y ∈ U) :
    u (d.invFun y) = u y ∧
      transformMaterial d.toFun d.invFun κ y = κ y ∧
      conductionFlux (transformMaterial d.toFun d.invFun κ) (fun w => u (d.invFun w)) y
        = conductionFlux κ u y := by
  have hinv : ∀ x ∈ U, d.invFun x = x := fun x hx => by
    conv_lhs => rw [← hid x hx]
    exact d.left_inv x (hΩ hx)
  have hn : ∀ᶠ z in 𝓝 y, z ∈ U := hU.mem_nhds hy
  have eF : d.toFun =ᶠ[𝓝 y] fun z => z := hn.mono hid
  have eG : d.invFun =ᶠ[𝓝 y] fun z => z := hn.mono hinv
  have hJ : jacobian d.toFun (d.invFun y) = 1 := by
    rw [hinv y hy, Filter.EventuallyEq.jacobian_eq eF, jacobian_id]
  have hM : transformMaterial d.toFun d.invFun κ y = κ y := by
    rw [transformMaterial, hJ, det_one, inv_one, one_smul, transpose_one, Matrix.one_mul,
      Matrix.mul_one, hinv y hy]
  refine ⟨by rw [hinv y hy], hM, ?_⟩
  have eu : (fun w => u (d.invFun w)) =ᶠ[𝓝 y] u := eG.mono fun z hz => by simp only [hz]
  rw [conductionFlux, conductionFlux, hM]
  congr 1
  funext i
  rw [partialDeriv, partialDeriv, eu.fderiv_eq]

end PhysicsMath.Optics.TransformationOptics
