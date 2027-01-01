module

public import PhysicsMath.Mathematics.RadialMaps
public import PhysicsMath.Optics.TransformationOptics.NearCloak

/-!
# A shell that almost hides what is inside, for static fields in the plane

A map of the unit disk that is the identity on the boundary and expands the disk of radius `ρ` to
the disk of radius `1/2` turns the small disk of `NearCloak.lean` into a shell around a disk of
radius `1/2`. The material of the shell depends only on `ρ`. The conductivity in the middle is
still the arbitrary constant `σ` (a dilation of the plane does not change a conductivity), and the
measurements at the boundary are those of the small disk: they differ from those of the homogeneous
disk only by a relative amount of order `ρ²` (`abs_dtnFactor_sub_one_le`).

## Physical assumptions
Those of `NearCloak.lean`; the conductivity of the shell is the one given by the map, an input. The
map is smooth only away from `|x| = ρ`: the equation holds in the shell and in the disk, and on the
circle `|w| = 1/2` the potential and the normal current are continuous.

Not covered: uniqueness of the potential, contents whose conductivity varies in space, waves.

## Main definitions
- `expandedMaterial`, `expandedDiskPotential`, `expandedRingPotential`

## Main results
- `conductionAt_expandedRingPotential`, `conductionAt_expandedDiskPotential`
- `expanded_continuity`, `expanded_flux_continuity`, `expanded_boundary`

## References
- R. V. Kohn, H. Shen, M. S. Vogelius, M. I. Weinstein, *Cloaking via change of variables in
  electric impedance tomography*, Inverse Problems **24**, 015016 (2008)
-/

@[expose] public section

open Complex Matrix Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open scoped Topology

namespace PhysicsMath.Optics.TransformationOptics

variable {ρ σ θ : ℝ} {s : Finset ℕ} {c : ℕ → ℂ}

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
  exact conductionAt_re_holomorphic (f := fun z => ∑ n ∈ s,
      c n * (2 * ringCoefficient ρ σ n / (1 + σ) : ℝ) * (((2 * ρ : ℝ) : ℂ) * z) ^ n)
    isOpen_univ (fun _ _ => Finset.analyticAt_fun_sum s fun _ _ =>
      analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).pow _)) σ (Set.mem_univ _)

private theorem expandedRing_ray (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    expandedRingPotential ρ σ s c (circlePoint r θ)
      = ringPotential ρ σ s c (circlePoint (shrinkProfile ρ r) θ) := by
  have hrad : radius (circlePoint r θ) = r := by
    have : radiusSq (circlePoint r θ) = r ^ 2 := by
      simp only [radiusSq, circlePoint, Fin.sum_univ_two, cons_val_zero, cons_val_one,
        cons_val_fin_one]
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [radius, this, Real.sqrt_sq hr.le]
  have e : radialMap (shrinkProfile ρ) (circlePoint r θ) = circlePoint (shrinkProfile ρ r) θ := by
    rw [radialMap, hrad]
    funext i
    fin_cases i <;> simp [circlePoint] <;> field_simp
  rw [expandedRingPotential, e]

private theorem expandedDisk_ray (r θ : ℝ) :
    expandedDiskPotential ρ σ s c (circlePoint r θ)
      = diskPotential ρ σ s c (circlePoint (2 * ρ * r) θ) := by
  have e : (2 * ρ) • circlePoint r θ = circlePoint (2 * ρ * r) θ := by
    funext i
    fin_cases i <;> simp [circlePoint] <;> ring
  rw [expandedDiskPotential, e]

private theorem shrinkProfile_half (ρ : ℝ) : shrinkProfile ρ (1 / 2) = ρ := by
  simp [shrinkProfile]

private theorem shrinkProfile_one (ρ : ℝ) : shrinkProfile ρ 1 = 1 := by
  rw [shrinkProfile]
  ring

/-- The potential is continuous at `|w| = 1/2`. -/
theorem expanded_continuity (hρ : 0 < ρ) (hσ : 0 < σ) (θ : ℝ) :
    expandedDiskPotential ρ σ s c (circlePoint (1 / 2) θ)
      = expandedRingPotential ρ σ s c (circlePoint (1 / 2) θ) := by
  have e : 2 * ρ * (1 / 2) = ρ := by ring
  rw [expandedDisk_ray, expandedRing_ray θ one_half_pos, shrinkProfile_half, e]
  exact diskPotential_ray_eq hρ hσ θ

private theorem deriv_expandedRing (θ : ℝ) {r : ℝ} (hr : 0 < r)
    (hh : 0 < shrinkProfile ρ r) :
    deriv (fun r => expandedRingPotential ρ σ s c (circlePoint r θ)) r
      = deriv (fun t => ringPotential ρ σ s c (circlePoint t θ)) (shrinkProfile ρ r)
        * (2 * (1 - ρ)) := by
  have he : (fun r => expandedRingPotential ρ σ s c (circlePoint r θ))
      =ᶠ[𝓝 r] fun r => ringPotential ρ σ s c (circlePoint (shrinkProfile ρ r) θ) := by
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
        * deriv (fun r => expandedRingPotential ρ σ s c (circlePoint r θ)) (1 / 2)
      = σ * deriv (fun r => expandedDiskPotential ρ σ s c (circlePoint r θ)) (1 / 2) := by
  have e : 2 * ρ * (1 / 2) = ρ := by ring
  have hd : deriv (fun r => expandedDiskPotential ρ σ s c (circlePoint r θ)) (1 / 2)
      = deriv (fun t => diskPotential ρ σ s c (circlePoint t θ)) ρ * (2 * ρ) := by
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
    expandedRingPotential ρ σ s c (circlePoint 1 θ) = ringPotential ρ σ s c (circlePoint 1 θ) ∧
      shrinkProfile ρ 1 / (1 * (2 * (1 - ρ)))
          * deriv (fun r => expandedRingPotential ρ σ s c (circlePoint r θ)) 1
        = deriv (fun t => ringPotential ρ σ s c (circlePoint t θ)) 1 := by
  have h1 : 0 < shrinkProfile ρ 1 := (shrinkProfile_one ρ).symm ▸ one_pos
  constructor
  · rw [expandedRing_ray θ one_pos, shrinkProfile_one]
  · rw [deriv_expandedRing θ one_pos h1, shrinkProfile_one]
    have := (sub_pos.2 hρ1).ne'
    field_simp

end PhysicsMath.Optics.TransformationOptics
