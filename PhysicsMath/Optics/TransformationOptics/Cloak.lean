module

public import PhysicsMath.Mathematics.RadialMaps
public import PhysicsMath.Optics.TransformationOptics.Transformation

/-!
# The invisibility cloak

The map `F(x) = (a + (b - a)|x|/b) x/|x|` for `0 < |x| < b` opens the point `0` to the ball of
radius `a` and is the identity on the sphere of radius `b`. By `Transformation.lean` it turns
empty space into a material in the shell `a < r < b`, with `ε = μ`, the value
`(b/(b-a)) ((r-a)/r)²` along the radius and `b/(b-a)` across it. For **every** field `(E, H)` that
solves Maxwell's equations in empty space there is a field in the cloak that equals `(E, H)`
outside `r = b`, vanishes inside `r = a` and satisfies the conditions of continuity at both
spheres. So outside nothing shows that the cloak and its content are there, and inside it stays
dark.

## Physical assumptions
The macroscopic Maxwell equations as in `Transformation.lean`. The **material** in the shell is an
input: it has exactly the values above at the frequency of the field. At a surface between two
materials the tangential components of `E`, `H` and the normal components of `D`, `B` are
continuous (`Optics/Interfaces/`, for plane surfaces).

Not covered: only the **existence** of this solution for each incident field is proved, not its
uniqueness, and no sources inside the cloak. The singular values of the material at `r = a` make
both questions delicate (Greenleaf, Kurylev, Lassas, Uhlmann). Losses, and approximate cloaks of
a given size and bandwidth, are not treated.

## Main definitions
- `cloakMap`, `cloakInv`, `cloakDeformation`, `cloakMaterial`
- `cloakedField`, `cloakedMaterial`

## Main results
- `transformMaterial_cloak`: the material of the shell
- `solvesMaterial_cloaked`: the field in all of space, away from the two spheres
- `tendsto_cloak_outer`: continuity at `r = b`
- `tendsto_cloak_inner`: tangential `E'`, `H'` and normal `D'`, `B'` vanish at `r = a`
- `solvesMaterial_cloak_wave`, `tendsto_cloak_phaseVelocity`: near the inner surface the phase
  velocity along the circle is larger than that of light, without bound

## References
- J. B. Pendry, D. Schurig, D. R. Smith, *Controlling electromagnetic fields*, Science **312**,
  1780 (2006)
- U. Leonhardt, *Optical conformal mapping*, Science **312**, 1777 (2006)
- D. Schurig et al., *Metamaterial electromagnetic cloak at microwave frequencies*, Science
  **314**, 977 (2006)
- A. Greenleaf, Y. Kurylev, M. Lassas, G. Uhlmann, *Full-wave invisibility of active devices at
  all frequencies*, Commun. Math. Phys. **275**, 749 (2007)
-/

@[expose] public section

open Complex Matrix Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology

namespace PhysicsMath.Optics.TransformationOptics

variable {a b r ω : ℝ} {E H : Space → Fin 3 → ℂ} {y y₀ : Space}

/-- The punctured ball `0 < |x| < b`. -/
def puncturedBall (b : ℝ) : Set Space := {x | 0 < radius x ∧ radius x < b}

/-- The shell `a < |y| < b`. -/
def sphericalShell (a b : ℝ) : Set Space := {y | a < radius y ∧ radius y < b}

/-- The map `F(x) = (a + (b - a)|x|/b) x/|x|`. -/
noncomputable def cloakMap (a b : ℝ) : Space → Space :=
  radialMap fun r => a + (b - a) / b * r

/-- The inverse map, with the radius `b (r - a)/(b - a)`. -/
noncomputable def cloakInv (a b : ℝ) : Space → Space :=
  radialMap fun r => b / (b - a) * (r - a)

private theorem hasDerivAt_cloakProfile (a b r : ℝ) :
    HasDerivAt (fun r => a + (b - a) / b * r) ((b - a) / b) r := by
  simpa using ((hasDerivAt_id' r).const_mul ((b - a) / b)).const_add a

private theorem hasDerivAt_cloakInvProfile (a b r : ℝ) :
    HasDerivAt (fun r => b / (b - a) * (r - a)) (b / (b - a)) r := by
  simpa using ((hasDerivAt_id' r).sub_const a).const_mul (b / (b - a))

/-- The map `F` is a diffeomorphism from the punctured ball onto the shell. -/
noncomputable def cloakDeformation (ha : 0 < a) (hab : a < b) :
    Deformation (puncturedBall b) (sphericalShell a b) where
  toFun := cloakMap a b
  invFun := cloakInv a b
  isOpen_source := (isOpen_lt continuous_const continuous_radius).inter
    (isOpen_lt continuous_radius continuous_const)
  isOpen_target := (isOpen_lt continuous_const continuous_radius).inter
    (isOpen_lt continuous_radius continuous_const)
  contDiffAt_toFun x hx := contDiffAt_radialMap (ne_zero_of_radius_pos hx.1)
    (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
  contDiffAt_invFun y hy := contDiffAt_radialMap (ne_zero_of_radius_pos (ha.trans hy.1))
    (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))
  mapsTo x hx := by
    have hb : 0 < b := ha.trans hab
    have hk : 0 < (b - a) / b := div_pos (sub_pos.2 hab) hb
    have hpos : 0 < (b - a) / b * radius x := mul_pos hk hx.1
    have h : radius (cloakMap a b x) = a + (b - a) / b * radius x :=
      radius_radialMap (ne_zero_of_radius_pos hx.1) (add_nonneg ha.le hpos.le)
    have hlt := mul_lt_mul_of_pos_left hx.2 hk
    rw [div_mul_cancel₀ _ hb.ne'] at hlt
    constructor
    · rw [h]
      linarith
    · rw [h]
      linarith
  mapsTo_inv y hy := by
    have hk : 0 < b / (b - a) := div_pos (ha.trans hab) (sub_pos.2 hab)
    have hpos : 0 < b / (b - a) * (radius y - a) := mul_pos hk (sub_pos.2 hy.1)
    have h : radius (cloakInv a b y) = b / (b - a) * (radius y - a) :=
      radius_radialMap (ne_zero_of_radius_pos (ha.trans hy.1)) hpos.le
    have hlt := mul_lt_mul_of_pos_left (sub_lt_sub_right hy.2 a) hk
    rw [div_mul_cancel₀ _ (sub_pos.2 hab).ne'] at hlt
    exact ⟨h ▸ hpos, h ▸ hlt⟩
  left_inv x hx := by
    have hb : 0 < b := ha.trans hab
    have hk : 0 < (b - a) / b * radius x := mul_pos (div_pos (sub_pos.2 hab) hb) hx.1
    refine radialMap_radialMap (ne_zero_of_radius_pos hx.1) (add_pos ha hk) ?_
    have := (sub_pos.2 hab).ne'
    have := hb.ne'
    field_simp
    ring
  right_inv y hy := by
    have hb : 0 < b := ha.trans hab
    refine radialMap_radialMap (ne_zero_of_radius_pos (ha.trans hy.1))
      (mul_pos (div_pos hb (sub_pos.2 hab)) (sub_pos.2 hy.1)) ?_
    have := (sub_pos.2 hab).ne'
    have := hb.ne'
    field_simp
    ring

/-- **The material of the cloak**: the value `(b/(b-a)) ((r-a)/r)²` along the radius and
`b/(b-a)` across it, for `ε` and for `μ`. -/
noncomputable def cloakMaterial (a b : ℝ) (y : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  radialMatrix (b / (b - a) * ((radius y - a) / radius y) ^ 2) (b / (b - a)) y

/-- The Jacobian matrix of the inverse map. -/
theorem jacobian_cloakInv (hy : y ≠ 0) :
    jacobian (cloakInv a b) y
      = radialMatrix (b / (b - a)) (b / (b - a) * (radius y - a) / radius y) y :=
  jacobian_radialMap hy (hasDerivAt_cloakInvProfile a b _)

/-- The deformation `F` turns empty space into the material of the cloak. -/
theorem transformMaterial_cloak (ha : 0 < a) (hab : a < b) (hy : y ∈ sphericalShell a b) :
    transformMaterial (cloakMap a b) (cloakInv a b) (fun _ => 1) y = cloakMaterial a b y := by
  have hb : 0 < b := ha.trans hab
  have hr : 0 < radius y := ha.trans hy.1
  have hy0 := ne_zero_of_radius_pos hr
  have hra : 0 < radius y - a := sub_pos.2 hy.1
  have hba : 0 < b - a := sub_pos.2 hab
  have hg : 0 < b / (b - a) * (radius y - a) := mul_pos (div_pos hb hba) hra
  have hx : radius (cloakInv a b y) = b / (b - a) * (radius y - a) := radius_radialMap hy0 hg.le
  have hx0 : cloakInv a b y ≠ 0 := ne_zero_of_radius_pos (hx ▸ hg)
  have hq : a + (b - a) / b * (b / (b - a) * (radius y - a)) = radius y := by
    have := hba.ne'
    have := hb.ne'
    field_simp
    ring
  have hJ : jacobian (cloakMap a b) (cloakInv a b y)
      = radialMatrix ((b - a) / b) (radius y / (b / (b - a) * (radius y - a))) y := by
    rw [cloakMap, jacobian_radialMap hx0 (hasDerivAt_cloakProfile a b _), hx, hq]
    exact radialMatrix_radialMap hy0 hg _ _
  rw [transformMaterial_one, hJ, det_radialMatrix_three hy0, transpose_radialMatrix,
    radialMatrix_mul hy0, cloakMaterial, radialMatrix, radialMatrix, smul_add, smul_smul,
    smul_smul]
  congr 2
  · field_simp
  · field_simp

/-- The field in all of space: nothing inside `r = a`, the transformed field in the shell and the
incident field outside `r = b`. -/
noncomputable def cloakedField (a b : ℝ) (E : Space → Fin 3 → ℂ) (y : Space) : Fin 3 → ℂ :=
  if radius y < a then 0 else if radius y < b then pullCovector (cloakInv a b) E y else E y

/-- The material in all of space: that of the cloak in the shell, otherwise vacuum. What is inside
`r = a` does not matter, since no field reaches it. -/
noncomputable def cloakedMaterial (a b : ℝ) (y : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  if radius y < a then 1 else if radius y < b then cloakMaterial a b y else 1

private theorem materialAt_zero (ε μ : Space → Matrix (Fin 3) (Fin 3) ℝ) (x : Space) :
    MaterialAt ω ε μ (fun _ => 0) (fun _ => 0) x := by
  have hm : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, matVec M (0 : Fin 3 → ℂ) = 0 := fun M => by
    funext i
    simp [matVec]
  have curl : fieldCurl (fun _ : Space => (0 : Fin 3 → ℂ)) x = 0 := by
    funext i
    fin_cases i <;> simp [fieldCurl]
  have div : fieldDiv (fun _ : Space => (0 : Fin 3 → ℂ)) x = 0 := by simp [fieldDiv]
  refine ⟨differentiableAt_const _, differentiableAt_const _, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hm, curl, div]

/-- **The cloak**: for every field that solves Maxwell's equations in empty space, the cloaked
field solves them in the cloaked material at every point off the spheres `r = a` and `r = b`. -/
theorem solvesMaterial_cloaked (ha : 0 < a) (hab : a < b)
    (h : SolvesMaterial ω (fun _ => 1) (fun _ => 1) Set.univ E H) :
    SolvesMaterial ω (cloakedMaterial a b) (cloakedMaterial a b)
      {y | radius y ≠ a ∧ radius y ≠ b} (cloakedField a b E) (cloakedField a b H) := by
  intro y hy
  have hc : Continuous (radius (d := 3)) := continuous_radius
  rcases lt_or_gt_of_ne hy.1 with h1 | h1
  · have hn : ∀ᶠ z in 𝓝 y, radius z < a := hc.continuousAt.eventually_lt_const h1
    have he : ∀ F : Space → Fin 3 → ℂ, cloakedField a b F =ᶠ[𝓝 y] fun _ => 0 :=
      fun F => hn.mono fun z hz => ite_eq_left hz
    exact (materialAt_zero (fun _ => 1) (fun _ => 1) y).congr
      (hn.mono fun z hz => ite_eq_left hz) (hn.mono fun z hz => ite_eq_left hz) (he E) (he H)
  · have hn : ∀ᶠ z in 𝓝 y, a < radius z := hc.continuousAt.eventually_const_lt h1
    rcases lt_or_gt_of_ne hy.2 with h2 | h2
    · have hn' : ∀ᶠ z in 𝓝 y, radius z < b := hc.continuousAt.eventually_lt_const h2
      have hs : y ∈ sphericalShell a b := ⟨h1, h2⟩
      have hm : cloakedMaterial a b =ᶠ[𝓝 y]
          transformMaterial (cloakMap a b) (cloakInv a b) fun _ => 1 := by
        filter_upwards [hn, hn'] with z hz hz'
        rw [cloakedMaterial, ite_eq_right hz.not_gt, ite_eq_left hz', transformMaterial_cloak ha hab ⟨hz, hz'⟩]
      have he : ∀ F : Space → Fin 3 → ℂ,
          cloakedField a b F =ᶠ[𝓝 y] pullCovector (cloakInv a b) F := by
        intro F
        filter_upwards [hn, hn'] with z hz hz'
        rw [cloakedField, ite_eq_right hz.not_gt, ite_eq_left hz']
      exact ((h _ (Set.mem_univ _)).transform ((cloakDeformation ha hab).isChangeAt hs)).congr
        hm hm (he E) (he H)
    · have hn' : ∀ᶠ z in 𝓝 y, b < radius z := hc.continuousAt.eventually_const_lt h2
      have hm : cloakedMaterial a b =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [hn, hn'] with z hz hz'
        rw [cloakedMaterial, ite_eq_right hz.not_gt, ite_eq_right hz'.not_gt]
      have he : ∀ F : Space → Fin 3 → ℂ, cloakedField a b F =ᶠ[𝓝 y] F := by
        intro F
        filter_upwards [hn, hn'] with z hz hz'
        rw [cloakedField, ite_eq_right hz.not_gt, ite_eq_right hz'.not_gt]
      exact (h y (Set.mem_univ _)).congr hm hm (he E) (he H)

/-! ### The two surfaces -/

private theorem continuousAt_radialProj (hy : y ≠ 0) :
    ContinuousAt (radialProj (n := 3)) y := by
  refine ((continuous_radiusSq.continuousAt.inv₀ (radiusSq_pos hy).ne').smul ?_)
  exact (continuous_id.matrix_vecMulVec continuous_id).continuousAt

private theorem continuousAt_matVec {M : Space → Matrix (Fin 3) (Fin 3) ℝ} {v : Space → Fin 3 → ℂ}
    (hM : ContinuousAt M y) (hv : ContinuousAt v y) :
    ContinuousAt (fun z => matVec (M z) (v z)) y :=
  continuousAt_pi.2 fun i => tendsto_finsetSum _ fun j _ =>
    ((continuous_id.matrix_elem i j).continuousAt.comp hM).smul (continuousAt_pi.1 hv j)

private theorem continuousAt_cloak (ha : 0 < a) (hy : a ≤ radius y)
    (hE : ContinuousAt E (cloakInv a b y)) :
    ContinuousAt (pullCovector (cloakInv a b) E) y ∧
      ContinuousAt (fun z => matVec (cloakMaterial a b z) (pullCovector (cloakInv a b) E z)) y ∧
      ContinuousAt (radialProj (n := 3)) y := by
  have hr : 0 < radius y := ha.trans_le hy
  have hy0 := ne_zero_of_radius_pos hr
  have hP := continuousAt_radialProj hy0
  have hrad : ContinuousAt (radius (d := 3)) y := continuous_radius.continuousAt
  have hG : ContinuousAt (cloakInv a b) y :=
    (contDiffAt_radialMap (m := 0) hy0
      (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))).continuousAt
  have hmat : ∀ {α β : Space → ℝ}, ContinuousAt α y → ContinuousAt β y →
      ContinuousAt (fun z => radialMatrix (α z) (β z) z) y := fun hα hβ =>
    (hα.smul hP).add (hβ.smul (continuousAt_const.sub hP))
  have hJ : ContinuousAt (fun z => radialMatrix (b / (b - a))
      (b / (b - a) * (radius z - a) / radius z) z) y :=
    hmat continuousAt_const
      ((continuousAt_const.mul (hrad.sub continuousAt_const)).div hrad hr.ne')
  have hE' : ContinuousAt (pullCovector (cloakInv a b) E) y := by
    have e : (fun z => matVec (radialMatrix (b / (b - a))
          (b / (b - a) * (radius z - a) / radius z) z) (E (cloakInv a b z)))
        =ᶠ[𝓝 y] pullCovector (cloakInv a b) E := by
      filter_upwards [isOpen_ne.mem_nhds hy0] with z hz
      rw [pullCovector, jacobian_cloakInv hz, transpose_radialMatrix]
    exact (continuousAt_matVec hJ (hE.comp hG)).congr e
  refine ⟨hE', continuousAt_matVec ?_ hE', hP⟩
  exact hmat (continuousAt_const.mul (((hrad.sub continuousAt_const).div hrad hr.ne').pow 2))
    continuousAt_const

private theorem pullCovector_cloakInv (hy : y ≠ 0) (F : Space → Fin 3 → ℂ) :
    pullCovector (cloakInv a b) F y
      = matVec (radialMatrix (b / (b - a)) (b / (b - a) * (radius y - a) / radius y) y)
          (F (cloakInv a b y)) := by
  rw [pullCovector, jacobian_cloakInv hy, transpose_radialMatrix]

private theorem radialProj_eq_radialMatrix (y : Space) : radialProj y = radialMatrix 1 0 y := by
  simp [radialMatrix]

private theorem one_sub_radialProj_eq_radialMatrix (y : Space) :
    1 - radialProj y = radialMatrix 0 1 y := by
  simp [radialMatrix]

/-- **Continuity at the outer surface**: as `y` tends to a point of `r = b`, the tangential part of
the field in the shell tends to that of the incident field, and the normal part of `D' = εE'` tends
to that of `D = E`. The same formulas hold for `H'` and `B'`. -/
theorem tendsto_cloak_outer (ha : 0 < a) (hab : a < b) (hy : radius y₀ = b)
    (hE : Continuous E) :
    Tendsto (fun y => matVec (1 - radialProj y) (pullCovector (cloakInv a b) E y)) (𝓝 y₀)
        (𝓝 (matVec (1 - radialProj y₀) (E y₀))) ∧
      Tendsto (fun y => matVec (radialProj y)
          (matVec (cloakMaterial a b y) (pullCovector (cloakInv a b) E y))) (𝓝 y₀)
        (𝓝 (matVec (radialProj y₀) (E y₀))) := by
  have hb : 0 < b := ha.trans hab
  have hba := (sub_pos.2 hab).ne'
  have hy0 : y₀ ≠ 0 := ne_zero_of_radius_pos (hy ▸ hb)
  obtain ⟨h1, h2, h3⟩ := continuousAt_cloak (b := b) ha (hy ▸ hab.le) hE.continuousAt
  have hG : cloakInv a b y₀ = y₀ := by
    rw [cloakInv, radialMap, hy, div_mul_cancel₀ _ hba, div_self hb.ne', one_smul]
  have ht : b / (b - a) * (radius y₀ - a) / radius y₀ = 1 := by
    rw [hy]
    field_simp
  have hk : b / (b - a) * ((radius y₀ - a) / radius y₀) ^ 2 * (b / (b - a)) = 1 := by
    rw [hy]
    field_simp
  have h3' : ContinuousAt (fun z : Space => 1 - radialProj z) y₀ := continuousAt_const.sub h3
  constructor
  · rw [one_sub_radialProj_eq_radialMatrix y₀]
    have h := (continuousAt_matVec h3' h1).tendsto
    rwa [pullCovector_cloakInv hy0, ht, hG, ← matVec_mul, one_sub_radialProj_eq_radialMatrix,
      radialMatrix_mul hy0, zero_mul, one_mul] at h
  · rw [radialProj_eq_radialMatrix y₀]
    have h := (continuousAt_matVec h3 h2).tendsto
    rwa [pullCovector_cloakInv hy0, ht, hG, ← matVec_mul, ← matVec_mul, cloakMaterial,
      radialProj_eq_radialMatrix, radialMatrix_mul hy0, radialMatrix_mul hy0, one_mul,
      zero_mul, zero_mul, hk] at h

/-- **The inner surface**: as `y` tends to a point of `r = a` from the shell, the tangential part
of `E'` and the normal part of `D' = εE'` tend to zero, and so do those of `H'` and `B'`. So with no
field inside, all conditions of continuity hold at `r = a`. -/
theorem tendsto_cloak_inner (ha : 0 < a) (hy : radius y₀ = a) (hE : Continuous E) :
    Tendsto (fun y => matVec (1 - radialProj y) (pullCovector (cloakInv a b) E y)) (𝓝 y₀)
        (𝓝 0) ∧
      Tendsto (fun y => matVec (radialProj y)
          (matVec (cloakMaterial a b y) (pullCovector (cloakInv a b) E y))) (𝓝 y₀) (𝓝 0) := by
  have hy0 : y₀ ≠ 0 := ne_zero_of_radius_pos (hy ▸ ha)
  obtain ⟨h1, h2, h3⟩ := continuousAt_cloak (b := b) ha hy.ge hE.continuousAt
  have hz : ∀ v : Fin 3 → ℂ, matVec (radialMatrix 0 0 y₀) v = 0 := fun v => by
    rw [radialMatrix_self, zero_smul]
    funext i
    simp [matVec]
  have ht : b / (b - a) * (radius y₀ - a) / radius y₀ = 0 := by simp [hy]
  have hk : b / (b - a) * ((radius y₀ - a) / radius y₀) ^ 2 = 0 := by simp [hy]
  have h3' : ContinuousAt (fun z : Space => 1 - radialProj z) y₀ := continuousAt_const.sub h3
  constructor
  · have h := (continuousAt_matVec h3' h1).tendsto
    rwa [pullCovector_cloakInv hy0, ht, ← matVec_mul, one_sub_radialProj_eq_radialMatrix,
      radialMatrix_mul hy0, zero_mul, mul_zero, hz] at h
  · have h := (continuousAt_matVec h3 h2).tendsto
    rw [pullCovector_cloakInv hy0, ht, ← matVec_mul, ← matVec_mul, cloakMaterial,
      radialProj_eq_radialMatrix, radialMatrix_mul hy0, radialMatrix_mul hy0] at h
    simp only [hk, mul_zero, zero_mul, hz] at h
    exact h

/-! ### Waves near the inner surface -/

/-- The value of the material along the radius. -/
noncomputable def cloakRadial (a b r : ℝ) : ℝ := b / (b - a) * ((r - a) / r) ^ 2

/-- On the first axis the material of the cloak is diagonal. -/
theorem cloakMaterial_axis (hr : 0 < r) :
    cloakMaterial a b ![r, 0, 0]
      = diagonal ![cloakRadial a b r, b / (b - a), b / (b - a)] := by
  have hq : radiusSq ![r, 0, 0] = r ^ 2 := by simp [radiusSq, Fin.sum_univ_three]
  have hrad : radius ![r, 0, 0] = r := by rw [radius, hq, Real.sqrt_sq hr.le]
  have hP : radialProj ![r, 0, 0] = diagonal ![1, 0, 0] := by
    ext i j
    rw [radialProj, hq]
    fin_cases i <;> fin_cases j <;> simp [diagonal]
    field_simp
  rw [cloakMaterial, radialMatrix, hP, hrad, cloakRadial]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal]

/-- **A plane wave in a medium with the values of the cloak** at the radius `r`, running across the
radius with `E` along it. Its wave number is `q = ω √(ε_r μ_t)`, so its phase velocity is
`1/√(ε_r μ_t)`. -/
theorem solvesMaterial_cloak_wave (ha : 0 < a) (hab : a < b) (hr : a < r) (hω : ω ≠ 0) :
    let M := cloakMaterial a b ![r, 0, 0]
    let q := ω * √(cloakRadial a b r * (b / (b - a)))
    SolvesMaterial ω (fun _ => M) (fun _ => M) Set.univ
      (fun y => ![exp (I * q * y 1), 0, 0])
      (fun y => ![0, 0, -(q / (ω * ((b / (b - a) : ℝ) : ℂ))) * exp (I * q * y 1)]) := by
  intro M q x _
  have hr0 : 0 < r := ha.trans hr
  have hk : 0 < b / (b - a) := div_pos (ha.trans hab) (sub_pos.2 hab)
  have he : 0 ≤ cloakRadial a b r := mul_nonneg hk.le (sq_nonneg _)
  have hq : q ^ 2 = ω ^ 2 * (cloakRadial a b r * (b / (b - a))) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg he hk.le)]
  set k := b / (b - a) with hkdef
  set e := cloakRadial a b r with hedef
  have hM : M = diagonal ![e, k, k] := cloakMaterial_axis hr0
  set f : Space → ℂ := fun y => exp (I * q * y 1) with hf
  have hfd : ∀ y : Space, HasFDerivAt f
      (f y • (I * q) • ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)) y := fun y =>
    ((ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)
      ).hasFDerivAt.const_mul (I * q)).cexp
  have hdf : Differentiable ℝ f := fun y => (hfd y).differentiableAt
  have hpd : ∀ (c : ℂ) (j : Fin 3), partialDeriv j (fun y => c * f y) x
      = if j = 1 then c * (I * q) * f x else 0 := by
    intro c j
    rw [partialDeriv, ((hfd x).const_mul c).fderiv]
    split_ifs with h
    · subst h
      simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        Pi.single_eq_same, ofRealCLM_apply, ofReal_one, smul_eq_mul, mul_one]
      ring
    · simp [h]
  set c : ℂ := -(q / (ω * k)) with hc
  have hm : ∀ v : Fin 3 → ℂ, matVec M v = ![(e : ℂ) * v 0, (k : ℂ) * v 1, (k : ℂ) * v 2] := by
    intro v
    funext i
    rw [hM]
    fin_cases i <;> simp [matVec, diagonal]
  have hE : (fun y => matVec M ![f y, 0, 0]) = fun y => ![(e : ℂ) * f y, 0, 0] := by
    funext y
    simp [hm]
  have hH : (fun y => matVec M ![0, 0, c * f y]) = fun y => ![0, 0, (k : ℂ) * (c * f y)] := by
    funext y
    simp [hm]
  have vec : ∀ u v w : Space → ℂ, Differentiable ℝ u → Differentiable ℝ v → Differentiable ℝ w →
      DifferentiableAt ℝ (fun y => ![u y, v y, w y]) x := by
    intro u v w hu hv hw
    refine differentiableAt_pi.2 fun i => ?_
    fin_cases i
    exacts [hu x, hv x, hw x]
  have z : Differentiable ℝ (fun _ : Space => (0 : ℂ)) := differentiable_const _
  have hq' : (q : ℂ) ^ 2 = ω ^ 2 * (e * k) := by exact_mod_cast hq
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
  have p0 : ∀ j : Fin 3, partialDeriv j (fun _ : Space => (0 : ℂ)) x = 0 := fun j =>
    partialDeriv_const j 0 x
  have p1 : ∀ j : Fin 3, partialDeriv j f x = if j = 1 then (I * q) * f x else 0 := fun j => by
    simpa using hpd 1 j
  have p2 : ∀ j : Fin 3, partialDeriv j (fun y => (k : ℂ) * (c * f y)) x
      = if j = 1 then (k : ℂ) * c * (I * q) * f x else 0 := fun j => by
    simpa only [mul_assoc] using hpd (k * c) j
  have p3 : ∀ j : Fin 3, partialDeriv j (fun y => (e : ℂ) * f y) x
      = if j = 1 then (e : ℂ) * (I * q) * f x else 0 := fun j => hpd e j
  refine ⟨vec _ _ _ hdf z z, vec _ _ _ z z (hdf.const_mul c), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hE]
    exact vec _ _ _ (hdf.const_mul _) z z
  · rw [hH]
    exact vec _ _ _ z z ((hdf.const_mul c).const_mul _)
  · funext i
    have ef : (fun y : Space => exp (I * q * y 1)) = f := rfl
    rw [show matVec M ![0, 0, c * f x] = ![0, 0, (k : ℂ) * (c * f x)] from congrFun hH x]
    fin_cases i <;>
      simp only [fieldCurl, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, ef, p0, p1,
        Pi.smul_apply, smul_eq_mul, Fin.reduceEq, ite_true, ite_false, sub_self, mul_zero,
        zero_sub]
    rw [hc]
    field_simp
  · funext i
    rw [show matVec M ![f x, 0, 0] = ![(e : ℂ) * f x, 0, 0] from congrFun hE x]
    have p4 : ∀ j : Fin 3, partialDeriv j (fun y : Space => c * exp (I * q * y 1)) x
        = if j = 1 then c * (I * q) * f x else 0 := hpd c
    fin_cases i <;>
      simp only [fieldCurl, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, p0, p4,
        Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Fin.reduceEq, ite_true, ite_false, sub_self,
        mul_zero, neg_zero, sub_zero]
    rw [hc]
    field_simp
    linear_combination (-f x) * hq'
  · rw [hE]
    simp [fieldDiv, Fin.sum_univ_three, p0, p3]
  · rw [hH]
    simp [fieldDiv, Fin.sum_univ_three, p0, p2]

/-- **Faster than light around the inner surface**: `ε_r μ_t → 0` at `r = a`, and the phase
velocity `1/√(ε_r μ_t)` of the waves of `solvesMaterial_cloak_wave` grows without bound. -/
theorem tendsto_cloak_phaseVelocity (ha : 0 < a) (hab : a < b) :
    Tendsto (fun r => cloakRadial a b r * (b / (b - a))) (𝓝[>] a) (𝓝 0) ∧
      Tendsto (fun r => (√(cloakRadial a b r * (b / (b - a))))⁻¹) (𝓝[>] a) atTop := by
  have hk : 0 < b / (b - a) := div_pos (ha.trans hab) (sub_pos.2 hab)
  have h0 : Tendsto (fun r => cloakRadial a b r * (b / (b - a))) (𝓝[>] a) (𝓝 0) := by
    have h : ContinuousAt (fun r => cloakRadial a b r * (b / (b - a))) a :=
      (continuousAt_const.mul (((continuousAt_id.sub continuousAt_const).div continuousAt_id
        ha.ne').pow 2)).mul continuousAt_const
    have hv : cloakRadial a b a * (b / (b - a)) = 0 := by simp [cloakRadial]
    exact hv ▸ h.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨h0, Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)⟩
  · simpa using h0.sqrt
  · filter_upwards [self_mem_nhdsWithin] with r (hr : a < r)
    have : 0 < (r - a) / r := div_pos (sub_pos.2 hr) (ha.trans hr)
    exact Real.sqrt_pos.2 (mul_pos (mul_pos hk (pow_pos this 2)) hk)

end PhysicsMath.Optics.TransformationOptics
