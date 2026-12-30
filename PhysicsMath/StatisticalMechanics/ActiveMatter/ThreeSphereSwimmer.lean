module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.StatisticalMechanics.ActiveMatter.Swimming

/-!
# The swimmer of three spheres in a line

Three spheres of radius `a` in a line, joined by two arms of the lengths `L₁`, `L₂` that the
swimmer changes. In a slow flow of viscosity `η` the velocities of the spheres are, when the spheres
are far apart compared with their size,

`vᵢ = fᵢ/(6πηa) + ∑_{j ≠ i} fⱼ/(4πη Lᵢⱼ)`,

with the forces `fᵢ` on the fluid; the total force vanishes. To first order in `a` the velocity of
the swimmer (the mean of the three) is

`Ẋ = (a/6) ((2L̇₁ + L̇₂)/L₂ - (L̇₁ + 2L̇₂)/L₁ + (L̇₂ - L̇₁)/(L₁ + L₂))`.

The curl of this linear form is `(a/3)(1/L₁² + 1/L₂² - 1/(L₁ + L₂)²) > 0`: it swims.

## Physical assumptions
The linear relation between velocities and forces above (Stokes' drag and the Oseen interaction,
both in one dimension) and the absence of a total force are the description of the swimmer
(`IsThreeSphereMotion`); they are inputs, not derived from the Stokes equations.

## Main definitions
- `IsThreeSphereMotion`
- `threeSphereG₁`, `threeSphereG₂`: the coefficients of `Ẋ = g₁ L̇₁ + g₂ L̇₂`

## Main results
- `exists_isThreeSphereMotion`: the equations have a solution for small `a`
- `tendsto_threeSphere_velocity`: the velocity to first order in `a`
- `planeCurl_threeSphere_pos`: the curl is positive
- `rectangleCirculation_threeSphere`: the displacement in a rectangular stroke
- `rectangleCirculation_threeSphere_pos`: it is positive

## References
- A. Najafi, R. Golestanian, *Simple swimmer at low Reynolds number: Three linked spheres*,
  Phys. Rev. E **69**, 062901 (2004)
-/

@[expose] public section

open Real Set Filter intervalIntegral
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.ActiveMatter

open Mathematics

/-- **The motion of the three spheres** with the radius `a` in a fluid of viscosity `η`, arms of
lengths `L₁`, `L₂` that change at the rates `d₁`, `d₂`: the velocities `v` and the forces `f` of
the spheres. -/
structure IsThreeSphereMotion (η a L₁ L₂ d₁ d₂ : ℝ) (v f : Fin 3 → ℝ) : Prop where
  velocity₀ : v 0 = f 0 / (6 * π * η * a) + f 1 / (4 * π * η * L₁)
    + f 2 / (4 * π * η * (L₁ + L₂))
  velocity₁ : v 1 = f 1 / (6 * π * η * a) + f 0 / (4 * π * η * L₁) + f 2 / (4 * π * η * L₂)
  velocity₂ : v 2 = f 2 / (6 * π * η * a) + f 0 / (4 * π * η * (L₁ + L₂))
    + f 1 / (4 * π * η * L₂)
  /-- No external force acts on the swimmer. -/
  force_free : f 0 + f 1 + f 2 = 0
  /-- The first arm changes at the rate `d₁`. -/
  arm₁ : v 1 - v 0 = d₁
  /-- The second arm changes at the rate `d₂`. -/
  arm₂ : v 2 - v 1 = d₂

variable {η a L₁ L₂ d₁ d₂ : ℝ} {v f : Fin 3 → ℝ}

/-- The coefficients of the linear system for `h₀ = f₀/(6πηa)` and `h₂ = f₂/(6πηa)`. -/
private noncomputable def coefP (L₁ a : ℝ) : ℝ := -2 + 3 * a / L₁
private noncomputable def coefQ (L₁ L₂ a : ℝ) : ℝ :=
  -1 + 3 * a / 2 * (1 / L₁ + 1 / L₂ - 1 / (L₁ + L₂))
private noncomputable def coefS (L₂ a : ℝ) : ℝ := 2 - 3 * a / L₂
private noncomputable def coefDet (L₁ L₂ a : ℝ) : ℝ :=
  coefP L₁ a * coefS L₂ a + coefQ L₁ L₂ a ^ 2

private noncomputable def soln₀ (L₁ L₂ d₁ d₂ a : ℝ) : ℝ :=
  (d₁ * coefS L₂ a - coefQ L₁ L₂ a * d₂) / coefDet L₁ L₂ a

private noncomputable def soln₂ (L₁ L₂ d₁ d₂ a : ℝ) : ℝ :=
  (coefP L₁ a * d₂ + coefQ L₁ L₂ a * d₁) / coefDet L₁ L₂ a

private theorem coefDet_zero (L₁ L₂ : ℝ) : coefDet L₁ L₂ 0 = -3 := by
  simp only [coefDet, coefP, coefQ, coefS, mul_zero, zero_div, zero_mul, add_zero, sub_zero]
  norm_num

private theorem continuous_coef (L₁ L₂ : ℝ) :
    Continuous (coefP L₁) ∧ Continuous (coefQ L₁ L₂) ∧ Continuous (coefS L₂)
      ∧ Continuous (coefDet L₁ L₂) := by
  have hP : Continuous (coefP L₁) := by
    unfold coefP
    fun_prop
  have hQ : Continuous (coefQ L₁ L₂) := by
    unfold coefQ
    fun_prop
  have hS : Continuous (coefS L₂) := by
    unfold coefS
    fun_prop
  exact ⟨hP, hQ, hS, (hP.mul hS).add (hQ.pow 2)⟩

private theorem eventually_coefDet_ne (L₁ L₂ : ℝ) : ∀ᶠ a in 𝓝 (0 : ℝ), coefDet L₁ L₂ a ≠ 0 :=
  (continuous_coef L₁ L₂).2.2.2.continuousAt.eventually_ne (by
    rw [coefDet_zero]
    norm_num)

/-- The velocities and forces solve the equations exactly if `hᵢ = fᵢ/(6πηa)` solve the reduced
system. -/
private theorem isThreeSphereMotion_iff_reduced (hη : η ≠ 0) (ha : a ≠ 0) :
    IsThreeSphereMotion η a L₁ L₂ d₁ d₂ v f ↔
      ∃ h₀ h₁ h₂ : ℝ, f 0 = 6 * π * η * a * h₀ ∧ f 1 = 6 * π * η * a * h₁
        ∧ f 2 = 6 * π * η * a * h₂
        ∧ v 0 = h₀ + 3 * a / 2 * (h₁ / L₁ + h₂ / (L₁ + L₂))
        ∧ v 1 = h₁ + 3 * a / 2 * (h₀ / L₁ + h₂ / L₂)
        ∧ v 2 = h₂ + 3 * a / 2 * (h₀ / (L₁ + L₂) + h₁ / L₂)
        ∧ h₀ + h₁ + h₂ = 0 ∧ v 1 - v 0 = d₁ ∧ v 2 - v 1 = d₂ := by
  have hπ := pi_ne_zero
  have hself : ∀ h : ℝ, 6 * π * η * a * h / (6 * π * η * a) = h := fun h =>
    mul_div_cancel_left₀ _ (by positivity)
  have hcross : ∀ h L : ℝ, 6 * π * η * a * h / (4 * π * η * L) = 3 * a / 2 * (h / L) :=
    fun h L => by
      rcases eq_or_ne L 0 with rfl | hL
      · simp
      field_simp
      ring
  constructor
  · intro m
    have hf : ∀ i, f i = 6 * π * η * a * (f i / (6 * π * η * a)) := fun i => by
      rw [mul_div_cancel₀]
      positivity
    refine ⟨_, _, _, hf 0, hf 1, hf 2, ?_, ?_, ?_, ?_, m.arm₁, m.arm₂⟩
    · rw [m.velocity₀]
      conv_lhs => rw [hf 0, hf 1, hf 2]
      rw [hself, hcross, hcross]
      ring
    · rw [m.velocity₁]
      conv_lhs => rw [hf 0, hf 1, hf 2]
      rw [hself, hcross, hcross]
      ring
    · rw [m.velocity₂]
      conv_lhs => rw [hf 0, hf 1, hf 2]
      rw [hself, hcross, hcross]
      ring
    · rw [← add_div, ← add_div, m.force_free, zero_div]
  · rintro ⟨h₀, h₁, h₂, f0, f1, f2, v0, v1, v2, hs, e1, e2⟩
    exact
      { velocity₀ := by
          rw [v0, f0, f1, f2, hself, hcross, hcross]
          ring
        velocity₁ := by
          rw [v1, f0, f1, f2, hself, hcross, hcross]
          ring
        velocity₂ := by
          rw [v2, f0, f1, f2, hself, hcross, hcross]
          ring
        force_free := by
          rw [f0, f1, f2, ← mul_add, ← mul_add, hs, mul_zero]
        arm₁ := e1
        arm₂ := e2 }

/-- **The equations of the three spheres have a solution** for every small radius. -/
theorem exists_isThreeSphereMotion (hη : η ≠ 0) (L₁ L₂ d₁ d₂ : ℝ) :
    ∀ᶠ a in 𝓝[≠] (0 : ℝ), ∃ v f, IsThreeSphereMotion η a L₁ L₂ d₁ d₂ v f := by
  filter_upwards [(eventually_coefDet_ne L₁ L₂).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with a hdet (ha : a ≠ 0)
  set h₀ := soln₀ L₁ L₂ d₁ d₂ a with e0
  set h₂ := soln₂ L₁ L₂ d₁ d₂ a with e2
  set h₁ := -h₀ - h₂ with e1
  have r1 : coefP L₁ a * h₀ + coefQ L₁ L₂ a * h₂ = d₁ := by
    rw [e0, e2, soln₀, soln₂]
    field_simp
    rw [coefDet]
    ring
  have r2 : -coefQ L₁ L₂ a * h₀ + coefS L₂ a * h₂ = d₂ := by
    rw [e0, e2, soln₀, soln₂]
    field_simp
    rw [coefDet]
    ring
  set v : Fin 3 → ℝ := ![h₀ + 3 * a / 2 * (h₁ / L₁ + h₂ / (L₁ + L₂)),
    h₁ + 3 * a / 2 * (h₀ / L₁ + h₂ / L₂),
    h₂ + 3 * a / 2 * (h₀ / (L₁ + L₂) + h₁ / L₂)] with hv
  refine ⟨v, ![6 * π * η * a * h₀, 6 * π * η * a * h₁, 6 * π * η * a * h₂],
    (isThreeSphereMotion_iff_reduced hη ha).2 ⟨h₀, h₁, h₂, rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [e1]; ring, ?_, ?_⟩⟩
  · change h₁ + 3 * a / 2 * (h₀ / L₁ + h₂ / L₂)
      - (h₀ + 3 * a / 2 * (h₁ / L₁ + h₂ / (L₁ + L₂))) = d₁
    rw [← r1, e1, coefP, coefQ]
    ring
  · change h₂ + 3 * a / 2 * (h₀ / (L₁ + L₂) + h₁ / L₂)
      - (h₁ + 3 * a / 2 * (h₀ / L₁ + h₂ / L₂)) = d₂
    rw [← r2, e1, coefQ, coefS]
    ring

/-- The coefficient of `L̇₁` in the velocity of the swimmer. -/
noncomputable def threeSphereG₁ (a : ℝ) (q : ℝ × ℝ) : ℝ :=
  a / 6 * (2 / q.2 - 1 / q.1 - 1 / (q.1 + q.2))

/-- The coefficient of `L̇₂` in the velocity of the swimmer. -/
noncomputable def threeSphereG₂ (a : ℝ) (q : ℝ × ℝ) : ℝ :=
  a / 6 * (1 / q.2 - 2 / q.1 + 1 / (q.1 + q.2))

/-- **The velocity of the three-sphere swimmer to first order in the radius**: for solutions of
the equations for every small `a`, the mean velocity of the spheres divided by `a` tends to
`g₁ L̇₁ + g₂ L̇₂` at `a = 1`. -/
theorem tendsto_threeSphere_velocity (hη : η ≠ 0) {v f : ℝ → Fin 3 → ℝ}
    (h : ∀ᶠ a in 𝓝[>] 0, IsThreeSphereMotion η a L₁ L₂ d₁ d₂ (v a) (f a)) :
    Tendsto (fun a => (v a 0 + v a 1 + v a 2) / 3 / a) (𝓝[>] 0)
      (𝓝 (threeSphereG₁ 1 (L₁, L₂) * d₁ + threeSphereG₂ 1 (L₁, L₂) * d₂)) := by
  -- the velocity divided by `a` is a fixed linear form of the solution
  set W : ℝ → ℝ := fun a => -(soln₀ L₁ L₂ d₁ d₂ a / L₂
    + (-soln₀ L₁ L₂ d₁ d₂ a - soln₂ L₁ L₂ d₁ d₂ a) / (L₁ + L₂)
    + soln₂ L₁ L₂ d₁ d₂ a / L₁) / 2 with hW
  have hWc : ContinuousAt W 0 := by
    obtain ⟨hP, hQ, hS, hD⟩ := continuous_coef L₁ L₂
    have hD0 : coefDet L₁ L₂ 0 ≠ 0 := by
      rw [coefDet_zero]
      norm_num
    have h0 : ContinuousAt (soln₀ L₁ L₂ d₁ d₂) 0 :=
      ((continuousAt_const.mul hS.continuousAt).sub
        (hQ.continuousAt.mul continuousAt_const)).div hD.continuousAt hD0
    have h2 : ContinuousAt (soln₂ L₁ L₂ d₁ d₂) 0 :=
      ((hP.continuousAt.mul continuousAt_const).add
        (hQ.continuousAt.mul continuousAt_const)).div hD.continuousAt hD0
    exact (((h0.div_const _).add ((h0.neg.sub h2).div_const _)).add (h2.div_const _)).neg.div_const
      _
  have hW0 : W 0 = threeSphereG₁ 1 (L₁, L₂) * d₁ + threeSphereG₂ 1 (L₁, L₂) * d₂ := by
    have e0 : soln₀ L₁ L₂ d₁ d₂ 0 = -(2 * d₁ + d₂) / 3 := by
      rw [soln₀, coefDet_zero]
      simp only [coefQ, coefS, mul_zero, zero_div, zero_mul, add_zero, sub_zero]
      ring
    have e2 : soln₂ L₁ L₂ d₁ d₂ 0 = (d₁ + 2 * d₂) / 3 := by
      rw [soln₂, coefDet_zero]
      simp only [coefP, coefQ, mul_zero, zero_div, zero_mul, add_zero]
      ring
    simp only [hW, e0, e2, threeSphereG₁, threeSphereG₂]
    ring
  rw [← hW0]
  refine (hWc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [h, (eventually_coefDet_ne L₁ L₂).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with a m hdet (ha : 0 < a)
  obtain ⟨h₀, h₁, h₂, -, -, -, v0, v1, v2, hs, e1, e2⟩ :=
    (isThreeSphereMotion_iff_reduced hη ha.ne').1 m
  have h1 : h₁ = -h₀ - h₂ := by linear_combination hs
  have r1 : coefP L₁ a * h₀ + coefQ L₁ L₂ a * h₂ = d₁ := by
    rw [← e1, v1, v0, h1, coefP, coefQ]
    ring
  have r2 : -coefQ L₁ L₂ a * h₀ + coefS L₂ a * h₂ = d₂ := by
    rw [← e2, v2, v1, h1, coefQ, coefS]
    ring
  have s0 : soln₀ L₁ L₂ d₁ d₂ a = h₀ := by
    rw [soln₀, div_eq_iff hdet, coefDet]
    linear_combination (-coefS L₂ a) * r1 + coefQ L₁ L₂ a * r2
  have s2 : soln₂ L₁ L₂ d₁ d₂ a = h₂ := by
    rw [soln₂, div_eq_iff hdet, coefDet]
    linear_combination (-coefP L₁ a) * r2 - coefQ L₁ L₂ a * r1
  rw [hW, v0, v1, v2, h1]
  simp only [s0, s2]
  have := ha.ne'
  field_simp
  ring

/-! ### The stroke -/

/-- The arms have positive lengths. -/
private theorem isOpen_arms : IsOpen (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi

private theorem contDiffOn_threeSphere (a : ℝ) :
    ContDiffOn ℝ 1 (threeSphereG₁ a) (Ioi 0 ×ˢ Ioi 0)
      ∧ ContDiffOn ℝ 1 (threeSphereG₂ a) (Ioi 0 ×ˢ Ioi 0) := by
  have h1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => q.1) (Ioi 0 ×ˢ Ioi 0) := contDiffOn_fst
  have h2 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => q.2) (Ioi 0 ×ˢ Ioi 0) := contDiffOn_snd
  have n1 : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), q.1 ≠ 0 := fun q hq => ne_of_gt hq.1
  have n2 : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), q.2 ≠ 0 := fun q hq => ne_of_gt hq.2
  have n3 : ∀ q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), q.1 + q.2 ≠ 0 := fun q hq =>
    (add_pos hq.1 hq.2).ne'
  have i1 := (contDiffOn_const (c := (1 : ℝ))).div h1 n1
  have i2 := (contDiffOn_const (c := (1 : ℝ))).div h2 n2
  have i3 := (contDiffOn_const (c := (1 : ℝ))).div (h1.add h2) n3
  have j1 := (contDiffOn_const (c := (2 : ℝ))).div h1 n1
  have j2 := (contDiffOn_const (c := (2 : ℝ))).div h2 n2
  exact ⟨contDiffOn_const.mul ((j2.sub i1).sub i3), contDiffOn_const.mul ((i2.sub j1).add i3)⟩

/-- The curl of the velocity form is `(a/3)(1/L₁² + 1/L₂² - 1/(L₁ + L₂)²)`. -/
theorem planeCurl_threeSphere (a : ℝ) {q : ℝ × ℝ} (h1 : 0 < q.1) (h2 : 0 < q.2) :
    planeCurl (threeSphereG₁ a) (threeSphereG₂ a) q
      = a / 3 * (1 / q.1 ^ 2 + 1 / q.2 ^ 2 - 1 / (q.1 + q.2) ^ 2) := by
  have h3 : q.1 + q.2 ≠ 0 := (add_pos h1 h2).ne'
  have hq : q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨h1, h2⟩
  have hd := fun (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ 1 g (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) =>
    ((hg.contDiffAt (isOpen_arms.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt
  have d2 : HasDerivAt (fun x => threeSphereG₂ a (x, q.2))
      (a / 6 * (2 / q.1 ^ 2 - 1 / (q.1 + q.2) ^ 2)) q.1 := by
    have e1 := (hasDerivAt_const q.1 (2 : ℝ)).div (hasDerivAt_id q.1) h1.ne'
    have e2 := (hasDerivAt_const q.1 (1 : ℝ)).div ((hasDerivAt_id q.1).add_const q.2) h3
    refine ((((hasDerivAt_const q.1 (1 / q.2)).sub e1).add e2).const_mul (a / 6)).congr_deriv ?_
    simp only [id]
    ring
  have d1 : HasDerivAt (fun y => threeSphereG₁ a (q.1, y))
      (a / 6 * (-2 / q.2 ^ 2 + 1 / (q.1 + q.2) ^ 2)) q.2 := by
    have e1 := (hasDerivAt_const q.2 (2 : ℝ)).div (hasDerivAt_id q.2) h2.ne'
    have e2 := (hasDerivAt_const q.2 (1 : ℝ)).div ((hasDerivAt_id q.2).const_add q.1) h3
    refine (((e1.sub (hasDerivAt_const q.2 (1 / q.1))).sub e2).const_mul (a / 6)).congr_deriv ?_
    simp only [id]
    ring
  have c2 := (hd _ (contDiffOn_threeSphere a).2).comp_hasDerivAt (f := fun x => (x, q.2)) q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  have c1 := (hd _ (contDiffOn_threeSphere a).1).comp_hasDerivAt (f := fun y => (q.1, y)) q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  rw [planeCurl, c2.unique d2, c1.unique d1]
  ring

/-- **The curl is positive**: the swimmer of three spheres can swim. -/
theorem planeCurl_threeSphere_pos (ha : 0 < a) {q : ℝ × ℝ} (h1 : 0 < q.1) (h2 : 0 < q.2) :
    0 < planeCurl (threeSphereG₁ a) (threeSphereG₂ a) q := by
  rw [planeCurl_threeSphere a h1 h2]
  have h : 1 / (q.1 + q.2) ^ 2 < 1 / q.1 ^ 2 :=
    one_div_lt_one_div_of_lt (pow_pos h1 2) (pow_lt_pow_left₀ (lt_add_of_pos_right _ h2) h1.le
      two_ne_zero)
  have := one_div_pos.2 (pow_pos h2 2)
  exact mul_pos (div_pos ha three_pos) (by linarith)

/-- **The displacement in a rectangular stroke is positive**: first the first arm is lengthened
from `p₁` to `q₁`, then the second from `p₂` to `q₂`, then both are shortened again in the same
order. -/
theorem rectangleCirculation_threeSphere_pos (ha : 0 < a) {p₁ q₁ p₂ q₂ : ℝ} (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) (h₁ : p₁ < q₁) (h₂ : p₂ < q₂) :
    0 < rectangleCirculation (threeSphereG₁ a) (threeSphereG₂ a) p₁ q₁ p₂ q₂ :=
  rectangleCirculation_pos isOpen_arms (contDiffOn_threeSphere a).1 (contDiffOn_threeSphere a).2
    h₁ h₂ (fun _ hq => ⟨hp₁.trans_le hq.1.1, hp₂.trans_le hq.2.1⟩) fun _ hq =>
      planeCurl_threeSphere_pos ha (hp₁.trans_le hq.1.1) (hp₂.trans_le hq.2.1)

private theorem integral_inv_add {c x y : ℝ} (hx : 0 < x + c) (hy : 0 < y + c) :
    ∫ t in x..y, 1 / (t + c) = log (y + c) - log (x + c) := by
  rw [intervalIntegral.integral_comp_add_right (fun t => 1 / t), integral_one_div_of_pos hx hy,
    log_div hy.ne' hx.ne']

/-- **The exact displacement in a rectangular stroke** with the arms between `p₁`, `q₁` and `p₂`,
`q₂`. -/
theorem rectangleCirculation_threeSphere (a : ℝ) {p₁ q₁ p₂ q₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    rectangleCirculation (threeSphereG₁ a) (threeSphereG₂ a) p₁ q₁ p₂ q₂
      = a / 3 * ((q₁ - p₁) * (q₂ - p₂) * (1 / (p₂ * q₂) + 1 / (p₁ * q₁))
        + log ((p₁ + p₂) * (q₁ + q₂) / ((p₁ + q₂) * (q₁ + p₂)))) := by
  have hpos : ∀ x y : ℝ, 0 < x → 0 < y → ∀ t ∈ uIcc x y, 0 < t := fun x y hx hy t ht =>
    lt_of_lt_of_le (lt_min hx hy) ht.1
  have hinv : ∀ x y c : ℝ, 0 < x → 0 < y → 0 ≤ c →
      IntervalIntegrable (fun t => 1 / (t + c)) MeasureTheory.volume x y := fun x y c hx hy hc =>
    (ContinuousOn.div continuousOn_const (by fun_prop) fun t ht =>
      (add_pos_of_pos_of_nonneg (hpos x y hx hy t ht) hc).ne').intervalIntegrable
  have h0 : ∀ x y : ℝ, 0 < x → 0 < y →
      IntervalIntegrable (fun t : ℝ => 1 / t) MeasureTheory.volume x y := fun x y hx hy => by
    simpa only [add_zero] using hinv x y 0 hx hy le_rfl
  have hone : ∀ x y : ℝ, 0 < x → 0 < y → ∫ t in x..y, 1 / t = log y - log x := fun x y hx hy => by
    rw [integral_one_div_of_pos hx hy, log_div hy.ne' hx.ne']
  -- the sides
  have hb : ∀ c : ℝ, 0 < c → ∫ x in p₁..q₁, threeSphereG₁ a (x, c)
      = a / 6 * (2 / c * (q₁ - p₁) - (log q₁ - log p₁)
        - (log (q₁ + c) - log (p₁ + c))) := fun c hc => by
    simp only [threeSphereG₁]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (intervalIntegrable_const.sub (h0 _ _ hp₁ hq₁)) (hinv _ _ _ hp₁ hq₁ hc.le),
      intervalIntegral.integral_sub intervalIntegrable_const (h0 _ _ hp₁ hq₁), hone _ _ hp₁ hq₁,
      integral_inv_add (add_pos hp₁ hc) (add_pos hq₁ hc), intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  have hr : ∀ c : ℝ, 0 < c → ∫ y in p₂..q₂, threeSphereG₂ a (c, y)
      = a / 6 * ((log q₂ - log p₂) - 2 / c * (q₂ - p₂)
        + (log (q₂ + c) - log (p₂ + c))) := fun c hc => by
    simp only [threeSphereG₂, add_comm c]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((h0 _ _ hp₂ hq₂).sub intervalIntegrable_const) (hinv _ _ _ hp₂ hq₂ hc.le),
      intervalIntegral.integral_sub (h0 _ _ hp₂ hq₂) intervalIntegrable_const, hone _ _ hp₂ hq₂,
      integral_inv_add (add_pos hp₂ hc) (add_pos hq₂ hc), intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  rw [rectangleCirculation, hb p₂ hp₂, hb q₂ hq₂, hr q₁ hq₁, hr p₁ hp₁,
    log_div (mul_pos (add_pos hp₁ hp₂) (add_pos hq₁ hq₂)).ne'
      (mul_pos (add_pos hp₁ hq₂) (add_pos hq₁ hp₂)).ne',
    log_mul (add_pos hp₁ hp₂).ne' (add_pos hq₁ hq₂).ne',
    log_mul (add_pos hp₁ hq₂).ne' (add_pos hq₁ hp₂).ne',
    add_comm q₂ q₁, add_comm p₂ q₁, add_comm q₂ p₁, add_comm p₂ p₁]
  have := hp₁.ne'
  have := hp₂.ne'
  have := hq₁.ne'
  have := hq₂.ne'
  field_simp
  ring

end PhysicsMath.StatisticalMechanics.ActiveMatter
