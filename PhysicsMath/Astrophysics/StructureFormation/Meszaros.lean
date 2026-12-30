module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Astrophysics.StructureFormation.Shell
public import PhysicsMath.Mathematics.InverseOnOpen
public import PhysicsMath.Relativity.Cosmology.HubbleRate

/-!
# No growth before matter dominates

A flat universe with matter and radiation: `ε = E (y⁻³ + y⁻⁴)` and `p = E y⁻⁴/3`, where
`y = a/a_eq` and `E` is the energy density of matter at equality. A perturbation of the matter in
smooth radiation obeys `δ'' + 2 H δ' = (κ/2) ε_m δ` (the growth equation of a shell, `Shell.lean`,
with `4π G ρ_m` written with `x⁰ = c · time`). With `y` as the variable this is Mészáros' equation

`δ_yy + (2 + 3y)/(2y(1+y)) δ_y - 3/(2y(1+y)) δ = 0`,

solved by `δ = 1 + 3y/2`: until equality, `y = 1`, the perturbation grows by a factor of at most
`5/2`.

## Physical assumptions
- Einstein's equation, through `FriedmannEquations`.
- The motion of a shell in Newtonian gravity, for the perturbation of the matter.

## Inputs
Matter and radiation with `p = ε_r/3`, each conserved by itself, and radiation that is not perturbed
(it is smooth on the scales considered).

## Main definitions
- `meszarosOperator`
- `matterRadiationScaleFactor`: the exact solution

## Main results
- `satisfiesEinsteinEquation_matterRadiation`
- `isGrowthSolution_iff_meszaros`
- `isGrowthSolution_matterRadiation`: `δ = 1 + 3y/2`

## References
- P. Meszaros, *The behaviour of point masses in an expanding cosmological substratum*,
  Astron. Astrophys. 37, 225 (1974)
-/

@[expose] public section

open Set Real Filter Function PhysicsMath.Mathematics
open PhysicsMath.Relativity.General PhysicsMath.Relativity.Cosmology
open scoped Topology ContDiff

namespace PhysicsMath.Astrophysics.StructureFormation

/-- The left side of **Mészáros' equation** for `D(y)` with the derivatives `D'` and `D''`. -/
noncomputable def meszarosOperator (D D' D'' : ℝ → ℝ) (y : ℝ) : ℝ :=
  D'' y + (2 + 3 * y) / (2 * y * (1 + y)) * D' y - 3 / (2 * y * (1 + y)) * D y

/-- `D = 1 + 3y/2` solves Mészáros' equation. -/
theorem meszarosOperator_one_add (y : ℝ) :
    meszarosOperator (fun y => 1 + 3 * y / 2) (fun _ => 3 / 2) (fun _ => 0) y = 0 := by
  unfold meszarosOperator
  ring

variable {a : ScaleFactor} {κ E aeq : ℝ} {D D' D'' : ℝ → ℝ} {s : Set ℝ}

/-- **The growth equation in a universe of matter and radiation is Mészáros' equation** in the
variable `y = a/a_eq`. -/
theorem isGrowthSolution_iff_meszaros
    (hF : ∀ t ∈ s, FriedmannEquations a 0 0 κ
      (fun t => E * ((a.toFun t / aeq) ^ 3)⁻¹ + E * ((a.toFun t / aeq) ^ 4)⁻¹)
      (fun t => E * ((a.toFun t / aeq) ^ 4)⁻¹ / 3) t)
    (hsa : s ⊆ a.times) (hκE : 0 < κ * E) (haeq : 0 < aeq)
    (hD : ∀ u, 0 < u → HasDerivAt D (D' u) u) (hD' : ∀ u, 0 < u → HasDerivAt D' (D'' u) u) :
    IsGrowthSolution (hubbleRate a) (fun t => κ / 2 * (E * ((a.toFun t / aeq) ^ 3)⁻¹))
        (fun t => D (a.toFun t / aeq))
        (fun t => D' (a.toFun t / aeq) * (deriv a.toFun t / aeq)) s
      ↔ ∀ t ∈ s, meszarosOperator D D' D'' (a.toFun t / aeq) = 0 := by
  refine forall₂_congr fun t ht => ?_
  have ht' := hsa ht
  have ha := a.pos t ht'
  have hy : 0 < a.toFun t / aeq := div_pos ha haeq
  have h1 := (hD _ hy).comp t ((a.hasDerivAt ht').div_const aeq)
  have h2 : HasDerivAt (fun t => D' (a.toFun t / aeq) * (deriv a.toFun t / aeq))
      (D'' (a.toFun t / aeq) * (deriv a.toFun t / aeq) * (deriv a.toFun t / aeq)
        + D' (a.toFun t / aeq) * (deriv (deriv a.toFun) t / aeq)) t :=
    ((hD' _ hy).comp t ((a.hasDerivAt ht').div_const aeq)).fun_mul
      ((a.hasDerivAt_deriv ht').div_const aeq)
  -- the two Friedmann equations in terms of `y`
  set y := a.toFun t / aeq with hydef
  have hay : a.toFun t = aeq * y := by rw [hydef]; field_simp
  have hfirst := (hF t ht).first
  have hacc := (hF t ht).acceleration
  simp only [← hydef, add_zero, sub_zero, zero_div] at hfirst hacc
  have hv2 : deriv a.toFun t ^ 2 = κ * E * (aeq * y) ^ 2 * ((y ^ 3)⁻¹ + (y ^ 4)⁻¹) / 3 := by
    rw [hay] at hfirst
    have := haeq.ne'
    have := hy.ne'
    field_simp at hfirst ⊢
    linear_combination hfirst
  have hdd : deriv (deriv a.toFun) t
      = -(κ * E * ((y ^ 3)⁻¹ + 2 * (y ^ 4)⁻¹)) / 6 * (aeq * y) := by
    rw [div_eq_iff (a.ne_zero ht'), hay] at hacc
    rw [hacc]
    ring
  have hid : D'' y * (deriv a.toFun t / aeq) * (deriv a.toFun t / aeq)
        + D' y * (deriv (deriv a.toFun) t / aeq)
      - (κ / 2 * (E * (y ^ 3)⁻¹) * D y
        - 2 * hubbleRate a t * (D' y * (deriv a.toFun t / aeq)))
      = κ * E * (1 + y) / (3 * y ^ 2) * meszarosOperator D D' D'' y := by
    have e : D'' y * (deriv a.toFun t / aeq) * (deriv a.toFun t / aeq)
          + D' y * (deriv (deriv a.toFun) t / aeq)
        - (κ / 2 * (E * (y ^ 3)⁻¹) * D y
          - 2 * hubbleRate a t * (D' y * (deriv a.toFun t / aeq)))
        = D'' y * deriv a.toFun t ^ 2 / aeq ^ 2
          + D' y * (deriv (deriv a.toFun) t / aeq + 2 * deriv a.toFun t ^ 2 / (aeq * (aeq * y)))
          - κ / 2 * (E * (y ^ 3)⁻¹) * D y := by
      rw [hubbleRate, hay]
      ring
    rw [e, hv2, hdd, meszarosOperator]
    have := haeq.ne'
    have := hy.ne'
    have h1y : (1 + y) ≠ 0 := by positivity
    field_simp
    ring
  have hc : κ * E * (1 + y) / (3 * y ^ 2) ≠ 0 :=
    (div_pos (mul_pos hκE (by positivity)) (by positivity)).ne'
  constructor
  · rintro ⟨-, h⟩
    have h3 := h2.unique h
    rw [← h3, sub_self] at hid
    exact (mul_eq_zero.1 hid.symm).resolve_left hc
  · intro h
    rw [h, mul_zero, sub_eq_zero] at hid
    exact ⟨h1, h2.congr_deriv hid⟩

/-! ### The universe of matter and radiation -/

/-- The time `x⁰` at which `y = a/a_eq` has a given value:
`x⁰ = 2 ((y - 2) √(1 + y) + 2)/(3 √K)`. -/
noncomputable def matterRadiationTime (K y : ℝ) : ℝ := 2 * ((y - 2) * √(1 + y) + 2) / (3 * √K)

variable {K : ℝ}

private theorem hasDerivAt_matterRadiationTime (hK : 0 < K) {y : ℝ} (hy : -1 < y) :
    HasDerivAt (matterRadiationTime K) (y / (√K * √(1 + y))) y := by
  have h1 : 0 < 1 + y := by linarith
  have hs : HasDerivAt (fun y => √(1 + y)) (1 / (2 * √(1 + y))) y :=
    ((hasDerivAt_id y).const_add 1).sqrt h1.ne'
  refine (((((hasDerivAt_id y).sub_const 2).fun_mul hs).add_const 2).const_mul 2).div_const
    (3 * √K) |>.congr_deriv ?_
  have h2 := (sqrt_pos.2 h1).ne'
  have h3 := (sqrt_pos.2 hK).ne'
  have h4 := sq_sqrt h1.le
  simp only [id_eq, one_mul]
  field_simp
  linear_combination 2 * h4

/-- `matterRadiationTime` is smooth and increasing for `y > 0`. -/
theorem matterRadiationTime_properties (hK : 0 < K) :
    ContDiffOn ℝ ∞ (matterRadiationTime K) (Ioi 0) ∧ InjOn (matterRadiationTime K) (Ioi 0) ∧
      ∀ y ∈ Ioi (0 : ℝ), deriv (matterRadiationTime K) y ≠ 0 := by
  have hm : ∀ y ∈ Ioi (0 : ℝ), -1 < y := fun y (hy : 0 < y) => by linarith
  have hsmooth : ContDiffOn ℝ ∞ (matterRadiationTime K) (Ioi 0) := by
    intro y hy
    have h1 : 1 + y ≠ 0 := by
      have := hm y hy
      linarith
    exact (((contDiffAt_const.mul (((contDiffAt_id.sub contDiffAt_const).mul
      ((contDiffAt_const.add contDiffAt_id).sqrt h1)).add contDiffAt_const)).div_const
        _)).contDiffWithinAt
  have hpos : ∀ y ∈ Ioi (0 : ℝ), 0 < y / (√K * √(1 + y)) := fun y (hy : 0 < y) =>
    div_pos hy (mul_pos (sqrt_pos.2 hK) (sqrt_pos.2 (by linarith)))
  have hmono : StrictMonoOn (matterRadiationTime K) (Ioi 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0) hsmooth.continuousOn
      (fun y hy => (hasDerivAt_matterRadiationTime hK
        (hm y (interior_subset hy))).hasDerivWithinAt)
      fun y hy => hpos y (interior_subset hy)
  refine ⟨hsmooth, hmono.injOn, fun y hy => ?_⟩
  rw [(hasDerivAt_matterRadiationTime hK (hm y hy)).deriv]
  exact (hpos y hy).ne'

/-- The **scale factor of a flat universe of matter and radiation**, `y = a/a_eq` with
`y'² = K (1 + y)/y²`, as the inverse of `matterRadiationTime`. -/
noncomputable def matterRadiationScaleFactor (K : ℝ) (hK : 0 < K) : ScaleFactor where
  times := matterRadiationTime K '' Ioi 0
  isOpen_times :=
    have h := matterRadiationTime_properties hK
    isOpen_image_of_hasStrictDerivAt isOpen_Ioi
      (fun y hy => (h.1.contDiffAt (isOpen_Ioi.mem_nhds hy)).hasStrictDerivAt_deriv (by simp)) h.2.2
  toFun := invFunOn (matterRadiationTime K) (Ioi 0)
  smooth :=
    have h := matterRadiationTime_properties hK
    contDiffOn_invFunOn isOpen_Ioi h.2.1 h.1 h.2.2
  pos _ ht := invFunOn_mem ht

private theorem hasDerivAt_matterRadiationScaleFactor (hK : 0 < K) {t : ℝ}
    (ht : t ∈ (matterRadiationScaleFactor K hK).times) :
    let y := (matterRadiationScaleFactor K hK).toFun t
    HasDerivAt (matterRadiationScaleFactor K hK).toFun (√K * √(1 + y) / y) t := by
  intro y
  have h := matterRadiationTime_properties hK
  have hy : 0 < y := (matterRadiationScaleFactor K hK).pos t ht
  have h1 := hasDerivAt_invFunOn isOpen_Ioi h.2.1
    (fun y hy => (h.1.contDiffAt (isOpen_Ioi.mem_nhds hy)).hasStrictDerivAt_deriv (by simp))
    h.2.2 ht
  refine h1.congr_deriv ?_
  change (deriv (matterRadiationTime K) y)⁻¹ = _
  rw [(hasDerivAt_matterRadiationTime hK (by linarith)).deriv, inv_div]

/-- **The universe of matter and radiation solves Einstein's equation**, with `a_eq = 1` and the
energy density `E` of matter at equality, `K = κ E/3`. -/
theorem satisfiesEinsteinEquation_matterRadiation (hK : 0 < κ * E / 3) :
    let a := matterRadiationScaleFactor (κ * E / 3) hK
    SatisfiesEinsteinEquation (flrwMetric a 0) 0 κ (comovingFluid a 0
      (fun t => E * (a.toFun t ^ 3)⁻¹ + E * (a.toFun t ^ 4)⁻¹)
      (fun t => E * (a.toFun t ^ 4)⁻¹ / 3)) := by
  intro a
  refine satisfiesEinsteinEquation_flrwMetric_iff.2 fun t ht => ?_
  set K := κ * E / 3 with hKdef
  have hy : 0 < a.toFun t := a.pos t ht
  have h1y : 0 < 1 + a.toFun t := by linarith
  have hd : deriv a.toFun t = √K * √(1 + a.toFun t) / a.toFun t :=
    (hasDerivAt_matterRadiationScaleFactor hK ht).deriv
  -- the second derivative, from the first
  have hdd : deriv (deriv a.toFun) t = -(K * (a.toFun t + 2)) / (2 * a.toFun t ^ 3) := by
    have heq : deriv a.toFun =ᶠ[𝓝 t] fun s => √K * √(1 + a.toFun s) / a.toFun s :=
      eventuallyEq_of_mem (a.isOpen_times.mem_nhds ht) fun s hs =>
        (hasDerivAt_matterRadiationScaleFactor hK hs).deriv
    have h := ((((a.hasDerivAt ht).const_add 1).sqrt h1y.ne').const_mul √K).fun_div
      (a.hasDerivAt ht) hy.ne'
    rw [(h.congr_of_eventuallyEq heq).deriv, hd]
    have hs := (sqrt_pos.2 h1y).ne'
    have h2 := sq_sqrt h1y.le
    have h3 := sq_sqrt hK.le
    have := hy.ne'
    field_simp
    rw [h2, h3]
    ring
  have hE : κ * E = 3 * K := by rw [hKdef]; ring
  have hd2 : deriv a.toFun t ^ 2 = K * (1 + a.toFun t) / a.toFun t ^ 2 := by
    rw [hd, div_pow, mul_pow, sq_sqrt hK.le, sq_sqrt h1y.le]
  have := hy.ne'
  constructor
  · have e : κ * (E * (a.toFun t ^ 3)⁻¹ + E * (a.toFun t ^ 4)⁻¹)
        = 3 * K * ((a.toFun t ^ 3)⁻¹ + (a.toFun t ^ 4)⁻¹) := by
      rw [← hE]
      ring
    rw [hd2, e]
    field_simp
    ring
  · have e : κ * (E * (a.toFun t ^ 4)⁻¹ / 3) = K * (a.toFun t ^ 4)⁻¹ := by
      rw [hKdef]
      ring
    rw [hd2, hdd, e]
    field_simp
    ring

/-- **The growing perturbation of the matter and radiation era**, `δ = 1 + 3y/2`, solves the growth
equation in this universe. -/
theorem isGrowthSolution_matterRadiation (hK : 0 < κ * E / 3) :
    let a := matterRadiationScaleFactor (κ * E / 3) hK
    IsGrowthSolution (hubbleRate a) (fun t => κ / 2 * (E * (a.toFun t ^ 3)⁻¹))
      (fun t => 1 + 3 * a.toFun t / 2) (fun t => 3 / 2 * deriv a.toFun t) a.times := by
  intro a
  have hF := satisfiesEinsteinEquation_flrwMetric_iff.1
    (satisfiesEinsteinEquation_matterRadiation hK)
  have h := (isGrowthSolution_iff_meszaros (a := a) (κ := κ) (E := E) (aeq := 1) (s := a.times)
    (D := fun y => 1 + 3 * y / 2) (D' := fun _ => 3 / 2) (D'' := fun _ => 0)
    (by simpa only [div_one] using hF) subset_rfl (by linarith) one_pos
    (fun u _ => by
      simpa using (((hasDerivAt_id u).const_mul 3).div_const 2).const_add 1)
    (fun u _ => hasDerivAt_const u _)).2 fun t _ => meszarosOperator_one_add _
  simpa only [div_one] using h

end PhysicsMath.Astrophysics.StructureFormation
