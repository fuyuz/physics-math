module

public import PhysicsMath.Mathematics.SphericalWave
public import PhysicsMath.Mathematics.RadialDerivative
public import PhysicsMath.Mathematics.ProductRule
public import PhysicsMath.Elasticity.Statics.Basic

/-!
# A hollow sphere under pressure (Lamé)

The radial equilibria `u = g(r) x` of an elastic body are `g = A + B/r³`, that is
`u_r = A r + B/r²`. With the pressure `p` inside a hollow sphere of the radii `a < b` and none
outside, the hoop stress at the inner wall is `p (2a³ + b³)/(2 (b³ - a³))`. It is never below
`p/2`: however thick the wall, the material must bear half the pressure as a tension.

## Physical assumptions
- Linear isotropic elasticity (`Linear/Postulates.lean`).

## Main definitions
- `radius x`, `radialDisp g`

## Main results
- `isEquilibriumAt_radialDisp_iff`: `g'' + 4 g'/r = 0`
- `exists_eq_of_isEquilibriumAt_radialDisp`: `g = A + B/r³`
- `stress_lame`, `lame_pressure`, `half_le_lame_hoop`

## Not covered
Equilibria that are not radial, and yielding.

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §7
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.Elasticity.Linear
open scoped Topology

namespace PhysicsMath.Elasticity.Statics

variable {g : ℝ → ℝ} {lam mu a b p A B : ℝ} {x : Event}

/-- The distance `√(x₁² + x₂² + x₃²)` of an event from the origin of space. -/
noncomputable def radius (x : Event) : ℝ := PhysicsMath.Mathematics.radius (Fin.tail x)

/-- The **radial displacement** `u = g(r) x`. -/
noncomputable def radialDisp (g : ℝ → ℝ) : VectorField :=
  fun x i => g (radius x) * x i.succ

/-- `r² = x₁² + x₂² + x₃²`. -/
theorem radius_sq (x : Event) : radius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [radius, PhysicsMath.Mathematics.radius_sq, radiusSq, Fin.sum_univ_three]
  rfl

theorem contDiffAt_radius (hx : 0 < radius x) {n : WithTop ℕ∞} : ContDiffAt ℝ n radius x :=
  contDiffAt_radius_tail fun h => hx.ne' (by rw [radius, h, radius_zero])

private theorem differentiableAt_radius (hx : 0 < radius x) : DifferentiableAt ℝ radius x :=
  differentiableAt_radius_tail hx.ne'

/-- `∂_j f(r) = f'(r) x_j / r`. -/
theorem partialDeriv_comp_radius {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' (radius x))
    (hx : 0 < radius x) (j : Fin 3) :
    partialDeriv j.succ (fun y => f (radius y)) x = f' * (x j.succ / radius x) :=
  partialDeriv_comp_radius_tail hf hx.ne' j

/-- `∂_j (f(r) x_i) = f'(r)/r x_j x_i + f(r) δ_ij`. -/
private theorem partialDeriv_radial {f : ℝ → ℝ} (hx : 0 < radius x)
    (hf : DifferentiableAt ℝ f (radius x)) (i j : Fin 3) :
    partialDeriv j.succ (fun y => f (radius y) * y i.succ) x
      = deriv f (radius x) / radius x * (x j.succ * x i.succ)
        + f (radius x) * if i = j then 1 else 0 := by
  have hr : DifferentiableAt ℝ (fun y => f (radius y)) x :=
    hf.comp x (differentiableAt_radius hx)
  rw [partialDeriv_mul hr (differentiableAt_apply i.succ x),
    partialDeriv_comp_radius hf.hasDerivAt hx, partialDeriv_coord, Pi.single_apply]
  simp only [Fin.succ_inj]
  ring

private theorem eventually_radius {P : ℝ → Prop} (hx : 0 < radius x)
    (h : ∀ᶠ r in 𝓝 (radius x), P r) : ∀ᶠ y in 𝓝 x, P (radius y) ∧ 0 < radius y := by
  have hc := (differentiableAt_radius hx).continuousAt
  exact (hc.eventually h).and (hc.eventually (lt_mem_nhds hx))

/-- The displacement gradient of a radial displacement. -/
private theorem gradient_radialDisp (hx : 0 < radius x) (hg : DifferentiableAt ℝ g (radius x))
    (i j : Fin 3) :
    gradient (radialDisp g) x i j
      = deriv g (radius x) / radius x * (x j.succ * x i.succ)
        + g (radius x) * if i = j then 1 else 0 :=
  partialDeriv_radial hx hg i j

private theorem spatialDiv_radialDisp (hx : 0 < radius x) (hg : DifferentiableAt ℝ g (radius x)) :
    spatialDiv (radialDisp g) x = radius x * deriv g (radius x) + 3 * g (radius x) := by
  rw [← trace_gradient, Matrix.trace_fin_three]
  simp only [gradient_radialDisp hx hg, ↓reduceIte, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl]
  have h := radius_sq x
  have hr := hx.ne'
  field_simp
  linear_combination -(deriv g (radius x)) * h

private theorem partialDeriv_spatialDiv_radialDisp (hx : 0 < radius x)
    (hg : ContDiffAt ℝ 2 g (radius x)) (i : Fin 3) :
    partialDeriv i.succ (spatialDiv (radialDisp g)) x
      = (radius x * deriv (deriv g) (radius x) + 4 * deriv g (radius x)) / radius x
        * x i.succ := by
  set r := radius x with hr
  have hr0 := hx.ne'
  have hev : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ g s :=
    (hg.eventually (by simp)).mono fun s hs => hs.differentiableAt two_ne_zero
  have hg1 : DifferentiableAt ℝ g r := hg.differentiableAt two_ne_zero
  have hg2 : DifferentiableAt ℝ (deriv g) r :=
    (hg.derivWithin (m := 1) (by norm_num) |>.differentiableAt one_ne_zero)
  -- the divergence near `x`
  have hdiv : spatialDiv (radialDisp g)
      =ᶠ[𝓝 x] fun y => (fun s => s * deriv g s + 3 * g s) (radius y) := by
    refine (eventually_radius hx hev).mono fun y hy => ?_
    exact spatialDiv_radialDisp hy.2 hy.1
  have hdd : HasDerivAt (fun s => s * deriv g s + 3 * g s)
      (r * deriv (deriv g) r + 4 * deriv g r) r := by
    refine (((hasDerivAt_id r).mul hg2.hasDerivAt).add (hg1.hasDerivAt.const_mul 3)).congr_deriv ?_
    simp only [id]
    ring
  have e : partialDeriv i.succ (spatialDiv (radialDisp g)) x
      = partialDeriv i.succ (fun y => (fun s => s * deriv g s + 3 * g s) (radius y)) x := by
    rw [partialDeriv, partialDeriv, hdiv.fderiv_eq]
  rw [e, partialDeriv_comp_radius hdd hx, ← hr]
  ring

private theorem spatialLaplacian_radialDisp (hx : 0 < radius x)
    (hg : ContDiffAt ℝ 2 g (radius x)) (i : Fin 3) :
    spatialLaplacian (fun y => radialDisp g y i) x
      = (radius x * deriv (fun s => deriv g s / s) (radius x)
        + 5 * (deriv g (radius x) / radius x)) * x i.succ := by
  set r := radius x with hr
  have hr0 := hx.ne'
  have hev : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ g s :=
    (hg.eventually (by simp)).mono fun s hs => hs.differentiableAt two_ne_zero
  have hg1 : DifferentiableAt ℝ g r := hg.differentiableAt two_ne_zero
  have hg2 : DifferentiableAt ℝ (deriv g) r :=
    (hg.derivWithin (m := 1) (by norm_num) |>.differentiableAt one_ne_zero)
  set q : ℝ → ℝ := fun s => deriv g s / s with hq
  have hqd : DifferentiableAt ℝ q r := hg2.div differentiableAt_id hr0
  change _ = (r * deriv q r + 5 * q r) * x i.succ
  -- the second derivatives
  have hfirst : ∀ j : Fin 3, partialDeriv j.succ (fun y => radialDisp g y i)
      =ᶠ[𝓝 x] fun y => q (radius y) * y i.succ * y j.succ
        + g (radius y) * if i = j then 1 else 0 := by
    intro j
    refine (eventually_radius hx hev).mono fun y hy => ?_
    refine (partialDeriv_radial hy.2 hy.1 i j).trans ?_
    simp only [hq]
    ring
  have hrad := differentiableAt_radius hx
  have hcoord : ∀ k : Fin 4, DifferentiableAt ℝ (fun y : Event => y k) x := fun k =>
    differentiableAt_apply k x
  have hqr : DifferentiableAt ℝ (fun y => q (radius y)) x :=
      DifferentiableAt.comp x (show DifferentiableAt ℝ q (radius x) from hqd) hrad
  have hA : DifferentiableAt ℝ (fun y => q (radius y) * y i.succ) x := hqr.mul (hcoord _)
  have hsecond : ∀ j : Fin 3,
      partialDeriv j.succ (partialDeriv j.succ fun y => radialDisp g y i) x
        = deriv q r / r * x i.succ * x j.succ ^ 2 + q r * x i.succ
          + 2 * q r * x j.succ * if i = j then 1 else 0 := by
    intro j
    have h1 : partialDeriv j.succ (partialDeriv j.succ fun y => radialDisp g y i) x
        = partialDeriv j.succ (fun y => q (radius y) * y i.succ * y j.succ
          + g (radius y) * if i = j then 1 else 0) x := by
      rw [partialDeriv, partialDeriv, (hfirst j).fderiv_eq]
    have hB : DifferentiableAt ℝ (fun y => q (radius y) * y i.succ * y j.succ) x :=
      hA.mul (hcoord _)
    have hC : DifferentiableAt ℝ (fun y => g (radius y)) x :=
        DifferentiableAt.comp x (show DifferentiableAt ℝ g (radius x) from hg1) hrad
    have h3 : partialDeriv j.succ (fun y => g (radius y)) x = q r * x j.succ := by
      rw [partialDeriv_comp_radius hg1.hasDerivAt hx, ← hr, hq]
      ring
    rw [h1, partialDeriv_add hB (hC.mul_const _), partialDeriv_mul hA (hcoord _),
      partialDeriv_coord, Pi.single_eq_same, partialDeriv_radial hx hqd,
      partialDeriv_mul hC (differentiableAt_const _), h3, partialDeriv_const, ← hr]
    split_ifs <;> ring
  have h := radius_sq x
  rw [← hr] at h
  have hsum : ∑ j : Fin 3, x j.succ ^ 2 = r ^ 2 := by
    rw [h, Fin.sum_univ_three]
    rfl
  have hδ : ∑ j : Fin 3, 2 * q r * x j.succ * (if i = j then (1 : ℝ) else 0)
      = 2 * q r * x i.succ := by
    simp
  rw [spatialLaplacian]
  simp only [hsecond]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hδ, ← Finset.mul_sum, hsum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **The force on a radial displacement** is `(lam + 2 mu)(g'' + 4 g'/r) x`. -/
private theorem force_radialDisp (hx : 0 < radius x) (hg : ContDiffAt ℝ 2 g (radius x))
    (i : Fin 3) :
    (lam + mu) * partialDeriv i.succ (spatialDiv (radialDisp g)) x
        + mu * spatialLaplacian (fun y => radialDisp g y i) x
      = (lam + 2 * mu) * (deriv (deriv g) (radius x) + 4 * deriv g (radius x) / radius x)
        * x i.succ := by
  have hr0 := hx.ne'
  have hg2 : DifferentiableAt ℝ (deriv g) (radius x) :=
    (hg.derivWithin (m := 1) (by norm_num) |>.differentiableAt one_ne_zero)
  have hq' : deriv (fun s => deriv g s / s) (radius x)
      = deriv (deriv g) (radius x) / radius x - deriv g (radius x) / radius x ^ 2 := by
    rw [deriv_fun_div hg2 differentiableAt_fun_id hr0, deriv_id'']
    field_simp
  rw [partialDeriv_spatialDiv_radialDisp hx hg, spatialLaplacian_radialDisp hx hg, hq']
  field_simp
  ring

/-- **The radial equilibria**: `g(r) x` is in equilibrium at `x` iff `g'' + 4 g'/r = 0`. -/
theorem isEquilibriumAt_radialDisp_iff (h : lam + 2 * mu ≠ 0) (hx : 0 < radius x)
    (hg : ContDiffAt ℝ 2 g (radius x)) :
    IsEquilibriumAt lam mu (radialDisp g) x
      ↔ deriv (deriv g) (radius x) + 4 * deriv g (radius x) / radius x = 0 := by
  have hreg : ContDiffAt ℝ 2 (radialDisp g) x := by
    refine contDiffAt_pi.2 fun i => ?_
    exact (hg.comp x (contDiffAt_radius hx)).mul
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i.succ).contDiffAt
  constructor
  · intro e
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, x i.succ ≠ 0 := by
      by_contra hall
      push Not at hall
      have e : Fin.tail x = 0 := funext hall
      rw [radius, e, radius_zero] at hx
      exact hx.false
    have h1 := (force_radialDisp (lam := lam) (mu := mu) hx hg i).symm.trans (e.eq i)
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hi)).resolve_left h
  · intro e
    refine ⟨hreg, fun i => ?_⟩
    rw [force_radialDisp hx hg, e, mul_zero, zero_mul]

private theorem radius_axis {r : ℝ} (hr : 0 ≤ r) : radius ![0, r, 0, 0] = r := by
  rw [radius, PhysicsMath.Mathematics.radius, radiusSq, Fin.sum_univ_three]
  simp [Fin.tail, Real.sqrt_sq hr]

/-- **The general radial equilibrium** of a spherical shell: `g = A + B/r³`, that is
`u_r = A r + B/r²`. -/
theorem exists_eq_of_isEquilibriumAt_radialDisp (h : lam + 2 * mu ≠ 0) (ha : 0 ≤ a)
    (hg : ContDiffOn ℝ 2 g (Ioo a b))
    (heq : ∀ x : Event, radius x ∈ Ioo a b → IsEquilibriumAt lam mu (radialDisp g) x) :
    ∃ A B : ℝ, ∀ r ∈ Ioo a b, g r = A + B / r ^ 3 := by
  have hat : ∀ r ∈ Ioo a b, ContDiffAt ℝ 2 g r := fun r hr =>
    hg.contDiffAt (isOpen_Ioo.mem_nhds hr)
  have hpos : ∀ r ∈ Ioo a b, 0 < r := fun r hr => ha.trans_lt hr.1
  have hode : ∀ r ∈ Ioo a b, deriv (deriv g) r + 4 * deriv g r / r = 0 := by
    intro r hr
    have hr' := radius_axis (hpos r hr).le
    have e := (isEquilibriumAt_radialDisp_iff (g := g) h (x := ![0, r, 0, 0])
      (by rw [hr']; exact hpos r hr) (by rw [hr']; exact hat r hr)).1 (heq _ (by rwa [hr']))
    rwa [hr'] at e
  -- `r⁴ g'` is constant
  have h1 : ∀ r ∈ Ioo a b, HasDerivAt (fun r => r ^ 4 * deriv g r) 0 r := by
    intro r hr
    have hg2 : DifferentiableAt ℝ (deriv g) r :=
      ((hat r hr).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
    refine ((hasDerivAt_pow 4 r).mul hg2.hasDerivAt).congr_deriv ?_
    have e := hode r hr
    have hr0 := (hpos r hr).ne'
    field_simp at e
    push_cast
    linear_combination r ^ 3 * e
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (h1 r hr).differentiableAt.differentiableWithinAt) fun r hr => (h1 r hr).deriv
  have h2 : ∀ r ∈ Ioo a b, HasDerivAt (fun r => g r + C / 3 * (r ^ 3)⁻¹) 0 r := by
    intro r hr
    have hr0 := (hpos r hr).ne'
    refine (((hat r hr).differentiableAt two_ne_zero).hasDerivAt.add
      (((hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr0)).const_mul (C / 3))).congr_deriv ?_
    rw [← hC r hr]
    push_cast
    field_simp
    ring
  obtain ⟨A, hA⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (h2 r hr).differentiableAt.differentiableWithinAt) fun r hr => (h2 r hr).deriv
  refine ⟨A, -(C / 3), fun r hr => ?_⟩
  rw [← hA r hr]
  ring

/-- The stresses of `g = A + B/r³`. -/
theorem stress_lame (hx : 0 < radius x) (lam mu A B : ℝ) (i j : Fin 3) :
    stress lam mu (radialDisp fun r => A + B / r ^ 3) x i j
      = ((3 * lam + 2 * mu) * A + 2 * mu * B / radius x ^ 3) * (if i = j then 1 else 0)
        - 6 * mu * B / radius x ^ 5 * (x i.succ * x j.succ) := by
  have hr := hx.ne'
  have hd : HasDerivAt (fun r => A + B / r ^ 3) (-(3 * B / radius x ^ 4)) (radius x) := by
    refine (((hasDerivAt_const (radius x) B).div (hasDerivAt_pow 3 (radius x))
      (pow_ne_zero 3 hr)).const_add A).congr_deriv ?_
    push_cast
    field_simp
    ring
  have htr : (gradient (radialDisp fun r => A + B / r ^ 3) x).trace = 3 * A := by
    rw [trace_gradient, spatialDiv_radialDisp hx hd.differentiableAt, hd.deriv]
    field_simp
    ring
  simp only [stress, isotropicStress, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul, htr, gradient_radialDisp hx hd.differentiableAt, hd.deriv, Matrix.one_apply,
    eq_comm (a := j) (b := i)]
  split_ifs <;> field_simp <;> ring

/-- The traction on the sphere of radius `r` and the hoop stress of `g = A + B/r³`. -/
private theorem stress_lame_apply (hx : 0 < radius x) (lam mu A B : ℝ) (t : Fin 3 → ℝ)
    (i : Fin 3) :
    ∑ j, stress lam mu (radialDisp fun r => A + B / r ^ 3) x i j * t j
      = ((3 * lam + 2 * mu) * A + 2 * mu * B / radius x ^ 3) * t i
        - 6 * mu * B / radius x ^ 5 * x i.succ * ∑ j, x j.succ * t j := by
  simp only [stress_lame hx, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · simp [mul_ite, ite_mul]
  · exact Finset.sum_congr rfl fun j _ => by ring

/-- **A hollow sphere under pressure**: with `A = p a³/((3 lam + 2 mu)(b³ - a³))` and
`B = p a³ b³/(4 mu (b³ - a³))`, the traction is `-p n` on the inner wall `r = a`, it vanishes on
the outer wall `r = b`, and at the inner wall the hoop stress on a tangent `t` is
`p (2a³ + b³)/(2 (b³ - a³))`. -/
theorem lame_pressure (hmu : mu ≠ 0) (hk : 3 * lam + 2 * mu ≠ 0) (ha : 0 < a) (hab : a < b)
    (p : ℝ) :
    let u := radialDisp fun r => p * a ^ 3 / ((3 * lam + 2 * mu) * (b ^ 3 - a ^ 3))
      + p * a ^ 3 * b ^ 3 / (4 * mu * (b ^ 3 - a ^ 3)) / r ^ 3
    (∀ x, radius x = a → ∀ i : Fin 3,
        ∑ j, stress lam mu u x i j * (x j.succ / a) = -p * (x i.succ / a)) ∧
      (∀ x, radius x = b → ∀ i : Fin 3, ∑ j, stress lam mu u x i j * (x j.succ / b) = 0) ∧
      ∀ x, radius x = a → ∀ t : Fin 3 → ℝ, ∑ j, x j.succ * t j = 0 → ∀ i,
        ∑ j, stress lam mu u x i j * t j
          = p * (2 * a ^ 3 + b ^ 3) / (2 * (b ^ 3 - a ^ 3)) * t i := by
  intro u
  have hb : 0 < b := ha.trans hab
  have hd : b ^ 3 - a ^ 3 ≠ 0 := (sub_pos.2 (pow_lt_pow_left₀ hab ha.le three_ne_zero)).ne'
  have hsq : ∀ x : Event, ∑ j : Fin 3, x j.succ * x j.succ = radius x ^ 2 := fun x => by
    rw [radius_sq, Fin.sum_univ_three]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl, sq]
  have hrad : ∀ x : Event, ∀ r : ℝ, radius x = r → 0 < r → ∀ i : Fin 3,
      ∑ j, stress lam mu u x i j * (x j.succ / r)
        = ((3 * lam + 2 * mu) * (p * a ^ 3 / ((3 * lam + 2 * mu) * (b ^ 3 - a ^ 3)))
          - 4 * mu * (p * a ^ 3 * b ^ 3 / (4 * mu * (b ^ 3 - a ^ 3))) / r ^ 3)
            * (x i.succ / r) := by
    intro x r hx hr i
    have h1 : ∑ j : Fin 3, x j.succ * (x j.succ / r) = r := by
      simp only [mul_div_assoc', ← Finset.sum_div, hsq, hx]
      field_simp
    have h2 := stress_lame_apply (hx.symm ▸ hr) lam mu
      (p * a ^ 3 / ((3 * lam + 2 * mu) * (b ^ 3 - a ^ 3)))
      (p * a ^ 3 * b ^ 3 / (4 * mu * (b ^ 3 - a ^ 3))) (fun j => x j.succ / r) i
    rw [h1, hx] at h2
    refine h2.trans ?_
    field_simp
    ring
  refine ⟨fun x hx i => ?_, fun x hx i => ?_, fun x hx t ht i => ?_⟩
  · rw [hrad x a hx ha i]
    congr 1
    field_simp
    ring
  · rw [hrad x b hx hb i]
    have : (3 * lam + 2 * mu) * (p * a ^ 3 / ((3 * lam + 2 * mu) * (b ^ 3 - a ^ 3)))
        - 4 * mu * (p * a ^ 3 * b ^ 3 / (4 * mu * (b ^ 3 - a ^ 3))) / b ^ 3 = 0 := by
      field_simp
      ring
    rw [this, zero_mul]
  · have h := stress_lame_apply (hx.symm ▸ ha) lam mu
      (p * a ^ 3 / ((3 * lam + 2 * mu) * (b ^ 3 - a ^ 3)))
      (p * a ^ 3 * b ^ 3 / (4 * mu * (b ^ 3 - a ^ 3))) t i
    rw [ht, mul_zero, sub_zero, hx] at h
    refine h.trans ?_
    congr 1
    field_simp
    ring

/-- **The hoop stress at the inner wall is at least `p/2`**, however thick the wall. -/
theorem half_le_lame_hoop (ha : 0 < a) (hab : a < b) (hp : 0 ≤ p) :
    p / 2 ≤ p * (2 * a ^ 3 + b ^ 3) / (2 * (b ^ 3 - a ^ 3)) := by
  have hd : 0 < b ^ 3 - a ^ 3 := sub_pos.2 (pow_lt_pow_left₀ hab ha.le three_ne_zero)
  rw [div_le_div_iff₀ two_pos (mul_pos two_pos hd)]
  have := mul_nonneg hp (pow_nonneg ha.le 3)
  nlinarith

end PhysicsMath.Elasticity.Statics
