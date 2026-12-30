module

public import PhysicsMath.ContinuumMechanics.Foundations.Basic
public import PhysicsMath.Mathematics.SphericalWave

/-!
# A bubble in a liquid: the equation of Rayleigh and Plesset

A spherical bubble of radius `R(t)` in an incompressible ideal liquid of density `ρ` pushes the
liquid with the radial velocity `v = R²R'/r²`, the only radial flow without divergence that moves
with the surface. Euler's equation then fixes the pressure, and the values `p_∞` far away and
`p_b` at the surface give `ρ (R R'' + (3/2) R'²) = p_b - p_∞`.

## Physical assumptions
- Euler's equation `ρ (∂_t v + (v·∇)v) = -∇p` outside the bubble, the equation of the library for
  an ideal fluid without a body force, here at the events of the liquid only.
- The liquid is incompressible (an approximation for speeds much smaller than that of sound).
- The bubble stays spherical. Viscosity and surface tension are neglected.

## Main definitions
- `bubbleVelocity R R'`, `bubblePressure pinf ρ R R' R''`

## Main results
- `spatialDiv_bubbleVelocity`, `radialVelocity_bubble_surface`
- `bubble_euler`: the velocity and the pressure solve Euler's equation outside the centre
- `rayleigh_plesset`: every pressure that does, with the given values at the surface and far away

## Not covered
The viscous term `4μR'/R`, surface tension, the compressibility of the liquid, other shapes.

## References
- Lord Rayleigh, *On the pressure developed in a liquid during the collapse of a spherical
  cavity*, Philos. Mag. **34**, 94 (1917), doi 10.1080/14786440808635681
- M. S. Plesset, *The Dynamics of Cavitation Bubbles*, J. Appl. Mech. **16**, 277 (1949),
  doi 10.1115/1.4009975
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped Topology

namespace PhysicsMath.FluidDynamics.Sound

/-- The velocity `v_i = R²R' x_i/r³` of the liquid around a bubble with the radius `R(t)`; `R'` is
the derivative of `R`. -/
noncomputable def bubbleVelocity (R R' : ℝ → ℝ) : VectorField :=
  fun x i => R (x 0) ^ 2 * R' (x 0) * x i.succ / radius (Fin.tail x : Fin 3 → ℝ) ^ 3

/-- The pressure `p_∞ + ρ ((2RR'² + R²R'')/r - (R²R')²/(2r⁴))` around the bubble. -/
noncomputable def bubblePressure (pinf ρ : ℝ) (R R' R'' : ℝ → ℝ) : ScalarField :=
  fun x => pinf + ρ * ((2 * R (x 0) * R' (x 0) ^ 2 + R (x 0) ^ 2 * R'' (x 0))
      / radius (Fin.tail x : Fin 3 → ℝ)
    - (R (x 0) ^ 2 * R' (x 0)) ^ 2 / (2 * radius (Fin.tail x : Fin 3 → ℝ) ^ 4))

section

variable {R R' R'' : ℝ → ℝ} {x : Event}

private theorem hasDerivAt_flux {t : ℝ} (h1 : HasDerivAt R (R' t) t)
    (h2 : HasDerivAt R' (R'' t) t) :
    HasDerivAt (fun s => R s ^ 2 * R' s) (2 * R t * R' t ^ 2 + R t ^ 2 * R'' t) t := by
  refine ((h1.fun_pow 2).mul h2).congr_deriv ?_
  push_cast
  ring

private theorem differentiableAt_radius (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0) :
    DifferentiableAt ℝ (fun y : Event => radius (Fin.tail y : Fin 3 → ℝ)) x :=
  (contDiffAt_radius_tail hx (n := 1)).differentiableAt one_ne_zero

private theorem differentiableAt_time {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f (x 0)) :
    DifferentiableAt ℝ (fun y : Event => f (y 0)) x :=
  hf.comp x (differentiableAt_apply 0 x)

private theorem differentiableAt_bubbleVelocity (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0)
    (h1 : HasDerivAt R (R' (x 0)) (x 0)) (h2 : HasDerivAt R' (R'' (x 0)) (x 0)) (i : Fin 3) :
    DifferentiableAt ℝ (fun y => bubbleVelocity R R' y i) x := by
  have hn : DifferentiableAt ℝ (fun y : Event => R (y 0) ^ 2 * R' (y 0) * y i.succ) x :=
    (differentiableAt_time (f := fun s => R s ^ 2 * R' s)
      (hasDerivAt_flux h1 h2).differentiableAt).mul (differentiableAt_apply i.succ x)
  have hd : DifferentiableAt ℝ (fun y : Event => radius (Fin.tail y : Fin 3 → ℝ) ^ 3) x :=
    (differentiableAt_radius hx).fun_pow 3
  simp only [bubbleVelocity, div_eq_mul_inv]
  exact hn.mul (hd.fun_inv (pow_ne_zero 3 (radius_pos hx).ne'))

/-- `∂_t v_i = (R²R')' x_i/r³`. -/
private theorem partialDeriv_zero_velocity (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0)
    (h1 : HasDerivAt R (R' (x 0)) (x 0)) (h2 : HasDerivAt R' (R'' (x 0)) (x 0)) (i : Fin 3) :
    partialDeriv 0 (fun y => bubbleVelocity R R' y i) x
      = (2 * R (x 0) * R' (x 0) ^ 2 + R (x 0) ^ 2 * R'' (x 0)) * x i.succ
        / radius (Fin.tail x : Fin 3 → ℝ) ^ 3 := by
  refine partialDeriv_eq_of_hasDerivAt (differentiableAt_bubbleVelocity hx h1 h2 i) ?_
  have h := hasDerivAt_flux h1 h2
  rw [← add_zero (x 0)] at h
  have h3 := (h.comp_const_add (x 0) 0).mul_const (x i.succ)
  rw [add_zero] at h3
  refine (h3.div_const (radius (Fin.tail x : Fin 3 → ℝ) ^ 3)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => ?_)
  have e : (x + s • (Pi.single 0 1 : Event)) i.succ = x i.succ := by simp [Fin.succ_ne_zero]
  simp only [bubbleVelocity, line_zero_apply_zero, tail_line_zero, e]

/-- `∂_j v_i = R²R' (δ_ij/r³ - 3 x_i x_j/r⁵)`. -/
private theorem partialDeriv_succ_velocity (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0)
    (h1 : HasDerivAt R (R' (x 0)) (x 0)) (h2 : HasDerivAt R' (R'' (x 0)) (x 0)) (i j : Fin 3) :
    partialDeriv j.succ (fun y => bubbleVelocity R R' y i) x
      = R (x 0) ^ 2 * R' (x 0) * ((if i = j then 1 else 0)
          / radius (Fin.tail x : Fin 3 → ℝ) ^ 3
        - 3 * x i.succ * x j.succ / radius (Fin.tail x : Fin 3 → ℝ) ^ 5) := by
  refine partialDeriv_eq_of_hasDerivAt (differentiableAt_bubbleVelocity hx h1 h2 i) ?_
  have hr := (radius_pos hx).ne'
  have hn : HasDerivAt (fun s : ℝ => x i.succ + s * (if i = j then 1 else 0))
      (if i = j then 1 else 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0)).const_add
      (x i.succ)
  have h := (hn.const_mul (R (x 0) ^ 2 * R' (x 0))).div
    ((hasDerivAt_radius_tail_line hx j).fun_pow 3) (by simpa using pow_ne_zero 3 hr)
  have h' : HasDerivAt (fun s : ℝ => R (x 0) ^ 2 * R' (x 0)
        * (x i.succ + s * (if i = j then 1 else 0))
        / radius ((Fin.tail x : Fin 3 → ℝ) + s • Pi.single j 1) ^ 3)
      (R (x 0) ^ 2 * R' (x 0) * ((if i = j then 1 else 0)
          / radius (Fin.tail x : Fin 3 → ℝ) ^ 3
        - 3 * x i.succ * x j.succ / radius (Fin.tail x : Fin 3 → ℝ) ^ 5)) 0 := by
    refine h.congr_deriv ?_
    simp only [zero_smul, add_zero, zero_mul, Nat.cast_ofNat, Nat.add_one_sub_one]
    field_simp
  refine h'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  have e : (x + s • (Pi.single j.succ 1 : Event)) i.succ
      = x i.succ + s * (if i = j then 1 else 0) := by
    simp [Pi.single_apply, Fin.succ_inj]
  simp only [bubbleVelocity, line_succ_apply_zero, tail_line_succ, e]

/-- **The flow has no divergence**: the liquid keeps its volume. -/
theorem spatialDiv_bubbleVelocity (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0)
    (h1 : HasDerivAt R (R' (x 0)) (x 0)) (h2 : HasDerivAt R' (R'' (x 0)) (x 0)) :
    spatialDiv (bubbleVelocity R R') x = 0 := by
  have hr := (radius_pos hx).ne'
  have hsq : radius (Fin.tail x : Fin 3 → ℝ) ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [radius_sq, radiusSq, Fin.sum_univ_three]
    rfl
  simp only [spatialDiv, partialDeriv_succ_velocity hx h1 h2, ite_true, Fin.sum_univ_three,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl]
  field_simp
  linear_combination (3 * R (x 0) ^ 2 * R' (x 0)) * hsq

/-- At the surface of the bubble the liquid moves with the surface: `v_r = R'`. -/
theorem radialVelocity_bubble_surface (hR : 0 < R (x 0))
    (hr : radius (Fin.tail x : Fin 3 → ℝ) = R (x 0)) :
    ∑ i : Fin 3, x i.succ / R (x 0) * bubbleVelocity R R' x i = R' (x 0) := by
  have hsq : R (x 0) ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [← hr, radius_sq, radiusSq, Fin.sum_univ_three]
    rfl
  have h0 := hR.ne'
  simp only [bubbleVelocity, hr, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = 3 from rfl]
  field_simp
  linear_combination (-(R' (x 0))) * hsq

/-- **The velocity and the pressure of the bubble solve Euler's equation** outside the centre.
The derivative of `R''` only serves to differentiate the pressure. -/
theorem bubble_euler (pinf ρ : ℝ) (hx : (Fin.tail x : Fin 3 → ℝ) ≠ 0)
    (h1 : HasDerivAt R (R' (x 0)) (x 0)) (h2 : HasDerivAt R' (R'' (x 0)) (x 0))
    (h3 : DifferentiableAt ℝ R'' (x 0)) (i : Fin 3) :
    ρ * materialDeriv (bubbleVelocity R R') (fun y => bubbleVelocity R R' y i) x
      = -partialDeriv i.succ (bubblePressure pinf ρ R R' R'') x := by
  have hr := (radius_pos hx).ne'
  set q' := 2 * R (x 0) * R' (x 0) ^ 2 + R (x 0) ^ 2 * R'' (x 0) with hq'
  set q := R (x 0) ^ 2 * R' (x 0) with hq
  have hp : partialDeriv i.succ (bubblePressure pinf ρ R R' R'') x
      = ρ * (-q' * x i.succ / radius (Fin.tail x : Fin 3 → ℝ) ^ 3
        + 2 * q ^ 2 * x i.succ / radius (Fin.tail x : Fin 3 → ℝ) ^ 6) := by
    have hd : DifferentiableAt ℝ (bubblePressure pinf ρ R R' R'') x := by
      have hR := differentiableAt_time (x := x) h1.differentiableAt
      have hR' := differentiableAt_time (x := x) h2.differentiableAt
      have hR'' := differentiableAt_time (x := x) h3
      have hrad := differentiableAt_radius hx
      have hq2 : DifferentiableAt ℝ
          (fun y : Event => 2 * radius (Fin.tail y : Fin 3 → ℝ) ^ 4) x := (hrad.pow 4).const_mul 2
      have hA : DifferentiableAt ℝ (fun y : Event => (2 * R (y 0) * R' (y 0) ^ 2
          + R (y 0) ^ 2 * R'' (y 0)) / radius (Fin.tail y : Fin 3 → ℝ)) x :=
        (((hR.const_mul 2).mul (hR'.pow 2)).add ((hR.pow 2).mul hR'')).mul (hrad.fun_inv hr)
      have hB : DifferentiableAt ℝ (fun y : Event => (R (y 0) ^ 2 * R' (y 0)) ^ 2
          / (2 * radius (Fin.tail y : Fin 3 → ℝ) ^ 4)) x :=
        (((hR.pow 2).mul hR').pow 2).mul
          (hq2.fun_inv (mul_ne_zero two_ne_zero (pow_ne_zero 4 hr)))
      unfold bubblePressure
      exact ((hA.sub hB).const_mul ρ).const_add pinf
    refine partialDeriv_eq_of_hasDerivAt hd ?_
    have hline := hasDerivAt_radius_tail_line hx i
    have e0 : radius ((Fin.tail x : Fin 3 → ℝ) + (0 : ℝ) • Pi.single i 1)
        = radius (Fin.tail x : Fin 3 → ℝ) := by simp
    have h := ((((hasDerivAt_const (0 : ℝ) q').div hline (e0.trans_ne hr)).sub
      ((hasDerivAt_const (0 : ℝ) (q ^ 2)).div ((hline.fun_pow 4).const_mul 2)
        (by rw [e0]; exact mul_ne_zero two_ne_zero (pow_ne_zero 4 hr)))).const_mul ρ).const_add pinf
    have h' : HasDerivAt (fun s : ℝ => pinf + ρ * (q' / radius ((Fin.tail x : Fin 3 → ℝ)
          + s • Pi.single i 1)
        - q ^ 2 / (2 * radius ((Fin.tail x : Fin 3 → ℝ) + s • Pi.single i 1) ^ 4)))
        (ρ * (-q' * x i.succ / radius (Fin.tail x : Fin 3 → ℝ) ^ 3
          + 2 * q ^ 2 * x i.succ / radius (Fin.tail x : Fin 3 → ℝ) ^ 6)) 0 := by
      refine h.congr_deriv ?_
      simp only [e0, Nat.cast_ofNat, Nat.add_one_sub_one]
      field_simp
      ring
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [bubblePressure, line_succ_apply_zero, tail_line_succ, ← hq', ← hq]
  have hsq : radius (Fin.tail x : Fin 3 → ℝ) ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [radius_sq, radiusSq, Fin.sum_univ_three]
    rfl
  have hadv : ∑ j : Fin 3, bubbleVelocity R R' x j
        * partialDeriv j.succ (fun y => bubbleVelocity R R' y i) x
      = -(2 * q ^ 2 * x i.succ / radius (Fin.tail x : Fin 3 → ℝ) ^ 6) := by
    have e : ∀ j : Fin 3, bubbleVelocity R R' x j
          * partialDeriv j.succ (fun y => bubbleVelocity R R' y i) x
        = (if i = j then q ^ 2 / radius (Fin.tail x : Fin 3 → ℝ) ^ 6 * x j.succ else 0)
          - 3 * q ^ 2 * x i.succ / radius (Fin.tail x : Fin 3 → ℝ) ^ 8 * x j.succ ^ 2 := by
      intro j
      rw [partialDeriv_succ_velocity hx h1 h2, ← hq, bubbleVelocity, ← hq]
      split_ifs <;> field_simp; ring
    have hsum : ∑ j : Fin 3, x j.succ ^ 2 = radius (Fin.tail x : Fin 3 → ℝ) ^ 2 := by
      rw [radius_sq]
      rfl
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    field_simp
    ring
  rw [materialDeriv, hadv, partialDeriv_zero_velocity hx h1 h2, ← hq', hp]
  ring

end

/-- The point `(s, 0, 0)` at the time `t`. -/
private def axisPoint (t s : ℝ) : Event := event t (Pi.single 0 s)

private theorem radius_axis {t s : ℝ} (hs : 0 ≤ s) :
    radius (Fin.tail (axisPoint t s) : Fin 3 → ℝ) = s := by
  have e : (Fin.tail (axisPoint t s) : Fin 3 → ℝ) = Pi.single 0 s := rfl
  have h : radiusSq (Pi.single 0 s : Fin 3 → ℝ) = s ^ 2 := by
    simp [radiusSq, Fin.sum_univ_three]
  rw [e, radius, h, Real.sqrt_sq hs]

/-- **The equation of Rayleigh and Plesset**, `ρ (R R'' + (3/2) R'²) = p_b - p_∞`: from Euler's
equation outside the bubble, a pressure that tends to `p_∞` far away and to `p_b` at the surface
(both along one ray). -/
theorem rayleigh_plesset {ρ pinf p_b t : ℝ} {R R' R'' : ℝ → ℝ} {p : ScalarField}
    (hR : 0 < R t) (h1 : HasDerivAt R (R' t) t) (h2 : HasDerivAt R' (R'' t) t)
    (hp : ∀ x : Event, x 0 = t → R t < radius (Fin.tail x : Fin 3 → ℝ) → DifferentiableAt ℝ p x)
    (heuler : ∀ x : Event, x 0 = t → R t < radius (Fin.tail x : Fin 3 → ℝ) → ∀ i,
      ρ * materialDeriv (bubbleVelocity R R') (fun y => bubbleVelocity R R' y i) x
        = -partialDeriv i.succ p x)
    (hfar : Tendsto (fun s => p (event t (Pi.single 0 s))) atTop (𝓝 pinf))
    (hsurf : Tendsto (fun s => p (event t (Pi.single 0 s))) (𝓝[>] (R t)) (𝓝 p_b)) :
    ρ * (R t * R'' t + 3 / 2 * R' t ^ 2) = p_b - pinf := by
  set q' := 2 * R t * R' t ^ 2 + R t ^ 2 * R'' t with hq'
  set q := R t ^ 2 * R' t with hq
  set G : ℝ → ℝ := fun s => p (axisPoint t s) - ρ * (q' / s - q ^ 2 / (2 * s ^ 4)) with hG
  have hd : ∀ s ∈ Ioi (R t), HasDerivAt G 0 s := by
    intro s (hs : R t < s)
    have hs0 : 0 < s := hR.trans hs
    set x := axisPoint t s with hx
    have hrad : radius (Fin.tail x : Fin 3 → ℝ) = s := radius_axis hs0.le
    have hx0 : (Fin.tail x : Fin 3 → ℝ) ≠ 0 := fun h => by
      rw [h, radius_zero] at hrad
      exact hs0.ne hrad
    have ht : x 0 = t := rfl
    -- Euler's equation on the axis
    have e := heuler x ht (by rwa [hrad]) 0
    have c1 : x (Fin.succ (0 : Fin 3)) = s := by
      rw [hx, axisPoint, event_succ, Pi.single_eq_same]
    have c2 : x (Fin.succ (1 : Fin 3)) = 0 := by
      rw [hx, axisPoint, event_succ, Pi.single_eq_of_ne (by decide)]
    have c3 : x (Fin.succ (2 : Fin 3)) = 0 := by
      rw [hx, axisPoint, event_succ, Pi.single_eq_of_ne (by decide)]
    have h1' : HasDerivAt R (R' (x 0)) (x 0) := h1
    have h2' : HasDerivAt R' (R'' (x 0)) (x 0) := h2
    rw [materialDeriv, Fin.sum_univ_three, partialDeriv_zero_velocity hx0 h1' h2',
      partialDeriv_succ_velocity hx0 h1' h2', partialDeriv_succ_velocity hx0 h1' h2',
      partialDeriv_succ_velocity hx0 h1' h2'] at e
    simp only [bubbleVelocity, ht, hrad, c1, c2, c3, ← hq, ← hq', ite_true, mul_zero, zero_div,
      zero_mul, add_zero] at e
    have hdp : HasDerivAt (fun s => p (axisPoint t s)) (partialDeriv 1 p x) s := by
      have h := (hp x ht (by rwa [hrad])).hasFDerivAt
      have hl : HasDerivAt (axisPoint t) (Pi.single 1 1) s := by
        have e : axisPoint t = fun s' => x + (s' - s) • (Pi.single 1 1 : Event) := by
          funext s' μ
          refine Fin.cases ?_ (fun j => ?_) μ
          · simp [hx, axisPoint]
          · have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
            simp only [hx, axisPoint, event_succ, Pi.add_apply, Pi.smul_apply, h1,
              Pi.single_apply, Fin.succ_inj, smul_eq_mul]
            split_ifs <;> ring
        rw [e]
        simpa using (((hasDerivAt_id' s).sub_const s).smul_const
          (Pi.single 1 1 : Event)).const_add x
      exact h.comp_hasDerivAt s hl
    have hf := ((((hasDerivAt_const s q').div (hasDerivAt_id' s) hs0.ne').sub
      ((hasDerivAt_const s (q ^ 2)).div ((hasDerivAt_pow 4 s).const_mul 2)
        (mul_ne_zero two_ne_zero (pow_ne_zero 4 hs0.ne')))).const_mul ρ)
    refine (hdp.sub hf).congr_deriv ?_
    have e1 : partialDeriv 1 p x = partialDeriv (Fin.succ (0 : Fin 3)) p x := rfl
    have e2 := eq_neg_of_add_eq_zero_left (show partialDeriv (Fin.succ (0 : Fin 3)) p x
        + ρ * (q' * s / s ^ 3 + q * s / s ^ 3 * (q * (1 / s ^ 3 - 3 * s * s / s ^ 5))) = 0 by
      rw [e]
      ring)
    rw [e1, e2]
    have := hs0.ne'
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
    field_simp
    ring
  -- `G` is constant on `(R, ∞)`; compare its limits
  have hconst : ∀ s ∈ Ioi (R t), G s = G (R t + 1) := fun s hs =>
    (convex_Ioi (R t)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [fderivWithin_of_isOpen isOpen_Ioi hy, (hd y hy).hasFDerivAt.fderiv]
        simp) hs (by simp)
  have hinf : Tendsto G atTop (𝓝 (pinf - ρ * (0 - 0))) := by
    refine hfar.sub (Tendsto.const_mul ρ (Tendsto.sub ?_ ?_))
    · exact tendsto_const_nhds.div_atTop tendsto_id
    · exact tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).const_mul_atTop two_pos)
  have hR0 : Tendsto G (𝓝[>] (R t)) (𝓝 (p_b - ρ * (q' / R t - q ^ 2 / (2 * R t ^ 4)))) := by
    have hc : ContinuousAt (fun s => ρ * (q' / s - q ^ 2 / (2 * s ^ 4))) (R t) :=
      continuousAt_const.mul ((continuousAt_const.div continuousAt_id hR.ne').sub
        (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 4))
          (mul_ne_zero two_ne_zero (pow_ne_zero 4 hR.ne'))))
    exact hsurf.sub (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have l1 : G (R t + 1) = pinf - ρ * (0 - 0) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr'
      ((eventually_gt_atTop (R t)).mono fun s hs => (hconst s hs).symm)) hinf
  have l2 : G (R t + 1) = p_b - ρ * (q' / R t - q ^ 2 / (2 * R t ^ 4)) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun s hs => (hconst s hs).symm)) hR0
  have e : q' / R t - q ^ 2 / (2 * R t ^ 4) = R t * R'' t + 3 / 2 * R' t ^ 2 := by
    have := hR.ne'
    rw [hq', hq]
    field_simp
    ring
  rw [l1, e] at l2
  linarith

/-- The pressure of the bubble at its surface: `p_∞ + ρ (R R'' + (3/2) R'²)`. So
`bubblePressure` takes the value `p_b` there exactly if the equation of Rayleigh and Plesset
holds. -/
theorem bubblePressure_surface (pinf ρ : ℝ) {R R' R'' : ℝ → ℝ} {x : Event} (hR : R (x 0) ≠ 0)
    (hr : radius (Fin.tail x : Fin 3 → ℝ) = R (x 0)) :
    bubblePressure pinf ρ R R' R'' x
      = pinf + ρ * (R (x 0) * R'' (x 0) + 3 / 2 * R' (x 0) ^ 2) := by
  rw [bubblePressure, hr]
  field_simp
  ring

/-- Far away the pressure of the bubble is `p_∞`. -/
theorem tendsto_bubblePressure (pinf ρ t : ℝ) (R R' R'' : ℝ → ℝ) :
    Tendsto (fun s => bubblePressure pinf ρ R R' R'' (event t (Pi.single 0 s))) atTop (𝓝 pinf) := by
  have h : Tendsto (fun s : ℝ => pinf + ρ * ((2 * R t * R' t ^ 2 + R t ^ 2 * R'' t) / s
      - (R t ^ 2 * R' t) ^ 2 / (2 * s ^ 4))) atTop (𝓝 (pinf + ρ * (0 - 0))) := by
    refine tendsto_const_nhds.add (Tendsto.const_mul ρ (Tendsto.sub ?_ ?_))
    · exact tendsto_const_nhds.div_atTop tendsto_id
    · exact tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).const_mul_atTop two_pos)
  rw [sub_zero, mul_zero, add_zero] at h
  refine h.congr' ((eventually_ge_atTop 0).mono fun s hs => ?_)
  simp only [bubblePressure]
  rw [show Fin.tail (event t (Pi.single 0 s)) = Fin.tail (axisPoint t s) from rfl,
    radius_axis hs]
  rfl

end PhysicsMath.FluidDynamics.Sound
