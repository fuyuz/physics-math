module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Real.Sqrt
public import PhysicsMath.Mathematics.SmoothPlaneAlgebra
public import PhysicsMath.Mathematics.Tanhc

/-!
# The equation of Korteweg and de Vries

`u_t + 6 u u_x + u_xxx = 0` for a function `u (x, t)` of the position and the time (in this order).

**What is assumed and what is exact.** The equation is an input: for long waves of small amplitude
in shallow water of depth `h` the height `η` of the surface obeys
`η_t + c₀ η_x + (3 c₀/2h) η η_x + (c₀ h²/6) η_xxx = 0` with `c₀ = √(g h)`. That is an
**approximation**, not derived here from the equations of a fluid; only its linear part is compared
with the exact linear dispersion relation of water waves of the library
(`FluidDynamics.Interfaces.isWaterWave_mode_iff`, with no surface tension), to which it agrees up
to the order `k³`. All statements about solutions of the two equations are exact.

## Main definitions
- `IsKdVSolution u`, `IsWaterKdVSolution c₀ h η`

## Main results
- `isKdVSolution_iff_isWaterKdVSolution`: the change of variables between the two forms
- `IsKdVSolution.scaling`, `IsKdVSolution.galilean`: the symmetries
- `isWaterKdVLinearWave_iff`: the linear waves have `ω = c₀ k - c₀ h² k³/6`
- `tendsto_waterWave_dispersion`: `(ω - c₀ k)/k³ → -c₀ h²/6` for the water waves

The solitary waves are in `SolitaryWave.lean`, the conservation laws in `ConservationLaws.lean` and
`Miura.lean`, the Lax pair in `LaxPair.lean`, two solitons in `Collision.lean`, and the potentials
without reflection in `Reflectionless.lean`.

## Not covered
The derivation of the equation from the equations of a fluid and its accuracy, the existence of
solutions for given initial values, the inverse scattering method and the stability of solitons.

## References
- D. J. Korteweg, G. de Vries, *On the change of form of long waves advancing in a rectangular
  canal, and on a new type of long stationary waves*, Phil. Mag. **39**, 422 (1895)
-/

@[expose] public section

open Real Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.ClassicalFieldTheory.KortewegDeVries

/-- `u (x, t)` is a solution of the **equation of Korteweg and de Vries**
`u_t + 6 u u_x + u_xxx = 0`. -/
structure IsKdVSolution (u : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 3 u
  eq : ∀ p, sndDeriv u p + 6 * u p * fstDeriv u p + fstDeriv (fstDeriv (fstDeriv u)) p = 0

/-- The height `η (x, t)` of long waves of small amplitude on water of depth `h`, with the speed
`c₀ = √(g h)` of long waves:
`η_t + c₀ η_x + (3 c₀/2h) η η_x + (c₀ h²/6) η_xxx = 0`. An approximation. -/
structure IsWaterKdVSolution (c₀ h : ℝ) (η : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 3 η
  eq : ∀ p, sndDeriv η p + c₀ * fstDeriv η p + 3 * c₀ / (2 * h) * η p * fstDeriv η p
    + c₀ * h ^ 2 / 6 * fstDeriv (fstDeriv (fstDeriv η)) p = 0

/-- For a smooth function the equation is an identity in the ring of smooth functions. -/
theorem isKdVSolution_iff_smooth (u : smoothPlane) :
    IsKdVSolution u ↔ dT u + 6 * u * dX u + dX (dX (dX u)) = 0 := by
  have h3 : ContDiff ℝ 3 (u : ℝ × ℝ → ℝ) :=
    (smoothPlane_contDiff u).of_le (by norm_cast)
  have e : ∀ p, (dT u + 6 * u * dX u + dX (dX (dX u)) : smoothPlane).1 p
      = sndDeriv u p + 6 * u p * fstDeriv u p + fstDeriv (fstDeriv (fstDeriv u)) p := by
    intro p
    change (dT u : ℝ × ℝ → ℝ) p + (6 : ℝ × ℝ → ℝ) p * u p * (dX u : ℝ × ℝ → ℝ) p
      + (dX (dX (dX u)) : ℝ × ℝ → ℝ) p = _
    simp only [coe_dT, coe_dX, Pi.ofNat_apply]
  constructor
  · intro h
    exact Subtype.ext (funext fun p => (e p).trans (h.eq p))
  · intro h
    exact ⟨h3, fun p => (e p).symm.trans (by rw [h]; rfl)⟩

/-! ### Changes of variables -/

private theorem partials_comp {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 3 f) (a b c d e k m : ℝ) :
    let g := fun p : ℝ × ℝ => k * f (a * p.1 + b * p.2 + c, d * p.2 + e) + m
    let A := fun p : ℝ × ℝ => (a * p.1 + b * p.2 + c, d * p.2 + e)
    ContDiff ℝ 3 g ∧
      (∀ p, sndDeriv g p = k * (b * fstDeriv f (A p) + d * sndDeriv f (A p))) ∧
      (∀ p, fstDeriv g p = k * a * fstDeriv f (A p)) ∧
      ∀ p, fstDeriv (fstDeriv (fstDeriv g)) p
        = k * a ^ 3 * fstDeriv (fstDeriv (fstDeriv f)) (A p) := by
  intro g A
  have hA : ContDiff ℝ 3 A := by
    refine ContDiff.prodMk ?_ ?_
    · exact ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).add
        contDiff_const
    · exact (contDiff_const.mul contDiff_snd).add contDiff_const
  -- the derivatives of `K · F ∘ A`
  have step : ∀ (F : ℝ × ℝ → ℝ) (K : ℝ), Differentiable ℝ F →
      fstDeriv (fun p => K * F (A p)) = fun p => K * a * fstDeriv F (A p) := by
    intro F K hF
    have hFA : Differentiable ℝ fun p => F (A p) := hF.comp (hA.differentiable (by simp))
    rw [fstDeriv_const_mul K hFA, fstDeriv_comp_affine a b c d e hF]
    funext p
    rw [mul_assoc]
  have d1 : ContDiff ℝ 2 (fstDeriv f) := contDiff_fstDeriv hf
  have d2 : ContDiff ℝ 1 (fstDeriv (fstDeriv f)) := contDiff_fstDeriv d1
  have hf0 : Differentiable ℝ f := hf.differentiable (by simp)
  have hg : fstDeriv g = fun p => k * a * fstDeriv f (A p) := by
    rw [show g = fun p => (fun p => k * f (A p)) p + m from rfl, fstDeriv_add_const,
      step f k hf0]
  refine ⟨(contDiff_const.mul (hf.comp hA)).add contDiff_const, fun p => ?_,
    fun p => congrFun hg p, fun p => ?_⟩
  · have hFA : Differentiable ℝ fun p => f (A p) := hf0.comp (hA.differentiable (by simp))
    rw [show g = fun p => (fun p => k * f (A p)) p + m from rfl, sndDeriv_add_const,
      sndDeriv_const_mul k hFA, sndDeriv_comp_affine a b c d e hf0]
  · rw [hg, step _ _ (d1.differentiable (by simp)), step _ _ (d2.differentiable (by simp))]
    ring

/-- **Scaling**: `λ² u (λ x, λ³ t)` is a solution if `u` is. -/
theorem IsKdVSolution.scaling {u : ℝ × ℝ → ℝ} (h : IsKdVSolution u) (l : ℝ) :
    IsKdVSolution fun p => l ^ 2 * u (l * p.1, l ^ 3 * p.2) := by
  obtain ⟨h1, ht, hx, hxxx⟩ := partials_comp h.contDiff l 0 0 (l ^ 3) 0 (l ^ 2) 0
  simp only [zero_mul, add_zero] at h1 ht hx hxxx
  refine ⟨h1, fun p => ?_⟩
  rw [ht, hx, hxxx]
  linear_combination l ^ 5 * h.eq (l * p.1, l ^ 3 * p.2)

/-- **Galilean invariance**: `u (x - 6 v t, t) + v` is a solution if `u` is. -/
theorem IsKdVSolution.galilean {u : ℝ × ℝ → ℝ} (h : IsKdVSolution u) (v : ℝ) :
    IsKdVSolution fun p => u (p.1 - 6 * v * p.2, p.2) + v := by
  obtain ⟨h1, ht, hx, hxxx⟩ := partials_comp h.contDiff 1 (-(6 * v)) 0 1 0 1 v
  simp only [one_mul, add_zero, neg_mul, ← sub_eq_add_neg] at h1 ht hx hxxx
  refine ⟨h1, fun p => ?_⟩
  rw [ht, hx, hxxx]
  linear_combination h.eq (p.1 - 6 * v * p.2, p.2)

/-- **The two forms of the equation**: `η (x, t) = (2h/3) u ((x - c₀ t)/h, c₀ t/(6h))` solves the
equation for water iff `u` solves `u_t + 6 u u_x + u_xxx = 0`. -/
theorem isKdVSolution_iff_isWaterKdVSolution {c₀ h : ℝ} (hc : c₀ ≠ 0) (hh : h ≠ 0)
    (u : ℝ × ℝ → ℝ) :
    IsKdVSolution u ↔ IsWaterKdVSolution c₀ h
      fun p => 2 * h / 3 * u ((p.1 - c₀ * p.2) / h, c₀ * p.2 / (6 * h)) := by
  set η := fun p : ℝ × ℝ => 2 * h / 3 * u ((p.1 - c₀ * p.2) / h, c₀ * p.2 / (6 * h)) with hη
  have eη : η = fun p => 2 * h / 3 * u (h⁻¹ * p.1 + -(c₀ / h) * p.2 + 0,
      c₀ / (6 * h) * p.2 + 0) + 0 := by
    funext p
    simp only [hη, add_zero]
    congr 2
    exact Prod.ext (by ring) (by ring)
  -- the inverse change of variables
  have eu : u = fun p => 3 / (2 * h) * η (h * p.1 + 6 * h * p.2 + 0,
      6 * h / c₀ * p.2 + 0) + 0 := by
    funext p
    have e : ((h * p.1 + 6 * h * p.2 - c₀ * (6 * h / c₀ * p.2)) / h,
        c₀ * (6 * h / c₀ * p.2) / (6 * h)) = p :=
      Prod.ext (by field_simp; ring) (by field_simp)
    simp only [hη, add_zero, e]
    field_simp
  have residual : ContDiff ℝ 3 u → ∀ p : ℝ × ℝ,
      sndDeriv η p + c₀ * fstDeriv η p + 3 * c₀ / (2 * h) * η p * fstDeriv η p
        + c₀ * h ^ 2 / 6 * fstDeriv (fstDeriv (fstDeriv η)) p
      = c₀ / 9 * (sndDeriv u ((p.1 - c₀ * p.2) / h, c₀ * p.2 / (6 * h))
        + 6 * u ((p.1 - c₀ * p.2) / h, c₀ * p.2 / (6 * h))
          * fstDeriv u ((p.1 - c₀ * p.2) / h, c₀ * p.2 / (6 * h))
        + fstDeriv (fstDeriv (fstDeriv u)) ((p.1 - c₀ * p.2) / h, c₀ * p.2 / (6 * h))) := by
    intro hu p
    obtain ⟨-, ht, hx, hxxx⟩ := partials_comp hu h⁻¹ (-(c₀ / h)) 0 (c₀ / (6 * h)) 0 (2 * h / 3) 0
    rw [← eη] at ht hx hxxx
    have eA : ((h⁻¹ * p.1 + -(c₀ / h) * p.2 + 0, c₀ / (6 * h) * p.2 + 0) : ℝ × ℝ)
        = ((p.1 - c₀ * p.2) / h, c₀ * p.2 / (6 * h)) := Prod.ext (by ring) (by ring)
    simp only [ht, hx, hxxx, eA]
    simp only [hη]
    field_simp
    ring
  constructor
  · intro H
    refine ⟨?_, fun p => ?_⟩
    · rw [eη]
      exact (partials_comp H.contDiff _ _ _ _ _ _ _).1
    · rw [residual H.contDiff, H.eq, mul_zero]
  · intro H
    have hu : ContDiff ℝ 3 u := by
      rw [eu]
      exact (partials_comp H.contDiff _ _ _ _ _ _ _).1
    refine ⟨hu, fun q => ?_⟩
    have e : ((h * q.1 + 6 * h * q.2 - c₀ * (6 * h / c₀ * q.2)) / h,
        c₀ * (6 * h / c₀ * q.2) / (6 * h)) = q :=
      Prod.ext (by field_simp; ring) (by field_simp)
    have r := residual hu (h * q.1 + 6 * h * q.2, 6 * h / c₀ * q.2)
    rw [H.eq, e] at r
    exact (mul_eq_zero.1 r.symm).resolve_left (div_ne_zero hc (by norm_num))

/-! ### The linear part -/

/-- **Linear waves**: `cos (k x - ω t)` solves the linearized equation for water
`η_t + c₀ η_x + (c₀ h²/6) η_xxx = 0` iff `ω = c₀ k - c₀ h² k³/6`. -/
theorem isWaterKdVLinearWave_iff (c₀ h k ω : ℝ) :
    (∀ x t, deriv (fun s => cos (k * x - ω * s)) t + c₀ * deriv (fun y => cos (k * y - ω * t)) x
        + c₀ * h ^ 2 / 6 * iteratedDeriv 3 (fun y => cos (k * y - ω * t)) x = 0)
      ↔ ω = c₀ * k - c₀ * h ^ 2 * k ^ 3 / 6 := by
  have dt : ∀ x t, deriv (fun s => cos (k * x - ω * s)) t = ω * sin (k * x - ω * t) := by
    intro x t
    have d : HasDerivAt (fun s => k * x - ω * s) (-ω) t := by
      simpa using ((hasDerivAt_id t).const_mul ω).const_sub (k * x)
    rw [d.cos.deriv]
    ring
  have dy : ∀ t y, HasDerivAt (fun y => k * y - ω * t) k y := fun t y => by
    simpa using ((hasDerivAt_id y).const_mul k).sub_const (ω * t)
  have d1 : ∀ t, deriv (fun y => cos (k * y - ω * t)) = fun y => -k * sin (k * y - ω * t) :=
    fun t => funext fun y => ((dy t y).cos.congr_deriv (by ring)).deriv
  have d3 : ∀ t x, iteratedDeriv 3 (fun y => cos (k * y - ω * t)) x
      = k ^ 3 * sin (k * x - ω * t) := by
    intro t x
    have d2 : deriv (fun y => -k * sin (k * y - ω * t))
        = fun y => -k ^ 2 * cos (k * y - ω * t) :=
      funext fun y => (((dy t y).sin.const_mul (-k)).congr_deriv (by ring)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, d1, d2,
      (((dy t x).cos.const_mul (-k ^ 2)).congr_deriv (show _ = k ^ 3 * sin (k * x - ω * t) by
        ring)).deriv]
  have e : ∀ x t, deriv (fun s => cos (k * x - ω * s)) t
        + c₀ * deriv (fun y => cos (k * y - ω * t)) x
        + c₀ * h ^ 2 / 6 * iteratedDeriv 3 (fun y => cos (k * y - ω * t)) x
      = (ω - (c₀ * k - c₀ * h ^ 2 * k ^ 3 / 6)) * sin (k * x - ω * t) := by
    intro x t
    rw [dt, d1, d3]
    ring
  simp only [e]
  constructor
  · intro H
    rcases eq_or_ne k 0 with hk | hk
    · have := H 0 (-(π / 2) / ω)
      rcases eq_or_ne ω 0 with hω | hω
      · rw [hω, hk]
        ring
      · rw [hk] at this ⊢
        rw [zero_mul, zero_sub, mul_div_cancel₀ _ hω, neg_neg, sin_pi_div_two, mul_one] at this
        linear_combination this
    · have := H (π / 2 / k) 0
      rw [mul_zero, sub_zero, mul_div_cancel₀ _ hk, sin_pi_div_two, mul_one, sub_eq_zero] at this
      exact this
  · intro H x t
    rw [H, sub_self, zero_mul]

private theorem tendsto_tanh_sub_div_cube :
    Tendsto (fun y => (tanh y - y) / y ^ 3) (𝓝[>] 0) (𝓝 (-(1 / 3))) := by
  have slope : Tendsto (fun y => tanh y / y) (𝓝[>] 0) (𝓝 1) := by
    have d : HasDerivAt tanh 1 0 := by simpa using hasDerivAt_tanh 0
    refine (d.tendsto_slope_zero_right).congr fun y => ?_
    rw [zero_add, tanh_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]
  have left : ∀ {f : ℝ → ℝ}, Continuous f → f 0 = 0 → Tendsto f (𝓝[>] 0) (𝓝 0) :=
    fun {f} hf h0 => by
      have := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [h0] at this
  refine HasDerivAt.lhopital_zero_nhdsGT (f' := fun y => -tanh y ^ 2)
    (g' := fun y => 3 * y ^ 2) (Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => ?_) ?_
    (left (continuous_tanh.sub continuous_id) (by simp)) (left (continuous_pow 3) (by simp)) ?_
  · refine ((hasDerivAt_tanh_one_sub_sq y).sub (hasDerivAt_id y)).congr_deriv ?_
    ring
  · simpa using hasDerivAt_pow 3 y
  · exact eventually_mem_nhdsWithin.mono fun y (hy : 0 < y) => by positivity
  · have h := ((slope.pow 2).div_const 3).neg
    rw [one_pow] at h
    refine h.congr fun y => ?_
    rw [div_pow]
    ring

/-- **The linear part agrees with the theory of water waves**: with the frequency
`ω = √(g k tanh (k h))` of the dispersion relation of water waves without surface tension and
`c₀ = √(g h)`, `(ω - c₀ k)/k³ → -c₀ h²/6` for long waves. -/
theorem tendsto_waterWave_dispersion {g h : ℝ} (hg : 0 ≤ g) (hh : 0 < h) :
    Tendsto (fun k => (√(g * k * tanh (k * h)) - √(g * h) * k) / k ^ 3) (𝓝[>] 0)
      (𝓝 (-(√(g * h) * h ^ 2 / 6))) := by
  have scale : Tendsto (fun k => k * h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_mem_nhdsWithin.mono fun k (hk : 0 < k) => mul_pos hk hh)
    have h0 : Tendsto (fun k => k * h) (𝓝 0) (𝓝 (0 * h)) := tendsto_id.mul_const h
    rw [zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have cube := tendsto_tanh_sub_div_cube.comp scale
  have sq : Tendsto (fun k => (k * h) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (scale.mono_right nhdsWithin_le_nhds).pow 2
  have s1 : Tendsto (fun k => tanh (k * h) / (k * h)) (𝓝[>] 0) (𝓝 1) := by
    have h0 := (cube.mul sq).const_add 1
    rw [mul_zero, add_zero] at h0
    refine h0.congr' (eventually_mem_nhdsWithin.mono fun k (hk : 0 < k) => ?_)
    have : k * h ≠ 0 := (mul_pos hk hh).ne'
    rw [Function.comp_apply]
    field_simp
    ring
  have root := (continuous_sqrt.tendsto 1).comp s1
  rw [sqrt_one] at root
  have lim := (cube.div (root.add_const 1) (by norm_num)).const_mul (√(g * h) * h ^ 2)
  rw [show √(g * h) * h ^ 2 * (-(1 / 3) / (1 + 1)) = -(√(g * h) * h ^ 2 / 6) by ring] at lim
  refine lim.congr' (eventually_mem_nhdsWithin.mono fun k (hk : 0 < k) => ?_)
  have hk0 := hk.ne'
  have hh0 := hh.ne'
  have ht : 0 < tanh (k * h) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.2 (mul_pos hk hh)) (cosh_pos _)
  set s := tanh (k * h) / (k * h) with hs
  have hs0 : 0 ≤ s := (div_pos ht (mul_pos hk hh)).le
  have e : √(g * k * tanh (k * h)) = √(g * h) * k * √s := by
    have : g * k * tanh (k * h) = g * h * k ^ 2 * s := by
      rw [hs]
      field_simp
    rw [this, sqrt_mul (mul_nonneg (mul_nonneg hg hh.le) (sq_nonneg _)),
      sqrt_mul (mul_nonneg hg hh.le), sqrt_sq hk.le]
  have cube' : (tanh (k * h) - k * h) / (k * h) ^ 3 = (√s - 1) * (√s + 1) / (k * h) ^ 2 := by
    have : (√s - 1) * (√s + 1) = s - 1 := by
      linear_combination sq_sqrt hs0
    rw [this, hs]
    field_simp
  have pos : (0 : ℝ) < √s + 1 := by positivity
  simp only [Pi.div_apply, Function.comp_apply]
  rw [e, cube']
  field_simp
  rw [hs, mul_comm h k]

end PhysicsMath.ClassicalFieldTheory.KortewegDeVries
