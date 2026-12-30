module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.TransportLine

/-!
# The wave equation on a line: d'Alembert

Every twice continuously differentiable solution of `∂_t² u = c² ∂_x² u` is a wave that runs to
the right and one that runs to the left, and it is determined by `u` and `∂_t u` at `t = 0`.

## Physical assumptions
The wave equation (`IsWave1D`). For sound it follows from the linear equations
(`Acoustics.lean`) for fields that depend on one coordinate; for a string see
`Strings/StandingWaves.lean`.

## Main definitions
- `IsWave1D c u`: `u t x` solves the wave equation with the speed `c`

## Main results
- `isWave1D_add`: `f(x - ct) + g(x + ct)` is a solution
- `IsWave1D.dAlembert`: the solution in terms of its initial values
- `IsWave1D.exists_waves`: every solution is of the form `f(x - ct) + g(x + ct)`
- `IsWave1D.eq_of_initial`: uniqueness
- `isWave1D_dAlembert`: existence for given initial values

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §65
-/

@[expose] public section

open PhysicsMath.Mathematics MeasureTheory
open scoped ContDiff

namespace PhysicsMath.FluidDynamics.Sound

/-- A twice continuously differentiable solution `u t x` of the **wave equation**
`∂_t² u = c² ∂_x² u` on the whole line. -/
structure IsWave1D (c : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 ↿u
  eq : ∀ t x, deriv (deriv fun s => u s x) t = c ^ 2 * deriv (deriv (u t)) x

variable {c t x : ℝ} {u v f g : ℝ → ℝ → ℝ}

private theorem contDiff_uncurry_comp {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (a : ℝ) :
    ContDiff ℝ 2 fun p : ℝ × ℝ => f (p.2 + a * p.1) :=
  hf.comp (contDiff_snd.add (contDiff_const.mul contDiff_fst))

private theorem deriv_deriv_shift {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (a b : ℝ) :
    deriv (deriv fun s => f (b + a * s)) = fun s => a ^ 2 * deriv (deriv f) (b + a * s) := by
  have h1 : ∀ (g : ℝ → ℝ), Differentiable ℝ g → ∀ s,
      HasDerivAt (fun s => g (b + a * s)) (deriv g (b + a * s) * a) s := fun g hg s => by
    have h := ((hasDerivAt_id' s).const_mul a).const_add b
    rw [mul_one] at h
    exact (hg _).hasDerivAt.comp s h
  have e : (deriv fun s => f (b + a * s)) = fun s => deriv f (b + a * s) * a :=
    funext fun s => (h1 f (hf.differentiable two_ne_zero) s).deriv
  funext s
  rw [e, ((h1 _ ((hf.deriv' (n := 1)).differentiable one_ne_zero) s).mul_const a).deriv]
  ring

/-- **Two waves** of any form, one to the right and one to the left, solve the wave equation. -/
theorem isWave1D_add (c : ℝ) {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    IsWave1D c fun t x => f (x - c * t) + g (x + c * t) := by
  have e : (fun (t x : ℝ) => f (x - c * t) + g (x + c * t))
      = fun t x => f (x + -c * t) + g (x + c * t) := by
    funext t x
    rw [neg_mul, ← sub_eq_add_neg]
  rw [e]
  refine ⟨(contDiff_uncurry_comp hf (-c)).add (contDiff_uncurry_comp hg c), fun t x => ?_⟩
  have hsum : ∀ {p q : ℝ → ℝ}, ContDiff ℝ 2 p → ContDiff ℝ 2 q →
      deriv (deriv fun s => p s + q s) = fun s => deriv (deriv p) s + deriv (deriv q) s := by
    intro p q hp hq
    have h1 : (deriv fun s => p s + q s) = fun s => deriv p s + deriv q s :=
      funext fun s => deriv_fun_add (hp.differentiable two_ne_zero s)
        (hq.differentiable two_ne_zero s)
    rw [h1]
    exact funext fun s => deriv_fun_add ((hp.deriv' (n := 1)).differentiable one_ne_zero s)
      ((hq.deriv' (n := 1)).differentiable one_ne_zero s)
  have ht : ∀ {p : ℝ → ℝ}, ContDiff ℝ 2 p → ∀ a b : ℝ,
      ContDiff ℝ 2 fun s => p (b + a * s) := fun hp a b =>
    hp.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hx : ∀ {p : ℝ → ℝ}, ContDiff ℝ 2 p → ∀ b : ℝ, ContDiff ℝ 2 fun y => p (y + b) :=
    fun hp b => hp.comp (contDiff_id.add contDiff_const)
  have hxx : ∀ (p : ℝ → ℝ) (b : ℝ),
      deriv (deriv fun y => p (y + b)) = fun y => deriv (deriv p) (y + b) := fun p b => by
    have h1 : (deriv fun y => p (y + b)) = fun y => deriv p (y + b) :=
      funext fun y => deriv_comp_add_const (f := p) (a := b) (x := y)
    rw [h1]
    exact funext fun y => deriv_comp_add_const (f := deriv p) (a := b) (x := y)
  rw [hsum (ht hf _ _) (ht hg _ _), hsum (hx hf _) (hx hg _), deriv_deriv_shift hf,
    deriv_deriv_shift hg, hxx, hxx]
  ring

/-- **d'Alembert's formula**: a solution is
`(u(0, x - ct) + u(0, x + ct))/2 + (1/2c) ∫ ∂_t u(0, y) dy`. -/
theorem IsWave1D.dAlembert (h : IsWave1D c u) (hc : c ≠ 0) (t x : ℝ) :
    u t x = (u 0 (x - c * t) + u 0 (x + c * t)) / 2
      + (2 * c)⁻¹ * ∫ y in (x - c * t)..(x + c * t), deriv (fun s => u s y) 0 := by
  set U : ℝ × ℝ → ℝ := ↿u with hU
  have hU2 : ContDiff ℝ 2 U := h.contDiff
  have hUd : Differentiable ℝ U := hU2.differentiable two_ne_zero
  have h1 : ContDiff ℝ 1 (fstDeriv U) := contDiff_fstDeriv (n := 1) hU2
  have h2 : ContDiff ℝ 1 (sndDeriv U) := contDiff_sndDeriv (n := 1) hU2
  have h1d := h1.differentiable one_ne_zero
  have h2d := h2.differentiable one_ne_zero
  have hdt : ∀ s y, HasDerivAt (fun s => u s y) (fstDeriv U (s, y)) s := fun s y =>
    hasDerivAt_fstDeriv (p := (s, y)) (hUd _)
  have hdx : ∀ s y, HasDerivAt (u s) (sndDeriv U (s, y)) y := fun s y =>
    hasDerivAt_sndDeriv (p := (s, y)) (hUd _)
  -- the wave equation for the partial derivatives
  have hw : ∀ p, fstDeriv (fstDeriv U) p = c ^ 2 * sndDeriv (sndDeriv U) p := fun p => by
    obtain ⟨s, y⟩ := p
    have e1 : (deriv fun s => u s y) = fun s => fstDeriv U (s, y) :=
      funext fun s => (hdt s y).deriv
    have e2 : deriv (u s) = fun y => sndDeriv U (s, y) := funext fun y => (hdx s y).deriv
    have := h.eq s y
    rwa [e1, e2, (hasDerivAt_fstDeriv (p := (s, y)) (h1d _)).deriv,
      (hasDerivAt_sndDeriv (p := (s, y)) (h2d _)).deriv] at this
  -- `∂_t u ∓ c ∂_x u` is carried with the speed `±c`
  have key : ∀ a : ℝ, a ^ 2 = c ^ 2 → ∀ s y,
      fstDeriv U (s, y) - a * sndDeriv U (s, y)
        = fstDeriv U (0, y - a * s) - a * sndDeriv U (0, y - a * s) := by
    intro a ha s y
    refine eq_of_transport (g := fun p => fstDeriv U p - a * sndDeriv U p) (c := a)
      (h1d.sub (h2d.const_mul a)) (fun p => ?_) s y
    have hl : HasFDerivAt (fun q => fstDeriv U q - a * sndDeriv U q)
        (fderiv ℝ (fstDeriv U) p - a • fderiv ℝ (sndDeriv U) p) p :=
      (h1d p).hasFDerivAt.sub ((h2d p).hasFDerivAt.const_mul a)
    have e : ∀ w, fderiv ℝ (fun q => fstDeriv U q - a * sndDeriv U q) p w
        = fderiv ℝ (fstDeriv U) p w - a * fderiv ℝ (sndDeriv U) p w := fun w => by
      rw [hl.fderiv]
      rfl
    have hsym := congrFun (fstDeriv_sndDeriv_comm hU2) p
    rw [fstDeriv, sndDeriv, e, e]
    simp only [← fstDeriv.eq_def, ← sndDeriv.eq_def]
    rw [hw, hsym]
    linear_combination (-(sndDeriv (sndDeriv U) p)) * ha
  set u₁ : ℝ → ℝ := fun y => deriv (fun s => u s y) 0 with hu₁
  have e₁ : u₁ = fun y => fstDeriv U (0, y) := funext fun y => (hdt 0 y).deriv
  have hu₁c : Continuous u₁ := by
    rw [e₁]
    exact h1.continuous.comp (Continuous.prodMk_right (0 : ℝ))
  set G : ℝ → ℝ := fun y => ∫ z in (0 : ℝ)..y, u₁ z with hG
  have hGd : ∀ y, HasDerivAt G (u₁ y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hu₁c.intervalIntegrable _ _)
      (hu₁c.stronglyMeasurableAtFilter _ _) hu₁c.continuousAt
  have hint : ∀ a b, ∫ y in a..b, u₁ y = G b - G a := fun a b =>
    (intervalIntegral.integral_interval_sub_left (hu₁c.intervalIntegrable _ _)
      (hu₁c.intervalIntegrable _ _)).symm
  set R : ℝ → ℝ := fun s => (u 0 (x - c * s) + u 0 (x + c * s)) / 2
    + (2 * c)⁻¹ * (G (x + c * s) - G (x - c * s)) with hR
  have hRd : ∀ s, HasDerivAt R (fstDeriv U (s, x)) s := fun s => by
    have hm : HasDerivAt (fun s => x - c * s) (-c) s := by
      simpa using ((hasDerivAt_id' s).const_mul c).const_sub x
    have hp : HasDerivAt (fun s => x + c * s) c s := by
      simpa using ((hasDerivAt_id' s).const_mul c).const_add x
    have d := ((((hdx 0 _).comp s hm).add ((hdx 0 _).comp s hp)).div_const 2).add
      ((((hGd _).comp s hp).sub ((hGd _).comp s hm)).const_mul (2 * c)⁻¹)
    refine d.congr_deriv ?_
    have k1 := key c rfl s x
    have k2 := key (-c) (neg_sq c) s x
    simp only [neg_mul, sub_neg_eq_add] at k2
    simp only [e₁]
    field_simp
    linear_combination (-1 : ℝ) * k1 - k2
  have hconst : ∀ s, HasDerivAt (fun s => u s x - R s) 0 s := fun s => by
    have d := (hdt s x).sub (hRd s)
    rwa [sub_self] at d
  have h0 := is_const_of_deriv_eq_zero (fun s => (hconst s).differentiableAt)
    (fun s => (hconst s).deriv) t 0
  have hR0 : R 0 = u 0 x := by
    simp only [hR, mul_zero, sub_zero, add_zero, sub_self]
    ring
  rw [hR0, sub_self, sub_eq_zero] at h0
  rw [h0, hint]

/-- **Every solution is `f(x - ct) + g(x + ct)`** with twice continuously differentiable `f` and
`g`. -/
theorem IsWave1D.exists_waves (h : IsWave1D c u) (hc : c ≠ 0) :
    ∃ f g : ℝ → ℝ, ContDiff ℝ 2 f ∧ ContDiff ℝ 2 g ∧
      ∀ t x, u t x = f (x - c * t) + g (x + c * t) := by
  set u₁ : ℝ → ℝ := fun y => deriv (fun s => u s y) 0 with hu₁
  have e₁ : u₁ = fun y => fstDeriv ↿u (0, y) := funext fun y =>
    (hasDerivAt_fstDeriv (p := (0, y)) (h.contDiff.differentiable two_ne_zero _)).deriv
  have hu₁c : ContDiff ℝ 1 u₁ := by
    rw [e₁]
    exact (contDiff_fstDeriv (n := 1) h.contDiff).comp (contDiff_const.prodMk contDiff_id)
  set G : ℝ → ℝ := fun y => ∫ z in (0 : ℝ)..y, u₁ z with hG
  have hGd : ∀ y, HasDerivAt G (u₁ y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hu₁c.continuous.intervalIntegrable _ _)
      (hu₁c.continuous.stronglyMeasurableAtFilter _ _) hu₁c.continuous.continuousAt
  have hG2 : ContDiff ℝ 2 G := by
    have e : deriv G = u₁ := funext fun y => (hGd y).deriv
    rw [show (2 : ℕ∞ω) = 1 + 1 from one_add_one_eq_two.symm, contDiff_succ_iff_deriv]
    exact ⟨fun y => (hGd y).differentiableAt, by simp, e ▸ hu₁c⟩
  have hu0 : ContDiff ℝ 2 (u 0) := h.contDiff.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun y => u 0 y / 2 - (2 * c)⁻¹ * G y, fun y => u 0 y / 2 + (2 * c)⁻¹ * G y,
    (hu0.div_const 2).sub (contDiff_const.mul hG2), (hu0.div_const 2).add (contDiff_const.mul hG2),
    fun t x => ?_⟩
  have hint : ∫ y in (x - c * t)..(x + c * t), u₁ y = G (x + c * t) - G (x - c * t) :=
    (intervalIntegral.integral_interval_sub_left (hu₁c.continuous.intervalIntegrable _ _)
      (hu₁c.continuous.intervalIntegrable _ _)).symm
  rw [h.dAlembert hc t x, hint]
  ring

/-- **The initial values determine the wave**: two solutions with the same `u` and `∂_t u` at
`t = 0` are equal. -/
theorem IsWave1D.eq_of_initial (hu : IsWave1D c u) (hv : IsWave1D c v) (hc : c ≠ 0)
    (h0 : ∀ x, u 0 x = v 0 x)
    (h1 : ∀ x, deriv (fun s => u s x) 0 = deriv (fun s => v s x) 0) : u = v := by
  funext t x
  simp only [hu.dAlembert hc t x, hv.dAlembert hc t x, h0, h1]

/-- **Existence**: for a `C²` initial value `u₀` and a `C¹` initial velocity `u₁` d'Alembert's
formula is a solution with these initial values. -/
theorem isWave1D_dAlembert (hc : c ≠ 0) {u₀ u₁ : ℝ → ℝ} (h0 : ContDiff ℝ 2 u₀)
    (h1 : ContDiff ℝ 1 u₁) :
    let w : ℝ → ℝ → ℝ := fun t x =>
      (u₀ (x - c * t) + u₀ (x + c * t)) / 2 + (2 * c)⁻¹ * ∫ y in (x - c * t)..(x + c * t), u₁ y
    IsWave1D c w ∧ (∀ x, w 0 x = u₀ x) ∧ ∀ x, deriv (fun s => w s x) 0 = u₁ x := by
  intro w
  set G : ℝ → ℝ := fun y => ∫ z in (0 : ℝ)..y, u₁ z with hG
  have hGd : ∀ y, HasDerivAt G (u₁ y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (h1.continuous.intervalIntegrable _ _)
      (h1.continuous.stronglyMeasurableAtFilter _ _) h1.continuous.continuousAt
  have hG2 : ContDiff ℝ 2 G := by
    have e : deriv G = u₁ := funext fun y => (hGd y).deriv
    rw [show (2 : ℕ∞ω) = 1 + 1 from one_add_one_eq_two.symm, contDiff_succ_iff_deriv]
    exact ⟨fun y => (hGd y).differentiableAt, by simp, e ▸ h1⟩
  have hw : w = fun t x => (u₀ (x - c * t) / 2 - (2 * c)⁻¹ * G (x - c * t))
      + (u₀ (x + c * t) / 2 + (2 * c)⁻¹ * G (x + c * t)) := by
    funext t x
    have hint : ∫ y in (x - c * t)..(x + c * t), u₁ y = G (x + c * t) - G (x - c * t) :=
      (intervalIntegral.integral_interval_sub_left (h1.continuous.intervalIntegrable _ _)
        (h1.continuous.intervalIntegrable _ _)).symm
    simp only [w, hint]
    ring
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · rw [hw]
    exact isWave1D_add c (f := fun y => u₀ y / 2 - (2 * c)⁻¹ * G y)
      (g := fun y => u₀ y / 2 + (2 * c)⁻¹ * G y)
      ((h0.div_const 2).sub (contDiff_const.mul hG2))
      ((h0.div_const 2).add (contDiff_const.mul hG2))
  · simp only [w, mul_zero, sub_zero, add_zero, intervalIntegral.integral_same]
    ring
  · have hm : HasDerivAt (fun s => x - c * s) (-c) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul c).const_sub x
    have hp : HasDerivAt (fun s => x + c * s) c 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul c).const_add x
    have du : ∀ y, HasDerivAt u₀ (deriv u₀ y) y := fun y =>
      (h0.differentiable two_ne_zero y).hasDerivAt
    have d := ((((du _).comp 0 hm).div_const 2).sub (((hGd _).comp 0 hm).const_mul
      (2 * c)⁻¹)).add ((((du _).comp 0 hp).div_const 2).add (((hGd _).comp 0 hp).const_mul
      (2 * c)⁻¹))
    rw [hw]
    refine d.deriv.trans ?_
    simp only [mul_zero, sub_zero, add_zero]
    field_simp
    ring

end PhysicsMath.FluidDynamics.Sound
