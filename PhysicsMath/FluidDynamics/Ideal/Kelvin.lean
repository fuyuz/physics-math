module

public import PhysicsMath.Mathematics.PlaneDerivatives
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.FluidDynamics.Ideal.Bernoulli

/-!
# Kelvin's circulation theorem

In an ideal fluid of constant density, or a barotropic one, in a potential force field, the
circulation of the velocity around a closed curve that moves with the fluid does not change.

## Physical assumptions
- Euler's equation (`SolvesEuler`, from `Postulates.lean` and the balance of momentum).
- The body force has a potential, and the density is constant or the fluid is barotropic. The
  density is nowhere zero. The flow need not be steady.

## Main definitions
- `circulation v γ L t`: `∫ v · ∂_s γ ds` over one period `L` at the time `t`
- `IsMaterialLoop v γ L`: a twice continuously differentiable family of closed curves that moves
  with the fluid

## Main results
- `SolvesEuler.circulation_eq`: the circulation around a material loop does not depend on the time
- `SolvesEuler.circulation_eq_const_density`: the same for a constant density

## Not covered
- The existence of material loops, that is, of the flow of the velocity field.
- Boundaries, shock waves and viscosity.

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §8
-/

@[expose] public section

open MeasureTheory Set PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped Interval

namespace PhysicsMath.FluidDynamics.Ideal

/-- The **circulation** `∫ v · ∂_s γ ds` of the velocity around the curve `γ t` over one period. -/
noncomputable def circulation (v : VectorField) (γ : ℝ → ℝ → Fin 3 → ℝ) (L t : ℝ) : ℝ :=
  ∫ s in (0)..L, ∑ i, v (event t (γ t s)) i * deriv (fun r => γ t r i) s

/-- A family of closed curves `γ t`, with period `L`, that moves with the fluid: every point
`γ t s` with fixed label `s` moves with the velocity of the fluid there. -/
structure IsMaterialLoop (v : VectorField) (γ : ℝ → ℝ → Fin 3 → ℝ) (L : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 fun z : ℝ × ℝ => γ z.1 z.2
  periodic : ∀ t s, γ t (s + L) = γ t s
  /-- `∂_t γ = v (t, γ)`. -/
  moves : ∀ t s, HasDerivAt (fun τ => γ τ s) (v (event t (γ t s))) t

variable {ρ p h Φ : ScalarField} {v : VectorField} {ρ₀ L : ℝ} {γ : ℝ → ℝ → Fin 3 → ℝ}

/-- **Kelvin's circulation theorem**, barotropic form: the circulation around a closed curve that
moves with the fluid does not depend on the time. -/
theorem SolvesEuler.circulation_eq (he : SolvesEuler ρ v p (potentialForce Φ))
    (hρ : ∀ x, ρ x ≠ 0) (hh : ContDiff ℝ 1 h)
    (hhp : ∀ x (i : Fin 3), partialDeriv i.succ h x = partialDeriv i.succ p x / ρ x)
    (hΦ : ContDiff ℝ 1 Φ) (hγ : IsMaterialLoop v γ L) (t₁ t₂ : ℝ) :
    circulation v γ L t₁ = circulation v γ L t₂ := by
  -- the components of the curve as functions of `(t, s)`
  let g : Fin 3 → ℝ × ℝ → ℝ := fun i z => γ z.1 z.2 i
  have hg : ∀ i, ContDiff ℝ 2 (g i) := fun i => contDiff_pi.1 hγ.contDiff i
  -- `w_i = ∂_s γ_i`
  let w : Fin 3 → ℝ × ℝ → ℝ := fun i => sndDeriv (g i)
  have hw : ∀ i, ContDiff ℝ 1 (w i) := fun i => contDiff_sndDeriv (n := 1) (hg i)
  have hds : ∀ t s i, HasDerivAt (fun r => γ t r i) (w i (t, s)) s := fun t s i =>
    hasDerivAt_sndDeriv (p := (t, s)) ((hg i).differentiable two_ne_zero _)
  -- the event `(t, γ t s)` as a function of `(t, s)`
  let c : ℝ × ℝ → Event := fun z => event z.1 (γ z.1 z.2)
  have hc : ContDiff ℝ 1 c := by
    refine contDiff_pi.2 fun κ => ?_
    refine Fin.cases ?_ (fun i => ?_) κ
    · exact contDiff_fst
    · exact (hg i).of_le one_le_two
  have hvc : ∀ i, ContDiff ℝ 1 fun z => v (c z) i := fun i =>
    (contDiff_pi.1 he.contDiff_velocity i).comp hc
  -- the integrand, its time derivative and the function whose `s`-derivative that is
  let F : ℝ → ℝ → ℝ := fun t s => ∑ i, v (c (t, s)) i * w i (t, s)
  let G : ℝ × ℝ → ℝ := fun z => 1 / 2 * ∑ i, v (c z) i ^ 2 - h (c z) - Φ (c z)
  have hG : ContDiff ℝ 1 G :=
    ((contDiff_const.mul (ContDiff.sum fun i _ => (hvc i).pow 2)).sub (hh.comp hc)).sub
      (hΦ.comp hc)
  let F' : ℝ → ℝ → ℝ := fun t s => sndDeriv G (t, s)
  have hF'c : Continuous fun z : ℝ × ℝ => F' z.1 z.2 := (contDiff_sndDeriv (n := 0) hG).continuous
  have hFc : Continuous fun z : ℝ × ℝ => F z.1 z.2 :=
    continuous_finsetSum _ fun i _ => (hvc i).continuous.mul (hw i).continuous
  have hGs : ∀ t s, HasDerivAt (fun r => G (t, r)) (F' t s) s := fun t s =>
    hasDerivAt_sndDeriv (p := (t, s)) (hG.differentiable one_ne_zero _)
  have hFt : ∀ t s, HasDerivAt (fun τ => F τ s) (F' t s) t := by
    intro t s
    -- the velocity along the time and along the curve
    have hDv : ∀ i, HasDerivAt (fun τ => v (c (τ, s)) i)
        (-partialDeriv i.succ h (c (t, s)) - partialDeriv i.succ Φ (c (t, s))) t := by
      intro i
      have h1 := hasDerivAt_along (f := fun y => v y i) (τ := fun τ => τ)
        ((contDiff_pi.1 he.contDiff_velocity i).differentiable one_ne_zero _)
        (hasDerivAt_id t) (hγ.moves t s)
      rw [one_mul] at h1
      refine h1.congr_deriv ?_
      have h2 := he.eq (c (t, s)) i
      simp only [materialDeriv, potentialForce] at h2
      change _ = _
      refine mul_left_cancel₀ (hρ (c (t, s))) ?_
      have hr := hρ (c (t, s))
      rw [h2, hhp]
      field_simp
      ring
    have hcs : HasDerivAt (fun r => c (t, r)) (event 0 fun i => w i (t, s)) s :=
      hasDerivAt_event (hasDerivAt_const s t) (hasDerivAt_pi.2 fun i => hds t s i)
    have hvs : ∀ i, HasDerivAt (fun r => v (c (t, r)) i)
        (sndDeriv (fun z => v (c z) i) (t, s)) s := fun i =>
      hasDerivAt_sndDeriv (p := (t, s)) ((hvc i).differentiable one_ne_zero _)
    -- `∂_t ∂_s γ = ∂_s ∂_t γ = ∂_s (v (t, γ))`
    have hwt : ∀ i, HasDerivAt (fun τ => w i (τ, s))
        (sndDeriv (fun z => v (c z) i) (t, s)) t := by
      intro i
      have h1 := hasDerivAt_fstDeriv (p := (t, s)) ((hw i).differentiable one_ne_zero _)
      have ht : fstDeriv (g i) = fun z => v (c z) i := funext fun z =>
        (hasDerivAt_fstDeriv ((hg i).differentiable two_ne_zero z)).unique
          (hasDerivAt_pi.1 (hγ.moves z.1 z.2) i)
      rwa [show fstDeriv (w i) = sndDeriv (fstDeriv (g i)) from
        fstDeriv_sndDeriv_comm (hg i), ht] at h1
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hDv i).mul (hwt i)
    refine hsum.congr_deriv ?_
    have hG' : HasDerivAt (fun r => G (t, r))
        (1 / 2 * ∑ i, 2 * v (c (t, s)) i * sndDeriv (fun z => v (c z) i) (t, s)
          - ∑ i, w i (t, s) * partialDeriv i.succ h (c (t, s))
          - ∑ i, w i (t, s) * partialDeriv i.succ Φ (c (t, s))) s := by
      have hsq : ∀ i, HasDerivAt (fun r => v (c (t, r)) i ^ 2)
          (2 * v (c (t, s)) i * sndDeriv (fun z => v (c z) i) (t, s)) s := fun i => by
        simpa using (hvs i).fun_pow 2
      have hha := hasDerivAt_along (f := h) (τ := fun _ => t)
        (hh.differentiable one_ne_zero _) (hasDerivAt_const s t)
        (hasDerivAt_pi.2 fun i => hds t s i)
      have hΦa := hasDerivAt_along (f := Φ) (τ := fun _ => t)
        (hΦ.differentiable one_ne_zero _) (hasDerivAt_const s t)
        (hasDerivAt_pi.2 fun i => hds t s i)
      rw [zero_mul, zero_add] at hha hΦa
      exact (((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hsq i).const_mul
        (1 / 2 : ℝ)).sub hha).sub hΦa
    rw [(hGs t s).unique hG', Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  -- differentiate under the integral
  have hΓ : circulation v γ L = fun t => ∫ s in (0)..L, F t s := by
    funext t
    refine intervalIntegral.integral_congr fun s _ => Finset.sum_congr rfl fun i _ => ?_
    rw [(hds t s i).deriv]
  have hzero : ∀ t, ∫ s in (0)..L, F' t s = 0 := by
    intro t
    have hcont : Continuous (F' t) := hF'c.comp (Continuous.prodMk_right t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hGs t s)
      (hcont.intervalIntegrable _ _), sub_eq_zero]
    have hper : γ t L = γ t 0 := by simpa using hγ.periodic t 0
    simp only [G, c, hper]
  have hder : ∀ t, HasDerivAt (circulation v γ L) 0 t := by
    intro t
    rw [hΓ]
    exact (hasDerivAt_intervalIntegral_of_continuous (F := F) (F' := F')
      (fun τ => hFc.comp (Continuous.prodMk_right τ)) hF'c (fun τ s => hFt τ s) t).congr_deriv
      (hzero t)
  exact is_const_of_deriv_eq_zero (fun t => (hder t).differentiableAt) (fun t => (hder t).deriv)
    t₁ t₂

/-- **Kelvin's circulation theorem** for a constant density. -/
theorem SolvesEuler.circulation_eq_const_density
    (he : SolvesEuler (fun _ => ρ₀) v p (potentialForce Φ)) (hρ : ρ₀ ≠ 0) (hΦ : ContDiff ℝ 1 Φ)
    (hγ : IsMaterialLoop v γ L) (t₁ t₂ : ℝ) : circulation v γ L t₁ = circulation v γ L t₂ :=
  he.circulation_eq (fun _ => hρ) (he.contDiff_pressure.div_const ρ₀)
    (fun y i => partialDeriv_div_const
      (he.contDiff_pressure.differentiable one_ne_zero y) ρ₀ i.succ) hΦ hγ t₁ t₂

end PhysicsMath.FluidDynamics.Ideal
