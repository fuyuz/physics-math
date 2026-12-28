module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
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
  let w : Fin 3 → ℝ × ℝ → ℝ := fun i z => fderiv ℝ (g i) z (0, 1)
  have hw : ∀ i, ContDiff ℝ 1 (w i) := fun i =>
    ((hg i).fderiv_right (by norm_num)).clm_apply contDiff_const
  have hsl : ∀ t s : ℝ, HasDerivAt (fun r : ℝ => (t, r)) ((0 : ℝ), (1 : ℝ)) s := fun t s =>
    (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  have htl : ∀ t s : ℝ, HasDerivAt (fun r : ℝ => (r, s)) ((1 : ℝ), (0 : ℝ)) t := fun t s =>
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  have hds : ∀ t s i, HasDerivAt (fun r => γ t r i) (w i (t, s)) s := fun t s i =>
    ((hg i).differentiable two_ne_zero (t, s)).hasFDerivAt.comp_hasDerivAt s (hsl t s)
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
  let F' : ℝ → ℝ → ℝ := fun t s => fderiv ℝ G (t, s) (0, 1)
  have hF'c : Continuous fun z : ℝ × ℝ => F' z.1 z.2 :=
    (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hFc : Continuous fun z : ℝ × ℝ => F z.1 z.2 :=
    continuous_finsetSum _ fun i _ => (hvc i).continuous.mul (hw i).continuous
  have hGs : ∀ t s, HasDerivAt (fun r => G (t, r)) (F' t s) s := fun t s =>
    (hG.differentiable one_ne_zero (t, s)).hasFDerivAt.comp_hasDerivAt s (hsl t s)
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
        (fderiv ℝ (fun z => v (c z) i) (t, s) (0, 1)) s := fun i =>
      ((hvc i).differentiable one_ne_zero (t, s)).hasFDerivAt.comp_hasDerivAt s (hsl t s)
    -- `∂_t ∂_s γ = ∂_s ∂_t γ = ∂_s (v (t, γ))`
    have hwt : ∀ i, HasDerivAt (fun τ => w i (τ, s))
        (fderiv ℝ (fun z => v (c z) i) (t, s) (0, 1)) t := by
      intro i
      have h1 : HasDerivAt (fun τ => w i (τ, s)) (fderiv ℝ (w i) (t, s) (1, 0)) t :=
        HasFDerivAt.comp_hasDerivAt (l := w i) t
          ((hw i).differentiable one_ne_zero (t, s)).hasFDerivAt (htl t s)
      refine h1.congr_deriv ?_
      have hd : DifferentiableAt ℝ (fderiv ℝ (g i)) (t, s) :=
        ((hg i).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _
      have hap : ∀ a b : ℝ × ℝ, fderiv ℝ (fun z => fderiv ℝ (g i) z a) (t, s) b
          = fderiv ℝ (fderiv ℝ (g i)) (t, s) b a := by
        intro a b
        rw [fderiv_clm_apply hd (differentiableAt_const _)]
        simp
      have ht : (fun z => fderiv ℝ (g i) z (1, 0)) = fun z => v (c z) i := by
        funext z
        have h2 : HasDerivAt (fun τ => g i (τ, z.2)) (fderiv ℝ (g i) z (1, 0)) z.1 :=
          HasFDerivAt.comp_hasDerivAt (l := g i) z.1
            ((hg i).differentiable two_ne_zero z).hasFDerivAt (htl z.1 z.2)
        exact h2.unique (hasDerivAt_pi.1 (hγ.moves z.1 z.2) i)
      rw [← ht]
      change fderiv ℝ (fun z => fderiv ℝ (g i) z (0, 1)) (t, s) (1, 0) = _
      rw [hap, hap]
      exact ((hg i).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hDv i).mul (hwt i)
    refine hsum.congr_deriv ?_
    have hG' : HasDerivAt (fun r => G (t, r))
        (1 / 2 * ∑ i, 2 * v (c (t, s)) i * fderiv ℝ (fun z => v (c z) i) (t, s) (0, 1)
          - ∑ i, w i (t, s) * partialDeriv i.succ h (c (t, s))
          - ∑ i, w i (t, s) * partialDeriv i.succ Φ (c (t, s))) s := by
      have hsq : ∀ i, HasDerivAt (fun r => v (c (t, r)) i ^ 2)
          (2 * v (c (t, s)) i * fderiv ℝ (fun z => v (c z) i) (t, s) (0, 1)) s := fun i => by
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
    have hK : IsCompact (Icc (t - 1) (t + 1) ×ˢ [[0, L]]) := isCompact_Icc.prod isCompact_uIcc
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'c.continuousOn
    have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (F := F) (F' := F') (x₀ := t) (a := 0) (b := L) (bound := fun _ => M)
      (s := Icc (t - 1) (t + 1)) (Icc_mem_nhds (by linarith) (by linarith))
      (Filter.Eventually.of_forall fun τ =>
        (hFc.comp (Continuous.prodMk_right τ)).aestronglyMeasurable)
      ((hFc.comp (Continuous.prodMk_right t)).intervalIntegrable _ _)
      (hF'c.comp (Continuous.prodMk_right t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s hs τ hτ => hM (τ, s) ⟨hτ, uIoc_subset_uIcc hs⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun s _ τ _ => hFt τ s)
    rw [hΓ]
    exact hmain.2.congr_deriv (hzero t)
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
