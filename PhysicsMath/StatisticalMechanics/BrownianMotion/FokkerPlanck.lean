module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The Fokker–Planck (Smoluchowski) equation in a potential

In the overdamped limit, the probability density `p(t, x)` of a Brownian particle in a potential `V`
obeys `∂ₜp = -∂ₓJ` with the current `J = -(p V'/γ + D ∂ₓp)`, that is,
`∂ₜp = ∂ₓ(p V'/γ) + D ∂ₓ²p`. For a potential that is not constant, the canonical density
`e^{-V/T}` has no current, and is stationary, if and only if `D = T/γ` (Einstein's relation). Then
the free energy `∫ p V + T ∫ p log p` does not increase. The Boltzmann constant is `1`.

For `V = 0` this is the diffusion equation, solved in `Mathematics/HeatKernel.lean`.

## Physical assumptions
The Fokker–Planck equation itself is a hypothesis of the theorems about solutions in this file. It
is derived from the Langevin equation in `ForceField/FokkerPlanck.lean`
(`VectorEnsemble.hasDerivAt_density_one_dim`), for Lipschitz forces and regular densities.

The free energy is treated on a bounded interval `[a, b]` without current at the ends.

## Main definitions
- `probabilityCurrent`: `J = -(p V'/γ + D p')`
- `freeEnergy`: `∫ (p V + T p log p)`

## Main results
- `probabilityCurrent_canonical_eq_zero_iff`: no current in the canonical density iff `D = T/γ`
- `deriv_probabilityCurrent_canonical_eq_zero_iff`: on the whole line, it is stationary iff
  `D = T/γ`
- `eq_canonical_of_probabilityCurrent_eq_zero`: it is the only density without current
- `hasDerivAt_freeEnergy`: `dF/dt = -∫ γ J²/p`
- `antitone_freeEnergy`: the free energy does not increase

## References
- H. Risken, *The Fokker–Planck Equation*, Springer (1989), Ch. 5
-/

@[expose] public section

open Real MeasureTheory Set intervalIntegral

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

variable {γ D T : ℝ} {V p : ℝ → ℝ}

/-- The probability current `J = -(p V'/γ + D p')`: drift with the velocity `-V'/γ` and
diffusion. -/
noncomputable def probabilityCurrent (γ D : ℝ) (V p : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(p x * deriv V x / γ + D * deriv p x)

/-- The current of the density `c e^{-V/T}`. -/
theorem probabilityCurrent_canonical {x : ℝ} (hV : DifferentiableAt ℝ V x) (c : ℝ) :
    probabilityCurrent γ D V (fun x => c * exp (-V x / T)) x
      = -(γ⁻¹ - D / T) * (c * exp (-V x / T) * deriv V x) := by
  have h : HasDerivAt (fun x => c * exp (-V x / T))
      (c * (exp (-V x / T) * (-deriv V x / T))) x :=
    ((hV.hasDerivAt.fun_neg.div_const T).exp).const_mul c
  rw [probabilityCurrent, h.deriv]
  ring

private theorem eq_const_of_deriv_eq_zero (hV : Differentiable ℝ V) (h : ∀ x, deriv V x = 0)
    (x y : ℝ) : V x = V y :=
  is_const_of_deriv_eq_zero hV h x y

/-- **Einstein's relation from equilibrium.** For a potential that is not constant, the canonical
density at temperature `T` carries no current if and only if `D = T/γ`. -/
theorem probabilityCurrent_canonical_eq_zero_iff (hT : T ≠ 0)
    (hV : Differentiable ℝ V) (hne : ∃ x y, V x ≠ V y) {c : ℝ} (hc : c ≠ 0) :
    (∀ x, probabilityCurrent γ D V (fun x => c * exp (-V x / T)) x = 0) ↔ D = T / γ := by
  have hiff : γ⁻¹ - D / T = 0 ↔ D = T / γ := by
    rw [sub_eq_zero, eq_div_iff hT, inv_mul_eq_div, eq_comm]
  rw [← hiff]
  constructor
  · intro h
    by_contra h0
    obtain ⟨x, y, hxy⟩ := hne
    refine hxy (eq_const_of_deriv_eq_zero hV (fun z => ?_) x y)
    have hz := h z
    rw [probabilityCurrent_canonical (hV z)] at hz
    exact (mul_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left (neg_ne_zero.2 h0))).resolve_left
      (mul_ne_zero hc (exp_pos _).ne')
  · intro h x
    rw [probabilityCurrent_canonical (hV x), h, neg_zero, zero_mul]

/-- On the whole line, the canonical density is **stationary** (`∂ₓJ = 0`) if and only if
`D = T/γ`, for a potential that is not constant. -/
theorem deriv_probabilityCurrent_canonical_eq_zero_iff (hT : T ≠ 0)
    (hV : ContDiff ℝ 2 V) (hne : ∃ x y, V x ≠ V y) :
    (∀ x, deriv (probabilityCurrent γ D V fun x => exp (-V x / T)) x = 0) ↔ D = T / γ := by
  have hVd : Differentiable ℝ V := hV.differentiable two_ne_zero
  have hVd' : Differentiable ℝ (deriv V) := hV.differentiable_deriv_two
  have hiff := probabilityCurrent_canonical_eq_zero_iff (γ := γ) (D := D) hT hVd hne
    (one_ne_zero (α := ℝ))
  simp only [one_mul] at hiff
  have hJ : probabilityCurrent γ D V (fun x => exp (-V x / T))
      = fun x => -(γ⁻¹ - D / T) * (exp (-V x / T) * deriv V x) := by
    funext x
    simpa only [one_mul] using probabilityCurrent_canonical (γ := γ) (D := D) (T := T) (hVd x) 1
  constructor
  · intro h
    by_contra h0
    have hk : γ⁻¹ - D / T ≠ 0 := by
      rw [Ne, sub_eq_zero, eq_comm, div_eq_iff hT, inv_mul_eq_div]
      exact h0
    -- The current is constant, so `(e^{-V/T})'` is constant and `e^{-V/T}` is affine.
    have hdiff : Differentiable ℝ (probabilityCurrent γ D V fun x => exp (-V x / T)) := by
      rw [hJ]
      fun_prop
    have hconst : ∀ x, exp (-V x / T) * deriv V x = exp (-V 0 / T) * deriv V 0 := by
      intro x
      have := is_const_of_deriv_eq_zero hdiff h x 0
      rw [hJ] at this
      exact mul_left_cancel₀ (neg_ne_zero.2 hk) this
    set k := exp (-V 0 / T) * deriv V 0 with hkdef
    have haff : ∀ x, exp (-V x / T) = exp (-V 0 / T) - k / T * x := by
      intro x
      have hd : ∀ z, HasDerivAt (fun z => exp (-V z / T) + k / T * z) 0 z := by
        intro z
        have h1 := (((hVd z).hasDerivAt.fun_neg.div_const T).exp).fun_add
          ((hasDerivAt_id z).const_mul (k / T))
        refine h1.congr_deriv ?_
        rw [← hconst z]
        ring
      have := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
        (fun z => (hd z).deriv) x 0
      simp only [mul_zero, add_zero] at this
      linarith
    have hk0 : k = 0 := by
      by_contra hk0
      have := haff (exp (-V 0 / T) / (k / T))
      rw [mul_div_cancel₀ _ (div_ne_zero hk0 hT), sub_self] at this
      exact (exp_pos _).ne' this
    obtain ⟨x, y, hxy⟩ := hne
    refine hxy (eq_const_of_deriv_eq_zero hVd (fun z => ?_) x y)
    have := hconst z
    rw [hk0] at this
    exact (mul_eq_zero.1 this).resolve_left (exp_pos _).ne'
  · intro h x
    have h0 := hiff.2 h
    rw [show (probabilityCurrent γ D V fun x => exp (-V x / T)) = fun _ => 0 from funext h0,
      deriv_const]

/-- **The canonical density is the only one without current**, when `D = T/γ`. -/
theorem eq_canonical_of_probabilityCurrent_eq_zero (hγ : γ ≠ 0) (hT : T ≠ 0)
    (hV : Differentiable ℝ V) (hp : Differentiable ℝ p)
    (h : ∀ x, probabilityCurrent γ (T / γ) V p x = 0) :
    ∀ x, p x = p 0 * exp (V 0 / T) * exp (-V x / T) := by
  have hd : ∀ x, HasDerivAt (fun x => p x * exp (V x / T)) 0 x := by
    intro x
    have h1 := (hp x).hasDerivAt.fun_mul (((hV x).hasDerivAt.div_const T).exp)
    refine h1.congr_deriv ?_
    have h2 := h x
    rw [probabilityCurrent, neg_eq_zero] at h2
    have h3 : deriv p x = -(p x * deriv V x / T) := by
      field_simp at h2 ⊢
      linarith
    rw [h3]
    ring
  intro x
  have := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) x 0
  rw [← this, mul_assoc, ← exp_add, neg_div, add_neg_cancel, exp_zero, mul_one]

/-! ### The free energy -/

/-- The free energy `F = U - TS = ∫ p V + T ∫ p log p` of the density `p` on `[a, b]`. -/
noncomputable def freeEnergy (T : ℝ) (V p : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in a..b, (p x * V x + T * (p x * log (p x)))

/-- **The rate of change of the free energy** for a solution of the Fokker–Planck equation with
`D = T/γ` and without current at the ends: `dF/dt = -∫ γ J²/p`. -/
theorem hasDerivAt_freeEnergy {a b : ℝ} (hab : a ≤ b) (hγ : γ ≠ 0) {p : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hV : ContDiff ℝ 2 V)
    (hpos : ∀ t, ∀ x ∈ Icc a b, 0 < p t x)
    (heq : ∀ t, ∀ x ∈ Icc a b, HasDerivAt (fun s => p s x)
      (-deriv (probabilityCurrent γ (T / γ) V (p t)) x) t)
    (ha : ∀ t, probabilityCurrent γ (T / γ) V (p t) a = 0)
    (hb : ∀ t, probabilityCurrent γ (T / γ) V (p t) b = 0) (t : ℝ) :
    HasDerivAt (fun s => freeEnergy T V (p s) a b)
      (-∫ x in a..b, γ * probabilityCurrent γ (T / γ) V (p t) x ^ 2 / p t x) t := by
  have hVd : Differentiable ℝ V := hV.differentiable two_ne_zero
  have hVd' : Differentiable ℝ (deriv V) := hV.differentiable_deriv_two
  have hV' : Continuous (deriv V) := hVd'.continuous
  have hpc : Continuous (Function.uncurry p) := hp.continuous
  -- The partial derivative with respect to time.
  set pt : ℝ → ℝ → ℝ := fun s x => fderiv ℝ (Function.uncurry p) (s, x) (1, 0) with hpt
  have hptc : Continuous (Function.uncurry pt) :=
    (hp.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hdt : ∀ s x, HasDerivAt (fun s => p s x) (pt s x) s := by
    intro s x
    have h1 : HasFDerivAt (Function.uncurry p) (fderiv ℝ (Function.uncurry p) (s, x)) (s, x) :=
      (hp.differentiable two_ne_zero _).hasFDerivAt
    exact h1.comp_hasDerivAt (f := fun s => (s, x)) s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  have hps : ∀ s, ContDiff ℝ 2 (p s) := fun s => hp.comp (contDiff_prodMk_right s)
  have hpd : ∀ s, Differentiable ℝ (p s) := fun s => (hps s).differentiable two_ne_zero
  have hpd' : ∀ s, Differentiable ℝ (deriv (p s)) := fun s => (hps s).differentiable_deriv_two
  -- Differentiation under the integral sign.
  set K : Set (ℝ × ℝ) := Icc (t - 1) (t + 1) ×ˢ Icc a b with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  set G : ℝ → ℝ → ℝ := fun s x => pt s x * (V x + T * log (p s x) + T) with hG
  have hGc : ContinuousOn (Function.uncurry G) K := by
    refine hptc.continuousOn.mul
      (((hV.continuous.comp continuous_snd).continuousOn.add
        (continuousOn_const.mul (hpc.continuousOn.log fun z hz => ?_))).add continuousOn_const)
    exact (hpos z.1 z.2 hz.2).ne'
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hGc
  have huIoc : uIoc a b ⊆ Icc a b := by
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  have hFc : ∀ s, ContinuousOn (fun x => p s x * V x + T * (p s x * log (p s x))) (Icc a b) := by
    intro s
    have h1 : ContinuousOn (p s) (Icc a b) := (hpd s).continuous.continuousOn
    exact (h1.mul hV.continuous.continuousOn).add
      (continuousOn_const.mul (h1.mul (h1.log fun x hx => (hpos s x hx).ne')))
  have hGs : ∀ s, ContinuousOn (G s) (Icc a b) := by
    intro s
    have h1 : Continuous (pt s) := hptc.comp (Continuous.prodMk_right s)
    exact h1.continuousOn.mul ((hV.continuous.continuousOn.add (continuousOn_const.mul
      ((hpd s).continuous.continuousOn.log fun x hx => (hpos s x hx).ne'))).add continuousOn_const)
  have hmeas : ∀ f : ℝ → ℝ, ContinuousOn f (Icc a b) →
      AEStronglyMeasurable f (volume.restrict (uIoc a b)) := fun f hf =>
    (hf.mono huIoc).aestronglyMeasurable measurableSet_uIoc
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => p s x * V x + T * (p s x * log (p s x))) (F' := G) (bound := fun _ => C)
    (s := Icc (t - 1) (t + 1)) (x₀ := t) (a := a) (b := b) (μ := volume)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun s => hmeas _ (hFc s))
    ((huIcc ▸ hFc t).intervalIntegrable) (hmeas _ (hGs t))
    (ae_of_all _ fun x hx s hs => hC (s, x) ⟨hs, huIoc hx⟩) intervalIntegrable_const
    (ae_of_all _ fun x hx s _ => by
      have h0 := (hpos s x (huIoc hx)).ne'
      have h1 := hdt s x
      refine ((h1.mul_const (V x)).fun_add ((h1.fun_mul (h1.log h0)).const_mul T)).congr_deriv ?_
      simp only [hG]
      field_simp
      ring)).2
  refine hmain.congr_deriv ?_
  -- Insert the equation of motion and integrate by parts.
  set J := probabilityCurrent γ (T / γ) V (p t) with hJ
  have hJd : Differentiable ℝ J := by
    rw [hJ]
    unfold probabilityCurrent
    exact ((((hpd t).mul hVd').div_const γ).add ((hpd' t).const_mul _)).neg
  have hJ' : ∀ x ∈ Icc a b, pt t x = -deriv J x := fun x hx =>
    (hdt t x).unique (heq t x hx)
  have hJ'c : ContinuousOn (deriv J) (Icc a b) := by
    have h1 : Continuous (pt t) := hptc.comp (Continuous.prodMk_right t)
    refine h1.neg.continuousOn.congr fun x hx => ?_
    rw [Pi.neg_apply, hJ' x hx, neg_neg]
  set h : ℝ → ℝ := fun x => V x + T * log (p t x) + T with hh
  set h' : ℝ → ℝ := fun x => deriv V x + T * (deriv (p t) x / p t x) with hh'
  have hhd : ∀ x ∈ Icc a b, HasDerivAt h (h' x) x := fun x hx =>
    ((hVd x).hasDerivAt.fun_add
      (((hpd t x).hasDerivAt.log (hpos t x hx).ne').const_mul T)).add_const T
  have hh'c : ContinuousOn h' (Icc a b) :=
    hV'.continuousOn.add (continuousOn_const.mul
      ((hpd' t).continuous.continuousOn.div (hpd t).continuous.continuousOn
        fun x hx => (hpos t x hx).ne'))
  have hparts := integral_mul_deriv_eq_deriv_mul (a := a) (b := b) (u := h) (v := J) (u' := h')
    (v' := deriv J) (fun x hx => hhd x (huIcc ▸ hx)) (fun x _ => (hJd x).hasDerivAt)
    (huIcc ▸ hh'c).intervalIntegrable (huIcc ▸ hJ'c).intervalIntegrable
  rw [show J a = 0 from ha t, show J b = 0 from hb t, mul_zero, mul_zero, sub_zero,
    zero_sub] at hparts
  have h1 : ∫ x in a..b, G t x = -∫ x in a..b, h x * deriv J x := by
    rw [← intervalIntegral.integral_neg]
    refine integral_congr fun x hx => ?_
    simp only [hG, hh]
    rw [hJ' x (huIcc ▸ hx)]
    ring
  rw [h1, hparts, neg_neg, ← intervalIntegral.integral_neg]
  refine integral_congr fun x hx => ?_
  have h0 := (hpos t x (huIcc ▸ hx)).ne'
  have hJx : J x = -(p t x / γ) * h' x := by
    simp only [hJ, probabilityCurrent, hh']
    field_simp
  rw [hJx]
  field_simp

/-- **The free energy does not increase**: for a solution of the Fokker–Planck equation with
`D = T/γ` and `γ > 0`, on an interval without current at its ends. -/
theorem antitone_freeEnergy {a b : ℝ} (hab : a ≤ b) (hγ : 0 < γ) {p : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 (Function.uncurry p)) (hV : ContDiff ℝ 2 V)
    (hpos : ∀ t, ∀ x ∈ Icc a b, 0 < p t x)
    (heq : ∀ t, ∀ x ∈ Icc a b, HasDerivAt (fun s => p s x)
      (-deriv (probabilityCurrent γ (T / γ) V (p t)) x) t)
    (ha : ∀ t, probabilityCurrent γ (T / γ) V (p t) a = 0)
    (hb : ∀ t, probabilityCurrent γ (T / γ) V (p t) b = 0) :
    Antitone fun t => freeEnergy T V (p t) a b := by
  have h := hasDerivAt_freeEnergy hab hγ.ne' hp hV hpos heq ha hb
  refine antitone_of_hasDerivAt_nonpos h fun t => neg_nonpos.2 ?_
  refine integral_nonneg hab fun x hx => ?_
  exact div_nonneg (mul_nonneg hγ.le (sq_nonneg _)) (hpos t x hx).le

end PhysicsMath.StatisticalMechanics.BrownianMotion
