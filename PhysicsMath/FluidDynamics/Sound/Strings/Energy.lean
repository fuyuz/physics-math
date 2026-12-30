module

public import PhysicsMath.FluidDynamics.Sound.Strings.StandingWaves
public import PhysicsMath.Mathematics.PlaneDerivatives

/-!
# The energy of a string, and uniqueness of its motion

The energy `∫ (μ (∂_t y)² + τ (∂_x y)²)/2 dx` of a string is constant if at each end
`∂_x y ∂_t y = 0` (the end is held, or free). Hence the initial displacement and velocity
determine the motion.

## Physical assumptions
The ideal string (`IsString`, `StandingWaves.lean`). The same statements hold for the sound in a
pipe.

## Main definitions
- `stringEnergy μ τ L y t`

## Main results
- `IsString.stringEnergy_eq`: conservation of energy
- `IsString.unique`: uniqueness from the initial values and the values at the ends

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §65
-/

@[expose] public section

open Set MeasureTheory PhysicsMath.Mathematics

namespace PhysicsMath.FluidDynamics.Sound

/-- The energy of a string: kinetic energy `μ (∂_t y)²/2` and the work `τ (∂_x y)²/2` of the
tension against the stretching, per length. -/
noncomputable def stringEnergy (μ τ L : ℝ) (y : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (μ * deriv (fun s => y s x) t ^ 2 + τ * deriv (y t) x ^ 2) / 2

variable {μ τ L : ℝ} {y y₁ y₂ : ℝ → ℝ → ℝ}

private theorem hasDerivAt_time_of {y : ℝ → ℝ → ℝ} (h : ContDiff ℝ 2 ↿y) (t x : ℝ) :
    HasDerivAt (fun s => y s x) (fstDeriv ↿y (t, x)) t :=
  hasDerivAt_fstDeriv (p := (t, x)) (h.differentiable two_ne_zero _)

private theorem hasDerivAt_space_of {y : ℝ → ℝ → ℝ} (h : ContDiff ℝ 2 ↿y) (t x : ℝ) :
    HasDerivAt (y t) (sndDeriv ↿y (t, x)) x :=
  hasDerivAt_sndDeriv (p := (t, x)) (h.differentiable two_ne_zero _)

private theorem stringEnergy_eq_integral (h : ContDiff ℝ 2 ↿y) (μ τ L t : ℝ) :
    stringEnergy μ τ L y t
      = ∫ x in (0 : ℝ)..L, (μ * fstDeriv ↿y (t, x) ^ 2 + τ * sndDeriv ↿y (t, x) ^ 2) / 2 := by
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [(hasDerivAt_time_of h t x).deriv, (hasDerivAt_space_of h t x).deriv]

/-- **The energy of a string is conserved**, if at each end `∂_x y ∂_t y = 0`: the end is held,
or free to move across. -/
theorem IsString.stringEnergy_eq (h : IsString μ τ L y) (hL : 0 ≤ L)
    (h0 : ∀ t, deriv (y t) 0 * deriv (fun s => y s 0) t = 0)
    (h1 : ∀ t, deriv (y t) L * deriv (fun s => y s L) t = 0) (t t' : ℝ) :
    stringEnergy μ τ L y t = stringEnergy μ τ L y t' := by
  set U : ℝ × ℝ → ℝ := ↿y with hU
  have hU2 : ContDiff ℝ 2 U := h.contDiff
  have c1 : ContDiff ℝ 1 (fstDeriv U) := contDiff_fstDeriv (n := 1) hU2
  have c2 : ContDiff ℝ 1 (sndDeriv U) := contDiff_sndDeriv (n := 1) hU2
  have c11 : Continuous (fstDeriv (fstDeriv U)) := (contDiff_fstDeriv (n := 0) c1).continuous
  have c22 : Continuous (sndDeriv (sndDeriv U)) := (contDiff_sndDeriv (n := 0) c2).continuous
  have c12 : Continuous (fstDeriv (sndDeriv U)) := (contDiff_fstDeriv (n := 0) c2).continuous
  have cs : ∀ {g : ℝ × ℝ → ℝ}, Continuous g → ∀ s, Continuous fun x => g (s, x) :=
    fun hg s => hg.comp (Continuous.prodMk_right s)
  set e : ℝ → ℝ → ℝ := fun s x => (μ * fstDeriv U (s, x) ^ 2 + τ * sndDeriv U (s, x) ^ 2) / 2
    with he
  set e' : ℝ → ℝ → ℝ := fun s x => μ * fstDeriv U (s, x) * fstDeriv (fstDeriv U) (s, x)
    + τ * sndDeriv U (s, x) * fstDeriv (sndDeriv U) (s, x) with he'
  have hd : ∀ s, HasDerivAt (fun s => ∫ x in (0 : ℝ)..L, e s x) 0 s := by
    intro s
    have d := hasDerivAt_intervalIntegral_of_continuous (F := e) (F' := e') (a := 0) (b := L)
      (fun r => (((cs c1.continuous r).pow 2).const_mul μ |>.add
        (((cs c2.continuous r).pow 2).const_mul τ)).div_const 2)
      (((continuous_const.mul c1.continuous).mul c11).add
        ((continuous_const.mul c2.continuous).mul c12))
      (fun r x => by
        have a := hasDerivAt_fstDeriv (p := (r, x)) (c1.differentiable one_ne_zero _)
        have b := hasDerivAt_fstDeriv (p := (r, x)) (c2.differentiable one_ne_zero _)
        refine ((((a.fun_pow 2).const_mul μ).add ((b.fun_pow 2).const_mul τ)).div_const
          2).congr_deriv ?_
        simp only [he']
        push_cast
        ring) s
    -- the derivative of the integrand is that of the flux `τ ∂_x y ∂_t y`
    have hflux : ∀ x, HasDerivAt (fun x => τ * (sndDeriv U (s, x) * fstDeriv U (s, x)))
        (τ * (sndDeriv (sndDeriv U) (s, x) * fstDeriv U (s, x)
          + sndDeriv U (s, x) * fstDeriv (sndDeriv U) (s, x))) x := fun x => by
      have a := hasDerivAt_sndDeriv (p := (s, x)) (c2.differentiable one_ne_zero _)
      have b := hasDerivAt_sndDeriv (p := (s, x)) (c1.differentiable one_ne_zero _)
      have hsym := congrFun (fstDeriv_sndDeriv_comm hU2) (s, x)
      rw [← hsym] at b
      exact (a.mul b).const_mul τ
    have heq : ∀ x ∈ Ioo 0 L, e' s x = τ * (sndDeriv (sndDeriv U) (s, x) * fstDeriv U (s, x)
        + sndDeriv U (s, x) * fstDeriv (sndDeriv U) (s, x)) := by
      intro x hx
      have e1 : (deriv fun r => y r x) = fun r => fstDeriv U (r, x) :=
        funext fun r => (hasDerivAt_time_of hU2 r x).deriv
      have e2 : deriv (y s) = fun z => sndDeriv U (s, z) :=
        funext fun z => (hasDerivAt_space_of hU2 s z).deriv
      have hw := h.eq s x hx
      rw [e1, e2, (hasDerivAt_fstDeriv (p := (s, x)) (c1.differentiable one_ne_zero _)).deriv,
        (hasDerivAt_sndDeriv (p := (s, x)) (c2.differentiable one_ne_zero _)).deriv] at hw
      simp only [he']
      linear_combination fstDeriv U (s, x) * hw
    have hint : ∫ x in (0 : ℝ)..L, e' s x = 0 := by
      have hae : ∫ x in (0 : ℝ)..L, e' s x
          = ∫ x in (0 : ℝ)..L, τ * (sndDeriv (sndDeriv U) (s, x) * fstDeriv U (s, x)
            + sndDeriv U (s, x) * fstDeriv (sndDeriv U) (s, x)) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume L] with x hxL hx
        rw [uIoc_of_le hL] at hx
        exact heq x ⟨hx.1, lt_of_le_of_ne hx.2 hxL⟩
      rw [hae, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hflux x)
        ((continuous_const.mul (((cs c22 s).mul (cs c1.continuous s)).add
          ((cs c2.continuous s).mul (cs c12 s)))).intervalIntegrable _ _)]
      have b0 := h0 s
      have bL := h1 s
      rw [(hasDerivAt_space_of hU2 s _).deriv, (hasDerivAt_time_of hU2 s _).deriv] at b0 bL
      rw [b0, bL, sub_self]
    rwa [hint] at d
  rw [stringEnergy_eq_integral hU2, stringEnergy_eq_integral hU2]
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t t'

/-- **The initial values determine the motion**: two motions of a string with the same
displacement and velocity at `t = 0`, which at each end have the same displacement or the same
slope at all times, are equal on the string. -/
theorem IsString.unique (h₁ : IsString μ τ L y₁) (h₂ : IsString μ τ L y₂) (hμ : 0 < μ)
    (hτ : 0 < τ) (hL : 0 < L)
    (left : (∀ t, y₁ t 0 = y₂ t 0) ∨ ∀ t, deriv (y₁ t) 0 = deriv (y₂ t) 0)
    (right : (∀ t, y₁ t L = y₂ t L) ∨ ∀ t, deriv (y₁ t) L = deriv (y₂ t) L)
    (hy : ∀ x ∈ Icc 0 L, y₁ 0 x = y₂ 0 x)
    (hv : ∀ x ∈ Icc 0 L, deriv (fun s => y₁ s x) 0 = deriv (fun s => y₂ s x) 0) :
    ∀ t, ∀ x ∈ Icc 0 L, y₁ t x = y₂ t x := by
  set w : ℝ → ℝ → ℝ := fun t x => y₁ t x - y₂ t x with hw
  have hw2 : ContDiff ℝ 2 ↿w := h₁.contDiff.sub h₂.contDiff
  have dt : ∀ t x, deriv (fun s => w s x) t
      = deriv (fun s => y₁ s x) t - deriv (fun s => y₂ s x) t := fun t x =>
    deriv_fun_sub (hasDerivAt_time_of h₁.contDiff t x).differentiableAt
      (hasDerivAt_time_of h₂.contDiff t x).differentiableAt
  have dx : ∀ t, deriv (w t) = fun x => deriv (y₁ t) x - deriv (y₂ t) x := fun t =>
    funext fun x => deriv_fun_sub (hasDerivAt_space_of h₁.contDiff t x).differentiableAt
      (hasDerivAt_space_of h₂.contDiff t x).differentiableAt
  have hsm : ∀ {z : ℝ → ℝ → ℝ}, ContDiff ℝ 2 ↿z → ∀ t x,
      DifferentiableAt ℝ (deriv fun s => z s x) t ∧ DifferentiableAt ℝ (deriv (z t)) x := by
    intro z hz t x
    exact ⟨((hz.comp (contDiff_id.prodMk contDiff_const) : ContDiff ℝ 2 fun s => z s x).deriv'
        (n := 1)).differentiable one_ne_zero t,
      ((hz.comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ 2 (z t)).deriv'
        (n := 1)).differentiable one_ne_zero x⟩
  have hs : IsString μ τ L w := by
    refine ⟨hw2, fun t x hx => ?_⟩
    have e1 : (deriv fun s => w s x)
        = fun r => deriv (fun s => y₁ s x) r - deriv (fun s => y₂ s x) r :=
      funext fun r => dt r x
    rw [e1, dx t, deriv_fun_sub (hsm h₁.contDiff t x).1 (hsm h₂.contDiff t x).1,
      deriv_fun_sub (hsm h₁.contDiff t x).2 (hsm h₂.contDiff t x).2]
    linear_combination h₁.eq t x hx - h₂.eq t x hx
  have hend : ∀ e : ℝ, ((∀ t, y₁ t e = y₂ t e) ∨ ∀ t, deriv (y₁ t) e = deriv (y₂ t) e) →
      ∀ t, deriv (w t) e * deriv (fun s => w s e) t = 0 := by
    intro e he t
    rcases he with he | he
    · have : (fun s => w s e) = fun _ => 0 := funext fun s => sub_eq_zero.2 (he s)
      rw [this, deriv_const, mul_zero]
    · rw [dx t]
      simp only [he, sub_self, zero_mul]
  have hE := hs.stringEnergy_eq hL.le (hend 0 left) (hend L right)
  have hE0 : stringEnergy μ τ L w 0 = 0 := by
    have : ∫ x in (0 : ℝ)..L, (μ * deriv (fun s => w s x) 0 ^ 2 + τ * deriv (w 0) x ^ 2) / 2
        = ∫ _ in (0 : ℝ)..L, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume L] with x hxL hx
      rw [uIoc_of_le hL.le] at hx
      have hx' : x ∈ Ioo 0 L := ⟨hx.1, lt_of_le_of_ne hx.2 hxL⟩
      have h1 : deriv (fun s => w s x) 0 = 0 := by
        rw [dt, hv x (Ioo_subset_Icc_self hx'), sub_self]
      have h2 : deriv (w 0) x = 0 := by
        have he : w 0 =ᶠ[nhds x] fun _ => 0 := by
          filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with z hz
          exact sub_eq_zero.2 (hy z (Ioo_subset_Icc_self hz))
        rw [he.deriv_eq, deriv_const]
      rw [h1, h2]
      ring
    rw [stringEnergy, this, intervalIntegral.integral_zero]
  -- the velocity vanishes, since the energy does
  have hzero : ∀ t, ∀ x ∈ Icc 0 L, deriv (fun s => w s x) t = 0 := by
    intro t x hx
    have c1 : Continuous fun x => fstDeriv ↿w (t, x) :=
      (contDiff_fstDeriv (n := 1) hw2).continuous.comp (Continuous.prodMk_right t)
    have c2 : Continuous fun x => sndDeriv ↿w (t, x) :=
      (contDiff_sndDeriv (n := 1) hw2).continuous.comp (Continuous.prodMk_right t)
    have hint : ∫ x in (0 : ℝ)..L, (μ * fstDeriv ↿w (t, x) ^ 2 + τ * sndDeriv ↿w (t, x) ^ 2) / 2
        = 0 := by
      rw [← stringEnergy_eq_integral hw2, hE t 0, hE0]
    have hc : Continuous fun x => (μ * fstDeriv ↿w (t, x) ^ 2 + τ * sndDeriv ↿w (t, x) ^ 2) / 2 :=
      (((c1.pow 2).const_mul μ).add ((c2.pow 2).const_mul τ)).div_const 2
    have h0 : (μ * fstDeriv ↿w (t, x) ^ 2 + τ * sndDeriv ↿w (t, x) ^ 2) / 2 = 0 := by
      by_contra hne
      have hpos : (0 : ℝ) < ∫ x in (0 : ℝ)..L,
          (μ * fstDeriv ↿w (t, x) ^ 2 + τ * sndDeriv ↿w (t, x) ^ 2) / 2 :=
        intervalIntegral.integral_pos hL hc.continuousOn (fun z _ => by positivity)
          ⟨x, hx, lt_of_le_of_ne (by positivity) (Ne.symm hne)⟩
      exact hpos.ne' hint
    have h1 : μ * fstDeriv ↿w (t, x) ^ 2 = 0 := by
      have a : 0 ≤ μ * fstDeriv ↿w (t, x) ^ 2 := by positivity
      have b : 0 ≤ τ * sndDeriv ↿w (t, x) ^ 2 := by positivity
      linarith
    rw [(hasDerivAt_time_of hw2 t x).deriv]
    exact (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 h1).resolve_left hμ.ne')
  intro t x hx
  have h1 := is_const_of_deriv_eq_zero (f := fun s => w s x)
    (fun s => (hasDerivAt_time_of hw2 s x).differentiableAt) (fun s => hzero s x hx) t 0
  have h2 : w 0 x = 0 := sub_eq_zero.2 (hy x hx)
  rw [h2] at h1
  exact sub_eq_zero.1 h1

end PhysicsMath.FluidDynamics.Sound
