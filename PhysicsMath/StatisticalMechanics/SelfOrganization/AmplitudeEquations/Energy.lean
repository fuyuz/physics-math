module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.StatisticalMechanics.SelfOrganization.AmplitudeEquations.MeanSquare
public import PhysicsMath.StatisticalMechanics.SelfOrganization.AmplitudeEquations.Modes

/-!
# The energy of the real equation of Ginzburg and Landau

`E = ∫(|∂ₓA|² - |A|² + |A|⁴/2)` over a period decreases along periodic solutions of
`∂ₜA = A + ∂ₓ²A - |A|² A`, at the rate `2 ∫|∂ₜA|²`, and is at least `-L/2`. A pattern
`R e^{iqx}` that is unstable in the sense of Eckhaus is not a local minimum: a periodic
disturbance with the unstable wave number lowers the energy.

## Physical assumptions
None.

## Main definitions
- `ginzburgLandauEnergy`

## Main results
- `IsForwardGinzburgLandauSolution.hasDerivAt_energy`: `dE/dt = -2 ∫|∂ₜA|²`
- `IsForwardGinzburgLandauSolution.antitoneOn_energy`
- `neg_le_ginzburgLandauEnergy`
- `eckhaus_not_local_min`

## Not covered
The minimizers of the energy; the barriers that the energy has to pass when the number of periods
changes.

## References
- L. Kramer, W. Zimmermann, *On the Eckhaus instability for spatially periodic patterns*,
  Physica D **16**, 221 (1985), doi 10.1016/0167-2789(85)90059-4
- M. C. Cross, P. C. Hohenberg, *Pattern formation outside of equilibrium*,
  Rev. Mod. Phys. **65**, 851 (1993), doi 10.1103/RevModPhys.65.851
-/

@[expose] public section

open Complex MeasureTheory Set Filter intervalIntegral
open scoped ComplexConjugate Topology

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

variable {L q R k : ℝ} {A : ℝ → ℝ → ℂ}

/-- The energy `∫₀^L (|v'|² - |v|² + |v|⁴/2)` of a continuously differentiable amplitude. -/
noncomputable def ginzburgLandauEnergy (L : ℝ) (v : ℝ → ℂ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (normSq (deriv v x) - normSq (v x) + normSq (v x) ^ 2 / 2)

/-- **The energy is bounded below** by `-L/2`. -/
theorem neg_le_ginzburgLandauEnergy {v : ℝ → ℂ} (hv : ContDiff ℝ 1 v) (hL : 0 ≤ L) :
    -(L / 2) ≤ ginzburgLandauEnergy L v := by
  have c0 : Continuous fun x => normSq (v x) := continuous_normSq.comp hv.continuous
  have c1 : Continuous fun x => normSq (deriv v x) :=
    continuous_normSq.comp (hv.continuous_deriv le_rfl)
  have c : Continuous fun x => normSq (deriv v x) - normSq (v x) + normSq (v x) ^ 2 / 2 :=
    (c1.sub c0).add ((c0.pow 2).div_const 2)
  have h := integral_mono_on (μ := volume) (a := 0) (b := L) hL
    (intervalIntegrable_const (c := -(1 / 2 : ℝ))) (c.intervalIntegrable _ _)
    fun x _ => by nlinarith [normSq_nonneg (deriv v x), sq_nonneg (normSq (v x) - 1)]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  unfold ginzburgLandauEnergy
  linarith

/-! ### Decrease along solutions -/

private theorem hasDerivAt_normSq_of {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (h : HasDerivAt f f' s) :
    HasDerivAt (fun s => normSq (f s)) (2 * (conj (f s) * f').re) s := by
  have hr := reCLM.hasFDerivAt.comp_hasDerivAt s h
  have hi := imCLM.hasFDerivAt.comp_hasDerivAt s h
  have := (hr.fun_mul hr).fun_add (hi.fun_mul hi)
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply] at this
  simp only [normSq_apply]
  refine this.congr_deriv ?_
  simp only [mul_re, conj_re, conj_im]
  ring

/-- **The energy decreases at the rate `2 ∫|∂ₜA|²`** along periodic solutions. -/
theorem IsForwardGinzburgLandauSolution.hasDerivAt_energy
    (h : IsForwardGinzburgLandauSolution 0 0 A)
    (hp : ∀ t, 0 ≤ t → Function.Periodic (A t) L) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => ginzburgLandauEnergy L (A s))
      (-(2 * ∫ x in (0 : ℝ)..L, normSq (deriv (fun s => A s x) t))) t := by
  set G := Function.uncurry A with hG
  have G2 : ContDiff ℝ 2 G := h.contDiff
  have F1 : ContDiff ℝ 1 (fderiv ℝ G) := G2.fderiv_right (by norm_num)
  set Dt : ℝ × ℝ → ℂ := fun p => fderiv ℝ G p (1, 0) with hDt
  set Dx : ℝ × ℝ → ℂ := fun p => fderiv ℝ G p (0, 1) with hDx
  set M : ℝ × ℝ → ℂ := fun p => fderiv ℝ (fderiv ℝ G) p (1, 0) (0, 1) with hM
  have cDt : Continuous Dt := F1.continuous.clm_apply continuous_const
  have cDx : Continuous Dx := F1.continuous.clm_apply continuous_const
  have cM : Continuous M :=
    ((F1.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const
  have cG : Continuous G := G2.continuous
  have path1 : ∀ s x : ℝ, HasDerivAt (fun s => (s, x)) ((1 : ℝ), (0 : ℝ)) s := fun s x =>
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  have path2 : ∀ s x : ℝ, HasDerivAt (fun x => (s, x)) ((0 : ℝ), (1 : ℝ)) x := fun s x =>
    (hasDerivAt_const x s).prodMk (hasDerivAt_id x)
  have dt : ∀ s x, HasDerivAt (fun s => A s x) (Dt (s, x)) s := fun s x =>
    (G2.differentiable two_ne_zero (s, x)).hasFDerivAt.comp_hasDerivAt (f := fun s => (s, x)) s
      (path1 s x)
  have dx : ∀ s x, HasDerivAt (A s) (Dx (s, x)) x := fun s x =>
    (G2.differentiable two_ne_zero (s, x)).hasFDerivAt.comp_hasDerivAt (f := fun x => (s, x)) x
      (path2 s x)
  have dF : ∀ p, HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) p) p := fun p =>
    (F1.differentiable one_ne_zero p).hasFDerivAt
  have dxt : ∀ s x, HasDerivAt (fun s => Dx (s, x)) (M (s, x)) s := fun s x => by
    have := ((dF (s, x)).comp_hasDerivAt (f := fun s => (s, x)) s (path1 s x)).clm_apply
      (hasDerivAt_const s ((0 : ℝ), (1 : ℝ)))
    exact this.congr_deriv (by simp only [map_zero, add_zero, hM])
  have dtx : ∀ s x, HasDerivAt (fun x => Dt (s, x)) (M (s, x)) x := fun s x => by
    have := ((dF (s, x)).comp_hasDerivAt (f := fun x => (s, x)) x (path2 s x)).clm_apply
      (hasDerivAt_const x ((1 : ℝ), (0 : ℝ)))
    simp only [map_zero, add_zero] at this
    refine this.congr_deriv ?_
    exact (G2.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  set F' : ℝ → ℝ → ℝ := fun s x => 2 * (conj (Dx (s, x)) * M (s, x)).re
    - 2 * (conj (A s x) * Dt (s, x)).re
    + 2 * normSq (A s x) * (2 * (conj (A s x) * Dt (s, x)).re) / 2 with hF'
  have e : (fun s => ginzburgLandauEnergy L (A s))
      = fun s => ∫ x in (0 : ℝ)..L, (normSq (Dx (s, x)) - normSq (A s x)
          + normSq (A s x) ^ 2 / 2) := funext fun s => by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [(dx s x).deriv]
  have cA : ∀ s, Continuous (A s) := fun s => cG.comp (Continuous.prodMk_right s)
  have d := hasDerivAt_intervalIntegral_of_continuous (a := 0) (b := L)
    (F := fun s x => normSq (Dx (s, x)) - normSq (A s x) + normSq (A s x) ^ 2 / 2) (F' := F')
    (fun s => by
      have c0 : Continuous fun x => normSq (A s x) := continuous_normSq.comp (cA s)
      have c1 : Continuous fun x => normSq (Dx (s, x)) :=
        continuous_normSq.comp (cDx.comp (Continuous.prodMk_right s))
      exact (c1.sub c0).add ((c0.pow 2).div_const 2))
    (by
      have a := cG
      rw [hG] at a
      unfold Function.uncurry at a ⊢
      simp only [hF']
      fun_prop)
    (fun s x => by
      refine (((hasDerivAt_normSq_of (dxt s x)).fun_sub (hasDerivAt_normSq_of (dt s x))).fun_add
        (((hasDerivAt_normSq_of (dt s x)).fun_pow 2).div_const 2)).congr_deriv ?_
      simp only [hF']
      push_cast
      ring) t
  rw [e]
  refine d.congr_deriv ?_
  simp only [(dt t _).deriv]
  have c0 := cA t
  have cx : Continuous fun x => Dx (t, x) := cDx.comp (Continuous.prodMk_right t)
  have ct : Continuous fun x => Dt (t, x) := cDt.comp (Continuous.prodMk_right t)
  have cm : Continuous fun x => M (t, x) := cM.comp (Continuous.prodMk_right t)
  have c2 : ContDiff ℝ 2 (A t) := G2.comp (contDiff_prodMk_right t)
  have e2 : (fun x => Dx (t, x)) = deriv (A t) := funext fun x => (dx t x).deriv.symm
  have dxx : ∀ x, HasDerivAt (fun x => Dx (t, x)) (iteratedDeriv 2 (A t) x) x := fun x => by
    have c1 : ContDiff ℝ 1 (deriv (A t)) :=
      (c2.of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv'
    rw [e2, iteratedDeriv_succ, iteratedDeriv_one]
    exact (c1.differentiable one_ne_zero x).hasDerivAt
  have cxx : Continuous (iteratedDeriv 2 (A t)) := c2.continuous_iteratedDeriv 2 le_rfl
  have perA : A t L = A t 0 := by simpa using hp t ht 0
  have perx : Dx (t, L) = Dx (t, 0) := by
    have : Function.Periodic (deriv (A t)) L := fun x => by
      rw [← deriv_comp_add_const, funext (hp t ht)]
    rw [congrFun e2 L, congrFun e2 0]
    simpa using this 0
  have pert : Dt (t, L) = Dt (t, 0) := by
    have h1 := dt t L
    have h2 : (fun s => A s L) =ᶠ[𝓝[Ici 0] t] fun s => A s 0 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using hp s hs 0
    exact (uniqueDiffOn_Ici 0 t ht).eq_deriv _ h1.hasDerivWithinAt ((dt t 0).hasDerivWithinAt.congr_of_eventuallyEq h2
        (by simpa using hp t ht 0))
  have dc : ∀ x, HasDerivAt (fun x => conj (Dx (t, x))) (conj (iteratedDeriv 2 (A t) x)) x :=
    fun x => conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (dxx x)
  have parts : ∫ x in (0 : ℝ)..L, conj (Dx (t, x)) * M (t, x)
      = -∫ x in (0 : ℝ)..L, conj (iteratedDeriv 2 (A t) x) * Dt (t, x) := by
    rw [integral_mul_deriv_eq_deriv_mul (fun x _ => dc x) (fun x _ => dtx t x)
      ((continuous_conj.comp cxx).intervalIntegrable _ _) (cm.intervalIntegrable _ _)]
    simp only [perx, pert, sub_self, zero_sub]
  have k1 : Continuous fun x => conj (Dx (t, x)) * M (t, x) := (continuous_conj.comp cx).mul cm
  have k2 : Continuous fun x => conj (iteratedDeriv 2 (A t) x) * Dt (t, x) :=
    (continuous_conj.comp cxx).mul ct
  have k3 : Continuous fun x => (conj (A t x) - (normSq (A t x) : ℂ) * conj (A t x)) * Dt (t, x) :=
    ((continuous_conj.comp c0).sub ((continuous_ofReal.comp (continuous_normSq.comp c0)).mul
      (continuous_conj.comp c0))).mul ct
  have re : ∀ f : ℝ → ℂ, Continuous f →
      ∫ x in (0 : ℝ)..L, (f x).re = (∫ x in (0 : ℝ)..L, f x).re := fun f hf =>
    reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)
  have split : F' t = fun x => 2 * (conj (Dx (t, x)) * M (t, x)).re
      - 2 * ((conj (A t x) - (normSq (A t x) : ℂ) * conj (A t x)) * Dt (t, x)).re := by
    funext x
    simp only [hF', sub_mul, sub_re, mul_assoc, re_ofReal_mul]
    ring
  have total : ∀ x, normSq (Dt (t, x))
      = (conj (iteratedDeriv 2 (A t) x) * Dt (t, x)).re
        + ((conj (A t x) - (normSq (A t x) : ℂ) * conj (A t x)) * Dt (t, x)).re := by
    intro x
    have eq : Dt (t, x) = A t x + iteratedDeriv 2 (A t) x - normSq (A t x) * A t x := by
      rw [(dt t x).unique (h.equation t ht x)]
      simp
    have : conj (Dt (t, x)) = conj (iteratedDeriv 2 (A t) x)
        + (conj (A t x) - (normSq (A t x) : ℂ) * conj (A t x)) := by
      rw [eq]
      simp only [map_sub, map_add, map_mul, conj_ofReal]
      ring
    rw [← add_re, ← add_mul, ← this, ← normSq_eq_conj_mul_self, ofReal_re]
  have r1 : Continuous fun x => 2 * (conj (Dx (t, x)) * M (t, x)).re :=
    continuous_const.mul (continuous_re.comp k1)
  have r2 : Continuous fun x => (conj (iteratedDeriv 2 (A t) x) * Dt (t, x)).re :=
    continuous_re.comp k2
  have r3 : Continuous fun x =>
      ((conj (A t x) - (normSq (A t x) : ℂ) * conj (A t x)) * Dt (t, x)).re :=
    continuous_re.comp k3
  have r3' : Continuous fun x =>
      2 * ((conj (A t x) - (normSq (A t x) : ℂ) * conj (A t x)) * Dt (t, x)).re :=
    continuous_const.mul r3
  simp only [total]
  rw [split, integral_sub (r1.intervalIntegrable _ _) (r3'.intervalIntegrable _ _),
    integral_add (r2.intervalIntegrable _ _) (r3.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, re _ k1, re _ k2,
    parts, neg_re]
  ring

/-- **The energy does not increase** along periodic solutions. -/
theorem IsForwardGinzburgLandauSolution.antitoneOn_energy
    (h : IsForwardGinzburgLandauSolution 0 0 A)
    (hp : ∀ t, 0 ≤ t → Function.Periodic (A t) L) (hL : 0 ≤ L) :
    AntitoneOn (fun t => ginzburgLandauEnergy L (A t)) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun s hs => (h.hasDerivAt_energy hp hs).continuousAt.continuousWithinAt)
    (fun s hs => (h.hasDerivAt_energy hp (interior_subset hs)).hasDerivWithinAt) fun s _ => ?_
  exact neg_nonpos.2 (mul_nonneg zero_le_two
    (integral_nonneg hL fun _ _ => normSq_nonneg _))

/-! ### Eckhaus-unstable patterns are not minima -/

private theorem integral_cos_powers {m : ℕ} (hm : m ≠ 0) (hL : 0 < L)
    (hk : k = 2 * Real.pi * m / L) (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    ∫ x in (0 : ℝ)..L, (c₀ + c₁ * Real.cos (k * x) + c₂ * Real.cos (k * x) ^ 2
        + c₃ * Real.cos (k * x) ^ 3 + c₄ * Real.cos (k * x) ^ 4)
      = L * (c₀ + c₂ / 2 + 3 * c₄ / 8) := by
  have k0 : k ≠ 0 := by
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
    have := Real.pi_ne_zero
    have := hL.ne'
    rw [hk]
    positivity
  have kL : k * L = (2 * m : ℕ) * Real.pi := by
    rw [hk, div_mul_cancel₀ _ hL.ne']
    push_cast
    ring
  have s : Real.sin (k * L) = 0 := by rw [kL]; exact Real.sin_nat_mul_pi _
  have pow : ∀ n : ℕ, ∫ x in (0 : ℝ)..L, Real.cos (k * x) ^ n
      = k⁻¹ * ∫ x in (0 : ℝ)..(k * L), Real.cos x ^ n := fun n => by
    rw [integral_comp_mul_left (fun x => Real.cos x ^ n) k0, mul_zero, smul_eq_mul]
  have I0 : ∫ x in (0 : ℝ)..L, Real.cos (k * x) ^ 0 = L := by simp
  have I1 : ∫ x in (0 : ℝ)..L, Real.cos (k * x) ^ 1 = 0 := by
    rw [pow]
    simp [s]
  have I2 : ∫ x in (0 : ℝ)..L, Real.cos (k * x) ^ 2 = L / 2 := by
    rw [pow, integral_cos_sq, s, Real.sin_zero]
    field_simp
    ring
  have I3 : ∫ x in (0 : ℝ)..L, Real.cos (k * x) ^ 3 = 0 := by
    rw [pow, integral_cos_pow, s, Real.sin_zero]
    simp [s]
  have I4 : ∫ x in (0 : ℝ)..L, Real.cos (k * x) ^ 4 = 3 * L / 8 := by
    rw [pow, integral_cos_pow, integral_cos_sq, s, Real.sin_zero]
    push_cast
    field_simp
    ring
  have i : ∀ (c : ℝ) (n : ℕ),
      IntervalIntegrable (fun x => c * Real.cos (k * x) ^ n) volume 0 L := fun c n =>
    (by fun_prop : Continuous fun x => c * Real.cos (k * x) ^ n).intervalIntegrable _ _
  have e : (fun x => c₀ + c₁ * Real.cos (k * x) + c₂ * Real.cos (k * x) ^ 2
        + c₃ * Real.cos (k * x) ^ 3 + c₄ * Real.cos (k * x) ^ 4)
      = fun x => c₀ * Real.cos (k * x) ^ 0 + c₁ * Real.cos (k * x) ^ 1
        + c₂ * Real.cos (k * x) ^ 2 + c₃ * Real.cos (k * x) ^ 3 + c₄ * Real.cos (k * x) ^ 4 := by
    funext x
    ring
  rw [e, integral_add ((((i c₀ 0).add (i c₁ 1)).add (i c₂ 2)).add (i c₃ 3)) (i c₄ 4),
    integral_add (((i c₀ 0).add (i c₁ 1)).add (i c₂ 2)) (i c₃ 3),
    integral_add ((i c₀ 0).add (i c₁ 1)) (i c₂ 2), integral_add (i c₀ 0) (i c₁ 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, I0, I1, I2, I3, I4]
  ring

/-- The energy of the disturbed pattern `(R + ε(α cos kx + iβ sin kx)) e^{iqx}`. -/
private theorem energy_disturbed {m : ℕ} (hm : m ≠ 0) (hL : 0 < L)
    (hk : k = 2 * Real.pi * m / L) (α β ε : ℝ) :
    ginzburgLandauEnergy L (fun x => (R + ε * disturbanceMode k (fun _ => α) (fun _ => I * β) 0 x)
        * carrierWave q 0 0 x)
      = L * (q ^ 2 * R ^ 2 - R ^ 2 + R ^ 4 / 2
        + ε ^ 2 / 2 * ((α * k + q * β) ^ 2 + (β * k + q * α) ^ 2 - (α ^ 2 + β ^ 2)
          + R ^ 2 * (3 * α ^ 2 + β ^ 2))
        + ε ^ 4 / 16 * (3 * α ^ 4 + 2 * α ^ 2 * β ^ 2 + 3 * β ^ 4)) := by
  set w := disturbanceMode k (fun _ => (α : ℂ)) (fun _ => I * β) 0 with hw
  have dw : ∀ x, HasDerivAt w
      (((-(α * k) * Real.sin (k * x) : ℝ) : ℂ) + I * (β * k * Real.cos (k * x) : ℝ)) x := by
    intro x
    have h := ((contDiff_disturbanceMode k (fun _ => (α : ℂ)) (fun _ => I * β)
      0).differentiable two_ne_zero x).hasDerivAt
    rw [deriv_disturbanceMode] at h
    refine h.congr_deriv ?_
    push_cast
    ring
  have dA : ∀ x, deriv (fun x => ((R : ℂ) + ε * w x) * carrierWave q 0 0 x) x
      = (ε * (((-(α * k) * Real.sin (k * x) : ℝ) : ℂ) + I * (β * k * Real.cos (k * x) : ℝ))
          + I * q * (R + ε * w x)) * carrierWave q 0 0 x := fun x => by
    rw [((((dw x).const_mul (ε : ℂ)).const_add (R : ℂ)).fun_mul
      (hasDerivAt_carrierWave_x q 0 0 x)).deriv]
    ring
  have point : ∀ x, normSq (deriv (fun x => ((R : ℂ) + ε * w x) * carrierWave q 0 0 x) x)
        - normSq (((R : ℂ) + ε * w x) * carrierWave q 0 0 x)
        + normSq (((R : ℂ) + ε * w x) * carrierWave q 0 0 x) ^ 2 / 2
      = (q ^ 2 * R ^ 2 - R ^ 2 + R ^ 4 / 2 + ε ^ 2 * ((α * k + q * β) ^ 2 - β ^ 2
            + R ^ 2 * β ^ 2) + ε ^ 4 * β ^ 4 / 2)
        + (2 * q * R * ε * (β * k + q * α) - 2 * ε * R * α + 2 * ε * R ^ 3 * α
            + 2 * ε ^ 3 * R * α * β ^ 2) * Real.cos (k * x)
        + (ε ^ 2 * ((β * k + q * α) ^ 2 - (α * k + q * β) ^ 2 - α ^ 2 + β ^ 2
              + 3 * R ^ 2 * α ^ 2 - R ^ 2 * β ^ 2)
            + ε ^ 4 * (α ^ 2 - β ^ 2) * β ^ 2) * Real.cos (k * x) ^ 2
        + (2 * ε ^ 3 * R * α * (α ^ 2 - β ^ 2)) * Real.cos (k * x) ^ 3
        + (ε ^ 4 * (α ^ 2 - β ^ 2) ^ 2 / 2) * Real.cos (k * x) ^ 4 := by
    intro x
    have s : Real.sin (k * x) ^ 2 = 1 - Real.cos (k * x) ^ 2 := Real.sin_sq _
    have wx : w x = ((α * Real.cos (k * x) : ℝ) : ℂ) + I * (β * Real.sin (k * x) : ℝ) := by
      simp only [hw, disturbanceMode]
      push_cast
      ring
    have n1 : normSq ((R : ℂ) + ε * w x)
        = (R + ε * α * Real.cos (k * x)) ^ 2 + ε ^ 2 * β ^ 2 * (1 - Real.cos (k * x) ^ 2) := by
      have e : (R : ℂ) + ε * w x = ((R + ε * α * Real.cos (k * x) : ℝ) : ℂ)
          + ((ε * β * Real.sin (k * x) : ℝ) : ℂ) * I := by
        rw [wx]
        push_cast
        ring
      rw [e, normSq_add_mul_I]
      linear_combination ε ^ 2 * β ^ 2 * s
    have n2 : normSq (ε * (((-(α * k) * Real.sin (k * x) : ℝ) : ℂ)
          + I * (β * k * Real.cos (k * x) : ℝ)) + I * q * (R + ε * w x))
        = ε ^ 2 * (α * k + q * β) ^ 2 * (1 - Real.cos (k * x) ^ 2)
          + (q * R + ε * (β * k + q * α) * Real.cos (k * x)) ^ 2 := by
      have e : ε * (((-(α * k) * Real.sin (k * x) : ℝ) : ℂ)
            + I * (β * k * Real.cos (k * x) : ℝ)) + I * q * (R + ε * w x)
          = ((-(ε * (α * k + q * β) * Real.sin (k * x)) : ℝ) : ℂ)
            + ((q * R + ε * (β * k + q * α) * Real.cos (k * x) : ℝ) : ℂ) * I := by
        rw [wx]
        push_cast
        linear_combination q * ε * β * Complex.sin (k * x) * I_sq
      rw [e, normSq_add_mul_I]
      linear_combination ε ^ 2 * (α * k + q * β) ^ 2 * s
    rw [dA, map_mul, map_mul, normSq_carrierWave, mul_one, mul_one, n1, n2]
    ring
  rw [ginzburgLandauEnergy]
  simp only [point]
  rw [integral_cos_powers hm hL hk]
  ring

/-- **An Eckhaus-unstable pattern is not a local minimum of the energy.** For a wave number
`k = 2πm/L ≠ 0` with `k² < 4q² - 2R²` there is a smooth disturbance `w` with the period `L` such
that the energy of `(R + εw) e^{iqx}` is below that of `R e^{iqx}` for all small `ε ≠ 0`. -/
theorem eckhaus_not_local_min {m : ℕ} (hm : m ≠ 0) (hL : 0 < L) (hR : R ^ 2 = 1 - q ^ 2)
    (hk : k = 2 * Real.pi * m / L) (hunst : k ^ 2 < 4 * q ^ 2 - 2 * R ^ 2) :
    ∃ w : ℝ → ℂ, ContDiff ℝ 2 w ∧ Function.Periodic w L ∧ ∀ᶠ ε : ℝ in 𝓝[≠] 0,
      ginzburgLandauEnergy L (fun x => (R + ε * w x) * exp (I * (q * x : ℝ)))
        < ginzburgLandauEnergy L (fun x => (R : ℂ) * exp (I * (q * x : ℝ))) := by
  have k0 : k ≠ 0 := by
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
    have := Real.pi_ne_zero
    have := hL.ne'
    rw [hk]
    positivity
  set α := 2 * q * k with hα
  set β := -(k ^ 2 + 2 * R ^ 2) with hβ
  set w := disturbanceMode k (fun _ => (α : ℂ)) (fun _ => I * β) 0 with hw
  have wave : ∀ x : ℝ, carrierWave q 0 0 x = exp (I * (q * x : ℝ)) := fun x => by
    rw [carrierWave, zero_mul, sub_zero]
  refine ⟨w, contDiff_disturbanceMode _ _ _ _, fun x => ?_, ?_⟩
  · have e : k * (x + L) = k * x + m * (2 * Real.pi) := by
      rw [hk, mul_add, div_mul_cancel₀ _ hL.ne']
      ring
    simp only [hw, disturbanceMode, e, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  set F := (α * k + q * β) ^ 2 + (β * k + q * α) ^ 2 - (α ^ 2 + β ^ 2)
    + R ^ 2 * (3 * α ^ 2 + β ^ 2) with hF
  set G := 3 * α ^ 4 + 2 * α ^ 2 * β ^ 2 + 3 * β ^ 4 with hG
  have negF : F < 0 := by
    have k2 : 0 < k ^ 2 := by positivity
    have pos : 0 < k ^ 2 + 2 * R ^ 2 := by positivity
    have e : F = (k ^ 2 + 2 * R ^ 2) * (k ^ 2 * (k ^ 2 + 2 * R ^ 2 - 4 * q ^ 2)) := by
      have q2 : q ^ 2 = 1 - R ^ 2 := by linarith
      rw [hF, hα, hβ]
      linear_combination (8 * q ^ 2 * k ^ 2 - 8 * q ^ 2 * k ^ 2
        + (k ^ 2 + 2 * R ^ 2) ^ 2 + 4 * q ^ 2 * k ^ 2) * q2
    rw [e]
    exact mul_neg_of_pos_of_neg pos (mul_neg_of_pos_of_neg k2 (by linarith))
  have small : ∀ᶠ ε : ℝ in 𝓝[≠] 0, F / 2 + ε ^ 2 * G / 16 < 0 := by
    have c : Continuous fun ε : ℝ => F / 2 + ε ^ 2 * G / 16 := by fun_prop
    refine (c.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_lt_const ?_
    rw [zero_pow two_ne_zero, zero_mul, zero_div, add_zero]
    linarith
  filter_upwards [small, self_mem_nhdsWithin] with ε hε (ε0 : ε ≠ 0)
  have base : (fun x => (R : ℂ) * exp (I * (q * x : ℝ)))
      = fun x => ((R : ℂ) + (0 : ℝ) * w x) * carrierWave q 0 0 x := by
    funext x
    rw [wave, ofReal_zero, zero_mul, add_zero]
  have pert : (fun x => ((R : ℂ) + ε * w x) * exp (I * (q * x : ℝ)))
      = fun x => ((R : ℂ) + ε * w x) * carrierWave q 0 0 x := by
    funext x
    rw [wave]
  rw [base, pert, energy_disturbed hm hL hk, energy_disturbed hm hL hk, ← hF, ← hG]
  refine mul_lt_mul_of_pos_left ?_ hL
  have := mul_neg_of_pos_of_neg (pow_pos (abs_pos.2 ε0) 2) hε
  rw [sq_abs] at this
  linear_combination this

end PhysicsMath.StatisticalMechanics.SelfOrganization
