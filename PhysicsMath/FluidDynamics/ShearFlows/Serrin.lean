module

public import PhysicsMath.FluidDynamics.ShearFlows.Couette
public import PhysicsMath.FluidDynamics.ShearFlows.DisturbanceEnergy
public import PhysicsMath.Mathematics.DecayBound

/-!
# Every disturbance of a slow parallel flow dies out (Serrin, Orr)

`V(x₃) e₁` is a steady parallel flow between two plates, driven by the motion of the plates and by
a uniform force `G` per mass in the direction `x₁` (which stands for a mean pressure gradient):
`ν V'' + G = 0`. Take any other solution with the same force and the same velocities of the plates.
If `|V'| ≤ S` and `S h²/ν < 2√2π²`, the energy of the difference decays exponentially, **however
large the disturbance is**. For Couette flow this is `Re = U h/ν < 2√2π² ≈ 27.9`.

The best constant of this energy method is larger than `2√2π²`: it is an eigenvalue that has to be
computed numerically, and is **not covered**. A flow above the bound need not be unstable.

No existence of solutions is claimed, see `Layers/Flow.lean`.

## Physical assumptions
Those of `IsLayerFlow`, with no slip at both plates.

## Main results
- `serrin_decay`: `E(t) ≤ E(0) e^{−ct}` with `c = 2ν (π/h)² (1 − S h²/(2√2π² ν))`
- `IsCouetteFlow.serrin_decay`, `IsCouetteFlow.tendsto_disturbanceEnergy`
- `poiseuille_decay`: the flow `V = G x₃ (h − x₃)/(2ν)` between plates at rest, for
  `G h³/(2ν²) < 2√2π²`

## References
- J. Serrin, *On the stability of viscous fluid motions*, Arch. Ration. Mech. Anal. **3**, 1
  (1959)
-/

@[expose] public section

open MeasureTheory Set Filter Real PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.FluidDynamics.Viscous PhysicsMath.FluidDynamics.Layers

namespace PhysicsMath.FluidDynamics.ShearFlows

variable {lam mu ρ₀ h L₁ L₂ G S T : ℝ} {V : ℝ → ℝ} {v : VectorField} {p : ScalarField}

/-- **Serrin's theorem** for a parallel flow between plates: if `|V'| ≤ S` and
`S h²/ν < 2√2π²`, every other solution with the same force and the same velocities of the plates
approaches `V e₁` exponentially in the mean square, however far from it it starts. -/
theorem serrin_decay
    (H : IsLayerFlow lam mu ρ₀ h L₁ L₂ (Icc 0 T) v p (fun _ => ![G, 0, 0])) (hV : ContDiff ℝ 2 V)
    (hbase : ∀ z ∈ Icc 0 h, mu / ρ₀ * deriv (deriv V) z + G = 0)
    (lower : NoSlip (Icc 0 T) v 0 ![V 0, 0, 0]) (upper : NoSlip (Icc 0 T) v h ![V h, 0, 0])
    (hS : ∀ z ∈ Icc 0 h, |deriv V z| ≤ S) (hsmall : S * h ^ 2 / (mu / ρ₀) < 2 * √2 * π ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    disturbanceEnergy L₁ L₂ h V v t ≤ disturbanceEnergy L₁ L₂ h V v 0
      * exp (-(2 * (mu / ρ₀) * (π / h) ^ 2
          * (1 - S * h ^ 2 / (mu / ρ₀) / (2 * √2 * π ^ 2))) * t) := by
  have hh := H.height_pos
  have hρ := H.density_pos
  have hmu := H.viscosity_pos
  have hL₁ := H.period_one_pos.le
  have hL₂ := H.period_two_pos.le
  set ν := mu / ρ₀ with hν
  have hν0 : 0 < ν := div_pos hmu hρ
  have s2 : (0 : ℝ) < √2 := by positivity
  have ss : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 (left_mem_Icc.2 hh.le))
  set r := S * h ^ 2 / ν / (2 * √2 * π ^ 2) with hr
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity)]
    exact hsmall
  have hr0 : 0 ≤ r := by positivity
  set w : VectorField := fun x i => v x i - parallelFlow V x i with hw
  refine le_mul_exp_neg_of_hasDerivAt
    (fun s hs => hasDerivAt_disturbanceEnergy H hV hbase lower upper hs) (fun s hs => ?_) ht
  change -ν * layerIntegral L₁ L₂ h (gradSq w) s
      - layerIntegral L₁ L₂ h (fun x => deriv V (x 3) * (w x 0 * w x 2)) s
    ≤ -(2 * ν * (π / h) ^ 2 * (1 - r))
      * (1 / 2 * layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, w x i ^ 2) s)
  have hwc : ContDiff ℝ 2 w := H.contDiff_velocity.sub (contDiff_parallelFlow hV)
  have hw1 : ContDiff ℝ 1 w := hwc.of_le one_le_two
  have hwj : ∀ j, ContDiff ℝ 1 fun y => w y j := contDiff_pi.1 hw1
  have pw : IsCellPeriodic L₁ L₂ w := by
    intro x
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · simp [hw, (H.periodic_velocity x).1, parallelFlow]
    · simp [hw, (H.periodic_velocity x).2, parallelFlow]
  have wall0 : ∀ x y i, w (layerPoint s x y 0) i = 0 := fun x y i => by
    simp only [hw, lower.layerPoint hs, parallelFlow, layerPoint_apply_three, sub_self]
  have wallh : ∀ x y i, w (layerPoint s x y h) i = 0 := fun x y i => by
    simp only [hw, upper.layerPoint hs, parallelFlow, layerPoint_apply_three, sub_self]
  have hdivw : ∀ x y, ∀ z ∈ Icc 0 h, spatialDiv w (layerPoint s x y z) = 0 := by
    intro x y z hz
    have h0 := H.div_eq_zero hs x y z hz
    rw [spatialDiv] at h0 ⊢
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hP : Differentiable ℝ fun y => parallelFlow V y j :=
      (contDiff_pi.1 (contDiff_parallelFlow hV) j).differentiable two_ne_zero
    have zero : partialDeriv j.succ (fun y => parallelFlow V y j) (layerPoint s x y z) = 0 := by
      fin_cases j
      · have e : (0 : Fin 3).succ = 1 := rfl
        have s1 : (Pi.single 1 1 : Event) 3 = 0 := Pi.single_eq_of_ne (by decide) _
        simp only [Fin.zero_eta, e]
        change partialDeriv 1 (fun y : Event => V (y 3)) _ = 0
        rw [partialDeriv_comp_height (hV.differentiable two_ne_zero), s1, mul_zero]
      · exact partialDeriv_const _ (0 : ℝ) _
      · exact partialDeriv_const _ (0 : ℝ) _
    have hvj : Differentiable ℝ fun y => v y j :=
      (contDiff_pi.1 H.contDiff_velocity j).differentiable two_ne_zero
    simp only [hw]
    rw [partialDeriv_sub (hvj _) (hP _), zero, sub_zero]
  have c3 : ∀ j : Fin 3, Continuous fun x => partialDeriv 3 (fun y => w y j) x ^ 2 :=
    fun j => (continuous_partialDeriv (hwj j)).pow 2
  have cn : ∀ j : Fin 3, Continuous fun x => w x j ^ 2 := fun j => (hwj j).continuous.pow 2
  set A := layerIntegral L₁ L₂ h (fun x => partialDeriv 3 (fun y => w y 0) x ^ 2) s with hA
  set A₂ := layerIntegral L₁ L₂ h (fun x => partialDeriv 3 (fun y => w y 1) x ^ 2) s with hA2
  set B := layerIntegral L₁ L₂ h (fun x => partialDeriv 3 (fun y => w y 2) x ^ 2) s with hB
  set N := fun j : Fin 3 => layerIntegral L₁ L₂ h (fun x => w x j ^ 2) s with hN
  have wir : ∀ j : Fin 3, (π / h) ^ 2 * N j
      ≤ layerIntegral L₁ L₂ h (fun x => partialDeriv 3 (fun y => w y j) x ^ 2) s := fun j =>
    wirtinger_layer hL₁ hL₂ hh (hwj j) (fun x y => wall0 x y j) (fun x y => wallh x y j)
  have A0 : 0 ≤ A := layerIntegral_nonneg hL₁ hL₂ hh.le fun _ => sq_nonneg _
  have B0 : 0 ≤ B := layerIntegral_nonneg hL₁ hL₂ hh.le fun _ => sq_nonneg _
  have A20 : 0 ≤ A₂ := layerIntegral_nonneg hL₁ hL₂ hh.le fun _ => sq_nonneg _
  have c2B : Continuous fun x => 2 * partialDeriv 3 (fun y => w y 2) x ^ 2 :=
    continuous_const.mul (c3 2)
  have grad : 2 * B + A + A₂ ≤ layerIntegral L₁ L₂ h (gradSq w) s := by
    have h1 := le_layerIntegral_gradSq hh.le hL₁ hL₂ hwc pw hdivw
    rwa [layerIntegral_add (c2B.fun_add (c3 0)) (c3 1), layerIntegral_add c2B (c3 0),
      layerIntegral_const_mul] at h1
  -- the production of the disturbance by the shear
  set σ : ℝ := √2 / 2 with hσ
  have hσ0 : 0 < σ := by positivity
  have prod : |layerIntegral L₁ L₂ h (fun x => deriv V (x 3) * (w x 0 * w x 2)) s|
      ≤ S / 2 * (σ * N 0 + σ⁻¹ * N 2) := by
    have cR : Continuous fun x : Event => deriv V (x 3) * (w x 0 * w x 2) :=
      ((hV.continuous_deriv one_le_two).comp (continuous_apply 3)).mul
        ((hwj 0).continuous.mul (hwj 2).continuous)
    have c0 : Continuous fun x => σ * w x 0 ^ 2 := continuous_const.mul (cn 0)
    have c2 : Continuous fun x => σ⁻¹ * w x 2 ^ 2 := continuous_const.mul (cn 2)
    have cM : Continuous fun x => S / 2 * (σ * w x 0 ^ 2 + σ⁻¹ * w x 2 ^ 2) :=
      continuous_const.mul (c0.add c2)
    have eM : layerIntegral L₁ L₂ h (fun x => S / 2 * (σ * w x 0 ^ 2 + σ⁻¹ * w x 2 ^ 2)) s
        = S / 2 * (σ * N 0 + σ⁻¹ * N 2) := by
      rw [layerIntegral_const_mul, layerIntegral_add c0 c2, layerIntegral_const_mul,
        layerIntegral_const_mul]
    have pt : ∀ x y, ∀ z ∈ Icc 0 h,
        |deriv V (layerPoint s x y z 3) * (w (layerPoint s x y z) 0 * w (layerPoint s x y z) 2)|
          ≤ S / 2 * (σ * w (layerPoint s x y z) 0 ^ 2 + σ⁻¹ * w (layerPoint s x y z) 2 ^ 2) := by
      intro x y z hz
      set a := w (layerPoint s x y z) 0
      set b := w (layerPoint s x y z) 2
      have young : |a * b| ≤ (σ * a ^ 2 + σ⁻¹ * b ^ 2) / 2 := by
        have e : (σ * a ^ 2 + σ⁻¹ * b ^ 2) / 2 - |a * b|
            = (σ * |a| - |b|) ^ 2 / (2 * σ) := by
          rw [abs_mul, ← sq_abs a, ← sq_abs b]
          field_simp
          ring
        have : 0 ≤ (σ * |a| - |b|) ^ 2 / (2 * σ) := by positivity
        linarith
      rw [abs_mul]
      refine (mul_le_mul (hS z hz) young (abs_nonneg _) hS0).trans_eq ?_
      ring
    have m1 := layerIntegral_mono (t := s) hL₁ hL₂ hh.le cR cM fun x y z hz =>
      (le_abs_self _).trans (pt x y z hz)
    have cR' : Continuous fun x : Event => -(deriv V (x 3) * (w x 0 * w x 2)) := cR.neg
    have m2 := layerIntegral_mono (t := s) hL₁ hL₂ hh.le cR' cM fun x y z hz =>
      (neg_le_abs _).trans (pt x y z hz)
    rw [layerIntegral_neg] at m2
    rw [eM] at m1 m2
    exact abs_le.2 ⟨by linarith, m1⟩
  have hk : 0 < (π / h) ^ 2 := by positivity
  have prod' : |layerIntegral L₁ L₂ h (fun x => deriv V (x 3) * (w x 0 * w x 2)) s|
      ≤ r * ν * (A + 2 * B) := by
    have h0 := mul_le_mul_of_nonneg_left (wir 0) hσ0.le
    have h2 := mul_le_mul_of_nonneg_left (wir 2) (inv_nonneg.2 hσ0.le)
    have h3 : (π / h) ^ 2 * (S / 2 * (σ * N 0 + σ⁻¹ * N 2)) ≤ S / 2 * (σ * A + σ⁻¹ * B) := by
      have := mul_le_mul_of_nonneg_left (add_le_add h0 h2) (show 0 ≤ S / 2 by positivity)
      linear_combination this
    have e : S / 2 * (σ * A + σ⁻¹ * B) = (π / h) ^ 2 * (r * ν * (A + 2 * B)) := by
      rw [hσ, hr]
      field_simp
      linear_combination (S * A) * ss
    exact prod.trans (le_of_mul_le_mul_left (h3.trans_eq e) hk)
  have norm : (π / h) ^ 2 * (N 0 + N 1 + N 2) ≤ layerIntegral L₁ L₂ h (gradSq w) s := by
    have h1 := wir 0
    have h2 := wir 1
    have h3 := wir 2
    linarith
  have esum : layerIntegral L₁ L₂ h (fun x => ∑ i : Fin 3, w x i ^ 2) s = N 0 + N 1 + N 2 := by
    rw [layerIntegral_sum _ fun i _ => cn i, Fin.sum_univ_three]
  rw [esum]
  have hg : r * ν * (A + 2 * B) ≤ r * ν * layerIntegral L₁ L₂ h (gradSq w) s :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hr0 hν0.le)
  have hn := mul_le_mul_of_nonneg_left norm (mul_nonneg hν0.le (sub_nonneg.2 hr1.le))
  have := neg_le_abs (layerIntegral L₁ L₂ h (fun x => deriv V (x 3) * (w x 0 * w x 2)) s)
  linear_combination this + prod' + hg + hn

/-- **Couette flow is stable against every disturbance** for `Re = U h/ν < 2√2π²`. -/
theorem IsCouetteFlow.serrin_decay {U : ℝ} (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U (Icc 0 T) v p)
    (hRe : U * h / (mu / ρ₀) < 2 * √2 * π ^ 2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    disturbanceEnergy L₁ L₂ h (fun z => U * z / h) v t
      ≤ disturbanceEnergy L₁ L₂ h (fun z => U * z / h) v 0
        * exp (-(2 * (mu / ρ₀) * (π / h) ^ 2
            * (1 - U * h / (mu / ρ₀) / (2 * √2 * π ^ 2))) * t) := by
  have hh := H.height_pos
  have hU := H.speed_pos
  have d : deriv (fun z => U * z / h) = fun _ => U / h := funext fun z => by
    have h1 := ((hasDerivAt_id' z).const_mul U).div_const h
    rw [mul_one] at h1
    exact h1.deriv
  have e : U / h * h ^ 2 = U * h := by field_simp
  have H' : IsLayerFlow lam mu ρ₀ h L₁ L₂ (Icc 0 T) v p (fun _ => ![0, 0, 0]) := by
    have z : (fun _ => ![0, 0, 0] : VectorField) = 0 := by
      funext x i
      fin_cases i <;> rfl
    rw [z]
    exact H.toIsLayerFlow
  have key := PhysicsMath.FluidDynamics.ShearFlows.serrin_decay (S := U / h)
    (V := fun z => U * z / h) H' ((contDiff_const.mul contDiff_id).div_const h)
    (fun z _ => by simp [d])
    (by
      have : U * 0 / h = 0 := by rw [mul_zero, zero_div]
      rw [this]
      have z : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by
        funext i
        fin_cases i <;> rfl
      rw [z]
      exact H.lower)
    (by
      have : U * h / h = U := mul_div_cancel_right₀ U hh.ne'
      rw [this]
      exact H.upper)
    (fun z _ => by rw [d]; exact (abs_of_pos (div_pos hU hh)).le)
    (by rwa [e]) ht
  rwa [e] at key

/-- For a solution for all times the energy of the disturbance of Couette flow tends to zero if
`Re < 2√2π²`. -/
theorem IsCouetteFlow.tendsto_disturbanceEnergy {U : ℝ}
    (H : IsCouetteFlow lam mu ρ₀ h L₁ L₂ U (Ici 0) v p)
    (hRe : U * h / (mu / ρ₀) < 2 * √2 * π ^ 2) :
    Tendsto (disturbanceEnergy L₁ L₂ h (fun z => U * z / h) v) atTop (nhds 0) := by
  have hρ := H.density_pos
  have hmu := H.viscosity_pos
  have hh := H.height_pos
  set c := 2 * (mu / ρ₀) * (π / h) ^ 2 * (1 - U * h / (mu / ρ₀) / (2 * √2 * π ^ 2)) with hc
  have s2 : (0 : ℝ) < √2 := by positivity
  have hc0 : 0 < c := by
    have : U * h / (mu / ρ₀) / (2 * √2 * π ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      exact hRe
    exact mul_pos (mul_pos (mul_pos two_pos (div_pos hmu hρ)) (by positivity))
      (sub_pos.2 this)
  set E := disturbanceEnergy L₁ L₂ h (fun z => U * z / h) v with hE
  have lim : Tendsto (fun t => E 0 * exp (-c * t)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t => exp (-c * t)) atTop (nhds 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc0))
    simpa using h1.const_mul (E 0)
  refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ lim
  · exact mul_nonneg (by norm_num) (layerIntegral_nonneg H.period_one_pos.le H.period_two_pos.le
      hh.le fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact (H.mono (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0)).serrin_decay hRe
      (right_mem_Icc.2 ht)

/-- **Plane Poiseuille flow** `V = G x₃ (h − x₃)/(2ν)` between plates at rest is stable against
every disturbance if `G h³/(2ν²) < 2√2π²`. -/
theorem poiseuille_decay (hG : 0 ≤ G)
    (H : IsLayerFlow lam mu ρ₀ h L₁ L₂ (Icc 0 T) v p (fun _ => ![G, 0, 0]))
    (lower : NoSlip (Icc 0 T) v 0 0) (upper : NoSlip (Icc 0 T) v h 0)
    (hsmall : G * h ^ 3 / (2 * (mu / ρ₀) ^ 2) < 2 * √2 * π ^ 2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    disturbanceEnergy L₁ L₂ h (fun z => G * (z * (h - z)) / (2 * (mu / ρ₀))) v t
      ≤ disturbanceEnergy L₁ L₂ h (fun z => G * (z * (h - z)) / (2 * (mu / ρ₀))) v 0
        * exp (-(2 * (mu / ρ₀) * (π / h) ^ 2
            * (1 - G * h ^ 3 / (2 * (mu / ρ₀) ^ 2) / (2 * √2 * π ^ 2))) * t) := by
  have hh := H.height_pos
  have hν : 0 < mu / ρ₀ := div_pos H.viscosity_pos H.density_pos
  set ν := mu / ρ₀ with hνdef
  set V : ℝ → ℝ := fun z => G * (z * (h - z)) / (2 * ν) with hVdef
  have d1 : ∀ z, HasDerivAt V (G * (h - 2 * z) / (2 * ν)) z := fun z => by
    have h1 := (((hasDerivAt_id' z).mul ((hasDerivAt_id' z).const_sub h)).const_mul G).div_const
      (2 * ν)
    exact h1.congr_deriv (by ring)
  have d : deriv V = fun z => G * (h - 2 * z) / (2 * ν) := funext fun z => (d1 z).deriv
  have dd : ∀ z, deriv (deriv V) z = -(G / ν) := fun z => by
    have h1 := ((((hasDerivAt_id' z).const_mul 2).const_sub h).const_mul G).div_const (2 * ν)
    rw [d, h1.deriv]
    field_simp
  have hV : ContDiff ℝ 2 V :=
    (contDiff_const.mul (contDiff_id.mul (contDiff_const.sub contDiff_id))).div_const _
  have z3 : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by
    funext i
    fin_cases i <;> rfl
  have e : G * h / (2 * ν) * h ^ 2 / ν = G * h ^ 3 / (2 * ν ^ 2) := by field_simp
  have key := serrin_decay (S := G * h / (2 * ν)) (V := V) H hV
    (fun z _ => by
      rw [← hνdef, dd]
      field_simp
      ring)
    (by
      have : V 0 = 0 := by simp [hVdef]
      rw [this, z3]
      exact lower)
    (by
      have : V h = 0 := by simp [hVdef]
      rw [this, z3]
      exact upper)
    (fun z hz => by
      rw [d, abs_div, abs_mul, abs_of_nonneg hG, abs_of_pos (by positivity : 0 < 2 * ν)]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hG) (by positivity)
      exact abs_le.2 ⟨by linarith [hz.2], by linarith [hz.1]⟩)
    (by rwa [← hνdef, e]) ht
  rwa [← hνdef, e] at key

end PhysicsMath.FluidDynamics.ShearFlows
