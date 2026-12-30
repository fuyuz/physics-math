module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Complex.RealDeriv
public import PhysicsMath.Mathematics.WaveAsymptotics
public import PhysicsMath.Relativity.BlackHoles.Rotating.BoyerLindquist

/-!
# Superradiance

A scalar field `□Φ = 0` in Kerr's metric separates (`ScalarWaves.lean`):
`Φ = e^{i(mφ - ωv)} R(r) S(u)` with `Δ R'' + (2r - 2M) R' - 2 i K R' - (2 i ω r + λ) R = 0`,
`K = (r² + a²) ω - a m`. With the tortoise radius `x`, `dx/dr = (r² + a²)/Δ`, and the time and
angle of Boyer and Lindquist, `ψ = √(r² + a²) e^{i(m G - ω F)} R` solves `ψ'' + V ψ = 0` with a
real `V` that tends to `(ω - m Ω_H)²` at the horizon and to `ω²` far away. So a wave of amplitude
`1` that comes in with the reflected amplitude `Refl` and passes the horizon with `T` has
`1 - |Refl|² = ((ω - m Ω_H)/ω) |T|²`: **for `0 < ω < m Ω_H` it comes back stronger**.

## Physical assumptions
- The scalar wave equation `□Φ = 0` for a test field. Waves at the horizon go in: `ψ ~ e^{-ikx}`
  with `k = ω - m Ω_H` is the wave that is regular in the coordinates `v`, `r` (input). `m` is an
  integer for a single-valued field; the statements hold for every real `m`.

## Main definitions
- `kerrRadialWave`, `kerrRadialWaveDeriv`, `kerrWavePotential`

## Main results
- `exists_kerrRadius`: the radius as a function of the tortoise radius
- `isSecondOrderSolution_kerrRadialWave`
- `tendsto_kerrWavePotential_horizon`, `tendsto_kerrWavePotential_atTop`
- `kerr_superradiance`, `one_lt_norm_of_kerr_superradiance`

## Not covered
The existence of the spheroidal harmonics and of solutions of the radial equation with the given
asymptotic forms; fields of spin one and two.

## References
- J. M. Bardeen, W. H. Press, S. A. Teukolsky, *Rotating Black Holes: Locally Nonrotating Frames,
  Energy Extraction, and Scalar Synchrotron Radiation*, Astrophys. J. 178, 347 (1972),
  doi 10.1086/151796
-/

@[expose] public section

open scoped Topology Matrix
open Filter Set Complex PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.BlackHoles

variable {M a m ω lam r : ℝ}

/-! ### The radial equation in the tortoise radius -/

/-- **The radius as a function of the tortoise radius** `x`: `dr/dx = Δ/(r² + a²)`; it runs from
the horizon to infinity. -/
theorem exists_kerrRadius (hM : 0 < M) (h : a ^ 2 < M ^ 2) :
    ∃ ρ : ℝ → ℝ, (∀ x, kerrRPlus M a < ρ x
        ∧ HasDerivAt ρ (kerrDelta M a (ρ x) / (ρ x ^ 2 + a ^ 2)) x)
      ∧ Tendsto ρ atBot (𝓝 (kerrRPlus M a)) ∧ Tendsto ρ atTop atTop := by
  set rp := kerrRPlus M a with hrp
  set rm := kerrRMinus M a with hrm
  have hsq : 0 < √(M ^ 2 - a ^ 2) := Real.sqrt_pos.2 (sub_pos.2 h)
  have hpm : rm < rp := by
    simp only [hrp, hrm, kerrRPlus, kerrRMinus]
    linarith
  have hrm0 : 0 ≤ rm := by
    have : √(M ^ 2 - a ^ 2) ≤ M :=
      (Real.sqrt_le_left hM.le).2 (sub_le_self _ (sq_nonneg a))
    simp only [hrm, kerrRMinus]
    linarith
  have hrp0 : 0 < rp := hrm0.trans_lt hpm
  have hc : 0 < 2 * M / (rp - rm) := div_pos (by linarith) (sub_pos.2 hpm)
  have hΔ : ∀ r, rp < r → 0 < kerrDelta M a r / (r ^ 2 + a ^ 2) := fun r hr =>
    div_pos (kerrDelta_pos_of_outside h hr)
      (add_pos_of_pos_of_nonneg (pow_pos (hrp0.trans hr) 2) (sq_nonneg a))
  have hF : ∀ r, rp < r → HasDerivAt (kerrTortoise M a) ((r ^ 2 + a ^ 2) / kerrDelta M a r) r :=
    fun r hr => hasDerivAt_kerrTortoise h hr
  have hcont : ContinuousOn (kerrTortoise M a) (Ioi rp) := fun r hr =>
    (hF r hr).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (kerrTortoise M a) (Ioi rp) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi _) hcont
      (f' := fun r => (r ^ 2 + a ^ 2) / kerrDelta M a r)
      (fun r hr => (hF r (by rwa [interior_Ioi] at hr)).hasDerivWithinAt) fun r hr => ?_
    rw [interior_Ioi] at hr
    rw [← inv_div]
    exact inv_pos.2 (hΔ r hr)
  -- the limits of the primitive
  have hbot : Tendsto (kerrTortoise M a) (𝓝[>] rp) atBot := by
    have h1 : Tendsto (fun r => Real.log (r - rp)) (𝓝[>] rp) atBot := by
      refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Tendsto (fun r => r - rp) (𝓝 rp) (𝓝 (rp - rp)) :=
          tendsto_id.sub_const rp
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun r hr => sub_pos.2 (mem_Ioi.1 hr)
    have h2 : Tendsto (fun r => r - 2 * M / (rp - rm) * (rm * Real.log (r - rm))) (𝓝[>] rp)
        (𝓝 (rp - 2 * M / (rp - rm) * (rm * Real.log (rp - rm)))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      exact continuousAt_id.sub (continuousAt_const.mul (continuousAt_const.mul
        ((continuousAt_id.sub continuousAt_const).log (sub_pos.2 hpm).ne')))
    have h3 := h2.add_atBot ((h1.const_mul_atBot hrp0).const_mul_atBot hc)
    refine h3.congr fun r => ?_
    rw [kerrTortoise, ← hrp, ← hrm]
    ring
  have htop : Tendsto (kerrTortoise M a) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_right atTop (-(2 * M * rm)) tendsto_id)
    filter_upwards [eventually_ge_atTop (rp + 1)] with r hr
    have h1 : 0 ≤ Real.log (r - rp) := Real.log_nonneg (by linarith)
    have h2 : Real.log (r - rp) ≤ Real.log (r - rm) :=
      Real.log_le_log (by linarith) (by linarith)
    -- `log (r - r₋) - log (r - r₊) ≤ (r₊ - r₋)/(r - r₊)`
    have h4 : Real.log (r - rm) - Real.log (r - rp) ≤ rp - rm := by
      have hpos : 0 < r - rp := by linarith
      rw [← Real.log_div (by linarith) hpos.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) hpos)).trans ?_
      rw [div_sub_one hpos.ne', div_le_iff₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ r - rp by linarith) (sub_pos.2 hpm).le]
    have h5 : 2 * M / (rp - rm) * (rm * (rp - rm)) = 2 * M * rm := by
      field_simp [(sub_pos.2 hpm).ne']
    have h6 : -(2 * M * rm) ≤ 2 * M / (rp - rm) * (rp * Real.log (r - rp)
        - rm * Real.log (r - rm)) := by
      rw [← h5, ← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      nlinarith [mul_le_mul_of_nonneg_left h4 hrm0, mul_nonneg (sub_pos.2 hpm).le h1]
    rw [kerrTortoise, ← hrp, ← hrm, id]
    linarith
  have hsurj : ∀ x : ℝ, ∃ r, rp < r ∧ kerrTortoise M a r = x := fun x => by
    obtain ⟨r₁, h1, h1'⟩ := ((hbot.eventually (eventually_lt_atBot x)).and
      eventually_mem_nhdsWithin).exists
    obtain ⟨r₂, h2, h2'⟩ := ((htop.eventually (eventually_gt_atTop x)).and
      (eventually_gt_atTop r₁)).exists
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc h2'.le
      (hcont.mono fun t ht => lt_of_lt_of_le h1' ht.1) ⟨h1.le, h2.le⟩
    exact ⟨r, lt_of_lt_of_le h1' hr.1, e⟩
  let F : Ioi rp → ℝ := fun r => kerrTortoise M a r
  have hFmono : StrictMono F := fun r s hrs => hmono r.2 s.2 hrs
  have hFsurj : Function.Surjective F := fun x => by
    obtain ⟨r, hr, e⟩ := hsurj x
    exact ⟨⟨r, hr⟩, e⟩
  set e := hFmono.orderIsoOfSurjective F hFsurj with he
  set ρ : ℝ → ℝ := fun x => (e.symm x : ℝ) with hρ
  have hρ1 : ∀ x, rp < ρ x := fun x => (e.symm x).2
  have hρF : ∀ x, kerrTortoise M a (ρ x) = x := fun x => e.apply_symm_apply x
  have hρc : Continuous ρ := continuous_subtypeVal.comp e.symm.continuous
  have hρm : StrictMono ρ := fun x y hxy => e.symm.strictMono hxy
  have hρinv : ∀ r, rp < r → ρ (kerrTortoise M a r) = r := fun r hr =>
    congrArg Subtype.val (e.symm_apply_apply ⟨r, hr⟩)
  refine ⟨ρ, fun x => ⟨hρ1 x, ?_⟩, ?_, ?_⟩
  · have := HasDerivAt.of_local_left_inverse (hρc.continuousAt (x := x)) (hF _ (hρ1 x))
      (by rw [← inv_div]; exact inv_ne_zero (hΔ _ (hρ1 x)).ne')
      (Eventually.of_forall hρF)
    rwa [inv_div] at this
  · refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun x => hb.trans (hρ1 x),
      fun b hb => ?_⟩
    filter_upwards [eventually_lt_atBot (kerrTortoise M a b)] with x hx
    exact (hρm hx).trans_eq (hρinv b hb)
  · refine tendsto_atTop_atTop_of_monotone hρm.monotone fun b => ?_
    have hb : rp < max b (rp + 1) := lt_of_lt_of_le (lt_add_one rp) (le_max_right _ _)
    exact ⟨kerrTortoise M a (max b (rp + 1)), (le_max_left _ _).trans_eq (hρinv _ hb).symm⟩

/-- `ψ = √(r² + a²) e^{i(m G - ω F)} R`: the radial function with the time and the angle of
Boyer and Lindquist. -/
noncomputable def kerrRadialWave (M a m ω : ℝ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  exp (((m * kerrTwist M a r - ω * kerrTortoise M a r : ℝ) : ℂ) * I)
    * (√(r ^ 2 + a ^ 2) : ℝ) * R r

/-- The derivative `dψ/dx` of `kerrRadialWave` with respect to the tortoise radius. -/
noncomputable def kerrRadialWaveDeriv (M a m ω : ℝ) (R R' : ℝ → ℂ) (r : ℝ) : ℂ :=
  exp (((m * kerrTwist M a r - ω * kerrTortoise M a r : ℝ) : ℂ) * I) / (√(r ^ 2 + a ^ 2) : ℝ)
    * (kerrDelta M a r * R' r
      + (kerrDelta M a r * r / (r ^ 2 + a ^ 2) - I * ((r ^ 2 + a ^ 2) * ω - a * m)) * R r)

/-- The potential `V = (K² - λΔ)/(r² + a²)² - G² - dG/dx` with `G = rΔ/(r² + a²)²`. -/
noncomputable def kerrWavePotential (M a m ω lam r : ℝ) : ℝ :=
  (ω - a * m / (r ^ 2 + a ^ 2)) ^ 2 - lam * kerrDelta M a r / (r ^ 2 + a ^ 2) ^ 2
    - (r * kerrDelta M a r / (r ^ 2 + a ^ 2) ^ 2) ^ 2
    - kerrDelta M a r / (r ^ 2 + a ^ 2)
      * (((kerrDelta M a r + r * (2 * r - 2 * M)) * (r ^ 2 + a ^ 2)
          - 4 * r ^ 2 * kerrDelta M a r) / (r ^ 2 + a ^ 2) ^ 3)

/-- **The radial equation in the tortoise radius is `ψ'' + V ψ = 0`.** -/
theorem isSecondOrderSolution_kerrRadialWave (hM : 0 < M) (h : a ^ 2 < M ^ 2) {ρ : ℝ → ℝ}
    (hρ : ∀ x, kerrRPlus M a < ρ x
      ∧ HasDerivAt ρ (kerrDelta M a (ρ x) / (ρ x ^ 2 + a ^ 2)) x)
    {R R' R'' : ℝ → ℂ} (hR : ∀ r, kerrRPlus M a < r → HasDerivAt R (R' r) r)
    (hR' : ∀ r, kerrRPlus M a < r → HasDerivAt R' (R'' r) r)
    (heq : ∀ r, kerrRPlus M a < r → kerrDelta M a r * R'' r + (2 * r - 2 * M) * R' r
        - 2 * I * ((r ^ 2 + a ^ 2) * ω - a * m) * R' r - (2 * I * ω * r + lam) * R r = 0) :
    IsSecondOrderSolution (fun x => -kerrWavePotential M a m ω lam (ρ x))
      (fun x => kerrRadialWave M a m ω R (ρ x))
      (fun x => kerrRadialWaveDeriv M a m ω R R' (ρ x)) := by
  have hpos : ∀ x, 0 < ρ x := fun x =>
    (kerrRPlus_pos hM).trans (hρ x).1
  have key : ∀ x, HasDerivAt (fun x => kerrRadialWave M a m ω R (ρ x))
        (kerrRadialWaveDeriv M a m ω R R' (ρ x)) x
      ∧ HasDerivAt (fun x => kerrRadialWaveDeriv M a m ω R R' (ρ x))
        ((-kerrWavePotential M a m ω lam (ρ x)) • kerrRadialWave M a m ω R (ρ x)) x := by
    intro x
    obtain ⟨hout, hd⟩ := hρ x
    have heqr := heq _ hout
    have hRr := hR _ hout
    have hRr' := hR' _ hout
    set r := ρ x with hr
    have hr0 : 0 < r := hpos x
    have hΔ : 0 < kerrDelta M a r := kerrDelta_pos_of_outside h hout
    have hq : 0 < r ^ 2 + a ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hr0 2) (sq_nonneg a)
    set n := √(r ^ 2 + a ^ 2) with hn
    have hn0 : n ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    have hn2 : n ^ 2 = r ^ 2 + a ^ 2 := Real.sq_sqrt hq.le
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2 + a ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const (a ^ 2)
    have hN : HasDerivAt (fun r : ℝ => (√(r ^ 2 + a ^ 2) : ℂ)) ((r / n : ℝ) : ℂ) r := by
      refine ((hsq.sqrt hq.ne').congr_deriv ?_).ofReal_comp
      rw [← hn]
      field_simp
    have hθ : HasDerivAt (fun r => m * kerrTwist M a r - ω * kerrTortoise M a r)
        (m * (a / kerrDelta M a r) - ω * ((r ^ 2 + a ^ 2) / kerrDelta M a r)) r :=
      ((hasDerivAt_kerrTwist h hout).const_mul m).sub ((hasDerivAt_kerrTortoise h hout).const_mul ω)
    have hE := (hθ.ofReal_comp.mul_const I).cexp
    have hDr : HasDerivAt (kerrDelta M a) (2 * r - 2 * M) r := by
      unfold kerrDelta
      simpa using (((hasDerivAt_pow 2 r).fun_sub
        ((hasDerivAt_id' r).const_mul (2 * M))).add_const (a ^ 2))
    have hG : HasDerivAt (fun r => kerrDelta M a r * r / (r ^ 2 + a ^ 2))
        ((((2 * r - 2 * M) * r + kerrDelta M a r) * (r ^ 2 + a ^ 2)
          - kerrDelta M a r * r * (2 * r)) / (r ^ 2 + a ^ 2) ^ 2) r :=
      ((hDr.fun_mul (hasDerivAt_id' r)).congr_deriv (by ring)).fun_div hsq hq.ne'
    have hK : HasDerivAt (fun r : ℝ => I * ((r ^ 2 + a ^ 2) * ω - a * m)) (I * (2 * r * ω)) r := by
      have := ((hsq.mul_const ω).sub_const (a * m)).ofReal_comp
      simpa using this.const_mul I
    have hB := (hDr.ofReal_comp.mul hRr').add ((hG.ofReal_comp.sub hK).mul hRr)
    have hψ := (hE.mul hN).mul hRr
    have hψ' := (hE.div hN (by rw [← hn]; exact_mod_cast hn0)).mul hB
    have hΔC : (kerrDelta M a r : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
    have hqC : ((r : ℂ) ^ 2 + a ^ 2) ≠ 0 := by exact_mod_cast hq.ne'
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hn2C : (n : ℂ) ^ 2 = (r : ℂ) ^ 2 + a ^ 2 := by exact_mod_cast hn2
    constructor
    · have h1 := HasDerivAt.scomp x (g₁ := kerrRadialWave M a m ω R) (h := ρ) hψ hd
      refine h1.congr_deriv ?_
      simp only [real_smul, kerrRadialWaveDeriv, Pi.mul_apply, ← hn]
      push_cast
      field_simp
      rw [hn2C]
      ring
    · have hψ'' := hψ'.congr_of_eventuallyEq (f₁ := kerrRadialWaveDeriv M a m ω R R')
        (Eventually.of_forall fun s => by
          simp only [kerrRadialWaveDeriv, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
          push_cast
          ring)
      have h2 := HasDerivAt.scomp x (g₁ := kerrRadialWaveDeriv M a m ω R R') (h := ρ)
        hψ'' hd
      refine h2.congr_deriv ?_
      have hR2 : R'' r = (2 * I * ((r ^ 2 + a ^ 2) * ω - a * m) * R' r
          + (2 * I * ω * r + lam) * R r - (2 * r - 2 * M) * R' r) / kerrDelta M a r := by
        rw [eq_div_iff hΔC]
        linear_combination heqr
      simp only [real_smul, kerrRadialWave, kerrWavePotential, Pi.mul_apply, Pi.add_apply,
        Pi.sub_apply, Pi.div_apply, ← hn]
      rw [hR2]
      push_cast
      -- only the terms with `I²` need `I² = -1`
      linear_combination (norm := skip)
        exp (((m : ℂ) * kerrTwist M a r - ω * kerrTortoise M a r) * I) * n
          * (((r : ℂ) ^ 2 + a ^ 2) * ω - a * m) ^ 2 * R r / ((r : ℂ) ^ 2 + a ^ 2) ^ 2 * I_sq
      field_simp
      rw [show (n : ℂ) ^ 4 = ((r : ℂ) ^ 2 + a ^ 2) ^ 2 by rw [← hn2C]; ring, hn2C]
      ring
  refine ⟨fun x => (key x).1, continuous_iff_continuousAt.2 fun x => (key x).2.continuousAt, ∅,
    countable_empty, fun x _ => (key x).2⟩

/-- At the horizon `V → (ω - m Ω_H)²`. -/
theorem tendsto_kerrWavePotential_horizon (hM : 0 < M) (h : a ^ 2 < M ^ 2) :
    Tendsto (kerrWavePotential M a m ω lam) (𝓝 (kerrRPlus M a))
      (𝓝 ((ω - m * kerrOmegaH a (kerrRPlus M a)) ^ 2)) := by
  have hr := kerrRPlus_pos (a := a) hM
  have hq : kerrRPlus M a ^ 2 + a ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (pow_pos hr 2) (sq_nonneg a)).ne'
  have hD : kerrDelta M a (kerrRPlus M a) = 0 := kerrDelta_kerrRPlus h.le
  have hc : ContinuousAt (kerrWavePotential M a m ω lam) (kerrRPlus M a) := by
    unfold kerrWavePotential kerrDelta
    fun_prop (disch := first | exact hq | exact pow_ne_zero _ hq)
  have e : kerrWavePotential M a m ω lam (kerrRPlus M a)
      = (ω - m * kerrOmegaH a (kerrRPlus M a)) ^ 2 := by
    rw [kerrWavePotential, hD, kerrOmegaH]
    ring
  exact e ▸ hc.tendsto

/-- Far away `V → ω²`. -/
theorem tendsto_kerrWavePotential_atTop :
    Tendsto (kerrWavePotential M a m ω lam) atTop (𝓝 (ω ^ 2)) := by
  set w : ℝ → ℝ := fun r => (r ^ 2 + a ^ 2)⁻¹ with hw
  have hw0 : Tendsto w atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).atTop_add tendsto_const_nhds).inv_tendsto_atTop
  have hrw : Tendsto (fun r => r * w r) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact mul_nonneg hr (inv_nonneg.2 (by positivity))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [hw, ← div_eq_mul_inv, div_le_iff₀ (add_pos_of_pos_of_nonneg (pow_pos hr 2)
        (sq_nonneg a)), inv_mul_eq_div, le_div_iff₀ hr, ← sq]
      exact le_add_of_nonneg_right (sq_nonneg a)
  set d : ℝ → ℝ := fun r => 1 - 2 * M * (r * w r) with hd
  have hd1 : Tendsto d atTop (𝓝 1) := by
    simpa using (hrw.const_mul (2 * M)).const_sub 1
  have hlim := ((((hw0.const_mul (a * m)).const_sub ω).pow 2).sub
      ((hd1.mul hw0).const_mul lam)).sub ((hd1.mul hrw).pow 2)
  have hlim' := hlim.sub (hd1.mul (((hd1.mul hw0).add ((hrw.pow 2).const_mul 2)).sub
      ((hrw.mul hw0).const_mul (2 * M)) |>.sub (((hrw.pow 2).mul hd1).const_mul 4)))
  have e : ω ^ 2 = (ω - a * m * 0) ^ 2 - lam * (1 * 0) - (1 * 0) ^ 2
      - 1 * (1 * 0 + 2 * 0 ^ 2 - 2 * M * (0 * 0) - 4 * (0 ^ 2 * 1)) := by ring
  rw [e]
  refine hlim'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hq : r ^ 2 + a ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (pow_pos hr 2) (sq_nonneg a)).ne'
  have hdr : d r = kerrDelta M a r / (r ^ 2 + a ^ 2) := by
    simp only [hd, hw, kerrDelta]
    field_simp
    ring
  rw [hdr, kerrWavePotential]
  simp only [hw]
  field_simp
  ring

/-- **Superradiance**: if the wave comes in with amplitude `1`, is reflected with `Refl` and goes
into the horizon with `T`, then `ω (1 - |Refl|²) = (ω - m Ω_H) |T|²`. -/
theorem kerr_superradiance (hM : 0 < M) (h : a ^ 2 < M ^ 2) {ρ : ℝ → ℝ}
    (hρ : ∀ x, kerrRPlus M a < ρ x
      ∧ HasDerivAt ρ (kerrDelta M a (ρ x) / (ρ x ^ 2 + a ^ 2)) x)
    {R R' R'' : ℝ → ℂ} (hR : ∀ r, kerrRPlus M a < r → HasDerivAt R (R' r) r)
    (hR' : ∀ r, kerrRPlus M a < r → HasDerivAt R' (R'' r) r)
    (heq : ∀ r, kerrRPlus M a < r → kerrDelta M a r * R'' r + (2 * r - 2 * M) * R' r
        - 2 * I * ((r ^ 2 + a ^ 2) * ω - a * m) * R' r - (2 * I * ω * r + lam) * R r = 0)
    {Refl T : ℂ}
    (hψr : Tendsto (fun x : ℝ => kerrRadialWave M a m ω R (ρ x)
      - (exp (-(I * ω * x)) + Refl * exp (I * ω * x))) atTop (𝓝 0))
    (hφr : Tendsto (fun x : ℝ => kerrRadialWaveDeriv M a m ω R R' (ρ x)
      - I * ω * (Refl * exp (I * ω * x) - exp (-(I * ω * x)))) atTop (𝓝 0))
    (hψl : Tendsto (fun x : ℝ => kerrRadialWave M a m ω R (ρ x)
      - T * exp (-(I * (ω - m * kerrOmegaH a (kerrRPlus M a) : ℝ) * x))) atBot (𝓝 0))
    (hφl : Tendsto (fun x : ℝ => kerrRadialWaveDeriv M a m ω R R' (ρ x)
      + I * (ω - m * kerrOmegaH a (kerrRPlus M a) : ℝ)
        * (T * exp (-(I * (ω - m * kerrOmegaH a (kerrRPlus M a) : ℝ) * x)))) atBot (𝓝 0)) :
    ω * (1 - ‖Refl‖ ^ 2) = (ω - m * kerrOmegaH a (kerrRPlus M a)) * ‖T‖ ^ 2 :=
  (isSecondOrderSolution_kerrRadialWave hM h hρ hR hR' heq).flux_eq hψr hφr hψl hφl

/-- **For `0 < ω < m Ω_H` the wave comes back stronger**, if anything goes into the horizon. -/
theorem one_lt_norm_of_kerr_superradiance {Refl T : ℂ} {k : ℝ}
    (hflux : ω * (1 - ‖Refl‖ ^ 2) = k * ‖T‖ ^ 2) (hω : 0 < ω) (hk : k < 0) (hT : T ≠ 0) :
    1 < ‖Refl‖ := by
  have h1 : k * ‖T‖ ^ 2 < 0 := mul_neg_of_neg_of_pos hk (pow_pos (norm_pos_iff.2 hT) 2)
  rw [← hflux] at h1
  have h2 := neg_of_mul_neg_right h1 hω.le
  exact (one_lt_sq_iff₀ (norm_nonneg _)).1 (by linarith)

end PhysicsMath.Relativity.BlackHoles
