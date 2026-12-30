module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import PhysicsMath.ClassicalFieldTheory.VacuumDecay.Bounce
public import PhysicsMath.Mathematics.RadialShooting

/-!
# The bounce exists

Let `U` be twice continuously differentiable with a false vacuum at `φ₊`, `U(φ₊) = U'(φ₊) = 0` and
`U''(φ₊) > 0`; let `U > 0` up to a zero `φ₁`, and `U' < 0` from `φ₁` to the true vacuum `φ₋`,
`U'(φ₋) = 0`. Then in every dimension `d ≥ 2` there is a bounce with finite action. It decreases
with the radius from a value below `φ₋` to `φ₊`.

The proof is the method of overshooting and undershooting (Coleman). Think of `φ` as the position of
a particle at the time `r` in the potential `-U`, with friction. It is released at rest at
`φ(0) = a`. If `a` is close to `φ₋` it waits there until the friction is small, and then passes
`φ₊`. If `U(a) ≥ 0` it does not have the energy to reach `φ₊`. Both sets of starts are open, so
there is a start in between, and the particle comes to rest at `φ₊`.

## Physical assumptions
As in `Bounce.lean`; the theorem is about solutions of the field equation.

## Main results
- `exists_isFiniteActionBounce`
- `exists_bounce_quartic`: the hypotheses are satisfiable

## Not covered
That the bounce is unique, that it is the solution with the least action, and the thin wall as a
limit of bounces.

## References
- S. Coleman, *Fate of the false vacuum: Semiclassical theory*, Phys. Rev. D **15**, 2929 (1977),
  doi 10.1103/PhysRevD.15.2929
-/

@[expose] public section

open MeasureTheory Set Filter Real Asymptotics PhysicsMath.Mathematics
open scoped Topology ContDiff NNReal

namespace PhysicsMath.ClassicalFieldTheory.VacuumDecay

/-! ### The theorem -/

/-- **The bounce exists**, in every dimension `d ≥ 2`, with finite action. It decreases from a
value below the true vacuum `φm` to the false vacuum `φp`. -/
theorem exists_isFiniteActionBounce {d : ℕ} (hd : 2 ≤ d) {U : ℝ → ℝ} {φp φ1 φm : ℝ}
    (hU : ContDiff ℝ 2 U) (h0 : U φp = 0) (h1 : deriv U φp = 0) (h2 : 0 < deriv (deriv U) φp)
    (h12 : φp < φ1) (h13 : φ1 < φm) (hpos : ∀ u ∈ Ioo φp φ1, 0 < U u) (hU1 : U φ1 = 0)
    (hneg : ∀ u ∈ Ico φ1 φm, deriv U u < 0) (hm : deriv U φm = 0) :
    ∃ φ, IsFiniteActionBounce d U φp φ ∧ (∀ r, φ r ∈ Ioo φp φm) ∧ ∀ r, 0 < r → deriv φ r < 0 := by
  have hd1 : 1 ≤ d := one_le_two.trans hd
  have hd1' : (1 : ℝ) ≤ d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hdU : ContDiff ℝ 1 (deriv U) := hU.deriv'
  have hUd : Differentiable ℝ U := hU.differentiable two_ne_zero
  -- a bounded Lipschitz force that agrees with `U'` where it matters
  have hlu : φp - 1 ≤ φm := by linarith
  set G : ℝ → ℝ := fun u => deriv U (projIcc (φp - 1) φm hlu u) with hGdef
  obtain ⟨K, hK⟩ := hdU.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc (φp - 1) φm)
    isCompact_Icc
  have hG : LipschitzWith K G := by
    have h := hK.to_restrict.comp (LipschitzWith.projIcc hlu)
    rwa [mul_one] at h
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := φp - 1) (b := φm)).exists_bound_of_continuousOn
    hdU.continuous.continuousOn
  have hGM : ∀ u, |G u| ≤ M := fun u => hM _ (projIcc (φp - 1) φm hlu u).2
  have hGc := hG.continuous
  have hGU : ∀ u ∈ Icc (φp - 1) φm, G u = deriv U u := fun u hu => by
    rw [hGdef]
    simp only [projIcc_of_mem hlu hu]
  have hmemp : φp ∈ Icc (φp - 1) φm := ⟨by linarith, by linarith⟩
  have hGp : G φp = 0 := (hGU _ hmemp).trans h1
  have hGm : G φm = 0 := (hGU _ (right_mem_Icc.2 hlu)).trans hm
  have hGneg : ∀ u ∈ Ico φ1 φm, G u < 0 := fun u hu => by
    rw [hGU u ⟨by linarith [hu.1], hu.2.le⟩]
    exact hneg u hu
  -- its primitive, which agrees with `U`
  set W : ℝ → ℝ := fun u => ∫ s in φp..u, G s with hWdef
  have hW : ∀ u, HasDerivAt W (G u) u := fun u => (hGc.integral_hasStrictDerivAt φp u).hasDerivAt
  have hWU : ∀ u ∈ Icc (φp - 1) φm, W u = U u := by
    intro u hu
    have h : ∫ s in φp..u, G s = ∫ s in φp..u, deriv U s :=
      intervalIntegral.integral_congr fun s hs => hGU s (uIcc_subset_Icc hmemp hu hs)
    rw [hWdef]
    dsimp only
    rw [h, intervalIntegral.integral_deriv_eq_sub (fun s _ => hUd s)
      (hdU.continuous.intervalIntegrable _ _), h0, sub_zero]
  have hWp : W φp = 0 := (hWU _ hmemp).trans h0
  have hW1 : W φ1 = 0 := (hWU _ ⟨by linarith, h13.le⟩).trans hU1
  obtain ⟨a, haI, f, hf, hall, hL, hvt⟩ := exists_isRadialOrbit_tendsto hd hG hGM hW h12 h13 hWp
    hW1 (fun u hu => by
      rw [hWU u ⟨by linarith [hu.1], by linarith [hu.2]⟩]
      exact hpos u hu) hGneg hGp hGm
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun u => (hW u).continuousAt
  have hfr := hf.continuous
  set m : ℝ → ℝ := radialMean d G f with hmdef
  have hmr : Continuous m := continuous_radialMean hGc hfr
  have hfa0 : f 0 = a := hf.apply_zero
  -- the field is even in `r`, so it lies between the vacua everywhere
  have heven : ∀ r, f (-r) = f r := by
    have h : IsRadialOrbit d G a fun r => f (-r) := by
      refine ⟨hfr.comp continuous_neg, fun r => ?_⟩
      have hodd : ∀ s, radialMean d G (fun r => f (-r)) s = m (-s) := fun s => by
        simp only [hmdef, radialMean, neg_mul]
      rw [hf.eq (-r)]
      simp only [hodd]
      have h := intervalIntegral.integral_comp_neg (a := 0) (b := r) fun s => s * m s
      rw [neg_zero] at h
      rw [intervalIntegral.integral_symm (-r) 0, ← h, ← intervalIntegral.integral_neg]
      simp only [neg_mul, neg_neg]
    intro r
    have h' := h.abs_sub_le hf hG hGM r
    rw [sub_self, abs_zero, zero_mul] at h'
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h')
  have hrange : ∀ r, f r ∈ Ioo φp φm := by
    have h : ∀ r, 0 ≤ r → f r ∈ Ioo φp φm := fun r hr =>
      ⟨(hall r hr).2.1, (hall r hr).2.2.trans_lt haI.2⟩
    intro r
    rcases le_total 0 r with hr | hr
    · exact h r hr
    · rw [← heven]
      exact h _ (neg_nonneg.2 hr)
  have hrI : ∀ r, f r ∈ Icc (φp - 1) φm := fun r =>
    ⟨by linarith [(hrange r).1], (hrange r).2.le⟩
  -- the derivatives
  have hd1f : deriv (f) = fun r => r * m r := funext fun r => (hf.hasDerivAt hGc r).deriv
  have hd2f : deriv (deriv (f)) = fun r => G (f r) - (d - 1) * m r := by
    rw [hd1f]
    exact funext fun r => (hf.hasDerivAt_velocity hGc hd1 r).deriv
  have hC2 : ContDiff ℝ 2 (f) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun r => (hf.hasDerivAt hGc r).differentiableAt, by simp, ?_⟩
    rw [contDiff_one_iff_deriv]
    refine ⟨fun r => ?_, ?_⟩
    · rw [hd1f]
      exact (hf.hasDerivAt_velocity hGc hd1 r).differentiableAt
    · rw [hd2f]
      exact (hGc.comp hfr).sub (continuous_const.mul hmr)
  have hb : IsBounce d U φp (f) := by
    refine ⟨hUd, h0, hC2, fun r hr => ?_, by simp [hd1f], hL, 0, le_rfl, ?_⟩
    · rw [hd2f, hd1f]
      dsimp only
      rw [← hGU _ (hrI r), ← mul_assoc, div_mul_cancel₀ _ hr.ne']
      ring
    · rw [hfa0]
      linarith [haI.1]
  -- the field and its derivative decay exponentially
  set μ := deriv (deriv U) φp / 2 with hμ
  have hμ0 : 0 < μ := half_pos h2
  set κ := √μ with hκ
  have hκ0 : 0 < κ := sqrt_pos.2 hμ0
  have hforce : ∀ᶠ u in 𝓝[>] φp, μ * (u - φp) ≤ deriv U u := by
    have h := hasDerivAt_iff_tendsto_slope.1
      ((hdU.differentiable one_ne_zero) φp).hasDerivAt
    have h' : ∀ᶠ u in 𝓝[>] φp, μ < slope (deriv U) φp u :=
      (h.mono_left (nhdsGT_le_nhdsNE φp)).eventually_const_lt (half_lt_self h2)
    filter_upwards [h', self_mem_nhdsWithin] with u hu hu'
    rw [slope_def_field, h1, sub_zero, lt_div_iff₀ (sub_pos.2 hu')] at hu
    exact hu.le
  have hfp : Tendsto (f) atTop (𝓝[>] φp) :=
    tendsto_nhdsWithin_iff.2 ⟨hL, Eventually.of_forall fun r => (hrange r).1⟩
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 ((hfp.eventually hforce).and (eventually_ge_atTop 0))
  have hr₀0 : 0 ≤ r₀ := (hr₀ r₀ le_rfl).2
  set y := fun r => f r - φp with hy
  set v := fun r => r * m r with hv
  have hdy : ∀ r, HasDerivAt y (v r) r := fun r => (hf.hasDerivAt hGc r).sub_const φp
  have hdv : ∀ r, HasDerivAt v (G (f r) - (d - 1) * m r) r := fun r =>
    hf.hasDerivAt_velocity hGc hd1 r
  have hy0 : ∀ r, 0 < y r := fun r => sub_pos.2 (hrange r).1
  have hvneg : ∀ r, 0 ≤ r → v r ≤ 0 := fun r hr =>
    mul_nonpos_of_nonneg_of_nonpos hr (hall r hr).1.le
  have hacc : ∀ r, r₀ ≤ r → μ * y r ≤ G (f r) - (d - 1) * m r := by
    intro r hr
    rw [hGU _ (hrI r)]
    have h3 := (hr₀ r hr).1
    have h4 : (d - 1) * m r ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (hall r (hr₀0.trans hr)).1.le
    simp only [hy]
    linarith
  have hyt : Tendsto y atTop (𝓝 0) := by
    have h := hL.sub_const φp
    rwa [sub_self] at h
  have hsq : ∀ r, r₀ ≤ r → μ * y r ^ 2 ≤ v r ^ 2 := by
    have hdq : ∀ r, HasDerivAt (fun r => v r ^ 2 - μ * y r ^ 2)
        (2 * v r * (G (f r) - (d - 1) * m r - μ * y r)) r := fun r => by
      refine (((hdv r).pow 2).sub (((hdy r).pow 2).const_mul μ)).congr_deriv ?_
      push_cast
      ring
    have hanti : AntitoneOn (fun r => v r ^ 2 - μ * y r ^ 2) (Ici r₀) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
        (fun r _ => (hdq r).continuousAt.continuousWithinAt)
        (fun r _ => (hdq r).hasDerivWithinAt) fun r hr => ?_
      rw [interior_Ici] at hr
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos zero_le_two (hvneg r (hr₀0.trans hr.out.le)))
        (sub_nonneg.2 (hacc r hr.out.le))
    have hlim : Tendsto (fun r => v r ^ 2 - μ * y r ^ 2) atTop (𝓝 0) := by
      have h := (hvt.pow 2).sub ((hyt.pow 2).const_mul μ)
      simpa using h
    intro r hr
    have h : 0 ≤ v r ^ 2 - μ * y r ^ 2 := le_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop r] with s hs
      exact hanti hr (hr.trans hs : s ∈ Ici r₀) hs)
    linarith
  have hyexp : ∀ r, r₀ ≤ r → y r ≤ y r₀ * exp (κ * r₀) * exp (-κ * r) := by
    have hdq : ∀ r, HasDerivAt (fun r => y r * exp (κ * r)) ((v r + κ * y r) * exp (κ * r)) r := by
      intro r
      refine ((hdy r).mul ((hasDerivAt_id r).const_mul κ).exp).congr_deriv ?_
      simp only [id_eq]
      ring
    have hanti : AntitoneOn (fun r => y r * exp (κ * r)) (Ici r₀) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
        (fun r _ => (hdq r).continuousAt.continuousWithinAt)
        (fun r _ => (hdq r).hasDerivWithinAt) fun r hr => ?_
      rw [interior_Ici] at hr
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (exp_pos _).le
      have h3 : (κ * y r) ^ 2 ≤ v r ^ 2 := by
        rw [mul_pow, hκ, sq_sqrt hμ0.le]
        exact hsq r hr.out.le
      have h4 := abs_le_abs_of_nonneg (mul_nonneg hκ0.le (hy0 r).le)
        (le_of_sq_le_sq (by rwa [← neg_sq (v r)] at h3)
          (neg_nonneg.2 (hvneg r (hr₀0.trans hr.out.le))))
      have h5 := le_of_sq_le_sq (by rwa [← neg_sq (v r)] at h3 : (κ * y r) ^ 2 ≤ (-v r) ^ 2)
        (neg_nonneg.2 (hvneg r (hr₀0.trans hr.out.le)))
      linarith
    intro r hr
    have h := hanti (self_mem_Ici : r₀ ∈ Ici r₀) (hr : r ∈ Ici r₀) hr
    have e : y r₀ * exp (κ * r₀) * exp (-κ * r) = y r₀ * exp (κ * r₀) / exp (κ * r) := by
      rw [neg_mul, exp_neg, ← div_eq_mul_inv]
    rw [e, le_div_iff₀ (exp_pos _)]
    exact h
  set C := y r₀ * exp (κ * r₀) with hC
  have hC0 : 0 < C := mul_pos (hy0 _) (exp_pos _)
  have hvexp : ∀ r, r₀ + 1 ≤ r → |v r| ≤ C * exp κ * exp (-κ * r) := by
    intro r hr
    have hmono : MonotoneOn v (Ici r₀) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        (fun s _ => (hdv s).continuousAt.continuousWithinAt)
        (fun s _ => (hdv s).hasDerivWithinAt) fun s hs => ?_
      rw [interior_Ici] at hs
      exact le_trans (mul_nonneg hμ0.le (hy0 s).le) (hacc s hs.out.le)
    obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope y v (sub_one_lt r)
      (fun s _ => (hdy s).continuousAt.continuousWithinAt) fun s _ => hdy s
    rw [sub_sub_cancel, div_one] at e
    have hc0 : r₀ ≤ c := by linarith [hc.1]
    have h3 := hmono (hc0 : c ∈ Ici r₀) (show r₀ ≤ r by linarith : r ∈ Ici r₀) hc.2.le
    have h4 := hyexp (r - 1) (by linarith)
    have e' : C * exp (-κ * (r - 1)) = C * exp κ * exp (-κ * r) := by
      rw [mul_assoc C, ← exp_add]
      congr 2
      ring
    rw [e'] at h4
    rw [abs_of_nonpos (hvneg r (by linarith))]
    linarith [hy0 r]
  -- hence the two parts of the action are finite
  have hpow : ∀ᶠ r : ℝ in atTop, r ^ (d - 1) * exp (-(κ / 2) * r) ≤ 1 := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d - 1 : ℕ) : ℝ) (κ / 2)
      (half_pos hκ0)
    filter_upwards [h.eventually_le_const one_pos] with r hr
    rwa [rpow_natCast] at hr
  have hdecay : ∀ (F : ℝ → ℝ) (D : ℝ), Continuous F →
      (∀ᶠ r in atTop, |F r| ≤ D * exp (-κ * r)) →
      IntegrableOn (fun r => r ^ (d - 1) * F r) (Ioi 0) := by
    intro F D hF hle'
    refine integrable_of_isBigO_exp_neg (half_pos hκ0)
      ((continuous_pow (d - 1)).mul hF).continuousOn (IsBigO.of_bound D ?_)
    filter_upwards [hle', hpow, eventually_ge_atTop 0] with r h3 h4 h5
    have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h3) (exp_pos _)
    have e : exp (-κ * r) = exp (-(κ / 2) * r) * exp (-(κ / 2) * r) := by
      rw [← exp_add]
      ring_nf
    rw [norm_mul, norm_pow, Real.norm_of_nonneg h5, Real.norm_of_nonneg (exp_pos _).le,
      Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left h3 (pow_nonneg h5 _)).trans ?_
    rw [e]
    have h6 := mul_le_mul_of_nonneg_right h4
      (mul_nonneg hD (exp_pos (-(κ / 2) * r)).le)
    linarith
  refine ⟨f, ⟨hb, ?_, ?_⟩, hrange, fun r hr => ?_⟩
  · rw [hd1f]
    refine hdecay (fun r => v r ^ 2) ((C * exp κ) ^ 2) ((continuous_id.mul hmr).pow 2) ?_
    filter_upwards [eventually_ge_atTop (r₀ + 1), eventually_ge_atTop 0] with r h3 h4
    have h5 := hvexp r h3
    have h6 : exp (-κ * r) ≤ 1 := exp_le_one_iff.2 (by
      rw [neg_mul]
      exact neg_nonpos.2 (mul_nonneg hκ0.le h4))
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) h5 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_of_le_one_right (exp_pos _).le h6) (sq_nonneg _)
  · have hUW : (fun r => r ^ (d - 1) * U (f r)) = fun r => r ^ (d - 1) * W (f r) :=
      funext fun r => by rw [hWU _ (hrI r)]
    rw [hUW]
    refine hdecay (fun r => W (f r)) (M * C) (hWc.comp hfr) ?_
    filter_upwards [eventually_ge_atTop r₀] with r h3
    have h4 : |W (f r)| ≤ M * y r := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := φp) (b := f r) (C := M)
        (f := G) fun s _ => hGM s
      rwa [Real.norm_eq_abs, abs_of_pos (hy0 r)] at h
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hGM 0)
    refine h4.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hyexp r h3) hM0
  · rw [hd1f]
    exact mul_neg_of_pos_of_neg hr (hall r hr.le).1

/-- An example: the potential `3φ⁴ - 5φ³ + (3/2)φ²` with the false vacuum `0` and the true vacuum
`1` has a bounce in four dimensions. -/
theorem exists_bounce_quartic :
    ∃ φ, IsFiniteActionBounce 4 (fun u => 3 * u ^ 4 - 5 * u ^ 3 + 3 / 2 * u ^ 2) 0 φ := by
  set U : ℝ → ℝ := fun u => 3 * u ^ 4 - 5 * u ^ 3 + 3 / 2 * u ^ 2 with hU
  have hd : ∀ u, HasDerivAt U (12 * u ^ 3 - 15 * u ^ 2 + 3 * u) u := fun u => by
    refine ((((hasDerivAt_pow 4 u).const_mul 3).sub ((hasDerivAt_pow 3 u).const_mul 5)).add
      ((hasDerivAt_pow 2 u).const_mul (3 / 2))).congr_deriv ?_
    push_cast
    ring
  have hd' : deriv U = fun u => 12 * u ^ 3 - 15 * u ^ 2 + 3 * u := funext fun u => (hd u).deriv
  have hdd : deriv (deriv U) 0 = 3 := by
    rw [hd']
    refine (((((hasDerivAt_pow 3 (0 : ℝ)).const_mul 12).sub
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 15)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul 3)).congr_deriv ?_).deriv
    simp
  -- the zero `φ1 = (5 - √7)/6` of the potential
  have h7 : √7 ^ 2 = 7 := sq_sqrt (by norm_num)
  have h7l : 2 < √7 := by
    rw [lt_sqrt two_pos.le]
    norm_num
  have h7u : √7 < 3 := by
    rw [sqrt_lt' three_pos]
    norm_num
  have hfac : ∀ u, U u = 3 * u ^ 2 * ((u - (5 - √7) / 6) * (u - (5 + √7) / 6)) := fun u => by
    rw [hU]
    dsimp only
    linear_combination (u ^ 2 / 12) * h7
  have h1 : (0 : ℝ) < (5 - √7) / 6 := by linarith
  have h2 : (5 - √7) / 6 < 1 := by linarith
  obtain ⟨φ, hφ, -⟩ := exists_isFiniteActionBounce (d := 4) (U := U) (φp := 0)
    (φ1 := (5 - √7) / 6) (φm := 1) (by norm_num) (by rw [hU]; fun_prop) (by simp [hU])
    (by rw [hd']; simp) (by rw [hdd]; norm_num) h1 h2 (fun u hu => by
      rw [hfac]
      have h3 : u - (5 - √7) / 6 < 0 := sub_neg.2 hu.2
      have h4 : u - (5 + √7) / 6 < 0 := by linarith [hu.2]
      exact mul_pos (mul_pos three_pos (pow_pos hu.1 2)) (mul_pos_of_neg_of_neg h3 h4))
    (by rw [hfac, sub_self, zero_mul, mul_zero]) (fun u hu => by
      rw [hd']
      have h3 : 1 / 4 < u := lt_of_lt_of_le (by linarith) hu.1
      have e : 12 * u ^ 3 - 15 * u ^ 2 + 3 * u = -(3 * u * (4 * u - 1) * (1 - u)) := by ring
      dsimp only
      rw [e]
      exact neg_neg_of_pos (mul_pos (mul_pos (mul_pos three_pos (by linarith)) (by linarith))
        (sub_pos.2 hu.2))) (by rw [hd']; norm_num)
  exact ⟨φ, hφ⟩

end PhysicsMath.ClassicalFieldTheory.VacuumDecay
