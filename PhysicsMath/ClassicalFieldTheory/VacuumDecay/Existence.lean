module

public import PhysicsMath.ClassicalFieldTheory.VacuumDecay.Bounce
public import PhysicsMath.Mathematics.ExponentialBounds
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

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
open scoped Topology ContDiff NNReal

namespace PhysicsMath.ClassicalFieldTheory.VacuumDecay

/-! ### The steps of the proof -/

/-- A bounded Lipschitz force that agrees with `U'` on `[φp - 1, φm]`, with a primitive that agrees
with `U` there. -/
private theorem exists_bounded_force {U : ℝ → ℝ} {φp φm : ℝ} (hU : ContDiff ℝ 2 U) (h0 : U φp = 0)
    (h : φp ≤ φm) :
    ∃ (G W : ℝ → ℝ) (K : ℝ≥0) (M : ℝ), LipschitzWith K G ∧ (∀ u, |G u| ≤ M) ∧
      (∀ u, HasDerivAt W (G u) u) ∧ (∀ u ∈ Icc (φp - 1) φm, G u = deriv U u) ∧
      ∀ u ∈ Icc (φp - 1) φm, W u = U u := by
  have hdU : ContDiff ℝ 1 (deriv U) := hU.deriv'
  have hlu : φp - 1 ≤ φm := by linarith
  set G : ℝ → ℝ := fun u => deriv U (projIcc (φp - 1) φm hlu u) with hGdef
  obtain ⟨K, hK⟩ := hdU.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc (φp - 1) φm)
    isCompact_Icc
  have hG : LipschitzWith K G := by
    have h := hK.to_restrict.comp (LipschitzWith.projIcc hlu)
    rwa [mul_one] at h
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := φp - 1) (b := φm)).exists_bound_of_continuousOn
    hdU.continuous.continuousOn
  have hGU : ∀ u ∈ Icc (φp - 1) φm, G u = deriv U u := fun u hu => by
    rw [hGdef]
    simp only [projIcc_of_mem hlu hu]
  have hmemp : φp ∈ Icc (φp - 1) φm := ⟨by linarith, h⟩
  refine ⟨G, fun u => ∫ s in φp..u, G s, K, M, hG, fun u => hM _ (projIcc (φp - 1) φm hlu u).2,
    fun u => (hG.continuous.integral_hasStrictDerivAt φp u).hasDerivAt, hGU, fun u hu => ?_⟩
  have e : ∫ s in φp..u, G s = ∫ s in φp..u, deriv U s :=
    intervalIntegral.integral_congr fun s hs => hGU s (uIcc_subset_Icc hmemp hu hs)
  dsimp only
  rw [e, intervalIntegral.integral_deriv_eq_sub (fun s _ => hU.differentiable two_ne_zero s)
    (hdU.continuous.intervalIntegrable _ _), h0, sub_zero]

/-- A motion that comes to rest at an equilibrium `φp` at which the force grows linearly does so
exponentially fast, together with its velocity. -/
private theorem exists_exp_bounds {d : ℕ} (hd : 1 ≤ d) {G f : ℝ → ℝ} {φp a μ : ℝ}
    (hG : Continuous G) (hf : IsRadialOrbit d G a f) (hμ : 0 < μ)
    (hforce : ∀ᶠ u in 𝓝[>] φp, μ * (u - φp) ≤ G u)
    (hlt : ∀ r, φp < f r) (hm : ∀ r, 0 ≤ r → radialMean d G f r ≤ 0)
    (hL : Tendsto f atTop (𝓝 φp)) (hvt : Tendsto (fun r => r * radialMean d G f r) atTop (𝓝 0)) :
    ∃ C, ∀ᶠ r in atTop, f r - φp ≤ C * exp (-√μ * r) ∧
      |r * radialMean d G f r| ≤ C * exp (-√μ * r) := by
  have hfp : Tendsto f atTop (𝓝[>] φp) :=
    tendsto_nhdsWithin_iff.2 ⟨hL, Eventually.of_forall hlt⟩
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 ((hfp.eventually hforce).and (eventually_ge_atTop 0))
  have hr₀0 : 0 ≤ r₀ := (hr₀ r₀ le_rfl).2
  set y := fun r => f r - φp with hy
  set v := fun r => r * radialMean d G f r with hv
  have hdy : ∀ r, HasDerivAt y (v r) r := fun r => (hf.hasDerivAt hG r).sub_const φp
  have hdv : ∀ r, HasDerivAt v (G (f r) - (d - 1) * radialMean d G f r) r := fun r =>
    hf.hasDerivAt_velocity hG hd r
  have hy0 : ∀ r, r₀ ≤ r → 0 < y r := fun r _ => sub_pos.2 (hlt r)
  have hv0 : ∀ r, r₀ ≤ r → v r ≤ 0 := fun r hr =>
    mul_nonpos_of_nonneg_of_nonpos (hr₀0.trans hr) (hm r (hr₀0.trans hr))
  have hacc : ∀ r, r₀ ≤ r → μ * y r ≤ G (f r) - (d - 1) * radialMean d G f r := by
    intro r hr
    have hd' : (0 : ℝ) ≤ d - 1 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have h1 := mul_nonpos_of_nonneg_of_nonpos hd' (hm r (hr₀0.trans hr))
    have h2 := (hr₀ r hr).1
    simp only [hy]
    linarith
  have hyt : Tendsto y atTop (𝓝 0) := by simpa [hy] using hL.sub_const φp
  have hyexp : ∀ r, r₀ ≤ r → y r ≤ y r₀ * exp (√μ * r₀) * exp (-√μ * r) := fun r hr =>
    le_exp_of_mul_le_deriv_deriv hdy hdv hμ hv0 hacc hyt hvt hr
  set C := y r₀ * exp (√μ * r₀) with hC
  have hC0 : 0 ≤ C := (mul_pos (hy0 _ le_rfl) (exp_pos _)).le
  refine ⟨C * exp √μ, ?_⟩
  filter_upwards [eventually_ge_atTop (r₀ + 1)] with r hr
  have hr' : r₀ ≤ r := by linarith
  refine ⟨(hyexp r hr').trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hC0 (one_le_exp (sqrt_nonneg _))) (exp_pos _).le), ?_⟩
  have h1 := neg_deriv_le_of_deriv_deriv_nonneg hdy hdv hy0
    (fun s hs => (mul_nonneg hμ.le (hy0 s hs).le).trans (hacc s hs)) hr
  have e : C * exp (-√μ * (r - 1)) = C * exp √μ * exp (-√μ * r) := by
    rw [mul_assoc C, ← exp_add]
    congr 2
    ring
  rw [abs_of_nonpos (hv0 r hr'), ← e]
  exact h1.trans (hyexp (r - 1) (by linarith))

/-- The kinetic and the potential term of such a motion have finite integrals. -/
private theorem integrable_terms {d : ℕ} {G W f : ℝ → ℝ} {φp a κ C M : ℝ} (hG : Continuous G)
    (hGM : ∀ u, |G u| ≤ M) (hW : ∀ u, HasDerivAt W (G u) u) (hWp : W φp = 0)
    (hf : IsRadialOrbit d G a f) (hlt : ∀ r, φp < f r) (hκ : 0 < κ)
    (hb : ∀ᶠ r in atTop, f r - φp ≤ C * exp (-κ * r) ∧
      |r * radialMean d G f r| ≤ C * exp (-κ * r)) :
    IntegrableOn (fun r => r ^ (d - 1) * (r * radialMean d G f r) ^ 2) (Ioi 0) ∧
      IntegrableOn (fun r => r ^ (d - 1) * W (f r)) (Ioi 0) := by
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun u => (hW u).continuousAt
  constructor
  · refine integrableOn_pow_mul_of_abs_le_exp
      (F := fun r => (r * radialMean d G f r) ^ 2) (D := C ^ 2)
      ((continuous_id.mul (continuous_radialMean hG hf.continuous)).pow 2) hκ ?_ _
    filter_upwards [hb, eventually_ge_atTop 0] with r h h0
    have h1 : exp (-κ * r) ≤ 1 := exp_le_one_iff.2 (by
      rw [neg_mul]
      exact neg_nonpos.2 (mul_nonneg hκ.le h0))
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) h.2 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_of_le_one_right (exp_pos _).le h1) (sq_nonneg _)
  · refine integrableOn_pow_mul_of_abs_le_exp (F := fun r => W (f r)) (D := M * C)
      (hWc.comp hf.continuous) hκ ?_ _
    filter_upwards [hb] with r h
    have h1 : |W (f r)| ≤ M * (f r - φp) := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := M)
        (fun u _ => (hW u).hasDerivWithinAt) (fun u _ => hGM u) convex_univ (mem_univ φp)
        (mem_univ (f r))
      rwa [hWp, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg (sub_pos.2 (hlt r)).le] at h
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h.1 ((abs_nonneg _).trans (hGM 0))

/-! ### The theorem -/

/-- **The bounce exists**, in every dimension `d ≥ 2`, with finite action. It decreases from a
value below the true vacuum `φm` to the false vacuum `φp`. -/
theorem exists_isFiniteActionBounce {d : ℕ} (hd : 2 ≤ d) {U : ℝ → ℝ} {φp φ1 φm : ℝ}
    (hU : ContDiff ℝ 2 U) (h0 : U φp = 0) (h1 : deriv U φp = 0) (h2 : 0 < deriv (deriv U) φp)
    (h12 : φp < φ1) (h13 : φ1 < φm) (hpos : ∀ u ∈ Ioo φp φ1, 0 < U u) (hU1 : U φ1 = 0)
    (hneg : ∀ u ∈ Ico φ1 φm, deriv U u < 0) (hm : deriv U φm = 0) :
    ∃ φ, IsFiniteActionBounce d U φp φ ∧ (∀ r, φ r ∈ Ioo φp φm) ∧ ∀ r, 0 < r → deriv φ r < 0 := by
  have hd1 : 1 ≤ d := one_le_two.trans hd
  have hdU : ContDiff ℝ 1 (deriv U) := hU.deriv'
  obtain ⟨G, W, K, M, hG, hGM, hW, hGU, hWU⟩ := exists_bounded_force (φm := φm) hU h0
    (h12.trans h13).le
  have hGc := hG.continuous
  have hmemp : φp ∈ Icc (φp - 1) φm := ⟨by linarith, (h12.trans h13).le⟩
  have hGp : G φp = 0 := (hGU _ hmemp).trans h1
  have hGm : G φm = 0 := (hGU _ (right_mem_Icc.2 (by linarith))).trans hm
  have hGneg : ∀ u ∈ Ico φ1 φm, G u < 0 := fun u hu => by
    rw [hGU u ⟨by linarith [hu.1], hu.2.le⟩]
    exact hneg u hu
  have hWp : W φp = 0 := (hWU _ hmemp).trans h0
  have hW1 : W φ1 = 0 := (hWU _ ⟨by linarith, h13.le⟩).trans hU1
  obtain ⟨a, haI, f, hf, hall, hL, hvt⟩ := exists_isRadialOrbit_tendsto hd hG hGM hW h12 h13 hWp
    hW1 (fun u hu => by
      rw [hWU u ⟨by linarith [hu.1], by linarith [hu.2]⟩]
      exact hpos u hu) hGneg hGp hGm
  -- the field is even in `r`, so it lies between the vacua everywhere
  have hrange : ∀ r, f r ∈ Ioo φp φm := by
    have h : ∀ r, 0 ≤ r → f r ∈ Ioo φp φm := fun r hr =>
      ⟨(hall r hr).2.1, (hall r hr).2.2.trans_lt haI.2⟩
    intro r
    rcases le_total 0 r with hr | hr
    · exact h r hr
    · rw [← hf.apply_neg hG hGM]
      exact h _ (neg_nonneg.2 hr)
  have hrI : ∀ r, f r ∈ Icc (φp - 1) φm := fun r =>
    ⟨by linarith [(hrange r).1], (hrange r).2.le⟩
  have hd1f := hf.deriv_eq hGc
  have hb : IsBounce d U φp f := by
    refine ⟨hU.differentiable two_ne_zero, h0, hf.contDiff_two hGc hd1, fun r hr => ?_,
      by simp [hd1f], hL, 0, le_rfl, ?_⟩
    · rw [hf.deriv_deriv_eq hGc hd1, hd1f]
      dsimp only
      rw [← hGU _ (hrI r), ← mul_assoc, div_mul_cancel₀ _ hr.ne']
      ring
    · rw [hf.apply_zero]
      linarith [haI.1]
  -- the field and its derivative decay exponentially
  have hforce : ∀ᶠ u in 𝓝[>] φp, deriv (deriv U) φp / 2 * (u - φp) ≤ G u := by
    have h := eventually_mul_sub_le ((hdU.differentiable one_ne_zero) φp).hasDerivAt h1
      (half_lt_self h2)
    filter_upwards [h, Ioo_mem_nhdsGT (h12.trans h13)] with u hu hu'
    rwa [hGU u ⟨by linarith [hu'.1], hu'.2.le⟩]
  obtain ⟨C, hbounds⟩ := exists_exp_bounds hd1 hGc hf (half_pos h2) hforce
    (fun r => (hrange r).1) (fun r hr => (hall r hr).1.le) hL hvt
  obtain ⟨hkin, hpot⟩ := integrable_terms hGc hGM hW hWp hf (fun r => (hrange r).1)
    (sqrt_pos.2 (half_pos h2)) hbounds
  have hUW : (fun r => r ^ (d - 1) * U (f r)) = fun r => r ^ (d - 1) * W (f r) :=
    funext fun r => by rw [hWU _ (hrI r)]
  refine ⟨f, ⟨hb, by rwa [hd1f], by rwa [hUW]⟩, hrange, fun r hr => ?_⟩
  rw [hd1f]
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
