module

public import PhysicsMath.Mathematics.CoshGauss
public import PhysicsMath.Mathematics.GaussEquationEndpoint
public import PhysicsMath.Relativity.BlackHoles.Ringdown.QuasinormalModes

/-!
# The characteristic oscillations of the barrier `V₀/cosh²(αx)`

Ferrari and Mashhoon replace the potential of a black hole by `V = V₀/cosh²(αx)`, for which all
characteristic frequencies can be found. Write `V₀ = -α² s(s+1)`, with `s` in `ℂ`. If `s` is not an
integer, they are exactly `ω = -iα(n - s)` and `ω = -iα(n + s + 1)`, `n ∈ ℕ`. For a barrier with
`V₀ > α²/4`, `s = -1/2 + i √(V₀/α² - 1/4)` and `ω_n = ±√(V₀ - α²/4) - iα(n + 1/2)`; for
`0 < V₀ ≤ α²/4` the oscillations are purely damped. The modes are `cosh^{iω/α}(αx)` times a
polynomial of degree `n` in `tanh(αx)`.

The same formula holds for a well, `V₀ < 0`, where `s > 0`: the frequencies `iα(s - n)` with
`n < s` lie on the positive imaginary axis, and `cosh^{-(s-n)}` times a polynomial is a bound state
with the energy `ω² = -α²(s - n)²`. This is the connection between the characteristic oscillations
of the barrier and the bound states of the well.

The proof reduces the equation to Gauss's equation in `u = (1 + tanh αx)/2`. That there are no
other frequencies follows because the solution that is regular at `u = 0` is not regular at `u = 1`
unless it is a polynomial.

## Physical assumptions
Inputs: the potential `V₀/cosh²(αx)` as a model of the potential of a black hole; it is not derived.

## Main definitions
- `poschlTellerPotential α V₀`

## Main results
- `isQuasinormalMode_poschlTellerMode`, `isQuasinormalFrequency_poschlTeller_iff`
- `isQuasinormalFrequency_barrier_iff`, `isQuasinormalFrequency_barrier_iff_of_le`
- `qualityFactor_barrier`

## Not covered
Integer `s` (the potential is `0` or lets waves pass without reflection, and the definition of a
characteristic frequency is then not exact). The completeness of the modes: a solution of the wave
equation need not be a sum of them.

## References
- V. Ferrari, B. Mashhoon, *New approach to the quasinormal modes of a black hole*,
  Phys. Rev. D 30, 295 (1984)
-/

@[expose] public section

open Filter Set Complex PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Relativity.BlackHoles

variable {α V₀ v : ℝ} {s ω : ℂ}

/-- The potential `V₀/cosh²(αx)` of Pöschl and Teller. -/
noncomputable def poschlTellerPotential (α V₀ x : ℝ) : ℝ := V₀ / Real.cosh (α * x) ^ 2

theorem continuous_poschlTellerPotential (α V₀ : ℝ) :
    Continuous (poschlTellerPotential α V₀) :=
  continuous_const.div ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2)
    fun _ => pow_ne_zero 2 (Real.cosh_pos _).ne'

private theorem poschlTellerPotential_one (v : ℝ) :
    poschlTellerPotential 1 v = fun x => v / Real.cosh x ^ 2 :=
  funext fun x => by rw [poschlTellerPotential, one_mul]

/-! ### There are no other frequencies -/

private theorem exists_eq_neg_of_mode (hs : s * (s + 1) = -v) (hs0 : ∀ m : ℤ, s ≠ m)
    {χ χ' : ℝ → ℂ} (h : IsQuasinormalMode (poschlTellerPotential 1 v) 1 ω χ χ') :
    ∃ n : ℕ, -(I * ω) - s = -n ∨ -(I * ω) + s + 1 = -n := by
  set a := -(I * ω) - s with ha
  set b := -(I * ω) + s + 1 with hb
  set c := 1 - I * ω with hc
  obtain ⟨gr, hgr, -, her⟩ := h.right
  obtain ⟨gl, hgl, hgl0, hel⟩ := h.left
  set G : ℝ → ℂ := fun u => exp (I * ω * Real.log (2 * (1 - u))) * gl (u / (1 - u)) with hG
  set H : ℝ → ℂ := fun u => exp (I * ω * Real.log (2 * (1 - u))) * gr (u / (1 - u)) with hH
  have hGa : AnalyticAt ℝ G 0 := analyticAt_transform hgl ω
  have hHa : AnalyticAt ℝ H 0 := analyticAt_transform hgr ω
  have hG0 : G 0 ≠ 0 := by
    simp only [hG, zero_div]
    exact mul_ne_zero (exp_ne_zero _) hgl0
  -- the expansions, written with `u`
  have left : ∀ᶠ x in atBot, χ x = coshPhase ω x * G (tanhCoordinate x) := by
    filter_upwards [tendsto_neg_atBot_atTop.eventually hel] with x hx
    rw [neg_neg] at hx
    rw [hx, hG, coshPhase_mul_transform]
    congr 1
    · congr 1
      push_cast
      ring
    · congr 2
      ring
  have right : ∀ᶠ x in atTop, χ x = coshPhase ω x * H (1 - tanhCoordinate x) := by
    filter_upwards [her] with x hx
    have := coshPhase_mul_transform ω gr (-x)
    rw [coshPhase_neg, tanhCoordinate_neg] at this
    rw [hx, hH, this]
    congr 1
    · congr 1
      push_cast
      ring
    · congr 2
      ring
  -- `G` solves Gauss's equation near `0`
  have hode : ∀ᶠ u : ℝ in 𝓝[>] 0, (u * (1 - u) : ℂ) * deriv (deriv G) u
      + (c - (a + b + 1) * u) * deriv G u - a * b * G u = 0 := by
    obtain ⟨X, hX⟩ := eventually_atBot.1 left
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, nhdsWithin_le_nhds hGa.eventually_analyticAt,
      Ioo_mem_nhdsGT (tanhCoordinate_mem X).1] with u hu hua huX
    have eu := tanhCoordinate_half_log hu
    have hux : Real.log (u / (1 - u)) / 2 < X :=
      strictMono_tanhCoordinate.lt_iff_lt.1 (by rw [eu]; exact huX.2)
    rw [poschlTellerPotential_one] at h
    have E := gauss_equation_of_isLineMode hs h.toIsLineMode (G := G)
      (x := Real.log (u / (1 - u)) / 2) (by rwa [eu])
      (by filter_upwards [eventually_lt_nhds hux] with y hy using hX y hy.le)
    rwa [eu] at E
  -- `c` is not in `-ℕ`
  have hcn : ∀ k : ℕ, c + k ≠ 0 := by
    intro m hm
    have hI : I * ω = 1 + m := by linear_combination -hm - hc
    refine hG0 (eq_zero_of_gauss_equation_of_neg_nat hGa hode hm
      (fun j _ e => hs0 ((j : ℤ) - m - 1) ?_) fun j _ e => hs0 ((m : ℤ) - j) ?_)
    · push_cast
      linear_combination -e + ha - hI
    · push_cast
      linear_combination e - hb + hI
  by_contra hne
  push Not at hne
  have an : ∀ k : ℕ, a + k ≠ 0 := fun k e => (hne k).1 (eq_neg_of_add_eq_zero_left e)
  have bn : ∀ k : ℕ, b + k ≠ 0 := fun k e => (hne k).2 (eq_neg_of_add_eq_zero_left e)
  -- so `G` is the series, and the solution is `cosh^{iω} G(0) F(u)` everywhere
  set S := gaussSeries a b c with hS
  have hGS := eventuallyEq_gaussSeries_of_equation hcn hGa hode
  have hSa : ∀ u ∈ Ioo (0 : ℝ) 1, AnalyticAt ℝ (fun u => G 0 * S u) u := by
    intro u hu
    exact analyticAt_const.mul
      (analyticAt_gaussSeries _ _ _ (abs_lt.2 ⟨neg_one_lt_zero.trans hu.1, hu.2⟩))
  have hSeq : ∀ u ∈ Ioo (0 : ℝ) 1, (u * (1 - u) : ℂ) * deriv (deriv fun u => G 0 * S u) u
      + (c - (a + b + 1) * u) * deriv (fun u => G 0 * S u) u - a * b * (G 0 * S u) = 0 := by
    intro u hu
    have e := gaussSeries_equation (a := a) (b := b) hcn
      (abs_lt.2 ⟨neg_one_lt_zero.trans hu.1, hu.2⟩)
    rw [← hS] at e
    have e1 : ∀ f : ℝ → ℂ, deriv (fun u => G 0 * f u) = fun u => G 0 * deriv f u :=
      fun f => funext fun u => deriv_const_mul_field _
    rw [e1, e1]
    linear_combination (G 0) * e
  obtain ⟨η', hη⟩ := isLineMode_series (ω := ω) hs hSa hSeq
  rw [← poschlTellerPotential_one] at hη
  have match0 : ∀ᶠ x in atBot, χ x = coshPhase ω x * (G 0 * S (tanhCoordinate x)) := by
    filter_upwards [left,
      (tendsto_tanhCoordinate_atBot.mono_right nhdsWithin_le_nhds).eventually hGS]
      with x h1 h2
    rw [h1, h2]
  obtain ⟨X, hX⟩ := eventually_atBot.1 match0
  have eq0 : χ =ᶠ[𝓝 (X - 1)] fun x => coshPhase ω x * (G 0 * S (tanhCoordinate x)) := by
    filter_upwards [eventually_lt_nhds (sub_one_lt X)] with x hx using hX x hx.le
  have same := (h.toIsLineMode.ext_of_eq hη (continuous_poschlTellerPotential 1 v)
    (x₀ := X - 1) eq0.self_of_nhds
    ((h.hasDerivAt _).unique ((hη.hasDerivAt _).congr_of_eventuallyEq eq0))).1
  -- near `u = 1` the series is then `H(1-u)/G(0)`, which is impossible
  refine not_eventuallyEq_gaussSeries_comp_one_sub an bn hcn
    (H := fun u => (G 0)⁻¹ * H u) (analyticAt_const.mul hHa) ?_
  obtain ⟨Y, hY⟩ := eventually_atTop.1 right
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, Ioo_mem_nhdsLT (tanhCoordinate_mem Y).2]
    with u hu huY
  have eu := tanhCoordinate_half_log hu
  have hux : Y ≤ Real.log (u / (1 - u)) / 2 :=
    (strictMono_tanhCoordinate.lt_iff_lt.1 (by rw [eu]; exact huY.1)).le
  have e := (congrFun same (Real.log (u / (1 - u)) / 2)).symm.trans (hY _ hux)
  rw [eu] at e
  rw [← hS, eq_inv_mul_iff_mul_eq₀ hG0]
  exact mul_left_cancel₀ (exp_ne_zero _) e

/-! ### The modes -/

/-- The mode `cosh^{iω/α}(αx) F(u)`, `u = (1 + tanh αx)/2`, where `F` is the hypergeometric series
with `a = -iω/α - s`, `b = -iω/α + s + 1`, `c = 1 - iω/α`. -/
noncomputable def poschlTellerMode (α : ℝ) (s ω : ℂ) (x : ℝ) : ℂ :=
  exp (I * (ω / α) * Real.log (Real.cosh (α * x)))
    * gaussSeries (-(I * (ω / α)) - s) (-(I * (ω / α)) + s + 1) (1 - I * (ω / α))
      ((1 + Real.tanh (α * x)) / 2)

private theorem isQuasinormalMode_one (hs : s * (s + 1) = -v) (hs0 : ∀ m : ℤ, s ≠ m) {n : ℕ}
    (hn : -(I * ω) - s = -n ∨ -(I * ω) + s + 1 = -n) :
    ∃ χ', IsQuasinormalMode (poschlTellerPotential 1 v) 1 ω
      (fun x => coshPhase ω x * gaussSeries (-(I * ω) - s) (-(I * ω) + s + 1) (1 - I * ω)
        (tanhCoordinate x)) χ' := by
  set a := -(I * ω) - s with ha
  set b := -(I * ω) + s + 1 with hb
  set c := 1 - I * ω with hc
  have hcn : ∀ k : ℕ, c + k ≠ 0 := by
    intro k hk
    have hI : I * ω = 1 + k := by linear_combination -hk - hc
    rcases hn with h | h
    · exact hs0 ((n : ℤ) - k - 1) (by
        push_cast
        linear_combination -h + ha - hI)
    · exact hs0 ((k : ℤ) - n) (by
        push_cast
        linear_combination h - hb + hI)
  have han := analyticAt_gaussSeries_of_eq_neg_nat (c := c) hn
  have hS1 := gaussSeries_one_ne_zero hcn (by rw [ha, hb, hc]; ring) han
  set S := gaussSeries a b c with hS
  obtain ⟨χ', hχ⟩ := isLineMode_series (ω := ω) hs (F := S) (fun u _ => han u) fun u hu =>
    gaussSeries_equation hcn (abs_lt.2 ⟨neg_one_lt_zero.trans hu.1, hu.2⟩)
  rw [← poschlTellerPotential_one] at hχ
  have hfac : AnalyticAt ℝ (fun w : ℝ => exp (I * ω * Real.log ((1 + w) / 2))) 0 := by
    have h1 : AnalyticAt ℝ (fun w : ℝ => Real.log ((1 + w) / 2)) 0 :=
      (analyticAt_log (by norm_num)).comp (f := fun w : ℝ => (1 + w) / 2)
        ((analyticAt_const.add analyticAt_id).div_const)
    have h2 : AnalyticAt ℝ (fun w : ℝ => (Real.log ((1 + w) / 2) : ℂ)) 0 :=
      (ofRealCLM.analyticAt _).comp h1
    exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp (analyticAt_const.mul h2)
  have hz : ∀ x : ℝ, -(2 * 1 * x) = -(2 * x) := fun x => by rw [mul_one]
  have hi : AnalyticAt ℝ (fun w : ℝ => (1 + w)⁻¹) 0 :=
    (analyticAt_const.add analyticAt_id).fun_inv (by norm_num)
  refine ⟨χ', ⟨hχ, ?_, ?_⟩⟩
  · refine ⟨fun w => exp (I * ω * Real.log ((1 + w) / 2)) * S (1 + w)⁻¹,
      hfac.mul ((han _).comp hi), ?_, Eventually.of_forall fun x => ?_⟩
    · simpa using hS1
    · dsimp only
      rw [hz, ← tanhCoordinate_eq_inv, exp_mul_transform]
  · refine ⟨fun w => exp (I * ω * Real.log ((1 + w) / 2)) * S (w / (1 + w)),
      hfac.mul ((han _).comp (f := fun w : ℝ => w / (1 + w))
        (analyticAt_id.div (analyticAt_const.add analyticAt_id) (by norm_num))), ?_,
      Eventually.of_forall fun x => ?_⟩
    · simp [hS, gaussSeries_zero]
    · have e := exp_mul_transform ω (fun u => S (1 - u)) x
      rw [← tanhCoordinate_neg] at e
      dsimp only
      rw [hz, ← tanhCoordinate_neg_eq, e, coshPhase_neg]

/-- **The modes of Ferrari and Mashhoon** are characteristic oscillations: for `a = -n` or
`b = -n`, that is `ω = -iα(n - s)` or `ω = -iα(n+s+1)`, `poschlTellerMode` leaves at both ends. -/
theorem isQuasinormalMode_poschlTellerMode (hα : 0 < α) (hs : α ^ 2 * (s * (s + 1)) = -V₀)
    (hs0 : ∀ m : ℤ, s ≠ m) {n : ℕ}
    (hn : ω = -(I * α) * (n - s) ∨ ω = -(I * α) * (n + s + 1)) :
    ∃ χ', IsQuasinormalMode (poschlTellerPotential α V₀) α ω (poschlTellerMode α s ω) χ' := by
  have hαc : (α : ℂ) ≠ 0 := ofReal_ne_zero.2 hα.ne'
  have hv : s * (s + 1) = -((V₀ / α ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
    linear_combination hs
  have hn' : -(I * (ω / α)) - s = -n ∨ -(I * (ω / α)) + s + 1 = -n := by
    rcases hn with h | h
    · left
      rw [h]
      field_simp
      linear_combination ((n : ℂ) - s) * I_sq
    · right
      rw [h]
      field_simp
      linear_combination ((n : ℂ) + s + 1) * I_sq
  obtain ⟨χ', h⟩ := isQuasinormalMode_one (ω := ω / α) hv hs0 hn'
  have h' := h.rescale (inv_pos.2 hα)
  have e1 : (fun x => poschlTellerPotential 1 (V₀ / α ^ 2) (x / α⁻¹) / α⁻¹ ^ 2)
      = poschlTellerPotential α V₀ := funext fun x => by
    rw [poschlTellerPotential, poschlTellerPotential, one_mul, div_inv_eq_mul, mul_comm x]
    have := hα.ne'
    have := (Real.cosh_pos (α * x)).ne'
    field_simp
  have e2 : ω / α / ((α⁻¹ : ℝ) : ℂ) = ω := by
    rw [ofReal_inv, div_inv_eq_mul, div_mul_cancel₀ _ hαc]
  have e3 : (1 : ℝ) / α⁻¹ = α := by rw [one_div, inv_inv]
  rw [e1, e2, e3] at h'
  have e4 : (fun x => coshPhase (ω / α) (x / α⁻¹) * gaussSeries (-(I * (ω / α)) - s)
        (-(I * (ω / α)) + s + 1) (1 - I * (ω / α)) (tanhCoordinate (x / α⁻¹)))
      = poschlTellerMode α s ω := funext fun x => by
    rw [div_inv_eq_mul, mul_comm x]
    rfl
  rw [e4] at h'
  exact ⟨_, h'⟩

/-- **All characteristic frequencies** of `V₀/cosh²(αx)`, `V₀ = -α² s(s+1)` with `s` not an
integer: `-iα(n - s)` and `-iα(n+s+1)`. -/
theorem isQuasinormalFrequency_poschlTeller_iff (hα : 0 < α) (hs : α ^ 2 * (s * (s + 1)) = -V₀)
    (hs0 : ∀ m : ℤ, s ≠ m) :
    IsQuasinormalFrequency (poschlTellerPotential α V₀) α ω
      ↔ ∃ n : ℕ, ω = -(I * α) * (n - s) ∨ ω = -(I * α) * (n + s + 1) := by
  constructor
  swap
  · rintro ⟨n, hn⟩
    obtain ⟨χ', h⟩ := isQuasinormalMode_poschlTellerMode hα hs hs0 hn
    exact ⟨_, _, h⟩
  rintro ⟨χ, χ', h⟩
  have hαc : (α : ℂ) ≠ 0 := ofReal_ne_zero.2 hα.ne'
  have hv : s * (s + 1) = -((V₀ / α ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
    linear_combination hs
  have h' := h.rescale hα
  have e1 : (fun x => poschlTellerPotential α V₀ (x / α) / α ^ 2)
      = poschlTellerPotential 1 (V₀ / α ^ 2) := funext fun x => by
    rw [poschlTellerPotential, poschlTellerPotential, one_mul, mul_div_cancel₀ _ hα.ne']
    ring
  rw [e1, div_self hα.ne'] at h'
  obtain ⟨n, hn⟩ := exists_eq_neg_of_mode hv hs0 h'
  refine ⟨n, hn.imp (fun e => ?_) fun e => ?_⟩
  · field_simp at e
    linear_combination I * e + ω * I_sq
  · field_simp at e
    linear_combination I * e + ω * I_sq

/-- For a barrier `s` is not an integer. -/
theorem ne_intCast_of_barrier (hV : 0 < V₀) (hs : α ^ 2 * (s * (s + 1)) = -V₀) (m : ℤ) :
    s ≠ m := by
  rintro rfl
  have h : α ^ 2 * ((m : ℝ) * (m + 1)) = -V₀ := by exact_mod_cast hs
  have hm : (0 : ℤ) ≤ m * (m + 1) := by
    rcases le_or_gt 0 m with h | h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  have := mul_nonneg (sq_nonneg α) (show (0 : ℝ) ≤ (m : ℝ) * (m + 1) by exact_mod_cast hm)
  linarith

/-- **The frequencies of a high barrier**, `V₀ > α²/4`:
`ω = ±√(V₀ - α²/4) - iα(n + 1/2)`. -/
theorem isQuasinormalFrequency_barrier_iff (hα : 0 < α) (hV : α ^ 2 / 4 < V₀) :
    IsQuasinormalFrequency (poschlTellerPotential α V₀) α ω
      ↔ ∃ n : ℕ, ω = √(V₀ - α ^ 2 / 4) - I * α * (n + 1 / 2)
        ∨ ω = -√(V₀ - α ^ 2 / 4) - I * α * (n + 1 / 2) := by
  set Ω := √(V₀ - α ^ 2 / 4) with hΩ
  set s : ℂ := -1 / 2 + I * (Ω / α : ℝ) with hsdef
  have hαc : (α : ℂ) ≠ 0 := ofReal_ne_zero.2 hα.ne'
  have hΩ2 : (Ω : ℂ) ^ 2 = V₀ - α ^ 2 / 4 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) (Real.sq_sqrt (sub_pos.2 hV).le)
    push_cast at this
    exact this
  have hs : α ^ 2 * (s * (s + 1)) = -V₀ := by
    rw [hsdef]
    push_cast
    field_simp
    linear_combination (4 * (Ω : ℂ) ^ 2) * I_sq - 4 * hΩ2
  have hV0 : 0 < V₀ := lt_trans (by positivity) hV
  rw [isQuasinormalFrequency_poschlTeller_iff hα hs (ne_intCast_of_barrier hV0 hs)]
  refine exists_congr fun n => ?_
  have e1 : -(I * α) * (n - s) = -Ω - I * α * (n + 1 / 2) := by
    rw [hsdef]
    push_cast
    field_simp
    linear_combination (2 * (Ω : ℂ)) * I_sq
  have e2 : -(I * α) * (n + s + 1) = Ω - I * α * (n + 1 / 2) := by
    rw [hsdef]
    push_cast
    field_simp
    linear_combination (-(2 * (Ω : ℂ))) * I_sq
  rw [e1, e2, or_comm]

/-- **A low barrier**, `0 < V₀ ≤ α²/4`, is overdamped: with `δ = √(1/4 - V₀/α²)` the frequencies
are `-iα(n + 1/2 ∓ δ)`. -/
theorem isQuasinormalFrequency_barrier_iff_of_le (hα : 0 < α) (hV0 : 0 < V₀)
    (hV : V₀ ≤ α ^ 2 / 4) :
    IsQuasinormalFrequency (poschlTellerPotential α V₀) α ω
      ↔ ∃ n : ℕ, ω = -(I * α) * (n + 1 / 2 - √(1 / 4 - V₀ / α ^ 2))
        ∨ ω = -(I * α) * (n + 1 / 2 + √(1 / 4 - V₀ / α ^ 2)) := by
  set δ := √(1 / 4 - V₀ / α ^ 2) with hδ
  set s : ℂ := -1 / 2 + δ with hsdef
  have hαc : (α : ℂ) ≠ 0 := ofReal_ne_zero.2 hα.ne'
  have h0 : 0 ≤ 1 / 4 - V₀ / α ^ 2 := by
    rw [sub_nonneg, div_le_iff₀ (pow_pos hα 2)]
    linear_combination hV
  have hδ2 : (δ : ℂ) ^ 2 = 1 / 4 - V₀ / α ^ 2 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) (Real.sq_sqrt h0)
    push_cast at this
    exact this
  have hs : α ^ 2 * (s * (s + 1)) = -V₀ := by
    rw [hsdef]
    have : (α : ℂ) ^ 2 * δ ^ 2 = α ^ 2 / 4 - V₀ := by
      rw [hδ2]
      field_simp
    linear_combination this
  rw [isQuasinormalFrequency_poschlTeller_iff hα hs (ne_intCast_of_barrier hV0 hs)]
  refine exists_congr fun n => ?_
  have e1 : (n : ℂ) - s = n + 1 / 2 - δ := by
    rw [hsdef]
    ring
  have e2 : (n : ℂ) + s + 1 = n + 1 / 2 + δ := by
    rw [hsdef]
    ring
  rw [e1, e2]

/-- The quality factor of the slowest oscillations of a high barrier is `√(V₀/α² - 1/4)`. -/
theorem qualityFactor_barrier (α V₀ : ℝ) :
    qualityFactor (√(V₀ - α ^ 2 / 4) - I * α * (1 / 2)) = √(V₀ / α ^ 2 - 1 / 4) := by
  have h1 : (√(V₀ - α ^ 2 / 4) - I * α * (1 / 2) : ℂ).re = √(V₀ - α ^ 2 / 4) := by
    simp [mul_re]
  have h2 : (√(V₀ - α ^ 2 / 4) - I * α * (1 / 2) : ℂ).im = -(α / 2) := by
    simp [mul_im, div_eq_mul_inv]
  have e : √(V₀ / α ^ 2 - 1 / 4) = √(V₀ - α ^ 2 / 4) / |α| := by
    rcases eq_or_ne α 0 with rfl | hα
    · norm_num [Real.sqrt_eq_zero_of_nonpos]
    have e : V₀ / α ^ 2 - 1 / 4 = (V₀ - α ^ 2 / 4) / α ^ 2 := by field_simp
    rw [e, Real.sqrt_div' _ (sq_nonneg α), Real.sqrt_sq_eq_abs]
  rw [qualityFactor, h1, h2, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), abs_div, abs_two,
    mul_div_cancel₀ _ two_ne_zero, e]

end PhysicsMath.Relativity.BlackHoles
