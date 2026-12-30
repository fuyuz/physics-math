module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import PhysicsMath.Mathematics.LinearRiccati
public import PhysicsMath.Relativity.Cosmology.HubbleRate

/-!
# The amount of relic particles

Particles that are destroyed and made in pairs obey `ṅ + 3 H n = -σ (n² - n_eq²)`, `σ = ⟨σv⟩`. With
`H = H_m/x²` (radiation, `T ∝ 1/a`, `x = m/T = a/a_m`), the number `Y = n a³` in a comoving volume
obeys `Y' = -(λ/x²)(Y² - Y_eq²)` with `Y_eq = A x^{3/2} e^{-x}` and `λ = σ/(a_m³ H_m)`. For
`x₀ ≥ 3/2` and `Y(x₀) ≥ Y_eq(x₀)` there is exactly one solution on `[x₀, ∞)`, it stays above
equilibrium and decreases to a limit `Y_∞ > 0`. With `x_f` from `λ Y_eq(x_f) = x_f`,
**`x_f/(2λ) ≤ Y_∞ ≤ 2 x_f/λ`**: the weaker the interaction, the more is left (Lee and Weinberg).
`RelicLimit.lean` gives `λ Y_∞/log λ → 1`. Without expansion `Y` goes to equilibrium.

## Physical assumptions
- None beyond the equation of the number of particles.

## Inputs
The rate equation with constant `σ`, `H ∝ T²`, `T ∝ 1/a`, and `Y_eq = A x^{3/2} e^{-x}` of slow
particles.

## Main definitions
- `equilibriumAbundance`, `IsRelicSolution`

## Main results
- `hasDerivAt_comovingNumber`: the equation for `Y` from that for `n`
- `exists_isRelicSolution`, `IsRelicSolution.eqOn`
- `IsRelicSolution.equilibriumAbundance_le`, `IsRelicSolution.antitoneOn`
- `IsRelicSolution.exists_tendsto`: the limit and its bounds
- `relic_bounds`
- `tendsto_of_no_expansion`

## References
- B. W. Lee, S. Weinberg, *Cosmological Lower Bound on Heavy-Neutrino Masses*, Phys. Rev. Lett. 39,
  165 (1977)
- G. Steigman, D. N. Schramm, J. E. Gunn, *Cosmological limits to the number of massive leptons*,
  Phys. Lett. B 66, 202 (1977)
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Relativity.Cosmology

variable {lam A x₀ x₁ x L : ℝ} {Y Y₁ Y₂ : ℝ → ℝ}

/-- The number `A x^{3/2} e^{-x}` of slow particles in a comoving volume in equilibrium,
`x = m/T`. -/
noncomputable def equilibriumAbundance (A x : ℝ) : ℝ := A * x ^ (3 / 2 : ℝ) * exp (-x)

/-- `Y` solves `Y' = -(λ/x²)(Y² - Y_eq²)` on `[x₀, ∞)`. -/
def IsRelicSolution (lam A x₀ : ℝ) (Y : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ici x₀, HasDerivAt Y (-(lam / x ^ 2) * (Y x ^ 2 - equilibriumAbundance A x ^ 2)) x

/-- **The equation for the number in a comoving volume** follows from
`ṅ + 3 H n = -σ (n² - n_eq²)`: with `a = x a_m`, `H = H_m/x²` and
`n_eq = Y_eq(x)/a³`, `d(n a³)/dt = -(λ/x²)((n a³)² - Y_eq²) dx/dt`, `λ = σ/(a_m³ H_m)`. -/
theorem hasDerivAt_comovingNumber {a : ScaleFactor} {n neq : ℝ → ℝ} {t σ am Hm : ℝ}
    (ht : t ∈ a.times) (ham : 0 < am) (hHm : Hm ≠ 0)
    (hH : hubbleRate a t = Hm / (a.toFun t / am) ^ 2)
    (heq : neq t = equilibriumAbundance A (a.toFun t / am) / a.toFun t ^ 3)
    (hn : HasDerivAt n (-(3 * hubbleRate a t * n t) - σ * (n t ^ 2 - neq t ^ 2)) t) :
    HasDerivAt (fun s => n s * a.toFun s ^ 3)
      (-((σ / (am ^ 3 * Hm)) / (a.toFun t / am) ^ 2)
        * ((n t * a.toFun t ^ 3) ^ 2 - equilibriumAbundance A (a.toFun t / am) ^ 2)
        * (deriv a.toFun t / am)) t := by
  have ha := a.ne_zero ht
  have hd : deriv a.toFun t = hubbleRate a t * a.toFun t := by
    rw [hubbleRate, div_mul_cancel₀ _ ha]
  refine (hn.fun_mul ((a.hasDerivAt ht).fun_pow 3)).congr_deriv ?_
  rw [hd, heq, hH]
  have := ham.ne'
  push_cast
  field_simp
  ring

theorem IsRelicSolution.continuousOn (h : IsRelicSolution lam A x₀ Y) :
    ContinuousOn Y (Ici x₀) := fun x hx => (h x hx).continuousAt.continuousWithinAt

private theorem continuousOn_weight (hx₀ : 0 < x₀) :
    ContinuousOn (fun x : ℝ => lam / x ^ 2) (Ici x₀) :=
  continuousOn_const.div (continuousOn_id.pow 2) fun _ hx =>
    pow_ne_zero 2 (hx₀.trans_le hx).ne'

private theorem continuous_equilibriumAbundance : Continuous (equilibriumAbundance A) := by
  unfold equilibriumAbundance
  exact (continuous_const.mul (continuous_rpow_const (by norm_num))).mul continuous_neg.rexp

theorem equilibriumAbundance_pos (hA : 0 < A) (hx : 0 < x) : 0 < equilibriumAbundance A x :=
  mul_pos (mul_pos hA (rpow_pos_of_pos hx _)) (exp_pos _)

private theorem hasDerivAt_equilibriumAbundance (hx : 0 < x) :
    HasDerivAt (equilibriumAbundance A)
      (A * x ^ (1 / 2 : ℝ) * exp (-x) * (3 / 2 - x)) x := by
  have h := ((hasDerivAt_rpow_const (p := 3 / 2) (Or.inl hx.ne')).const_mul A).fun_mul
    (hasDerivAt_neg x).exp
  refine h.congr_deriv ?_
  have e : x ^ (3 / 2 : ℝ) = x * x ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hx, rpow_one]
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, e]
  ring

/-- `Y_eq` decreases for `x ≥ 3/2`. -/
theorem antitoneOn_equilibriumAbundance (hA : 0 ≤ A) :
    AntitoneOn (equilibriumAbundance A) (Ici (3 / 2)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    continuous_equilibriumAbundance.continuousOn
    (fun x hx => (hasDerivAt_equilibriumAbundance
      (lt_trans (by norm_num) (interior_Ici.subset hx))).hasDerivWithinAt) fun x hx => ?_
  have h : (3 / 2 : ℝ) < x := interior_Ici.subset hx
  have : 0 < x := lt_trans (by norm_num) h
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg hA (rpow_nonneg this.le _)) (exp_pos _).le) (by linarith)

/-- There is a solution for every initial value `Y(x₀) ≥ 0`, and it stays nonnegative. -/
theorem exists_isRelicSolution (hlam : 0 ≤ lam) (hx₀ : 0 < x₀) {y₀ : ℝ} (hy₀ : 0 ≤ y₀) :
    ∃ Y : ℝ → ℝ, Y x₀ = y₀ ∧ IsRelicSolution lam A x₀ Y := by
  obtain ⟨Y, h0, hY, -⟩ := exists_hasDerivAt_riccati (w := fun x => lam / x ^ 2)
    (q := fun x => equilibriumAbundance A x ^ 2) (continuousOn_weight hx₀)
    (continuous_equilibriumAbundance.pow 2).continuousOn
    (fun _ _ => div_nonneg hlam (sq_nonneg _)) (fun _ _ => sq_nonneg _) hy₀
  exact ⟨Y, h0, fun x hx => (hY x hx).congr_deriv (by ring)⟩

/-- **The solution is unique.** -/
theorem IsRelicSolution.eqOn (hx₀ : 0 < x₀) (h₁ : IsRelicSolution lam A x₀ Y₁)
    (h₂ : IsRelicSolution lam A x₀ Y₂) (h0 : Y₁ x₀ = Y₂ x₀) : EqOn Y₁ Y₂ (Ici x₀) := by
  have key : ∀ Z₁ Z₂ : ℝ → ℝ, IsRelicSolution lam A x₀ Z₁ → IsRelicSolution lam A x₀ Z₂ →
      Z₁ x₀ = Z₂ x₀ → ∀ x ∈ Ici x₀, Z₂ x ≤ Z₁ x := by
    intro Z₁ Z₂ hZ₁ hZ₂ h x hx
    have hc : ContinuousOn (fun x => lam / x ^ 2 * (Z₁ x + Z₂ x)) (Ici x₀) :=
      (continuousOn_weight hx₀).mul (hZ₁.continuousOn.add hZ₂.continuousOn)
    have := nonneg_of_neg_mul_le_deriv (f := fun x => Z₁ x - Z₂ x) hc
      (fun s hs => (hZ₁ s hs).sub (hZ₂ s hs)) (fun s _ => le_of_eq (by ring))
      (by rw [h, sub_self]) hx
    linarith
  exact fun x hx => le_antisymm (key _ _ h₂ h₁ h0.symm x hx) (key _ _ h₁ h₂ h0 x hx)

/-- **The solution stays above equilibrium.** -/
theorem IsRelicSolution.equilibriumAbundance_le (h : IsRelicSolution lam A x₀ Y)
    (hA : 0 ≤ A) (hx₀ : 3 / 2 ≤ x₀) (h0 : equilibriumAbundance A x₀ ≤ Y x₀) (hx : x₀ ≤ x) :
    equilibriumAbundance A x ≤ Y x := by
  have hpos : (0 : ℝ) < x₀ := lt_of_lt_of_le (by norm_num) hx₀
  have hc : ContinuousOn (fun x => lam / x ^ 2 * (Y x + equilibriumAbundance A x)) (Ici x₀) :=
    (continuousOn_weight hpos).mul
      (h.continuousOn.add continuous_equilibriumAbundance.continuousOn)
  have := nonneg_of_neg_mul_le_deriv (f := fun x => Y x - equilibriumAbundance A x) hc
    (fun s hs => (h s hs).sub (hasDerivAt_equilibriumAbundance (hpos.trans_le hs)))
    (fun s hs => by
      have hs' : (3 / 2 : ℝ) ≤ s := hx₀.trans hs
      have h1 : A * s ^ (1 / 2 : ℝ) * exp (-s) * (3 / 2 - s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hA
          (rpow_nonneg (hpos.trans_le hs).le _)) (exp_pos _).le) (by linarith)
      linear_combination h1) (sub_nonneg.2 h0) hx
  linarith

/-- **The number in a comoving volume only decreases.** -/
theorem IsRelicSolution.antitoneOn (h : IsRelicSolution lam A x₀ Y) (hlam : 0 ≤ lam)
    (hA : 0 ≤ A) (hx₀ : 3 / 2 ≤ x₀) (h0 : equilibriumAbundance A x₀ ≤ Y x₀) :
    AntitoneOn Y (Ici x₀) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    h.continuousOn (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
  have hx' : x₀ ≤ x := interior_subset hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) (hx₀.trans hx')
  have h1 := h.equilibriumAbundance_le hA hx₀ h0 hx'
  have h2 : 0 ≤ equilibriumAbundance A x :=
    mul_nonneg (mul_nonneg hA (rpow_nonneg hxpos.le _)) (exp_pos _).le
  have h3 := sub_nonneg.2 (pow_le_pow_left₀ h2 h1 2)
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 (div_nonneg hlam (sq_nonneg _))) h3

/-- `1/Y + λ/x` does not increase, which bounds a solution from below for all later `x`. -/
private theorem IsRelicSolution.inv_le (h : IsRelicSolution lam A x₀ Y) (hlam : 0 < lam)
    {x₁ c : ℝ} (hx₁ : x₀ ≤ x₁) (hx₁0 : 0 < x₁) (hYpos : ∀ x, x₀ ≤ x → 0 < Y x) (hc0 : 0 < c)
    (hcY : c ≤ Y x₁) : ∀ x, x₁ ≤ x → (1 / c + lam / x₁)⁻¹ ≤ Y x := by
  have hmem : ∀ x ∈ Ici x₁, x ∈ Ici x₀ := fun x hx => hx₁.trans hx
  set B := 1 / c + lam / x₁ with hB
  have hB0 : 0 < B := by positivity
  -- `1/Y + λ/x` does not increase
  have hg : AntitoneOn (fun x => 1 / Y x + lam / x) (Ici x₁) := by
    have hd : ∀ x ∈ Ici x₁, HasDerivAt (fun x => 1 / Y x + lam / x)
        (-(lam / x ^ 2) * equilibriumAbundance A x ^ 2 / Y x ^ 2) x := fun x hx => by
      have hx0 : 0 < x := hx₁0.trans_le hx
      have hYx := (hYpos x (hmem x hx)).ne'
      have h1 := (hasDerivAt_const x (1 : ℝ)).fun_div (h x (hmem x hx)) hYx
      have h2 := (hasDerivAt_const x lam).fun_div (hasDerivAt_id x) hx0.ne'
      refine (h1.fun_add h2).congr_deriv ?_
      simp only [id_eq]
      have := hx0.ne'
      field_simp
      ring
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) fun x _ => ?_
    refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (div_nonneg hlam.le (sq_nonneg _))) (sq_nonneg _)) (sq_nonneg _)
  have hlow : ∀ x, x₁ ≤ x → B⁻¹ ≤ Y x := fun x hx => by
    have h1 : 1 / Y x + lam / x ≤ 1 / Y x₁ + lam / x₁ := hg self_mem_Ici hx hx
    have h2 : 1 / Y x₁ ≤ 1 / c := one_div_le_one_div_of_le hc0 hcY
    have h3 : 0 ≤ lam / x := div_nonneg hlam.le (hx₁0.trans_le hx).le
    have h4 : 1 / Y x ≤ B := by linarith
    have hYx := hYpos x (hmem x hx)
    rw [one_div] at h4
    exact inv_le_of_inv_le₀ hYx h4
  exact hlow

/-- A level `L` that the solution stays above from `x₁` on is at most `x₁/λ + Y_eq(x₁)`. -/
private theorem IsRelicSolution.le_of_forall_le (h : IsRelicSolution lam A x₀ Y) (hlam : 0 < lam)
    (hA : 0 < A) (hx₀ : 3 / 2 ≤ x₀) {x₁ L : ℝ} (hx₁ : x₀ ≤ x₁)
    (hcY : equilibriumAbundance A x₁ ≤ Y x₁) (hle : ∀ x, x₁ ≤ x → L ≤ Y x) :
    L ≤ x₁ / lam + equilibriumAbundance A x₁ := by
  have hx₁0 : 0 < x₁ := lt_of_lt_of_le (by norm_num) (hx₀.trans hx₁)
  set c := equilibriumAbundance A x₁ with hc
  have hc0 : 0 < c := equilibriumAbundance_pos hA hx₁0
  have hmem : ∀ x ∈ Ici x₁, x ∈ Ici x₀ := fun x hx => hx₁.trans hx
  have hinv : Tendsto (fun x : ℝ => lam / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rcases le_or_gt L c with hLc | hLc
  · have := div_nonneg hx₁0.le hlam.le
    linarith
  -- `1/(Y - c) - ∫ λ/x²` does not decrease
  have hcl : ∀ x ∈ Ici x₁, c < Y x := fun x hx => hLc.trans_le (hle x hx)
  have hg : MonotoneOn (fun x => 1 / (Y x - c) + lam / x) (Ici x₁) := by
    have hd : ∀ x ∈ Ici x₁, HasDerivAt (fun x => 1 / (Y x - c) + lam / x)
        (lam / x ^ 2 * ((Y x ^ 2 - equilibriumAbundance A x ^ 2) - (Y x - c) ^ 2)
          / (Y x - c) ^ 2) x := fun x hx => by
      have hx0 : 0 < x := hx₁0.trans_le hx
      have hne : Y x - c ≠ 0 := (sub_pos.2 (hcl x hx)).ne'
      have h1 := (hasDerivAt_const x (1 : ℝ)).fun_div ((h x (hmem x hx)).sub_const c) hne
      have h2 := (hasDerivAt_const x lam).fun_div (hasDerivAt_id x) hx0.ne'
      refine (h1.fun_add h2).congr_deriv ?_
      simp only [id_eq]
      have := hx0.ne'
      field_simp
      ring
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
    have hx' : x₁ ≤ x := interior_subset hx
    have heq : equilibriumAbundance A x ≤ c :=
      antitoneOn_equilibriumAbundance hA.le (hx₀.trans hx₁)
        ((hx₀.trans hx₁).trans hx') hx'
    have heq0 : 0 ≤ equilibriumAbundance A x :=
      (equilibriumAbundance_pos hA (hx₁0.trans_le hx')).le
    have h1 := pow_le_pow_left₀ heq0 heq 2
    refine div_nonneg (mul_nonneg (div_nonneg hlam.le (sq_nonneg _)) ?_) (sq_nonneg _)
    nlinarith [mul_nonneg hc0.le (sub_nonneg.2 (hcl x hx').le)]
  have hlow : ∀ x, x₁ ≤ x → lam / x₁ - lam / x ≤ 1 / (L - c) := fun x hx => by
    have h1 : 1 / (Y x₁ - c) + lam / x₁ ≤ 1 / (Y x - c) + lam / x :=
      hg self_mem_Ici hx hx
    have h2 : 1 / (Y x - c) ≤ 1 / (L - c) :=
      one_div_le_one_div_of_le (sub_pos.2 hLc) (by linarith [hle x hx])
    have h3 : 0 ≤ 1 / (Y x₁ - c) := one_div_nonneg.2 (sub_nonneg.2 hcY)
    linarith
  have h1 : lam / x₁ ≤ 1 / (L - c) := by
    have h2 := le_of_tendsto (hinv.const_sub (lam / x₁)) (eventually_atTop.2 ⟨x₁, hlow⟩)
    rwa [sub_zero] at h2
  have h3 := one_div_le_one_div_of_le (div_pos hlam hx₁0) h1
  rw [one_div_one_div, one_div_div] at h3
  linarith

/-- **A number of particles is left over**: `Y` tends to a limit `Y_∞` with
`(1/Y_eq(x₁) + λ/x₁)⁻¹ ≤ Y_∞ ≤ x₁/λ + Y_eq(x₁)` for every `x₁ ≥ x₀`; in particular `Y_∞ > 0`. -/
theorem IsRelicSolution.exists_tendsto (h : IsRelicSolution lam A x₀ Y) (hlam : 0 < lam)
    (hA : 0 < A) (hx₀ : 3 / 2 ≤ x₀) (h0 : equilibriumAbundance A x₀ ≤ Y x₀) :
    ∃ L, Tendsto Y atTop (𝓝 L) ∧ 0 < L ∧ ∀ x₁, x₀ ≤ x₁ →
      (1 / equilibriumAbundance A x₁ + lam / x₁)⁻¹ ≤ L ∧
        L ≤ x₁ / lam + equilibriumAbundance A x₁ := by
  have hpos : (0 : ℝ) < x₀ := lt_of_lt_of_le (by norm_num) hx₀
  have hYpos : ∀ x, x₀ ≤ x → 0 < Y x := fun x hx =>
    (equilibriumAbundance_pos hA (hpos.trans_le hx)).trans_le
      (h.equilibriumAbundance_le hA.le hx₀ h0 hx)
  have hanti := h.antitoneOn hlam.le hA.le hx₀ h0
  -- the limit
  set f : ℝ → ℝ := fun x => Y (max x x₀) with hf
  have hfa : Antitone f := fun a b hab =>
    hanti (le_max_right a x₀) (le_max_right b x₀) (max_le_max_right x₀ hab)
  have hfb : BddBelow (range f) :=
    ⟨0, by
      rintro y ⟨x, rfl⟩
      exact (hYpos _ (le_max_right _ _)).le⟩
  set L := ⨅ x, f x with hL
  have hlim : Tendsto Y atTop (𝓝 L) := by
    refine (tendsto_atTop_ciInf hfa hfb).congr' ?_
    filter_upwards [eventually_ge_atTop x₀] with x hx
    rw [hf]
    simp only [max_eq_left hx]
  have hle : ∀ x, x₀ ≤ x → L ≤ Y x := fun x hx => by
    have h1 : L ≤ Y (max x x₀) := ciInf_le hfb x
    rwa [max_eq_left hx] at h1
  -- the bounds
  have hbounds : ∀ x₁, x₀ ≤ x₁ → (1 / equilibriumAbundance A x₁ + lam / x₁)⁻¹ ≤ L ∧
      L ≤ x₁ / lam + equilibriumAbundance A x₁ := by
    intro x₁ hx₁
    have hx₁0 : 0 < x₁ := hpos.trans_le hx₁
    have hcY : equilibriumAbundance A x₁ ≤ Y x₁ :=
      h.equilibriumAbundance_le hA.le hx₀ h0 hx₁
    have hlow := h.inv_le hlam hx₁ hx₁0 hYpos (equilibriumAbundance_pos hA hx₁0) hcY
    exact ⟨ge_of_tendsto hlim (eventually_atTop.2 ⟨x₁, hlow⟩),
      h.le_of_forall_le hlam hA hx₀ hx₁ hcY fun x hx => hle x (hx₁.trans hx)⟩
  refine ⟨L, hlim, lt_of_lt_of_le ?_ (hbounds x₀ le_rfl).1, hbounds⟩
  have := equilibriumAbundance_pos hA hpos
  positivity

/-- **Freeze-out**: with `x_f` from `λ Y_eq(x_f) = x_f`, `x_f/(2λ) ≤ Y_∞ ≤ 2 x_f/λ`. -/
theorem relic_bounds {x_f : ℝ} (h : IsRelicSolution lam A x₀ Y) (hlam : 0 < lam) (hA : 0 < A)
    (hx₀ : 3 / 2 ≤ x₀) (h0 : equilibriumAbundance A x₀ ≤ Y x₀) (hxf : x₀ ≤ x_f)
    (hf : lam * equilibriumAbundance A x_f = x_f) (hL : Tendsto Y atTop (𝓝 L)) :
    x_f / (2 * lam) ≤ L ∧ L ≤ 2 * x_f / lam := by
  obtain ⟨L', hL', -, hb⟩ := h.exists_tendsto hlam hA hx₀ h0
  obtain rfl := tendsto_nhds_unique hL hL'
  have hxf0 : 0 < x_f := lt_of_lt_of_le (by norm_num) (hx₀.trans hxf)
  have e : equilibriumAbundance A x_f = x_f / lam := by
    rw [eq_div_iff hlam.ne', mul_comm, hf]
  obtain ⟨h1, h2⟩ := hb x_f hxf
  rw [e] at h1 h2
  constructor
  · refine le_trans (le_of_eq ?_) h1
    have := hxf0.ne'
    have := hlam.ne'
    field_simp
    ring
  · refine h2.trans (le_of_eq ?_)
    ring

/-- `x_f` exists and is unique if `λ Y_eq(x₀) ≥ x₀`. -/
theorem existsUnique_freezeOut (hlam : 0 < lam) (hA : 0 < A) (hx₀ : 3 / 2 ≤ x₀)
    (h : x₀ ≤ lam * equilibriumAbundance A x₀) :
    ∃! x_f, x₀ ≤ x_f ∧ lam * equilibriumAbundance A x_f = x_f := by
  have hpos : (0 : ℝ) < x₀ := lt_of_lt_of_le (by norm_num) hx₀
  have hanti : StrictAntiOn (fun x => lam * equilibriumAbundance A x - x) (Ici x₀) := by
    intro a ha b hb hab
    have := mul_le_mul_of_nonneg_left (antitoneOn_equilibriumAbundance hA.le
      (hx₀.trans ha) (hx₀.trans hb) hab.le) hlam.le
    dsimp only
    linarith
  set M := max x₀ (lam * equilibriumAbundance A x₀) with hM
  have hc : Continuous fun x => lam * equilibriumAbundance A x - x :=
    (continuous_equilibriumAbundance.const_mul lam).sub continuous_id
  have hMle : lam * equilibriumAbundance A M - M ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left (antitoneOn_equilibriumAbundance hA.le
      hx₀ (hx₀.trans (le_max_left _ _)) (le_max_left x₀ (lam * equilibriumAbundance A x₀)))
      hlam.le
    rw [← hM] at h1
    have h2 : lam * equilibriumAbundance A x₀ ≤ M := le_max_right _ _
    linarith
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' (le_max_left x₀ _) hc.continuousOn
    ⟨hMle, sub_nonneg.2 h⟩
  refine ⟨x, ⟨hx.1, sub_eq_zero.1 hx0⟩, fun y hy => hanti.injOn hy.1 hx.1 ?_⟩
  simp only at hx0 ⊢
  rw [hx0, sub_eq_zero]
  exact hy.2

/-- **Without expansion the particles reach equilibrium**: `Y' = -k (Y² - c²)` with `k, c > 0` and
`Y(t₀) ≥ 0` gives `Y → c`. -/
theorem tendsto_of_no_expansion {k c t₀ : ℝ} (hk : 0 < k) (hc : 0 < c) (h0 : 0 ≤ Y t₀)
    (hY : ∀ t ∈ Ici t₀, HasDerivAt Y (-k * (Y t ^ 2 - c ^ 2)) t) : Tendsto Y atTop (𝓝 c) := by
  have hYc : ContinuousOn Y (Ici t₀) := fun s hs => (hY s hs).continuousAt.continuousWithinAt
  have hY0 : ∀ t, t₀ ≤ t → 0 ≤ Y t := fun t ht =>
    nonneg_of_neg_mul_le_deriv (f := Y) (k := fun s => k * Y s) (continuousOn_const.mul hYc) hY
      (fun s _ => by
        have := mul_nonneg hk.le (sq_nonneg c)
        linear_combination this) h0 ht
  -- the difference from `c` decays at least like `e^{-kc t}`
  have hsq : ∀ t, t₀ ≤ t → (Y t - c) ^ 2 * exp (2 * k * c * t)
      ≤ (Y t₀ - c) ^ 2 * exp (2 * k * c * t₀) := by
    have hd : ∀ s ∈ Ici t₀, HasDerivAt (fun s => (Y s - c) ^ 2 * exp (2 * k * c * s))
        (-(2 * k * Y s * (Y s - c) ^ 2 * exp (2 * k * c * s))) s := fun s hs => by
      refine ((((hY s hs).sub_const c).fun_pow 2).fun_mul
        ((hasDerivAt_id s).const_mul (2 * k * c)).exp).congr_deriv ?_
      simp only [id_eq]
      push_cast
      ring
    have hanti : AntitoneOn (fun s => (Y s - c) ^ 2 * exp (2 * k * c * s)) (Ici t₀) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
        (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
      have := hY0 s (interior_subset hs)
      exact neg_nonpos.2 (by positivity)
    exact fun t ht => hanti self_mem_Ici ht ht
  have hlim : Tendsto (fun t => (Y t₀ - c) ^ 2 * exp (2 * k * c * t₀) * exp (-(2 * k * c * t)))
      atTop (𝓝 0) := by
    have h := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop
      (show 0 < 2 * k * c by positivity))).const_mul ((Y t₀ - c) ^ 2 * exp (2 * k * c * t₀))
    rwa [mul_zero] at h
  have h2 : Tendsto (fun t => (Y t - c) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun t => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
    exact hsq t ht
  have h3 := h2.sqrt
  rw [sqrt_zero] at h3
  simp only [sqrt_sq_eq_abs] at h3
  have h4 := (tendsto_zero_iff_abs_tendsto_zero _).2 h3
  simpa using h4.add_const c

end PhysicsMath.Relativity.Cosmology
