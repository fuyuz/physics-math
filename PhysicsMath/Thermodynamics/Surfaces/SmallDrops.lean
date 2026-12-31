module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.SoftMatter.LiquidSurfaces.Drops

/-!
# The vapour of a small drop and the melting of a small crystal

Inside a drop of the radius `r` the pressure is higher by Laplace's `2σ/r`. So the drop is in
equilibrium with its vapour only at a pressure `p` above that of the flat surface, `p₀`, with
`T ln (p/p₀) = v (p - p₀ + 2σ/r)` (Thomson, later Lord Kelvin). Without the small term
`v (p - p₀)` this is `p = p₀ e^{2σv/(rT)}`: small drops evaporate and large ones grow. In the same
way a small crystal melts below the melting point, `T_r = T_m (1 - 2σv/(L r))`
(Gibbs and Thomson).

## Physical assumptions
- **Laplace's pressure** `2σ/r` (`SoftMatter/LiquidSurfaces/Drops.lean`, with its inputs), with a
  surface tension `σ` that does not depend on the radius (approximation).
- **Incompressible** liquid with the volume `v` per particle: its chemical potential is
  `μ_l(p₀) + v (P - p₀)` at the pressure `P`.
- **Ideal vapour**: its chemical potential is `μ_v(p₀) + T ln (p/p₀)`.
- For the crystal: `μ_l - μ_s = L (1 - T/T_m)` at the outer pressure, which is the equation of
  Gibbs and Helmholtz with a constant latent heat `L` (approximation), and an isotropic crystal
  that is a ball.
- Units `k_B = 1`.

## Main results
- `drop_equilibrium_iff`: the equation of the vapour pressure
- `existsUnique_vapourPressure`, `le_vapourPressure_of_kelvin`
- `dropExcess_pos_iff`, `kelvinPressure_strictAntiOn`: small drops evaporate, large ones grow
- `water_drop_vapourPressure`: a drop of water of the radius `10 nm`: `11` to `12 %` more
- `gibbsThomson`: the melting point of a small crystal

## Not covered
Nucleation rates, and surface tensions that depend on the radius.

## References
- W. Thomson, *On the Equilibrium of Vapour at a Curved Surface of Liquid*, Proc. R. Soc. Edinb.
  **7**, 63 (1872)
- J. W. Gibbs, *On the Equilibrium of Heterogeneous Substances*, Trans. Conn. Acad. Arts Sci.
  **3**, 108 and 343 (1875–1878)
-/

@[expose] public section

open Real Set PhysicsMath.SoftMatter.LiquidSurfaces

namespace PhysicsMath.Thermodynamics.Surfaces

/-- **The vapour pressure of a drop**: the equation `T ln (p/p₀) = v (p - p₀ + 2σ/r)`. -/
def IsDropVapourPressure (T v σ p₀ r p : ℝ) : Prop :=
  T * log (p / p₀) = v * (p - p₀ + 2 * σ / r)

variable {T v σ p₀ r p : ℝ}

/-- The liquid under the pressure `p + 2σ/r` inside the drop and the vapour at the pressure `p`
have the same chemical potential exactly if `p` solves Thomson's equation. Here `μl` and `μv` are
the chemical potentials, equal at the pressure `p₀` of the flat surface. -/
theorem drop_equilibrium_iff {μl μv : ℝ → ℝ} (hl : ∀ P, μl P = μl p₀ + v * (P - p₀))
    (hv : μv p = μv p₀ + T * log (p / p₀)) (hflat : μl p₀ = μv p₀) :
    μl (p + 2 * σ / r) = μv p ↔ IsDropVapourPressure T v σ p₀ r p := by
  rw [IsDropVapourPressure, hl, hv, hflat]
  constructor <;> intro h <;> linear_combination -h

/-- The excess pressure in the drop is the one for which its surface and pressure energies are
stationary. -/
theorem drop_laplace (σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (ballEnergy σ (2 * σ / r)) 0 r :=
  (hasDerivAt_ballEnergy_eq_zero_iff σ _ hr).2 rfl

/-- `p ≥ p₀ e^{2σv/(rT)}` for every solution `p ≥ p₀`. -/
theorem le_vapourPressure_of_kelvin (hT : 0 < T) (hv : 0 ≤ v) (hp₀ : 0 < p₀) (hp : p₀ ≤ p)
    (h : IsDropVapourPressure T v σ p₀ r p) : p₀ * exp (2 * σ * v / (r * T)) ≤ p := by
  have hp0 : 0 < p := hp₀.trans_le hp
  have h1 : 2 * σ * v / (r * T) ≤ log (p / p₀) := by
    have e : 2 * σ * v / (r * T) = v * (2 * σ / r) / T := by
      rw [← div_div]
      ring
    rw [e, div_le_iff₀ hT, mul_comm (log _), h, mul_add]
    exact le_add_of_nonneg_left (mul_nonneg hv (sub_nonneg.2 hp))
  have h2 := exp_le_exp.2 h1
  rw [exp_log (div_pos hp0 hp₀), le_div_iff₀ hp₀] at h2
  rwa [mul_comm]

/-- **There is exactly one vapour pressure with `p₀ ≤ p < T/v`**, if Thomson's equation is
overshot at `T/v`, that is `T - v p₀ + 2σv/r < T ln (T/(v p₀))`. -/
theorem existsUnique_vapourPressure (hv : 0 < v) (hσ : 0 ≤ σ) (hr : 0 < r)
    (hp₀ : 0 < p₀) (hsmall : p₀ < T / v)
    (h : T - v * p₀ + 2 * σ * v / r < T * log (T / (v * p₀))) :
    ∃! p, p ∈ Ico p₀ (T / v) ∧ IsDropVapourPressure T v σ p₀ r p := by
  set F := fun p => T * log (p / p₀) - v * (p - p₀ + 2 * σ / r) with hF
  have hd : ∀ x, 0 < x → HasDerivAt F (T / x - v) x := by
    intro x hx
    have h1 := (((hasDerivAt_id' x).div_const p₀).log (div_pos hx hp₀).ne').const_mul T
    have h2 := (((hasDerivAt_id' x).sub_const p₀).add_const (2 * σ / r)).const_mul v
    refine (h1.sub h2).congr_deriv ?_
    have := hx.ne'
    have := hp₀.ne'
    field_simp
  have hcont : ContinuousOn F (Icc p₀ (T / v)) := fun x hx =>
    (hd x (hp₀.trans_le hx.1)).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn F (Icc p₀ (T / v)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcont
      (f' := fun x => T / x - v) (fun x hx => ?_) (fun x hx => ?_)
    all_goals rw [interior_Icc] at hx
    · exact (hd x (hp₀.trans hx.1)).hasDerivWithinAt
    have hx0 : 0 < x := hp₀.trans hx.1
    rw [sub_pos, lt_div_iff₀ hx0, mul_comm]
    exact (lt_div_iff₀ hv).1 hx.2
  have h0 : F p₀ ≤ 0 := by
    have : 0 ≤ v * (2 * σ / r) := mul_nonneg hv.le (div_nonneg (by linarith) hr.le)
    simp only [hF, div_self hp₀.ne', log_one, mul_zero, sub_self, zero_add, zero_sub,
      neg_nonpos]
    exact this
  have h1 : 0 < F (T / v) := by
    have e : T / v / p₀ = T / (v * p₀) := div_div _ _ _
    have e' : v * (T / v - p₀ + 2 * σ / r) = T - v * p₀ + 2 * σ * v / r := by
      rw [mul_add, mul_sub, mul_div_cancel₀ _ hv.ne']
      ring
    simp only [hF, e, e']
    exact sub_pos.2 h
  obtain ⟨p, hp, hFp⟩ := intermediate_value_Ico hsmall.le hcont ⟨h0, h1⟩
  refine ⟨p, ⟨hp, sub_eq_zero.1 hFp⟩, fun q hq => ?_⟩
  exact hmono.injOn (Ico_subset_Icc_self hq.1) (Ico_subset_Icc_self hp)
    ((sub_eq_zero.2 hq.2).trans hFp.symm)

/-- **Kelvin's formula** `p₀ e^{2σv/(rT)}`, the solution of Thomson's equation without the term
`v (p - p₀)` (approximation). -/
noncomputable def kelvinPressure (T v σ p₀ r : ℝ) : ℝ := p₀ * exp (2 * σ * v / (r * T))

theorem log_kelvinPressure_eq (hT : T ≠ 0) (hp₀ : p₀ ≠ 0) :
    T * log (kelvinPressure T v σ p₀ r / p₀) = v * (2 * σ / r) := by
  rw [kelvinPressure, mul_div_cancel_left₀ _ hp₀, log_exp]
  field_simp

/-- The excess `2σv/r - T ln (p/p₀)` of the chemical potential of the liquid in a drop of the
radius `r` over that of a vapour at the pressure `p`, without the term `v (p - p₀)`. -/
noncomputable def dropExcess (T v σ p₀ p r : ℝ) : ℝ := 2 * σ * v / r - T * log (p / p₀)

/-- **Small drops evaporate, large ones grow**: in a vapour at a pressure `p > p₀` the liquid of a
drop has the higher chemical potential exactly if `r` is below the critical radius
`2σv / (T ln (p/p₀))`. -/
theorem dropExcess_pos_iff (hT : 0 < T) (hp₀ : 0 < p₀) (hp : p₀ < p) (hr : 0 < r) :
    0 < dropExcess T v σ p₀ p r ↔ r < 2 * σ * v / (T * log (p / p₀)) := by
  have h : 0 < T * log (p / p₀) := mul_pos hT (log_pos ((one_lt_div hp₀).2 hp))
  rw [dropExcess, sub_pos, lt_div_iff₀ hr, lt_div_iff₀ h, mul_comm r]

/-- The vapour pressure falls as the drop grows. -/
theorem kelvinPressure_strictAntiOn (hT : 0 < T) (hv : 0 < v) (hσ : 0 < σ) (hp₀ : 0 < p₀) :
    StrictAntiOn (kelvinPressure T v σ p₀) (Ioi 0) := by
  intro a (ha : 0 < a) b _ hab
  refine mul_lt_mul_of_pos_left (exp_lt_exp.2 ?_) hp₀
  exact div_lt_div_of_pos_left (mul_pos (mul_pos two_pos hσ) hv) (mul_pos ha hT)
    (mul_lt_mul_of_pos_right hab hT)

/-- **A drop of water of the radius `10 nm`** has a vapour pressure between `11` and `12 %` above
that of a flat surface, with `σ = 0.0728 N/m`, the molar volume `18.07 cm³/mol`,
`R = 8.314 J/(mol K)` and `T = 293.15 K` (Kelvin's formula). -/
theorem water_drop_vapourPressure (hp₀ : 0 < p₀) :
    1.11 * p₀ < kelvinPressure (8.314 * 293.15) 18.07e-6 0.0728 p₀ 1e-8
      ∧ kelvinPressure (8.314 * 293.15) 18.07e-6 0.0728 p₀ 1e-8 < 1.12 * p₀ := by
  set a : ℝ := 2 * 0.0728 * 18.07e-6 / (1e-8 * (8.314 * 293.15)) with ha
  have h1 : (107 / 1000 : ℝ) < a := by norm_num [ha]
  have h2 : a < 108 / 1000 := by norm_num [ha]
  have hlow : (111 / 100 : ℝ) < exp a := by
    have h3 := quadratic_le_exp_of_nonneg (x := a) ((lt_trans (by norm_num) h1).le)
    have h4 : (107 / 1000 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) h1.le 2
    linarith
  have hup : exp a < 112 / 100 := by
    have h3 := exp_bound' (x := 108 / 1000) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    refine (exp_le_exp.2 h2.le).trans_lt (h3.trans_lt ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [kelvinPressure, ← ha, mul_comm p₀]
  have e1 : (1.11 : ℝ) = 111 / 100 := by norm_num
  have e2 : (1.12 : ℝ) = 112 / 100 := by norm_num
  rw [e1, e2]
  exact ⟨mul_lt_mul_of_pos_right hlow hp₀, mul_lt_mul_of_pos_right hup hp₀⟩

/-- **The melting point of a small crystal** (Gibbs and Thomson): the crystal of radius `r` is in
equilibrium with the melt, `μ_s + v 2σ/r = μ_l` with `μ_l - μ_s = L (1 - T/T_m)`, exactly at
`T = T_m (1 - 2σv/(L r))`. -/
theorem gibbsThomson {μs μl L Tm : ℝ} (hL : L ≠ 0) (hTm : Tm ≠ 0) (hr : r ≠ 0)
    (hΔ : μl - μs = L * (1 - T / Tm)) :
    μs + v * (2 * σ / r) = μl ↔ T = Tm * (1 - 2 * σ * v / (L * r)) := by
  have e : μs + v * (2 * σ / r) = μl ↔ v * (2 * σ / r) = L * (1 - T / Tm) := by
    rw [← hΔ]
    constructor <;> intro h <;> linear_combination h
  rw [e]
  constructor
  · intro h
    field_simp at h ⊢
    linear_combination h
  · intro h
    rw [h]
    field_simp
    ring

end PhysicsMath.Thermodynamics.Surfaces
