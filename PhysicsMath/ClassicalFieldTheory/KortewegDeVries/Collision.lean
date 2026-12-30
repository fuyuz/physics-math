module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.ClassicalFieldTheory.KortewegDeVries.SolitaryWave

/-!
# The collision of two solitary waves

Hirota's form `u = 2 ∂_x² log F` turns the equation of Korteweg and de Vries into an equation that
is bilinear in `F`, and `F = 1 + e^{θ₁} + e^{θ₂} + A e^{θ₁+θ₂}` with `θᵢ = 2κᵢ x - 8κᵢ³ t + δᵢ` and
`A = ((κ₁ - κ₂)/(κ₁ + κ₂))²` solves it. For `t → ∓∞` the solution consists of two solitary waves
with the speeds `4κᵢ²`, of unchanged form; **the only trace of the collision is that for `κ₁ < κ₂`
the fast one has been moved forward by `κ₂⁻¹ log ((κ₂ + κ₁)/(κ₂ - κ₁))` and the slow one backward
by `κ₁⁻¹ log ((κ₂ + κ₁)/(κ₂ - κ₁))`** (Zabusky and Kruskal; Hirota). Everything is exact for the
equation.

The initial hump `6 / cosh² x` is such a solution with `κ = 1, 2`: it breaks up into two solitary
waves.

## Main definitions
- `twoSoliton κ₁ κ₂ δ₁ δ₂`

## Main results
- `isKdVSolution_of_bilinear`: Hirota's method
- `isKdVSolution_twoSoliton`, `twoSoliton_eq_deriv_log`
- `tendsto_twoSoliton_slow_atBot`, `..._slow_atTop`, `..._fast_atBot`, `..._fast_atTop`
- `twoSoliton_hump`: `u (x, 0) = 6 / cosh² x`

## Not covered
Solutions with `N` solitons and the inverse scattering method that produces them.

## References
- R. Hirota, *Exact Solution of the Korteweg—de Vries Equation for Multiple Collisions of
  Solitons*, Phys. Rev. Lett. **27**, 1192 (1971)
- N. J. Zabusky, M. D. Kruskal, *Interaction of "Solitons" in a Collisionless Plasma and the
  Recurrence of Initial States*, Phys. Rev. Lett. **15**, 240 (1965)
-/

@[expose] public section

open Real Filter PhysicsMath.Mathematics
open scoped ContDiff Topology

namespace PhysicsMath.ClassicalFieldTheory.KortewegDeVries

/-- **Hirota's method**: if a smooth `F` without zeros solves the bilinear equation
`F F_xt - F_x F_t + F F_xxxx - 4 F_x F_xxx + 3 F_xx² = 0` and `G = 1/F`, then
`u = (2 F_x/F)_x` solves the equation of Korteweg and de Vries. -/
theorem isKdVSolution_of_bilinear {F G : smoothPlane} (hFG : F * G = 1)
    (h : F * dT (dX F) - dX F * dT F + F * dX (dX (dX (dX F))) - 4 * dX F * dX (dX (dX F))
      + 3 * dX (dX F) ^ 2 = 0) : IsKdVSolution (dX (2 * dX F * G)) := by
  rw [isKdVSolution_iff_smooth]
  have inv : ∀ D : Derivation ℝ smoothPlane smoothPlane, D G = -(G ^ 2 * D F) := by
    intro D
    have h' := congrArg D hFG
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h'
    linear_combination G * h' - D G * hFG
  rw [show 2 * dX F * G = dX F * G + dX F * G by ring]
  set w := dX F * G + dX F * G with hw
  -- the potential `w` obeys the equation before differentiation
  have key : dT w + dX (dX (dX w)) + 3 * dX w ^ 2 = 0 := by
    have e : dT w + dX (dX (dX w)) + 3 * dX w ^ 2
        = 2 * G ^ 2 * (F * dT (dX F) - dX F * dT F + F * dX (dX (dX (dX F)))
          - 4 * dX F * dX (dX (dX F)) + 3 * dX (dX F) ^ 2) := by
      simp only [hw, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
        nsmul_eq_mul, inv, Derivation.map_natCast, mul_zero, add_zero]
      push_cast
      linear_combination (-(2 * G * (dT (dX F) + dX (dX (dX (dX F)))))) * hFG
    rw [e, h, mul_zero]
  clear_value w
  have d := congrArg dX key
  have three : dX (3 : smoothPlane) = 0 := Derivation.map_natCast dX 3
  rw [map_add, map_add, map_zero, ← dX_dT_comm, Derivation.leibniz, Derivation.leibniz_pow,
    three] at d
  simp only [smul_eq_mul, nsmul_eq_mul] at d
  push_cast at d
  linear_combination d

/-! ### Two solitons -/

/-- The profile as a function of the two exponentials `a = e^{θ₁}`, `b = e^{θ₂}`, with the wave
numbers `p₁`, `p₂` and the coefficient `A`: this is `2 (F F'' - F'²)/F²`. -/
noncomputable def hirotaProfile (p₁ p₂ A a b : ℝ) : ℝ :=
  2 * ((p₁ ^ 2 * a + p₂ ^ 2 * b + A * (p₁ + p₂) ^ 2 * (a * b)) * (1 + a + b + A * (a * b))
    - (p₁ * a + p₂ * b + A * (p₁ + p₂) * (a * b)) ^ 2) / (1 + a + b + A * (a * b)) ^ 2

/-- The exponential `e^{2κx - 8κ³t + δ}`. -/
noncomputable def hirotaExp (κ δ : ℝ) (p : ℝ × ℝ) : ℝ := exp (2 * κ * p.1 - 8 * κ ^ 3 * p.2 + δ)

/-- **The solution with two solitons**. -/
noncomputable def twoSoliton (κ₁ κ₂ δ₁ δ₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  hirotaProfile (2 * κ₁) (2 * κ₂) (((κ₁ - κ₂) / (κ₁ + κ₂)) ^ 2) (hirotaExp κ₁ δ₁ p)
    (hirotaExp κ₂ δ₂ p)

private theorem contDiff_hirotaExp (κ δ : ℝ) : ContDiff ℝ ∞ (hirotaExp κ δ) :=
  ContDiff.exp (((contDiff_const.mul contDiff_fst).sub (contDiff_const.mul contDiff_snd)).add
    contDiff_const)

private noncomputable def smoothExp (κ δ : ℝ) : smoothPlane :=
  ⟨hirotaExp κ δ, mem_smoothPlane.2 (contDiff_hirotaExp κ δ)⟩

private theorem dX_smoothExp (κ δ : ℝ) :
    dX (smoothExp κ δ) = algebraMap ℝ smoothPlane (2 * κ) * smoothExp κ δ := by
  refine Subtype.ext (funext fun p => ?_)
  rw [coe_dX]
  refine fstDeriv_eq_of_hasDerivAt (smoothPlane_differentiable _ p) ?_
  change HasDerivAt (fun s => exp (2 * κ * s - 8 * κ ^ 3 * p.2 + δ)) (2 * κ * hirotaExp κ δ p) p.1
  have h : HasDerivAt (fun s => 2 * κ * s - 8 * κ ^ 3 * p.2 + δ) (2 * κ) p.1 := by
    simpa using (((hasDerivAt_id p.1).const_mul (2 * κ)).sub_const
      (8 * κ ^ 3 * p.2)).add_const δ
  exact h.exp.congr_deriv (by rw [hirotaExp, mul_comm])

private theorem dT_smoothExp (κ δ : ℝ) :
    dT (smoothExp κ δ) = algebraMap ℝ smoothPlane (-(2 * κ) ^ 3) * smoothExp κ δ := by
  refine Subtype.ext (funext fun p => ?_)
  rw [coe_dT]
  refine sndDeriv_eq_of_hasDerivAt (smoothPlane_differentiable _ p) ?_
  change HasDerivAt (fun s => exp (2 * κ * p.1 - 8 * κ ^ 3 * s + δ))
    (-(2 * κ) ^ 3 * hirotaExp κ δ p) p.2
  have h : HasDerivAt (fun s => 2 * κ * p.1 - 8 * κ ^ 3 * s + δ) (-(2 * κ) ^ 3) p.2 := by
    refine ((((hasDerivAt_id p.2).const_mul (8 * κ ^ 3)).const_sub (2 * κ * p.1)).add_const
      δ).congr_deriv ?_
    ring
  exact h.exp.congr_deriv (by rw [hirotaExp, mul_comm])

private theorem hirota_den_pos {A a b : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (hb : 0 < b) :
    0 < 1 + a + b + A * (a * b) := by positivity

/-- **Two solitons solve the equation of Korteweg and de Vries.** -/
theorem isKdVSolution_twoSoliton {κ₁ κ₂ : ℝ} (h : κ₁ + κ₂ ≠ 0) (δ₁ δ₂ : ℝ) :
    IsKdVSolution (twoSoliton κ₁ κ₂ δ₁ δ₂) := by
  set A := ((κ₁ - κ₂) / (κ₁ + κ₂)) ^ 2 with hA
  set a := algebraMap ℝ smoothPlane A with ha
  set p₁ := algebraMap ℝ smoothPlane (2 * κ₁) with hp₁
  set p₂ := algebraMap ℝ smoothPlane (2 * κ₂) with hp₂
  set e₁ := smoothExp κ₁ δ₁ with he₁
  set e₂ := smoothExp κ₂ δ₂ with he₂
  set F : smoothPlane := 1 + e₁ + e₂ + a * (e₁ * e₂) with hF
  have A0 : 0 ≤ A := sq_nonneg _
  have Fpos : ∀ p, 0 < F.1 p := fun p =>
    hirota_den_pos A0 (exp_pos _) (exp_pos _)
  set G : smoothPlane := ⟨fun p => (F.1 p)⁻¹,
    mem_smoothPlane.2 ((smoothPlane_contDiff F).inv fun p => (Fpos p).ne')⟩ with hG
  have FG : F * G = 1 := Subtype.ext (funext fun p => mul_inv_cancel₀ (Fpos p).ne')
  have x₁ : dX e₁ = p₁ * e₁ := dX_smoothExp _ _
  have x₂ : dX e₂ = p₂ * e₂ := dX_smoothExp _ _
  have t₁ : dT e₁ = -p₁ ^ 3 * e₁ := by
    rw [he₁, dT_smoothExp, hp₁, map_neg, map_pow]
  have t₂ : dT e₂ = -p₂ ^ 3 * e₂ := by
    rw [he₂, dT_smoothExp, hp₂, map_neg, map_pow]
  have c : ∀ (D : Derivation ℝ smoothPlane smoothPlane), D a = 0 ∧ D p₁ = 0 ∧ D p₂ = 0 :=
    fun D => ⟨D.map_algebraMap _, D.map_algebraMap _, D.map_algebraMap _⟩
  have rel : a * (p₁ + p₂) ^ 2 = (p₁ - p₂) ^ 2 := by
    rw [ha, hp₁, hp₂, ← map_add, ← map_sub, ← map_pow, ← map_pow, ← map_mul]
    congr 1
    rw [hA]
    field_simp
  have F1 : dX F = p₁ * e₁ + p₂ * e₂ + a * (p₁ + p₂) * (e₁ * e₂) := by
    simp only [hF, map_add, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul, c, x₁, x₂,
      mul_zero, add_zero, zero_add]
    ring
  have F2 : dX (dX F) = p₁ ^ 2 * e₁ + p₂ ^ 2 * e₂ + a * (p₁ + p₂) ^ 2 * (e₁ * e₂) := by
    rw [F1]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, c, x₁, x₂, mul_zero, add_zero]
    ring
  have F3 : dX (dX (dX F))
      = p₁ ^ 3 * e₁ + p₂ ^ 3 * e₂ + a * (p₁ + p₂) ^ 3 * (e₁ * e₂) := by
    rw [F2]
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, c,
      x₁, x₂, mul_zero, add_zero, smul_zero]
    ring
  have F4 : dX (dX (dX (dX F)))
      = p₁ ^ 4 * e₁ + p₂ ^ 4 * e₂ + a * (p₁ + p₂) ^ 4 * (e₁ * e₂) := by
    rw [F3]
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, c,
      x₁, x₂, mul_zero, add_zero, smul_zero]
    ring
  have T0 : dT F = -p₁ ^ 3 * e₁ - p₂ ^ 3 * e₂ - a * (p₁ ^ 3 + p₂ ^ 3) * (e₁ * e₂) := by
    simp only [hF, map_add, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul, c, t₁, t₂,
      mul_zero, add_zero, zero_add]
    ring
  have T1 : dT (dX F)
      = -p₁ ^ 4 * e₁ - p₂ ^ 4 * e₂ - a * (p₁ + p₂) * (p₁ ^ 3 + p₂ ^ 3) * (e₁ * e₂) := by
    rw [F1]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, c, t₁, t₂, mul_zero, add_zero]
    ring
  have bil : F * dT (dX F) - dX F * dT F + F * dX (dX (dX (dX F))) - 4 * dX F * dX (dX (dX F))
      + 3 * dX (dX F) ^ 2 = 0 := by
    rw [T1, T0, F4, F3, F2, F1, hF]
    linear_combination (3 * p₁ * p₂ * e₁ * e₂) * rel
  have H := isKdVSolution_of_bilinear FG bil
  have e : twoSoliton κ₁ κ₂ δ₁ δ₂ = (dX (2 * dX F * G) : ℝ × ℝ → ℝ) := by
    have two : dX (2 : smoothPlane) = 0 := Derivation.map_natCast dX 2
    have inv : dX G = -(G ^ 2 * dX F) := by
      have h' := congrArg dX FG
      rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h'
      linear_combination G * h' - dX G * FG
    have eq : dX (2 * dX F * G) = 2 * (dX (dX F) * G - dX F ^ 2 * G ^ 2) := by
      rw [Derivation.leibniz, Derivation.leibniz, two, inv]
      simp only [smul_eq_mul, mul_zero, add_zero]
      ring
    funext p
    rw [eq, F2, F1]
    have v : ∀ q : ℝ, (algebraMap ℝ smoothPlane q).1 p = q := fun q => rfl
    change _ = 2 * (((p₁.1 p) ^ 2 * e₁.1 p + (p₂.1 p) ^ 2 * e₂.1 p
          + a.1 p * (p₁.1 p + p₂.1 p) ^ 2 * (e₁.1 p * e₂.1 p)) * (F.1 p)⁻¹
        - (p₁.1 p * e₁.1 p + p₂.1 p * e₂.1 p + a.1 p * (p₁.1 p + p₂.1 p)
          * (e₁.1 p * e₂.1 p)) ^ 2 * (F.1 p)⁻¹ ^ 2)
    have vF : F.1 p = 1 + e₁.1 p + e₂.1 p + a.1 p * (e₁.1 p * e₂.1 p) := rfl
    have ve₁ : e₁.1 p = hirotaExp κ₁ δ₁ p := rfl
    have ve₂ : e₂.1 p = hirotaExp κ₂ δ₂ p := rfl
    have den := (Fpos p).ne'
    rw [vF] at den ⊢
    rw [ha, hp₁, hp₂, v, v, v, twoSoliton, hirotaProfile, ← hA, ← ve₁, ← ve₂]
    rw [ha, v] at den
    field_simp
  rw [e]
  exact H

/-- The solution is `u = 2 ∂_x² log F`. -/
theorem twoSoliton_eq_deriv_log (κ₁ κ₂ δ₁ δ₂ x t : ℝ) :
    twoSoliton κ₁ κ₂ δ₁ δ₂ (x, t) = 2 * deriv (deriv fun y => log (1 + hirotaExp κ₁ δ₁ (y, t)
      + hirotaExp κ₂ δ₂ (y, t) + ((κ₁ - κ₂) / (κ₁ + κ₂)) ^ 2
        * (hirotaExp κ₁ δ₁ (y, t) * hirotaExp κ₂ δ₂ (y, t)))) x := by
  set A := ((κ₁ - κ₂) / (κ₁ + κ₂)) ^ 2 with hA
  set a := fun y => hirotaExp κ₁ δ₁ (y, t) with ha
  set b := fun y => hirotaExp κ₂ δ₂ (y, t) with hb
  have A0 : 0 ≤ A := sq_nonneg _
  have de : ∀ κ δ y, HasDerivAt (fun y => hirotaExp κ δ (y, t))
      (2 * κ * hirotaExp κ δ (y, t)) y := fun κ δ y => by
    have h : HasDerivAt (fun y => 2 * κ * y - 8 * κ ^ 3 * t + δ) (2 * κ) y := by
      simpa using (((hasDerivAt_id y).const_mul (2 * κ)).sub_const (8 * κ ^ 3 * t)).add_const δ
    exact h.exp.congr_deriv (by rw [hirotaExp, mul_comm])
  have da : ∀ y, HasDerivAt a (2 * κ₁ * a y) y := fun y => de κ₁ δ₁ y
  have db : ∀ y, HasDerivAt b (2 * κ₂ * b y) y := fun y => de κ₂ δ₂ y
  set F := fun y => 1 + a y + b y + A * (a y * b y) with hF
  set F1 := fun y => 2 * κ₁ * a y + 2 * κ₂ * b y + A * (2 * κ₁ + 2 * κ₂) * (a y * b y) with hF1
  have Fpos : ∀ y, 0 < F y := fun y => hirota_den_pos A0 (exp_pos _) (exp_pos _)
  have dF : ∀ y, HasDerivAt F (F1 y) y := fun y => by
    refine ((((da y).const_add 1).add (db y)).add
      (((da y).mul (db y)).const_mul A)).congr_deriv ?_
    simp only [hF1]
    ring
  have dF1 : ∀ y, HasDerivAt F1 ((2 * κ₁) ^ 2 * a y + (2 * κ₂) ^ 2 * b y
      + A * (2 * κ₁ + 2 * κ₂) ^ 2 * (a y * b y)) y := fun y => by
    refine ((((da y).const_mul (2 * κ₁)).add ((db y).const_mul (2 * κ₂))).add
      (((da y).mul (db y)).const_mul (A * (2 * κ₁ + 2 * κ₂)))).congr_deriv ?_
    ring
  have d1 : deriv (fun y => log (F y)) = fun y => F1 y / F y :=
    funext fun y => ((dF y).log (Fpos y).ne').deriv
  change _ = 2 * deriv (deriv fun y => log (F y)) x
  rw [d1, ((dF1 x).fun_div (dF x) (Fpos x).ne').deriv, twoSoliton, hirotaProfile, ← hA]
  have va : hirotaExp κ₁ δ₁ (x, t) = a x := rfl
  have vb : hirotaExp κ₂ δ₂ (x, t) = b x := rfl
  have den := (Fpos x).ne'
  rw [va, vb]
  simp only [hF, hF1] at den ⊢
  ring

/-! ### Before and after the collision -/

private theorem tendsto_hirotaProfile_zero (p₁ p₂ A : ℝ) {a : ℝ} (ha : 0 < a) {α : Type*}
    {l : Filter α} {b : α → ℝ} (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun s => hirotaProfile p₁ p₂ A a (b s)) l
      (𝓝 (2 * p₁ ^ 2 * a / (1 + a) ^ 2)) := by
  have c : ContinuousAt (hirotaProfile p₁ p₂ A a) 0 := by
    unfold hirotaProfile
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp only [add_zero, mul_zero]
    positivity
  have e : hirotaProfile p₁ p₂ A a 0 = 2 * p₁ ^ 2 * a / (1 + a) ^ 2 := by
    simp only [hirotaProfile, mul_zero, add_zero]
    ring
  exact e ▸ c.tendsto.comp hb

private theorem tendsto_hirotaProfile_atTop (p₁ p₂ : ℝ) {A a : ℝ} (hA : 0 < A) (ha : 0 < a)
    {α : Type*} {l : Filter α} {b : α → ℝ} (hb : Tendsto b l atTop) :
    Tendsto (fun s => hirotaProfile p₁ p₂ A a (b s)) l
      (𝓝 (2 * p₁ ^ 2 * (A * a) / (1 + A * a) ^ 2)) := by
  -- in terms of `ε = 1/b`
  set R : ℝ → ℝ := fun ε => 2 * (((p₁ ^ 2 * a * ε + p₂ ^ 2 + A * (p₁ + p₂) ^ 2 * a)
      * ((1 + a) * ε + 1 + A * a)) - (p₁ * a * ε + p₂ + A * (p₁ + p₂) * a) ^ 2)
    / ((1 + a) * ε + 1 + A * a) ^ 2 with hR
  have c : ContinuousAt R 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp only [mul_zero, zero_add]
    positivity
  have e : R 0 = 2 * p₁ ^ 2 * (A * a) / (1 + A * a) ^ 2 := by
    have : 1 + A * a ≠ 0 := by positivity
    simp only [hR, mul_zero, zero_add]
    field_simp
    ring
  refine (e ▸ c.tendsto.comp hb.inv_tendsto_atTop).congr' ?_
  filter_upwards [hb.eventually_gt_atTop 0] with s hs
  have h1 : (1 + a) * (b s)⁻¹ + 1 + A * a = (1 + a + b s + A * (a * b s)) / b s := by
    field_simp
  have h2 : p₁ ^ 2 * a * (b s)⁻¹ + p₂ ^ 2 + A * (p₁ + p₂) ^ 2 * a
      = (p₁ ^ 2 * a + p₂ ^ 2 * b s + A * (p₁ + p₂) ^ 2 * (a * b s)) / b s := by
    field_simp
  have h3 : p₁ * a * (b s)⁻¹ + p₂ + A * (p₁ + p₂) * a
      = (p₁ * a + p₂ * b s + A * (p₁ + p₂) * (a * b s)) / b s := by
    field_simp
  have den : 1 + a + b s + A * (a * b s) ≠ 0 := (hirota_den_pos hA.le ha hs).ne'
  have hs' := hs.ne'
  simp only [Function.comp_apply, Pi.inv_apply, hR, hirotaProfile, h1, h2, h3]
  field_simp

private theorem hirotaProfile_swap (p₁ p₂ A a b : ℝ) :
    hirotaProfile p₁ p₂ A a b = hirotaProfile p₂ p₁ A b a := by
  unfold hirotaProfile
  ring

/-- `2 p² e^θ/(1 + e^θ)²` with `p = 2κ` is the solitary wave with the speed `4κ²`. -/
private theorem limit_eq_kdvSoliton {κ : ℝ} (hκ : 0 < κ) (δ ξ t : ℝ) :
    2 * (2 * κ) ^ 2 * exp (2 * κ * ξ + δ) / (1 + exp (2 * κ * ξ + δ)) ^ 2
      = kdvSoliton (4 * κ ^ 2) (-δ / (2 * κ)) (4 * κ ^ 2 * t + ξ, t) := by
  have hs : √(4 * κ ^ 2) = 2 * κ := by
    rw [show 4 * κ ^ 2 = (2 * κ) ^ 2 by ring, sqrt_sq (by positivity)]
  have harg : √(4 * κ ^ 2) / 2 * (4 * κ ^ 2 * t + ξ - 4 * κ ^ 2 * t - -δ / (2 * κ))
      = (2 * κ * ξ + δ) / 2 := by
    rw [hs]
    field_simp
    ring
  have hc : cosh ((2 * κ * ξ + δ) / 2) ^ 2
      = (1 + exp (2 * κ * ξ + δ)) ^ 2 / (4 * exp (2 * κ * ξ + δ)) := by
    set y := (2 * κ * ξ + δ) / 2 with hy
    have e : exp (2 * κ * ξ + δ) = exp y * exp y := by
      rw [← exp_add, hy, add_halves]
    have p := exp_pos y
    rw [e, cosh_eq, exp_neg]
    field_simp
    ring
  have p := exp_pos (2 * κ * ξ + δ)
  rw [kdvSoliton]
  simp only [harg, hc]
  field_simp
  ring

private theorem hirotaExp_frame (κ δ ξ t : ℝ) :
    hirotaExp κ δ (4 * κ ^ 2 * t + ξ, t) = exp (2 * κ * ξ + δ) := by
  rw [hirotaExp]
  ring_nf

private theorem hirotaExp_other (κ κ' δ ξ t : ℝ) :
    hirotaExp κ' δ (4 * κ ^ 2 * t + ξ, t)
      = exp (8 * κ' * (κ ^ 2 - κ' ^ 2) * t + (2 * κ' * ξ + δ)) := by
  rw [hirotaExp]
  ring_nf

section Asymptotics

variable {κ₁ κ₂ : ℝ} (h1 : 0 < κ₁) (h12 : κ₁ < κ₂) (δ₁ δ₂ ξ : ℝ)
include h1 h12

private theorem coeff_pos : 0 < ((κ₁ - κ₂) / (κ₁ + κ₂)) ^ 2 :=
  pow_two_pos_of_ne_zero (div_ne_zero (sub_ne_zero.2 h12.ne) (by linarith))

/-- The phase of the other wave in the frame of the slow one grows towards the past. -/
private theorem tendsto_exp_slow (c : ℝ) :
    Tendsto (fun t => exp (8 * κ₂ * (κ₁ ^ 2 - κ₂ ^ 2) * t + c)) atBot atTop ∧
      Tendsto (fun t => exp (8 * κ₂ * (κ₁ ^ 2 - κ₂ ^ 2) * t + c)) atTop (𝓝 0) := by
  have h2 : 0 < κ₂ := h1.trans h12
  have neg : 8 * κ₂ * (κ₁ ^ 2 - κ₂ ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by nlinarith)
  exact ⟨tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ _
      (tendsto_id.const_mul_atBot_of_neg neg)),
    tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _
      (tendsto_id.const_mul_atTop_of_neg neg))⟩

private theorem tendsto_exp_fast (c : ℝ) :
    Tendsto (fun t => exp (8 * κ₁ * (κ₂ ^ 2 - κ₁ ^ 2) * t + c)) atBot (𝓝 0) ∧
      Tendsto (fun t => exp (8 * κ₁ * (κ₂ ^ 2 - κ₁ ^ 2) * t + c)) atTop atTop := by
  have pos : 0 < 8 * κ₁ * (κ₂ ^ 2 - κ₁ ^ 2) := mul_pos (by positivity) (by nlinarith)
  exact ⟨tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _
      (tendsto_id.const_mul_atBot pos)),
    tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ _
      (tendsto_id.const_mul_atTop pos))⟩

/-- **The slow wave after the collision**: in the frame that moves with the speed `4κ₁²` the
solution tends to the solitary wave at `-δ₁/(2κ₁)`. -/
theorem tendsto_twoSoliton_slow_atTop :
    Tendsto (fun t => twoSoliton κ₁ κ₂ δ₁ δ₂ (4 * κ₁ ^ 2 * t + ξ, t)) atTop
      (𝓝 (kdvSoliton (4 * κ₁ ^ 2) (-δ₁ / (2 * κ₁)) (ξ, 0))) := by
  have e := limit_eq_kdvSoliton h1 δ₁ ξ 0
  rw [mul_zero, zero_add] at e
  simp only [twoSoliton, hirotaExp_frame, hirotaExp_other κ₁ κ₂]
  exact e ▸ tendsto_hirotaProfile_zero _ _ _ (exp_pos _) (tendsto_exp_slow h1 h12 _).2

/-- **The slow wave before the collision** is at `-(δ₁ + log A)/(2κ₁)`. -/
theorem tendsto_twoSoliton_slow_atBot :
    Tendsto (fun t => twoSoliton κ₁ κ₂ δ₁ δ₂ (4 * κ₁ ^ 2 * t + ξ, t)) atBot
      (𝓝 (kdvSoliton (4 * κ₁ ^ 2)
        (-(δ₁ + log (((κ₁ - κ₂) / (κ₁ + κ₂)) ^ 2)) / (2 * κ₁)) (ξ, 0))) := by
  have A0 := coeff_pos h1 h12
  set A := ((κ₁ - κ₂) / (κ₁ + κ₂)) ^ 2 with hA
  have e := limit_eq_kdvSoliton h1 (δ₁ + log A) ξ 0
  rw [mul_zero, zero_add, ← add_assoc, exp_add _ (log A), exp_log A0, mul_comm _ A] at e
  simp only [twoSoliton, hirotaExp_frame, hirotaExp_other κ₁ κ₂, ← hA]
  exact e ▸ tendsto_hirotaProfile_atTop _ _ A0 (exp_pos _) (tendsto_exp_slow h1 h12 _).1

/-- **The fast wave before the collision** is at `-δ₂/(2κ₂)`. -/
theorem tendsto_twoSoliton_fast_atBot :
    Tendsto (fun t => twoSoliton κ₁ κ₂ δ₁ δ₂ (4 * κ₂ ^ 2 * t + ξ, t)) atBot
      (𝓝 (kdvSoliton (4 * κ₂ ^ 2) (-δ₂ / (2 * κ₂)) (ξ, 0))) := by
  have e := limit_eq_kdvSoliton (h1.trans h12) δ₂ ξ 0
  rw [mul_zero, zero_add] at e
  simp only [twoSoliton, hirotaExp_frame, hirotaExp_other κ₂ κ₁]
  simp only [hirotaProfile_swap (2 * κ₁)]
  exact e ▸ tendsto_hirotaProfile_zero _ _ _ (exp_pos _) (tendsto_exp_fast h1 h12 _).1

/-- **The fast wave after the collision** is at `-(δ₂ + log A)/(2κ₂)`. -/
theorem tendsto_twoSoliton_fast_atTop :
    Tendsto (fun t => twoSoliton κ₁ κ₂ δ₁ δ₂ (4 * κ₂ ^ 2 * t + ξ, t)) atTop
      (𝓝 (kdvSoliton (4 * κ₂ ^ 2)
        (-(δ₂ + log (((κ₁ - κ₂) / (κ₁ + κ₂)) ^ 2)) / (2 * κ₂)) (ξ, 0))) := by
  have A0 := coeff_pos h1 h12
  set A := ((κ₁ - κ₂) / (κ₁ + κ₂)) ^ 2 with hA
  have e := limit_eq_kdvSoliton (h1.trans h12) (δ₂ + log A) ξ 0
  rw [mul_zero, zero_add, ← add_assoc, exp_add _ (log A), exp_log A0, mul_comm _ A] at e
  simp only [twoSoliton, hirotaExp_frame, hirotaExp_other κ₂ κ₁, ← hA]
  simp only [hirotaProfile_swap (2 * κ₁)]
  exact e ▸ tendsto_hirotaProfile_atTop _ _ A0 (exp_pos _) (tendsto_exp_fast h1 h12 _).2

/-- **The shifts of the collision**: the positions after minus before are
`κ₂⁻¹ log ((κ₂ + κ₁)/(κ₂ - κ₁))` for the fast wave and `-κ₁⁻¹ log ((κ₂ + κ₁)/(κ₂ - κ₁))`
for the slow one. -/
theorem twoSoliton_shifts :
    let L := log ((κ₂ + κ₁) / (κ₂ - κ₁))
    let A := ((κ₁ - κ₂) / (κ₁ + κ₂)) ^ 2;
    -(δ₂ + log A) / (2 * κ₂) - -δ₂ / (2 * κ₂) = κ₂⁻¹ * L ∧
      -δ₁ / (2 * κ₁) - -(δ₁ + log A) / (2 * κ₁) = -(κ₁⁻¹ * L) ∧ 0 < L := by
  intro L A
  have h2 : 0 < κ₂ := h1.trans h12
  have d : 0 < κ₂ - κ₁ := sub_pos.2 h12
  have s : 0 < κ₂ + κ₁ := by linarith
  have e : log A = -(2 * L) := by
    have : A = (((κ₂ + κ₁) / (κ₂ - κ₁))⁻¹) ^ 2 := by
      simp only [A]
      rw [inv_div, add_comm κ₂, div_pow, div_pow, ← neg_sub κ₂, neg_sq]
    rw [this, log_pow, log_inv]
    push_cast
    ring
  refine ⟨?_, ?_, log_pos ((one_lt_div d).2 (by linarith))⟩
  · rw [e]
    field_simp
    ring
  · rw [e]
    field_simp
    ring

end Asymptotics

/-! ### The hump `6 / cosh² x` -/

/-- **The hump `6 / cosh² x` is a state with two solitons**, `κ = 1` and `κ = 2`: its solution
breaks up into two solitary waves with the speeds `4` and `16`. -/
theorem twoSoliton_hump (x : ℝ) : twoSoliton 1 2 (log 3) (log 3) (x, 0) = 6 / cosh x ^ 2 := by
  have e1 : hirotaExp 1 (log 3) (x, 0) = 3 * exp x ^ 2 := by
    rw [hirotaExp, show 2 * 1 * x - 8 * 1 ^ 3 * (0 : ℝ) + log 3 = x + x + log 3 by ring,
      exp_add, exp_add, exp_log (by norm_num : (0 : ℝ) < 3)]
    ring
  have e2 : hirotaExp 2 (log 3) (x, 0) = 3 * exp x ^ 4 := by
    rw [hirotaExp, show 2 * 2 * x - 8 * 2 ^ 3 * (0 : ℝ) + log 3 = x + x + x + x + log 3 by ring,
      exp_add, exp_add, exp_add, exp_add, exp_log (by norm_num : (0 : ℝ) < 3)]
    ring
  have p := exp_pos x
  set y := exp x with hy
  have den : 1 + 3 * y ^ 2 + 3 * y ^ 4 + ((1 - 2) / (1 + 2)) ^ 2 * (3 * y ^ 2 * (3 * y ^ 4))
      = (1 + y ^ 2) ^ 3 := by ring
  have c : cosh x = (1 + y ^ 2) / (2 * y) := by
    rw [cosh_eq, exp_neg, ← hy]
    field_simp
    ring
  have q : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
  rw [twoSoliton, e1, e2, hirotaProfile, den, c]
  field_simp
  ring

end PhysicsMath.ClassicalFieldTheory.KortewegDeVries
