module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Why crystals are soft: the ideal strength, and the chain of Frenkel and Kontorova

To slide one plane of atoms over the next as a whole takes the stress `mu b/(2πd)` (Frenkel),
a sizeable fraction of the shear modulus: far more than real crystals need. They yield because the
slip moves as a dislocation. The chain of Frenkel and Kontorova, atoms joined by springs in a
periodic potential, is in the continuum limit `φ_tt - φ_xx + sin φ = 0`. A dislocation is its
kink: it behaves like a relativistic particle of mass `8`, which costs nothing to displace.

## Physical assumptions
- **Frenkel's estimate** (a model): the stress that slides two planes of atoms of the distance `d`
  by `x` is `τ_max sin(2πx/b)`, with the slope `mu/d` of linear elasticity at `x = 0`.
- **The chain of Frenkel and Kontorova** (an input that describes the system), in the continuum
  limit and in units of the spacing, stiffness and potential: the equation
  `φ_tt - φ_xx + sin φ = 0` with the energy `∫ (φ_t²/2 + φ_x²/2 + 1 - cos φ) dx`.

## Main definitions
- `idealStrength mu b d = mu b/(2πd)`
- `IsSineGordon φ`, `chainEnergy φ π`, `kinkProfile u = 4 arctan eᵘ`

## Main results
- `eq_idealStrength_of_hasDerivAt`: Frenkel's estimate
- `isSineGordon_kink`: the moving kink `4 arctan e^{γ(x - vt)}` solves the equation
- `chainEnergy_kink`: its energy is `8γ`
- `eight_le_chainEnergy`: every configuration from `0` to `2π` has at least the energy `8`
- `chainEnergy_eq_eight_iff`: with equality exactly for the kinks at rest, at any place

## Not covered
The discreteness of the chain, which makes a kink feel a periodic barrier (Peierls and Nabarro).
Collisions of kinks and the breather are in `ClassicalFieldTheory/Solitons/`, a chain with a misfit
in `CondensedMatter/ChargeDensityWaves/Commensurability.lean`.

## References
- J. Frenkel, *Zur Theorie der Elastizitätsgrenze und der Festigkeit kristallinischer Körper*,
  Z. Phys. **37**, 572 (1926)
- G. I. Taylor, *The Mechanism of Plastic Deformation of Crystals. Part I. Theoretical*,
  Proc. R. Soc. Lond. A **145**, 362 (1934)
- E. Orowan, *Zur Kristallplastizität. III*, Z. Phys. **89**, 634 (1934)
- M. Polanyi, *Über eine Art Gitterstörung, die einen Kristall plastisch machen könnte*,
  Z. Phys. **89**, 660 (1934)
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace PhysicsMath.Elasticity.Dislocations

variable {mu b d τ v u x₀ : ℝ} {φ ψ : ℝ → ℝ}

/-- **Frenkel's ideal strength** `mu b/(2πd)` of a crystal with the shear modulus `mu`, the atomic
spacing `b` along the slip and the distance `d` of the planes. -/
noncomputable def idealStrength (mu b d : ℝ) : ℝ := mu * b / (2 * π * d)

/-- If the stress `τ_max sin(2πx/b)` has the slope `mu/d` of Hooke's law at `x = 0`, then `τ_max`
is the ideal strength. -/
theorem eq_idealStrength_of_hasDerivAt (hb : b ≠ 0)
    (h : HasDerivAt (fun x => τ * sin (2 * π * x / b)) (mu / d) 0) : τ = idealStrength mu b d := by
  have h1 : HasDerivAt (fun x => τ * sin (2 * π * x / b)) (τ * (2 * π / b)) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * π)).div_const b).sin).const_mul τ
    simpa using this
  have h2 := h1.unique h
  have hπ := pi_ne_zero
  rw [idealStrength, mul_comm (2 * π), ← div_div, ← div_mul_eq_mul_div, ← h2]
  field_simp

/-- The chain in the continuum limit: `φ_tt - φ_xx + sin φ = 0` for the displacement `φ(t, x)`,
in units of `2π` per period of the potential. -/
structure IsSineGordon (φ : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 (Function.uncurry φ)
  /-- Inertia, the springs and the periodic potential balance. -/
  eq : ∀ t x, deriv (deriv fun s => φ s x) t - deriv (deriv (φ t)) x + sin (φ t x) = 0

/-- The density of energy of a configuration `φ` with the velocity `π'`. -/
noncomputable def chainDensity (φ π' : ℝ → ℝ) (x : ℝ) : ℝ :=
  π' x ^ 2 / 2 + deriv φ x ^ 2 / 2 + (1 - cos (φ x))

/-- The energy of a configuration of the chain. It is meaningful if the density is integrable: the
Lean integral of a non-integrable function is zero. -/
noncomputable def chainEnergy (φ π' : ℝ → ℝ) : ℝ := ∫ x, chainDensity φ π' x

/-- A configuration of finite energy that carries one dislocation: the chain is shifted by one
period at `+∞` against `-∞`. -/
structure IsKinkConfiguration (φ π' : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 φ
  continuous_velocity : Continuous π'
  tendsto_atBot : Tendsto φ atBot (𝓝 0)
  tendsto_atTop : Tendsto φ atTop (𝓝 (2 * π))
  integrable : Integrable (chainDensity φ π')

/-- The **kink** `4 arctan eᵘ`, which goes from `0` to `2π`. -/
noncomputable def kinkProfile (u : ℝ) : ℝ := 4 * arctan (exp u)

/-- `K' = 2 / cosh u`. -/
theorem hasDerivAt_kinkProfile (u : ℝ) : HasDerivAt kinkProfile (2 / cosh u) u := by
  refine (((hasDerivAt_exp u).arctan).const_mul 4).congr_deriv ?_
  rw [cosh_eq, exp_neg]
  have h1 := exp_pos u
  have h2 : (0 : ℝ) < 1 + exp u ^ 2 := by positivity
  field_simp
  ring

/-- `sin (K/2) = 1 / cosh u`. -/
theorem sin_kinkProfile_half (u : ℝ) : sin (kinkProfile u / 2) = 1 / cosh u := by
  have h : kinkProfile u / 2 = 2 * arctan (exp u) := by
    unfold kinkProfile
    ring
  have h1 : (0 : ℝ) < 1 + exp u ^ 2 := by positivity
  have h2 : √(1 + exp u ^ 2) ^ 2 = 1 + exp u ^ 2 := sq_sqrt h1.le
  have h3 : √(1 + exp u ^ 2) ≠ 0 := (sqrt_pos.2 h1).ne'
  have h4 := exp_pos u
  rw [h, sin_two_mul, sin_arctan, cos_arctan, cosh_eq, exp_neg]
  field_simp
  linear_combination -h2

/-- The kink obeys the first-order equation `K' = 2 sin (K/2)`. -/
theorem deriv_kinkProfile : deriv kinkProfile = fun u => 2 * sin (kinkProfile u / 2) := by
  funext u
  rw [(hasDerivAt_kinkProfile u).deriv, sin_kinkProfile_half, mul_one_div]

private theorem hasDerivAt_deriv_kinkProfile (u : ℝ) :
    HasDerivAt (deriv kinkProfile) (sin (kinkProfile u)) u := by
  have h := (((hasDerivAt_kinkProfile u).div_const 2).sin).const_mul 2
  rw [deriv_kinkProfile]
  refine h.congr_deriv ?_
  have h1 : sin (kinkProfile u) = 2 * sin (kinkProfile u / 2) * cos (kinkProfile u / 2) := by
    rw [← sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  rw [h1, sin_kinkProfile_half]
  ring

theorem contDiff_kinkProfile : ContDiff ℝ 2 kinkProfile := by
  unfold kinkProfile
  exact contDiff_const.mul (contDiff_exp.arctan)

/-- The kink starts at `0`. -/
theorem tendsto_kinkProfile_atBot : Tendsto kinkProfile atBot (𝓝 0) := by
  have h := ((continuous_arctan.tendsto 0).comp tendsto_exp_atBot).const_mul 4
  rwa [arctan_zero, mul_zero] at h

/-- The kink ends at `2π`. -/
theorem tendsto_kinkProfile_atTop : Tendsto kinkProfile atTop (𝓝 (2 * π)) := by
  have h := ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    tendsto_exp_atTop).const_mul 4
  rwa [show 4 * (π / 2) = 2 * π by ring] at h

private theorem hasDerivAt_shifted (g γ c u : ℝ) :
    HasDerivAt (fun x => γ * (x - c)) γ u ∧ HasDerivAt (fun t => γ * (u - g * t)) (-(γ * g)) c := by
  constructor
  · simpa using ((hasDerivAt_id u).sub_const c).const_mul γ
  · simpa using (((hasDerivAt_id c).const_mul g).const_sub u).const_mul γ

/-- **The moving kink** `4 arctan e^{γ(x - vt)}` with `γ = 1/√(1 - v²)` solves the equation of the
chain for every speed `|v| < 1`. -/
theorem isSineGordon_kink (hv : v ^ 2 < 1) :
    IsSineGordon fun t x => kinkProfile ((√(1 - v ^ 2))⁻¹ * (x - v * t)) := by
  set γ := (√(1 - v ^ 2))⁻¹ with hγ
  have hγ2 : γ ^ 2 * (1 - v ^ 2) = 1 := by
    rw [hγ, inv_pow, sq_sqrt (sub_pos.2 hv).le, inv_mul_cancel₀ (sub_pos.2 hv).ne']
  have hK : ∀ u, HasDerivAt kinkProfile (deriv kinkProfile u) u := fun u =>
    (contDiff_kinkProfile.differentiable two_ne_zero u).hasDerivAt
  constructor
  · exact contDiff_kinkProfile.comp (contDiff_const.mul
      (contDiff_snd.sub (contDiff_const.mul contDiff_fst)))
  intro t x
  have ht : ∀ s, HasDerivAt (fun s => γ * (x - v * s)) (-(γ * v)) s := fun s =>
    (hasDerivAt_shifted v γ s x).2
  have hx : ∀ y, HasDerivAt (fun y => γ * (y - v * t)) γ y := fun y =>
    (hasDerivAt_shifted v γ (v * t) y).1
  have h1 : deriv (fun s => kinkProfile (γ * (x - v * s)))
      = fun s => deriv kinkProfile (γ * (x - v * s)) * -(γ * v) :=
    funext fun s => ((hK _).comp s (ht s)).deriv
  have h2 : deriv (fun y => kinkProfile (γ * (y - v * t)))
      = fun y => deriv kinkProfile (γ * (y - v * t)) * γ :=
    funext fun y => ((hK _).comp y (hx y)).deriv
  have h3 := (((hasDerivAt_deriv_kinkProfile _).comp t (ht t)).mul_const (-(γ * v))).deriv
  have h4 := (((hasDerivAt_deriv_kinkProfile _).comp x (hx x)).mul_const γ).deriv
  simp only [Function.comp_def] at h3 h4
  rw [h1, h2, h3, h4]
  linear_combination -(sin (kinkProfile (γ * (x - v * t)))) * hγ2

private theorem integrable_sq_deriv_kinkProfile :
    Integrable fun u => deriv kinkProfile u ^ 2 := by
  have hc : Continuous (deriv kinkProfile) :=
    contDiff_kinkProfile.continuous_deriv one_le_two
  refine (integrable_inv_one_add_sq.const_mul 4).mono' (hc.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  have h1 : 1 + u ^ 2 ≤ cosh u ^ 2 := by
    have h2 : |u / 2| ≤ |sinh (u / 2)| := by
      rw [abs_sinh]
      exact self_le_sinh_iff.2 (abs_nonneg _)
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, sq_abs] at h3
    have h4 : cosh u = 1 + 2 * sinh (u / 2) ^ 2 := by
      have := cosh_two_mul (u / 2)
      rw [mul_div_cancel₀ _ two_ne_zero, cosh_sq] at this
      linear_combination this
    nlinarith [sq_nonneg (sinh (u / 2)), sq_nonneg u]
  rw [(hasDerivAt_kinkProfile u).deriv, Real.norm_of_nonneg (sq_nonneg _), div_pow,
    ← div_eq_mul_inv]
  norm_num
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h1

/-- The derivative of `-4 cos (φ/2)`. -/
private theorem hasDerivAt_neg_four_cos (hφ : ContDiff ℝ 1 φ) (x : ℝ) :
    HasDerivAt (fun x => -4 * cos (φ x / 2)) (2 * sin (φ x / 2) * deriv φ x) x := by
  have h := ((((hφ.differentiable one_ne_zero x).hasDerivAt).div_const 2).cos).const_mul (-4)
  refine h.congr_deriv ?_
  ring

/-- `1 - cos t = 2 sin² (t/2)`. -/
private theorem one_sub_cos_eq (t : ℝ) : 1 - cos t = 2 * sin (t / 2) ^ 2 := by
  rw [sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
  ring

/-- The completion of the square: the integral of `2 sin (φ/2) φ'` is `8`, and the rest of the
density is a sum of squares. -/
private theorem chainEnergy_eq_add_eight {π' : ℝ → ℝ} (h : IsKinkConfiguration φ π') :
    Integrable (fun x => π' x ^ 2 / 2 + (deriv φ x - 2 * sin (φ x / 2)) ^ 2 / 2)
      ∧ chainEnergy φ π'
        = (∫ x, (π' x ^ 2 / 2 + (deriv φ x - 2 * sin (φ x / 2)) ^ 2 / 2)) + 8 := by
  have hc : Continuous φ := h.contDiff.continuous
  have hc' : Continuous (deriv φ) := h.contDiff.continuous_deriv le_rfl
  have hsplit : ∀ x, chainDensity φ π' x
      = (π' x ^ 2 / 2 + (deriv φ x - 2 * sin (φ x / 2)) ^ 2 / 2)
        + 2 * sin (φ x / 2) * deriv φ x := by
    intro x
    rw [chainDensity, one_sub_cos_eq]
    ring
  have hcross : Integrable fun x => 2 * sin (φ x / 2) * deriv φ x := by
    refine h.integrable.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_le, chainDensity, one_sub_cos_eq]
    constructor
    · nlinarith [sq_nonneg (deriv φ x + 2 * sin (φ x / 2)), sq_nonneg (π' x)]
    · nlinarith [sq_nonneg (deriv φ x - 2 * sin (φ x / 2)), sq_nonneg (π' x)]
  have hsq : Integrable fun x => π' x ^ 2 / 2 + (deriv φ x - 2 * sin (φ x / 2)) ^ 2 / 2 :=
    (h.integrable.sub hcross).congr (Eventually.of_forall fun x => by
      simp only [Pi.sub_apply, hsplit x, add_sub_cancel_right])
  have h8 : ∫ x, 2 * sin (φ x / 2) * deriv φ x = 8 := by
    have hlim : ∀ (l : Filter ℝ) (a : ℝ), Tendsto φ l (𝓝 a) →
        Tendsto (fun x => -4 * cos (φ x / 2)) l (𝓝 (-4 * cos (a / 2))) := fun l a ha =>
      ((continuous_cos.tendsto _).comp (ha.div_const 2)).const_mul _
    rw [integral_of_hasDerivAt_of_tendsto (hasDerivAt_neg_four_cos h.contDiff) hcross
      (hlim _ _ h.tendsto_atBot) (hlim _ _ h.tendsto_atTop), zero_div, cos_zero,
      mul_div_cancel_left₀ _ two_ne_zero, cos_pi]
    ring
  refine ⟨hsq, ?_⟩
  unfold chainEnergy
  simp only [hsplit]
  rw [integral_add hsq hcross, h8]

/-- **The smallest energy of a dislocation**: every configuration that goes from `0` to `2π` has
at least the energy `8`. -/
theorem eight_le_chainEnergy {π' : ℝ → ℝ} (h : IsKinkConfiguration φ π') :
    8 ≤ chainEnergy φ π' := by
  rw [(chainEnergy_eq_add_eight h).2]
  exact le_add_of_nonneg_left (integral_nonneg fun x => by positivity)

/-- The kink at rest at `x₀`, and its translates, are configurations of finite energy. -/
theorem isKinkConfiguration_kink (x₀ : ℝ) :
    IsKinkConfiguration (fun x => kinkProfile (x - x₀)) fun _ => 0 := by
  have hd : ∀ x, deriv (fun x => kinkProfile (x - x₀)) x = deriv kinkProfile (x - x₀) := fun x =>
    deriv_comp_sub_const kinkProfile x₀ x
  refine ⟨(contDiff_kinkProfile.of_le one_le_two).comp (contDiff_id.sub contDiff_const),
    continuous_const, tendsto_kinkProfile_atBot.comp (tendsto_atBot_add_const_right _ _ tendsto_id),
    tendsto_kinkProfile_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id), ?_⟩
  refine (integrable_sq_deriv_kinkProfile.comp_sub_right x₀).congr
    (Eventually.of_forall fun x => ?_)
  rw [chainDensity, hd, one_sub_cos_eq, deriv_kinkProfile]
  ring

/-- **Equality holds exactly for the kinks at rest**: the dislocation can be anywhere. -/
theorem chainEnergy_eq_eight_iff {π' : ℝ → ℝ} (h : IsKinkConfiguration φ π') :
    chainEnergy φ π' = 8 ↔ π' = 0 ∧ ∃ x₀, φ = fun x => kinkProfile (x - x₀) := by
  have hc : Continuous φ := h.contDiff.continuous
  have hc' : Continuous (deriv φ) := h.contDiff.continuous_deriv le_rfl
  have hv := h.continuous_velocity
  obtain ⟨hint, heq⟩ := chainEnergy_eq_add_eight h
  rw [heq, add_eq_right]
  constructor
  · intro h0
    have hcont : Continuous fun x => π' x ^ 2 / 2 + (deriv φ x - 2 * sin (φ x / 2)) ^ 2 / 2 := by
      fun_prop
    have hz := (hcont.ae_eq_iff_eq volume continuous_const).1
      ((integral_eq_zero_iff_of_nonneg (fun x => by positivity) hint).1 h0)
    have hz' : ∀ x, π' x = 0 ∧ deriv φ x = 2 * sin (φ x / 2) := by
      intro x
      have h1 : π' x ^ 2 / 2 + (deriv φ x - 2 * sin (φ x / 2)) ^ 2 / 2 = 0 := congrFun hz x
      have h2 := sq_nonneg (π' x)
      have h3 := sq_nonneg (deriv φ x - 2 * sin (φ x / 2))
      exact ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
        sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))⟩
    refine ⟨funext fun x => (hz' x).1, ?_⟩
    -- the configuration passes through `π` somewhere
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, φ x₀ = π := by
      have h1 : ∀ᶠ x in atBot, φ x < π := h.tendsto_atBot.eventually (gt_mem_nhds pi_pos)
      have h2 : ∀ᶠ x in atTop, π < φ x :=
        h.tendsto_atTop.eventually (lt_mem_nhds (by linarith [pi_pos]))
      obtain ⟨a, ha⟩ := h1.exists
      obtain ⟨c, hc1⟩ := h2.exists
      exact intermediate_value_univ a c hc ⟨ha.le, hc1.le⟩
    refine ⟨x₀, ?_⟩
    have hlip : LipschitzWith 1 fun y : ℝ => 2 * sin (y / 2) := by
      refine lipschitzWith_of_nnNorm_deriv_le (by fun_prop) fun y => ?_
      have h1 : HasDerivAt (fun y : ℝ => 2 * sin (y / 2)) (cos (y / 2)) y := by
        refine ((((hasDerivAt_id y).div_const 2).sin).const_mul 2).congr_deriv ?_
        simp only [id]
        ring
      rw [h1.deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
      exact abs_cos_le_one _
    refine ODE_solution_unique_univ (v := fun _ y => 2 * sin (y / 2)) (s := fun _ => univ)
      (t₀ := x₀) (K := 1) (fun _ => hlip.lipschitzOnWith) (fun x => ⟨?_, mem_univ _⟩)
      (fun x => ⟨?_, mem_univ _⟩) ?_
    · rw [← (hz' x).2]
      exact (h.contDiff.differentiable one_ne_zero x).hasDerivAt
    · have h1 := (hasDerivAt_kinkProfile (x - x₀)).comp_sub_const x x₀
      refine h1.congr_deriv ?_
      rw [sin_kinkProfile_half, mul_one_div]
    · simp only [sub_self, hx₀, kinkProfile, exp_zero, arctan_one]
      ring
  · rintro ⟨hπ, x₀, hφ⟩
    have h1 : ∀ x, π' x ^ 2 / 2 + (deriv φ x - 2 * sin (φ x / 2)) ^ 2 / 2 = 0 := by
      intro x
      have h2 : deriv φ x = 2 * sin (φ x / 2) := by
        rw [hφ, deriv_comp_sub_const kinkProfile x₀ x, deriv_kinkProfile]
      rw [hπ, h2]
      simp
    simp only [h1, integral_zero]

/-- **The energy of a moving kink** is `8γ`: that of a relativistic particle of mass `8`, with the
speed of sound of the chain as the speed of light. -/
theorem chainEnergy_kink (hv : v ^ 2 < 1) (t : ℝ) :
    chainEnergy (fun x => kinkProfile ((√(1 - v ^ 2))⁻¹ * (x - v * t)))
        (fun x => deriv (fun s => kinkProfile ((√(1 - v ^ 2))⁻¹ * (x - v * s))) t)
      = 8 * (√(1 - v ^ 2))⁻¹ := by
  set γ := (√(1 - v ^ 2))⁻¹ with hγ
  have hγ0 : 0 < γ := inv_pos.2 (sqrt_pos.2 (sub_pos.2 hv))
  have hγ2 : γ ^ 2 * (1 - v ^ 2) = 1 := by
    rw [hγ, inv_pow, sq_sqrt (sub_pos.2 hv).le, inv_mul_cancel₀ (sub_pos.2 hv).ne']
  have hK : ∀ u, HasDerivAt kinkProfile (deriv kinkProfile u) u := fun u =>
    (contDiff_kinkProfile.differentiable two_ne_zero u).hasDerivAt
  have hdens : ∀ x, chainDensity (fun x => kinkProfile (γ * (x - v * t)))
      (fun x => deriv (fun s => kinkProfile (γ * (x - v * s))) t) x
      = γ ^ 2 * deriv kinkProfile (γ * (x - v * t)) ^ 2 := by
    intro x
    have ht := ((hK _).comp t (hasDerivAt_shifted v γ t x).2).deriv
    have hx := ((hK _).comp x (hasDerivAt_shifted v γ (v * t) x).1).deriv
    simp only [Function.comp_def] at ht hx
    have h1 : 1 - cos (kinkProfile (γ * (x - v * t)))
        = deriv kinkProfile (γ * (x - v * t)) ^ 2 / 2 := by
      rw [one_sub_cos_eq, deriv_kinkProfile]
      ring
    rw [chainDensity, ht, hx, h1]
    linear_combination -(deriv kinkProfile (γ * (x - v * t)) ^ 2 / 2) * hγ2
  have h8 : ∫ u, deriv kinkProfile u ^ 2 = 8 := by
    have h := (chainEnergy_eq_add_eight (isKinkConfiguration_kink 0)).2
    have h0 := (chainEnergy_eq_eight_iff (isKinkConfiguration_kink 0)).2 ⟨rfl, 0, rfl⟩
    rw [← h0]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [chainDensity, sub_zero, one_sub_cos_eq, deriv_kinkProfile]
    ring
  unfold chainEnergy
  simp only [hdens]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun x => deriv kinkProfile (γ * x) ^ 2) (v * t)]
  rw [Measure.integral_comp_mul_left (fun u => deriv kinkProfile u ^ 2), h8, abs_inv,
    abs_of_pos hγ0, smul_eq_mul]
  field_simp

end PhysicsMath.Elasticity.Dislocations
