module

public import PhysicsMath.Mathematics.ShiftedRadialLog
public import PhysicsMath.Mathematics.TwoDenominators
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Contractions
public import PhysicsMath.ParticlePhysics.VacuumPolarization.Loop

/-!
# The self-energy of the electron at one loop

An electron of momentum `p` emits a photon and absorbs it again. With Feynman's rules in
Feynman's gauge this adds to the operator `p̸ - m` of the Dirac equation the matrix `-Σ(p)` with

`Σ(p) = -i e² ∫d⁴k/(2π)⁴ γ^μ (k̸ + m) γ_μ [1/(D₁ D₃(M)) - 1/(D₁ D₃(Λ))]`,

`D₁ = k² - m² + iε`, `D₃(M) = (k - p)² - M² + iε`. Here `M` is the mass of the photon and `Λ` the
heavy mass of the regulator of Pauli and Villars. The integral is **first over `k⁰`, then over the
space part** of `k`. Both converge absolutely, for every real four-momentum `p`. The limit
`ε → 0+` is

`Σ(p) = (α/2π) ∫₀¹ dx (2m - x p̸) log(Δ_Λ/Δ_M)`, `Δ_M = (1-x) m² + x M² - x (1-x) p²`,

below the threshold `p² < (m + M)²` and on the mass shell `p² = m²`.

## Physical assumptions
The amplitude above (Feynman's rules of quantum electrodynamics), the regularization of Pauli and
Villars and the order of the integrals are inputs that describe the interaction; no postulate is
added. `ħ = c = 1`, signature `(+, -, -, -)`, `α = e²/4π`.

## Main definitions
- `selfEnergy γ e m M Λ ε p`: the iterated integral, a matrix
- `selfEnergyDelta m M p² x = Δ_M`
- `selfEnergyScalar`, `selfEnergyVector`, `selfEnergyLimit`: the limit `ε → 0+`,
  `Σ = A(p²) - B(p²) p̸`

## Main results
- `integrable_selfEnergy_energy`, `integrable_selfEnergy_space`: the two integrals converge
  absolutely
- `selfEnergy_eq`: the value at finite `ε`, with the complex logarithm
- `tendsto_selfEnergy_apply`: **the limit `ε → 0+`**

## Not covered
The derivation of the amplitude from the quantized fields; momenta above the threshold, where
`Σ` has an imaginary part.

## References
- R. P. Feynman, *Space-Time Approach to Quantum Electrodynamics*, Phys. Rev. 76, 769 (1949)
- W. Pauli, F. Villars, *On the Invariant Regularization in Relativistic Quantum Theory*,
  Rev. Mod. Phys. 21, 434 (1949)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ElectronSelfEnergy

open Matrix Complex MeasureTheory Set Filter PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.RadiativeCorrections
  PhysicsMath.ParticlePhysics.VacuumPolarization
open scoped Real Topology

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-! ### The amplitude -/

/-- The two propagators with the subtraction of Pauli and Villars,
`1/(D₁ D₃(M)) - 1/(D₁ D₃(Λ))`. -/
noncomputable def selfEnergyDenominators (m M Λ ε : ℝ) (p k : FourVector) : ℂ :=
  (propagatorDenom m ε k * propagatorDenom M ε (k - p))⁻¹
    - (propagatorDenom m ε k * propagatorDenom Λ ε (k - p))⁻¹

/-- The integrand `γ^μ (k̸ + m) γ_μ [1/(D₁D₃(M)) - 1/(D₁D₃(Λ))]`. -/
noncomputable def selfEnergyIntegrand (γ : Fin 4 → Matrix n n ℂ) (m M Λ ε : ℝ)
    (p k : FourVector) : Matrix n n ℂ :=
  selfEnergyDenominators m M Λ ε p k • gammaContract γ (slash γ k + (m : ℂ) • 1)

/-- **The self-energy of the electron** `Σ(p)` at one loop: the integral first over the energy
`k⁰`, then over the space part of `k`. Both converge absolutely, see
`integrable_selfEnergy_energy` and `integrable_selfEnergy_space`. -/
noncomputable def selfEnergy (γ : Fin 4 → Matrix n n ℂ) (e m M Λ ε : ℝ) (p : FourVector) :
    Matrix n n ℂ :=
  Matrix.of fun i j => -(I * (e : ℂ) ^ 2 / (2 * π) ^ 4)
    * ∫ k : Momentum, ∫ t : ℝ, selfEnergyIntegrand γ m M Λ ε p (timeSpace t k) i j

/-- `Δ = (1-x) m² + x M² - x (1-x) p²`, the mass in the combined denominator. -/
def selfEnergyDelta (m M p2 x : ℝ) : ℝ := (1 - x) * m ^ 2 + x * M ^ 2 - x * (1 - x) * p2

theorem continuous_selfEnergyDelta (m M p2 : ℝ) : Continuous (selfEnergyDelta m M p2) := by
  unfold selfEnergyDelta
  fun_prop

/-- `log(Δ_Λ - iε) - log(Δ_M - iε)`. -/
noncomputable def selfEnergyLogEps (m M Λ ε p2 x : ℝ) : ℂ :=
  Complex.log ((selfEnergyDelta m Λ p2 x : ℂ) - ε * I)
    - Complex.log ((selfEnergyDelta m M p2 x : ℂ) - ε * I)

theorem continuous_selfEnergyLogEps (m M Λ p2 : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (selfEnergyLogEps m M Λ ε p2) := by
  have h : ∀ M', Continuous fun x =>
      Complex.log ((selfEnergyDelta m M' p2 x : ℂ) - ε * I) := fun M' =>
    Continuous.clog ((continuous_ofReal.comp (continuous_selfEnergyDelta m M' p2)).sub
      continuous_const) fun x => ofReal_sub_mul_I_mem_slitPlane _ hε
  exact (h Λ).sub (h M)

/-! ### The integral of a numerator that is linear in `k` -/

/-- The numerator `c + b_α k^α`. -/
private noncomputable def linearNumerator (c : ℂ) (b : Fin 4 → ℂ) (k : FourVector) : ℂ :=
  c + ∑ α, b α * k α

section linear

variable (c : ℂ) (b : Fin 4 → ℂ) (m M Λ : ℝ) {ε : ℝ} (p : FourVector)

/-- The part of the numerator at the shifted momentum that is linear in `l = 𝐤 - x 𝐩`. -/
private noncomputable def spaceLinear (b : Fin 4 → ℂ) (l : Momentum) : ℂ :=
  ∑ i : Fin 3, b i.succ * l i

private theorem linearNumerator_timeSpace (x t : ℝ) (k : Momentum) :
    linearNumerator c b (timeSpace t k)
      = linearNumerator c b (x • p) + spaceLinear b (k - x • spaceOf p)
        + b 0 * ((t - x * p 0 : ℝ) : ℂ) := by
  simp only [linearNumerator, spaceLinear, Fin.sum_univ_four, Fin.sum_univ_three,
    show (Fin.succ 0 : Fin 4) = 1 from rfl, show (Fin.succ 1 : Fin 4) = 2 from rfl,
    show (Fin.succ 2 : Fin 4) = 3 from rfl, timeSpace, spaceOf, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, PiLp.sub_apply,
    PiLp.smul_apply]
  push_cast
  ring

/-- Feynman's parameter: `x D₃ + (1-x) D₁ = (k⁰ - x p⁰)² - (|𝐤 - x 𝐩|² + Δ - iε)`. -/
private theorem combined_selfEnergy_denom (m M ε x t : ℝ) (p : FourVector) (k : Momentum) :
    (x : ℂ) * propagatorDenom M ε (timeSpace t k - p)
        + (1 - x) * propagatorDenom m ε (timeSpace t k)
      = (((t - x * p 0 : ℝ)) : ℂ) ^ 2
        - shellShift (selfEnergyDelta m M (minkowski p p) x) ε (k - x • spaceOf p) := by
  have e : timeSpace t k - x • p = timeSpace (t - x * p 0) (k - x • spaceOf p) := by
    funext α
    fin_cases α <;> simp [timeSpace, spaceOf]
  have key : x * (minkowski (timeSpace t k - p) (timeSpace t k - p) - M ^ 2)
      + (1 - x) * (minkowski (timeSpace t k) (timeSpace t k) - m ^ 2)
      = (t - x * p 0) ^ 2
        - (‖k - x • spaceOf p‖ ^ 2 + selfEnergyDelta m M (minkowski p p) x) := by
    have h1 : (t - x * p 0) ^ 2 - ‖k - x • spaceOf p‖ ^ 2
        = minkowski (timeSpace t k - x • p) (timeSpace t k - x • p) := by
      rw [e, minkowski_timeSpace_self]
    have s := minkowski_comm p (timeSpace t k)
    rw [← sub_sub, h1]
    simp only [selfEnergyDelta, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, s]
    ring
  have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
  simp only [propagatorDenom, shellShift]
  push_cast at keyC ⊢
  linear_combination keyC

private theorem shellShift_im_neg (Δ : ℝ) (hε : 0 < ε) (l : Momentum) :
    (shellShift Δ ε l).im < 0 := by
  rw [shellShift, sub_im, ofReal_im, mul_I_im, ofReal_re, zero_sub]
  exact neg_neg_of_pos hε

/-- The numerator times the square of the combined denominator, over `k⁰` and the parameter. -/
private theorem integrable_combined (hε : 0 < ε) (k : Momentum) (M' : ℝ) :
    Integrable (fun w : ℝ × ℝ => linearNumerator c b (timeSpace w.1 k)
      * (((((w.1 - w.2 * p 0 : ℝ)) : ℂ) ^ 2
          - shellShift (selfEnergyDelta m M' (minkowski p p) w.2) ε
              (k - w.2 • spaceOf p))⁻¹) ^ 2)
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  set u : ℝ → ℝ := fun x => ‖k - x • spaceOf p‖ ^ 2 + selfEnergyDelta m M' (minkowski p p) x
    with hu
  have huc : Continuous u := by
    unfold u selfEnergyDelta
    fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    huc.continuousOn
  set K : ℝ := max ((2 * B + 2) / ε) 2 * (2 + 2 * |p 0| ^ 2) with hK
  set A : ℝ := ‖linearNumerator c b (timeSpace 0 k)‖ + ‖b 0‖ with hA
  have hN : ∀ t : ℝ, linearNumerator c b (timeSpace t k)
      = linearNumerator c b (timeSpace 0 k) + b 0 * t := by
    intro t
    simp only [linearNumerator, Fin.sum_univ_four, timeSpace, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, ofReal_zero]
    ring
  have hmeas : Continuous fun w : ℝ × ℝ => linearNumerator c b (timeSpace w.1 k)
      * (((((w.1 - w.2 * p 0 : ℝ)) : ℂ) ^ 2 - ((u w.2 : ℂ) - ε * I))⁻¹) ^ 2 := by
    refine Continuous.mul ?_ (Continuous.pow (Continuous.inv₀ (by fun_prop) fun w h0 => ?_) 2)
    · have e : (fun w : ℝ × ℝ => linearNumerator c b (timeSpace w.1 k))
          = fun w => linearNumerator c b (timeSpace 0 k) + b 0 * w.1 := funext fun w => hN _
      rw [e]
      fun_prop
    · have := congrArg Complex.im h0
      simp only [sub_im, ← ofReal_pow, ofReal_im, mul_I_im, ofReal_re, zero_sub, zero_im] at this
      linarith
  have hbound : Integrable (fun w : ℝ × ℝ => A * K ^ 2 * (1 + w.1 ^ 2)⁻¹ * 1)
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    (integrable_inv_one_add_sq.const_mul _).mul_prod (integrable_const 1)
  refine hbound.mono' hmeas.aestronglyMeasurable ?_
  have hae : ∀ᵐ w : ℝ × ℝ ∂volume.prod (volume.restrict (Ioc (0 : ℝ) 1)),
      w.2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hae] with w hw
  obtain ⟨t, x⟩ := w
  dsimp only at hw ⊢
  have hx : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hw
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hxp : ‖-(x * p 0)‖ ≤ |p 0| := by
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hx.2
  have hD : 1 + t ^ 2 ≤ K * ‖((t - x * p 0 : ℝ) : ℂ) ^ 2 - ((u x : ℂ) - ε * I)‖ := by
    have h2 := one_add_sq_norm_le_mul (v := t) hxp
    simp only [← sub_eq_add_neg, Real.norm_eq_abs, sq_abs] at h2
    have h3 := one_add_sq_le_mul_norm_sq_sub (t := t - x * p 0) (u := u x)
      ((le_abs_self _).trans (hB x hx)) hε
    calc 1 + t ^ 2 ≤ (2 + 2 * |p 0| ^ 2) * (1 + (t - x * p 0) ^ 2) := by
          simpa only [sq_abs] using h2
      _ ≤ (2 + 2 * |p 0| ^ 2) * (max ((2 * B + 2) / ε) 2
            * ‖((t - x * p 0 : ℝ) : ℂ) ^ 2 - ((u x : ℂ) - ε * I)‖) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by rw [hK]; ring
  have hK0 : 0 < K := mul_pos (two_pos.trans_le (le_max_right _ _)) (by positivity)
  have hNb : ‖linearNumerator c b (timeSpace t k)‖ ≤ A * (1 + t ^ 2) := by
    rw [hN]
    have ht : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs, hA, add_mul]
    exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) (by nlinarith))
      (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  have hz : ‖(((t - x * p 0 : ℝ) : ℂ) ^ 2 - ((u x : ℂ) - ε * I))⁻¹‖ ≤ K * (1 + t ^ 2)⁻¹ := by
    have h2 : 0 < ‖((t - x * p 0 : ℝ) : ℂ) ^ 2 - ((u x : ℂ) - ε * I)‖ :=
      pos_of_mul_pos_right (h1.trans_le hD) hK0.le
    rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ h1, inv_mul_le_iff₀ h2, mul_comm]
    exact hD
  have hA0 : 0 ≤ A := by positivity
  rw [norm_mul, norm_pow, mul_one]
  calc _ ≤ A * (1 + t ^ 2) * (K * (1 + t ^ 2)⁻¹) ^ 2 :=
        mul_le_mul hNb (pow_le_pow_left₀ (norm_nonneg _) hz 2) (by positivity)
          (mul_nonneg hA0 h1.le)
    _ = A * K ^ 2 * (1 + t ^ 2)⁻¹ := by field_simp

private theorem linear_integrand_eq (hε : 0 < ε) (M' : ℝ) (k : Momentum) (t : ℝ) :
    linearNumerator c b (timeSpace t k)
        * (propagatorDenom m ε (timeSpace t k) * propagatorDenom M' ε (timeSpace t k - p))⁻¹
      = ∫ x in Ioc (0 : ℝ) 1, linearNumerator c b (timeSpace t k)
        * (((((t - x * p 0 : ℝ)) : ℂ) ^ 2
            - shellShift (selfEnergyDelta m M' (minkowski p p) x) ε
                (k - x • spaceOf p))⁻¹) ^ 2 := by
  have h0 : ∀ (M : ℝ) (q : FourVector), propagatorDenom M ε q ≠ 0 := fun M q h => by
    have := congrArg Complex.im h
    rw [propagatorDenom_im, zero_im] at this
    exact hε.ne' this
  have hne : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) * propagatorDenom M' ε (timeSpace t k - p)
      + (1 - x) * propagatorDenom m ε (timeSpace t k) ≠ 0 := by
    intro x _ h
    have := congrArg Complex.im h
    simp only [add_im, mul_im, sub_re, one_re, ofReal_re, sub_im, one_im, ofReal_im,
      propagatorDenom_im, zero_im, sub_zero, zero_mul, add_zero] at this
    exact hε.ne' (by linear_combination this)
  have hF := integral_inv_sq_combination (h0 m (timeSpace t k)) hne
  rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
    mul_comm (propagatorDenom m ε (timeSpace t k)), ← hF]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [combined_selfEnergy_denom]

/-- The integral over the energy converges, for each mass of the photon. -/
private theorem integrable_linear_energy (hε : 0 < ε) (M' : ℝ) (k : Momentum) :
    Integrable fun t : ℝ => linearNumerator c b (timeSpace t k)
      * (propagatorDenom m ε (timeSpace t k) * propagatorDenom M' ε (timeSpace t k - p))⁻¹ :=
  (integrable_combined c b m p hε k M').integral_prod_left.congr
    (ae_of_all _ fun t => (linear_integrand_eq c b m p hε M' k t).symm)

private theorem linear_energy (hε : 0 < ε) (M' : ℝ) (k : Momentum) :
    ∫ t : ℝ, linearNumerator c b (timeSpace t k)
        * (propagatorDenom m ε (timeSpace t k) * propagatorDenom M' ε (timeSpace t k - p))⁻¹
      = ∫ x in Ioc (0 : ℝ) 1, π * I / 2
        * ((linearNumerator c b (x • p) + spaceLinear b (k - x • spaceOf p))
          * shellShift (selfEnergyDelta m M' (minkowski p p) x) ε (k - x • spaceOf p)
              ^ (-(3 / 2) : ℂ)) := by
  rw [integral_congr_ae (ae_of_all _ fun t => linear_integrand_eq c b m p hε M' k t),
    integral_integral_swap (integrable_combined c b m p hε k M')]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  set s : ℂ := shellShift (selfEnergyDelta m M' (minkowski p p) x) ε (k - x • spaceOf p) with hs
  have him : s.im < 0 := shellShift_im_neg _ hε _
  set N : ℂ := linearNumerator c b (x • p) + spaceLinear b (k - x • spaceOf p) with hN
  have hshift : ∫ t : ℝ, linearNumerator c b (timeSpace t k)
        * (((((t - x * p 0 : ℝ)) : ℂ) ^ 2 - s)⁻¹) ^ 2
      = ∫ t : ℝ, (N + b 0 * t + 0 * t ^ 2) * ((((t : ℂ)) ^ 2 - s)⁻¹) ^ 2 := by
    rw [← integral_sub_right_eq_self (fun t : ℝ => (N + b 0 * t + 0 * t ^ 2)
      * ((((t : ℂ)) ^ 2 - s)⁻¹) ^ 2) (x * p 0)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [linearNumerator_timeSpace c b p x t k, ← hN, zero_mul, add_zero]
  rw [hshift, integral_quadratic_mul_inv_sq_sub_pow_two him]
  ring

/-- The difference `s_M^(-3/2) - s_Λ^(-3/2)` at the Feynman parameter `x`. -/
private noncomputable def shellDifference (m M Λ ε p2 x : ℝ) (l : Momentum) : ℂ :=
  shellShift (selfEnergyDelta m M p2 x) ε l ^ (-(3 / 2) : ℂ)
    - shellShift (selfEnergyDelta m Λ p2 x) ε l ^ (-(3 / 2) : ℂ)

/-- The difference times `1` or `|l|` is integrable over the parameter and space. -/
private theorem integrable_shellDifference (hε : 0 < ε) (c₀ : ℝ → ℂ) (hc₀ : Continuous c₀)
    (p2 : ℝ) :
    Integrable (fun w : ℝ × Momentum => (c₀ w.1 + spaceLinear b w.2)
      * shellDifference m M Λ ε p2 w.1 w.2)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_selfEnergyDelta m M p2).continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_selfEnergyDelta m Λ p2).continuousOn
  obtain ⟨B₃, hB₃⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc₀.continuousOn
  set B : ℝ := max B₁ B₂ with hB
  obtain ⟨C, hC, hbound⟩ := exists_norm_shifted_cpow_sub_le B (e := -(3 / 2)) hε (by norm_num)
  set A : ℝ := |B₃| + ∑ i : Fin 3, ‖b i.succ‖ with hA
  have hmeas : Continuous fun w : ℝ × Momentum => (c₀ w.1 + spaceLinear b w.2)
      * shellDifference m M Λ ε p2 w.1 w.2 := by
    have h : ∀ M', Continuous fun w : ℝ × Momentum =>
        shellShift (selfEnergyDelta m M' p2 w.1) ε w.2 ^ (-(3 / 2) : ℂ) := fun M' => by
      refine Continuous.cpow ?_ continuous_const fun w => ofReal_sub_mul_I_mem_slitPlane _ hε
      unfold shellShift selfEnergyDelta
      fun_prop
    refine Continuous.mul ?_ ((h M).sub (h Λ))
    unfold spaceLinear
    fun_prop
  have hint : Integrable (fun w : ℝ × Momentum => 1
      * (2 * A * C * (2 * B) * (1 + ‖w.2‖ ^ 2) ^ (-(4 : ℝ) / 2)))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) :=
    (integrable_const 1).mul_prod
      ((integrable_rpow_neg_one_add_norm_sq (E := Momentum) (μ := volume) (r := 4)
        (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul _)
  refine hint.mono' hmeas.aestronglyMeasurable ?_
  have hae : ∀ᵐ w : ℝ × Momentum ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod volume,
      w.1 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hae] with w hw
  obtain ⟨x, l⟩ := w
  dsimp only at hw ⊢
  have hx : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hw
  have h1 : (0 : ℝ) < 1 + ‖l‖ ^ 2 := by positivity
  have ha : |selfEnergyDelta m M p2 x| ≤ B := (hB₁ x hx).trans (le_max_left _ _)
  have hb : |selfEnergyDelta m Λ p2 x| ≤ B := (hB₂ x hx).trans (le_max_right _ _)
  have h32 : ((-(3 / 2) : ℝ) : ℂ) = -(3 / 2) := by push_cast; ring
  have hd := hbound _ _ ha hb ‖l‖
  rw [h32] at hd
  have hab : |selfEnergyDelta m M p2 x - selfEnergyDelta m Λ p2 x| ≤ 2 * B := by
    refine (abs_sub _ _).trans ?_
    linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans ha
  have hsq : ‖l‖ ≤ (1 + ‖l‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hone : (1 : ℝ) ≤ (1 + ‖l‖ ^ 2) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num)
  have hN : ‖c₀ x + spaceLinear b l‖ ≤ A * (1 + ‖l‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    refine (norm_add_le _ _).trans ?_
    rw [hA, add_mul, Finset.sum_mul]
    refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
    · exact ((hB₃ x hx).trans (le_abs_self _)).trans
        (le_mul_of_one_le_right (abs_nonneg _) hone)
    · rw [norm_mul, norm_real]
      exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le l i).trans hsq) (norm_nonneg _)
  have hA0 : 0 ≤ A := by positivity
  have hpow : (1 + ‖l‖ ^ 2) ^ ((1 : ℝ) / 2) * (1 + ‖l‖ ^ 2) ^ (-(3 / 2) - 1 : ℝ)
      = (1 + ‖l‖ ^ 2) ^ (-(4 : ℝ) / 2) := by
    rw [← Real.rpow_add h1]
    norm_num
  rw [norm_mul, one_mul]
  have hd' : ‖shellDifference m M Λ ε p2 x l‖
      ≤ C * (1 + ‖l‖ ^ 2) ^ (-(3 / 2) - 1 : ℝ) * (2 * B) :=
    hd.trans (mul_le_mul_of_nonneg_left hab (mul_nonneg hC (Real.rpow_nonneg h1.le _)))
  refine (mul_le_mul hN hd' (norm_nonneg _) (mul_nonneg hA0 (Real.rpow_nonneg h1.le _))).trans ?_
  rw [← hpow]
  have : 0 ≤ A * C * (2 * B) * ((1 + ‖l‖ ^ 2) ^ ((1 : ℝ) / 2)
      * (1 + ‖l‖ ^ 2) ^ (-(3 / 2) - 1 : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hA0 hC) (by linarith))
      (mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h1.le _))
  linear_combination this

/-- The integral over space of the odd part vanishes. -/
private theorem integral_shellDifference (hε : 0 < ε) (p2 x : ℝ) (c₀ : ℂ)
    (h0 : Integrable fun l : Momentum => c₀ * shellDifference m M Λ ε p2 x l)
    (h1 : Integrable fun l : Momentum =>
      (c₀ + spaceLinear b l) * shellDifference m M Λ ε p2 x l) :
    ∫ l : Momentum, (c₀ + spaceLinear b l) * shellDifference m M Λ ε p2 x l
      = c₀ * (2 * π * selfEnergyLogEps m M Λ ε p2 x) := by
  have hodd : ∫ l : Momentum, spaceLinear b l * shellDifference m M Λ ε p2 x l = 0 := by
    set f : ℝ → ℂ := fun r =>
      (((r ^ 2 + selfEnergyDelta m M p2 x : ℝ) : ℂ) - ε * I) ^ (-(3 / 2) : ℂ)
        - (((r ^ 2 + selfEnergyDelta m Λ p2 x : ℝ) : ℂ) - ε * I) ^ (-(3 / 2) : ℂ) with hf
    have hrad : ∀ l : Momentum, shellDifference m M Λ ε p2 x l = f ‖l‖ := fun l => rfl
    have h := integral_neg_eq_self
      (fun l : Momentum => spaceLinear b l * shellDifference m M Λ ε p2 x l) volume
    have e : ∀ l : Momentum, spaceLinear b (-l) * shellDifference m M Λ ε p2 x (-l)
        = -(spaceLinear b l * shellDifference m M Λ ε p2 x l) := fun l => by
      rw [hrad, hrad, norm_neg]
      simp only [spaceLinear, PiLp.neg_apply, ofReal_neg, mul_neg, Finset.sum_neg_distrib,
        neg_mul]
    simp only [e, integral_neg] at h
    exact CharZero.neg_eq_self_iff.1 h
  have h2 : Integrable fun l : Momentum =>
      spaceLinear b l * shellDifference m M Λ ε p2 x l := by
    refine (h1.sub h0).congr (ae_of_all _ fun l => ?_)
    simp only [Pi.sub_apply]
    ring
  simp only [add_mul]
  rw [integral_add h0 h2, hodd, add_zero, integral_const_mul]
  congr 1
  exact integral_shifted_cpow_sub_neg_three_halves _ _ hε

/-- The integral over `k⁰` of the difference of the two masses. -/
private theorem linear_difference_energy (hε : 0 < ε) (k : Momentum) :
    ∫ t : ℝ, linearNumerator c b (timeSpace t k)
        * selfEnergyDenominators m M Λ ε p (timeSpace t k)
      = ∫ x in Ioc (0 : ℝ) 1, π * I / 2
        * ((linearNumerator c b (x • p) + spaceLinear b (k - x • spaceOf p))
          * shellDifference m M Λ ε (minkowski p p) x (k - x • spaceOf p)) := by
  have hint : ∀ M' : ℝ, Integrable (fun x : ℝ => π * I / 2
      * ((linearNumerator c b (x • p) + spaceLinear b (k - x • spaceOf p))
        * shellShift (selfEnergyDelta m M' (minkowski p p) x) ε (k - x • spaceOf p)
            ^ (-(3 / 2) : ℂ))) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    intro M'
    refine (Continuous.integrableOn_Ioc ?_)
    refine continuous_const.mul (Continuous.mul ?_ (Continuous.cpow ?_ continuous_const
      fun x => ofReal_sub_mul_I_mem_slitPlane _ hε))
    · unfold linearNumerator spaceLinear
      fun_prop
    · unfold shellShift selfEnergyDelta
      fun_prop
  simp only [selfEnergyDenominators, mul_sub]
  rw [integral_sub (integrable_linear_energy c b m p hε M k)
      (integrable_linear_energy c b m p hε Λ k), linear_energy c b m p hε M k,
    linear_energy c b m p hε Λ k, ← integral_sub (hint M) (hint Λ)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [shellDifference]
  ring

/-- The shifted integrand is integrable over the parameter and space. -/
private theorem integrable_shifted (hε : 0 < ε) :
    Integrable (fun w : ℝ × Momentum =>
      (linearNumerator c b (w.1 • p) + spaceLinear b (w.2 - w.1 • spaceOf p))
        * shellDifference m M Λ ε (minkowski p p) w.1 (w.2 - w.1 • spaceOf p))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
  have hc : Continuous fun x : ℝ => linearNumerator c b (x • p) := by
    unfold linearNumerator
    fun_prop
  have h := integrable_shellDifference b m M Λ hε _ hc (minkowski p p)
  have hmp : MeasurePreserving (fun w : ℝ × Momentum => (w.1, w.2 - w.1 • spaceOf p))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) :=
    (MeasurePreserving.id _).skew_product (g := fun x l => l - x • spaceOf p)
      (by fun_prop) (ae_of_all _ fun x => (measurePreserving_sub_right volume _).map_eq)
  exact hmp.integrable_comp_of_integrable h

private theorem integrable_linear_space (hε : 0 < ε) :
    Integrable fun k : Momentum => ∫ t : ℝ, linearNumerator c b (timeSpace t k)
      * selfEnergyDenominators m M Λ ε p (timeSpace t k) := by
  refine (((integrable_shifted c b m M Λ p hε).integral_prod_right).const_mul (π * I / 2)).congr
    (ae_of_all _ fun k => ?_)
  simp only [linear_difference_energy c b m M Λ p hε k, integral_const_mul]

/-- The loop integral with a linear numerator. -/
private theorem linear_loopIntegral (hε : 0 < ε) :
    ∫ k : Momentum, ∫ t : ℝ, linearNumerator c b (timeSpace t k)
        * selfEnergyDenominators m M Λ ε p (timeSpace t k)
      = I * π ^ 2 * ∫ x in Ioc (0 : ℝ) 1,
        linearNumerator c b (x • p) * selfEnergyLogEps m M Λ ε (minkowski p p) x := by
  have hs := integrable_shifted c b m M Λ p hε
  rw [integral_congr_ae (ae_of_all _ fun k => linear_difference_energy c b m M Λ p hε k)]
  simp only [integral_const_mul]
  rw [← integral_integral_swap (μ := volume.restrict (Ioc (0 : ℝ) 1)) (ν := volume) hs]
  have hc : Continuous fun x : ℝ => linearNumerator c b (x • p) := by
    unfold linearNumerator
    fun_prop
  have h1 := (integrable_shellDifference b m M Λ hε _ hc (minkowski p p)).prod_right_ae
  have h0 := (integrable_shellDifference 0 m M Λ hε _ hc (minkowski p p)).prod_right_ae
  have value : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1),
      (∫ k : Momentum, (linearNumerator c b (x • p) + spaceLinear b (k - x • spaceOf p))
        * shellDifference m M Λ ε (minkowski p p) x (k - x • spaceOf p))
      = 2 * π * (linearNumerator c b (x • p)
        * selfEnergyLogEps m M Λ ε (minkowski p p) x) := by
    filter_upwards [h0, h1] with x h0x h1x
    rw [integral_sub_right_eq_self (fun l : Momentum =>
      (linearNumerator c b (x • p) + spaceLinear b l)
        * shellDifference m M Λ ε (minkowski p p) x l),
      integral_shellDifference b m M Λ hε _ _ _ (by simpa [spaceLinear] using h0x) h1x]
    ring
  rw [integral_congr_ae value, integral_const_mul]
  ring

end linear

/-! ### The self-energy -/

private theorem selfEnergyIntegrand_apply (h : IsClifford γ) (m M Λ ε : ℝ) (p k : FourVector)
    (i j : n) :
    selfEnergyIntegrand γ m M Λ ε p k i j
      = linearNumerator (4 * m * (1 : Matrix n n ℂ) i j)
          (fun α => -2 * metricSign α * γ α i j) k * selfEnergyDenominators m M Λ ε p k := by
  have hs : slash γ k i j = ∑ α, (metricSign α : ℂ) * k α * γ α i j := by
    simp [slash, Matrix.sum_apply, Matrix.smul_apply]
  rw [selfEnergyIntegrand, gammaContract_add, gammaContract_smul, gammaContract_slash h,
    gammaContract_one h, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.smul_apply, hs, linearNumerator, smul_eq_mul, mul_comm]
  congr 1
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [add_comm]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun α _ => by ring

/-- **The integral over the energy converges absolutely**, for every four-momentum `p`. -/
theorem integrable_selfEnergy_energy (h : IsClifford γ) (m M Λ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (p : FourVector) (k : Momentum) (i j : n) :
    Integrable fun t : ℝ => selfEnergyIntegrand γ m M Λ ε p (timeSpace t k) i j := by
  simp only [selfEnergyIntegrand_apply h, selfEnergyDenominators, mul_sub]
  exact (integrable_linear_energy _ _ m p hε M k).sub (integrable_linear_energy _ _ m p hε Λ k)

/-- **The integral over space converges absolutely**, for every four-momentum `p`. -/
theorem integrable_selfEnergy_space (h : IsClifford γ) (m M Λ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (p : FourVector) (i j : n) :
    Integrable fun k : Momentum =>
      ∫ t : ℝ, selfEnergyIntegrand γ m M Λ ε p (timeSpace t k) i j := by
  simp only [selfEnergyIntegrand_apply h]
  exact integrable_linear_space _ _ m M Λ p hε

/-- **The self-energy at finite `ε`**:
`Σ(p) = (α/2π) ∫₀¹ (2m - x p̸) [log(Δ_Λ - iε) - log(Δ_M - iε)] dx`. -/
theorem selfEnergy_eq (h : IsClifford γ) (e m M Λ : ℝ) {ε : ℝ} (hε : 0 < ε) (p : FourVector) :
    selfEnergy γ e m M Λ ε p
      = ((e ^ 2 / (4 * π) / (2 * π) : ℝ) : ℂ)
        • ((2 * (m : ℂ) * ∫ x in Ioc (0 : ℝ) 1,
              selfEnergyLogEps m M Λ ε (minkowski p p) x) • (1 : Matrix n n ℂ)
          - (∫ x in Ioc (0 : ℝ) 1,
              (x : ℂ) * selfEnergyLogEps m M Λ ε (minkowski p p) x) • slash γ p) := by
  ext i j
  set L := selfEnergyLogEps m M Λ ε (minkowski p p) with hL
  have hLc : Continuous L := continuous_selfEnergyLogEps m M Λ _ hε
  have hs : slash γ p i j = ∑ α, (metricSign α : ℂ) * p α * γ α i j := by
    simp [slash, Matrix.sum_apply, Matrix.smul_apply]
  have hN : ∀ x : ℝ, linearNumerator (4 * m * (1 : Matrix n n ℂ) i j)
      (fun α => -2 * metricSign α * γ α i j) (x • p) * L x
      = 4 * m * (1 : Matrix n n ℂ) i j * L x - 2 * slash γ p i j * ((x : ℂ) * L x) := by
    intro x
    have hsum : ∑ α, -2 * (metricSign α : ℂ) * γ α i j * (((x • p) α : ℝ) : ℂ)
        = -2 * x * slash γ p i j := by
      rw [hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ofReal_mul]
      ring
    rw [linearNumerator, hsum]
    ring
  have hi : ∫ x in Ioc (0 : ℝ) 1, linearNumerator (4 * m * (1 : Matrix n n ℂ) i j)
      (fun α => -2 * metricSign α * γ α i j) (x • p) * L x
      = 4 * m * (1 : Matrix n n ℂ) i j * (∫ x in Ioc (0 : ℝ) 1, L x)
        - 2 * slash γ p i j * ∫ x in Ioc (0 : ℝ) 1, (x : ℂ) * L x := by
    have h1 : IntegrableOn L (Ioc 0 1) := hLc.integrableOn_Ioc
    have h2 : IntegrableOn (fun x : ℝ => (x : ℂ) * L x) (Ioc 0 1) :=
      (continuous_ofReal.mul hLc).integrableOn_Ioc
    simp only [hN]
    rw [integral_sub (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul]
  simp only [selfEnergy, Matrix.of_apply, selfEnergyIntegrand_apply h]
  rw [linear_loopIntegral _ _ m M Λ p hε, ← hL, hi]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  linear_combination (-(8 * (e : ℂ) ^ 2 * (2 * (m : ℂ) * (1 : Matrix n n ℂ) i j
    * (∫ x in Ioc (0 : ℝ) 1, L x)
    - slash γ p i j * ∫ x in Ioc (0 : ℝ) 1, (x : ℂ) * L x))) * I_mul_I

/-! ### The limit `ε → 0+` -/

/-- `log(Δ_Λ/Δ_M)`. -/
noncomputable def selfEnergyLog (m M Λ p2 x : ℝ) : ℝ :=
  Real.log (selfEnergyDelta m Λ p2 x) - Real.log (selfEnergyDelta m M p2 x)

/-- The part of `Σ` that is a multiple of the unit matrix, `A(p²) = (α/2π) 2m ∫ log(Δ_Λ/Δ_M)`. -/
noncomputable def selfEnergyScalar (α m M Λ p2 : ℝ) : ℝ :=
  α / (2 * π) * (2 * m * ∫ x in (0 : ℝ)..1, selfEnergyLog m M Λ p2 x)

/-- The coefficient of `-p̸` in `Σ`, `B(p²) = (α/2π) ∫ x log(Δ_Λ/Δ_M)`. -/
noncomputable def selfEnergyVector (α m M Λ p2 : ℝ) : ℝ :=
  α / (2 * π) * ∫ x in (0 : ℝ)..1, x * selfEnergyLog m M Λ p2 x

/-- **The self-energy in the limit `ε → 0+`**, `Σ(p) = A(p²) - B(p²) p̸`. -/
noncomputable def selfEnergyLimit (γ : Fin 4 → Matrix n n ℂ) (α m M Λ : ℝ) (p : FourVector) :
    Matrix n n ℂ :=
  (selfEnergyScalar α m M Λ (minkowski p p) : ℂ) • (1 : Matrix n n ℂ)
    - (selfEnergyVector α m M Λ (minkowski p p) : ℂ) • slash γ p

/-- Below the threshold, and on the mass shell also for a massless photon, `Δ` is at least a
multiple of `(1 - x)²`. -/
theorem exists_mul_sq_le_selfEnergyDelta {m M p2 : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hp : p2 < (m + M) ^ 2 ∨ p2 = m ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc (0 : ℝ) 1, c * (1 - x) ^ 2 ≤ selfEnergyDelta m M p2 x := by
  rcases hM.eq_or_lt with rfl | hM'
  · have hp' : p2 ≤ m ^ 2 := by
      rcases hp with h | h
      · rw [add_zero] at h
        exact h.le
      · exact h.le
    refine ⟨m ^ 2, by positivity, fun x hx => ?_⟩
    have h := mul_le_mul_of_nonneg_left hp' (mul_nonneg hx.1 (sub_nonneg.2 hx.2))
    have e : selfEnergyDelta m 0 p2 x
        = m ^ 2 * (1 - x) ^ 2 + (x * (1 - x) * m ^ 2 - x * (1 - x) * p2) := by
      unfold selfEnergyDelta
      ring
    linarith
  · have hp' : p2 < (m + M) ^ 2 := by
      rcases hp with h | h
      · exact h
      · rw [h]
        exact pow_lt_pow_left₀ (by linarith) hm.le two_ne_zero
    have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < selfEnergyDelta m M p2 x := by
      intro x hx
      have e : selfEnergyDelta m M p2 x
          = ((1 - x) * m - x * M) ^ 2 + x * (1 - x) * ((m + M) ^ 2 - p2) := by
        unfold selfEnergyDelta
        ring
      rcases hx.1.eq_or_lt with rfl | h0
      · simp only [selfEnergyDelta, sub_zero, one_mul, zero_mul, add_zero]
        positivity
      rcases hx.2.eq_or_lt with rfl | h1
      · simp only [selfEnergyDelta, sub_self, zero_mul, zero_add, one_mul, mul_zero, sub_zero]
        positivity
      rw [e]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (mul_pos h0 (sub_pos.2 h1)) (sub_pos.2 hp'))
    obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
      (continuous_selfEnergyDelta m M p2).continuousOn
    refine ⟨_, hpos y hy, fun x hx => ?_⟩
    have h1 : (1 - x) ^ 2 ≤ 1 :=
      pow_le_one₀ (sub_nonneg.2 hx.2) (by linarith [hx.1])
    exact (mul_le_of_le_one_right (hpos y hy).le h1).trans (hmin hx)

private theorem intervalIntegrable_log_one_sub :
    IntervalIntegrable (fun x : ℝ => Real.log (1 - x)) volume 0 1 := by
  have h : IntervalIntegrable Real.log volume 1 0 := intervalIntegral.intervalIntegrable_log'
  simpa using h.comp_sub_left 1

/-- `∫ log(Δ - iε) f → ∫ log Δ f` below the threshold. -/
private theorem tendsto_integral_log_delta {m M p2 : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hp : p2 < (m + M) ^ 2 ∨ p2 = m ^ 2) {f : ℝ → ℂ} (hf : Continuous f) :
    Tendsto (fun ε : ℝ => ∫ x in Ioc (0 : ℝ) 1,
        f x * Complex.log ((selfEnergyDelta m M p2 x : ℂ) - ε * I)) (𝓝[>] 0)
      (𝓝 (∫ x in Ioc (0 : ℝ) 1, f x * (Real.log (selfEnergyDelta m M p2 x) : ℂ))) ∧
    IntegrableOn (fun x => f x * (Real.log (selfEnergyDelta m M p2 x) : ℂ)) (Ioc 0 1) := by
  obtain ⟨c, hc, hlow⟩ := exists_mul_sq_le_selfEnergyDelta hm hM hp
  obtain ⟨F, hF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_selfEnergyDelta m M p2).continuousOn
  set bound : ℝ → ℝ := fun x =>
    F * (|Real.log c| + 2 * |Real.log (1 - x)| + |Real.log (D + 1)| + π) with hbound
  have hbi : IntegrableOn bound (Ioc 0 1) := by
    have h1 : IntegrableOn (fun x : ℝ => |Real.log (1 - x)|) (Ioc 0 1) := by
      have := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        intervalIntegrable_log_one_sub
      exact this.norm
    refine Integrable.const_mul ?_ _
    exact (((integrable_const _).add (h1.const_mul 2)).add (integrable_const _)).add
      (integrable_const _)
  have hae : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), x ∈ Ioo (0 : ℝ) 1 := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have key : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ r : ℝ, selfEnergyDelta m M p2 x ≤ r →
      r ≤ selfEnergyDelta m M p2 x + 1 → |Real.log r| ≤
        |Real.log c| + 2 * |Real.log (1 - x)| + |Real.log (D + 1)| := by
    intro x hx r h1 h2
    have hx' : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have h1x : 0 < 1 - x := sub_pos.2 hx.2
    have h2x : 0 < (1 - x) ^ 2 := pow_pos h1x 2
    have hr : 0 < r := (mul_pos hc h2x).trans_le ((hlow x hx').trans h1)
    have hD' : r ≤ D + 1 :=
      h2.trans (by linarith [(le_abs_self _).trans (hD x hx')])
    have hl := Real.log_le_log (mul_pos hc h2x) ((hlow x hx').trans h1)
    rw [Real.log_mul hc.ne' h2x.ne', Real.log_pow, Nat.cast_ofNat] at hl
    have hu := Real.log_le_log hr hD'
    have a1 := neg_abs_le (Real.log c)
    have a2 := neg_abs_le (Real.log (1 - x))
    have a3 := le_abs_self (Real.log (D + 1))
    have a4 := abs_nonneg (Real.log c)
    have a5 := abs_nonneg (Real.log (1 - x))
    have a6 := abs_nonneg (Real.log (D + 1))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hF 0 (left_mem_Icc.2 zero_le_one))
  have hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < selfEnergyDelta m M p2 x := fun x hx =>
    (mul_pos hc (pow_pos (sub_pos.2 hx.2) 2)).trans_le (hlow x (Ioo_subset_Icc_self hx))
  refine ⟨tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbi ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine (hf.mul (Continuous.clog ?_ fun x => ofReal_sub_mul_I_mem_slitPlane _ hε)
      ).aestronglyMeasurable
    exact (continuous_ofReal.comp (continuous_selfEnergyDelta m M p2)).sub continuous_const
  · filter_upwards [self_mem_nhdsWithin,
      (Ioo_mem_nhdsGT zero_lt_one : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0)] with ε hε hε1
    filter_upwards [hae] with x hx
    have hΔ := hpos x hx
    set z : ℂ := (selfEnergyDelta m M p2 x : ℂ) - ε * I with hz
    have h1 : selfEnergyDelta m M p2 x ≤ ‖z‖ := by
      have := abs_re_le_norm z
      simpa [hz, abs_of_pos hΔ] using this
    have h2 : ‖z‖ ≤ selfEnergyDelta m M p2 x + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_real, norm_mul, norm_real, norm_I, mul_one, Real.norm_of_nonneg hΔ.le,
        Real.norm_of_nonneg (le_of_lt hε)]
      linarith [hε1.2]
    have hlog : ‖Complex.log z‖
        ≤ |Real.log c| + 2 * |Real.log (1 - x)| + |Real.log (D + 1)| + π := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      rw [log_re, log_im]
      exact add_le_add (key x hx _ h1 h2) (abs_arg_le_pi z)
    rw [norm_mul]
    exact mul_le_mul (hF x (Ioo_subset_Icc_self hx)) hlog (norm_nonneg _) hF0
  · filter_upwards [hae] with x hx
    have hΔ := hpos x hx
    rw [ofReal_log hΔ.le]
    have h0 : Tendsto (fun ε : ℝ => (selfEnergyDelta m M p2 x : ℂ) - ε * I) (𝓝[>] 0)
        (𝓝 (selfEnergyDelta m M p2 x : ℂ)) := by
      have : Continuous fun ε : ℝ => (selfEnergyDelta m M p2 x : ℂ) - ε * I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (h0.clog (ofReal_mem_slitPlane.2 hΔ)).const_mul _
  · refine hbi.mono' ?_ ?_
    · exact (hf.measurable.mul (continuous_selfEnergyDelta m M p2).measurable.log.complex_ofReal
        ).aestronglyMeasurable
    · filter_upwards [hae] with x hx
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      refine mul_le_mul (hF x (Ioo_subset_Icc_self hx)) ?_ (abs_nonneg _) hF0
      exact (key x hx _ le_rfl (by linarith)).trans (le_add_of_nonneg_right Real.pi_pos.le)

theorem belowThreshold_mono {m M Λ p2 : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hΛ : M ≤ Λ)
    (hp : p2 < (m + M) ^ 2 ∨ p2 = m ^ 2) : p2 < (m + Λ) ^ 2 ∨ p2 = m ^ 2 :=
  hp.imp_left fun h => h.trans_le (pow_le_pow_left₀ (by linarith) (by linarith) 2)

/-- `log(Δ_Λ/Δ_M)`, times a continuous function, is integrable below the threshold. -/
theorem intervalIntegrable_selfEnergyLog {m M Λ p2 : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hΛ : M ≤ Λ)
    (hp : p2 < (m + M) ^ 2 ∨ p2 = m ^ 2) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x => f x * selfEnergyLog m M Λ p2 x) volume 0 1 := by
  have hpΛ := belowThreshold_mono hm hM hΛ hp
  have h : ∀ M' : ℝ, 0 ≤ M' → (p2 < (m + M') ^ 2 ∨ p2 = m ^ 2) →
      IntegrableOn (fun x => f x * Real.log (selfEnergyDelta m M' p2 x)) (Ioc 0 1) := by
    intro M' h0 h1
    have := (tendsto_integral_log_delta hm h0 h1 (continuous_ofReal.comp hf)).2
    have := this.re
    simpa using this
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine ((h Λ (hM.trans hΛ) hpΛ).sub (h M hM hp)).congr_fun (fun x _ => ?_) measurableSet_Ioc
  simp only [Pi.sub_apply, selfEnergyLog, mul_sub]

/-- `∫ f [log(Δ_Λ - iε) - log(Δ_M - iε)] → ∫ f log(Δ_Λ/Δ_M)`. -/
theorem tendsto_integral_selfEnergyLogEps {m M Λ p2 : ℝ} (hm : 0 < m) (hM : 0 ≤ M)
    (hΛ : M ≤ Λ) (hp : p2 < (m + M) ^ 2 ∨ p2 = m ^ 2) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun ε => ∫ x in Ioc (0 : ℝ) 1, (f x : ℂ) * selfEnergyLogEps m M Λ ε p2 x)
      (𝓝[>] 0) (𝓝 ((∫ x in (0 : ℝ)..1, f x * selfEnergyLog m M Λ p2 x : ℝ) : ℂ)) := by
  have hpΛ := belowThreshold_mono hm hM hΛ hp
  have hfc : Continuous fun x => (f x : ℂ) := continuous_ofReal.comp hf
  have hM' := tendsto_integral_log_delta hm hM hp hfc
  have hΛ' := tendsto_integral_log_delta hm (hM.trans hΛ) hpΛ hfc
  have h := hΛ'.1.sub hM'.1
  rw [← integral_sub hΛ'.2 hM'.2] at h
  have e : (∫ x in Ioc (0 : ℝ) 1, ((f x : ℂ) * (Real.log (selfEnergyDelta m Λ p2 x) : ℂ)
        - (f x : ℂ) * (Real.log (selfEnergyDelta m M p2 x) : ℂ)))
      = ((∫ x in (0 : ℝ)..1, f x * selfEnergyLog m M Λ p2 x : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [selfEnergyLog]
    push_cast
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hi : ∀ M' : ℝ, IntegrableOn (fun x => (f x : ℂ)
      * Complex.log ((selfEnergyDelta m M' p2 x : ℂ) - ε * I)) (Ioc 0 1) := fun M' =>
    (hfc.mul (Continuous.clog ((continuous_ofReal.comp
      (continuous_selfEnergyDelta m M' p2)).sub continuous_const)
        fun x => ofReal_sub_mul_I_mem_slitPlane _ hε)).integrableOn_Ioc
  rw [← integral_sub (hi Λ) (hi M)]
  simp only [selfEnergyLogEps, mul_sub]

/-- **The limit `ε → 0+`** of the self-energy below the threshold `p² < (m + M)²`, which for
`M = 0` is `p² < m²`, and also on the mass shell `p² = m²`. -/
theorem tendsto_selfEnergy_apply (h : IsClifford γ) (e : ℝ) {m M Λ : ℝ} (hm : 0 < m)
    (hM : 0 ≤ M) (hΛ : M ≤ Λ) {p : FourVector}
    (hp : minkowski p p < (m + M) ^ 2 ∨ minkowski p p = m ^ 2) (i j : n) :
    Tendsto (fun ε => selfEnergy γ e m M Λ ε p i j) (𝓝[>] 0)
      (𝓝 (selfEnergyLimit γ (e ^ 2 / (4 * π)) m M Λ p i j)) := by
  have h0 := tendsto_integral_selfEnergyLogEps hm hM hΛ hp (f := fun _ => 1) continuous_const
  have h1 := tendsto_integral_selfEnergyLogEps hm hM hΛ hp (f := fun x => x) continuous_id
  simp only [ofReal_one, one_mul] at h0
  have lim := (((h0.const_mul (2 * (m : ℂ))).mul_const ((1 : Matrix n n ℂ) i j)).sub
    (h1.mul_const (slash γ p i j))).const_mul ((e ^ 2 / (4 * π) / (2 * π) : ℝ) : ℂ)
  have hlim : selfEnergyLimit γ (e ^ 2 / (4 * π)) m M Λ p i j
      = ((e ^ 2 / (4 * π) / (2 * π) : ℝ) : ℂ)
        * (2 * m * ((∫ x in (0 : ℝ)..1, selfEnergyLog m M Λ (minkowski p p) x : ℝ) : ℂ)
            * (1 : Matrix n n ℂ) i j
          - ((∫ x in (0 : ℝ)..1, x * selfEnergyLog m M Λ (minkowski p p) x : ℝ) : ℂ)
            * slash γ p i j) := by
    simp only [selfEnergyLimit, selfEnergyScalar, selfEnergyVector, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, ofReal_mul, ofReal_ofNat]
    ring
  rw [hlim]
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [selfEnergy_eq h e m M Λ hε p]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]

end PhysicsMath.ParticlePhysics.ElectronSelfEnergy
