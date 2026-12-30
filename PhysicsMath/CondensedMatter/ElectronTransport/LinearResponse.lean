module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import PhysicsMath.CondensedMatter.ElectronTransport.Bands
public import PhysicsMath.Mathematics.FermiIntegrals

/-!
# The conductivity of a band

Electrons in the periodic band `ε(k)` in a weak field `E`, without magnetic field: `ħk̇ = -eE`,
`f₀ = F(ε(k))`. The derivative of the current of the stationary solution at `E = 0` is

`σᵢⱼ = e²τ ∫ 2 vᵢ vⱼ (-F'(ε)) dᵈk/(2π)ᵈ = (e²τ/ħ²) ∫ 2 F(ε) ∂ᵢ∂ⱼε dᵈk/(2π)ᵈ`.

The second form is an average of the inverse effective mass over the occupied states, the first one
involves only the states where `F` changes: for Fermi's distribution at low temperature those near
the Fermi surface. `σ` is symmetric and, for a distribution that decreases with the energy,
positive semidefinite.

## Physical assumptions
Those of `Bands.lean`; `ε` is twice and `F` once continuously differentiable.

## Main definitions
- `bandCurrent`: the current density in the field `E`
- `bandConductivity`: the tensor `σ`

## Main results
- `hasFDerivAt_bandCurrent`: **`dj/dE = σ` at `E = 0`**
- `bandConductivity_eq_curvature`
- `bandConductivity_symm`, `bandConductivity_nonneg`
- `tendsto_conductivity_away_fermi_surface`

## Not covered
The Hall conductivity of a general band, parabolic bands (see `Drude.lean`, where the response is
linear exactly).

## References
- A. Sommerfeld, *Zur Elektronentheorie der Metalle auf Grund der Fermischen Statistik*,
  Z. Phys. **47**, 1 (1928)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*
-/

@[expose] public section

open MeasureTheory Set Filter Real Metric
open PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.ElectronTransport

variable {d : ℕ} {G : Fin d → ℝ} {e ħ τ : ℝ} {ε : (Fin d → ℝ) → ℝ} {F : ℝ → ℝ}

/-- The current density in the field `E` of the electrons of the band `ε` in the stationary
solution of the Boltzmann equation with `f₀ = F ∘ ε`. -/
noncomputable def bandCurrent (e ħ τ : ℝ) (G : Fin d → ℝ) (ε : (Fin d → ℝ) → ℝ) (F : ℝ → ℝ)
    (E : Fin d → ℝ) : Fin d → ℝ :=
  currentDensity (-e) (cellMeasure G) (bandVelocity ħ ε)
    (chambers τ (driftFlow (-((e / ħ) • E))) (F ∘ ε))

/-- The **conductivity** `σᵢⱼ = e²τ ∫ 2 vᵢ vⱼ (-F'(ε)) dᵈk/(2π)ᵈ`. -/
noncomputable def bandConductivity (e ħ τ : ℝ) (G : Fin d → ℝ) (ε : (Fin d → ℝ) → ℝ) (F : ℝ → ℝ)
    (i j : Fin d) : ℝ :=
  e ^ 2 * τ
    * ∫ k, 2 * (bandVelocity ħ ε k i * bandVelocity ħ ε k j) * (-deriv F (ε k)) ∂cellMeasure G

/-- A continuous periodic function is bounded. -/
private theorem exists_norm_le_of_periodic {E : Type*} [NormedAddCommGroup E] (hG : ∀ i, 0 < G i)
    {g : (Fin d → ℝ) → E} (hg : Continuous g) (hp : IsBoxPeriodic G g) :
    ∃ C, ∀ k, ‖g k‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isBounded_periodBox G).isCompact_closure.exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨C, fun k => ?_⟩
  -- move `k` into the box by whole periods
  have per : ∀ (n : Fin d → ℤ) (k : Fin d → ℝ), g (k + ∑ i, n i • Pi.single i (G i)) = g k := by
    intro n k
    have : Function.Periodic g (∑ i, n i • Pi.single i (G i)) := by
      refine Finset.sum_induction _ (fun v => Function.Periodic g v)
        (fun _ _ h h' => h.add_period h') (fun x => by rw [add_zero])
        fun i _ => (hp i).zsmul (n i)
    exact this k
  have mem : k + ∑ i, (-⌊k i / G i⌋) • Pi.single i (G i) ∈ periodBox G := by
    intro j _
    have val : (k + ∑ i, (-⌊k i / G i⌋) • Pi.single i (G i)) j
        = k j - ⌊k j / G j⌋ * G j := by
      rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single j]
      · rw [Pi.smul_apply, Pi.single_eq_same, zsmul_eq_mul]
        push_cast
        ring
      · intro i _ hij
        rw [Pi.smul_apply, Pi.single_eq_of_ne hij.symm, smul_zero]
      · simp
    rw [val]
    have h1 := Int.floor_le (k j / G j)
    have h2 := Int.lt_floor_add_one (k j / G j)
    rw [le_div_iff₀ (hG j)] at h1
    rw [div_lt_iff₀ (hG j)] at h2
    constructor <;> linarith
  rw [← per (fun i => -⌊k i / G i⌋) k]
  exact hC _ (subset_closure mem)

private theorem contDiff_bandVelocity_apply (hε : ContDiff ℝ 2 ε) (i : Fin d) :
    ContDiff ℝ 1 fun k => bandVelocity ħ ε k i :=
  ((hε.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).div_const ħ

private theorem isBoxPeriodic_fderiv {g : (Fin d → ℝ) → ℝ} (hp : IsBoxPeriodic G g) :
    IsBoxPeriodic G (fderiv ℝ g) := by
  intro i k
  have h : (fun x => g (x + Pi.single i (G i))) = g := funext (hp i)
  rw [← fderiv_comp_add_right, h]

private theorem isBoxPeriodic_bandVelocity_apply (hp : IsBoxPeriodic G ε) (i : Fin d) :
    IsBoxPeriodic G fun k => bandVelocity ħ ε k i := by
  intro j k
  simp only [bandVelocity, isBoxPeriodic_fderiv hp j k]

private theorem isFiniteMeasure_cellMeasure (G : Fin d → ℝ) :
    IsFiniteMeasure (cellMeasure G) := by
  refine ⟨?_⟩
  rw [cellMeasure, Measure.restrict_apply_univ, stateMeasure, _root_.smul_apply]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_periodBox_lt_top G)

/-- The integrand of the current over the time since the last collision and the initial wave
vector is integrable. -/
private theorem integrable_shifted (hτ : 0 < τ) (hG : ∀ i, 0 < G i) {f v : (Fin d → ℝ) → ℝ}
    (cf : Continuous f) (pf : IsBoxPeriodic G f) (cv : Continuous v) (pv : IsBoxPeriodic G v)
    (c : ℝ) (E : Fin d → ℝ) :
    Integrable (fun p : ℝ × (Fin d → ℝ) => exp (-p.1 / τ) / τ * f p.2 * v (p.2 - (p.1 * c) • E))
      ((volume.restrict (Ioi (0 : ℝ))).prod (cellMeasure G)) := by
  obtain ⟨M, hM⟩ := exists_norm_le_of_periodic hG cf pf
  obtain ⟨V, hV⟩ := exists_norm_le_of_periodic hG cv pv
  have := isFiniteMeasure_cellMeasure G
  have wint : Integrable (fun s => exp (-s / τ) / τ) (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_exp_div hτ
  refine Integrable.mono' (wint.mul_prod (integrable_const (M * V)))
    (by fun_prop : Continuous fun p : ℝ × (Fin d → ℝ) =>
      exp (-p.1 / τ) / τ * f p.2 * v (p.2 - (p.1 * c) • E)).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  have w0 : 0 ≤ exp (-p.1 / τ) / τ := div_nonneg (exp_pos _).le hτ.le
  rw [norm_mul, norm_mul, norm_of_nonneg w0, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hM _) (hV _) (norm_nonneg _)
    ((norm_nonneg _).trans (hM 0))) w0

/-- **Chambers' formula for the current**: an integral over the time since the last collision and
the initial state. -/
private theorem bandCurrent_eq_integral_prod (hτ : 0 < τ) (hG : ∀ i, 0 < G i)
    (hε : ContDiff ℝ 2 ε) (hp : IsBoxPeriodic G ε) (hF : Continuous F) (i : Fin d)
    (E : Fin d → ℝ) :
    bandCurrent e ħ τ G ε F E i = -(2 * e) * ∫ p : ℝ × (Fin d → ℝ),
      exp (-p.1 / τ) / τ * F (ε p.2) * bandVelocity ħ ε (p.2 - (p.1 * (e / ħ)) • E) i
      ∂(volume.restrict (Ioi (0 : ℝ))).prod (cellMeasure G) := by
  set v := fun k => bandVelocity ħ ε k i with hv
  have cv : Continuous v := (contDiff_bandVelocity_apply hε i).continuous
  have pv : IsBoxPeriodic G v := isBoxPeriodic_bandVelocity_apply hp i
  have cF : Continuous fun k => F (ε k) := hF.comp hε.continuous
  have pF : IsBoxPeriodic G fun k => F (ε k) := fun j k => by simp only [hp j k]
  obtain ⟨M, hM⟩ := exists_norm_le_of_periodic hG cF pF
  obtain ⟨V, hV⟩ := exists_norm_le_of_periodic hG cv pv
  set w := fun s => exp (-s / τ) / τ with hw
  set μ := cellMeasure G with hμ
  have := isFiniteMeasure_cellMeasure G
  set ν := volume.restrict (Ioi (0 : ℝ)) with hν
  have wint : Integrable w ν := integrableOn_exp_div hτ
  set c := e / ħ with hc
  have intH : Integrable (fun p : ℝ × (Fin d → ℝ) => w p.1 * F (ε p.2) * v (p.2 - (p.1 * c) • E))
      (ν.prod μ) := integrable_shifted hτ hG cF pF cv pv c E
  set Φ := driftFlow (-((e / ħ) • E)) with hΦ
  have flow : ∀ s k, Φ (-s) k = k + (s * c) • E := by
    intro s k
    change k + -s • -(c • E) = k + (s * c) • E
    rw [smul_neg, neg_smul, neg_neg, smul_smul]
  have int : Integrable (fun p : (Fin d → ℝ) × ℝ =>
      w p.2 * F (ε (p.1 + (p.2 * c) • E)) * v p.1) (μ.prod ν) := by
    refine Integrable.mono' ((integrable_const (M * V)).mul_prod wint) ?_
      (ae_of_all _ fun p => ?_)
    · have h1 : Continuous fun p : (Fin d → ℝ) × ℝ => w p.2 := by
        simp only [hw]
        fun_prop
      exact ((h1.mul (cF.comp (by fun_prop))).mul
        (cv.comp continuous_fst)).aestronglyMeasurable
    · have w0 : 0 ≤ w p.2 := div_nonneg (exp_pos _).le hτ.le
      rw [norm_mul, norm_mul, norm_of_nonneg w0, mul_assoc, mul_comm (M * V)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hM _) (hV _) (norm_nonneg _)
        ((norm_nonneg _).trans (hM 0))) w0
  have vint : Integrable (fun k => chambers τ Φ (F ∘ ε) k • bandVelocity ħ ε k) μ := by
    suffices c : Continuous (chambers τ Φ (F ∘ ε)) from
      integrable_cellMeasure (c.smul (continuous_bandVelocity (hε.of_le one_le_two)))
    refine continuous_of_dominated (bound := fun s => w s * M)
      (fun k => ?_) (fun k => ae_of_all _ fun s => ?_) (wint.mul_const M)
      (ae_of_all _ fun s => ?_)
    · have : Continuous fun s => Φ (-s) k := Φ.continuous continuous_neg continuous_const
      have h1 : Continuous w := by
        simp only [hw]
        fun_prop
      exact (h1.mul (cF.comp this)).aestronglyMeasurable
    · have w0 : 0 ≤ w s := div_nonneg (exp_pos _).le hτ.le
      rw [norm_mul, norm_of_nonneg w0]
      exact mul_le_mul_of_nonneg_left (hM _) w0
    · exact continuous_const.mul (cF.comp (Φ.continuous continuous_const continuous_id))
  have comp : bandCurrent e ħ τ G ε F E i
      = -(2 * e) * ∫ k, chambers τ Φ (F ∘ ε) k * v k ∂μ := by
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).integral_comp_comm
      vint
    simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [bandCurrent, currentDensity, Pi.smul_apply, ← h, smul_eq_mul, mul_neg]
  have eq1 : ∫ k, chambers τ Φ (F ∘ ε) k * v k ∂μ
      = ∫ k, ∫ s, w s * F (ε (k + (s * c) • E)) * v k ∂ν ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    rw [chambers, ← integral_mul_const]
    simp only [flow, Function.comp_apply, hw, hν]
  rw [comp, eq1, integral_integral_swap (f := fun k s =>
    w s * F (ε (k + (s * c) • E)) * v k) int, integral_prod _ intH]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have per : IsBoxPeriodic G fun k => w s * F (ε k) * v (k - (s * c) • E) := by
    intro j k
    simp only [add_sub_right_comm, hp j k, pv j (k - (s * c) • E)]
  have h := setIntegral_periodBox_add hG per ((s * c) • E)
  simp only [add_sub_cancel_right] at h
  simp only [hμ, integral_cellMeasure]
  rw [h]

/-- The derivative at `E = 0` of that integral, taken under the integral. -/
private theorem hasFDerivAt_integral_shifted (hτ : 0 < τ) (hG : ∀ i, 0 < G i)
    {f v : (Fin d → ℝ) → ℝ} (cf : Continuous f) (pf : IsBoxPeriodic G f) (cv : ContDiff ℝ 1 v)
    (pv : IsBoxPeriodic G v) (c : ℝ) :
    HasFDerivAt (fun E => ∫ p : ℝ × (Fin d → ℝ),
        exp (-p.1 / τ) / τ * f p.2 * v (p.2 - (p.1 * c) • E)
        ∂(volume.restrict (Ioi (0 : ℝ))).prod (cellMeasure G))
      (-(τ * c) • ∫ k, f k • fderiv ℝ v k ∂cellMeasure G) 0 := by
  obtain ⟨M, hM⟩ := exists_norm_le_of_periodic hG cf pf
  obtain ⟨D, hD⟩ := exists_norm_le_of_periodic hG (cv.continuous_fderiv one_ne_zero)
    (isBoxPeriodic_fderiv pv)
  set w := fun s => exp (-s / τ) / τ with hw
  set μ := cellMeasure G with hμ
  have := isFiniteMeasure_cellMeasure G
  set ν := volume.restrict (Ioi (0 : ℝ)) with hν
  have linw : Integrable (fun s => s * w s) ν := integrableOn_mul_exp_div hτ
  have pos : ∀ᵐ p ∂ν.prod μ, 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  set H : (Fin d → ℝ) → ℝ × (Fin d → ℝ) → ℝ :=
    fun E p => w p.1 * f p.2 * v (p.2 - (p.1 * c) • E) with hH
  have contH : ∀ E, Continuous (H E) := fun E => by
    have h1 : Continuous fun p : ℝ × (Fin d → ℝ) => w p.1 := by
      simp only [hw]
      fun_prop
    exact (h1.mul (cf.comp continuous_snd)).mul (cv.continuous.comp (by fun_prop))
  have intH : ∀ E, Integrable (H E) (ν.prod μ) := fun E =>
    integrable_shifted hτ hG cf pf cv.continuous pv c E
  set H' : (Fin d → ℝ) → ℝ × (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ := fun E p =>
    (-(p.1 * c) * (w p.1 * f p.2)) • fderiv ℝ v (p.2 - (p.1 * c) • E) with hH'
  have dH : HasFDerivAt (fun E => ∫ p, H E p ∂ν.prod μ) (∫ p, H' 0 p ∂ν.prod μ) 0 := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := H) (F' := H') (s := univ)
      (bound := fun p => |c| * (p.1 * w p.1) * (M * D)) univ_mem
      (Eventually.of_forall fun E => (contH E).aestronglyMeasurable) (intH 0) ?_ ?_
      ((linw.const_mul |c|).mul_prod (integrable_const (M * D))) ?_
    · have h1 : Continuous fun p : ℝ × (Fin d → ℝ) => w p.1 := by
        simp only [hw]
        fun_prop
      have h2 : Continuous fun p : ℝ × (Fin d → ℝ) => -(p.1 * c) * (w p.1 * f p.2) :=
        (continuous_fst.mul continuous_const).neg.mul (h1.mul (cf.comp continuous_snd))
      exact (h2.smul ((cv.continuous_fderiv one_ne_zero).comp
        (by fun_prop))).aestronglyMeasurable
    · refine pos.mono fun p hp' E _ => ?_
      have w0 : 0 ≤ w p.1 := div_nonneg (exp_pos _).le hτ.le
      rw [hH']
      dsimp only
      rw [norm_smul, norm_mul, norm_neg, norm_mul, norm_mul, norm_of_nonneg hp'.le,
        norm_of_nonneg w0, Real.norm_eq_abs c]
      refine (mul_le_mul_of_nonneg_left (hD _) (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hM p.2) w0) (mul_nonneg hp'.le (abs_nonneg c)))
        ((norm_nonneg _).trans (hD 0))).trans_eq ?_
      ring
    · refine ae_of_all _ fun p E _ => ?_
      have inner : HasFDerivAt (fun E : Fin d → ℝ => p.2 - (p.1 * c) • E)
          (-((p.1 * c) • ContinuousLinearMap.id ℝ (Fin d → ℝ))) E :=
        ((hasFDerivAt_id E).const_smul (p.1 * c)).const_sub p.2
      have h := ((cv.differentiable one_ne_zero _).hasFDerivAt.comp E inner).const_mul
        (w p.1 * f p.2)
      refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
      simp only [hH', ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.comp_id, _root_.smul_apply, _root_.neg_apply, smul_eq_mul]
      ring
  have value : ∫ p, H' 0 p ∂ν.prod μ
      = -(τ * c) • ∫ k, f k • fderiv ℝ v k ∂μ := by
    have e : H' 0 = fun p => (-(c * (p.1 * w p.1))) • (f p.2 • fderiv ℝ v p.2) := by
      funext p
      simp only [hH', smul_zero, sub_zero, smul_smul]
      congr 1
      ring
    have mean : ∫ s, s * w s ∂ν = τ := integral_mul_exp_div hτ
    rw [e, integral_prod_smul (fun s => -(c * (s * w s))) fun k => f k • fderiv ℝ v k,
      integral_neg, integral_const_mul, mean, mul_comm c]
  rw [← value]
  exact dH

/-- **The linear response**: the current of the stationary solution has at `E = 0` the derivative
`E ↦ σ E`, written with the curvature of the band. -/
private theorem hasFDerivAt_bandCurrent_curvature (hτ : 0 < τ) (hG : ∀ i, 0 < G i)
    (hε : ContDiff ℝ 2 ε) (hp : IsBoxPeriodic G ε) (hF : Continuous F) (i : Fin d) :
    HasFDerivAt (fun E => bandCurrent e ħ τ G ε F E i)
      ((2 * e ^ 2 * τ / ħ) • ∫ k, F (ε k) • fderiv ℝ (fun q => bandVelocity ħ ε q i) k
        ∂cellMeasure G) 0 := by
  have total := ((hasFDerivAt_integral_shifted (G := G) (f := fun k => F (ε k))
    (v := fun k => bandVelocity ħ ε k i) hτ hG (hF.comp hε.continuous)
    (fun j k => by simp only [hp j k]) (contDiff_bandVelocity_apply hε i)
    (isBoxPeriodic_bandVelocity_apply hp i) (e / ħ)).const_mul (-(2 * e))).congr_of_eventuallyEq
    (Eventually.of_forall fun E => bandCurrent_eq_integral_prod hτ hG hε hp hF i E)
  refine total.congr_fderiv ?_
  rw [smul_smul]
  congr 1
  ring

/-- **The two forms of the conductivity**: integration by parts over one period gives
`σᵢⱼ = (2e²τ/ħ) ∫ F(ε) ∂ⱼvᵢ`, the mean of the curvature `∂ᵢ∂ⱼε` over the occupied states. -/
theorem bandConductivity_eq_curvature (hG : ∀ i, 0 < G i) (hε : ContDiff ℝ 2 ε)
    (hp : IsBoxPeriodic G ε) (hF : ContDiff ℝ 1 F) (i j : Fin d) :
    bandConductivity e ħ τ G ε F i j
      = 2 * e ^ 2 * τ / ħ * ∫ k, F (ε k)
          * fderiv ℝ (fun q => bandVelocity ħ ε q i) k (Pi.single j 1) ∂cellMeasure G := by
  have cF : ContDiff ℝ 1 fun k => F (ε k) := hF.comp (hε.of_le one_le_two)
  have parts := setIntegral_periodBox_mul_fderiv hG cF (contDiff_bandVelocity_apply hε i)
    (fun j k => by simp only [hp j k]) (isBoxPeriodic_bandVelocity_apply (ħ := ħ) hp i)
    (Pi.single j 1)
  have chain : ∀ k, fderiv ℝ (fun k => F (ε k)) k (Pi.single j 1)
      = deriv F (ε k) * fderiv ℝ ε k (Pi.single j 1) := by
    intro k
    have h := (hF.differentiable one_ne_zero (ε k)).hasDerivAt.comp_hasFDerivAt k
      (hε.differentiable two_ne_zero k).hasFDerivAt
    have h' := DFunLike.congr_fun h.fderiv (Pi.single j 1)
    simpa only [Function.comp_def, _root_.smul_apply, smul_eq_mul] using h'
  have h : ∫ k in periodBox G, 2 * (bandVelocity ħ ε k i * bandVelocity ħ ε k j)
        * (-deriv F (ε k))
      = 2 / ħ * ∫ k in periodBox G, F (ε k)
          * fderiv ℝ (fun q => bandVelocity ħ ε q i) k (Pi.single j 1) := by
    rw [parts, mul_neg, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only [chain]
    simp only [bandVelocity]
    ring
  rw [bandConductivity, integral_cellMeasure, integral_cellMeasure, h, smul_eq_mul, smul_eq_mul]
  ring

/-- **Ohm's law for a band**: the derivative of the current of the stationary solution at `E = 0`
is the conductivity `σ`. -/
theorem hasFDerivAt_bandCurrent (hτ : 0 < τ) (hG : ∀ i, 0 < G i) (hε : ContDiff ℝ 2 ε)
    (hp : IsBoxPeriodic G ε) (hF : ContDiff ℝ 1 F) (i : Fin d) :
    HasFDerivAt (fun E => bandCurrent e ħ τ G ε F E i)
      (∑ j, bandConductivity e ħ τ G ε F i j
        • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) 0 := by
  refine (hasFDerivAt_bandCurrent_curvature hτ hG hε hp hF.continuous i).congr_fderiv ?_
  have cv := contDiff_bandVelocity_apply (ħ := ħ) hε i
  have int : Integrable (fun k => F (ε k) • fderiv ℝ (fun q => bandVelocity ħ ε q i) k)
      (cellMeasure G) :=
    integrable_cellMeasure ((hF.continuous.comp hε.continuous).smul
      (cv.continuous_fderiv one_ne_zero))
  refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℝ (Fin d)).ext fun j => ?_)
  simp only [ContinuousLinearMap.coe_coe, Pi.basisFun_apply, _root_.smul_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.integral_apply int, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun l _ h => by rw [Pi.single_eq_of_ne h, mul_zero]) (by simp),
    Pi.single_eq_same, mul_one, bandConductivity_eq_curvature hG hε hp hF]

/-- **Symmetry** of the conductivity. -/
theorem bandConductivity_symm (i j : Fin d) :
    bandConductivity e ħ τ G ε F i j = bandConductivity e ħ τ G ε F j i := by
  simp only [bandConductivity, mul_comm (bandVelocity ħ ε _ i)]

/-- **The conductivity is positive semidefinite** if the distribution decreases with the energy:
the field does not take energy from the heat bath. -/
theorem bandConductivity_nonneg (hτ : 0 ≤ τ) (hε : ContDiff ℝ 1 ε) (hF : ContDiff ℝ 1 F)
    (hanti : Antitone F) (ξ : Fin d → ℝ) :
    0 ≤ ∑ i, ∑ j, ξ i * ξ j * bandConductivity e ħ τ G ε F i j := by
  have cv : ∀ i, Continuous fun k => bandVelocity ħ ε k i := fun i =>
    (continuous_apply i).comp (continuous_bandVelocity hε)
  have cd : Continuous fun k => deriv F (ε k) :=
    (hF.continuous_deriv le_rfl).comp hε.continuous
  have int : ∀ i j, Integrable (fun k => ξ i * ξ j
      * (2 * (bandVelocity ħ ε k i * bandVelocity ħ ε k j) * (-deriv F (ε k))))
      (cellMeasure G) := fun i j => integrable_cellMeasure
    (continuous_const.mul ((continuous_const.mul ((cv i).mul (cv j))).mul cd.neg))
  have e1 : ∑ i, ∑ j, ξ i * ξ j * bandConductivity e ħ τ G ε F i j
      = e ^ 2 * τ * ∫ k, 2 * (∑ i, ξ i * bandVelocity ħ ε k i) ^ 2 * (-deriv F (ε k))
          ∂cellMeasure G := by
    have e2 : ∀ k, 2 * (∑ i, ξ i * bandVelocity ħ ε k i) ^ 2 * (-deriv F (ε k))
        = ∑ i, ∑ j, ξ i * ξ j
          * (2 * (bandVelocity ħ ε k i * bandVelocity ħ ε k j) * (-deriv F (ε k))) := by
      intro k
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e2]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => int i j,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => int i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bandConductivity, integral_const_mul]
    ring
  rw [e1]
  refine mul_nonneg (mul_nonneg (sq_nonneg e) hτ) (integral_nonneg fun k => ?_)
  exact mul_nonneg (by positivity) (neg_nonneg.2 hanti.deriv_nonpos)

/-- **Only the states near the Fermi surface conduct** at low temperature: for Fermi's
distribution the contribution to the conductivity integral of the states with `|ε - μ| ≥ δ`
vanishes for `T → 0`. -/
theorem tendsto_conductivity_away_fermi_surface (hε : ContDiff ℝ 1 ε) (μ : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (i j : Fin d) :
    Tendsto (fun T => ∫ k in {k | δ ≤ |ε k - μ|},
        2 * (bandVelocity ħ ε k i * bandVelocity ħ ε k j)
          * (fermiWeight ((ε k - μ) / T) / T) ∂cellMeasure G) (𝓝[>] 0) (𝓝 0) := by
  have cv : ∀ i, Continuous fun k => bandVelocity ħ ε k i := fun i =>
    (continuous_apply i).comp (continuous_bandVelocity hε)
  have int : Integrable (fun k => ‖2 * (bandVelocity ħ ε k i * bandVelocity ħ ε k j)‖)
      (cellMeasure G) :=
    (integrable_cellMeasure (continuous_const.mul ((cv i).mul (cv j)))).norm
  have lim : Tendsto (fun T : ℝ => exp (-(δ / T)) / T) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop hδ)
    have h2 := h.const_mul δ⁻¹
    rw [mul_zero] at h2
    refine h2.congr fun T => ?_
    have := hδ.ne'
    simp only [Function.comp_apply, pow_one, ← div_eq_mul_inv]
    field_simp
  have lim' := lim.mul_const (∫ k, ‖2 * (bandVelocity ħ ε k i * bandVelocity ħ ε k j)‖
    ∂cellMeasure G)
  rw [zero_mul] at lim'
  refine squeeze_zero_norm' ?_ lim'
  refine eventually_mem_nhdsWithin.mono fun T (hT : 0 < T) => ?_
  have meas : MeasurableSet {k | δ ≤ |ε k - μ|} :=
    measurableSet_le measurable_const (hε.continuous.sub continuous_const).abs.measurable
  rw [← integral_indicator meas, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (int.const_mul _) (ae_of_all _ fun k => ?_)
  refine (norm_indicator_eq_indicator_norm _ k).trans_le ?_
  refine Set.indicator_le' (g := fun q => exp (-(δ / T)) / T
    * ‖2 * (bandVelocity ħ ε q i * bandVelocity ħ ε q j)‖)
    (fun q (hq : q ∈ {k | δ ≤ |ε k - μ|}) => ?_) (fun q _ => by positivity) k
  replace hq : δ ≤ |ε q - μ| := hq
  have w : fermiWeight ((ε q - μ) / T) ≤ exp (-(δ / T)) := by
    refine (fermiWeight_le_exp_neg_abs _).trans (exp_le_exp.2 (neg_le_neg ?_))
    rw [abs_div, abs_of_pos hT]
    exact div_le_div_of_nonneg_right hq hT.le
  rw [norm_mul, norm_of_nonneg (div_nonneg (fermiWeight_pos _).le hT.le), mul_comm]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right w hT.le) (norm_nonneg _)

end PhysicsMath.CondensedMatter.ElectronTransport
