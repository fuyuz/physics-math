module

public import PhysicsMath.Mathematics.LowerBound
public import PhysicsMath.Mathematics.ZeroWeakGradient
public import PhysicsMath.QuantumMechanics.Hydrogen.RadialEigenfunctions
public import PhysicsMath.QuantumMechanics.Spectral.BornRule

/-!
# Stability of the hydrogen atom and its ground state

The energy of the hydrogen atom is bounded from below, `⟨ψ, H ψ⟩ ≥ E₁ ‖ψ‖²` with
`E₁ = -m κ²/(2ħ²)`, and for `κ > 0` the bound is attained exactly by the multiples of
`ψ₁ = e^{-‖x‖/a₀}`, with the Bohr radius `a₀ = ħ²/(m κ)`. Hence the atom has a ground state, it is
unique up to a factor, and a measurement of the energy never gives a value below `E₁`. A classical
particle in the same potential has no lowest energy: on a circular orbit of radius `R` it is
`-κ/(2R)`.

Everything follows from one identity: with `α = m κ/ħ²`,
`(ħ²/2m) ∑ᵢ ‖∂ᵢψ + α (xᵢ/‖x‖) ψ‖² = ⟨ψ, H ψ⟩ - E₁ ‖ψ‖²`, because `div (x/‖x‖) = 2/‖x‖`. It is
proved for Schwartz functions, which are a core of `H`. The assumptions are those of
`Hamiltonian.lean`.

## Main definitions
- `HydrogenAtom.groundStateEnergy`: `E₁ = -m κ²/(2ħ²)`
- `HydrogenAtom.bohrRadius`: `a₀ = ħ²/(m κ)`
- `HydrogenAtom.groundState`: `ψ₁ = e^{-‖x‖/a₀}`, not normalized

## Main results
- `HydrogenAtom.groundStateEnergy_mul_norm_sq_le`: **stability**
- `HydrogenAtom.hamiltonian_groundState`: `H ψ₁ = E₁ ψ₁`
- `HydrogenAtom.eq_smul_groundState`: **the ground state is unique up to a factor**
- `HydrogenAtom.bijective_hamiltonian_sub`: no spectrum below `E₁`
- `HydrogenAtom.ae_groundStateEnergy_le`: a measurement of the energy gives `≥ E₁` with
  probability one

## References
- E. H. Lieb, *The stability of matter*, Rev. Mod. Phys. **48**, 553 (1976)
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* II, §X.2
-/

@[expose] public section

open MeasureTheory Filter SchwartzMap Set LineDeriv Laplacian
open scoped InnerProductSpace ComplexConjugate Topology ContDiff

namespace PhysicsMath.QuantumMechanics.Hydrogen

open Mathematics Unbounded Spectral

namespace HydrogenAtom

variable (o : HydrogenAtom)

/-- The ground state energy `E₁ = -m κ²/(2ħ²)`. -/
noncomputable def groundStateEnergy : ℝ := -(o.mass * o.coupling ^ 2) / (2 * o.hbar ^ 2)

/-- The Bohr radius `a₀ = ħ²/(m κ)`. -/
noncomputable def bohrRadius : ℝ := o.hbar ^ 2 / (o.mass * o.coupling)

theorem bohrRadius_pos (h : 0 < o.coupling) : 0 < o.bohrRadius := by
  have := o.hbar_pos
  have := o.mass_pos
  unfold bohrRadius
  positivity

/-- `α = m κ/ħ²`, the inverse of the Bohr radius. -/
noncomputable def inverseRadius : ℝ := o.mass * o.coupling / o.hbar ^ 2

theorem inverseRadius_eq_inv : o.inverseRadius = o.bohrRadius⁻¹ := by
  rw [inverseRadius, bohrRadius, inv_div]

/-- `(ħ²/2m) α² = -E₁`. -/
theorem kineticCoeff_mul_inverseRadius_sq :
    o.kineticCoeff * o.inverseRadius ^ 2 = -o.groundStateEnergy := by
  have := o.hbar_pos.ne'
  have := o.mass_pos.ne'
  rw [kineticCoeff, inverseRadius, groundStateEnergy]
  field_simp

/-- `(ħ²/2m) 2α = κ`. -/
theorem kineticCoeff_mul_inverseRadius :
    o.kineticCoeff * (2 * o.inverseRadius) = o.coupling := by
  have := o.hbar_pos.ne'
  have := o.mass_pos.ne'
  rw [kineticCoeff, inverseRadius]
  field_simp

/-! ### The identity behind the lower bound -/

/-- The `i`-th component `xᵢ/‖x‖` of the radial unit vector. -/
noncomputable def radialUnit (i : Fin 3) (x : ℝ³) : ℂ := ((x i / ‖x‖ : ℝ) : ℂ)

theorem isBddMeasurable_radialUnit (i : Fin 3) : IsBddMeasurable (radialUnit i) := by
  refine ⟨Complex.measurable_ofReal.comp
    ((PiLp.continuous_apply 2 _ i).measurable.div measurable_norm), 1, fun x => ?_⟩
  rw [radialUnit, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm]
  exact div_le_one_of_le₀ (abs_coord_le_norm x i) (norm_nonneg _)

/-- `∂ᵢψ + α (xᵢ/‖x‖) ψ` for a Schwartz function `ψ`. -/
private noncomputable def shifted (f : 𝓢(ℝ³, ℂ)) (i : Fin 3) : L²(ℝ³) :=
  (∂_{unitVec i} f : 𝓢(ℝ³, ℂ)).toLp 2 volume
    + (o.inverseRadius : ℂ) • mulCLM (radialUnit i) (f.toLp 2 volume)

private theorem norm_sq_eq_integral (F : L²(ℝ³)) {u : ℝ³ → ℂ} (h : F =ᵐ[volume] u) :
    ‖F‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  have h1 := L2.inner_def (𝕜 := ℂ) F F
  rw [inner_self_eq_norm_sq_to_K] at h1
  simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h1
  rw [integral_ofReal] at h1
  refine (RCLike.ofReal_injective h1).trans (integral_congr_ae ?_)
  filter_upwards [h] with x hx
  rw [hx]

private theorem hasLineDerivAt_norm_sq (f : 𝓢(ℝ³, ℂ)) (x : ℝ³) (i : Fin 3) :
    HasLineDerivAt ℝ (fun y => ‖f y‖ ^ 2)
      (2 * (conj (f x) * (∂_{unitVec i} f : 𝓢(ℝ³, ℂ)) x).re) x (unitVec i) := by
  have h := (f.differentiableAt (x := x)).hasFDerivAt.hasLineDerivAt (unitVec i)
  rw [HasLineDerivAt] at h ⊢
  have h2 := h.norm_sq
  simp only [zero_smul, add_zero] at h2
  refine h2.congr_deriv ?_
  rw [Complex.inner, lineDerivOp_apply_eq_fderiv, mul_comm (conj _)]

private theorem integrable_norm_sq (f : 𝓢(ℝ³, ℂ)) : Integrable fun x => ‖f x‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp
    (f.memLp 2 two_ne_zero volume)

private theorem integrable_re_conj_mul (f g : 𝓢(ℝ³, ℂ)) :
    Integrable fun x => 2 * (conj (f x) * g x).re := by
  have h : Integrable fun x => conj (f x) * g x := by
    obtain ⟨B, hB⟩ : ∃ B, ∀ x, ‖g x‖ ≤ B :=
      ⟨‖g.toBoundedContinuousFunction‖, g.toBoundedContinuousFunction.norm_coe_le_norm⟩
    refine (f.integrable.norm.mul_const B).mono'
      ((Complex.continuous_conj.comp f.continuous).mul g.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)
  exact h.re.const_mul 2

/-- The identity with the smooth radius `√(‖x‖² + ε²)` in place of `‖x‖`. -/
private theorem sum_integral_soft (f : 𝓢(ℝ³, ℂ)) {ε : ℝ} (hε : ε ≠ 0) (α : ℝ) :
    ∑ i, ∫ x, ‖(∂_{unitVec i} f : 𝓢(ℝ³, ℂ)) x + ((α * (x i / softRadius ε x) : ℝ) : ℂ) * f x‖ ^ 2
      = (∑ i, ∫ x, ‖(∂_{unitVec i} f : 𝓢(ℝ³, ℂ)) x‖ ^ 2)
        + α ^ 2 * (∫ x, ‖x‖ ^ 2 / softRadius ε x ^ 2 * ‖f x‖ ^ 2)
        - α * ∫ x, (3 / softRadius ε x - ‖x‖ ^ 2 / softRadius ε x ^ 3) * ‖f x‖ ^ 2 := by
  have hρc := continuous_softRadius ε
  have hρp := softRadius_pos hε
  have hρ0 : ∀ x, softRadius ε x ≠ 0 := fun x => (hρp x).ne'
  set u : Fin 3 → ℝ³ → ℝ := fun i x => x i / softRadius ε x with hu
  set v : Fin 3 → ℝ³ → ℝ := fun i x => 1 / softRadius ε x - x i ^ 2 / softRadius ε x ^ 3 with hv
  set d : Fin 3 → ℝ³ → ℝ :=
    fun i x => 2 * (conj (f x) * (∂_{unitVec i} f : 𝓢(ℝ³, ℂ)) x).re with hd
  have huc : ∀ i, Continuous (u i) := fun i =>
    (PiLp.continuous_apply 2 _ i).div hρc hρ0
  have hvc : ∀ i, Continuous (v i) := fun i =>
    (continuous_const.div hρc hρ0).sub (((PiLp.continuous_apply 2 _ i).pow 2).div (hρc.pow 3)
      fun x => pow_ne_zero 3 (hρ0 x))
  have hu1 : ∀ i x, ‖u i x‖ ≤ 1 := fun i x => abs_coord_div_softRadius_le ε x i
  have hv1 : ∀ i x, ‖v i x‖ ≤ 2 / |ε| := by
    intro i x
    have hε' : 0 < |ε| := abs_pos.mpr hε
    have hρε : |ε| ≤ softRadius ε x := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have e : v i x = 1 / softRadius ε x * (1 - u i x ^ 2) := by
      have := hρ0 x
      simp only [hu, hv]
      field_simp
    have h1 : |1 - u i x ^ 2| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      have h2 : |u i x ^ 2| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hu1 i x)
      rw [abs_one]
      linarith
    rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos (one_div_pos.mpr (hρp x)),
      show 2 / |ε| = 1 / |ε| * 2 by ring]
    exact mul_le_mul (one_div_le_one_div_of_le hε' hρε) h1 (abs_nonneg _) (by positivity)
  have hf2 := integrable_norm_sq f
  have hdi : ∀ i, Integrable (d i) := fun i => integrable_re_conj_mul f _
  have hud : ∀ i, Integrable fun x => u i x * d i x := fun i =>
    (hdi i).bdd_mul (huc i).aestronglyMeasurable (Eventually.of_forall (hu1 i))
  have hvf : ∀ i, Integrable fun x => v i x * ‖f x‖ ^ 2 := fun i =>
    hf2.bdd_mul (hvc i).aestronglyMeasurable (Eventually.of_forall (hv1 i))
  have huf : ∀ i, Integrable fun x => u i x * ‖f x‖ ^ 2 := fun i =>
    hf2.bdd_mul (huc i).aestronglyMeasurable (Eventually.of_forall (hu1 i))
  have huuf : ∀ i, Integrable fun x => u i x ^ 2 * ‖f x‖ ^ 2 := fun i =>
    hf2.bdd_mul (c := 1) ((huc i).pow 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hu1 i x))
  -- integration by parts
  have hibp : ∀ i, ∫ x, u i x * d i x = -∫ x, v i x * ‖f x‖ ^ 2 := by
    intro i
    have hderiv : ∀ x, HasLineDerivAt ℝ (u i) (v i x) x (unitVec i) := by
      intro x
      have hρ := hasLineDerivAt_softRadius hε x i
      have h0 : x + (0 : ℝ) • unitVec i = x := by simp
      have hxi : HasDerivAt (fun t : ℝ => (x + t • unitVec i) i) 1 0 := by
        have e : (fun t : ℝ => (x + t • unitVec i) i) = fun t => x i + t := by
          funext t
          simp
        rw [e]
        exact (hasDerivAt_id (0 : ℝ)).const_add (x i)
      rw [HasLineDerivAt] at hρ ⊢
      have h1 := hxi.div hρ (by rw [h0]; exact hρ0 x)
      rw [h0] at h1
      refine h1.congr_deriv ?_
      have := hρ0 x
      simp only [hv]
      field_simp
    have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := volume) (B := ContinuousLinearMap.mul ℝ ℝ) (v := unitVec i)
      (f := u i) (f' := v i) (g := fun x => ‖f x‖ ^ 2) (g' := d i)
      (hvf i) (hud i) (huf i) (fun x _ => hderiv x)
      (fun x _ => hasLineDerivAt_norm_sq f x i)
    exact h
  have hexp : ∀ i x, ‖(∂_{unitVec i} f : 𝓢(ℝ³, ℂ)) x + ((α * u i x : ℝ) : ℂ) * f x‖ ^ 2
      = ‖(∂_{unitVec i} f : 𝓢(ℝ³, ℂ)) x‖ ^ 2 + α ^ 2 * (u i x ^ 2 * ‖f x‖ ^ 2)
        + α * (u i x * d i x) := by
    intro i x
    simp only [hd, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hterm : ∀ i, ∫ x, ‖(∂_{unitVec i} f : 𝓢(ℝ³, ℂ)) x + ((α * u i x : ℝ) : ℂ) * f x‖ ^ 2
      = (∫ x, ‖(∂_{unitVec i} f : 𝓢(ℝ³, ℂ)) x‖ ^ 2)
        + α ^ 2 * (∫ x, u i x ^ 2 * ‖f x‖ ^ 2) - α * ∫ x, v i x * ‖f x‖ ^ 2 := by
    intro i
    have h1 := integrable_norm_sq (∂_{unitVec i} f : 𝓢(ℝ³, ℂ))
    simp_rw [hexp]
    rw [integral_add, integral_add h1 ((huuf i).const_mul _), integral_const_mul,
      integral_const_mul, hibp]
    · ring
    · exact h1.add ((huuf i).const_mul _)
    · exact (hud i).const_mul _
  have hsumu : ∑ i, ∫ x, u i x ^ 2 * ‖f x‖ ^ 2
      = ∫ x, ‖x‖ ^ 2 / softRadius ε x ^ 2 * ‖f x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun i _ => huuf i]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hu, div_pow]
    rw [← Finset.sum_mul, ← Finset.sum_div, sum_coord_sq]
  have hsumv : ∑ i, ∫ x, v i x * ‖f x‖ ^ 2
      = ∫ x, (3 / softRadius ε x - ‖x‖ ^ 2 / softRadius ε x ^ 3) * ‖f x‖ ^ 2 := by
    rw [← integral_finsetSum _ fun i _ => hvf i]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib,
      ← Finset.sum_div Finset.univ (fun i => x i ^ 2), sum_coord_sq]
    simp [div_eq_mul_inv]
  change ∑ i, ∫ x, ‖(∂_{unitVec i} f : 𝓢(ℝ³, ℂ)) x + ((α * u i x : ℝ) : ℂ) * f x‖ ^ 2 = _
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsumu, hsumv]

/-- `‖ψ‖²/‖x‖` is integrable for a Schwartz function. -/
private theorem integrable_inv_norm_mul (f : 𝓢(ℝ³, ℂ)) :
    Integrable fun x => ‖x‖⁻¹ * ‖f x‖ ^ 2 := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, ‖f x‖ ≤ B :=
    ⟨‖f.toBoundedContinuousFunction‖, f.toBoundedContinuousFunction.norm_coe_le_norm⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h1 : Integrable ((Metric.ball (0 : ℝ³) 1).indicator fun x => (‖x‖ ^ 2)⁻¹) :=
    integrable_indicator_inv_norm_sq finrank_euclideanSpace_fin
  refine ((h1.const_mul (B ^ 2)).add (integrable_norm_sq f)).mono'
    (measurable_norm.inv.aestronglyMeasurable.mul (f.continuous.norm.pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
  by_cases hx : x ∈ Metric.ball (0 : ℝ³) 1
  · rw [indicator_of_mem hx]
    rw [mem_ball_zero_iff] at hx
    refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
    rcases eq_or_lt_of_le (norm_nonneg x) with h0 | h0
    · rw [← h0]
      simp
    rw [mul_comm]
    refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2) ?_ (by positivity)
      (by positivity)
    refine inv_anti₀ (pow_pos h0 2) ?_
    nlinarith
  · rw [indicator_of_notMem hx, mul_zero, zero_add]
    rw [mem_ball_zero_iff, not_lt] at hx
    exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ hx)

/-- `∑ᵢ ‖∂ᵢψ + α (xᵢ/‖x‖) ψ‖²` in terms of integrals. -/
private theorem sum_norm_sq_shifted (f : 𝓢(ℝ³, ℂ)) :
    ∑ i, ‖o.shifted f i‖ ^ 2
      = (∑ i, ∫ x, ‖(∂_{unitVec i} f : 𝓢(ℝ³, ℂ)) x‖ ^ 2)
        + o.inverseRadius ^ 2 * (∫ x, ‖f x‖ ^ 2)
        - o.inverseRadius * ∫ x, 2 * ‖x‖⁻¹ * ‖f x‖ ^ 2 := by
  set α := o.inverseRadius with hα
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, ε n ≠ 0 := fun n => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hf2 := integrable_norm_sq f
  have hsh : ∀ i, o.shifted f i =ᵐ[volume] fun x =>
      (∂_{unitVec i} f : 𝓢(ℝ³, ℂ)) x + ((α * (x i / ‖x‖) : ℝ) : ℂ) * f x := by
    intro i
    filter_upwards [Lp.coeFn_add ((∂_{unitVec i} f : 𝓢(ℝ³, ℂ)).toLp 2 volume)
        ((α : ℂ) • mulCLM (radialUnit i) (f.toLp 2 volume)),
      Lp.coeFn_smul (α : ℂ) (mulCLM (radialUnit i) (f.toLp 2 volume)),
      mulCLM_ae (isBddMeasurable_radialUnit i) (f.toLp 2 volume),
      (∂_{unitVec i} f : 𝓢(ℝ³, ℂ)).coeFn_toLp two_ne_zero volume,
      f.coeFn_toLp two_ne_zero volume] with x h1 h2 h3 h4 h5
    rw [shifted, ← hα, h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, radialUnit,
      smul_eq_mul]
    push_cast
    ring
  have hlhs : Tendsto (fun n => ∑ i, ∫ x, ‖(∂_{unitVec i} f : 𝓢(ℝ³, ℂ)) x
      + ((α * (x i / softRadius (ε n) x) : ℝ) : ℂ) * f x‖ ^ 2) atTop
      (𝓝 (∑ i, ‖o.shifted f i‖ ^ 2)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    rw [norm_sq_eq_integral _ (hsh i)]
    refine tendsto_integral_of_dominated_convergence
      (fun x => 2 * ‖(∂_{unitVec i} f : 𝓢(ℝ³, ℂ)) x‖ ^ 2 + 2 * α ^ 2 * ‖f x‖ ^ 2)
      (fun n => ?_) ?_ (fun n => Eventually.of_forall fun x => ?_) ?_
    · have hu : Continuous fun x : ℝ³ => x i / softRadius (ε n) x :=
        (PiLp.continuous_apply 2 _ i).div (continuous_softRadius _)
          fun x => (softRadius_pos (hε n) x).ne'
      exact (((∂_{unitVec i} f : 𝓢(ℝ³, ℂ)).continuous.add ((Complex.continuous_ofReal.comp
        (continuous_const.mul hu)).mul f.continuous)).norm.pow 2).aestronglyMeasurable
    · exact ((integrable_norm_sq _).const_mul 2).add (hf2.const_mul _)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖((α * (x i / softRadius (ε n) x) : ℝ) : ℂ) * f x‖ ≤ |α| * ‖f x‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
          (abs_coord_div_softRadius_le _ x i)) (norm_nonneg _)
      have h2 := (norm_add_le _ _).trans
        (add_le_add (le_refl ‖(∂_{unitVec i} f : 𝓢(ℝ³, ℂ)) x‖) h1)
      refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
      refine (add_sq_le).trans_eq ?_
      rw [mul_pow, sq_abs]
      ring
    · filter_upwards [volume.ae_ne (0 : ℝ³)] with x hx
      have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have h1 : Tendsto (fun n => α * (x i / softRadius (ε n) x)) atTop (𝓝 (α * (x i / ‖x‖))) :=
        (tendsto_const_nhds.div (tendsto_softRadius hε0 x) hr).const_mul α
      exact ((tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto _).comp h1).mul
        tendsto_const_nhds)).norm.pow 2)
  have hA : Tendsto (fun n => ∫ x, ‖x‖ ^ 2 / softRadius (ε n) x ^ 2 * ‖f x‖ ^ 2) atTop
      (𝓝 (∫ x, ‖f x‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ ^ 2) (fun n => ?_) hf2
      (fun n => Eventually.of_forall fun x => ?_) ?_
    · exact (((continuous_norm.pow 2).div ((continuous_softRadius _).pow 2)
        fun x => pow_ne_zero 2 (softRadius_pos (hε n) x).ne').mul
          (f.continuous.norm.pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      rw [softRadius_sq]
      exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
    · filter_upwards [volume.ae_ne (0 : ℝ³)] with x hx
      have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have h := ((tendsto_const_nhds (x := ‖x‖ ^ 2)).div
        ((tendsto_softRadius hε0 x).pow 2) (pow_ne_zero 2 hr)).mul
          (tendsto_const_nhds (x := ‖f x‖ ^ 2))
      rwa [div_self (pow_ne_zero 2 hr), one_mul] at h
  have hB : Tendsto (fun n => ∫ x, (3 / softRadius (ε n) x
      - ‖x‖ ^ 2 / softRadius (ε n) x ^ 3) * ‖f x‖ ^ 2) atTop
      (𝓝 (∫ x, 2 * ‖x‖⁻¹ * ‖f x‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 3 * (‖x‖⁻¹ * ‖f x‖ ^ 2))
      (fun n => ?_) ((integrable_inv_norm_mul f).const_mul 3) (fun n => ?_) ?_
    · have hρc := continuous_softRadius (ε n)
      have hρ0 : ∀ x, softRadius (ε n) x ≠ 0 := fun x => (softRadius_pos (hε n) x).ne'
      exact (((continuous_const.div hρc hρ0).sub ((continuous_norm.pow 2).div (hρc.pow 3)
        fun x => pow_ne_zero 3 (hρ0 x))).mul (f.continuous.norm.pow 2)).aestronglyMeasurable
    · filter_upwards [volume.ae_ne (0 : ℝ³)] with x hx
      have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      set ρ := softRadius (ε n) x with hρ
      have hρp : 0 < ρ := softRadius_pos (hε n) x
      have hrρ : ‖x‖ ≤ ρ := norm_le_softRadius _ x
      have h1 : ‖x‖ ^ 2 / ρ ^ 3 ≤ 1 / ρ := by
        rw [div_le_div_iff₀ (pow_pos hρp 3) hρp]
        have h := pow_le_pow_left₀ hr.le hrρ 2
        nlinarith [mul_le_mul_of_nonneg_right h hρp.le]
      have h2 : 1 / ρ ≤ ‖x‖⁻¹ := by
        rw [one_div]
        exact inv_anti₀ hr hrρ
      have h3 : (0 : ℝ) ≤ ‖x‖ ^ 2 / ρ ^ 3 := by positivity
      have e : (3 : ℝ) / ρ = 3 * (1 / ρ) := by ring
      have h4 : (0 : ℝ) ≤ 3 / ρ - ‖x‖ ^ 2 / ρ ^ 3 := by
        have : (0 : ℝ) ≤ 1 / ρ := by positivity
        linarith
      rw [norm_mul, Real.norm_of_nonneg h4, Real.norm_of_nonneg (sq_nonneg _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    · filter_upwards [volume.ae_ne (0 : ℝ³)] with x hx
      have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hρ := tendsto_softRadius hε0 x
      have h := (((tendsto_const_nhds (x := (3 : ℝ))).div hρ hr).sub
        ((tendsto_const_nhds (x := ‖x‖ ^ 2)).div (hρ.pow 3) (pow_ne_zero 3 hr))).mul
          (tendsto_const_nhds (x := ‖f x‖ ^ 2))
      have e : 3 / ‖x‖ - ‖x‖ ^ 2 / ‖x‖ ^ 3 = 2 * ‖x‖⁻¹ := by
        field_simp
        ring
      rwa [e] at h
  refine tendsto_nhds_unique hlhs ?_
  refine (((hA.const_mul (α ^ 2)).const_add _).sub (hB.const_mul α)).congr fun n => ?_
  exact (sum_integral_soft f (hε n) α).symm

/-- `⟨ψ, H ψ⟩` of a Schwartz function in terms of integrals. -/
private theorem re_inner_hamiltonian_toLp (f : 𝓢(ℝ³, ℂ))
    (h : f.toLp 2 volume ∈ o.kinetic.domain) :
    (⟪f.toLp 2 volume, o.kinetic ⟨_, h⟩ + o.potential ⟨_, o.domain_kinetic_le h⟩⟫_ℂ).re
      = o.kineticCoeff * (∑ i, ∫ x, ‖(∂_{unitVec i} f : 𝓢(ℝ³, ℂ)) x‖ ^ 2)
        - o.coupling * ∫ x, ‖x‖⁻¹ * ‖f x‖ ^ 2 := by
  have hkin : o.kinetic ⟨_, h⟩ = ((-o.kineticCoeff : ℂ) • Δ f).toLp 2 volume :=
    (o.kinetic_toLp f).2
  have h1 : (⟪f.toLp 2 volume, o.potential ⟨_, o.domain_kinetic_le h⟩⟫_ℂ).re
      = -(o.coupling * ∫ x, ‖x‖⁻¹ * ‖f x‖ ^ 2) := by
    have e : ⟪f.toLp 2 volume, o.potential ⟨_, o.domain_kinetic_le h⟩⟫_ℂ
        = ((∫ x, -o.coupling * (‖x‖⁻¹ * ‖f x‖ ^ 2) : ℝ) : ℂ) := by
      rw [L2.inner_def, ← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [o.potential_ae ⟨_, o.domain_kinetic_le h⟩,
        f.coeFn_toLp two_ne_zero volume] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_assoc, Complex.mul_conj', coulombPotential]
      push_cast
      ring
    rw [e, Complex.ofReal_re, integral_const_mul, neg_mul]
  have h2 : (⟪f.toLp 2 volume, o.kinetic ⟨_, h⟩⟫_ℂ).re
      = o.kineticCoeff * ∑ i, ∫ x, ‖(∂_{unitVec i} f : 𝓢(ℝ³, ℂ)) x‖ ^ 2 := by
    set L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
      (ContinuousLinearMap.mul ℝ ℂ).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) with hL
    have hLa : ∀ a b, L a b = conj a * b := fun _ _ => rfl
    have hint : ∀ g g' : 𝓢(ℝ³, ℂ), Integrable fun x => conj (g x) * g' x := by
      intro g g'
      obtain ⟨B, hB⟩ : ∃ B, ∀ x, ‖g' x‖ ≤ B :=
        ⟨‖g'.toBoundedContinuousFunction‖, g'.toBoundedContinuousFunction.norm_coe_le_norm⟩
      refine (g.integrable.norm.mul_const B).mono'
        ((Complex.continuous_conj.comp g.continuous).mul g'.continuous).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)
    have hibp : ∀ i, ∫ x, conj (f x)
        * (∂_{unitVec i} (∂_{unitVec i} f) : 𝓢(ℝ³, ℂ)) x
        = -((∫ x, ‖(∂_{unitVec i} f : 𝓢(ℝ³, ℂ)) x‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      have h := integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) f
        (∂_{unitVec i} f : 𝓢(ℝ³, ℂ)) L (unitVec i)
      simp only [hLa] at h
      rw [h, ← integral_complex_ofReal]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Complex.conj_mul', Complex.ofReal_pow]
    have e : ⟪f.toLp 2 volume, o.kinetic ⟨_, h⟩⟫_ℂ
        = (-o.kineticCoeff : ℂ) * ∑ i, ∫ x, conj (f x)
          * (∂_{unitVec i} (∂_{unitVec i} f) : 𝓢(ℝ³, ℂ)) x := by
      rw [hkin, L2.inner_def, ← integral_finsetSum _ fun i _ => hint _ _, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [((-o.kineticCoeff : ℂ) • Δ f).coeFn_toLp two_ne_zero volume,
        f.coeFn_toLp two_ne_zero volume] with x h1 h2
      have hΔ : (Δ f : 𝓢(ℝ³, ℂ)) x
          = ∑ i, (∂_{unitVec i} (∂_{unitVec i} f) : 𝓢(ℝ³, ℂ)) x := by
        rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ), sum_apply]
        simp only [EuclideanSpace.basisFun_apply]
      rw [h1, h2, smul_apply, RCLike.inner_apply, smul_eq_mul, hΔ, ← Finset.mul_sum]
      ring
    rw [e]
    simp_rw [hibp]
    rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum, neg_mul_neg, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [inner_add_right, Complex.add_re, h1, h2, sub_eq_add_neg]

/-- **The identity behind the lower bound**, for Schwartz functions. -/
private theorem kineticCoeff_mul_sum_norm_sq_shifted (f : 𝓢(ℝ³, ℂ))
    (h : f.toLp 2 volume ∈ o.kinetic.domain) :
    o.kineticCoeff * ∑ i, ‖o.shifted f i‖ ^ 2
      = (⟪f.toLp 2 volume, o.kinetic ⟨_, h⟩ + o.potential ⟨_, o.domain_kinetic_le h⟩⟫_ℂ).re
        - o.groundStateEnergy * ‖f.toLp 2 volume‖ ^ 2 := by
  have hn : ‖f.toLp 2 volume‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
    norm_sq_eq_integral _ (f.coeFn_toLp two_ne_zero volume)
  have h2 : ∫ x, 2 * ‖x‖⁻¹ * ‖f x‖ ^ 2 = 2 * ∫ x, ‖x‖⁻¹ * ‖f x‖ ^ 2 := by
    rw [← integral_const_mul]
    simp_rw [mul_assoc]
  rw [o.sum_norm_sq_shifted, o.re_inner_hamiltonian_toLp f h, h2, hn]
  linear_combination (∫ x, ‖f x‖ ^ 2) * o.kineticCoeff_mul_inverseRadius_sq
    - (∫ x, ‖x‖⁻¹ * ‖f x‖ ^ 2) * o.kineticCoeff_mul_inverseRadius

/-- Along an approximating sequence of Schwartz functions the left side of the identity tends to
`⟨ψ, H ψ⟩ - E₁ ‖ψ‖²`. -/
private theorem exists_tendsto_shifted (ψ : o.hamiltonian.1.domain) :
    ∃ f : ℕ → 𝓢(ℝ³, ℂ), Tendsto (fun n => (f n).toLp 2 volume) atTop (𝓝 (ψ : L²(ℝ³))) ∧
      Tendsto (fun n => o.kineticCoeff * ∑ i, ‖o.shifted (f n) i‖ ^ 2) atTop
        (𝓝 (expectation o.hamiltonian.1 ψ
          - o.groundStateEnergy * ‖(ψ : L²(ℝ³))‖ ^ 2)) := by
  obtain ⟨f, hm, h1, h2, h3⟩ := o.exists_schwartz_tendsto_hamiltonian ⟨ψ, ψ.2.1⟩
  refine ⟨f, h1, ?_⟩
  have h := (Complex.continuous_re.tendsto _).comp (h1.inner (𝕜 := ℂ) (h2.add h3))
  refine (h.sub ((h1.norm.pow 2).const_mul o.groundStateEnergy)).congr fun n => ?_
  exact (o.kineticCoeff_mul_sum_norm_sq_shifted (f n) (hm n)).symm

/-- **Stability of the hydrogen atom**: `E₁ ‖ψ‖² ≤ ⟨ψ, H ψ⟩` for every `ψ` in the domain. -/
theorem groundStateEnergy_mul_norm_sq_le (ψ : o.hamiltonian.1.domain) :
    o.groundStateEnergy * ‖(ψ : L²(ℝ³))‖ ^ 2 ≤ expectation o.hamiltonian.1 ψ := by
  obtain ⟨f, _, h⟩ := o.exists_tendsto_shifted ψ
  refine sub_nonneg.mp (ge_of_tendsto' h fun n => ?_)
  exact mul_nonneg o.kineticCoeff_pos.le (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-! ### The spectrum lies above `E₁` -/

/-- **No spectrum below `E₁`**: `H - E` is a bijection from the domain onto `L²` for `E < E₁`. -/
theorem bijective_hamiltonian_sub {E : ℝ} (hE : E < o.groundStateEnergy) :
    Function.Bijective fun ψ : o.hamiltonian.1.domain =>
      o.hamiltonian.1 ψ - (E : ℂ) • (ψ : L²(ℝ³)) :=
  bijective_sub_smul_of_lt_bound o.hamiltonian.2 o.groundStateEnergy_mul_norm_sq_le hE

/-- **A measurement of the energy gives at least `E₁`**, with probability one, in every state. -/
theorem ae_groundStateEnergy_le {ψ : Foundations.State L²(ℝ³)} {P : Measure ℝ}
    (hP : IsSpectralBornDistribution o.hamiltonian ψ P) :
    ∀ᵐ E ∂P, o.groundStateEnergy ≤ E := by
  have h : P (Iio o.groundStateEnergy) = 0 := by
    rw [isSpectralBornDistribution_iff.mp hP]
    exact measure_spectralMeasure_Iio_eq_zero o.hamiltonian.2
      o.groundStateEnergy_mul_norm_sq_le _
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with E hE
  exact not_lt.mp hE

/-! ### The ground state -/

private theorem isDecayingProfile_exp {α : ℝ} (hα : 0 < α) :
    IsDecayingProfile (fun r => Real.exp (-α * r)) (fun r => -α * Real.exp (-α * r))
      (fun r => α ^ 2 * Real.exp (-α * r)) (1 + α + α ^ 2) α := by
  have h : ∀ r, HasDerivAt (fun r => Real.exp (-α * r)) (-α * Real.exp (-α * r)) r := by
    intro r
    have := ((hasDerivAt_id r).const_mul (-α)).exp
    simpa [mul_comm] using this
  have h1 : (1 : ℝ) ≤ 1 + α + α ^ 2 := by nlinarith
  refine ⟨hα, h, fun r => ?_, by fun_prop, fun r _ => ?_, fun r _ => ?_, fun r _ => ?_⟩
  · refine ((h r).const_mul (-α)).congr_deriv ?_
    ring
  · rw [abs_of_pos (Real.exp_pos _)]
    exact le_mul_of_one_le_left (Real.exp_pos _).le h1
  · rw [abs_mul, abs_neg, abs_of_pos hα, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le

theorem inverseRadius_pos (hκ : 0 < o.coupling) : 0 < o.inverseRadius := by
  rw [inverseRadius_eq_inv]
  exact inv_pos.mpr (o.bohrRadius_pos hκ)

theorem memLp_groundState (hκ : 0 < o.coupling) :
    MemLp (fun x : ℝ³ => (Real.exp (-‖x‖ / o.bohrRadius) : ℂ)) 2 := by
  have h := memLp_radialFun isSolidHarmonic_one.isHomogeneous
    (isDecayingProfile_exp (o.inverseRadius_pos hκ))
  refine h.ae_eq (Eventually.of_forall fun x => ?_)
  simp only [radialFun, polyFun, map_one, one_mul, inverseRadius_eq_inv]
  rw [neg_mul, inv_mul_eq_div, neg_div]

/-- **The ground state** `ψ₁(x) = e^{-‖x‖/a₀}` of an attractive Coulomb potential, not
normalized. -/
noncomputable def groundState (hκ : 0 < o.coupling) : L²(ℝ³) := (o.memLp_groundState hκ).toLp _

theorem groundState_ae (hκ : 0 < o.coupling) :
    o.groundState hκ =ᵐ[volume] fun x => (Real.exp (-‖x‖ / o.bohrRadius) : ℂ) :=
  (o.memLp_groundState hκ).coeFn_toLp

theorem groundState_ne_zero (hκ : 0 < o.coupling) : o.groundState hκ ≠ 0 := by
  intro h
  have h1 := (Lp.eq_zero_iff_ae_eq_zero).mp h
  have h2 : ∀ᵐ _ : ℝ³, False := by
    filter_upwards [h1, o.groundState_ae hκ] with x hx hx'
    rw [hx'] at hx
    exact (Real.exp_pos _).ne' (Complex.ofReal_eq_zero.mp hx)
  obtain ⟨_, h3⟩ := h2.exists
  exact h3

/-- **`H ψ₁ = E₁ ψ₁`**: the ground state is in the domain and has the energy `E₁`. -/
theorem hamiltonian_groundState (hκ : 0 < o.coupling) :
    ∃ h : o.groundState hκ ∈ o.hamiltonian.1.domain,
      o.hamiltonian.1 ⟨_, h⟩ = (o.groundStateEnergy : ℂ) • o.groundState hκ := by
  have hg := isDecayingProfile_exp (o.inverseRadius_pos hκ)
  have key := o.hamiltonian_radial isSolidHarmonic_one hg (E := o.groundStateEnergy) fun r hr => by
    have h1 := o.kineticCoeff_mul_inverseRadius_sq
    have h2 := o.kineticCoeff_mul_inverseRadius
    have e : o.groundStateEnergy = -(o.kineticCoeff * o.inverseRadius ^ 2) := by
      rw [h1, neg_neg]
    rw [e, ← h2]
    push_cast
    field_simp
    ring
  have e : (memLp_radialFun isSolidHarmonic_one.isHomogeneous hg).toLp _ = o.groundState hκ := by
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
    simp only [radialFun, polyFun, map_one, one_mul, inverseRadius_eq_inv]
    rw [neg_mul, inv_mul_eq_div, neg_div]
  rwa [e] at key

/-- `E₁` is an eigenvalue of the Hamiltonian, the lowest point of its spectrum. -/
theorem isEigenvalue_groundStateEnergy (hκ : 0 < o.coupling) :
    IsEigenvalue o.hamiltonian.1 o.groundStateEnergy := by
  obtain ⟨h, hv⟩ := o.hamiltonian_groundState hκ
  exact ⟨⟨_, h⟩, o.groundState_ne_zero hκ, hv⟩

/-! ### Uniqueness of the ground state -/

/-- An eigenvector with the energy `E₁` satisfies `∂ᵢψ = -α (xᵢ/‖x‖) ψ` weakly. -/
private theorem integral_lineDerivOp_mul_of_eigen (ψ : o.hamiltonian.1.domain)
    (hψ : o.hamiltonian.1 ψ = (o.groundStateEnergy : ℂ) • (ψ : L²(ℝ³))) (h : 𝓢(ℝ³, ℂ))
    (hreal : ∀ x, conj (h x) = h x) (i : Fin 3) :
    ∫ x, (∂_{unitVec i} h : 𝓢(ℝ³, ℂ)) x * (ψ : L²(ℝ³)) x
      = o.inverseRadius * ∫ x, h x * (radialUnit i x * (ψ : L²(ℝ³)) x) := by
  obtain ⟨f, h1, h2⟩ := o.exists_tendsto_shifted ψ
  have h0 : expectation o.hamiltonian.1 ψ - o.groundStateEnergy * ‖(ψ : L²(ℝ³))‖ ^ 2 = 0 := by
    rw [expectation, hψ, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
      ← Complex.coe_algebraMap, ← map_mul, Complex.coe_algebraMap, Complex.ofReal_re, sub_self]
  rw [h0] at h2
  have h3 : Tendsto (fun n => ‖o.shifted (f n) i‖) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n => ‖o.shifted (f n) i‖ ^ 2) atTop (𝓝 0) := by
      have h5 := h2.const_mul o.kineticCoeff⁻¹
      rw [mul_zero] at h5
      refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) h5
      rw [inv_mul_cancel_left₀ o.kineticCoeff_pos.ne']
      exact Finset.single_le_sum (f := fun j => ‖o.shifted (f n) j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h6 := h4.sqrt
    rw [Real.sqrt_zero] at h6
    exact h6.congr fun n => Real.sqrt_sq (norm_nonneg _)
  -- the derivatives converge
  have hd : Tendsto (fun n => (∂_{unitVec i} (f n) : 𝓢(ℝ³, ℂ)).toLp 2 volume) atTop
      (𝓝 (0 - (o.inverseRadius : ℂ) • mulCLM (radialUnit i) (ψ : L²(ℝ³)))) := by
    have h4 := (tendsto_zero_iff_norm_tendsto_zero.mpr h3).sub
      ((((mulCLM (radialUnit i)).continuous.tendsto _).comp h1).const_smul
        (o.inverseRadius : ℂ))
    refine h4.congr fun n => ?_
    exact add_sub_cancel_right _ _
  have hint : ∀ (g : 𝓢(ℝ³, ℂ)), (∀ x, conj (g x) = g x) → ∀ (F : L²(ℝ³)) (u : ℝ³ → ℂ),
      F =ᵐ[volume] u → ⟪g.toLp 2 volume, F⟫_ℂ = ∫ x, g x * u x := by
    intro g hg F u hu
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [g.coeFn_toLp two_ne_zero volume, hu] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, hg, mul_comm]
  have hreal' : ∀ x, conj ((∂_{unitVec i} h : 𝓢(ℝ³, ℂ)) x)
      = (∂_{unitVec i} h : 𝓢(ℝ³, ℂ)) x := by
    intro x
    have h1 := (h.differentiableAt (x := x)).hasFDerivAt.hasLineDerivAt (unitVec i)
    rw [HasLineDerivAt] at h1
    have h2 := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h1
    have h3 : (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ (fun t : ℝ => h (x + t • unitVec i))
        = fun t : ℝ => h (x + t • unitVec i) := funext fun t => hreal _
    rw [h3] at h2
    rw [lineDerivOp_apply_eq_fderiv]
    exact h2.unique h1
  have hibp : ∀ n, ⟪(∂_{unitVec i} h : 𝓢(ℝ³, ℂ)).toLp 2 volume, (f n).toLp 2 volume⟫_ℂ
      = -⟪h.toLp 2 volume, (∂_{unitVec i} (f n) : 𝓢(ℝ³, ℂ)).toLp 2 volume⟫_ℂ := by
    intro n
    rw [hint _ hreal' _ _ ((f n).coeFn_toLp two_ne_zero volume),
      hint _ hreal _ _ ((∂_{unitVec i} (f n) : 𝓢(ℝ³, ℂ)).coeFn_toLp two_ne_zero volume)]
    have e := integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) h (f n)
      (ContinuousLinearMap.mul ℝ ℂ) (unitVec i)
    simp only [ContinuousLinearMap.mul_apply'] at e
    rw [e, neg_neg]
  have hL : Tendsto (fun n => ⟪(∂_{unitVec i} h : 𝓢(ℝ³, ℂ)).toLp 2 volume,
      (f n).toLp 2 volume⟫_ℂ) atTop
      (𝓝 ⟪(∂_{unitVec i} h : 𝓢(ℝ³, ℂ)).toLp 2 volume, (ψ : L²(ℝ³))⟫_ℂ) :=
    tendsto_const_nhds.inner h1
  have hR := ((tendsto_const_nhds (x := h.toLp 2 volume)).inner (𝕜 := ℂ) hd).neg
  have e := tendsto_nhds_unique hL (hR.congr fun n => (hibp n).symm)
  rw [zero_sub, inner_neg_right, neg_neg, inner_smul_right,
    hint _ hreal' _ _ (EventuallyEq.refl _ _),
    hint _ hreal _ _ (mulCLM_ae (isBddMeasurable_radialUnit i) _)] at e
  exact e

/-- `e^{α‖x‖} ψ` has a vanishing weak gradient if `ψ` is an eigenvector with the energy `E₁`. -/
private theorem integral_fderiv_exp_mul_of_eigen (ψ : o.hamiltonian.1.domain)
    (hψ : o.hamiltonian.1 ψ = (o.groundStateEnergy : ℂ) • (ψ : L²(ℝ³))) {φ : ℝ³ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ) (i : Fin 3) :
    ∫ x, fderiv ℝ φ x (unitVec i)
      • ((Real.exp (o.inverseRadius * ‖x‖) : ℂ) * (ψ : L²(ℝ³)) x) = 0 := by
  set α := o.inverseRadius with hα
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, ε n ≠ 0 := fun n => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set w : ℝ³ → ℂ := fun x => (ψ : L²(ℝ³)) x with hw
  have hwl : LocallyIntegrable w := (Lp.memLp (ψ : L²(ℝ³))).locallyIntegrable one_le_two
  have hdφc : Continuous fun x => fderiv ℝ φ x (unitVec i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφs : HasCompactSupport fun x => fderiv ℝ φ x (unitVec i) := hφs.fderiv_apply ℝ _
  set F : ℕ → ℝ³ → ℂ := fun n x =>
    ((Real.exp (α * softRadius (ε n) x) * (fderiv ℝ φ x (unitVec i)
      + φ x * α * (x i / softRadius (ε n) x - x i / ‖x‖)) : ℝ) : ℂ) * w x with hF
  -- the identity for the smooth radius
  have hzero : ∀ n, ∫ x, F n x = 0 := by
    intro n
    have hρp := softRadius_pos (hε n)
    have hρcd : ContDiff ℝ ∞ (softRadius (ε n)) :=
      ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun x => by
        have := hε n
        positivity
    set χ : ℝ³ → ℝ := fun x => φ x * Real.exp (α * softRadius (ε n) x) with hχ
    have hχcd : ContDiff ℝ ∞ χ := hφ.mul (contDiff_const.mul hρcd).exp
    have hχs : HasCompactSupport χ := hφs.mul_right
    have hχs' : HasCompactSupport fun x => (χ x : ℂ) := hχs.comp_left Complex.ofReal_zero
    set h : 𝓢(ℝ³, ℂ) := hχs'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχcd)
    have hh : ∀ x, h x = (χ x : ℂ) := fun _ => rfl
    have hdh : ∀ x, (∂_{unitVec i} h : 𝓢(ℝ³, ℂ)) x
        = ((Real.exp (α * softRadius (ε n) x) * (fderiv ℝ φ x (unitVec i)
          + φ x * α * (x i / softRadius (ε n) x)) : ℝ) : ℂ) := by
      intro x
      have h0 : x + (0 : ℝ) • unitVec i = x := by simp
      have hρ := hasLineDerivAt_softRadius (hε n) x i
      have hφd := (hφ.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (unitVec i)
      rw [HasLineDerivAt] at hρ hφd
      have h1 := (hφd.mul (hρ.const_mul α).exp).ofReal_comp
      simp only [h0] at h1
      rw [lineDerivOp_apply]
      refine HasLineDerivAt.lineDeriv ?_
      rw [HasLineDerivAt]
      refine h1.congr_deriv ?_
      congr 1
      ring
    have key := o.integral_lineDerivOp_mul_of_eigen ψ hψ h
      (fun x => by rw [hh, Complex.conj_ofReal]) i
    have hi1 : Integrable fun x => (∂_{unitVec i} h : 𝓢(ℝ³, ℂ)) x * w x := by
      have h2 := hwl.integrable_smul_left_of_hasCompactSupport (𝕜 := ℂ)
        (∂_{unitVec i} h : 𝓢(ℝ³, ℂ)).continuous (by
          refine HasCompactSupport.intro hχs'.isCompact fun x hx => ?_
          rw [lineDerivOp_apply_eq_fderiv]
          have h3 : x ∉ tsupport (h : ℝ³ → ℂ) := hx
          rw [fderiv_of_notMem_tsupport ℝ h3, zero_apply])
      exact h2
    have hi2 : Integrable fun x => h x * (radialUnit i x * w x) := by
      have h2 := (hwl.integrable_smul_left_of_hasCompactSupport (𝕜 := ℂ) h.continuous
        hχs').bdd_mul (isBddMeasurable_radialUnit i).measurable.aestronglyMeasurable
          (Eventually.of_forall (isBddMeasurable_radialUnit i).bound.choose_spec)
      refine h2.congr (Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul]
      ring
    rw [← hα, ← integral_const_mul, ← sub_eq_zero,
      ← integral_sub hi1 (hi2.const_mul _)] at key
    rw [← key]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hF]
    rw [hdh, hh, hχ, radialUnit]
    push_cast
    ring
  -- the limit
  have hlim : Tendsto (fun n => ∫ x, F n x) atTop
      (𝓝 (∫ x, fderiv ℝ φ x (unitVec i) • ((Real.exp (α * ‖x‖) : ℂ) * w x))) := by
    set B : ℝ³ → ℝ := fun x => Real.exp (|α| * (‖x‖ + 1))
      * (‖fderiv ℝ φ x (unitVec i)‖ + 2 * |α| * ‖φ x‖) with hB
    have hBc : Continuous B :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.add
        continuous_const))).mul (hdφc.norm.add (continuous_const.mul hφ.continuous.norm))
    have hBs : HasCompactSupport B :=
      (hdφs.norm.add (hφs.norm.mul_left (f := fun _ : ℝ³ => 2 * |α|))).mul_left
    refine tendsto_integral_of_dominated_convergence (fun x => B x * ‖w x‖) (fun n => ?_) ?_
      (fun n => Eventually.of_forall fun x => ?_) ?_
    · have hu : Measurable fun x : ℝ³ => x i / ‖x‖ :=
        (PiLp.continuous_apply 2 _ i).measurable.div measurable_norm
      have hρm := (continuous_softRadius (ε n)).measurable
      refine AEStronglyMeasurable.mul (Complex.measurable_ofReal.comp ?_).aestronglyMeasurable
        (Lp.aestronglyMeasurable _)
      exact (Real.measurable_exp.comp (hρm.const_mul α)).mul (hdφc.measurable.add
        ((hφ.continuous.measurable.mul_const α).mul
          (((PiLp.continuous_apply 2 _ i).measurable.div hρm).sub hu)))
    · have hwn : LocallyIntegrable fun x => ‖w x‖ :=
        (Lp.memLp (ψ : L²(ℝ³))).norm.locallyIntegrable one_le_two
      exact hwn.integrable_smul_left_of_hasCompactSupport hBc hBs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, Real.abs_exp]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (abs_nonneg _) (Real.exp_pos _).le)
        (norm_nonneg _)
      · refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
        rw [abs_mul, abs_of_nonneg (show 0 ≤ softRadius (ε n) x from Real.sqrt_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h1 : ε n ≤ 1 := by
          simp only [ε]
          rw [div_le_one (by positivity)]
          exact le_add_of_nonneg_left (Nat.cast_nonneg _)
        have h2 : (0 : ℝ) ≤ ε n := by positivity
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [norm_nonneg x]
      · refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        have h1 : |x i / softRadius (ε n) x - x i / ‖x‖| ≤ 2 := by
          refine (abs_sub _ _).trans ?_
          have h2 := abs_coord_div_softRadius_le (ε n) x i
          have h3 : |x i / ‖x‖| ≤ 1 := by
            rw [abs_div, abs_norm]
            exact div_le_one_of_le₀ (abs_coord_le_norm x i) (norm_nonneg _)
          linarith
        rw [abs_mul, abs_mul, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
        ring
    · filter_upwards [volume.ae_ne (0 : ℝ³)] with x hx
      have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have hρ := tendsto_softRadius hε0 x
      have h1 : Tendsto (fun n => Real.exp (α * softRadius (ε n) x)
          * (fderiv ℝ φ x (unitVec i) + φ x * α * (x i / softRadius (ε n) x - x i / ‖x‖)))
          atTop (𝓝 (Real.exp (α * ‖x‖) * fderiv ℝ φ x (unitVec i))) := by
        have h2 := ((tendsto_const_nhds (x := x i)).div hρ hr).sub
          (tendsto_const_nhds (x := x i / ‖x‖))
        rw [sub_self] at h2
        have h3 := ((Real.continuous_exp.tendsto _).comp (hρ.const_mul α)).mul
          ((tendsto_const_nhds (x := fderiv ℝ φ x (unitVec i))).add
            (h2.const_mul (φ x * α)))
        rwa [mul_zero, add_zero] at h3
      have h4 := ((Complex.continuous_ofReal.tendsto _).comp h1).mul
        (tendsto_const_nhds (x := w x))
      have e : ((Real.exp (α * ‖x‖) * fderiv ℝ φ x (unitVec i) : ℝ) : ℂ) * w x
          = fderiv ℝ φ x (unitVec i) • ((Real.exp (α * ‖x‖) : ℂ) * w x) := by
        rw [Complex.real_smul]
        push_cast
        ring
      rwa [e] at h4
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hzero n).symm)

/-- **The ground state is unique up to a factor**: every `ψ` with `H ψ = E₁ ψ` is a multiple of
`e^{-‖x‖/a₀}`. -/
theorem eq_smul_groundState (hκ : 0 < o.coupling) (ψ : o.hamiltonian.1.domain)
    (hψ : o.hamiltonian.1 ψ = (o.groundStateEnergy : ℂ) • (ψ : L²(ℝ³))) :
    ∃ a : ℂ, (ψ : L²(ℝ³)) = a • o.groundState hκ := by
  set α := o.inverseRadius with hα
  set v : ℝ³ → ℂ := fun x => (Real.exp (α * ‖x‖) : ℂ) * (ψ : L²(ℝ³)) x with hv
  have hec : Continuous fun x : ℝ³ => (Real.exp (α * ‖x‖) : ℂ) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_norm))
  have hvl : LocallyIntegrable v := by
    have h1 : LocallyIntegrable (fun x => (ψ : L²(ℝ³)) x) :=
      (Lp.memLp (ψ : L²(ℝ³))).locallyIntegrable one_le_two
    rw [← locallyIntegrableOn_univ] at h1 ⊢
    exact h1.continuousOn_mul hec.continuousOn isOpen_univ.isLocallyClosed
  obtain ⟨a, ha⟩ := ae_eq_const_of_forall_integral_fderiv_smul_eq_zero (μ := volume) hvl
    fun φ hφ hφs y => by
      have hy : y = ∑ i, y i • unitVec i := by
        have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y
        simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
        exact h.symm
      have hsum : ∀ x, fderiv ℝ φ x y • v x
          = ∑ i, y i • (fderiv ℝ φ x (unitVec i) • v x) := by
        intro x
        conv_lhs => rw [hy]
        simp only [map_sum, map_smul, Finset.sum_smul, smul_eq_mul, mul_smul]
      have hint : ∀ i, Integrable fun x => fderiv ℝ φ x (unitVec i) • v x := fun i =>
        hvl.integrable_smul_left_of_hasCompactSupport
          ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) (hφs.fderiv_apply ℝ _)
      simp_rw [hsum]
      rw [integral_finsetSum _ fun i _ => by exact (hint i).smul (y i)]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_smul, o.integral_fderiv_exp_mul_of_eigen ψ hψ hφ hφs i, smul_zero]
  refine ⟨a, Lp.ext ?_⟩
  filter_upwards [ha, Lp.coeFn_smul a (o.groundState hκ), o.groundState_ae hκ] with x h1 h2 h3
  rw [h2, Pi.smul_apply, h3, smul_eq_mul, ← h1, hv, hα, inverseRadius_eq_inv, neg_div,
    Real.exp_neg]
  push_cast
  have : Complex.exp ((‖x‖ : ℂ) / (o.bohrRadius : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp

end HydrogenAtom

end PhysicsMath.QuantumMechanics.Hydrogen
