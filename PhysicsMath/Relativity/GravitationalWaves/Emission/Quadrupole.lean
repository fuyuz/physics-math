module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import PhysicsMath.Relativity.GravitationalWaves.Emission.FarField

/-!
# The quadrupole formula

The energy that the gravitational waves of a slow source carry away per time is
`P = (G/5c⁵) ∑_ij ⟨(d³Q_ij/dt³)²⟩`, where `Q_ij = ∫ ρ (y_i y_j - ⅓ δ_ij |y|²)` is the mass
quadrupole. In the units `x⁰ = c t` with `I^ij = ∫ T^00 y^i y^j` this is
`P/c = (κ/40π) ⟨|∂_0³ Q|²⟩`.

## Physical assumptions
- Einstein's equation to first order, through the retarded solution (`Emission/Source.lean`).
- **The source is an input** with `∂_μ T^μν = 0`, and it is slow (`Emission/FarField.lean`).
- **The energy of a wave (input, Isaacson)**: the energy current of a wave with many oscillations,
  averaged over them, is `(1/4κ) ∑_ij ⟨(∂_0 h_ij^TT)²⟩`. It holds for the far field, which is
  locally a plane wave. The average `⟨·⟩` is taken here over an interval of retarded times. The
  identity of the total power holds at every time, hence for every average.

## Main definitions
- `tracelessPart M`
- `momentFarField κ I`: `r h^TT = Λ_n (-(κ/4π) ∂_0² I)`
- `directionalPower κ H n u`: `(1/4κ) |∂_0 H|²`, the power per solid angle divided by `c`
- `totalPower κ H u`
- `quadrupolePower G c M t`: `(G/5c⁵) |d³Q/dt³|²` for the second mass moment `M`

## Main results
- `totalPower_momentFarField`: **the quadrupole formula** `P/c = (κ/40π) |∂_0³ Q|²`
- `integral_average_directionalPower`: the same for the average over a time
- `mul_totalPower_eq_quadrupolePower`: `P = (G/5c⁵) |d³Q/dt³|²`
- `ConservedSource.momentFarField_secondMoment`: `momentFarField` of `I^ij` is the transverse
  traceless part of the slow far field

## Not covered
The derivation of Isaacson's average from Einstein's equation for general waves, corrections of
higher order in `v/c`, the angular momentum of the waves.

## References
- A. Einstein, *Über Gravitationswellen*, Sitzungsber. K. Preuss. Akad. Wiss. (1918), 154
- R. A. Isaacson, *Gravitational radiation in the limit of high frequency. I. The linear
  approximation and geometrical optics*, Phys. Rev. **166**, 1263 (1968) and **166**, 1272 (1968)
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*
-/

@[expose] public section

open MeasureTheory Matrix PhysicsMath.Mathematics
open scoped Real ContDiff

namespace PhysicsMath.Relativity.GravitationalWaves

/-- The traceless part `M - ⅓ (tr M) 1` of a `3 × 3` matrix. -/
noncomputable def tracelessPart (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  M - (M.trace / 3) • 1

/-- The transverse traceless far field `r h_ij^TT = Λ_n (-(κ/4π) ∂_0² I_ij(u))` of a slow source
with the second moment `I` of its energy. -/
noncomputable def momentFarField (κ : ℝ) (I : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ)
    (u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  transverseProjection n
    (Matrix.of fun i j => -(κ / (4 * π)) * iteratedDeriv 2 (fun s => I s i j) u)

/-- The power per solid angle divided by `c`, `(1/4κ) ∑ (∂_0 H_ij)²`, of the far field
`H = r h^TT`. -/
noncomputable def directionalPower (κ : ℝ) (H : (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (n : Fin 3 → ℝ) (u : ℝ) : ℝ :=
  (4 * κ)⁻¹ * ∑ i, ∑ j, deriv (fun s => H n s i j) u ^ 2

/-- The total power divided by `c`. -/
noncomputable def totalPower (κ : ℝ) (H : (Fin 3 → ℝ) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (u : ℝ) : ℝ :=
  ∫ n, directionalPower κ H n u ∂sphereMeasure 3

/-- The **quadrupole formula** `(G/5c⁵) ∑ (d³Q_ij/dt³)²`, where `Q` is the traceless part of the
second mass moment `M_ij(t) = ∫ ρ y_i y_j`. -/
noncomputable def quadrupolePower (G c : ℝ) (M : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : ℝ :=
  G / (5 * c ^ 5) * ∑ i, ∑ j, iteratedDeriv 3 (fun s => tracelessPart (M s) i j) t ^ 2

variable {I : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {κ u : ℝ}

theorem tracelessPart_isSymm {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    (tracelessPart M).IsSymm :=
  hM.sub (isSymm_one.smul _)

theorem trace_tracelessPart (M : Matrix (Fin 3) (Fin 3) ℝ) : (tracelessPart M).trace = 0 := by
  rw [tracelessPart, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

theorem contDiff_tracelessPart (hI : ∀ i j, ContDiff ℝ ∞ fun s => I s i j) (i j : Fin 3) :
    ContDiff ℝ ∞ fun s => tracelessPart (I s) i j := by
  simp only [tracelessPart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, trace_fin_three]
  exact (hI i j).sub ((((hI 0 0).add (hI 1 1)).add (hI 2 2)).div_const 3 |>.mul contDiff_const)

/-- A third derivative is the derivative of the second one. -/
private theorem hasDerivAt_iteratedDeriv_two {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (u : ℝ) :
    HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f u) u := by
  have h : Differentiable ℝ (iteratedDeriv 2 f) :=
    (contDiff_infty.1 hf 3).differentiable_iteratedDeriv 2 (by norm_num)
  rw [show iteratedDeriv 3 f = deriv (iteratedDeriv 2 f) from iteratedDeriv_succ]
  exact (h u).hasDerivAt

/-- The time derivative of the far field: `∂_0 H = Λ_n (-(κ/4π) ∂_0³ Q)`. -/
theorem deriv_momentFarField {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hI : ∀ i j, ContDiff ℝ ∞ fun s => I s i j) (i j : Fin 3) :
    deriv (fun s => momentFarField κ I n s i j) u
      = -(κ / (4 * π)) * transverseProjection n
          (Matrix.of fun a b => iteratedDeriv 3 (fun s => tracelessPart (I s) a b) u) i j := by
  set D : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun s => Matrix.of fun a b => iteratedDeriv 2 (fun s => tracelessPart (I s) a b) s with hD
  -- only the traceless part matters
  have hQ : ∀ s, momentFarField κ I n s = -(κ / (4 * π)) • transverseProjection n (D s) := by
    intro s
    have h2 : ∀ a b : Fin 3, iteratedDeriv 2 (fun s => tracelessPart (I s) a b) s
        = iteratedDeriv 2 (fun s => I s a b) s
          - iteratedDeriv 2 (fun s => (I s).trace / 3) s * (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
      intro a b
      have ht : ContDiff ℝ ∞ fun s => (I s).trace / 3 := by
        simp only [trace_fin_three]
        exact (((hI 0 0).add (hI 1 1)).add (hI 2 2)).div_const 3
      have e : (fun s => tracelessPart (I s) a b)
          = (fun s => I s a b) - fun s => (I s).trace / 3 * (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
        funext s
        simp [tracelessPart]
      have h2I : ContDiffAt ℝ 2 (fun s => I s a b) s := (contDiff_infty.1 (hI a b) 2).contDiffAt
      have h2t : ContDiffAt ℝ 2 (fun s => (I s).trace / 3) s := (contDiff_infty.1 ht 2).contDiffAt
      rw [e, iteratedDeriv_sub h2I (h2t.mul contDiffAt_const)]
      congr 1
      rw [iteratedDeriv_mul_const_field]
    have e : D s = Matrix.of (fun a b => iteratedDeriv 2 (fun s => I s a b) s)
        + (-iteratedDeriv 2 (fun s => (I s).trace / 3) s) • 1 := by
      ext a b
      simp only [hD, Matrix.of_apply, h2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have e' : (Matrix.of fun a b => -(κ / (4 * π)) * iteratedDeriv 2 (fun s => I s a b) s)
        = -(κ / (4 * π)) • Matrix.of (fun a b => iteratedDeriv 2 (fun s => I s a b) s) := rfl
    rw [momentFarField, e', transverseProjection_smul, e, transverseProjection_add,
      transverseProjection_smul, transverseProjection_one hn, smul_zero, add_zero]
  have hder : ∀ a b : Fin 3, HasDerivAt (fun s => D s a b)
      (iteratedDeriv 3 (fun s => tracelessPart (I s) a b) u) u := fun a b =>
    hasDerivAt_iteratedDeriv_two (contDiff_tracelessPart hI a b) u
  -- `Λ_n` is linear, so it commutes with the derivative
  have hmul : ∀ (A B : Matrix (Fin 3) (Fin 3) ℝ) (M : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (M' : Matrix (Fin 3) (Fin 3) ℝ), (∀ a b, HasDerivAt (fun s => M s a b) (M' a b) u) →
      ∀ a b, HasDerivAt (fun s => (A * M s * B) a b) ((A * M' * B) a b) u := by
    intro A B M M' h a b
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun c _ =>
      (HasDerivAt.fun_sum fun d _ => (h d c).const_mul _).mul_const _
  have htr : HasDerivAt (fun s => (planeProjection n * D s).trace)
      (planeProjection n * Matrix.of fun a b =>
        iteratedDeriv 3 (fun s => tracelessPart (I s) a b) u).trace u := by
    simp only [trace, diag, Matrix.mul_apply, Matrix.of_apply]
    exact HasDerivAt.fun_sum fun c _ => HasDerivAt.fun_sum fun d _ => (hder d c).const_mul _
  have hΛ : HasDerivAt (fun s => transverseProjection n (D s) i j)
      (transverseProjection n (Matrix.of fun a b =>
        iteratedDeriv 3 (fun s => tracelessPart (I s) a b) u) i j) u := by
    simp only [transverseProjection, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hmul _ _ D _ (fun a b => by simpa using hder a b) i j).sub
      ((htr.div_const 2).mul_const _)
  simp only [hQ, Matrix.smul_apply, smul_eq_mul]
  exact (hΛ.const_mul _).deriv

/-- `∂_0³ Q` is symmetric and traceless. -/
private theorem isSymm_and_trace_third (hI : ∀ i j, ContDiff ℝ ∞ fun s => I s i j)
    (hs : ∀ s, (I s).IsSymm) (u : ℝ) :
    (Matrix.of fun a b => iteratedDeriv 3 (fun s => tracelessPart (I s) a b) u).IsSymm ∧
      (Matrix.of fun a b => iteratedDeriv 3 (fun s => tracelessPart (I s) a b) u).trace = 0 := by
  constructor
  · refine IsSymm.ext fun a b => ?_
    have h : (fun s => tracelessPart (I s) b a) = fun s => tracelessPart (I s) a b :=
      funext fun s => (tracelessPart_isSymm (hs s)).apply a b
    simp only [Matrix.of_apply, h]
  · have h3 : ∀ a, ContDiffAt ℝ 3 (fun s => tracelessPart (I s) a a) u := fun a =>
      (contDiff_infty.1 (contDiff_tracelessPart hI a a) 3).contDiffAt
    have h0 : (fun s => tracelessPart (I s) 0 0 + tracelessPart (I s) 1 1
        + tracelessPart (I s) 2 2) = fun _ => 0 := by
      funext s
      rw [← trace_fin_three, trace_tracelessPart]
    have h := congrArg (fun f => iteratedDeriv 3 f u) h0
    rw [iteratedDeriv_fun_add ((h3 0).add (h3 1)) (h3 2),
      iteratedDeriv_fun_add (h3 0) (h3 1), iteratedDeriv_const] at h
    simpa [trace_fin_three] using h

private theorem directionalPower_momentFarField {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hI : ∀ i j, ContDiff ℝ ∞ fun s => I s i j) (u : ℝ) :
    directionalPower κ (momentFarField κ I) n u
      = κ / (64 * π ^ 2) * ∑ i, ∑ j, transverseProjection n
          (Matrix.of fun a b => iteratedDeriv 3 (fun s => tracelessPart (I s) a b) u) i j ^ 2 := by
  simp only [directionalPower, deriv_momentFarField hn hI, mul_pow, ← Finset.mul_sum]
  rcases eq_or_ne κ 0 with h | h
  · simp [h]
  field_simp
  ring

/-- **The quadrupole formula**: the total power of the leading far field of a slow source is
`P/c = (κ/40π) ∑ (∂_0³ Q_ij)²`, where `Q` is the traceless part of the second moment `I` of the
energy. -/
theorem totalPower_momentFarField (hI : ∀ i j, ContDiff ℝ ∞ fun s => I s i j)
    (hs : ∀ s, (I s).IsSymm) (u : ℝ) :
    totalPower κ (momentFarField κ I) u
      = κ / (40 * π) * ∑ i, ∑ j, iteratedDeriv 3 (fun s => tracelessPart (I s) i j) u ^ 2 := by
  obtain ⟨h1, h2⟩ := isSymm_and_trace_third hI hs u
  have h : ∀ᵐ n ∂sphereMeasure 3, directionalPower κ (momentFarField κ I) n u
      = κ / (64 * π ^ 2) * ∑ i, ∑ j, transverseProjection n
          (Matrix.of fun a b => iteratedDeriv 3 (fun s => tracelessPart (I s) a b) u) i j ^ 2 :=
    (ae_dotProduct_self_eq_one (d := 3)).mono fun n hn => directionalPower_momentFarField hn hI u
  rw [totalPower, integral_congr_ae h, integral_const_mul,
    integral_sum_sq_transverseProjection h1 h2]
  simp only [Matrix.of_apply]
  field_simp
  ring

/-- **The averaged quadrupole formula**: with Isaacson's average over the retarded times from `a`
to `b`, the total power is `P/c = (κ/40π) ⟨|∂_0³ Q|²⟩`. -/
theorem integral_average_directionalPower (hI : ∀ i j, ContDiff ℝ ∞ fun s => I s i j)
    (hs : ∀ s, (I s).IsSymm) (a b : ℝ) :
    ∫ n, (⨍ u in a..b, directionalPower κ (momentFarField κ I) n u) ∂sphereMeasure 3
      = κ / (40 * π)
        * ⨍ u in a..b, ∑ i, ∑ j, iteratedDeriv 3 (fun s => tracelessPart (I s) i j) u ^ 2 := by
  obtain ⟨F, hF⟩ : ∃ F : (Fin 3 → ℝ) → ℝ → ℝ, F = fun n u => κ / (64 * π ^ 2)
      * ∑ i, ∑ j, transverseProjection n
        (Matrix.of fun a b => iteratedDeriv 3 (fun s => tracelessPart (I s) a b) u) i j ^ 2 :=
    ⟨_, rfl⟩
  have hc3 : ∀ i j : Fin 3,
      Continuous fun u => iteratedDeriv 3 (fun s => tracelessPart (I s) i j) u :=
    fun i j => (contDiff_infty.1 (contDiff_tracelessPart hI i j) 3).continuous_iteratedDeriv 3
      (by norm_num)
  have hD : Continuous fun u => Matrix.of fun a b =>
      iteratedDeriv 3 (fun s => tracelessPart (I s) a b) u := continuous_matrix hc3
  have hFc : Continuous fun p : (Fin 3 → ℝ) × ℝ => F p.1 p.2 := by
    rw [hF]
    have hP : Continuous fun p : (Fin 3 → ℝ) × ℝ => planeProjection p.1 := by
      unfold planeProjection
      exact continuous_const.sub (continuous_fst.matrix_vecMulVec continuous_fst)
    have hD' := hD.comp (continuous_snd (X := Fin 3 → ℝ) (Y := ℝ))
    have hΛ : Continuous fun p : (Fin 3 → ℝ) × ℝ => transverseProjection p.1
        (Matrix.of fun a b => iteratedDeriv 3 (fun s => tracelessPart (I s) a b) p.2) := by
      unfold transverseProjection
      exact ((hP.matrix_mul hD').matrix_mul hP).sub
        (((hP.matrix_mul hD').matrix_trace.div_const 2).smul hP)
    exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (hΛ.matrix_elem i j).pow 2)
  have h : ∀ᵐ n ∂sphereMeasure 3, (⨍ u in a..b, directionalPower κ (momentFarField κ I) n u)
      = ⨍ u in a..b, F n u :=
    (ae_dotProduct_self_eq_one (d := 3)).mono fun n hn => by
      simp only [hF, directionalPower_momentFarField hn hI]
  have hswap : ∫ n, (∫ u in a..b, F n u) ∂sphereMeasure 3
      = ∫ u in a..b, ∫ n, F n u ∂sphereMeasure 3 := by
    refine (intervalIntegral_integral_swap (f := fun u n => F n u) ?_).symm
    have hK : IsCompact (Set.uIcc a b ×ˢ {n : Fin 3 → ℝ | n ⬝ᵥ n = 1}) :=
      isCompact_uIcc.prod isCompact_setOf_dotProduct_self_eq_one
    have hG : Continuous fun p : ℝ × (Fin 3 → ℝ) => F p.2 p.1 := hFc.comp continuous_swap
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
    have : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono Set.uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top⟩
    refine Integrable.of_bound hG.aestronglyMeasurable C ?_
    have h1 : ∀ᵐ p ∂(volume.restrict (Set.uIoc a b)).prod (sphereMeasure 3),
        p.1 ∈ Set.uIoc a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_uIoc)
    have h2 : ∀ᵐ p ∂(volume.restrict (Set.uIoc a b)).prod (sphereMeasure 3),
        p.2 ⬝ᵥ p.2 = 1 :=
      Measure.quasiMeasurePreserving_snd.ae ae_dotProduct_self_eq_one
    filter_upwards [h1, h2] with p hp hn
    exact hC p ⟨Set.uIoc_subset_uIcc hp, hn⟩
  have ht : ∀ u, ∫ n, F n u ∂sphereMeasure 3
      = κ / (40 * π) * ∑ i, ∑ j, iteratedDeriv 3 (fun s => tracelessPart (I s) i j) u ^ 2 := by
    intro u
    simp only [hF]
    rw [← totalPower_momentFarField hI hs, totalPower]
    exact integral_congr_ae ((ae_dotProduct_self_eq_one (d := 3)).mono fun n hn =>
      (directionalPower_momentFarField hn hI u).symm)
  rw [integral_congr_ae h]
  simp only [interval_average_eq, smul_eq_mul]
  rw [integral_const_mul, hswap]
  simp only [ht, intervalIntegral.integral_const_mul]
  ring

/-- **The quadrupole formula in mechanical units**: with `κ = 8πG/c⁴`, `x⁰ = c t` and
`I(c t) = c² M(t)` for the second mass moment `M`, the power is
`P = (G/5c⁵) ∑ (d³Q_ij/dt³)²`. -/
theorem mul_totalPower_eq_quadrupolePower {G c : ℝ} (hc : c ≠ 0)
    {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hM : ∀ i j, ContDiff ℝ ∞ fun t => M t i j)
    (hs : ∀ t, (M t).IsSymm) (t : ℝ) :
    c * totalPower (8 * π * G / c ^ 4) (momentFarField (8 * π * G / c ^ 4)
        fun u => c ^ 2 • M (u / c)) (c * t)
      = quadrupolePower G c M t := by
  have hI : ∀ i j, ContDiff ℝ ∞ fun u => (c ^ 2 • M (u / c)) i j := fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact contDiff_const.mul ((hM i j).comp (contDiff_id.div_const c))
  rw [totalPower_momentFarField hI (fun u => (hs _).smul _)]
  have h3 : ∀ i j : Fin 3, iteratedDeriv 3 (fun u => tracelessPart (c ^ 2 • M (u / c)) i j) (c * t)
      = c⁻¹ * iteratedDeriv 3 (fun s => tracelessPart (M s) i j) t := by
    intro i j
    have e : (fun u => tracelessPart (c ^ 2 • M (u / c)) i j)
        = fun u => c ^ 2 * (fun s => tracelessPart (M s) i j) (c⁻¹ * u) := by
      funext u
      simp only [tracelessPart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, trace_smul,
        div_eq_inv_mul u c]
      ring
    have hf : ContDiff ℝ 3 fun s => tracelessPart (M s) i j :=
      contDiff_infty.1 (contDiff_tracelessPart hM i j) 3
    rw [e, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hf]
    simp only [inv_mul_cancel_left₀ hc]
    field_simp
  simp only [h3, quadrupolePower, mul_pow, ← Finset.mul_sum]
  field_simp
  ring

namespace ConservedSource

variable {R : ℝ} (T : ConservedSource R)

/-- For a conserved source, `momentFarField` of its second moment is the transverse traceless part
of the far field of a slow source, `Λ_n (-(κ/4π) ∂_0² I)`. -/
theorem momentFarField_secondMoment (κ : ℝ) (n : Fin 3 → ℝ) (u : ℝ) :
    momentFarField κ T.secondMoment n u = transverseProjection n (T.slowAmplitude κ u) := by
  refine congrArg (transverseProjection n) ?_
  ext i j
  simp only [slowAmplitude, Matrix.of_apply, iteratedDeriv_succ, iteratedDeriv_zero]

/-- **The quadrupole formula for a conserved source.** -/
theorem totalPower_secondMoment (κ u : ℝ) :
    totalPower κ (fun n u => transverseProjection n (T.slowAmplitude κ u)) u
      = κ / (40 * π)
        * ∑ i, ∑ j, iteratedDeriv 3 (fun s => tracelessPart (T.secondMoment s) i j) u ^ 2 := by
  have e : momentFarField κ T.secondMoment
      = fun n u => transverseProjection n (T.slowAmplitude κ u) :=
    funext fun n => funext fun u => T.momentFarField_secondMoment κ n u
  rw [← e]
  exact totalPower_momentFarField T.contDiff_secondMoment T.secondMoment_isSymm u

end ConservedSource

end PhysicsMath.Relativity.GravitationalWaves
