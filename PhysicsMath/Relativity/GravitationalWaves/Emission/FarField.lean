module

public import PhysicsMath.Mathematics.LightConeFarField
public import PhysicsMath.Mathematics.SphereMomentsFour
public import PhysicsMath.Relativity.GravitationalWaves.Emission.Moments
public import PhysicsMath.Relativity.GravitationalWaves.Polarizations

/-!
# The far field of a source

In the direction of a unit vector `n` and at the retarded time `u = x⁰ - r` the field of a
conserved source falls off like `1/r`,
`r h̄_μν(u + r, r n) → -(κ/2π) ∫ T_μν(u + n·y, y) dy`.
The time derivative of this amplitude `Ā` obeys `k^μ ∂_0 Ā_μν = 0` with `k_μ = (1, -n)`: far away
the field is locally a plane wave. Its transverse traceless part is the projection
`Λ_n M = P M P - ½ P tr(P M)`, `P = 1 - n nᵀ`, of the space components. For a slow source the
amplitude of the space components is `-(κ/4π) ∂_0² I^ij(u)` with `I^ij = ∫ T^00 y^i y^j`.

## Physical assumptions
- Einstein's equation to first order, through the retarded solution (`Emission/Source.lean`).
- **The source is an input** with `∂_μ T^μν = 0`, `ConservedSource`.
- **Slow sources**: the amplitude `-(κ/4π) ∂_0² I^ij` neglects the retardation inside the source.
  The error is bounded by `abs_farAmplitude_sub_slowAmplitude_le`; it is small if the source changes little
  while light crosses it.

## Main definitions
- `waveCovector n = (1, -n)`, `spaceBlock M`
- `ConservedSource.farAmplitude κ n`, `ConservedSource.slowAmplitude κ`

## Main results
- `tendsto_mul_barField`, `tendsto_mul_partialDeriv_barField`
- `abs_farAmplitude_sub_slowAmplitude_le`
- `deriv_farAmplitude_transverse`, `traceReverse_farAmplitudeDeriv_mem_admissible`
- `spaceBlock_transverseTraceless`: the transverse traceless part is `Λ_n` of the space components

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*
- A. Einstein, *Über Gravitationswellen*, Sitzungsber. K. Preuss. Akad. Wiss. (1918), 154
-/

@[expose] public section

open MeasureTheory Filter Matrix PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.SpaceTime.Minkowski
open scoped Topology ContDiff Real

namespace PhysicsMath.Relativity.GravitationalWaves

/-- The covector `k_μ = (1, -n)` of the wave that runs in the direction `n`: its phase is
`k_μ x^μ = x⁰ - n·x`. -/
def waveCovector (n : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.cons 1 (-n)

/-- The space components `M_ij` of a `4 × 4` matrix. -/
def spaceBlock (M : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  M.submatrix Fin.succ Fin.succ

theorem waveCovector_ne_zero (n : Fin 3 → ℝ) : waveCovector n ≠ 0 := fun h => by
  simpa [waveCovector] using congrFun h 0

/-- `k` is null for a unit vector `n`. -/
theorem waveCovector_null {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    waveCovector n ⬝ᵥ (minkowskiMatrix *ᵥ waveCovector n) = 0 := by
  rw [← minkowskiMatrix_inv, minkowskiSquare_covector]
  have h : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    rw [← hn, dotProduct, Fin.sum_univ_three]
    ring
  have e : ∀ i : Fin 3, waveCovector n i.succ = -n i := fun i => by simp [waveCovector]
  rw [show waveCovector n 0 = 1 from rfl, show waveCovector n 1 = -n 0 from e 0,
    show waveCovector n 2 = -n 1 from e 1, show waveCovector n 3 = -n 2 from e 2]
  linear_combination -h

namespace ConservedSource

variable {R : ℝ} (T : ConservedSource R) {n : Fin 3 → ℝ}

/-- The amplitude `Ā_μν(n, u) = -(κ/2π) ∫ T_μν(u + n·y, y) dy` of the far field. -/
noncomputable def farAmplitude (κ : ℝ) (n : Fin 3 → ℝ) (u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => -(κ / (2 * π)) * retardedSlice n (fun x => T.lower x μ ν) u

/-- The amplitude `-(κ/4π) ∂_0² I^ij(u)` of the space components for a slow source. -/
noncomputable def slowAmplitude (κ u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => -(κ / (4 * π)) * deriv (deriv fun s => T.secondMoment s i j) u

theorem contDiff_lower (μ ν : Fin 4) : ContDiff ℝ ∞ fun x => T.lower x μ ν :=
  contDiff_const.mul (T.smooth μ ν)

theorem spatiallySupported_lower (μ ν : Fin 4) :
    SpatiallySupported (fun x => T.lower x μ ν) R := fun x hx => by
  simp [lower, T.supported x hx]

private theorem retardedPotential_lower_tendsto (κ : ℝ) {f : (Fin 4 → ℝ) → ℝ}
    (hf : Continuous f) (hs : SpatiallySupported f R) (hn : radius n = 1) (u : ℝ) :
    Tendsto (fun r => r * (-2 * κ * retardedPotential f (Fin.cons (u + r) (r • n)))) atTop
      (𝓝 (-(κ / (2 * π)) * retardedSlice n f u)) := by
  have h := (tendsto_mul_retardedPotential hf hs hn u).const_mul (-2 * κ)
  have e : -2 * κ * ((4 * π)⁻¹ * retardedSlice n f u) = -(κ / (2 * π)) * retardedSlice n f u := by
    field_simp
    ring
  rw [e] at h
  exact h.congr fun r => by ring

/-- **The far field**: `r h̄_μν(u + r, r n) → -(κ/2π) ∫ T_μν(u + n·y, y) dy`. -/
theorem tendsto_mul_barField (κ : ℝ) (hn : radius n = 1) (u : ℝ) (μ ν : Fin 4) :
    Tendsto (fun r => r * T.barField κ (Fin.cons (u + r) (r • n)) μ ν) atTop
      (𝓝 (T.farAmplitude κ n u μ ν)) :=
  retardedPotential_lower_tendsto κ (T.contDiff_lower μ ν).continuous
    (T.spatiallySupported_lower μ ν) hn u

theorem hasDerivAt_farAmplitude (κ u : ℝ) (μ ν : Fin 4) :
    HasDerivAt (fun s => T.farAmplitude κ n s μ ν)
      (-(κ / (2 * π)) * retardedSlice n (partialDeriv 0 fun x => T.lower x μ ν) u) u :=
  (hasDerivAt_retardedSlice (contDiff_infty.1 (T.contDiff_lower μ ν) 1)
    (T.spatiallySupported_lower μ ν) u).const_mul _

/-- **The time derivative of the far field** is the derivative of the amplitude. -/
theorem tendsto_mul_partialDeriv_barField (κ : ℝ) (hn : radius n = 1) (u : ℝ) (μ ν : Fin 4) :
    Tendsto (fun r => r * partialDeriv 0 (fun x => T.barField κ x μ ν)
        (Fin.cons (u + r) (r • n))) atTop
      (𝓝 (deriv (fun s => T.farAmplitude κ n s μ ν) u)) := by
  have h1 : ContDiff ℝ 1 fun x => T.lower x μ ν := contDiff_infty.1 (T.contDiff_lower μ ν) 1
  have h2 : partialDeriv 0 (fun x => T.barField κ x μ ν)
      = fun x => -2 * κ * retardedPotential (partialDeriv 0 fun y => T.lower y μ ν) x := by
    funext x
    have hd := (contDiff_retardedPotential 1 h1 (T.spatiallySupported_lower μ ν)).differentiable
      one_ne_zero
    have e : (fun x => T.barField κ x μ ν)
        = fun x => -2 * κ * retardedPotential (fun y => T.lower y μ ν) x := rfl
    rw [e, partialDeriv_const_mul _ (hd x),
      partialDeriv_retardedPotential h1 (T.spatiallySupported_lower μ ν)]
  rw [(T.hasDerivAt_farAmplitude κ u μ ν).deriv]
  simp only [h2]
  exact retardedPotential_lower_tendsto κ (continuous_partialDeriv h1)
    ((T.spatiallySupported_lower μ ν).partialDeriv 0) hn u

/-- The space components of `T_μν` and `T^μν` agree. -/
theorem lower_succ_succ (x : Fin 4 → ℝ) (i j : Fin 3) :
    T.lower x i.succ j.succ = T.stress x i.succ j.succ := by
  have s1 : ∀ i : Fin 3, metricSign i.succ = -1 := fun i => by fin_cases i <;> rfl
  simp [lower, s1]

/-- **Slow sources**: the far field of the space components differs from
`-(κ/4π) ∂_0² I^ij(u)` by at most `(|κ|/2π) R ∫ M`, if `|∂_0 T^ij(u + s, y)| ≤ M(y)` for
`|s| ≤ R`. -/
theorem abs_farAmplitude_sub_slowAmplitude_le (κ : ℝ) (hR : 0 ≤ R) (hn : radius n = 1) (u : ℝ)
    (i j : Fin 3) {M : (Fin 3 → ℝ) → ℝ} (hM : Integrable M)
    (hbound : ∀ y, ∀ s ∈ Set.Icc (-R) R,
      |partialDeriv 0 (fun x => T.stress x i.succ j.succ) (Fin.cons (u + s) y)| ≤ M y) :
    |T.farAmplitude κ n u i.succ j.succ - T.slowAmplitude κ u i j|
      ≤ |κ| / (2 * π) * (R * ∫ y, M y) := by
  have h := abs_integral_retardedSlice_sub_le (f := fun x => T.stress x i.succ j.succ)
    (contDiff_infty.1 (T.smooth _ _) 1) (T.spatiallySupported _ _) hR hn u hM hbound
  have e : T.farAmplitude κ n u i.succ j.succ - T.slowAmplitude κ u i j
      = -(κ / (2 * π)) * (retardedSlice n (fun x => T.stress x i.succ j.succ) u
        - ∫ y, T.stress (Fin.cons u y) i.succ j.succ) := by
    have hI : ∫ y, T.stress (Fin.cons u y) i.succ j.succ = T.totalStress u i j := by
      simp [totalStress, moment, sliceIntegral]
    simp only [farAmplitude, slowAmplitude, Matrix.of_apply, lower_succ_succ, hI,
      T.deriv_deriv_secondMoment]
    field_simp
    ring
  have hk : |-(κ / (2 * π))| = |κ| / (2 * π) := by
    rw [abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  rw [e, abs_mul, hk]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **The far field is transverse**: `k^μ ∂_0 Ā_μν = 0`, with `k^μ = η^μα k_α`. -/
theorem deriv_farAmplitude_transverse (κ u : ℝ) (ν : Fin 4) :
    ∑ μ, (minkowskiMatrix *ᵥ waveCovector n) μ
      * deriv (fun s => T.farAmplitude κ n s μ ν) u = 0 := by
  set f : Fin 4 → (Fin 4 → ℝ) → ℝ := fun μ x => T.stress x μ ν with hf
  have h1 : ∀ μ, ContDiff ℝ 1 (f μ) := fun μ => contDiff_infty.1 (T.smooth μ ν) 1
  have hs : ∀ μ, SpatiallySupported (f μ) R := fun μ => T.spatiallySupported μ ν
  -- the derivative of each component of the amplitude
  have hd : ∀ μ, deriv (fun s => T.farAmplitude κ n s μ ν) u
      = -(κ / (2 * π)) * (metricSign μ * metricSign ν)
        * retardedSlice n (partialDeriv 0 (f μ)) u := by
    intro μ
    rw [(T.hasDerivAt_farAmplitude κ u μ ν).deriv, mul_assoc]
    congr 1
    have e : (partialDeriv 0 fun x => T.lower x μ ν)
        = fun x => metricSign μ * metricSign ν * partialDeriv 0 (f μ) x :=
      funext fun x => partialDeriv_const_mul _ ((h1 μ).differentiable one_ne_zero x)
    rw [e]
    exact integral_const_mul _ _
  -- conservation on the light front
  have hi : ∀ μ, Integrable fun y : Fin 3 → ℝ =>
      partialDeriv μ (f μ) (Fin.cons (u + n ⬝ᵥ y) y) := fun μ => by
    refine ((continuous_partialDeriv (h1 μ)).comp (continuous_finCons_prod.comp
      ((continuous_const.add (continuous_const.dotProduct continuous_id)).prodMk
        continuous_id))).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin 3 → ℝ) R) fun y hy => ?_
    rw [mem_closedBall_zero_iff, not_le] at hy
    refine (hs μ).partialDeriv μ _ ?_
    simp only [Function.comp_apply, id_eq, Fin.tail_cons (α := fun _ => ℝ)]
    exact hy.trans_le (norm_le_radius y)
  have hc : retardedSlice n (partialDeriv 0 (f 0)) u
      + ∑ i : Fin 3, retardedSlice n (partialDeriv i.succ (f i.succ)) u = 0 := by
    simp only [retardedSlice]
    rw [← integral_finsetSum _ fun i _ => hi i.succ, ← integral_add (hi 0)
      (integrable_finsetSum _ fun i _ => hi i.succ)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    have h := T.conserved (Fin.cons (u + n ⬝ᵥ y) y) ν
    rwa [Fin.sum_univ_succ] at h
  simp only [retardedSlice_partialDeriv_succ (h1 _) (hs _), Finset.sum_neg_distrib] at hc
  have s0 : metricSign 0 = 1 := by simp [metricSign]
  have s1 : ∀ i : Fin 3, metricSign i.succ = -1 := fun i => by fin_cases i <;> rfl
  have hk : ∀ μ, (minkowskiMatrix *ᵥ waveCovector n) μ = metricSign μ * waveCovector n μ :=
    fun μ => mulVec_diagonal _ _ _
  have k0 : waveCovector n 0 = 1 := rfl
  have k1 : ∀ i : Fin 3, waveCovector n i.succ = -n i := fun i => by simp [waveCovector]
  have e : ∀ i : Fin 3, metricSign i.succ * waveCovector n i.succ
        * (-(κ / (2 * π)) * (metricSign i.succ * metricSign ν)
          * retardedSlice n (partialDeriv 0 (f i.succ)) u)
      = κ / (2 * π) * metricSign ν * (n i * retardedSlice n (partialDeriv 0 (f i.succ)) u) :=
    fun i => by
      rw [s1, k1]
      ring
  simp only [hk, hd]
  rw [Fin.sum_univ_succ]
  simp only [e, s0, k0, ← Finset.mul_sum]
  linear_combination (-(κ / (2 * π)) * metricSign ν) * hc

theorem farAmplitude_isSymm (κ : ℝ) (n : Fin 3 → ℝ) (u : ℝ) : (T.farAmplitude κ n u).IsSymm :=
  Matrix.IsSymm.ext fun μ ν => by
    have h : (fun x => T.lower x ν μ) = fun x => T.lower x μ ν :=
      funext fun x => (T.lower_isSymm x).apply μ ν
    simp only [farAmplitude, Matrix.of_apply, h]

/-- The derivative `∂_0 Ā` of the far field, as a matrix. -/
noncomputable def farAmplitudeDeriv (κ : ℝ) (n : Fin 3 → ℝ) (u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => deriv (fun s => T.farAmplitude κ n s μ ν) u

/-- **Far away the field is locally a plane wave**: the amplitude `∂_0 A` of the derivative of the
field, with `A` the trace reversal of `Ā`, is an admissible amplitude for the wave covector
`k = (1, -n)`. -/
theorem traceReverse_farAmplitudeDeriv_mem_admissible (κ u : ℝ) :
    traceReverse minkowskiMatrix (T.farAmplitudeDeriv κ n u)
      ∈ admissibleAmplitudes (waveCovector n) := by
  have hs : (T.farAmplitudeDeriv κ n u).IsSymm := Matrix.IsSymm.ext fun μ ν => by
    have h : (fun s => T.farAmplitude κ n s ν μ) = fun s => T.farAmplitude κ n s μ ν :=
      funext fun s => (T.farAmplitude_isSymm κ n s).apply μ ν
    simp only [farAmplitudeDeriv, Matrix.of_apply, h]
  refine ⟨hs.sub (minkowskiMatrix_isSymm.smul _), ?_⟩
  rw [traceReverse_traceReverse minkowskiMatrix_det_ne_zero]
  funext ν
  have key := T.deriv_farAmplitude_transverse (n := n) κ u ν
  change ∑ μ, T.farAmplitudeDeriv κ n u ν μ * (minkowskiMatrix *ᵥ waveCovector n) μ = (0 : ℝ)
  rw [← key]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h : T.farAmplitudeDeriv κ n u ν μ = deriv (fun s => T.farAmplitude κ n s μ ν) u :=
    (hs.apply μ ν)
  rw [h, mul_comm]

end ConservedSource

/-- **The transverse traceless part is the projection of the space components**: if `B` is the
transverse traceless representative of an amplitude `h` with `h̄ = M`, then `B_0ν = 0` and
`B_ij = Λ_n M_ij`. -/
theorem spaceBlock_transverseTraceless {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {M B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : IsTransverseTraceless (waveCovector n) B)
    (hg : traceReverse minkowskiMatrix M - B ∈ pureGaugeAmplitudes (waveCovector n)) :
    spaceBlock B = transverseProjection n (spaceBlock M) := by
  obtain ⟨ξ, hξ⟩ := hg
  rw [gaugeMap_apply] at hξ
  set c := (minkowskiMatrix⁻¹ * M).trace / 2 with hc
  set ζ : Fin 3 → ℝ := fun i => ξ i.succ with hζ
  have k1 : ∀ i : Fin 3, waveCovector n i.succ = -n i := fun i => by simp [waveCovector]
  have s1 : ∀ i : Fin 3, metricSign i.succ = -1 := fun i => by fin_cases i <;> rfl
  -- the space block of `B`
  have hsp : spaceBlock B = spaceBlock M + c • 1
      + (vecMulVec n ζ + vecMulVec ζ n) := by
    ext i j
    have h := congrFun (congrFun hξ i.succ) j.succ
    have hη : minkowskiMatrix i.succ j.succ = -(1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      rcases eq_or_ne i j with hij | hij
      · subst hij
        rw [minkowskiMatrix, diagonal_apply_eq, s1, one_apply_eq]
      · rw [minkowskiMatrix, diagonal_apply_ne _ ((Fin.succ_injective 3).ne hij),
          one_apply_ne hij, neg_zero]
    rw [gaugeAmplitude_apply, Matrix.sub_apply, traceReverse, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, ← hc, hη, k1, k1] at h
    simp only [spaceBlock, submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply, hζ]
    linear_combination h
  -- `B` is its own projection
  have hsB : (spaceBlock B).IsSymm := hB.isSymm.submatrix _
  have hηk : ∀ i : Fin 3, (minkowskiMatrix *ᵥ waveCovector n) i.succ = n i := fun i => by
    rw [minkowskiMatrix, mulVec_diagonal, s1, k1]
    ring
  have htr : spaceBlock B *ᵥ n = 0 := by
    funext i
    have h := congrFun hB.transverse i.succ
    rw [mulVec, dotProduct, Fin.sum_univ_succ] at h
    have h0 : B i.succ 0 = 0 := by rw [hB.isSymm.apply 0 i.succ, hB.time]
    simp only [h0, zero_mul, zero_add, hηk, Pi.zero_apply] at h
    simpa only [mulVec, dotProduct, spaceBlock, submatrix_apply, Pi.zero_apply] using h
  have htl : (spaceBlock B).trace = 0 := by
    have h := hB.traceless
    have e : (minkowskiMatrix * B).trace = -(spaceBlock B).trace := by
      simp only [trace, diag, minkowskiMatrix, diagonal_mul]
      rw [Fin.sum_univ_succ, hB.time]
      simp only [mul_zero, zero_add, s1, neg_one_mul, Finset.sum_neg_distrib, spaceBlock,
        submatrix_apply]
    rwa [e, neg_eq_zero] at h
  rw [← transverseProjection_eq_self hsB htr htl, hsp, transverseProjection_add,
    transverseProjection_add, transverseProjection_smul, transverseProjection_one hn,
    transverseProjection_gauge hn, smul_zero, add_zero, add_zero]

end PhysicsMath.Relativity.GravitationalWaves
