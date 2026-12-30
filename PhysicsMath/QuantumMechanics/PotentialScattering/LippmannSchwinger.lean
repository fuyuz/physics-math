module

public import Mathlib.Topology.MetricSpace.Contracting
public import PhysicsMath.Mathematics.HelmholtzGreen
public import PhysicsMath.Mathematics.IntegrationByParts
public import PhysicsMath.Optics.Diffraction.Helmholtz

/-!
# The equation of Lippmann and Schwinger

A particle in space in a potential `V` with compact support, `U = 2mV/ħ²`, with the energy
`ħ²k²/2m`. The stationary wave that consists of the incoming plane wave `e^{ik n·x}` and an
outgoing scattered wave solves

`ψ(x) = e^{ik n·x} - ∫ e^{ik|x-y|}/(4π|x-y|) U(y) ψ(y) dy`.

If `q = sup_x ∫ |U(y)|/(4π|x-y|) dy < 1`, there is exactly one continuous solution, and
`|ψ| ≤ 1/(1 - q)`. Every solution solves the Schrödinger equation weakly, and outside the support
the scattered wave solves the Helmholtz equation.

## Physical assumptions
- The time-independent Schrödinger equation `-Δψ + Uψ = k²ψ` with a real, continuous potential
  with compact support, not necessarily spherical.
- The form of the wave far away, an incident plane wave plus an outgoing wave, which the choice of
  the Green function expresses.
These describe the system; no postulate is added.

## Main definitions
- `planeWave k n`
- `IsScatteringWave U k n ψ`: the equation of Lippmann and Schwinger

## Main results
- `IsScatteringWave.exists_bound`: every solution is bounded
- `exists_isScatteringWave`, `IsScatteringWave.unique`
- `IsScatteringWave.weak_schrodinger`
- `IsScatteringWave.isHelmholtzOn`

## Not covered
Potentials of long range and singular potentials; the existence of solutions for `q ≥ 1`
(Fredholm theory); wave operators and the S-matrix.

## References
- M. Born, *Zur Quantenmechanik der Stoßvorgänge*, Z. Phys. **37**, 863 (1926)
- B. A. Lippmann, J. Schwinger, *Variational Principles for Scattering Processes. I*,
  Phys. Rev. **79**, 469 (1950)
-/

@[expose] public section

open MeasureTheory Set Metric Filter Complex
open scoped Real Topology BoundedContinuousFunction ContDiff Convolution

namespace PhysicsMath.QuantumMechanics.PotentialScattering

open Mathematics

local notation "ℝ³" => (Fin 3 → ℝ)

/-- The incoming plane wave `e^{ik n·x}`. -/
noncomputable def planeWave (k : ℝ) (n x : ℝ³) : ℂ :=
  exp (I * k * (n ⬝ᵥ x : ℝ))

theorem norm_planeWave (k : ℝ) (n x : ℝ³) : ‖planeWave k n x‖ = 1 := by
  rw [planeWave, mul_assoc, ← ofReal_mul, norm_exp_I_mul_ofReal]

theorem continuous_planeWave (k : ℝ) (n : ℝ³) : Continuous (planeWave k n) := by
  unfold planeWave dotProduct
  fun_prop

/-- **The equation of Lippmann and Schwinger** for a continuous wave function. -/
structure IsScatteringWave (U : ℝ³ → ℝ) (k : ℝ) (n : ℝ³) (ψ : ℝ³ → ℂ) : Prop where
  /-- The wave function is continuous. -/
  continuous : Continuous ψ
  /-- The incoming wave and the wave scattered by the potential. -/
  equation : ∀ x, ψ x = planeWave k n x - ∫ y, greenKernel k (x - y) * ((U y : ℂ) * ψ y)

variable {U : ℝ³ → ℝ} {k : ℝ} {n : ℝ³} {ψ : ℝ³ → ℂ}

/-! ### The potential of a source -/

theorem continuous_source (hU : Continuous U) (hψ : Continuous ψ) :
    Continuous fun y => (U y : ℂ) * ψ y :=
  (continuous_ofReal.comp hU).mul hψ

theorem hasCompactSupport_source (hs : HasCompactSupport U) (ψ : ℝ³ → ℂ) :
    HasCompactSupport fun y => (U y : ℂ) * ψ y :=
  (hs.comp_left ofReal_zero).mul_right

theorem integrable_greenKernel_mul (k : ℝ) {h : ℝ³ → ℂ} (hc : Continuous h)
    (hs : HasCompactSupport h) (x : ℝ³) : Integrable fun y => greenKernel k (x - y) * h y := by
  have i : Integrable fun z => greenKernel k z * h (x - z) := by
    have := (locallyIntegrable_greenKernel k).integrable_smul_right_of_hasCompactSupport
      (g := fun z => h (x - z)) (hc.comp (continuous_const.sub continuous_id))
      (hs.comp_homeomorph (Homeomorph.subLeft x))
    simpa [mul_comm] using this
  have := i.comp_sub_left x
  simpa using this

theorem continuous_integral_greenKernel (k : ℝ) {h : ℝ³ → ℂ} (hc : Continuous h)
    (hs : HasCompactSupport h) : Continuous fun x => ∫ y, greenKernel k (x - y) * h y := by
  have e : (fun x => ∫ y, greenKernel k (x - y) * h y)
      = greenKernel k ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] h := by
    funext x
    rw [convolution_def, ← integral_sub_left_eq_self (fun y => greenKernel k (x - y) * h y)
      volume x]
    simp
  rw [e]
  exact hs.continuous_convolution_right _ (locallyIntegrable_greenKernel k) hc

/-- The potential `∫ |U(y)|/(4π|x-y|) dy` is integrable. -/
theorem integrable_newtonKernel_abs (hU : Continuous U) (hs : HasCompactSupport U) (x : ℝ³) :
    Integrable fun y => newtonKernel (x - y) * |U y| := by
  have := (integrable_greenKernel_mul 0 (h := fun y => ((|U y| : ℝ) : ℂ))
    (continuous_ofReal.comp hU.abs) ((hs.comp_left abs_zero).comp_left ofReal_zero) x).norm
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp only [norm_mul, norm_greenKernel, Complex.norm_real, Real.norm_eq_abs, abs_abs]

theorem norm_integral_greenKernel_le (hU : Continuous U) (hs : HasCompactSupport U) (k : ℝ)
    {M : ℝ} (hM : ∀ y, U y ≠ 0 → ‖ψ y‖ ≤ M) (x : ℝ³) :
    ‖∫ y, greenKernel k (x - y) * ((U y : ℂ) * ψ y)‖
      ≤ M * ∫ y, newtonKernel (x - y) * |U y| := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_newtonKernel_abs hU hs x).const_mul M)
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul, norm_mul, norm_greenKernel, Complex.norm_real, Real.norm_eq_abs]
  by_cases h : U y = 0
  · simp [h]
  calc newtonKernel (x - y) * (|U y| * ‖ψ y‖) ≤ newtonKernel (x - y) * (|U y| * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM y h) (abs_nonneg _))
          (newtonKernel_nonneg _)
    _ = M * (newtonKernel (x - y) * |U y|) := by ring

/-- The potential of `|U|` is bounded. -/
theorem exists_bound_potential (hU : Continuous U) (hs : HasCompactSupport U) :
    ∃ C, ∀ x, ∫ y, newtonKernel (x - y) * |U y| ≤ C := by
  obtain ⟨R, hR0, hR⟩ := hs.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ³)
  have hc : Continuous fun x => ∫ y, newtonKernel (x - y) * |U y| := by
    have h := (continuous_integral_greenKernel 0 (h := fun y => ((|U y| : ℝ) : ℂ))
      (continuous_ofReal.comp hU.abs) ((hs.comp_left abs_zero).comp_left ofReal_zero)).norm
    refine h.congr fun x => ?_
    have e : ∀ y, greenKernel 0 (x - y) * ((|U y| : ℝ) : ℂ)
        = ((newtonKernel (x - y) * |U y| : ℝ) : ℂ) := fun y => by
      simp [greenKernel]
    rw [integral_congr_ae (Eventually.of_forall e), integral_complex_ofReal, Complex.norm_of_nonneg
      (integral_nonneg fun y => mul_nonneg (newtonKernel_nonneg _) (abs_nonneg _))]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ³) (2 * R)).exists_bound_of_continuousOn
    hc.continuousOn
  have hUint : Integrable fun y => |U y| :=
    (hU.integrable_of_hasCompactSupport hs).abs
  refine ⟨max C (1 / (4 * π * R) * ∫ y, |U y|), fun x => ?_⟩
  by_cases hx : x ∈ closedBall (0 : ℝ³) (2 * R)
  · exact (le_abs_self _).trans ((hC x hx).trans (le_max_left _ _))
  refine le_max_of_le_right ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  rw [← integral_const_mul]
  refine integral_mono (integrable_newtonKernel_abs hU hs x) (hUint.const_mul _) fun y => ?_
  by_cases hy : U y = 0
  · simp [hy]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h1 : ‖y‖ ≤ R := mem_closedBall_zero_iff.1 (hR (subset_tsupport _ hy))
  have h2 : R ≤ radius (x - y) := by
    have := norm_sub_norm_le x y
    exact le_trans (by linarith) (norm_le_radius _)
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- **Every solution is bounded.** -/
theorem IsScatteringWave.exists_bound (h : IsScatteringWave U k n ψ) (hU : Continuous U)
    (hs : HasCompactSupport U) : ∃ C, ∀ x, ‖ψ x‖ ≤ C := by
  obtain ⟨B, hB⟩ := hs.isCompact.exists_bound_of_continuousOn h.continuous.continuousOn
  obtain ⟨C, hC⟩ := exists_bound_potential hU hs
  refine ⟨1 + |B| * C, fun x => ?_⟩
  rw [h.equation x]
  refine (norm_sub_le _ _).trans (add_le_add (norm_planeWave _ _ _).le ?_)
  refine (norm_integral_greenKernel_le hU hs k (M := |B|) (fun y hy =>
    (hB y (subset_tsupport _ hy)).trans (le_abs_self B)) x).trans ?_
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)

/-! ### Existence and uniqueness -/

/-- **Existence by iteration**: if `∫ |U(y)|/(4π|x-y|) dy ≤ q < 1`, the equation of Lippmann and
Schwinger has a solution with `|ψ| ≤ 1/(1 - q)`, and it is the only one. -/
theorem existsUnique_isScatteringWave (hU : Continuous U) (hs : HasCompactSupport U) {q : ℝ}
    (hq : ∀ x, ∫ y, newtonKernel (x - y) * |U y| ≤ q) (hq1 : q < 1) (k : ℝ) (n : ℝ³) :
    ∃ ψ, IsScatteringWave U k n ψ ∧ (∀ x, ‖ψ x‖ ≤ 1 / (1 - q))
      ∧ ∀ φ, IsScatteringWave U k n φ → φ = ψ := by
  have hq0 : 0 ≤ q := (integral_nonneg fun y =>
    mul_nonneg (newtonKernel_nonneg _) (abs_nonneg _)).trans (hq 0)
  set K : (ℝ³ →ᵇ ℂ) → ℝ³ → ℂ :=
    fun f x => ∫ y, greenKernel k (x - y) * ((U y : ℂ) * f y) with hK
  have hKc : ∀ f, Continuous (K f) := fun f =>
    continuous_integral_greenKernel k (continuous_source hU f.continuous)
      (hasCompactSupport_source hs _)
  have hKb : ∀ (f : ℝ³ →ᵇ ℂ) x, ‖K f x‖ ≤ q * ‖f‖ := fun f x => by
    refine (norm_integral_greenKernel_le hU hs k (fun y _ => f.norm_coe_le_norm y) x).trans ?_
    rw [mul_comm q]
    exact mul_le_mul_of_nonneg_left (hq x) (norm_nonneg _)
  have hint : ∀ (f : ℝ³ →ᵇ ℂ) x, Integrable fun y => greenKernel k (x - y) * ((U y : ℂ) * f y) :=
    fun f x => integrable_greenKernel_mul k (continuous_source hU f.continuous)
      (hasCompactSupport_source hs _) x
  set T : (ℝ³ →ᵇ ℂ) → (ℝ³ →ᵇ ℂ) := fun f =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => planeWave k n x - K f x)
      ((continuous_planeWave k n).sub (hKc f)) (1 + q * ‖f‖) fun x =>
        (norm_sub_le _ _).trans (add_le_add (norm_planeWave _ _ _).le (hKb f x)) with hT
  have hcontr : ContractingWith q.toNNReal T := by
    refine ⟨Real.toNNReal_lt_one.2 hq1, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    rw [Real.coe_toNNReal q hq0, dist_eq_norm, dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hq0 (norm_nonneg _))).2 fun x => ?_
    have e : T f x - T g x = K (g - f) x := by
      change (planeWave k n x - K f x) - (planeWave k n x - K g x) = K (g - f) x
      rw [sub_sub_sub_cancel_left, hK]
      simp only [FunLike.coe_sub, Pi.sub_apply, mul_sub]
      rw [integral_sub (hint g x) (hint f x)]
    rw [_root_.sub_apply, e, ← norm_sub_rev g f]
    exact hKb _ x
  have sol : ∀ f, T f = f → IsScatteringWave U k n f := fun f hf =>
    ⟨f.continuous, fun x => (DFunLike.congr_fun hf x).symm⟩
  set ψ := ContractingWith.fixedPoint T hcontr with hψ
  have hfix : T ψ = ψ := hcontr.fixedPoint_isFixedPt
  refine ⟨ψ, sol ψ hfix, fun x => ?_, fun φ hφ => ?_⟩
  · have h1 : ‖ψ‖ ≤ 1 + q * ‖ψ‖ := by
      conv_lhs => rw [← hfix]
      exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
        (add_nonneg zero_le_one (mul_nonneg hq0 (norm_nonneg _))) _
    refine (ψ.norm_coe_le_norm x).trans ?_
    rw [le_div_iff₀ (sub_pos.2 hq1)]
    linarith
  · obtain ⟨C, hC⟩ := hφ.exists_bound hU hs
    set f := BoundedContinuousFunction.ofNormedAddCommGroup φ hφ.continuous C hC with hf
    have h1 : T f = f := by
      ext x
      exact (hφ.equation x).symm
    have h2 := hcontr.fixedPoint_unique h1
    rw [← hψ] at h2
    funext x
    exact DFunLike.congr_fun h2 x

/-! ### The Schrödinger equation -/

private theorem integral_mul_laplacian {f φ : ℝ³ → ℝ} (hf : ContDiff ℝ 2 f)
    (hφ : ContDiff ℝ 2 φ) (hφs : HasCompactSupport φ) :
    ∫ x, f x * ∑ i, partialDeriv i (partialDeriv i φ) x
      = ∫ x, (∑ i, partialDeriv i (partialDeriv i f) x) * φ x := by
  have hd : ∀ {g : ℝ³ → ℝ}, ContDiff ℝ 2 g → ∀ i, ContDiff ℝ 1 (partialDeriv i g) :=
    fun hg i => contDiff_partialDeriv (n := 1) hg
  have c2 : ∀ {g : ℝ³ → ℝ}, ContDiff ℝ 2 g → ∀ i, Continuous (partialDeriv i (partialDeriv i g)) :=
    fun hg i => continuous_partialDeriv (hd hg i)
  have i1 : ∀ i, Integrable fun x => f x * partialDeriv i (partialDeriv i φ) x := fun i =>
    integrable_mul_of_hasCompactSupport hf.continuous (c2 hφ i)
      (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hφs))
  have i2 : ∀ i, Integrable fun x => partialDeriv i (partialDeriv i f) x * φ x := fun i =>
    integrable_mul_of_hasCompactSupport (c2 hf i) hφ.continuous hφs
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_partialDeriv (hf.of_le one_le_two) (hd hφ i) (hasCompactSupport_partialDeriv hφs),
    integral_mul_partialDeriv (hd hf i) (hφ.of_le one_le_two) hφs, neg_neg]

/-- A real function with `Δf = -k² f` is orthogonal to `(Δ + k²) φ`. -/
private theorem integral_mul_helmholtz {f φ : ℝ³ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfe : ∀ x, ∑ i, partialDeriv i (partialDeriv i f) x = -k ^ 2 * f x)
    (hφ : ContDiff ℝ 2 φ) (hφs : HasCompactSupport φ) :
    ∫ x, f x * ((∑ i, partialDeriv i (partialDeriv i φ) x) + k ^ 2 * φ x) = 0 := by
  have hc : Continuous fun x => ∑ i, partialDeriv i (partialDeriv i φ) x :=
    continuous_finsetSum _ fun i _ => continuous_partialDeriv (contDiff_partialDeriv (n := 1) hφ)
  have hcs : HasCompactSupport fun x => ∑ i, partialDeriv i (partialDeriv i φ) x := by
    simp only [Fin.sum_univ_three]
    exact ((hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hφs)).add
      (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hφs))).add
      (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hφs))
  have i1 := integrable_mul_of_hasCompactSupport hf.continuous hc hcs
  have i2 : Integrable fun x => f x * (k ^ 2 * φ x) :=
    integrable_mul_of_hasCompactSupport hf.continuous (continuous_const.mul hφ.continuous)
      hφs.mul_left
  simp only [mul_add]
  rw [integral_add i1 i2, integral_mul_laplacian hf hφ hφs]
  have e : ∀ x, (∑ i, partialDeriv i (partialDeriv i f) x) * φ x = -(f x * (k ^ 2 * φ x)) :=
    fun x => by
      rw [hfe]
      ring
  simp only [e, integral_neg, neg_add_cancel]

/-- The waves `cos(k n·x + c)` solve the Helmholtz equation for a unit vector `n`. -/
private theorem laplacian_cos (hn : n ⬝ᵥ n = 1) (c : ℝ) (x : ℝ³) :
    ∑ i, partialDeriv i (partialDeriv i fun x => Real.cos (k * (n ⬝ᵥ x) + c)) x
      = -k ^ 2 * Real.cos (k * (n ⬝ᵥ x) + c) := by
  have hd : ∀ (i : Fin 3) (x : ℝ³), HasDerivAt (fun s : ℝ => k * (n ⬝ᵥ (x + s • Pi.single i 1)) + c)
      (k * n i) 0 := by
    intro i x
    have e : (fun s : ℝ => k * (n ⬝ᵥ (x + s • Pi.single i 1)) + c)
        = fun s => k * (n ⬝ᵥ x) + c + s * (k * n i) := by
      funext s
      rw [dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul]
      ring
    rw [e]
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (k * n i)).const_add (k * (n ⬝ᵥ x) + c)
  have hl : ContDiff ℝ 2 fun x : ℝ³ => k * (n ⬝ᵥ x) + c := by
    unfold dotProduct
    exact (contDiff_const.mul (ContDiff.sum fun i _ =>
      contDiff_const.mul (contDiff_apply _ _ i))).add contDiff_const
  have first : ∀ (g : ℝ → ℝ) (g' : ℝ → ℝ), ContDiff ℝ 1 g → (∀ t, HasDerivAt g (g' t) t) →
      ∀ (i : Fin 3) (x : ℝ³), partialDeriv i (fun x => g (k * (n ⬝ᵥ x) + c)) x
        = g' (k * (n ⬝ᵥ x) + c) * (k * n i) := by
    intro g g' hg hg' i x
    have hdf : DifferentiableAt ℝ (fun x => g (k * (n ⬝ᵥ x) + c)) x :=
      (hg.comp (hl.of_le one_le_two)).differentiable one_ne_zero x
    have h1 := hasDerivAt_line_partialDeriv (f := fun x => g (k * (n ⬝ᵥ x) + c)) (x := x) (i := i)
      (t := 0) (by rwa [zero_smul, add_zero])
    rw [zero_smul, add_zero] at h1
    refine h1.unique ?_
    exact ((hg' (k * (n ⬝ᵥ (x + (0 : ℝ) • Pi.single i 1)) + c)).comp 0 (hd i x)).congr_deriv
      (by rw [zero_smul, add_zero])
  have e1 : ∀ i : Fin 3, partialDeriv i (fun x => Real.cos (k * (n ⬝ᵥ x) + c))
      = fun x => -Real.sin (k * (n ⬝ᵥ x) + c) * (k * n i) := fun i =>
    funext (first Real.cos (fun t => -Real.sin t) Real.contDiff_cos Real.hasDerivAt_cos i)
  have e2 : ∀ i : Fin 3, partialDeriv i (partialDeriv i fun x => Real.cos (k * (n ⬝ᵥ x) + c)) x
      = -k ^ 2 * Real.cos (k * (n ⬝ᵥ x) + c) * (n i * n i) := by
    intro i
    rw [e1, first (fun t => -Real.sin t * (k * n i)) (fun t => -Real.cos t * (k * n i))
      ((Real.contDiff_sin.neg).mul contDiff_const)
      (fun t => ((Real.hasDerivAt_sin t).neg).mul_const _) i x]
    ring
  simp only [e2, ← Finset.mul_sum]
  rw [show ∑ i, n i * n i = 1 from hn, mul_one]

private theorem contDiff_cos_wave (k : ℝ) (n : ℝ³) (c : ℝ) :
    ContDiff ℝ 2 fun x : ℝ³ => Real.cos (k * (n ⬝ᵥ x) + c) := by
  unfold dotProduct
  exact Real.contDiff_cos.comp ((contDiff_const.mul (ContDiff.sum fun i _ =>
    contDiff_const.mul (contDiff_apply _ _ i))).add contDiff_const)

/-- The plane wave is orthogonal to `(Δ + k²) φ`. -/
private theorem integral_planeWave_mul (hn : n ⬝ᵥ n = 1) {φ : ℝ³ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφs : HasCompactSupport φ) :
    ∫ x, planeWave k n x
      * (((∑ i, partialDeriv i (partialDeriv i φ) x) + k ^ 2 * φ x : ℝ) : ℂ) = 0 := by
  set L : ℝ³ → ℝ := fun x => (∑ i, partialDeriv i (partialDeriv i φ) x) + k ^ 2 * φ x with hL
  have hLc : Continuous L :=
    (continuous_finsetSum _ fun i _ => continuous_partialDeriv
      (contDiff_partialDeriv (n := 1) hφ)).add (continuous_const.mul hφ.continuous)
  have hLs : HasCompactSupport L := by
    have hd : HasCompactSupport fun x => ∑ i : Fin 3, partialDeriv i (partialDeriv i φ) x := by
      simp only [Fin.sum_univ_three]
      exact ((hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hφs)).add
        (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hφs))).add
        (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hφs))
    exact hd.add hφs.mul_left
  have wave : ∀ c : ℝ, ∫ x, Real.cos (k * (n ⬝ᵥ x) + c) * L x = 0 := fun c =>
    integral_mul_helmholtz (contDiff_cos_wave k n c) (laplacian_cos hn c) hφ hφs
  have i1 : ∀ c : ℝ, Integrable fun x => ((Real.cos (k * (n ⬝ᵥ x) + c) * L x : ℝ) : ℂ) := fun c =>
    (integrable_mul_of_hasCompactSupport (contDiff_cos_wave k n c).continuous hLc hLs).ofReal
  have e : ∀ x, planeWave k n x * (L x : ℂ)
      = ((Real.cos (k * (n ⬝ᵥ x) + 0) * L x : ℝ) : ℂ)
        + ((Real.cos (k * (n ⬝ᵥ x) + -(π / 2)) * L x : ℝ) : ℂ) * I := by
    intro x
    rw [planeWave, show I * (k : ℂ) * ((n ⬝ᵥ x : ℝ) : ℂ) = ((k * (n ⬝ᵥ x) : ℝ) : ℂ) * I by
      push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin, add_zero, ← sub_eq_add_neg,
      Real.cos_sub_pi_div_two]
    push_cast
    ring
  have eL : ∀ x, (∑ i, partialDeriv i (partialDeriv i φ) x) + k ^ 2 * φ x = L x := fun _ => rfl
  simp only [eL, e]
  rw [integral_add (i1 0) ((i1 _).mul_const I), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, wave, wave]
  simp

/-- **The Schrödinger equation** `-Δψ + Uψ = k²ψ` in the weak sense:
`∫ ψ (Δφ + k²φ) = ∫ U ψ φ` for all test functions `φ`. -/
theorem IsScatteringWave.weak_schrodinger (h : IsScatteringWave U k n ψ) (hU : Continuous U)
    (hs : HasCompactSupport U) (hn : n ⬝ᵥ n = 1) {φ : ℝ³ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφs : HasCompactSupport φ) :
    ∫ x, ψ x * (((∑ i, partialDeriv i (partialDeriv i φ) x) + k ^ 2 * φ x : ℝ) : ℂ)
      = ∫ x, (U x : ℂ) * ψ x * (φ x : ℂ) := by
  set L : ℝ³ → ℝ := fun x => (∑ i, partialDeriv i (partialDeriv i φ) x) + k ^ 2 * φ x with hL
  set g : ℝ³ → ℂ := fun y => (U y : ℂ) * ψ y with hg
  have hgc : Continuous g := continuous_source hU h.continuous
  have hgs : HasCompactSupport g := hasCompactSupport_source hs ψ
  have hLc : Continuous L :=
    (continuous_finsetSum _ fun i _ => continuous_partialDeriv
      (contDiff_partialDeriv (n := 1) hφ)).add (continuous_const.mul hφ.continuous)
  have hLs : HasCompactSupport L := by
    have hd : HasCompactSupport fun x => ∑ i : Fin 3, partialDeriv i (partialDeriv i φ) x := by
      simp only [Fin.sum_univ_three]
      exact ((hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hφs)).add
        (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hφs))).add
        (hasCompactSupport_partialDeriv (hasCompactSupport_partialDeriv hφs))
    exact hd.add hφs.mul_left
  have hLc' : Continuous fun x => (L x : ℂ) := continuous_ofReal.comp hLc
  have hLs' : HasCompactSupport fun x => (L x : ℂ) := hLs.comp_left ofReal_zero
  -- the kernel is integrable on the product
  obtain ⟨R₁, hR₁⟩ := hLs'.isCompact.isBounded.subset_closedBall (0 : ℝ³)
  obtain ⟨R₂, hR₂⟩ := hgs.isCompact.isBounded.subset_closedBall (0 : ℝ³)
  obtain ⟨C₁, hC₁⟩ := hLc'.bounded_above_of_compact_support hLs'
  obtain ⟨C₂, hC₂⟩ := hgc.bounded_above_of_compact_support hgs
  have zero : ∀ {f : ℝ³ → ℂ} {R : ℝ}, tsupport f ⊆ closedBall 0 R → ∀ x : ℝ³, R < ‖x‖ → f x = 0 :=
    fun hR x hx => image_eq_zero_of_notMem_tsupport fun hm =>
      not_le.2 hx (mem_closedBall_zero_iff.1 (hR hm))
  have hprod : Integrable (Function.uncurry fun x y => greenKernel k (x - y) * (g y * (L x : ℂ)))
      (volume.prod volume) := by
    refine integrable_greenKernel_prod (F := fun p => g p.2 * (L p.1 : ℂ))
      ((hgc.comp continuous_snd).mul (hLc'.comp continuous_fst)).aestronglyMeasurable
      (R₁ := R₁) (R₂ := R₂) (C := C₂ * C₁) (fun p => ?_) (fun p hp => ?_) (fun p hp => ?_) k
    · rw [norm_mul]
      exact mul_le_mul (hC₂ _) (hC₁ _) (norm_nonneg _) ((norm_nonneg _).trans (hC₂ p.2))
    · rw [zero hR₁ p.1 hp, mul_zero]
    · rw [zero hR₂ p.2 hp, zero_mul]
  have swap : ∫ x, (∫ y, greenKernel k (x - y) * g y) * (L x : ℂ)
      = -∫ y, g y * (φ y : ℂ) := by
    have e1 : ∀ x, (∫ y, greenKernel k (x - y) * g y) * (L x : ℂ)
        = ∫ y, greenKernel k (x - y) * (g y * (L x : ℂ)) := fun x => by
      rw [← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun y => mul_assoc _ _ _)
    have e2 : ∀ y, ∫ x, greenKernel k (x - y) * (g y * (L x : ℂ)) = -(g y * (φ y : ℂ)) := by
      intro y
      have e3 : ∀ x, greenKernel k (x - y) * (g y * (L x : ℂ))
          = g y * (greenKernel k (x - y) * (L x : ℂ)) := fun x => by ring
      simp only [e3, integral_const_mul]
      rw [integral_greenKernel_mul_helmholtz k hφ hφs y, mul_neg]
    simp only [e1]
    rw [integral_integral_swap hprod]
    simp only [e2, integral_neg]
  have i1 : Integrable fun x => planeWave k n x * (L x : ℂ) :=
    ((continuous_planeWave k n).mul hLc').integrable_of_hasCompactSupport hLs'.mul_left
  have i2 : Integrable fun x => (∫ y, greenKernel k (x - y) * g y) * (L x : ℂ) :=
    ((continuous_integral_greenKernel k hgc hgs).mul hLc').integrable_of_hasCompactSupport
      hLs'.mul_left
  have e : ∀ x, ψ x * (L x : ℂ) = planeWave k n x * (L x : ℂ)
      - (∫ y, greenKernel k (x - y) * g y) * (L x : ℂ) := fun x => by
    rw [h.equation x, sub_mul]
  have eL : ∀ x, (∑ i, partialDeriv i (partialDeriv i φ) x) + k ^ 2 * φ x = L x := fun _ => rfl
  simp only [eL, e]
  rw [integral_sub i1 i2, integral_planeWave_mul hn hφ hφs, swap, zero_sub, neg_neg]

end PhysicsMath.QuantumMechanics.PotentialScattering
