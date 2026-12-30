module

public import PhysicsMath.Mathematics.FarField
public import PhysicsMath.Mathematics.IntegrationByParts
public import PhysicsMath.Mathematics.NewtonPotential
public import PhysicsMath.Mathematics.RetardedPotential
public import PhysicsMath.Mathematics.SphericalWave

/-!
# The outgoing Green function of the Helmholtz equation in three dimensions

`G_k(z) = e^{ik|z|}/(4π|z|)` satisfies `(Δ + k²) G_k = -δ`, here in the form
`∫ G_k(x - y) (Δφ + k²φ)(x) dx = -φ(y)` for twice differentiable `φ` with compact support. It
follows from the theorem that the retarded potential solves the wave equation, applied to
`cos kt φ(x)` and `sin kt φ(x)`. Pure mathematics; no physical assumption is used.

## Main definitions
- `greenKernel k`

## Main results
- `integral_greenKernel_mul_helmholtz`
- `conj_greenKernel_sub_greenKernel`: the imaginary part is `(k/4π) sinc(k|z|)`
- `norm_greenKernel_smul_sub_sub_le`: the expansion far away
- `integral_mul_add_sq_eq_zero`: solutions of the Helmholtz equation are orthogonal to
  `(Δ + k²) φ`
- `integrable_greenKernel_prod`: the kernel `G_k(x - y)` is integrable on bounded sets of
  `ℝ³ × ℝ³` against bounded functions

## References
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §6.4
-/

@[expose] public section

open MeasureTheory Set Metric Complex
open scoped Real ComplexConjugate

namespace PhysicsMath.Mathematics

local notation "ℝ³" => (Fin 3 → ℝ)

/-- **The outgoing Green function** `e^{ik|z|}/(4π|z|)`. -/
noncomputable def greenKernel (k : ℝ) (z : ℝ³) : ℂ :=
  exp (I * k * radius z) * (newtonKernel z : ℂ)

theorem greenKernel_neg (k : ℝ) (z : ℝ³) : greenKernel k (-z) = greenKernel k z := by
  have h : radius (-z) = radius z := by
    rw [radius, radius, radiusSq, radiusSq]
    simp only [Pi.neg_apply, neg_sq]
  rw [greenKernel, greenKernel, newtonKernel, newtonKernel, h]

theorem greenKernel_sub_comm (k : ℝ) (x y : ℝ³) :
    greenKernel k (x - y) = greenKernel k (y - x) := by
  rw [← greenKernel_neg, neg_sub]

theorem norm_greenKernel (k : ℝ) (z : ℝ³) : ‖greenKernel k z‖ = newtonKernel z := by
  rw [greenKernel, norm_mul, mul_assoc, ← ofReal_mul, norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_of_nonneg (newtonKernel_nonneg z)]

/-- `conj G_k - G_k = -2i (k/4π) sinc(k|z|)`: the imaginary part of the Green function is
regular at the origin. -/
theorem conj_greenKernel_sub_greenKernel (k : ℝ) {z : ℝ³} (hz : z ≠ 0) :
    conj (greenKernel k z) - greenKernel k z
      = -(2 * I) * ((k / (4 * π) : ℝ) : ℂ) * (Real.sinc (k * radius z) : ℂ) := by
  have hr : radius z ≠ 0 := fun h0 => hz (radius_eq_zero.1 h0)
  have h1 : (greenKernel k z).im = k / (4 * π) * Real.sinc (k * radius z) := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp [greenKernel]
    rw [greenKernel, newtonKernel, im_mul_ofReal,
      show I * (k : ℂ) * (radius z : ℂ) = ((k * radius z : ℝ) : ℂ) * I by push_cast; ring,
      exp_ofReal_mul_I_im, Real.sinc_of_ne_zero (mul_ne_zero hk hr)]
    field_simp
  rw [← neg_sub, sub_conj, h1]
  push_cast
  ring

theorem measurable_greenKernel (k : ℝ) : Measurable (greenKernel k) :=
  ((measurable_const.mul
    (measurable_ofReal.comp continuous_radius.measurable)).cexp).mul
    (measurable_ofReal.comp measurable_newtonKernel)

theorem locallyIntegrable_greenKernel (k : ℝ) : LocallyIntegrable (greenKernel k) :=
  locallyIntegrable_newtonKernel.mono (measurable_greenKernel k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      rw [norm_greenKernel, Real.norm_of_nonneg (newtonKernel_nonneg z)])

/-- `G_k(x - y)` times a function that is bounded and vanishes for large `x` or `y` is
integrable on `ℝ³ × ℝ³`. -/
theorem integrable_greenKernel_prod {F : ℝ³ × ℝ³ → ℂ} (hF : AEStronglyMeasurable F)
    {R₁ R₂ C : ℝ} (hC : ∀ p, ‖F p‖ ≤ C) (h₁ : ∀ p : ℝ³ × ℝ³, R₁ < ‖p.1‖ → F p = 0)
    (h₂ : ∀ p : ℝ³ × ℝ³, R₂ < ‖p.2‖ → F p = 0) (k : ℝ) :
    Integrable fun p : ℝ³ × ℝ³ => greenKernel k (p.1 - p.2) * F p := by
  have hf : Integrable ((closedBall (0 : ℝ³) (R₁ + R₂)).indicator newtonKernel) :=
    (locallyIntegrable_newtonKernel.integrableOn_isCompact
      (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall
  have hg : Integrable ((closedBall (0 : ℝ³) R₂).indicator fun _ => C) :=
    (integrableOn_const (isCompact_closedBall (0 : ℝ³) R₂).measure_lt_top.ne
      ).integrable_indicator measurableSet_closedBall
  have hbound := (measurePreserving_sub_prod (volume : Measure ℝ³) volume).integrable_comp
    (g := fun q : ℝ³ × ℝ³ => (closedBall (0 : ℝ³) (R₁ + R₂)).indicator newtonKernel q.1
      * (closedBall (0 : ℝ³) R₂).indicator (fun _ => C) q.2)
    (hf.mul_prod hg).aestronglyMeasurable |>.2 (hf.mul_prod hg)
  refine hbound.mono'
    (((measurable_greenKernel k).comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul hF)
    (Filter.Eventually.of_forall fun p => ?_)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC p)
  have hnn : 0 ≤ (closedBall (0 : ℝ³) (R₁ + R₂)).indicator newtonKernel (p.1 - p.2)
      * (closedBall (0 : ℝ³) R₂).indicator (fun _ => C) p.2 :=
    mul_nonneg (indicator_nonneg (fun z _ => newtonKernel_nonneg z) _)
      (indicator_nonneg (fun _ _ => hC0) _)
  by_cases hF0 : F p = 0
  · rw [hF0, mul_zero, norm_zero]
    exact hnn
  have hy : ‖p.2‖ ≤ R₂ := le_of_not_gt fun h => hF0 (h₂ p h)
  have hx : ‖p.1‖ ≤ R₁ := le_of_not_gt fun h => hF0 (h₁ p h)
  have hz : p.1 - p.2 ∈ closedBall (0 : ℝ³) (R₁ + R₂) :=
    mem_closedBall_zero_iff.2 ((norm_sub_le _ _).trans (add_le_add hx hy))
  rw [norm_mul, norm_greenKernel]
  change _ ≤ (closedBall (0 : ℝ³) (R₁ + R₂)).indicator newtonKernel (p.1 - p.2)
    * (closedBall (0 : ℝ³) R₂).indicator (fun _ => C) p.2
  rw [indicator_of_mem hz, indicator_of_mem (mem_closedBall_zero_iff.2 hy)]
  exact mul_le_mul_of_nonneg_left (hC p) (newtonKernel_nonneg _)

/-- `G_k(x - y)` between two continuous sources with compact support is integrable. -/
theorem integrable_greenKernel_mul_mul (k : ℝ) {a b : ℝ³ → ℂ} (ha : Continuous a)
    (has : HasCompactSupport a) (hb : Continuous b) (hbs : HasCompactSupport b) :
    Integrable (Function.uncurry fun x y => greenKernel k (x - y) * (a y * b x))
      (volume.prod volume) := by
  obtain ⟨R₁, hR₁⟩ := hbs.isCompact.isBounded.subset_closedBall (0 : ℝ³)
  obtain ⟨R₂, hR₂⟩ := has.isCompact.isBounded.subset_closedBall (0 : ℝ³)
  obtain ⟨C₁, hC₁⟩ := hb.bounded_above_of_compact_support hbs
  obtain ⟨C₂, hC₂⟩ := ha.bounded_above_of_compact_support has
  have zero : ∀ {f : ℝ³ → ℂ} {R : ℝ}, tsupport f ⊆ closedBall 0 R → ∀ x : ℝ³, R < ‖x‖ → f x = 0 :=
    fun hR x hx => image_eq_zero_of_notMem_tsupport fun hm =>
      not_le.2 hx (mem_closedBall_zero_iff.1 (hR hm))
  refine integrable_greenKernel_prod (F := fun p => a p.2 * b p.1)
    ((ha.comp continuous_snd).mul (hb.comp continuous_fst)).aestronglyMeasurable
    (R₁ := R₁) (R₂ := R₂) (C := C₂ * C₁) (fun p => ?_) (fun p hp => ?_) (fun p hp => ?_) k
  · rw [norm_mul]
    exact mul_le_mul (hC₂ _) (hC₁ _) (norm_nonneg _) ((norm_nonneg _).trans (hC₂ p.2))
  · rw [zero hR₁ p.1 hp, mul_zero]
  · rw [zero hR₂ p.2 hp, zero_mul]

/-! ### The operator `Δ + k²` on test functions -/

theorem continuous_laplacian_add (k : ℝ) {φ : ℝ³ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous fun x => (∑ i, partialDeriv i (partialDeriv i φ) x) + k ^ 2 * φ x :=
  (continuous_finsetSum _ fun _ _ => continuous_partialDeriv
    (contDiff_partialDeriv (n := 1) hφ)).add (continuous_const.mul hφ.continuous)

theorem hasCompactSupport_laplacian_add (k : ℝ) {φ : ℝ³ → ℝ} (hφs : HasCompactSupport φ) :
    HasCompactSupport fun x => (∑ i, partialDeriv i (partialDeriv i φ) x) + k ^ 2 * φ x :=
  (hasCompactSupport_laplacian hφs).add hφs.mul_left

/-! ### Waves -/

/-- The waves `cos(k n·x + c)` solve the Helmholtz equation for a unit vector `n`. -/
theorem sum_partialDeriv_partialDeriv_cos_wave {k : ℝ} {n : ℝ³} (hn : n ⬝ᵥ n = 1) (c : ℝ)
    (x : ℝ³) :
    ∑ i, partialDeriv i (partialDeriv i fun x => Real.cos (k * (n ⬝ᵥ x) + c)) x
      = -k ^ 2 * Real.cos (k * (n ⬝ᵥ x) + c) := by
  have hd : ∀ (i : Fin 3) (x : ℝ³),
      HasDerivAt (fun s : ℝ => k * (n ⬝ᵥ (x + s • Pi.single i 1)) + c) (k * n i) 0 := by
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

/-- The waves `cos(k n·x + c)` are smooth. -/
theorem contDiff_cos_wave (k : ℝ) (n : ℝ³) (c : ℝ) :
    ContDiff ℝ 2 fun x : ℝ³ => Real.cos (k * (n ⬝ᵥ x) + c) := by
  unfold dotProduct
  exact Real.contDiff_cos.comp ((contDiff_const.mul (ContDiff.sum fun i _ =>
    contDiff_const.mul (contDiff_apply _ _ i))).add contDiff_const)

/-- A real function with `Δf = -k² f` is orthogonal to `(Δ + k²) φ` for test functions `φ`. -/
theorem integral_mul_add_sq_eq_zero {k : ℝ} {f φ : ℝ³ → ℝ} (hf : ContDiff ℝ 2 f)
    (hfe : ∀ x, ∑ i, partialDeriv i (partialDeriv i f) x = -k ^ 2 * f x)
    (hφ : ContDiff ℝ 2 φ) (hφs : HasCompactSupport φ) :
    ∫ x, f x * ((∑ i, partialDeriv i (partialDeriv i φ) x) + k ^ 2 * φ x) = 0 := by
  have hc : Continuous fun x => ∑ i, partialDeriv i (partialDeriv i φ) x :=
    continuous_finsetSum _ fun i _ => continuous_partialDeriv (contDiff_partialDeriv (n := 1) hφ)
  have hcs := hasCompactSupport_laplacian hφs
  have i1 := integrable_mul_of_hasCompactSupport hf.continuous hc hcs
  have i2 : Integrable fun x => f x * (k ^ 2 * φ x) :=
    integrable_mul_of_hasCompactSupport hf.continuous (continuous_const.mul hφ.continuous)
      hφs.mul_left
  simp only [mul_add]
  rw [integral_add i1 i2, integral_mul_sum_partialDeriv_partialDeriv hf hφ hφs]
  have e : ∀ x, (∑ i, partialDeriv i (partialDeriv i f) x) * φ x = -(f x * (k ^ 2 * φ x)) :=
    fun x => by
      rw [hfe]
      ring
  simp only [e, integral_neg, neg_add_cancel]

/-! ### The Green function -/

private theorem contDiff_wave {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) {φ : ℝ³ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (y : ℝ³) :
    ContDiff ℝ 2 fun v : Fin 4 → ℝ => h (v 0) * φ (Fin.tail v + y) := by
  have ht : ContDiff ℝ 2 fun v : Fin 4 → ℝ => (Fin.tail v : ℝ³) :=
    contDiff_pi.2 fun i => contDiff_pi.1 contDiff_id i.succ
  exact (hh.comp (contDiff_pi.1 contDiff_id 0)).mul (hφ.comp (ht.add contDiff_const))

private theorem waveDefect_wave {h : ℝ → ℝ} {k : ℝ} (hh : ContDiff ℝ 2 h)
    (hh2 : ∀ t, deriv (deriv h) t = -k ^ 2 * h t) {φ : ℝ³ → ℝ} (hφ : ContDiff ℝ 2 φ) (y : ℝ³)
    (v : Fin 4 → ℝ) :
    waveDefect (fun v => h (v 0) * φ (Fin.tail v + y)) v
      = h (v 0) * ((∑ i, partialDeriv i (partialDeriv i φ) (Fin.tail v + y))
        + k ^ 2 * φ (Fin.tail v + y)) := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_two
  set g : (Fin 4 → ℝ) → ℝ := fun v => h (v 0) * φ (Fin.tail v + y) with hg
  have hgc : ContDiff ℝ 2 g := contDiff_wave hh hφ y
  have time : ∀ (f : ℝ → ℝ), ContDiff ℝ 1 f → ContDiff ℝ 1 (fun v : Fin 4 → ℝ =>
      f (v 0) * φ (Fin.tail v + y)) → ∀ w : Fin 4 → ℝ,
      partialDeriv 0 (fun v => f (v 0) * φ (Fin.tail v + y)) w
        = deriv f (w 0) * φ (Fin.tail w + y) := by
    intro f hf hc w
    refine partialDeriv_eq_of_hasDerivAt (hc.differentiable one_ne_zero w) ?_
    simp only [line_zero_apply_zero, tail_line_zero]
    have h1 : HasDerivAt f (deriv f (w 0)) (w 0 + 0) := by
      rw [add_zero]
      exact (hf.differentiable one_ne_zero _).hasDerivAt
    simpa using (h1.comp_const_add (w 0) 0).mul_const (φ (Fin.tail w + y))
  have space : ∀ (ψ : ℝ³ → ℝ), ContDiff ℝ 1 ψ → ContDiff ℝ 1 (fun v : Fin 4 → ℝ =>
      h (v 0) * ψ (Fin.tail v + y)) → ∀ (j : Fin 3) (w : Fin 4 → ℝ),
      partialDeriv j.succ (fun v => h (v 0) * ψ (Fin.tail v + y)) w
        = h (w 0) * partialDeriv j ψ (Fin.tail w + y) := by
    intro ψ hψ hc j w
    refine partialDeriv_eq_of_hasDerivAt (hc.differentiable one_ne_zero w) ?_
    simp only [line_succ_apply_zero, tail_line_succ]
    have h1 := hasDerivAt_line_partialDeriv (f := ψ) (x := Fin.tail w + y) (i := j) (t := 0)
      (hψ.differentiable one_ne_zero _)
    rw [zero_smul, add_zero] at h1
    refine (h1.const_mul (h (w 0))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [add_right_comm]
  have e0 : partialDeriv 0 g = fun v => deriv h (v 0) * φ (Fin.tail v + y) :=
    funext (time h hh1 (hgc.of_le one_le_two))
  have e00 : partialDeriv 0 (partialDeriv 0 g) v = -k ^ 2 * h (v 0) * φ (Fin.tail v + y) := by
    have hc : ContDiff ℝ 1 fun v : Fin 4 → ℝ => deriv h (v 0) * φ (Fin.tail v + y) :=
      e0 ▸ contDiff_partialDeriv (n := 1) hgc
    rw [e0, time (deriv h) hh.deriv' hc v, hh2]
  have eii : ∀ i : Fin 3, partialDeriv i.succ (partialDeriv i.succ g) v
      = h (v 0) * partialDeriv i (partialDeriv i φ) (Fin.tail v + y) := by
    intro i
    have e1 : partialDeriv i.succ g = fun v => h (v 0) * partialDeriv i φ (Fin.tail v + y) :=
      funext (space φ hφ1 (hgc.of_le one_le_two) i)
    have hc : ContDiff ℝ 1 fun v : Fin 4 → ℝ => h (v 0) * partialDeriv i φ (Fin.tail v + y) :=
      e1 ▸ contDiff_partialDeriv (n := 1) hgc
    rw [e1, space _ (contDiff_partialDeriv (n := 1) hφ) hc i v]
  rw [waveDefect, e00, Finset.sum_congr rfl fun i _ => eii i, ← Finset.mul_sum]
  ring

private theorem integral_newtonKernel_mul_trig {h : ℝ → ℝ} {k : ℝ} (hh : ContDiff ℝ 2 h)
    (hh2 : ∀ t, deriv (deriv h) t = -k ^ 2 * h t) {φ : ℝ³ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφs : HasCompactSupport φ) (y : ℝ³) :
    ∫ z, newtonKernel z * (h (radius z)
        * ((∑ i, partialDeriv i (partialDeriv i φ) (z + y)) + k ^ 2 * φ (z + y)))
      = -(h 0 * φ y) := by
  obtain ⟨R, hR⟩ := hφs.isCompact.isBounded.subset_closedBall (0 : ℝ³)
  set g : (Fin 4 → ℝ) → ℝ := fun v => h (v 0) * φ (Fin.tail v + y) with hg
  have hs : SpatiallySupported g (2 * (R + ‖y‖) + 1) := by
    intro v hv
    have h0 : φ (Fin.tail v + y) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hm => ?_
      have h1 := mem_closedBall_zero_iff.1 (hR hm)
      have h2 : ‖(Fin.tail v : ℝ³)‖ ≤ R + ‖y‖ := by
        have := norm_le_norm_add_norm_sub (Fin.tail v + y) (Fin.tail v : ℝ³)
        rw [add_sub_cancel_left] at this
        linarith
      have h3 : radius (Fin.tail v : ℝ³) ≤ 2 * ‖(Fin.tail v : ℝ³)‖ := by
        refine (radius_le_mul_norm _).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith
    simp only [hg, h0, mul_zero]
  have key := integral_newtonKernel_mul_wave (contDiff_wave hh hφ y) hs
  simp only [waveDefect_wave hh hh2 hφ y, lightShift_zero_apply, tail_lightShift] at key
  rw [key]
  have t0 : (Fin.tail (0 : Fin 4 → ℝ) : ℝ³) = 0 := rfl
  simp only [Pi.zero_apply, t0, zero_add]

private theorem deriv_deriv_cos_mul (k t : ℝ) :
    deriv (deriv fun t => Real.cos (k * t)) t = -k ^ 2 * Real.cos (k * t) := by
  have i : ∀ t, HasDerivAt (fun t => k * t) k t := fun t => by
    simpa using (hasDerivAt_id' t).const_mul k
  have e : (deriv fun t => Real.cos (k * t)) = fun t => -Real.sin (k * t) * k :=
    funext fun t => (i t).cos.deriv
  rw [e]
  refine ((i t).sin.neg.mul_const k).deriv.trans ?_
  ring

private theorem deriv_deriv_sin_mul (k t : ℝ) :
    deriv (deriv fun t => Real.sin (k * t)) t = -k ^ 2 * Real.sin (k * t) := by
  have i : ∀ t, HasDerivAt (fun t => k * t) k t := fun t => by
    simpa using (hasDerivAt_id' t).const_mul k
  have e : (deriv fun t => Real.sin (k * t)) = fun t => Real.cos (k * t) * k :=
    funext fun t => (i t).sin.deriv
  rw [e]
  refine ((i t).cos.mul_const k).deriv.trans ?_
  ring

/-- **The Green function of the Helmholtz equation**:
`∫ G_k(x - y) (Δφ + k²φ)(x) dx = -φ(y)`. -/
theorem integral_greenKernel_mul_helmholtz (k : ℝ) {φ : ℝ³ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφs : HasCompactSupport φ) (y : ℝ³) :
    ∫ x, greenKernel k (x - y)
        * (((∑ i, partialDeriv i (partialDeriv i φ) x) + k ^ 2 * φ x : ℝ) : ℂ)
      = -(φ y : ℂ) := by
  set L : ℝ³ → ℝ := fun x => (∑ i, partialDeriv i (partialDeriv i φ) x) + k ^ 2 * φ x with hL
  have hc := integral_newtonKernel_mul_trig (h := fun t => Real.cos (k * t)) (k := k)
    (by fun_prop) (deriv_deriv_cos_mul k) hφ hφs y
  have hs := integral_newtonKernel_mul_trig (h := fun t => Real.sin (k * t)) (k := k)
    (by fun_prop) (deriv_deriv_sin_mul k) hφ hφs y
  simp only [mul_zero, Real.cos_zero, one_mul, Real.sin_zero, zero_mul, neg_zero] at hc hs
  have hLc : Continuous L := continuous_laplacian_add k hφ
  have hLs : HasCompactSupport L := hasCompactSupport_laplacian_add k hφs
  have hint : ∀ f : ℝ → ℝ, Continuous f →
      Integrable fun z => newtonKernel z * (f (radius z) * L (z + y)) := fun f hf =>
    integrable_newtonKernel_mul ((hf.comp continuous_radius).mul
        (hLc.comp (continuous_add_const y)))
      ((hLs.comp_homeomorph (Homeomorph.addRight y)).mul_left)
  rw [← integral_add_right_eq_self (fun x => greenKernel k (x - y) * ((L x : ℝ) : ℂ)) y]
  have e : ∀ z, greenKernel k (z + y - y) * ((L (z + y) : ℝ) : ℂ)
      = ((newtonKernel z * (Real.cos (k * radius z) * L (z + y)) : ℝ) : ℂ)
        + ((newtonKernel z * (Real.sin (k * radius z) * L (z + y)) : ℝ) : ℂ) * I := by
    intro z
    rw [add_sub_cancel_right, greenKernel,
      show I * (k : ℂ) * (radius z : ℂ) = ((k * radius z : ℝ) : ℂ) * I by push_cast; ring,
      exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    push_cast
    ring
  have i1 : Integrable fun z =>
      ((newtonKernel z * (Real.cos (k * radius z) * L (z + y)) : ℝ) : ℂ) :=
    (hint (fun r => Real.cos (k * r)) (by fun_prop)).ofReal
  have i2 : Integrable fun z =>
      ((newtonKernel z * (Real.sin (k * radius z) * L (z + y)) : ℝ) : ℂ) :=
    (hint (fun r => Real.sin (k * r)) (by fun_prop)).ofReal
  simp only [e]
  rw [integral_add i1 (i2.mul_const I), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, hc, hs]
  simp

/-- **The Green function far away**:
`G_k(R s - y) = e^{ikR} e^{-ik s·y}/(4πR) + O(1/R²)` for a unit vector `s`. -/
theorem norm_greenKernel_smul_sub_sub_le {s y : ℝ³} (hs : radius s = 1) {R b : ℝ}
    (hy : radius y ≤ b) (hR : 2 * b ≤ R) (hR0 : 0 < R) (k : ℝ) :
    ‖greenKernel k (R • s - y)
        - ((4 * π)⁻¹ : ℝ) * (exp (I * k * R) / R * exp (-(I * k * (s ⬝ᵥ y : ℝ))))‖
      ≤ (4 * π)⁻¹ * ((2 * b + |k| * b ^ 2) / R ^ 2) := by
  have hy0 := radius_nonneg y
  have hb : 0 ≤ b := hy0.trans hy
  set r := radius (R • s - y) with hr
  have h1 := abs_le.1 (abs_radius_smul_sub_sub_le hs hR0.le y)
  rw [← hr] at h1
  have hrR : R / 2 ≤ r := by linarith [h1.1]
  have hr0 : 0 < r := (half_pos hR0).trans_le hrR
  set t := R - s ⬝ᵥ y with ht
  have e1 : greenKernel k (R • s - y)
      = ((4 * π)⁻¹ : ℝ) * (exp (((k * r : ℝ) : ℂ) * I) * ((r⁻¹ : ℝ) : ℂ)) := by
    rw [greenKernel, newtonKernel, ← hr,
      show I * (k : ℂ) * (r : ℂ) = ((k * r : ℝ) : ℂ) * I by push_cast; ring]
    push_cast
    ring
  have e2 : exp (I * k * R) / R * exp (-(I * k * (s ⬝ᵥ y : ℝ)))
      = exp (((k * t : ℝ) : ℂ) * I) * ((R⁻¹ : ℝ) : ℂ) := by
    rw [div_mul_eq_mul_div, ← exp_add, div_eq_mul_inv, ofReal_inv]
    congr 2
    rw [ht]
    push_cast
    ring
  rw [e1, e2, ← mul_sub, norm_mul, Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (4 * π)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have split : exp (((k * r : ℝ) : ℂ) * I) * ((r⁻¹ : ℝ) : ℂ)
        - exp (((k * t : ℝ) : ℂ) * I) * ((R⁻¹ : ℝ) : ℂ)
      = exp (((k * r : ℝ) : ℂ) * I) * ((r⁻¹ - R⁻¹ : ℝ) : ℂ)
        + (exp (((k * r : ℝ) : ℂ) * I) - exp (((k * t : ℝ) : ℂ) * I)) * ((R⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [split]
  have n1 : ‖exp (((k * r : ℝ) : ℂ) * I) * ((r⁻¹ - R⁻¹ : ℝ) : ℂ)‖ ≤ 2 * b / R ^ 2 := by
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      inv_sub_inv hr0.ne' hR0.ne', abs_div, abs_of_pos (mul_pos hr0 hR0),
      div_le_div_iff₀ (mul_pos hr0 hR0) (pow_pos hR0 2)]
    have h2 : |R - r| ≤ b := by
      rw [abs_sub_comm]
      exact (abs_radius_smul_sub_sub_le hs hR0.le y).trans hy
    calc |R - r| * R ^ 2 ≤ b * R ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg R)
      _ = 2 * b * (R / 2 * R) := by ring
      _ ≤ 2 * b * (r * R) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hrR hR0.le) (by positivity)
  have n2 : ‖(exp (((k * r : ℝ) : ℂ) * I) - exp (((k * t : ℝ) : ℂ) * I)) * ((R⁻¹ : ℝ) : ℂ)‖
      ≤ |k| * b ^ 2 / R ^ 2 := by
    have h2 : ‖exp (((k * r : ℝ) : ℂ) * I) - exp (((k * t : ℝ) : ℂ) * I)‖ ≤ |k * r - k * t| := by
      have e : exp (((k * r : ℝ) : ℂ) * I) - exp (((k * t : ℝ) : ℂ) * I)
          = exp (((k * t : ℝ) : ℂ) * I) * (exp (I * ((k * r - k * t : ℝ) : ℂ)) - 1) := by
        rw [mul_sub (exp _), mul_one, ← exp_add]
        congr 2
        push_cast
        ring
      rw [e, norm_mul, norm_exp_ofReal_mul_I, one_mul]
      exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := k * r - k * t)).trans_eq
        (Real.norm_eq_abs _)
    have h3 : |r - t| ≤ b ^ 2 / R := abs_radius_smul_sub_sub_dotProduct_le hs hy hR hR0
    rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.2 hR0.le)]
    refine (mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hR0.le)).trans ?_
    rw [← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (abs_nonneg k))
      (inv_nonneg.2 hR0.le)).trans_eq ?_
    field_simp
  refine (norm_add_le _ _).trans ((add_le_add n1 n2).trans_eq ?_)
  ring

end PhysicsMath.Mathematics
