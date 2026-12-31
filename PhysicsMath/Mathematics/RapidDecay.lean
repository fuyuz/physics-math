module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Smooth functions that decay fast in space, uniformly for bounded times

Functions on `ℝ × ℝᵈ` whose derivatives of every order decay faster than every power of the space
variable, uniformly for bounded values of the first variable. They form an algebra that is closed
under derivatives; one may differentiate their integrals over space and integrate by parts.

## Main results
- `IsRapid.deriv`, `IsRapid.mul`, `IsRapid.add`, `IsRapid.clm_comp`
- `hasDerivAt_integral_of_decay`: differentiation under the integral
- `integral_spaceDeriv_eq_zero`: the integral of a derivative in space vanishes
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {d : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- Faster decay in space than every power, uniformly for bounded times. -/
def DecaysFast (f : ℝ × (Fin d → ℝ) → F) : Prop :=
  ∀ (N : ℕ) (R : ℝ), ∃ C : ℝ, ∀ z x, |z| ≤ R → (1 + ‖x‖) ^ N * ‖f (z, x)‖ ≤ C

/-- A smooth function all of whose derivatives decay fast in space. -/
structure IsRapid (f : ℝ × (Fin d → ℝ) → F) : Prop where
  /-- The function is smooth. -/
  smooth : ContDiff ℝ ∞ f
  /-- All derivatives decay fast. -/
  decay : ∀ k : ℕ, DecaysFast (iteratedFDeriv ℝ k f)

/-- The derivative in the direction `v`. -/
noncomputable def dirDeriv (v : ℝ × (Fin d → ℝ)) (f : ℝ × (Fin d → ℝ) → F) :
    ℝ × (Fin d → ℝ) → F :=
  fun p => fderiv ℝ f p v

/-- The unit vector of the time direction. -/
def timeDir : ℝ × (Fin d → ℝ) := (1, 0)

/-- The unit vector of the space direction `j`. -/
def spaceDir (j : Fin d) : ℝ × (Fin d → ℝ) := (0, Pi.single j 1)

variable {f g : ℝ × (Fin d → ℝ) → F}

omit [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem DecaysFast.of_norm_le {g : ℝ × (Fin d → ℝ) → G} (hf : DecaysFast f) (K : ℝ)
    (h : ∀ p, ‖g p‖ ≤ K * ‖f p‖) : DecaysFast g := by
  intro N R
  obtain ⟨C, hC⟩ := hf N R
  refine ⟨|K| * C, fun z x hz => ?_⟩
  have h0 : 0 ≤ (1 + ‖x‖) ^ N := by positivity
  calc (1 + ‖x‖) ^ N * ‖g (z, x)‖ ≤ (1 + ‖x‖) ^ N * (|K| * ‖f (z, x)‖) :=
        mul_le_mul_of_nonneg_left ((h _).trans
          (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))) h0
    _ = |K| * ((1 + ‖x‖) ^ N * ‖f (z, x)‖) := by ring
    _ ≤ |K| * C := mul_le_mul_of_nonneg_left (hC z x hz) (abs_nonneg K)

omit [NormedSpace ℝ F] in
theorem DecaysFast.add (hf : DecaysFast f) (hg : DecaysFast g) : DecaysFast (f + g) := by
  intro N R
  obtain ⟨C, hC⟩ := hf N R
  obtain ⟨D, hD⟩ := hg N R
  refine ⟨C + D, fun z x hz => ?_⟩
  have h0 : 0 ≤ (1 + ‖x‖) ^ N := by positivity
  calc (1 + ‖x‖) ^ N * ‖(f + g) (z, x)‖
      ≤ (1 + ‖x‖) ^ N * (‖f (z, x)‖ + ‖g (z, x)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) h0
    _ ≤ C + D := by
      rw [mul_add]
      exact add_le_add (hC z x hz) (hD z x hz)

theorem DecaysFast.mul_bounds {f g : ℝ × (Fin d → ℝ) → ℝ} (hf : DecaysFast f)
    (hg : DecaysFast g) : DecaysFast fun p => ‖f p‖ * ‖g p‖ := by
  intro N R
  obtain ⟨C, hC⟩ := hf N R
  obtain ⟨D, hD⟩ := hg 0 R
  refine ⟨C * D, fun z x hz => ?_⟩
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC z x hz)
  rw [norm_mul, norm_norm, norm_norm, ← mul_assoc]
  exact mul_le_mul (hC z x hz) (by simpa using hD z x hz) (norm_nonneg _) hC0

theorem DecaysFast.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × (Fin d → ℝ) → ℝ}
    (hf : ∀ i ∈ s, DecaysFast (f i)) : DecaysFast fun p => ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun N R => ⟨0, fun z x _ => by simp⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- A coordinate times a fast decaying function decays fast. -/
theorem DecaysFast.coord_mul {f : ℝ × (Fin d → ℝ) → ℝ} (hf : DecaysFast f) (j : Fin d) :
    DecaysFast fun p => p.2 j * f p := by
  intro N R
  obtain ⟨C, hC⟩ := hf (N + 1) R
  refine ⟨C, fun z x hz => le_trans ?_ (hC z x hz)⟩
  rw [pow_succ, mul_assoc, norm_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    (by positivity)
  exact (norm_le_pi_norm x j).trans (by linarith [norm_nonneg x])

theorem IsRapid.decaysFast (hf : IsRapid f) : DecaysFast f := by
  intro N R
  obtain ⟨C, hC⟩ := hf.decay 0 N R
  exact ⟨C, fun z x hz => by simpa using hC z x hz⟩

theorem IsRapid.differentiable (hf : IsRapid f) : Differentiable ℝ f :=
  hf.smooth.differentiable (by simp)

theorem IsRapid.add (hf : IsRapid f) (hg : IsRapid g) : IsRapid (f + g) := by
  refine ⟨hf.smooth.add hg.smooth, fun k => ?_⟩
  have e : iteratedFDeriv ℝ k (f + g) = iteratedFDeriv ℝ k f + iteratedFDeriv ℝ k g :=
    funext fun p => iteratedFDeriv_add_apply (hf.smooth.of_le (mod_cast le_top)).contDiffAt
      (hg.smooth.of_le (mod_cast le_top)).contDiffAt
  rw [e]
  exact (hf.decay k).add (hg.decay k)

theorem IsRapid.clm_comp (hf : IsRapid f) (L : F →L[ℝ] G) : IsRapid fun p => L (f p) := by
  refine ⟨L.contDiff.comp hf.smooth, fun k => (hf.decay k).of_norm_le ‖L‖ fun p => ?_⟩
  exact L.norm_iteratedFDeriv_comp_left (hf.smooth.contDiffAt (x := p)) (mod_cast le_top)

/-- The derivative of a rapid function is rapid. -/
theorem IsRapid.deriv (hf : IsRapid f) (v : ℝ × (Fin d → ℝ)) : IsRapid (dirDeriv v f) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.smooth.fderiv_right (mod_cast le_rfl)
  have r : IsRapid (fderiv ℝ f) := by
    refine ⟨h1, fun k => (hf.decay (k + 1)).of_norm_le 1 fun p => ?_⟩
    rw [one_mul, norm_iteratedFDeriv_fderiv]
  exact r.clm_comp (ContinuousLinearMap.apply ℝ F v)

theorem IsRapid.mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {f g : ℝ × (Fin d → ℝ) → A}
    (hf : IsRapid f) (hg : IsRapid g) : IsRapid fun p => f p * g p := by
  refine ⟨hf.smooth.mul hg.smooth, fun k => ?_⟩
  have s : DecaysFast fun p => ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * (‖‖iteratedFDeriv ℝ i f p‖‖ * ‖‖iteratedFDeriv ℝ (k - i) g p‖‖) := by
    refine DecaysFast.sum _ fun i _ => ?_
    have a : DecaysFast fun p => ‖iteratedFDeriv ℝ i f p‖ :=
      (hf.decay i).of_norm_le 1 fun p => by rw [norm_norm, one_mul]
    have b : DecaysFast fun p => ‖iteratedFDeriv ℝ (k - i) g p‖ :=
      (hg.decay (k - i)).of_norm_le 1 fun p => by rw [norm_norm, one_mul]
    refine (a.mul_bounds b).of_norm_le (k.choose i : ℝ) fun p => ?_
    rw [norm_mul, Real.norm_natCast]
  refine s.of_norm_le 1 fun p => ?_
  have h := norm_iteratedFDeriv_mul_le hf.smooth hg.smooth p (n := k) (mod_cast le_top)
  rw [one_mul]
  refine h.trans (le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (le_abs_self _))
  rw [norm_norm, norm_norm, mul_assoc]

/-! ### Derivative rules -/

theorem dirDeriv_add (v : ℝ × (Fin d → ℝ)) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    dirDeriv v (f + g) = dirDeriv v f + dirDeriv v g := by
  funext p
  simp only [dirDeriv, Pi.add_apply]
  rw [fderiv_add (hf p) (hg p), add_apply]

theorem dirDeriv_clm_comp (v : ℝ × (Fin d → ℝ)) (L : F →L[ℝ] G) (hf : Differentiable ℝ f) :
    dirDeriv v (fun p => L (f p)) = fun p => L (dirDeriv v f p) := by
  funext p
  exact congrArg (fun M => M v) (L.hasFDerivAt.comp p (hf p).hasFDerivAt).fderiv

theorem dirDeriv_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (v : ℝ × (Fin d → ℝ))
    {f g : ℝ × (Fin d → ℝ) → A} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (p : ℝ × (Fin d → ℝ)) :
    dirDeriv v (fun p => f p * g p) p = f p * dirDeriv v g p + dirDeriv v f p * g p := by
  simp only [dirDeriv]
  rw [fderiv_fun_mul' (hf p) (hg p)]
  rfl

/-- Derivatives of smooth functions commute. -/
theorem dirDeriv_comm (v w : ℝ × (Fin d → ℝ)) (hf : ContDiff ℝ ∞ f) :
    dirDeriv v (dirDeriv w f) = dirDeriv w (dirDeriv v f) := by
  funext p
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero p
  have e : ∀ u w : ℝ × (Fin d → ℝ),
      dirDeriv u (dirDeriv w f) p = fderiv ℝ (fderiv ℝ f) p u w := by
    intro u w
    have := (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp p h2.hasFDerivAt
    exact congrArg (fun M => M u) this.fderiv
  rw [e, e]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top)) v w

/-! ### Integrals over space -/

/-- A continuous fast decaying function is integrable over space. -/
theorem integrable_of_decaysFast {f : ℝ × (Fin d → ℝ) → ℝ} (hc : Continuous f)
    (hf : DecaysFast f) (z : ℝ) : Integrable fun x => f (z, x) := by
  obtain ⟨C, hC⟩ := hf (d + 1) |z|
  have hi : Integrable fun x : Fin d → ℝ => C * (1 + ‖x‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
    refine (integrable_one_add_norm ?_).const_mul C
    simp
  refine hi.mono' (hc.comp (by fun_prop : Continuous fun x : Fin d → ℝ => (z, x))
    ).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have h0 : 0 < (1 + ‖x‖) ^ (d + 1) := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ h0,
    mul_comm]
  exact hC z x le_rfl

/-- **Differentiation under the integral** over space. -/
theorem hasDerivAt_integral_of_decay {f f' : ℝ × (Fin d → ℝ) → ℝ}
    (h : ∀ z x, HasDerivAt (fun z => f (z, x)) (f' (z, x)) z) (hc : Continuous f)
    (hc' : Continuous f') (hf : DecaysFast f) (hf' : DecaysFast f') (z₀ : ℝ) :
    HasDerivAt (fun z => ∫ x, f (z, x)) (∫ x, f' (z₀, x)) z₀ := by
  obtain ⟨C, hC⟩ := hf' (d + 1) (|z₀| + 1)
  have hi : Integrable fun x : Fin d → ℝ => C * (1 + ‖x‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
    refine (integrable_one_add_norm ?_).const_mul C
    simp
  have cont : ∀ {g : ℝ × (Fin d → ℝ) → ℝ}, Continuous g → ∀ z,
      AEStronglyMeasurable (fun x => g (z, x)) volume := fun hg z =>
    (hg.comp (by fun_prop : Continuous fun x : Fin d → ℝ => (z, x))).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun z x => f' (z, x))
    (ball_mem_nhds z₀ one_pos) (Filter.Eventually.of_forall (cont hc))
    (integrable_of_decaysFast hc hf z₀) (cont hc' z₀) (Filter.Eventually.of_forall
      fun x z hz => ?_) hi (Filter.Eventually.of_forall fun x z _ => h z x)).2
  have hz' : |z| ≤ |z₀| + 1 := by
    have h1 : |z - z₀| < 1 := by rwa [← Real.dist_eq]
    have h2 := abs_sub_abs_le_abs_sub z z₀
    linarith
  have h0 : 0 < (1 + ‖x‖) ^ (d + 1) := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ h0,
    mul_comm]
  exact hC z x hz'

/-- The integral over space of a derivative in space vanishes. -/
theorem integral_spaceDeriv_eq_zero {f : ℝ × (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 1 f)
    (j : Fin d) (h0 : DecaysFast f) (h1 : DecaysFast (dirDeriv (spaceDir j) f)) (z : ℝ) :
    ∫ x, dirDeriv (spaceDir j) f (z, x) = 0 := by
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have c1 : Continuous (dirDeriv (spaceDir j) f) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have slice : ∀ x, HasFDerivAt (fun x => f (z, x))
      ((fderiv ℝ f (z, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))) x := fun x =>
    (hd (z, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right z x)
  have e : ∀ x, fderiv ℝ (fun x => f (z, x)) x (Pi.single j 1) = dirDeriv (spaceDir j) f (z, x) :=
    fun x => by rw [(slice x).fderiv]; rfl
  have i1 := integrable_of_decaysFast c1 h1 z
  have i0 := integrable_of_decaysFast hf.continuous h0 z
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Fin d → ℝ => (1 : ℝ)) (g := fun x => f (z, x)) (v := Pi.single j 1)
    (by simp) (by simpa only [one_mul, e] using i1) (by simpa only [one_mul] using i0)
    (fun _ _ => differentiableAt_const _) (fun x _ => (slice x).differentiableAt)
  simpa [e] using h

/-! ### Continuously differentiable functions with fast decay, and balance laws -/

/-- A `C¹` function that decays fast in space together with its first derivatives. -/
structure IsFastC1 (f : ℝ × (Fin d → ℝ) → ℝ) : Prop where
  /-- The function is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 f
  /-- The function decays fast. -/
  decay : DecaysFast f
  /-- Its derivatives decay fast. -/
  decay_deriv : ∀ v, DecaysFast (dirDeriv v f)

theorem IsRapid.isFastC1 {f : ℝ × (Fin d → ℝ) → ℝ} (hf : IsRapid f) : IsFastC1 f :=
  ⟨hf.smooth.of_le (WithTop.coe_le_coe.2 le_top), hf.decaysFast, fun v => (hf.deriv v).decaysFast⟩

theorem IsFastC1.add {f g : ℝ × (Fin d → ℝ) → ℝ} (hf : IsFastC1 f) (hg : IsFastC1 g) :
    IsFastC1 fun p => f p + g p := by
  refine ⟨hf.contDiff.add hg.contDiff, hf.decay.add hg.decay, fun v => ?_⟩
  have e : dirDeriv v (fun p => f p + g p) = dirDeriv v f + dirDeriv v g :=
    dirDeriv_add v (hf.contDiff.differentiable one_ne_zero)
      (hg.contDiff.differentiable one_ne_zero)
  rw [e]
  exact (hf.decay_deriv v).add (hg.decay_deriv v)

theorem IsFastC1.const_mul {f : ℝ × (Fin d → ℝ) → ℝ} (hf : IsFastC1 f) (c : ℝ) :
    IsFastC1 fun p => c * f p := by
  refine ⟨contDiff_const.mul hf.contDiff, hf.decay.of_norm_le ‖c‖ fun p => ?_, fun v => ?_⟩
  · rw [norm_mul]
  · refine (hf.decay_deriv v).of_norm_le ‖c‖ fun p => ?_
    have e : dirDeriv v (fun p => c * f p) p = c * dirDeriv v f p := by
      simp only [dirDeriv]
      rw [fderiv_const_mul (hf.contDiff.differentiable one_ne_zero p), smul_apply, smul_eq_mul]
    rw [e, norm_mul]

theorem IsFastC1.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × (Fin d → ℝ) → ℝ}
    (hf : ∀ i ∈ s, IsFastC1 (f i)) : IsFastC1 fun p => ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using contDiff_const, fun N R => ⟨0, fun z x _ => by simp⟩,
      fun v N R => ⟨0, fun z x _ => by simp [dirDeriv]⟩⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem hasFDerivAt_coord (j : Fin d) (p : ℝ × (Fin d → ℝ)) :
    HasFDerivAt (fun p : ℝ × (Fin d → ℝ) => p.2 j)
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))) p :=
  ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))).hasFDerivAt

theorem differentiable_coord_mul {f : ℝ × (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (j : Fin d) : Differentiable ℝ fun p => p.2 j * f p :=
  fun p => ((hasFDerivAt_coord j p).fun_mul (hf p).hasFDerivAt).differentiableAt

theorem dirDeriv_fun_add {f g : ℝ × (Fin d → ℝ) → F} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (v p : ℝ × (Fin d → ℝ)) :
    dirDeriv v (fun q => f q + g q) p = dirDeriv v f p + dirDeriv v g p :=
  congrFun (dirDeriv_add v hf hg) p

theorem dirDeriv_const_mul {f : ℝ × (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (c : ℝ)
    (v p : ℝ × (Fin d → ℝ)) : dirDeriv v (fun q => c * f q) p = c * dirDeriv v f p := by
  simp only [dirDeriv]
  rw [fderiv_const_mul (hf p), smul_apply, smul_eq_mul]

/-- `∂_v (x_j f) = v_j f + x_j ∂_v f`. -/
theorem dirDeriv_coord_mul {f : ℝ × (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (j : Fin d)
    (v p : ℝ × (Fin d → ℝ)) :
    dirDeriv v (fun p => p.2 j * f p) p = v.2 j * f p + p.2 j * dirDeriv v f p := by
  simp only [dirDeriv]
  rw [((hasFDerivAt_coord j p).fun_mul (hf p).hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply]
  ring

theorem IsFastC1.coord_mul {f : ℝ × (Fin d → ℝ) → ℝ} (hf : IsFastC1 f) (j : Fin d) :
    IsFastC1 fun p => p.2 j * f p := by
  have c : ContDiff ℝ 1 fun p : ℝ × (Fin d → ℝ) => p.2 j :=
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))).contDiff
  refine ⟨c.mul hf.contDiff, hf.decay.coord_mul j, fun v => ?_⟩
  have e : dirDeriv v (fun p => p.2 j * f p)
      = (fun p => v.2 j * f p) + fun p => p.2 j * dirDeriv v f p :=
    funext fun p => dirDeriv_coord_mul (hf.contDiff.differentiable one_ne_zero) j v p
  rw [e]
  refine DecaysFast.add (hf.decay.of_norm_le ‖v.2 j‖ fun p => ?_) ((hf.decay_deriv v).coord_mul j)
  rw [norm_mul]

/-- The derivative in time of the value at a fixed place. -/
theorem hasDerivAt_time {f : ℝ × (Fin d → ℝ) → F} (hf : Differentiable ℝ f) (z : ℝ)
    (x : Fin d → ℝ) : HasDerivAt (fun z => f (z, x)) (dirDeriv timeDir f (z, x)) z :=
  (hf (z, x)).hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_id z).prodMk (hasDerivAt_const z x))

/-- **Balance law**: if `∂_z h = Σ_j ∂_j J_j + q` with fast decaying functions, then
`d/dz ∫h = ∫q`. -/
theorem hasDerivAt_integral_of_flux {h q : ℝ × (Fin d → ℝ) → ℝ}
    {J : Fin d → ℝ × (Fin d → ℝ) → ℝ} (hh : IsFastC1 h) (hJ : ∀ j, IsFastC1 (J j))
    (hq : Continuous q) (hq' : DecaysFast q)
    (e : ∀ p, dirDeriv timeDir h p = ∑ j, dirDeriv (spaceDir j) (J j) p + q p) (z : ℝ) :
    HasDerivAt (fun z => ∫ x, h (z, x)) (∫ x, q (z, x)) z := by
  have cd : ∀ {f : ℝ × (Fin d → ℝ) → ℝ}, ContDiff ℝ 1 f → ∀ v, Continuous (dirDeriv v f) :=
    fun hf v => (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have d := hasDerivAt_integral_of_decay (f := h) (f' := dirDeriv timeDir h)
    (hasDerivAt_time (hh.contDiff.differentiable one_ne_zero)) hh.contDiff.continuous
    (cd hh.contDiff _) hh.decay (hh.decay_deriv _) z
  refine d.congr_deriv ?_
  have i : ∀ j, Integrable fun x => dirDeriv (spaceDir j) (J j) (z, x) := fun j =>
    integrable_of_decaysFast (cd (hJ j).contDiff _) ((hJ j).decay_deriv _) z
  simp only [e]
  rw [integral_add (integrable_finsetSum _ fun j _ => i j) (integrable_of_decaysFast hq hq' z),
    integral_finsetSum _ fun j _ => i j, Finset.sum_eq_zero fun j _ =>
      integral_spaceDeriv_eq_zero (hJ j).contDiff j (hJ j).decay ((hJ j).decay_deriv _) z,
    zero_add]

theorem dirDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × (Fin d → ℝ) → F}
    (hf : ∀ i ∈ s, Differentiable ℝ (f i)) (v p : ℝ × (Fin d → ℝ)) :
    dirDeriv v (fun p => ∑ i ∈ s, f i p) p = ∑ i ∈ s, dirDeriv v (f i) p := by
  simp only [dirDeriv]
  rw [fderiv_fun_sum fun i hi => hf i hi p, _root_.sum_apply]

end PhysicsMath.Mathematics
