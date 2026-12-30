module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhysicsMath.Mathematics.GaussianKernelPositivity

/-!
# The Coulomb kernel is positive

`∬ f(x) f(y)/|x - y| d³x d³y ≥ 0` for every integrable `f` on three-dimensional space for which
the integrand is integrable. The proof writes `1/r = π^{-1/2} ∫₀^∞ e^{-t r²} t^{-1/2} dt` and uses
that the Gaussian is a positive kernel. Pure mathematics; no physical assumption is used.

## Main results
- `integrable_mul_div_dist_of_nonneg`: the mutual energy of two densities of finite energy is
  finite
- `integral_mul_div_dist_nonneg`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set
open scoped Real ENNReal

/-- Space. -/
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- The Gaussian kernel is positive: `0 ≤ ∬ f(x) f(y) e^{-t|x-y|²}`. -/
private theorem integral_mul_gaussian_nonneg {f : E₃ → ℝ} (hm : Measurable f) (hf : Integrable f)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ ∫ x, ∫ y, f x * f y * Real.exp (-(t * ‖x - y‖ ^ 2)) := by
  have e : ∀ x y : E₃,
      -‖√(2 * t) • x - √(2 * t) • y‖ ^ 2 / 2 = -(t * ‖x - y‖ ^ 2) := by
    intro x y
    rw [← smul_sub, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
    ring
  have h := integral_gaussian_coupling_self_nonneg (μ := (volume : Measure E₃))
    (a := fun x => √(2 * t) • x) hm hf (measurable_const_smul _)
  simpa only [e] using h

private theorem integrable_mul_gaussian {f g : E₃ → ℝ} (hf : Integrable f) (hg : Integrable g)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p : E₃ × E₃ => f p.1 * g p.2 * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2))) := by
  have i : Integrable fun p : E₃ × E₃ => f p.1 * g p.2 := hf.mul_prod hg
  refine i.norm.mono' (i.1.mul (by fun_prop)) (ae_of_all _ fun p => ?_)
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg ht (sq_nonneg _))))

private theorem integral_mul_gaussian_swap (f g : E₃ → ℝ) (t : ℝ) :
    ∫ p : E₃ × E₃, f p.1 * g p.2 * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2))
      = ∫ p : E₃ × E₃, g p.1 * f p.2 * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2)) := by
  rw [Measure.volume_eq_prod, ← integral_prod_swap]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap, norm_sub_rev p.2 p.1]
  ring

private theorem two_mul_integral_gaussian_le {f g : E₃ → ℝ} (mf : Measurable f)
    (mg : Measurable g) (hf : Integrable f) (hg : Integrable g) {t : ℝ} (ht : 0 ≤ t) :
    2 * ∫ p : E₃ × E₃, f p.1 * g p.2 * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2))
      ≤ (∫ p : E₃ × E₃, f p.1 * f p.2 * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2)))
        + ∫ p : E₃ × E₃, g p.1 * g p.2 * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2)) := by
  have d : Integrable fun x => f x - g x := hf.sub hg
  have h := integral_mul_gaussian_nonneg (mf.sub mg) d ht
  have i : ∫ x, ∫ y, (f x - g x) * (f y - g y) * Real.exp (-(t * ‖x - y‖ ^ 2))
      = ∫ p : E₃ × E₃, (f p.1 - g p.1) * (f p.2 - g p.2)
        * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2)) := by
    rw [Measure.volume_eq_prod, integral_prod _ (integrable_mul_gaussian d d ht)]
  simp only [Pi.sub_apply] at h
  rw [i] at h
  have i1 := integrable_mul_gaussian hf hf ht
  have i2 := integrable_mul_gaussian hf hg ht
  have i3 := integrable_mul_gaussian hg hf ht
  have i4 := integrable_mul_gaussian hg hg ht
  have s1 := i1.sub i2
  have s2 := s1.sub i3
  have a := integral_add s2 i4
  have b := integral_sub s1 i3
  have c := integral_sub i1 i2
  simp only [Pi.sub_apply] at a b c
  have e : (fun p : E₃ × E₃ => (f p.1 - g p.1) * (f p.2 - g p.2)
        * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2)))
      = fun p => f p.1 * f p.2 * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2))
        - f p.1 * g p.2 * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2))
        - g p.1 * f p.2 * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2))
        + g p.1 * g p.2 * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2)) := by
    funext p
    ring
  rw [e, a, b, c, integral_mul_gaussian_swap g f] at h
  linarith

/-- `∫₀^∞ t^{-1/2} e^{-t r²} dt = √π / r`. -/
private theorem lintegral_rpow_mul_gaussian {r : ℝ} (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2) : ℝ) * Real.exp (-(t * r ^ 2)))
      = ENNReal.ofReal (√π / r) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := r ^ 2) one_half_pos
    (pow_pos hr 2)
  have v : (1 / r ^ 2) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) = √π / r := by
    rw [← Real.sqrt_eq_rpow, Real.Gamma_one_half_eq, ← one_div_pow, Real.sqrt_sq (by positivity),
      one_div_mul_eq_div]
  have e : ∀ t : ℝ, t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(r ^ 2 * t))
      = t ^ (-(1 / 2) : ℝ) * Real.exp (-(t * r ^ 2)) := fun t => by
    rw [mul_comm (r ^ 2), show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
  simp only [e, v] at h
  rw [← h, ofReal_integral_eq_lintegral_ofReal]
  · exact .of_integral_ne_zero (h ▸ (div_pos (Real.sqrt_pos.2 Real.pi_pos) hr).ne')
  · exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) =>
      mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le)

/-- The Coulomb energy as a superposition of Gaussian energies. -/
private theorem lintegral_mul_div_dist {f g : E₃ → ℝ} (mf : Measurable f) (mg : Measurable g)
    (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal √π * ∫⁻ p : E₃ × E₃, ENNReal.ofReal (f p.1 * g p.2 / ‖p.1 - p.2‖)
      = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2) : ℝ))
        * ∫⁻ p : E₃ × E₃,
          ENNReal.ofReal (f p.1 * g p.2 * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2))) := by
  have off : ∀ᵐ p : E₃ × E₃, p.1 ≠ p.2 := by
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst
      measurable_snd).compl).2 (ae_of_all _ fun x => ?_)
    filter_upwards [Measure.ae_ne volume x] with y hy using hy.symm
  have point : ∀ p : E₃ × E₃, p.1 ≠ p.2 →
      ENNReal.ofReal √π * ENNReal.ofReal (f p.1 * g p.2 / ‖p.1 - p.2‖)
        = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2) : ℝ))
          * ENNReal.ofReal (f p.1 * g p.2 * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2))) := by
    intro p hp
    have r0 : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
    have c0 : 0 ≤ f p.1 * g p.2 := mul_nonneg (nf _) (ng _)
    have e : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2) : ℝ))
          * ENNReal.ofReal (f p.1 * g p.2 * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2)))
        = ENNReal.ofReal (f p.1 * g p.2)
          * ENNReal.ofReal (t ^ (-(1 / 2) : ℝ) * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2))) := by
      intro t (ht : 0 < t)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← ENNReal.ofReal_mul c0]
      congr 1
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi e,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_rpow_mul_gaussian r0,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul c0]
    congr 1
    ring
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_congr_ae (off.mono point), lintegral_lintegral_swap (by fun_prop)]
  exact lintegral_congr fun t => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem two_mul_ofReal (a : ℝ) : 2 * ENNReal.ofReal a = ENNReal.ofReal (2 * a) := by
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- The inequality between mutual and self energies as lower integrals, Gaussian by Gaussian. -/
private theorem two_mul_lintegral_div_dist_le {f g : E₃ → ℝ} (mf : Measurable f)
    (mg : Measurable g) (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x) (hf : Integrable f)
    (hg : Integrable g) :
    2 * ∫⁻ p : E₃ × E₃, ENNReal.ofReal (f p.1 * g p.2 / ‖p.1 - p.2‖)
      ≤ (∫⁻ p : E₃ × E₃, ENNReal.ofReal (f p.1 * f p.2 / ‖p.1 - p.2‖))
        + ∫⁻ p : E₃ × E₃, ENNReal.ofReal (g p.1 * g p.2 / ‖p.1 - p.2‖) := by
  have c0 : ENNReal.ofReal √π ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 Real.pi_pos)).ne'
  refine (ENNReal.mul_le_mul_iff_right c0 ENNReal.ofReal_ne_top).1 ?_
  have m : ∀ {u v : E₃ → ℝ}, Measurable u → Measurable v → Measurable fun t : ℝ =>
      ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) * ∫⁻ p : E₃ × E₃,
        ENNReal.ofReal (u p.1 * v p.2 * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2))) := by
    intro u v mu mv
    refine (measurable_id.pow_const _).ennreal_ofReal.mul
      (Measurable.lintegral_prod_right' (f := fun q : ℝ × (E₃ × E₃) =>
        ENNReal.ofReal (u q.2.1 * v q.2.2 * Real.exp (-(q.1 * ‖q.2.1 - q.2.2‖ ^ 2)))) ?_)
    fun_prop
  rw [mul_left_comm, mul_add]
  rw [lintegral_mul_div_dist mf mg nf ng, lintegral_mul_div_dist mf mf nf nf,
    lintegral_mul_div_dist mg mg ng ng, ← lintegral_const_mul 2 (m mf mg),
    ← lintegral_add_left (m mf mf)]
  refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [mul_left_comm, ← mul_add]
  refine mul_le_mul_right ?_ _
  have l : ∀ {u v : E₃ → ℝ}, (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) → Integrable u → Integrable v →
      ∫⁻ p : E₃ × E₃, ENNReal.ofReal (u p.1 * v p.2 * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2)))
        = ENNReal.ofReal (∫ p : E₃ × E₃,
          u p.1 * v p.2 * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2))) := fun hu hv iu iv =>
    (ofReal_integral_eq_lintegral_ofReal (integrable_mul_gaussian iu iv ht.le)
      (ae_of_all _ fun p => mul_nonneg (mul_nonneg (hu _) (hv _)) (Real.exp_pos _).le)).symm
  have pos : ∀ {u : E₃ → ℝ}, (∀ x, 0 ≤ u x) →
      0 ≤ ∫ p : E₃ × E₃, u p.1 * u p.2 * Real.exp (-(t * ‖p.1 - p.2‖ ^ 2)) := fun hu =>
    integral_nonneg fun p => mul_nonneg (mul_nonneg (hu _) (hu _)) (Real.exp_pos _).le
  rw [l nf ng hf hg, l nf nf hf hf, l ng ng hg hg, ← ENNReal.ofReal_add (pos nf) (pos ng),
    two_mul_ofReal]
  exact ENNReal.ofReal_le_ofReal (two_mul_integral_gaussian_le mf mg hf hg ht.le)

private theorem integrable_and_le_of_measurable {f g : E₃ → ℝ} (mf : Measurable f)
    (mg : Measurable g) (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x) (hf : Integrable f)
    (hg : Integrable g) (ff : Integrable fun p : E₃ × E₃ => f p.1 * f p.2 / ‖p.1 - p.2‖)
    (gg : Integrable fun p : E₃ × E₃ => g p.1 * g p.2 / ‖p.1 - p.2‖) :
    Integrable (fun p : E₃ × E₃ => f p.1 * g p.2 / ‖p.1 - p.2‖) ∧
      2 * ∫ p : E₃ × E₃, f p.1 * g p.2 / ‖p.1 - p.2‖
        ≤ (∫ p : E₃ × E₃, f p.1 * f p.2 / ‖p.1 - p.2‖)
          + ∫ p : E₃ × E₃, g p.1 * g p.2 / ‖p.1 - p.2‖ := by
  set I : (E₃ → ℝ) → (E₃ → ℝ) → ℝ≥0∞ := fun u v =>
    ∫⁻ p : E₃ × E₃, ENNReal.ofReal (u p.1 * v p.2 / ‖p.1 - p.2‖) with hI
  have nn : ∀ {u v : E₃ → ℝ}, (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) →
      0 ≤ᵐ[volume] fun p : E₃ × E₃ => u p.1 * v p.2 / ‖p.1 - p.2‖ := fun hu hv =>
    ae_of_all _ fun p => div_nonneg (mul_nonneg (hu _) (hv _)) (norm_nonneg _)
  have two : ∀ a : ℝ, 2 * ENNReal.ofReal a = ENNReal.ofReal (2 * a) := two_mul_ofReal
  have key : 2 * I f g ≤ I f f + I g g := two_mul_lintegral_div_dist_le mf mg nf ng hf hg
  have eq : ∀ {u v : E₃ → ℝ}, (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) →
      Integrable (fun p : E₃ × E₃ => u p.1 * v p.2 / ‖p.1 - p.2‖) →
      I u v = ENNReal.ofReal (∫ p : E₃ × E₃, u p.1 * v p.2 / ‖p.1 - p.2‖) := fun hu hv i =>
    (ofReal_integral_eq_lintegral_ofReal i (nn hu hv)).symm
  have finite : I f g ≠ ∞ := by
    have h : I f f + I g g ≠ ∞ := by
      rw [eq nf nf ff, eq ng ng gg]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
    refine ne_top_of_le_ne_top h (le_trans ?_ key)
    rw [two_mul]
    exact le_self_add
  have fg : Integrable fun p : E₃ × E₃ => f p.1 * g p.2 / ‖p.1 - p.2‖ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (Measurable.aestronglyMeasurable (by fun_prop)) (nn nf ng)).1 finite
  refine ⟨fg, ?_⟩
  have i0 : ∀ {u v : E₃ → ℝ}, (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) →
      0 ≤ ∫ p : E₃ × E₃, u p.1 * v p.2 / ‖p.1 - p.2‖ := fun hu hv =>
    integral_nonneg_of_ae (nn hu hv)
  rw [eq nf ng fg, eq nf nf ff, eq ng ng gg, ← ENNReal.ofReal_add (i0 nf nf) (i0 ng ng),
    two] at key
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (i0 nf nf) (i0 ng ng))).1 key

/-- **The mutual Coulomb energy of two densities of finite energy is finite**, and at most the
mean of the two energies. -/
theorem integrable_mul_div_dist_of_nonneg {f g : E₃ → ℝ} (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x)
    (hf : Integrable f) (hg : Integrable g)
    (ff : Integrable fun p : E₃ × E₃ => f p.1 * f p.2 / ‖p.1 - p.2‖)
    (gg : Integrable fun p : E₃ × E₃ => g p.1 * g p.2 / ‖p.1 - p.2‖) :
    Integrable (fun p : E₃ × E₃ => f p.1 * g p.2 / ‖p.1 - p.2‖) ∧
      2 * ∫ p : E₃ × E₃, f p.1 * g p.2 / ‖p.1 - p.2‖
        ≤ (∫ p : E₃ × E₃, f p.1 * f p.2 / ‖p.1 - p.2‖)
          + ∫ p : E₃ × E₃, g p.1 * g p.2 / ‖p.1 - p.2‖ := by
  -- measurable representatives that are not negative
  have rep : ∀ {u : E₃ → ℝ}, (∀ x, 0 ≤ u x) → Integrable u →
      ∃ v : E₃ → ℝ, Measurable v ∧ (∀ x, 0 ≤ v x) ∧ u =ᵐ[volume] v := by
    intro u nu iu
    refine ⟨fun x => max (iu.1.mk u x) 0, iu.1.stronglyMeasurable_mk.measurable.max
      measurable_const, fun x => le_max_right _ _, ?_⟩
    filter_upwards [iu.1.ae_eq_mk] with x hx
    rw [← hx, max_eq_left (nu x)]
  obtain ⟨f', mf, nf', ef⟩ := rep nf hf
  obtain ⟨g', mg, ng', eg⟩ := rep ng hg
  have pr : ∀ {u u' v v' : E₃ → ℝ}, u =ᵐ[volume] u' → v =ᵐ[volume] v' →
      (fun p : E₃ × E₃ => u p.1 * v p.2 / ‖p.1 - p.2‖) =ᵐ[volume]
        fun p => u' p.1 * v' p.2 / ‖p.1 - p.2‖ := by
    intro u u' v v' hu hv
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E₃))
      (ν := (volume : Measure E₃))).ae_eq_comp hu
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E₃))
      (ν := (volume : Measure E₃))).ae_eq_comp hv
    rw [← Measure.volume_eq_prod] at h1 h2
    filter_upwards [h1, h2] with p a b
    simp only [Function.comp_apply] at a b
    rw [a, b]
  have h := integrable_and_le_of_measurable mf mg nf' ng' (hf.congr ef) (hg.congr eg)
    (ff.congr (pr ef ef)) (gg.congr (pr eg eg))
  rw [integral_congr_ae (pr ef eg), integral_congr_ae (pr ef ef), integral_congr_ae (pr eg eg)]
  exact ⟨h.1.congr (pr ef eg).symm, h.2⟩

/-- **The Coulomb kernel is positive**: `0 ≤ ∬ f(x) f(y)/|x - y|`. -/
theorem integral_mul_div_dist_nonneg {f : E₃ → ℝ} (hf : Integrable f)
    (ff : Integrable fun p : E₃ × E₃ => f p.1 * f p.2 / ‖p.1 - p.2‖) :
    0 ≤ ∫ p : E₃ × E₃, f p.1 * f p.2 / ‖p.1 - p.2‖ := by
  set u : E₃ → ℝ := fun x => max (f x) 0 with hu
  set v : E₃ → ℝ := fun x => max (-f x) 0 with hv
  have iu : Integrable u := hf.pos_part
  have iv : Integrable v := hf.neg_part
  have dom : ∀ a b : E₃ → ℝ, Integrable a → Integrable b → (∀ x, ‖a x‖ ≤ ‖f x‖) →
      (∀ x, ‖b x‖ ≤ ‖f x‖) →
      Integrable fun p : E₃ × E₃ => a p.1 * b p.2 / ‖p.1 - p.2‖ := by
    intro a b ia ib ha hb
    have m : Integrable fun p : E₃ × E₃ => a p.1 * b p.2 := ia.mul_prod ib
    refine ff.norm.mono' (m.1.div₀ (by fun_prop)) (ae_of_all _ fun p => ?_)
    rw [norm_div, norm_div, norm_mul, norm_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (ha _) (hb _) (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have bu : ∀ x, ‖u x‖ ≤ ‖f x‖ := fun x => by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have bv : ∀ x, ‖v x‖ ≤ ‖f x‖ := fun x => by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have uu := dom u u iu iu bu bu
  have vv := dom v v iv iv bv bv
  have uv := dom u v iu iv bu bv
  have vu := dom v u iv iu bv bu
  have le := (integrable_mul_div_dist_of_nonneg (fun x => le_max_right _ _)
    (fun x => le_max_right _ _) iu iv uu vv).2
  have swap : ∫ p : E₃ × E₃, v p.1 * u p.2 / ‖p.1 - p.2‖
      = ∫ p : E₃ × E₃, u p.1 * v p.2 / ‖p.1 - p.2‖ := by
    rw [Measure.volume_eq_prod, ← integral_prod_swap]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [Prod.fst_swap, Prod.snd_swap, norm_sub_rev p.2 p.1, mul_comm]
  have e : (fun p : E₃ × E₃ => f p.1 * f p.2 / ‖p.1 - p.2‖)
      = fun p => u p.1 * u p.2 / ‖p.1 - p.2‖ - u p.1 * v p.2 / ‖p.1 - p.2‖
        - v p.1 * u p.2 / ‖p.1 - p.2‖ + v p.1 * v p.2 / ‖p.1 - p.2‖ := by
    funext p
    have d : ∀ x, f x = u x - v x := fun x => (max_zero_sub_eq_self (f x)).symm
    rw [d p.1, d p.2]
    ring
  have s1 := uu.sub uv
  have s2 := s1.sub vu
  have a := integral_add s2 vv
  have b := integral_sub s1 vu
  have c := integral_sub uu uv
  simp only [Pi.sub_apply] at a b c
  rw [e, a, b, c, swap]
  linarith

end PhysicsMath.Mathematics
