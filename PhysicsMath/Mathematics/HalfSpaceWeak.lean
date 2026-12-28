module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Weak divergence equations for piecewise smooth fields

Integration by parts on a half-space of `Fin (d + 1) → ℝ`, and the meaning of a divergence equation
in the sense of distributions for a field that is `C¹` on each side of a hyperplane. Pure analysis;
no physical assumption is used.

The hyperplane is `x k = 0`; its points are `k.insertNth 0 y` with `y : Fin d → ℝ`, and the measure
on it is the volume in `y`.

## Main results
- `setIntegral_halfSpace_partialDeriv`: the integral of `∂_i g` over `x k ≤ 0` is the integral of
  `g` over the hyperplane if `i = k`, and zero otherwise
- `weakDivergence_iff`: `∇ · Φ = τ δ(x k)` in the weak sense if and only if `∇ · Φ = 0` on both
  sides and the normal component `Φ^k` jumps by `τ`
- `weakDivergence_family_iff`: the same for several equations tested with vector fields
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {k i : Fin (d + 1)}

theorem insertNth_eq_add_smul_single (k : Fin (d + 1)) (z : ℝ) (y : Fin d → ℝ) :
    (k.insertNth z y : Fin (d + 1) → ℝ) = k.insertNth 0 y + z • Pi.single k 1 := by
  funext j
  induction j using k.succAboveCases with
  | x => simp
  | p j => simp [Fin.succAbove_ne]

theorem continuous_insertNth_zero (k : Fin (d + 1)) :
    Continuous fun y : Fin d → ℝ => (k.insertNth 0 y : Fin (d + 1) → ℝ) :=
  continuous_const.finInsertNth k continuous_id

theorem isClosedEmbedding_insertNth_zero (k : Fin (d + 1)) :
    Topology.IsClosedEmbedding fun y : Fin d → ℝ => (k.insertNth 0 y : Fin (d + 1) → ℝ) := by
  have h : Function.LeftInverse (fun x : Fin (d + 1) → ℝ => k.removeNth x)
      fun y : Fin d → ℝ => (k.insertNth 0 y : Fin (d + 1) → ℝ) := fun y => by
    simp only [Fin.removeNth_insertNth]
  exact h.isClosedEmbedding (continuous_pi fun j => continuous_apply _)
    (continuous_insertNth_zero k)

theorem continuous_insertNth_comp {X : Type*} [TopologicalSpace X] (k : Fin (d + 1)) {z : X → ℝ}
    {y : X → Fin d → ℝ} (hz : Continuous z) (hy : Continuous y) :
    Continuous fun a => (k.insertNth (z a) (y a) : Fin (d + 1) → ℝ) := by
  have h : (fun a => (k.insertNth (z a) (y a) : Fin (d + 1) → ℝ))
      = fun a => k.insertNth (0 : ℝ) (y a) + z a • Pi.single k 1 :=
    funext fun a => insertNth_eq_add_smul_single k (z a) (y a)
  rw [h]
  exact ((continuous_insertNth_zero k).comp hy).add (hz.smul continuous_const)

/-- The restriction of a compactly supported function to the hyperplane has compact support. -/
theorem hasCompactSupport_comp_insertNth {W : Type*} [Zero W] {g : (Fin (d + 1) → ℝ) → W}
    (hg : HasCompactSupport g) (k : Fin (d + 1)) :
    HasCompactSupport fun y : Fin d → ℝ => g (k.insertNth 0 y) :=
  hg.comp_isClosedEmbedding (isClosedEmbedding_insertNth_zero k)

omit [CompleteSpace V] in
/-- The integral of a partial derivative of a compactly supported `C¹` function is zero. -/
theorem integral_partialDeriv_eq_zero_of_hasCompactSupport {n : ℕ} {g : (Fin n → ℝ) → V}
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (i : Fin n) :
    ∫ x, partialDeriv i g x = 0 := by
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (𝕜 := ℝ) (μ := volume)
    (f := fun _ : Fin n → ℝ => (1 : ℝ)) (g := g) (v := Pi.single i 1)
    (by simp)
    (by
      simp only [one_smul]
      exact (continuous_partialDerivV hg i).integrable_of_hasCompactSupport
        (hgs.fderiv_apply ℝ _))
    (by
      simp only [one_smul]
      exact hg.continuous.integrable_of_hasCompactSupport hgs)
    (fun x _ => differentiableAt_const _) (fun x _ => hg.differentiable one_ne_zero x)
  simpa [partialDeriv] using h
where
  continuous_partialDerivV {n : ℕ} {g : (Fin n → ℝ) → V} (hg : ContDiff ℝ 1 g) (i : Fin n) :
      Continuous (partialDeriv i g) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

omit [CompleteSpace V] in
theorem setIntegral_halfSpace_eq_prod (k : Fin (d + 1)) (f : (Fin (d + 1) → ℝ) → V) :
    ∫ x in {x : Fin (d + 1) → ℝ | x k ≤ 0}, f x
      = ∫ q in Iic (0 : ℝ) ×ˢ (univ : Set (Fin d → ℝ)), f (k.insertNth q.1 q.2) := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) k).symm
  rw [← h.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
  congr 1
  congr 1
  ext q
  simp [Fin.insertNthEquiv]

/-- **Integration over a half-space**: only the normal derivative leaves a boundary term. -/
theorem setIntegral_halfSpace_partialDeriv {g : (Fin (d + 1) → ℝ) → V} (hg : ContDiff ℝ 1 g)
    (hgs : HasCompactSupport g) (k i : Fin (d + 1)) :
    ∫ x in {x : Fin (d + 1) → ℝ | x k ≤ 0}, partialDeriv i g x
      = if i = k then ∫ y : Fin d → ℝ, g (k.insertNth 0 y) else 0 := by
  have hc : Continuous (partialDeriv i g) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : HasCompactSupport (partialDeriv i g) := hgs.fderiv_apply ℝ _
  have hint : Integrable (fun q : ℝ × (Fin d → ℝ) => partialDeriv i g (k.insertNth q.1 q.2)) := by
    have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) k).symm
    exact (h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2
      (hc.integrable_of_hasCompactSupport hcs)
  have hres : (volume : Measure (ℝ × (Fin d → ℝ))).restrict (Iic (0 : ℝ) ×ˢ univ)
      = (volume.restrict (Iic (0 : ℝ))).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hint' : Integrable (fun q : ℝ × (Fin d → ℝ) => partialDeriv i g (k.insertNth q.1 q.2))
      ((volume.restrict (Iic (0 : ℝ))).prod volume) := by
    rw [← hres]
    exact hint.restrict
  rw [setIntegral_halfSpace_eq_prod, hres]
  split_ifs with hik
  · subst hik
    rw [integral_prod_symm _ hint']
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have he : (fun s : ℝ => (i.insertNth s y : Fin (d + 1) → ℝ))
        = fun s => i.insertNth (0 : ℝ) y + s • Pi.single i 1 :=
      funext fun s => insertNth_eq_add_smul_single i s y
    have hline : ∀ z : ℝ, HasDerivAt (fun s : ℝ => g (i.insertNth s y))
        (partialDeriv i g (i.insertNth z y)) z := by
      intro z
      have h1 : HasDerivAt (fun s : ℝ => (i.insertNth s y : Fin (d + 1) → ℝ))
          (Pi.single i 1) z := by
        rw [he]
        simpa using ((hasDerivAt_id z).smul_const (Pi.single i 1 : Fin (d + 1) → ℝ)).const_add
          (i.insertNth (0 : ℝ) y)
      exact ((hg.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt z h1
    have hd : deriv (fun s : ℝ => g (i.insertNth s y))
        = fun z => partialDeriv i g (i.insertNth z y) := funext fun z => (hline z).deriv
    have hsm : ContDiff ℝ 1 fun s : ℝ => g (i.insertNth s y) := by
      refine hg.comp ?_
      rw [he]
      exact (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hsup : HasCompactSupport fun s : ℝ => g (i.insertNth s y) := by
      have hce : Topology.IsClosedEmbedding
          fun s : ℝ => (i.insertNth s y : Fin (d + 1) → ℝ) := by
        have h : Function.LeftInverse (fun x : Fin (d + 1) → ℝ => x i)
            fun s : ℝ => (i.insertNth s y : Fin (d + 1) → ℝ) := fun s => by simp
        exact h.isClosedEmbedding (continuous_apply _)
          (continuous_insertNth_comp i continuous_id continuous_const)
      exact hgs.comp_isClosedEmbedding hce
    have := hsup.integral_Iic_deriv_eq hsm 0
    rw [hd] at this
    exact this
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
    rw [integral_prod _ hint']
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    have he : Topology.IsClosedEmbedding
        fun y : Fin d → ℝ => (k.insertNth z y : Fin (d + 1) → ℝ) := by
      have h : Function.LeftInverse (fun x : Fin (d + 1) → ℝ => k.removeNth x)
          fun y : Fin d → ℝ => (k.insertNth z y : Fin (d + 1) → ℝ) := fun y => by
        simp only [Fin.removeNth_insertNth]
      exact h.isClosedEmbedding (continuous_pi fun j => continuous_apply _)
        (continuous_insertNth_comp k continuous_const continuous_id)
    have hA' : ∀ y : Fin d → ℝ, HasFDerivAt
        (fun y : Fin d → ℝ => (k.insertNth z y : Fin (d + 1) → ℝ))
        (ContinuousLinearMap.pi (k.insertNth (α := fun _ => (Fin d → ℝ) →L[ℝ] ℝ) 0
          fun m => ContinuousLinearMap.proj m)) y := by
      intro y
      rw [hasFDerivAt_pi']
      intro m
      induction m using k.succAboveCases with
      | x => simpa using hasFDerivAt_const (𝕜 := ℝ) z y
      | p m =>
        simp only [ContinuousLinearMap.proj_pi, Fin.insertNth_apply_succAbove]
        exact hasFDerivAt_apply m y
    have hsm : ContDiff ℝ 1 fun y : Fin d → ℝ => g (k.insertNth z y) := by
      refine hg.comp (contDiff_pi.2 fun m => ?_)
      induction m using k.succAboveCases with
      | x => simpa using contDiff_const
      | p m => simpa using contDiff_pi.1 contDiff_id m
    have hval : ∀ y : Fin d → ℝ, partialDeriv (k.succAbove j) g (k.insertNth z y)
        = partialDeriv j (fun y => g (k.insertNth z y)) y := by
      intro y
      have hc' : HasFDerivAt (fun y : Fin d → ℝ => g (k.insertNth z y)) _ y :=
        ((hg.differentiable one_ne_zero) _).hasFDerivAt.comp y (hA' y)
      unfold partialDeriv
      rw [hc'.fderiv, ContinuousLinearMap.comp_apply]
      congr 1
      funext m
      induction m using k.succAboveCases with
      | x => simp
      | p m => simp [Pi.single_apply]
    simp only [hval, Pi.zero_apply]
    exact integral_partialDeriv_eq_zero_of_hasCompactSupport hsm
      (hgs.comp_isClosedEmbedding he) j

/-! ### Divergence equations -/

/-- The divergence `∑ ∂_μ Φ^μ`. -/
noncomputable def fluxDivergence (Φ : (Fin (d + 1) → ℝ) → Fin (d + 1) → V)
    (x : Fin (d + 1) → ℝ) : V :=
  ∑ μ, partialDeriv μ (fun y => Φ y μ) x

/-- The field that is `F₁` for `x k ≤ 0` and `F₂` for `x k > 0`. -/
noncomputable def piecewiseField {W : Type*} (k : Fin (d + 1))
    (F₁ F₂ : (Fin (d + 1) → ℝ) → W) : (Fin (d + 1) → ℝ) → W :=
  fun x => if x k ≤ 0 then F₁ x else F₂ x

variable {Φ₁ Φ₂ : (Fin (d + 1) → ℝ) → Fin (d + 1) → V} {ψ : (Fin (d + 1) → ℝ) → ℝ}

omit [CompleteSpace V] in
theorem continuous_fluxDivergence (hΦ : ContDiff ℝ 1 Φ₁) : Continuous (fluxDivergence Φ₁) :=
  continuous_finsetSum _ fun μ _ =>
    ((contDiff_pi.1 hΦ μ).continuous_fderiv one_ne_zero).clm_apply continuous_const

omit [CompleteSpace V] in
theorem integrable_partialDeriv_smul (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ)
    {f : (Fin (d + 1) → ℝ) → V} (hf : Continuous f) (μ : Fin (d + 1)) :
    Integrable fun x => partialDeriv μ ψ x • f x :=
  ((continuous_partialDeriv (hψ.of_le (by exact_mod_cast le_top))).smul
    hf).integrable_of_hasCompactSupport (hasCompactSupport_partialDeriv hψs).smul_right

/-- Integration by parts on the half-space `x k ≤ 0` for the pairing with a flux. -/
theorem setIntegral_halfSpace_sum_partialDeriv_smul (hΦ : ContDiff ℝ 1 Φ₁)
    (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ) (k : Fin (d + 1)) :
    ∫ x in {x : Fin (d + 1) → ℝ | x k ≤ 0}, ∑ μ, partialDeriv μ ψ x • Φ₁ x μ
      = (∫ y : Fin d → ℝ, ψ (k.insertNth 0 y) • Φ₁ (k.insertNth 0 y) k)
        - ∫ x in {x : Fin (d + 1) → ℝ | x k ≤ 0}, ψ x • fluxDivergence Φ₁ x := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hΦμ : ∀ μ, ContDiff ℝ 1 fun y => Φ₁ y μ := fun μ => contDiff_pi.1 hΦ μ
  have hg : ∀ μ, ContDiff ℝ 1 fun y => ψ y • Φ₁ y μ := fun μ => hψ1.smul (hΦμ μ)
  have hprod : ∀ μ x, partialDeriv μ (fun y => ψ y • Φ₁ y μ) x
      = partialDeriv μ ψ x • Φ₁ x μ + ψ x • partialDeriv μ (fun y => Φ₁ y μ) x := by
    intro μ x
    simp only [partialDeriv]
    rw [fderiv_fun_smul (hψ1.differentiable one_ne_zero x)
      ((hΦμ μ).differentiable one_ne_zero x)]
    simp [add_comm]
  have hI1 : ∀ μ, Integrable fun x => partialDeriv μ ψ x • Φ₁ x μ := fun μ =>
    integrable_partialDeriv_smul hψ hψs (hΦμ μ).continuous μ
  have hI2 : ∀ μ, Integrable fun x => ψ x • partialDeriv μ (fun y => Φ₁ y μ) x := fun μ =>
    (hψ.continuous.smul (((hΦμ μ).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hψs.smul_right
  have h1 : ∀ μ, (∫ x in {x : Fin (d + 1) → ℝ | x k ≤ 0}, partialDeriv μ ψ x • Φ₁ x μ)
      + (∫ x in {x : Fin (d + 1) → ℝ | x k ≤ 0}, ψ x • partialDeriv μ (fun y => Φ₁ y μ) x)
      = if μ = k then ∫ y : Fin d → ℝ, ψ (k.insertNth 0 y) • Φ₁ (k.insertNth 0 y) μ else 0 := by
    intro μ
    rw [← integral_add (hI1 μ).integrableOn (hI2 μ).integrableOn]
    simp only [← hprod]
    exact setIntegral_halfSpace_partialDeriv (hg μ) hψs.smul_right k μ
  have h2 := Finset.sum_congr rfl fun μ (_ : μ ∈ Finset.univ) => h1 μ
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k,
    ← integral_finsetSum _ fun μ _ => (hI1 μ).integrableOn,
    ← integral_finsetSum _ fun μ _ => (hI2 μ).integrableOn] at h2
  simp only [Finset.mem_univ, ite_true, ← Finset.smul_sum] at h2
  unfold fluxDivergence
  rw [← h2, add_sub_cancel_right]

omit [CompleteSpace V] in
/-- Integration by parts over all of space for the pairing with a flux. -/
theorem integral_sum_partialDeriv_smul (hΦ : ContDiff ℝ 1 Φ₁) (hψ : ContDiff ℝ ∞ ψ)
    (hψs : HasCompactSupport ψ) :
    ∫ x, ∑ μ, partialDeriv μ ψ x • Φ₁ x μ = -∫ x, ψ x • fluxDivergence Φ₁ x := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hΦμ : ∀ μ, ContDiff ℝ 1 fun y => Φ₁ y μ := fun μ => contDiff_pi.1 hΦ μ
  have hI1 : ∀ μ, Integrable fun x => partialDeriv μ ψ x • Φ₁ x μ := fun μ =>
    integrable_partialDeriv_smul hψ hψs (hΦμ μ).continuous μ
  have hI2 : ∀ μ, Integrable fun x => ψ x • partialDeriv μ (fun y => Φ₁ y μ) x := fun μ =>
    (hψ.continuous.smul (((hΦμ μ).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hψs.smul_right
  have h1 : ∀ μ, ∫ x, partialDeriv μ ψ x • Φ₁ x μ
      = -∫ x, ψ x • partialDeriv μ (fun y => Φ₁ y μ) x := by
    intro μ
    rw [eq_neg_iff_add_eq_zero, ← integral_add (hI1 μ) (hI2 μ)]
    have hprod : ∀ x, partialDeriv μ (fun y => ψ y • Φ₁ y μ) x
        = partialDeriv μ ψ x • Φ₁ x μ + ψ x • partialDeriv μ (fun y => Φ₁ y μ) x := by
      intro x
      simp only [partialDeriv]
      rw [fderiv_fun_smul (hψ1.differentiable one_ne_zero x)
        ((hΦμ μ).differentiable one_ne_zero x)]
      simp [add_comm]
    simp only [← hprod]
    exact integral_partialDeriv_eq_zero_of_hasCompactSupport (hψ1.smul (hΦμ μ))
      hψs.smul_right μ
  unfold fluxDivergence
  simp only [Finset.smul_sum]
  rw [integral_finsetSum _ fun μ _ => hI1 μ, integral_finsetSum _ fun μ _ => hI2 μ,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun μ _ => h1 μ

omit [CompleteSpace V] in
theorem integral_piecewiseField {f₁ f₂ : (Fin (d + 1) → ℝ) → V} (h₁ : Integrable f₁)
    (h₂ : Integrable f₂) (k : Fin (d + 1)) :
    ∫ x, piecewiseField k f₁ f₂ x
      = (∫ x in {x : Fin (d + 1) → ℝ | x k ≤ 0}, f₁ x)
        + ∫ x in {x : Fin (d + 1) → ℝ | x k ≤ 0}ᶜ, f₂ x := by
  have hs : MeasurableSet {x : Fin (d + 1) → ℝ | x k ≤ 0} :=
    measurableSet_le (measurable_pi_apply k) measurable_const
  classical
  have h : piecewiseField k f₁ f₂ = {x : Fin (d + 1) → ℝ | x k ≤ 0}.piecewise f₁ f₂ := by
    funext x
    simp only [piecewiseField, Set.piecewise, mem_ofPred_eq]
  rw [h, integral_piecewise hs h₁.integrableOn h₂.integrableOn]

/-- The pairing of a piecewise `C¹` flux with a test function: the divergences on both sides and
the jump of the normal component. -/
theorem neg_integral_piecewise_flux (h₁ : ContDiff ℝ 1 Φ₁) (h₂ : ContDiff ℝ 1 Φ₂)
    (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ) (k : Fin (d + 1)) :
    -∫ x, ∑ μ, partialDeriv μ ψ x • piecewiseField k Φ₁ Φ₂ x μ
      = (∫ x in {x : Fin (d + 1) → ℝ | x k ≤ 0}, ψ x • fluxDivergence Φ₁ x)
        + (∫ x in {x : Fin (d + 1) → ℝ | x k ≤ 0}ᶜ, ψ x • fluxDivergence Φ₂ x)
        + ∫ y : Fin d → ℝ, ψ (k.insertNth 0 y)
          • (Φ₂ (k.insertNth 0 y) k - Φ₁ (k.insertNth 0 y) k) := by
  have hs : MeasurableSet {x : Fin (d + 1) → ℝ | x k ≤ 0} :=
    measurableSet_le (measurable_pi_apply k) measurable_const
  have hI : ∀ {Φ : (Fin (d + 1) → ℝ) → Fin (d + 1) → V}, ContDiff ℝ 1 Φ →
      Integrable fun x => ∑ μ, partialDeriv μ ψ x • Φ x μ := fun hΦ =>
    integrable_finsetSum _ fun μ _ =>
      integrable_partialDeriv_smul hψ hψs (contDiff_pi.1 hΦ μ).continuous μ
  have hD : ∀ {Φ : (Fin (d + 1) → ℝ) → Fin (d + 1) → V}, ContDiff ℝ 1 Φ →
      Integrable fun x => ψ x • fluxDivergence Φ x := fun hΦ =>
    (hψ.continuous.smul (continuous_fluxDivergence hΦ)).integrable_of_hasCompactSupport
      hψs.smul_right
  have hsplit : (fun x => ∑ μ, partialDeriv μ ψ x • piecewiseField k Φ₁ Φ₂ x μ)
      = piecewiseField k (fun x => ∑ μ, partialDeriv μ ψ x • Φ₁ x μ)
          (fun x => ∑ μ, partialDeriv μ ψ x • Φ₂ x μ) := by
    funext x
    unfold piecewiseField
    split_ifs <;> rfl
  have hB : ∀ {Φ : (Fin (d + 1) → ℝ) → Fin (d + 1) → V}, ContDiff ℝ 1 Φ →
      Integrable fun y : Fin d → ℝ => ψ (k.insertNth 0 y) • Φ (k.insertNth 0 y) k := by
    intro Φ hΦ
    exact ((hψ.continuous.comp (continuous_insertNth_zero k)).smul
      ((contDiff_pi.1 hΦ k).continuous.comp
        (continuous_insertNth_zero k))).integrable_of_hasCompactSupport
      (hasCompactSupport_comp_insertNth hψs k).smul_right
  have hlow := setIntegral_halfSpace_sum_partialDeriv_smul h₁ hψ hψs k
  have hlow₂ := setIntegral_halfSpace_sum_partialDeriv_smul h₂ hψ hψs k
  have htot := integral_sum_partialDeriv_smul h₂ hψ hψs
  rw [← integral_add_compl hs (hI h₂), ← integral_add_compl hs (hD h₂), hlow₂] at htot
  have hup : ∫ x in {x : Fin (d + 1) → ℝ | x k ≤ 0}ᶜ, ∑ μ, partialDeriv μ ψ x • Φ₂ x μ
      = -(∫ y : Fin d → ℝ, ψ (k.insertNth 0 y) • Φ₂ (k.insertNth 0 y) k)
        - ∫ x in {x : Fin (d + 1) → ℝ | x k ≤ 0}ᶜ, ψ x • fluxDivergence Φ₂ x := by
    rw [← sub_eq_zero]
    rw [← sub_eq_zero] at htot
    rw [← htot]
    abel
  rw [hsplit, integral_piecewiseField (hI h₁) (hI h₂), hlow, hup]
  simp only [smul_sub]
  rw [integral_sub (hB h₂) (hB h₁)]
  abel

/-- A continuous function whose integral against all test functions supported in an open set
vanishes is zero on the closure of that set. -/
theorem eqOn_closure_zero_of_integral_smul {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) → V} (hf : Continuous f)
    (h : ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ x, ψ x • f x = 0) : EqOn f 0 (closure U) := by
  have hae : ∀ᵐ x ∂volume, x ∈ U → f x = 0 :=
    hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.locallyIntegrable.locallyIntegrableOn U) h
  have hz : EqOn f 0 U :=
    Measure.eqOn_open_of_ae_eq (μ := volume) ((ae_restrict_iff' hU.measurableSet).2 hae) hU
      hf.continuousOn continuousOn_const
  exact hz.closure hf continuous_const

/-- **Jump conditions**: for a flux that is `C¹` on both sides of the hyperplane `x k = 0`, the
equation `∇ · Φ = τ δ(x k)` holds in the sense of distributions if and only if `∇ · Φ = 0` on both
closed half-spaces and the normal component jumps by `τ`. -/
theorem weakDivergence_iff (h₁ : ContDiff ℝ 1 Φ₁) (h₂ : ContDiff ℝ 1 Φ₂)
    {τ : (Fin d → ℝ) → V} (hτ : Continuous τ) (k : Fin (d + 1)) :
    (∀ ψ : (Fin (d + 1) → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        -∫ x, ∑ μ, partialDeriv μ ψ x • piecewiseField k Φ₁ Φ₂ x μ
          = ∫ y : Fin d → ℝ, ψ (k.insertNth 0 y) • τ y) ↔
      (∀ x : Fin (d + 1) → ℝ, x k ≤ 0 → fluxDivergence Φ₁ x = 0)
        ∧ (∀ x : Fin (d + 1) → ℝ, 0 ≤ x k → fluxDivergence Φ₂ x = 0)
        ∧ ∀ y : Fin d → ℝ, Φ₂ (k.insertNth 0 y) k - Φ₁ (k.insertNth 0 y) k = τ y := by
  have hs : MeasurableSet {x : Fin (d + 1) → ℝ | x k ≤ 0} :=
    measurableSet_le (measurable_pi_apply k) measurable_const
  have hzero : ∀ {f : (Fin (d + 1) → ℝ) → V} {ψ : (Fin (d + 1) → ℝ) → ℝ},
      (∀ x : Fin (d + 1) → ℝ, x k ≤ 0 → f x = 0) →
      ∫ x in {x : Fin (d + 1) → ℝ | x k ≤ 0}, ψ x • f x = 0 := fun hf =>
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hf x hx, smul_zero]
  have hzero' : ∀ {f : (Fin (d + 1) → ℝ) → V} {ψ : (Fin (d + 1) → ℝ) → ℝ},
      (∀ x : Fin (d + 1) → ℝ, 0 ≤ x k → f x = 0) →
      ∫ x in {x : Fin (d + 1) → ℝ | x k ≤ 0}ᶜ, ψ x • f x = 0 := fun hf =>
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      rw [hf x (not_le.1 hx).le, smul_zero]
  have hcont : ∀ {Φ : (Fin (d + 1) → ℝ) → Fin (d + 1) → V}, ContDiff ℝ 1 Φ →
      Continuous fun y : Fin d → ℝ => Φ (k.insertNth 0 y) k := fun hΦ =>
    (contDiff_pi.1 hΦ k).continuous.comp (continuous_insertNth_zero k)
  constructor
  · intro h
    have key : ∀ ψ : (Fin (d + 1) → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        (∫ x in {x : Fin (d + 1) → ℝ | x k ≤ 0}, ψ x • fluxDivergence Φ₁ x)
          + (∫ x in {x : Fin (d + 1) → ℝ | x k ≤ 0}ᶜ, ψ x • fluxDivergence Φ₂ x)
          + (∫ y : Fin d → ℝ, ψ (k.insertNth 0 y)
            • (Φ₂ (k.insertNth 0 y) k - Φ₁ (k.insertNth 0 y) k))
          = ∫ y : Fin d → ℝ, ψ (k.insertNth 0 y) • τ y := fun ψ hψ hψs => by
      rw [← neg_integral_piecewise_flux h₁ h₂ hψ hψs k]
      exact h ψ hψ hψs
    have hbdry : ∀ {ψ : (Fin (d + 1) → ℝ) → ℝ}, (∀ y : Fin d → ℝ, ψ (k.insertNth 0 y) = 0) →
        ∀ g : (Fin d → ℝ) → V, ∫ y : Fin d → ℝ, ψ (k.insertNth 0 y) • g y = 0 :=
      fun h g => by simp [h]
    have hdiv₁ : ∀ x : Fin (d + 1) → ℝ, x k ≤ 0 → fluxDivergence Φ₁ x = 0 := by
      have hU : IsOpen {x : Fin (d + 1) → ℝ | x k < 0} :=
        isOpen_lt (continuous_apply k) continuous_const
      have hz := eqOn_closure_zero_of_integral_smul hU (continuous_fluxDivergence h₁)
        fun ψ hψ hψs hsub => by
          have hout : ∀ x : Fin (d + 1) → ℝ, 0 ≤ x k → ψ x = 0 := fun x hx =>
            image_eq_zero_of_notMem_tsupport fun hmem => not_lt.2 hx (hsub hmem)
          have h0 := key ψ hψ hψs
          rw [hbdry (fun y => hout _ (by simp)), hbdry (fun y => hout _ (by simp)),
            add_zero] at h0
          have hup : ∫ x in {x : Fin (d + 1) → ℝ | x k ≤ 0}ᶜ, ψ x • fluxDivergence Φ₂ x = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
              rw [hout x (not_le.1 hx).le, zero_smul]
          rw [hup, add_zero] at h0
          rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            rw [hout x (not_le.1 hx).le, zero_smul]] at h0
      intro x hx
      refine hz ?_
      have hcl : closure {x : Fin (d + 1) → ℝ | x k < 0} = {x | x k ≤ 0} := by
        have h := (isOpenMap_eval (X := fun _ : Fin (d + 1) => ℝ) k).preimage_closure_eq_closure_preimage
          (continuous_apply k) (Iio (0 : ℝ))
        rw [closure_Iio] at h
        exact h.symm
      rw [hcl]
      exact hx
    have hdiv₂ : ∀ x : Fin (d + 1) → ℝ, 0 ≤ x k → fluxDivergence Φ₂ x = 0 := by
      have hU : IsOpen {x : Fin (d + 1) → ℝ | 0 < x k} :=
        isOpen_lt continuous_const (continuous_apply k)
      have hz := eqOn_closure_zero_of_integral_smul hU (continuous_fluxDivergence h₂)
        fun ψ hψ hψs hsub => by
          have hout : ∀ x : Fin (d + 1) → ℝ, x k ≤ 0 → ψ x = 0 := fun x hx =>
            image_eq_zero_of_notMem_tsupport fun hmem => not_lt.2 hx (hsub hmem)
          have h0 := key ψ hψ hψs
          rw [hbdry (fun y => hout _ (by simp)), hbdry (fun y => hout _ (by simp)),
            add_zero] at h0
          have hlow : ∫ x in {x : Fin (d + 1) → ℝ | x k ≤ 0}, ψ x • fluxDivergence Φ₁ x = 0 :=
            setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
              rw [hout x hx, zero_smul]
          rw [hlow, zero_add] at h0
          rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            rw [hout x (not_not.1 hx), zero_smul]] at h0
      intro x hx
      refine hz ?_
      have hcl : closure {x : Fin (d + 1) → ℝ | 0 < x k} = {x | 0 ≤ x k} := by
        have h := (isOpenMap_eval (X := fun _ : Fin (d + 1) => ℝ) k).preimage_closure_eq_closure_preimage
          (continuous_apply k) (Ioi (0 : ℝ))
        rw [closure_Ioi] at h
        exact h.symm
      rw [hcl]
      exact hx
    refine ⟨hdiv₁, hdiv₂, fun y => ?_⟩
    set J : (Fin d → ℝ) → V := fun y =>
      Φ₂ (k.insertNth 0 y) k - Φ₁ (k.insertNth 0 y) k - τ y with hJ
    have hJc : Continuous J := ((hcont h₂).sub (hcont h₁)).sub hτ
    have hJ0 : EqOn J 0 (closure univ) := by
      refine eqOn_closure_zero_of_integral_smul isOpen_univ hJc fun φ hφ hφs _ => ?_
      let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
      set ψ : (Fin (d + 1) → ℝ) → ℝ := fun x => φ (k.removeNth x) * χ (x k) with hψdef
      have hψ : ContDiff ℝ ∞ ψ :=
        (hφ.comp (contDiff_pi.2 fun j => contDiff_pi.1 contDiff_id (k.succAbove j))).mul
          (χ.contDiff.comp (contDiff_pi.1 contDiff_id k))
      have hψs : HasCompactSupport ψ := by
        have hK : IsCompact ((fun q : ℝ × (Fin d → ℝ) => (k.insertNth q.1 q.2 : Fin (d + 1) → ℝ))
            '' (tsupport χ ×ˢ tsupport φ)) :=
          (χ.hasCompactSupport.prod hφs).image
            (continuous_insertNth_comp k continuous_fst continuous_snd)
        refine HasCompactSupport.of_support_subset_isCompact hK fun x hx => ?_
        have hx' := mul_ne_zero_iff.1 hx
        refine ⟨(x k, k.removeNth x), ⟨subset_tsupport _ hx'.2, subset_tsupport _ hx'.1⟩, ?_⟩
        exact Fin.insertNth_self_removeNth k x
      have hψ0 : ∀ y : Fin d → ℝ, ψ (k.insertNth 0 y) = φ y := by
        intro y
        have hχ : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ])
        simp only [hψdef, Fin.removeNth_insertNth, Fin.insertNth_apply_same, hχ, mul_one]
      have h0 := key ψ hψ hψs
      rw [hzero hdiv₁, hzero' hdiv₂, zero_add, zero_add] at h0
      simp only [hψ0] at h0
      have hint : ∀ {g : (Fin d → ℝ) → V}, Continuous g → Integrable fun y => φ y • g y :=
        fun hg => (hφ.continuous.smul hg).integrable_of_hasCompactSupport hφs.smul_right
      simp only [hJ, smul_sub] at h0 ⊢
      rw [integral_sub (hint (g := fun y => Φ₂ (k.insertNth 0 y) k - Φ₁ (k.insertNth 0 y) k)
        ((hcont h₂).sub (hcont h₁)) |>.congr (ae_of_all _ fun y => smul_sub _ _ _)) (hint hτ),
        h0, sub_self]
    have := hJ0 (x := y) (by simp)
    exact sub_eq_zero.1 this
  · rintro ⟨hd₁, hd₂, hj⟩ ψ hψ hψs
    rw [neg_integral_piecewise_flux h₁ h₂ hψ hψs k, hzero hd₁, hzero' hd₂, zero_add, zero_add]
    simp only [hj]

/-- Several divergence equations tested with a vector test field `φ` are the same as each of them
tested with scalar test functions. -/
theorem weakDivergence_family_iff {m : ℕ} {Φ₁ Φ₂ : Fin m → (Fin (d + 1) → ℝ) → Fin (d + 1) → V}
    (h₁ : ∀ j, ContDiff ℝ 1 (Φ₁ j)) (h₂ : ∀ j, ContDiff ℝ 1 (Φ₂ j))
    {τ : Fin m → (Fin d → ℝ) → V} (hτ : ∀ j, Continuous (τ j)) (k : Fin (d + 1)) :
    (∀ φ : (Fin (d + 1) → ℝ) → Fin m → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        -∫ x, ∑ j, ∑ μ, partialDeriv μ (fun z => φ z j) x
            • piecewiseField k (Φ₁ j) (Φ₂ j) x μ
          = ∫ y : Fin d → ℝ, ∑ j, φ (k.insertNth 0 y) j • τ j y) ↔
      ∀ j, (∀ x : Fin (d + 1) → ℝ, x k ≤ 0 → fluxDivergence (Φ₁ j) x = 0)
        ∧ (∀ x : Fin (d + 1) → ℝ, 0 ≤ x k → fluxDivergence (Φ₂ j) x = 0)
        ∧ ∀ y : Fin d → ℝ, Φ₂ j (k.insertNth 0 y) k - Φ₁ j (k.insertNth 0 y) k = τ j y := by
  have hs : MeasurableSet {x : Fin (d + 1) → ℝ | x k ≤ 0} :=
    measurableSet_le (measurable_pi_apply k) measurable_const
  simp only [← fun j => weakDivergence_iff (h₁ j) (h₂ j) (hτ j) k]
  constructor
  · intro h j ψ hψ hψs
    set φ : (Fin (d + 1) → ℝ) → Fin m → ℝ := fun x => Pi.single j (ψ x) with hφ
    have hcd : ContDiff ℝ ∞ φ := by
      refine contDiff_pi.2 fun l => ?_
      by_cases hl : l = j
      · subst hl
        simpa [hφ] using hψ
      · simpa [hφ, hl] using contDiff_const
    have hsupp : HasCompactSupport φ :=
      hψs.comp_left (g := fun a : ℝ => (Pi.single j a : Fin m → ℝ)) (Pi.single_zero j)
    have h0 := h φ hcd hsupp
    have hL : ∀ x, (∑ l, ∑ μ, partialDeriv μ (fun z => φ z l) x
          • piecewiseField k (Φ₁ l) (Φ₂ l) x μ)
        = ∑ μ, partialDeriv μ ψ x • piecewiseField k (Φ₁ j) (Φ₂ j) x μ := by
      intro x
      rw [Finset.sum_eq_single j]
      · simp [hφ]
      · intro l _ hl
        refine Finset.sum_eq_zero fun μ _ => ?_
        simp [hφ, hl]
      · simp
    have hR : ∀ y : Fin d → ℝ, (∑ l, φ (k.insertNth 0 y) l • τ l y)
        = ψ (k.insertNth 0 y) • τ j y := by
      intro y
      rw [Finset.sum_eq_single j]
      · simp [hφ]
      · intro l _ hl
        simp [hφ, hl]
      · simp
    simpa only [hL, hR] using h0
  · intro h φ hφ hφs
    have hφj : ∀ j, ContDiff ℝ ∞ fun z => φ z j := contDiff_pi.1 hφ
    have hφjs : ∀ j, HasCompactSupport fun z => φ z j := fun j =>
      hφs.comp_left (g := fun a : Fin m → ℝ => a j) rfl
    have hI : ∀ j, Integrable fun x => ∑ μ, partialDeriv μ (fun z => φ z j) x
        • piecewiseField k (Φ₁ j) (Φ₂ j) x μ := by
      intro j
      refine integrable_finsetSum _ fun μ _ => ?_
      have hi : ∀ {Φ : (Fin (d + 1) → ℝ) → Fin (d + 1) → V}, ContDiff ℝ 1 Φ →
          Integrable fun x => partialDeriv μ (fun z => φ z j) x • Φ x μ := fun hΦ =>
        integrable_partialDeriv_smul (hφj j) (hφjs j) (contDiff_pi.1 hΦ μ).continuous μ
      classical
      refine (Integrable.piecewise hs.nullMeasurableSet (hi (h₁ j)).integrableOn
        (hi (h₂ j)).integrableOn).congr (ae_of_all _ fun x => ?_)
      simp only [Set.piecewise, mem_ofPred_eq, piecewiseField]
      split_ifs <;> rfl
    have hB : ∀ j, Integrable fun y : Fin d → ℝ => φ (k.insertNth 0 y) j • τ j y := fun j =>
      (((hφj j).continuous.comp (continuous_insertNth_zero k)).smul
        (hτ j)).integrable_of_hasCompactSupport
        (hasCompactSupport_comp_insertNth (hφjs j) k).smul_right
    rw [integral_finsetSum _ fun j _ => hI j, integral_finsetSum _ fun j _ => hB j,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => h j _ (hφj j) (hφjs j)

end PhysicsMath.Mathematics
