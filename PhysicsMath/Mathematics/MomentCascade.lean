module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import PhysicsMath.Mathematics.MomentDetermination

/-!
# Multiplicative cascades on `[0, 1]`

Finitely many species `σ`, each with a fraction `x ∈ [0, 1]`. A member of species `b` is lost at
the rate `ℓ b` and, in the measure `K a b` of the factor `z`, produces members of species `a` with
the fraction `z x`. The vector of moments `∫ x^m` of a solution is then
`exp (t A_m)` applied to its value at the start, with `A_m a b = ∫ z^m dK a b - ℓ b δ_ab`.
This file constructs finite measures with these moments. With finite rates the loss is made the
same for all species, and the measures are a Poisson sum of iterated branchings. For rates that
diverge, the measures are limits of those with cut off rates. Pure analysis; nothing is assumed
about nature.

## Main results
- `exists_measure_of_tendsto_moments`: limits of moments of finite measures on `[0, 1]` are moments
- `exists_cascade`: finite rates
- `exists_cascade_limit`: limits of finite rates
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Filter NormedSpace
open scoped Topology ENNReal NNReal

/-! ### Limits of measures with converging moments -/

/-- If the moments of finite measures on `[0, 1]` converge, the limits are the moments of a finite
measure on `[0, 1]`. -/
theorem exists_measure_of_tendsto_moments {q : ℕ → Measure ℝ} [∀ k, IsFiniteMeasure (q k)]
    (hq : ∀ k, ∀ᵐ x ∂q k, x ∈ Icc (0 : ℝ) 1) {M : ℕ → ℝ}
    (hM : ∀ m : ℕ, Tendsto (fun k => ∫ x, x ^ m ∂q k) atTop (𝓝 (M m))) :
    ∃ p : Measure ℝ, IsFiniteMeasure p ∧ (∀ᵐ x ∂p, x ∈ Icc (0 : ℝ) 1) ∧
      ∀ m : ℕ, ∫ x, x ^ m ∂p = M m := by
  set Q : ℕ → FiniteMeasure ℝ := fun k => ⟨q k, inferInstance⟩ with hQ
  set C : ℝ≥0 := (M 0 + 1).toNNReal with hC
  have hmem : ∀ᶠ k in atTop,
      Q k ∈ {p : FiniteMeasure ℝ | p.mass ≤ C ∧ p (Icc (0 : ℝ) 1)ᶜ = 0} := by
    have h0 : ∀ᶠ k in atTop, (q k).real univ ≤ M 0 + 1 := by
      have h := (hM 0).eventually (eventually_le_nhds (lt_add_one (M 0)))
      simpa using h
    filter_upwards [h0] with k hk
    refine ⟨le_of_eq_of_le (by simp [hQ, FiniteMeasure.mass, Measure.real])
      (Real.toNNReal_le_toNNReal hk), ?_⟩
    have h3 : q k (Icc (0 : ℝ) 1)ᶜ = 0 := mem_ae_iff.1 (hq k)
    exact congrArg ENNReal.toNNReal h3
  set F : Ultrafilter ℕ := Ultrafilter.of atTop with hF
  have hFle : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨p, hp, hlim⟩ := (isCompact_setOfPred_finiteMeasure_le_of_isCompact C
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).ultrafilter_le_nhds' (F.map Q) (hFle hmem)
  have hps : ∀ᵐ x ∂(p : Measure ℝ), x ∈ Icc (0 : ℝ) 1 := by
    refine mem_ae_iff.2 ?_
    have h := hp.2
    rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact_mod_cast h
  refine ⟨p, inferInstance, hps, fun m => ?_⟩
  have htend : Tendsto Q F (𝓝 p) := by
    rwa [Ultrafilter.coe_map] at hlim
  -- the monomial, made bounded
  set g : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (max 0 (min x 1)) ^ m) (by fun_prop) 1 (fun _ => by
      rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_one₀ (abs_nonneg _) ?_
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_right _ _)) with hg
  have hge : ∀ r : Measure ℝ, (∀ᵐ x ∂r, x ∈ Icc (0 : ℝ) 1) → ∫ x, g x ∂r = ∫ x, x ^ m ∂r := by
    intro r hr
    refine integral_congr_ae ?_
    filter_upwards [hr] with x hx
    change (max 0 (min x 1)) ^ m = x ^ m
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have h1 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 htend) g
  have h2 : Tendsto (fun k => ∫ x, g x ∂(Q k : Measure ℝ)) F (𝓝 (M m)) := by
    have e : ∀ k, ∫ x, g x ∂(Q k : Measure ℝ) = ∫ x, x ^ m ∂q k := fun k => hge _ (hq k)
    simp only [e]
    exact (hM m).mono_left hFle
  rw [← hge _ hps]
  exact tendsto_nhds_unique h1 h2

/-! ### The operators of the moments -/

variable {σ : Type*} [Fintype σ]

/-- The exponential series needs rational scalars. -/
private noncomputable local instance : NormedAlgebra ℚ ((σ → ℝ) →L[ℝ] (σ → ℝ)) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

/-- The operator `v ↦ (∑_b M a b v_b)_a` of a matrix. -/
noncomputable def matrixOp (M : σ → σ → ℝ) : (σ → ℝ) →L[ℝ] (σ → ℝ) :=
  ContinuousLinearMap.pi fun a => ∑ b, M a b • ContinuousLinearMap.proj b

theorem matrixOp_apply (M : σ → σ → ℝ) (v : σ → ℝ) (a : σ) :
    matrixOp M v a = ∑ b, M a b * v b := by
  simp [matrixOp]

/-- The operator depends continuously on the matrix. -/
theorem tendsto_matrixOp {ι : Type*} {l : Filter ι} {M : ι → σ → σ → ℝ} {N : σ → σ → ℝ}
    (h : ∀ a b, Tendsto (fun i => M i a b) l (𝓝 (N a b))) :
    Tendsto (fun i => matrixOp (M i)) l (𝓝 (matrixOp N)) := by
  have hc : Continuous (matrixOp (σ := σ)) := by
    refine continuous_clm_apply.2 fun v => continuous_pi fun a => ?_
    simp only [matrixOp_apply]
    fun_prop
  exact (hc.tendsto N).comp (tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 (h a))

/-! ### Finite rates -/

/-- The measure of the product of two independent fractions. -/
private noncomputable def product (κ ρ : Measure ℝ) : Measure ℝ :=
  (κ.prod ρ).map fun x => x.1 * x.2

private instance (κ ρ : Measure ℝ) [IsFiniteMeasure κ] [IsFiniteMeasure ρ] :
    IsFiniteMeasure (product κ ρ) := by
  unfold product
  infer_instance

private theorem ae_product {κ ρ : Measure ℝ} [IsFiniteMeasure κ] [IsFiniteMeasure ρ]
    (hκ : ∀ᵐ x ∂κ, x ∈ Icc (0 : ℝ) 1) (hρ : ∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂product κ ρ, x ∈ Icc (0 : ℝ) 1 := by
  unfold product
  rw [ae_map_iff (p := fun x => x ∈ Icc (0 : ℝ) 1) (by fun_prop) measurableSet_Icc]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hκ,
    Measure.quasiMeasurePreserving_snd.ae hρ] with x h1 h2
  exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)⟩

private theorem integral_pow_product (κ ρ : Measure ℝ) [IsFiniteMeasure κ] [IsFiniteMeasure ρ]
    (m : ℕ) : ∫ x, x ^ m ∂product κ ρ = (∫ x, x ^ m ∂κ) * ∫ x, x ^ m ∂ρ := by
  rw [product, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow]
  exact integral_prod_mul (fun x : ℝ => x ^ m) fun x : ℝ => x ^ m

/-- With the same loss rate `λ` for all species: the Poisson sum of the iterated branchings. -/
private theorem exists_poisson (K : σ → σ → Measure ℝ) [∀ a b, IsFiniteMeasure (K a b)]
    (hK : ∀ a b, ∀ᵐ z ∂K a b, z ∈ Icc (0 : ℝ) 1) (μ₀ : σ → Measure ℝ)
    [∀ a, IsFiniteMeasure (μ₀ a)] (h₀ : ∀ a, ∀ᵐ x ∂μ₀ a, x ∈ Icc (0 : ℝ) 1) (lam : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ q : σ → Measure ℝ, (∀ a, IsFiniteMeasure (q a)) ∧ (∀ a, ∀ᵐ x ∂q a, x ∈ Icc (0 : ℝ) 1) ∧
      ∀ m : ℕ, (fun a => ∫ x, x ^ m ∂q a)
        = Real.exp (-lam * t) • exp (t • matrixOp fun a b => ∫ z, z ^ m ∂K a b)
          (fun a => ∫ x, x ^ m ∂μ₀ a) := by
  set T : ℕ → σ → Measure ℝ :=
    fun n => (fun μ a => ∑ b, product (K a b) (μ b))^[n] μ₀ with hT
  have hTs : ∀ n a, T (n + 1) a = ∑ b, product (K a b) (T n b) := fun n a => by
    simp only [hT, Function.iterate_succ_apply']
  have hTn : ∀ n a, IsFiniteMeasure (T n a) ∧ ∀ᵐ x ∂T n a, x ∈ Icc (0 : ℝ) 1 := by
    intro n
    induction n with
    | zero => exact fun a => ⟨inferInstanceAs (IsFiniteMeasure (μ₀ a)), h₀ a⟩
    | succ n ih =>
      intro a
      have := fun b => (ih b).1
      rw [hTs]
      refine ⟨inferInstance, mem_ae_iff.2 ?_⟩
      rw [FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun b _ => mem_ae_iff.1 (ae_product (hK a b) (ih b).2)
  have hsm : ∀ (m n : ℕ), (fun a => ∫ x, x ^ m ∂T n a)
      = ((matrixOp fun a b => ∫ z, z ^ m ∂K a b) ^ n) (fun a => ∫ x, x ^ m ∂μ₀ a) := by
    intro m n
    induction n with
    | zero => simp [hT]
    | succ n ih =>
      have := fun b => (hTn n b).1
      rw [pow_succ', mul_apply_eq_comp, ← ih]
      funext a
      rw [hTs, matrixOp_apply, integral_finsetSum_measure fun b _ => ?_]
      · exact Finset.sum_congr rfl fun b _ => integral_pow_product _ _ _
      exact integrable_of_continuousOn_of_ae_mem_Icc (ae_product (hK a b) (hTn n b).2) (by fun_prop)
  set w : ℕ → ℝ := fun n => Real.exp (-lam * t) * (t ^ n / n.factorial) with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n => by
    simp only [hw]
    positivity
  set q : σ → Measure ℝ := fun a => Measure.sum fun n => ENNReal.ofReal (w n) • T n a with hq
  have hser : ∀ (m : ℕ) (a : σ), HasSum (fun n => w n * ∫ x, x ^ m ∂T n a)
      (Real.exp (-lam * t) * exp (t • matrixOp fun a b => ∫ z, z ^ m ∂K a b)
        (fun a => ∫ x, x ^ m ∂μ₀ a) a) := by
    intro m a
    set B := matrixOp fun a b => ∫ z, z ^ m ∂K a b with hB
    set v := fun a => ∫ x, x ^ m ∂μ₀ a with hv
    have h := exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)
    have h' := (h.map ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) a).comp
      (ContinuousLinearMap.apply ℝ (σ → ℝ) v))
      (ContinuousLinearMap.continuous _)).mul_left (Real.exp (-lam * t))
    refine h'.congr_fun fun n => ?_
    have e := congrFun (hsm m n) a
    simp only [hw, e, ← hB, ← hv, smul_pow, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_apply, ContinuousLinearMap.proj_apply]
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hmass : ∀ n a, (ENNReal.ofReal (w n) • T n a) univ
      = ENNReal.ofReal (w n * ∫ x, x ^ 0 ∂T n a) := fun n a => by
    have := (hTn n a).1
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one]
    rw [smul_apply, smul_eq_mul, ENNReal.ofReal_mul (hw0 n), ofReal_measureReal]
  have hfin : ∀ a, IsFiniteMeasure (q a) := by
    intro a
    refine ⟨?_⟩
    simp only [hq]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [hmass]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hw0 n) ?_) (hser 0 a).summable]
    · exact ENNReal.ofReal_lt_top
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one, measureReal_nonneg]
  have hsupp : ∀ a, ∀ᵐ x ∂q a, x ∈ Icc (0 : ℝ) 1 := fun a => by
    simp only [hq]
    rw [Measure.ae_sum_iff]
    exact fun n => Measure.ae_smul_measure (hTn n a).2 _
  refine ⟨q, hfin, hsupp, fun m => funext fun a => ?_⟩
  have := hfin a
  have hi : Integrable (fun x : ℝ => x ^ m) (q a) :=
    integrable_of_continuousOn_of_ae_mem_Icc (hsupp a) (by fun_prop)
  have h1 := hasSum_integral_measure (μ := fun n => ENNReal.ofReal (w n) • T n a)
    (f := fun x : ℝ => x ^ m) hi
  have h2 : HasSum (fun n => ∫ x, x ^ m ∂(ENNReal.ofReal (w n) • T n a))
      (Real.exp (-lam * t) * exp (t • matrixOp fun a b => ∫ z, z ^ m ∂K a b)
        (fun a => ∫ x, x ^ m ∂μ₀ a) a) := by
    refine (hser m a).congr_fun fun n => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hw0 n), smul_eq_mul]
  exact h1.unique h2

/-- **Cascades with finite rates**: for branching measures `K`, loss rates `ℓ` and initial
measures there are, at every time `t ≥ 0`, finite measures on `[0, 1]` whose moments are
`exp (t A_m)` applied to the initial ones, `A_m a b = ∫ z^m dK a b - ℓ b δ_ab`. -/
theorem exists_cascade [DecidableEq σ] (K : σ → σ → Measure ℝ) [∀ a b, IsFiniteMeasure (K a b)]
    (hK : ∀ a b, ∀ᵐ z ∂K a b, z ∈ Icc (0 : ℝ) 1) (ℓ : σ → ℝ) (μ₀ : σ → Measure ℝ)
    [∀ a, IsFiniteMeasure (μ₀ a)] (h₀ : ∀ a, ∀ᵐ x ∂μ₀ a, x ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : 0 ≤ t) :
    ∃ q : σ → Measure ℝ, (∀ a, IsFiniteMeasure (q a)) ∧ (∀ a, ∀ᵐ x ∂q a, x ∈ Icc (0 : ℝ) 1) ∧
      ∀ m : ℕ, (fun a => ∫ x, x ^ m ∂q a)
        = exp (t • matrixOp fun a b => (∫ z, z ^ m ∂K a b) - if a = b then ℓ b else 0)
          (fun a => ∫ x, x ^ m ∂μ₀ a) := by
  set lam : ℝ := ∑ b, |ℓ b| with hlam
  have hle : ∀ a, ℓ a ≤ lam := fun a => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun b => |ℓ b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a))
  -- the loss is made the same for all species by branchings that change nothing
  set K' : σ → σ → Measure ℝ := fun a b =>
    K a b + ENNReal.ofReal (if a = b then lam - ℓ a else 0) • Measure.dirac 1 with hK'
  have hfin : ∀ a b, IsFiniteMeasure (K' a b) := fun a b => by
    have := Measure.smul_finite (Measure.dirac (1 : ℝ))
      (c := ENNReal.ofReal (if a = b then lam - ℓ a else 0)) ENNReal.ofReal_ne_top
    simp only [hK']
    infer_instance
  have hsupp : ∀ a b, ∀ᵐ z ∂K' a b, z ∈ Icc (0 : ℝ) 1 := fun a b => by
    simp only [hK']
    refine ae_add_measure_iff.2 ⟨hK a b, Measure.ae_smul_measure ?_ _⟩
    rw [ae_dirac_iff (p := fun x => x ∈ Icc (0 : ℝ) 1) measurableSet_Icc]
    exact right_mem_Icc.2 zero_le_one
  obtain ⟨q, hq, hqs, hqm⟩ := exists_poisson K' hsupp μ₀ h₀ lam ht
  refine ⟨q, hq, hqs, fun m => ?_⟩
  set A := matrixOp fun a b => (∫ z, z ^ m ∂K a b) - if a = b then ℓ b else 0 with hA
  have e : (matrixOp fun a b => ∫ z, z ^ m ∂K' a b) = A + algebraMap ℝ _ lam := by
    refine ContinuousLinearMap.ext fun v => funext fun a => ?_
    have h1 : ∀ b, ∫ z, z ^ m ∂K' a b
        = ((∫ z, z ^ m ∂K a b) - if a = b then ℓ b else 0) + if a = b then lam else 0 := by
      intro b
      have h2 : 0 ≤ if a = b then lam - ℓ a else 0 := by
        split_ifs
        exacts [sub_nonneg.2 (hle a), le_rfl]
      have := Measure.smul_finite (Measure.dirac (1 : ℝ))
        (c := ENNReal.ofReal (if a = b then lam - ℓ a else 0)) ENNReal.ofReal_ne_top
      simp only [hK']
      rw [integral_add_measure (integrable_of_continuousOn_of_ae_mem_Icc (hK a b) (by fun_prop))
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_dirac, one_pow, ENNReal.toReal_ofReal h2, smul_eq_mul,
        mul_one]
      split_ifs with h
      · rw [h]
        ring
      · ring
    rw [add_apply, Pi.add_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, Pi.smul_apply, smul_eq_mul, hA, matrixOp_apply,
      matrixOp_apply]
    simp only [h1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have e2 : exp (t • (A + algebraMap ℝ _ lam))
      = Real.exp (lam * t) • exp (t • A) := by
    rw [smul_add, Algebra.algebraMap_eq_smul_one, smul_smul, ← Algebra.algebraMap_eq_smul_one,
      exp_add_of_commute (Algebra.commutes _ _).symm, ← algebraMap_exp_comm, ← Algebra.commutes,
      ← Algebra.smul_def, ← Real.exp_eq_exp_ℝ, mul_comm t]
  rw [hqm, e, e2, smul_apply, smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel,
    Real.exp_zero, one_smul]

/-! ### Limits of finite rates -/

/-- **Cascades as limits**: if the matrices `A_m^k` of cut off cascades converge to `A_m` for every
`m`, there are finite measures on `[0, 1]` whose moments are `exp (t A_m)` applied to the initial
ones. The rates themselves may diverge. -/
theorem exists_cascade_limit [DecidableEq σ] (K : ℕ → σ → σ → Measure ℝ)
    [∀ k a b, IsFiniteMeasure (K k a b)] (hK : ∀ k a b, ∀ᵐ z ∂K k a b, z ∈ Icc (0 : ℝ) 1)
    (ℓ : ℕ → σ → ℝ) (A : ℕ → σ → σ → ℝ)
    (hA : ∀ m a b, Tendsto (fun k => (∫ z, z ^ m ∂K k a b) - if a = b then ℓ k b else 0) atTop
      (𝓝 (A m a b)))
    (μ₀ : σ → Measure ℝ) [∀ a, IsFiniteMeasure (μ₀ a)]
    (h₀ : ∀ a, ∀ᵐ x ∂μ₀ a, x ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ∃ q : σ → Measure ℝ, (∀ a, IsFiniteMeasure (q a)) ∧ (∀ a, ∀ᵐ x ∂q a, x ∈ Icc (0 : ℝ) 1) ∧
      ∀ m : ℕ, (fun a => ∫ x, x ^ m ∂q a)
        = exp (t • matrixOp (A m)) (fun a => ∫ x, x ^ m ∂μ₀ a) := by
  choose q hq hqs hqm using fun k => exists_cascade (K k) (hK k) (ℓ k) μ₀ h₀ ht
  have hlim : ∀ (a : σ) (m : ℕ), Tendsto (fun k => ∫ x, x ^ m ∂q k a) atTop
      (𝓝 (exp (t • matrixOp (A m)) (fun a => ∫ x, x ^ m ∂μ₀ a) a)) := by
    intro a m
    have h1 := ((exp_continuous (𝔸 := (σ → ℝ) →L[ℝ] (σ → ℝ))).tendsto _).comp
      ((tendsto_matrixOp (hA m)).const_smul t)
    have h2 := (((ContinuousLinearMap.apply ℝ (σ → ℝ)
      (fun a => ∫ x, x ^ m ∂μ₀ a)).continuous.tendsto _).comp h1)
    refine (tendsto_pi_nhds.1 h2 a).congr fun k => ?_
    exact (congrFun (hqm k m) a).symm
  have h := fun a => by
    have := fun k => hq k a
    exact exists_measure_of_tendsto_moments (q := fun k => q k a) (fun k => hqs k a) (hlim a)
  choose p hp hps hpm using h
  exact ⟨p, hp, hps, fun m => funext fun a => hpm a m⟩

end PhysicsMath.Mathematics
