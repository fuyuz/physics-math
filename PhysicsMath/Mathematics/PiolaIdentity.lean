module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PhysicsMath.Mathematics.PeriodBoxDeriv
public import PhysicsMath.Mathematics.PeriodicZeroSigns

/-!
# The identity of Piola in three dimensions and the signs of the zeros

For a `C²` map `d : ℝ³ → ℝ³` the cofactors of the Jacobian matrix are divergence free, and hence
`∑ᵢ ∂ᵢ (∑ₐ φₐ(d) cofₐᵢ) = (∇·φ)(d) det d'` for every vector field `φ`. So the integral of
`ρ(d) det d'` over a period box of a periodic map does not change when a constant is added to `d`,
and therefore vanishes. With `PeriodicZeroSigns.lean`: **the signs of the zeros of a periodic map
with nondegenerate zeros add up to zero**, in one and in three dimensions, without using the degree
of a map. Pure analysis; no physical assumption is used.

## Main definitions
- `jacobianCofactor d a i`: the cofactor of `∂ᵢd_a`

## Main results
- `sum_partialDeriv_jacobianCofactor`: the identity of Piola
- `sum_partialDeriv_comp_mul_jacobianCofactor`: `∇·(cofᵀ φ(d)) = (∇·φ)(d) det d'`
- `sum_sign_det_eq_zero_one`, `sum_sign_det_eq_zero_three`: the signs of the zeros add up to zero
-/

@[expose] public section

open MeasureTheory Set Metric Function
open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {d : (Fin 3 → ℝ) → (Fin 3 → ℝ)}

/-- The cofactor `∂ᵢ₊₁d_{a+1} ∂ᵢ₊₂d_{a+2} - ∂ᵢ₊₂d_{a+1} ∂ᵢ₊₁d_{a+2}` of the entry `∂ᵢd_a` of the
Jacobian matrix, with indices taken modulo three. -/
noncomputable def jacobianCofactor (d : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (a i : Fin 3)
    (k : Fin 3 → ℝ) : ℝ :=
  partialDeriv (i + 1) (fun x => d x (a + 1)) k * partialDeriv (i + 2) (fun x => d x (a + 2)) k
    - partialDeriv (i + 2) (fun x => d x (a + 1)) k
      * partialDeriv (i + 1) (fun x => d x (a + 2)) k

theorem contDiff_jacobianCofactor (hd : ContDiff ℝ 2 d) (a i : Fin 3) :
    ContDiff ℝ 1 (jacobianCofactor d a i) := by
  have h : ∀ b j, ContDiff ℝ 1 (partialDeriv j fun x => d x b) := fun b j =>
    contDiff_partialDeriv (contDiff_pi.1 hd b)
  exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))

/-- The determinant of the derivative is the determinant of the matrix of partial derivatives. -/
theorem det_fderiv_eq_det_partialDeriv {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {k : Fin n → ℝ} (hf : DifferentiableAt ℝ f k) :
    (fderiv ℝ f k).det
      = Matrix.det (Matrix.of fun a i => partialDeriv i (fun x => f x a) k) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  congr 1
  ext a i
  have h : HasFDerivAt (fun x => f x a)
      ((ContinuousLinearMap.proj (R := ℝ) a).comp (fderiv ℝ f k)) k :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a).hasFDerivAt.comp k
      hf.hasFDerivAt
  rw [LinearMap.toMatrix'_apply, Matrix.of_apply, partialDeriv, h.fderiv]
  congr 2

/-- **The expansion of the determinant**: `∑ᵢ ∂ᵢd_b cofₐᵢ = δ_ab det d'`. -/
theorem sum_partialDeriv_mul_jacobianCofactor {k : Fin 3 → ℝ} (hd : DifferentiableAt ℝ d k)
    (a b : Fin 3) :
    ∑ i, partialDeriv i (fun x => d x b) k * jacobianCofactor d a i k
      = if a = b then (fderiv ℝ d k).det else 0 := by
  rw [det_fderiv_eq_det_partialDeriv hd, Matrix.det_fin_three]
  simp only [Matrix.of_apply, jacobianCofactor, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, Fin.reduceEq,
      ite_true, ite_false] <;> ring

/-- **The identity of Piola**: the cofactors of a `C²` map are divergence free,
`∑ᵢ ∂ᵢ cofₐᵢ = 0`. -/
theorem sum_partialDeriv_jacobianCofactor (hd : ContDiff ℝ 2 d) (a : Fin 3) (k : Fin 3 → ℝ) :
    ∑ i, partialDeriv i (jacobianCofactor d a i) k = 0 := by
  have h : ∀ b j, Differentiable ℝ (partialDeriv j fun x => d x b) := fun b j =>
    (contDiff_partialDeriv (n := 1) (contDiff_pi.1 hd b)).differentiable one_ne_zero
  have e : ∀ i, partialDeriv i (jacobianCofactor d a i) k
      = partialDeriv i (partialDeriv (i + 1) fun x => d x (a + 1)) k
          * partialDeriv (i + 2) (fun x => d x (a + 2)) k
        + partialDeriv (i + 1) (fun x => d x (a + 1)) k
          * partialDeriv i (partialDeriv (i + 2) fun x => d x (a + 2)) k
        - (partialDeriv i (partialDeriv (i + 2) fun x => d x (a + 1)) k
            * partialDeriv (i + 1) (fun x => d x (a + 2)) k
          + partialDeriv (i + 2) (fun x => d x (a + 1)) k
            * partialDeriv i (partialDeriv (i + 1) fun x => d x (a + 2)) k) := by
    intro i
    have h1 := ((h (a + 1) (i + 1) k).hasFDerivAt.mul (h (a + 2) (i + 2) k).hasFDerivAt).sub
      ((h (a + 1) (i + 2) k).hasFDerivAt.mul (h (a + 2) (i + 1) k).hasFDerivAt)
    change fderiv ℝ ((partialDeriv (i + 1) fun x => d x (a + 1))
      * (partialDeriv (i + 2) fun x => d x (a + 2))
      - (partialDeriv (i + 2) fun x => d x (a + 1))
        * (partialDeriv (i + 1) fun x => d x (a + 2))) k (Pi.single i 1) = _
    rw [h1.fderiv]
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    simp only [partialDeriv]
    ring
  have c : ∀ b i j, partialDeriv i (partialDeriv j fun x => d x b) k
      = partialDeriv j (partialDeriv i fun x => d x b) k := fun b i j =>
    partialDeriv_comm (contDiff_pi.1 hd b) i j k
  simp only [e, Fin.sum_univ_three, zero_add, Fin.reduceAdd]
  rw [c (a + 1) 1 0, c (a + 1) 2 0, c (a + 1) 2 1, c (a + 2) 1 0, c (a + 2) 2 0, c (a + 2) 2 1]
  ring

/-- **The divergence of a pulled back field**: `∑ᵢ ∂ᵢ (∑ₐ φₐ(d) cofₐᵢ) = (∇·φ)(d) det d'`. -/
theorem sum_partialDeriv_comp_mul_jacobianCofactor (hd : ContDiff ℝ 2 d)
    {φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {k : Fin 3 → ℝ} (hφ : DifferentiableAt ℝ φ (d k)) :
    ∑ i, partialDeriv i (fun x => ∑ a, φ (d x) a * jacobianCofactor d a i x) k
      = (∑ a, partialDeriv a (fun y => φ y a) (d k)) * (fderiv ℝ d k).det := by
  have hdd : DifferentiableAt ℝ d k := hd.differentiable two_ne_zero k
  have hφa : ∀ a, DifferentiableAt ℝ (fun y => φ y a) (d k) := differentiableAt_pi.1 hφ
  have hcomp : ∀ a, DifferentiableAt ℝ (fun x => φ (d x) a) k := fun a => (hφa a).comp k hdd
  have hcof : ∀ a i, DifferentiableAt ℝ (jacobianCofactor d a i) k := fun a i =>
    (contDiff_jacobianCofactor hd a i).differentiable one_ne_zero k
  have chain : ∀ a i, partialDeriv i (fun x => φ (d x) a) k
      = ∑ b, partialDeriv i (fun x => d x b) k * partialDeriv b (fun y => φ y a) (d k) := by
    intro a i
    have h : HasFDerivAt (fun x => φ (d x) a)
        ((fderiv ℝ (fun y => φ y a) (d k)).comp (fderiv ℝ d k)) k :=
      (hφa a).hasFDerivAt.comp k hdd.hasFDerivAt
    rw [partialDeriv, h.fderiv, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb : HasFDerivAt (fun x => d x b)
        ((ContinuousLinearMap.proj (R := ℝ) b).comp (fderiv ℝ d k)) k :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b).hasFDerivAt.comp k
        hdd.hasFDerivAt
    rw [partialDeriv, partialDeriv, hb.fderiv]
    rfl
  have e : ∀ i, partialDeriv i (fun x => ∑ a, φ (d x) a * jacobianCofactor d a i x) k
      = ∑ a, (partialDeriv i (fun x => φ (d x) a) k * jacobianCofactor d a i k
        + φ (d k) a * partialDeriv i (jacobianCofactor d a i) k) := by
    intro i
    rw [partialDeriv_sum (f := fun a x => φ (d x) a * jacobianCofactor d a i x)
      fun a _ => (hcomp a).mul (hcof a i)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := (hcomp a).hasFDerivAt.mul (hcof a i).hasFDerivAt
    change fderiv ℝ ((fun x => φ (d x) a) * jacobianCofactor d a i) k (Pi.single i 1) = _
    rw [h.fderiv]
    simp only [partialDeriv, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  simp only [e]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_partialDeriv_jacobianCofactor hd,
    mul_zero, add_zero]
  simp only [chain, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ b, ∑ i, partialDeriv i (fun x => d x b) k * partialDeriv b (fun y => φ y a) (d k)
        * jacobianCofactor d a i k
      = partialDeriv b (fun y => φ y a) (d k) * if a = b then (fderiv ℝ d k).det else 0 := by
    intro b
    rw [← sum_partialDeriv_mul_jacobianCofactor hdd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-! ### The integrals `∫ ρ(d) det d'` vanish -/

variable {n : ℕ} {G : Fin n → ℝ}

/-- If `∫ ρ(d + s e) det d'` does not depend on `s`, it vanishes: for large `s` the map `d + s e`
leaves the support of `ρ`. -/
private theorem setIntegral_comp_mul_det_eq_zero
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : ContDiff ℝ 1 f)
    {ρ : (Fin n → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    {e : Fin n → ℝ} (he : e ≠ 0)
    (hder : ∀ s : ℝ, ∫ k in periodBox G, fderiv ℝ ρ (f k + s • e) e * (fderiv ℝ f k).det = 0) :
    ∫ k in periodBox G, ρ (f k) * (fderiv ℝ f k).det = 0 := by
  set J : (Fin n → ℝ) → ℝ := fun k => (fderiv ℝ f k).det with hJ
  have hJc : Continuous J :=
    ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv one_ne_zero)
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by exact_mod_cast le_top)
  have harg : Continuous fun p : ℝ × (Fin n → ℝ) => f p.2 + p.1 • e :=
    (hf.continuous.comp continuous_snd).add (continuous_fst.smul continuous_const)
  set F : ℝ → ℝ := fun s => ∫ k in periodBox G, ρ (f k + s • e) * J k with hF
  have hd : ∀ t, HasDerivAt F 0 t := by
    intro t
    have h := hasDerivAt_setIntegral_periodBox (G := G)
      (F := fun s k => ρ (f k + s • e) * J k)
      (F' := fun s k => fderiv ℝ ρ (f k + s • e) e * J k)
      ((hρ1.continuous.comp harg).mul (hJc.comp continuous_snd))
      ((((hρ1.continuous_fderiv one_ne_zero).comp harg).clm_apply continuous_const).mul
        (hJc.comp continuous_snd))
      (fun s y => by
        have h1 : HasDerivAt (fun s : ℝ => f y + s • e) e s :=
          (((hasDerivAt_id s).smul_const e).const_add (f y)).congr_deriv (one_smul _ _)
        exact ((hρ1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h1).mul_const _)
      t
    rw [hder t] at h
    exact h
  obtain ⟨C, hC⟩ := (isBounded_periodBox G).isCompact_closure.exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨R, hR⟩ := hρc.isCompact.isBounded.exists_norm_le
  have he' : 0 < ‖e‖ := norm_pos_iff.2 he
  obtain ⟨s, hs⟩ : ∃ s : ℝ, C + R < s * ‖e‖ :=
    ⟨(C + R) / ‖e‖ + 1, by
      rw [add_mul, div_mul_cancel₀ _ he'.ne', one_mul]
      exact lt_add_of_pos_right _ he'⟩
  have hFs : F s = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun k hk => ?_
    have h0 : ρ (f k + s • e) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
      have h1 := hR _ hmem
      have h2 := hC k (subset_closure hk)
      have h3 := norm_sub_norm_le (s • e) (-(f k))
      rw [sub_neg_eq_add, norm_neg, add_comm, norm_smul, Real.norm_eq_abs] at h3
      have h4 : s * ‖e‖ ≤ |s| * ‖e‖ := mul_le_mul_of_nonneg_right (le_abs_self s) he'.le
      linarith
    rw [h0, zero_mul]
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 0 s
  rw [hFs] at h
  simpa only [hF, zero_smul, add_zero] using h

/-- **One dimension**: the signs of `det f'` at the zeros of a periodic `C¹` map add up to
zero. -/
theorem sum_sign_det_eq_zero_one {G : Fin 1 → ℝ} (hG : ∀ i, 0 < G i)
    {f : (Fin 1 → ℝ) → (Fin 1 → ℝ)} (hf : ContDiff ℝ 1 f) (hp : IsBoxPeriodic G f)
    (h : ∀ k, f k = 0 → (fderiv ℝ f k).det ≠ 0) (Z : Finset (Fin 1 → ℝ))
    (hZ : ∀ z, z ∈ Z ↔ z ∈ periodBox G ∧ f z = 0) :
    ∑ z ∈ Z, ((SignType.sign (fderiv ℝ f z).det : SignType) : ℝ) = 0 := by
  refine sum_sign_det_eq_zero_of_integral_eq_zero hG hf hp h Z hZ fun ρ hρ hρc => ?_
  refine setIntegral_comp_mul_det_eq_zero hf hρ hρc (e := Pi.single 0 1)
    (by simp) fun s => ?_
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by exact_mod_cast le_top)
  have hg : ContDiff ℝ 1 fun k => ρ (f k + s • Pi.single 0 1) :=
    hρ1.comp (hf.add contDiff_const)
  have e : ∀ k, fderiv ℝ ρ (f k + s • Pi.single 0 1) (Pi.single 0 1) * (fderiv ℝ f k).det
      = fderiv ℝ (fun k => ρ (f k + s • Pi.single 0 1)) k (Pi.single 0 1) := by
    intro k
    have hfk : DifferentiableAt ℝ f k := hf.differentiable one_ne_zero k
    have h1 : HasFDerivAt (fun k => ρ (f k + s • Pi.single 0 1))
        ((fderiv ℝ ρ (f k + s • Pi.single 0 1)).comp (fderiv ℝ f k)) k :=
      (hρ1.differentiable one_ne_zero _).hasFDerivAt.comp k (hfk.hasFDerivAt.add_const _)
    have h2 : fderiv ℝ f k (Pi.single 0 1) = (fderiv ℝ f k).det • Pi.single 0 1 := by
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have h3 : HasFDerivAt (fun x => f x 0)
          ((ContinuousLinearMap.proj (R := ℝ) 0).comp (fderiv ℝ f k)) k :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt.comp k
          hfk.hasFDerivAt
      rw [det_fderiv_eq_det_partialDeriv hfk, Matrix.det_fin_one, Matrix.of_apply, partialDeriv,
        h3.fderiv, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      rfl
    rw [h1.fderiv, ContinuousLinearMap.comp_apply, h2, map_smul, smul_eq_mul, mul_comm]
  simp only [e]
  exact setIntegral_periodBox_fderiv hG hg (fun i x => by
    change ρ (f (x + Pi.single i (G i)) + _) = _
    rw [hp i x]) _

/-- **Three dimensions**: the signs of `det d'` at the zeros of a periodic `C²` map add up to
zero. -/
theorem sum_sign_det_eq_zero_three {G : Fin 3 → ℝ} (hG : ∀ i, 0 < G i) (hd : ContDiff ℝ 2 d)
    (hp : IsBoxPeriodic G d) (h : ∀ k, d k = 0 → (fderiv ℝ d k).det ≠ 0)
    (Z : Finset (Fin 3 → ℝ)) (hZ : ∀ z, z ∈ Z ↔ z ∈ periodBox G ∧ d z = 0) :
    ∑ z ∈ Z, ((SignType.sign (fderiv ℝ d z).det : SignType) : ℝ) = 0 := by
  have hd1 : ContDiff ℝ 1 d := hd.of_le one_le_two
  refine sum_sign_det_eq_zero_of_integral_eq_zero hG hd1 hp h Z hZ fun ρ hρ hρc => ?_
  refine setIntegral_comp_mul_det_eq_zero hd1 hρ hρc (e := Pi.single 0 1)
    (by simp) fun s => ?_
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by exact_mod_cast le_top)
  set e : Fin 3 → ℝ := Pi.single 0 1 with he
  set φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y => ρ (y + s • e) • e with hφ
  have hφd : Differentiable ℝ φ :=
    ((hρ1.differentiable one_ne_zero).comp (differentiable_id.add_const _)).smul_const e
  set g : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i x => ∑ a, φ (d x) a * jacobianCofactor d a i x with hg
  have hφc : ∀ a, ContDiff ℝ 1 fun x => φ (d x) a := by
    intro a
    simp only [hφ, Pi.smul_apply, smul_eq_mul]
    exact (hρ1.comp (hd1.add contDiff_const)).mul contDiff_const
  have hgc : ∀ i, ContDiff ℝ 1 (g i) := fun i =>
    ContDiff.sum fun a _ => (hφc a).mul (contDiff_jacobianCofactor hd a i)
  have hdiv : ∀ k, fderiv ℝ ρ (d k + s • e) e * (fderiv ℝ d k).det
      = ∑ i, fderiv ℝ (g i) k (Pi.single i 1) := by
    intro k
    refine Eq.trans ?_ (sum_partialDeriv_comp_mul_jacobianCofactor hd (hφd (d k))).symm
    congr 1
    have h1 : ∀ a, partialDeriv a (fun y => φ y a) (d k)
        = e a * fderiv ℝ ρ (d k + s • e) (Pi.single a 1) := by
      intro a
      have h2 : HasFDerivAt (fun y => φ y a)
          (e a • fderiv ℝ ρ (d k + s • e)) (d k) := by
        refine (((hρ1.differentiable one_ne_zero _).hasFDerivAt.comp (d k)
          ((hasFDerivAt_id (d k)).add_const (s • e))).mul_const (e a)).congr_of_eventuallyEq
          (.of_forall fun y => by simp [hφ])
      rw [partialDeriv, h2.fderiv, _root_.smul_apply, smul_eq_mul]
    simp only [h1]
    conv_lhs => rw [fderiv_apply_eq_sum]
    simp only [partialDeriv, smul_eq_mul]
  have hper : ∀ i, IsBoxPeriodic G (g i) := by
    intro i j x
    have hper' : ∀ b l, partialDeriv l (fun x => d x b) (x + Pi.single j (G j))
        = partialDeriv l (fun x => d x b) x := fun b l =>
      periodic_partialDeriv (f := fun x => d x b) (fun y => by simp only [hp j y]) l x
    simp only [hg, jacobianCofactor, hper', hp j x]
  simp only [hdiv]
  rw [integral_finsetSum _ fun i _ => integrableOn_periodBox
    (((hgc i).continuous_fderiv one_ne_zero).clm_apply continuous_const)]
  exact Finset.sum_eq_zero fun i _ => setIntegral_periodBox_fderiv hG (hgc i) (hper i) _

end PhysicsMath.Mathematics
