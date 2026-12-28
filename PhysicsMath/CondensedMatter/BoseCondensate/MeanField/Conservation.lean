module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import PhysicsMath.CondensedMatter.BoseCondensate.MeanField.Basic

/-!
# Conservation laws of the equation of Hartree and the energy of a product state

The equation of Hartree conserves the number of particles `‖φ‖²` and the energy
`E(φ) = ⟨φ, h φ⟩ + ½ ∑_{x,y} w x y |φ x|² |φ y|²`. The product state `φ^{⊗N}` of `N` bosons has
exactly the energy `N E(φ)`, so the ground-state energy per particle is at most the minimum of `E`.

## Physical assumptions
- Those of `Basic.lean`.

## Main definitions
- `hartreeEnergy h w φ`: `E(φ)`
- `productState φ`: `φ^{⊗N}`

## Main results
- `SolvesHartree.norm_eq`, `SolvesHartree.hartreeEnergy_eq`: conservation
- `expectation_productState`: `⟨φ^{⊗N}, H_N φ^{⊗N}⟩ = N E(φ)`
- `le_mul_hartreeEnergy_of_forall_le`: the ground-state energy is at most `N E(φ)`

## Not covered
That the ground-state energy per particle converges to the minimum of `E` as `N → ∞` (the bound from
below).

## References
- P. Pickl, *A simple derivation of mean field limits for quantum systems*, Lett. Math. Phys.
  **97**, 151 (2011)
-/

@[expose] public section

open scoped InnerProductSpace Matrix ComplexConjugate
open Matrix PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Foundations

namespace PhysicsMath.CondensedMatter.BoseCondensate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
variable {ħ : ℝ} {h : Matrix ι ι ℂ} {w : ι → ι → ℝ} {φ : ℝ → EuclideanSpace ℂ ι}

/-! ### Conservation laws -/

/-- **Conservation of the number of particles** by the equation of Hartree. -/
theorem SolvesHartree.norm_eq (hφ : SolvesHartree ħ h w φ) (hh : h.IsHermitian) (t₁ t₂ : ℝ) :
    ‖φ t₁‖ = ‖φ t₂‖ := by
  have hd : ∀ t, HasDerivAt (fun s => ⟪φ s, φ s⟫_ℂ) 0 t := by
    intro t
    have hsa : IsSelfAdjoint (toEuclideanCLM (𝕜 := ℂ) (hartreeMatrix h w (φ t))) := by
      have : IsSelfAdjoint (hartreeMatrix h w (φ t)) := isHermitian_hartreeMatrix hh w (φ t)
      exact this.map (toEuclideanCLM (𝕜 := ℂ))
    refine ((hφ.hasDerivAt t).inner ℂ (hφ.hasDerivAt t)).congr_deriv ?_
    have hs := hsa.isSymmetric (φ t) (φ t)
    rw [ContinuousLinearMap.coe_coe] at hs
    rw [inner_smul_right, inner_smul_left, hs, ← add_mul, map_neg, map_div₀, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  have h1 : ⟪φ t₁, φ t₁⟫_ℂ = ⟪φ t₂, φ t₂⟫_ℂ :=
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t₁ t₂
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, h1]

/-- The energy `E(φ) = ⟨φ, h φ⟩ + ½ ∑_{x,y} w x y |φ x|² |φ y|²` of a condensate, per
particle. -/
noncomputable def hartreeEnergy (h : Matrix ι ι ℂ) (w : ι → ι → ℝ) (φ : EuclideanSpace ℂ ι) : ℝ :=
  expectation (toEuclideanCLM (𝕜 := ℂ) h) φ
    + (∑ a, ∑ b, w a b * ‖φ a‖ ^ 2 * ‖φ b‖ ^ 2) / 2

/-- **Conservation of energy** by the equation of Hartree. -/
theorem SolvesHartree.hartreeEnergy_eq (hφ : SolvesHartree ħ h w φ) (hh : h.IsHermitian)
    (hw : ∀ a b, w a b = w b a) (t₁ t₂ : ℝ) :
    hartreeEnergy h w (φ t₁) = hartreeEnergy h w (φ t₂) := by
  have hd : ∀ t, HasDerivAt (fun s => hartreeEnergy h w (φ s)) 0 t := by
    intro t
    set f := φ t with hf
    set f' := (-(Complex.I / ħ)) • toEuclideanCLM (𝕜 := ℂ) (hartreeMatrix h w f) f with hf'
    have hφd : HasDerivAt φ f' t := hφ.hasDerivAt t
    set H := toEuclideanCLM (𝕜 := ℂ) h with hH
    have hsa : IsSelfAdjoint H := by
      have : IsSelfAdjoint h := hh
      exact this.map (toEuclideanCLM (𝕜 := ℂ))
    set m : ι → ℝ := fun a => 2 * (conj (f' a) * f a).re with hm
    have hn : ∀ a, HasDerivAt (fun s => ‖φ s a‖ ^ 2) (m a) t := by
      intro a
      have := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℂ) a).hasFDerivAt.comp_hasDerivAt t hφd).norm_sq
      refine this.congr_deriv ?_
      simp only [Function.comp_apply, PiLp.proj_apply, Complex.inner]
      congr 1
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have h1 : HasDerivAt (fun s => expectation H (φ s)) (2 * (⟪f', H f⟫_ℂ).re) t := by
      have h2 := hφd.inner ℂ ((H.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hφd)
      have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2
      refine h3.congr_deriv ?_
      simp only [ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply]
      have hs := hsa.isSymmetric f f'
      rw [ContinuousLinearMap.coe_coe] at hs
      rw [Function.comp_apply, ← hs, Complex.add_re, two_mul, ← inner_conj_symm (H f) f',
        Complex.conj_re]
    have h4 : HasDerivAt (fun s => (∑ a, ∑ b, w a b * ‖φ s a‖ ^ 2 * ‖φ s b‖ ^ 2) / 2)
        (∑ a, meanPotential w f a * m a) t := by
      have h5 : HasDerivAt (fun s => ∑ a, ∑ b, w a b * ‖φ s a‖ ^ 2 * ‖φ s b‖ ^ 2)
          (∑ a, ∑ b, (w a b * m a * ‖f b‖ ^ 2 + w a b * ‖f a‖ ^ 2 * m b)) t :=
        HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
          ((hn a).const_mul (w a b)).mul (hn b)
      refine (h5.div_const 2).congr_deriv ?_
      have h6 : ∑ a, ∑ b, w a b * m a * ‖f b‖ ^ 2 = ∑ a, meanPotential w f a * m a :=
        Finset.sum_congr rfl fun a _ => by
          rw [meanPotential, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by ring
      have h7 : ∑ a, ∑ b, w a b * ‖f a‖ ^ 2 * m b = ∑ a, meanPotential w f a * m a := by
        rw [Finset.sum_comm, ← h6]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hw]; ring
      simp only [Finset.sum_add_distrib]
      rw [h6, h7]
      ring
    refine (h1.add h4).congr_deriv ?_
    have h8 : ∑ a, meanPotential w f a * m a
        = 2 * (⟪f', toEuclideanCLM (𝕜 := ℂ) (diagonal fun a => (meanPotential w f a : ℂ)) f⟫_ℂ).re
        := by
      rw [PiLp.inner_apply, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have : toEuclideanCLM (𝕜 := ℂ) (diagonal fun a => (meanPotential w f a : ℂ)) f a
          = meanPotential w f a * f a := mulVec_diagonal _ _ a
      rw [this, RCLike.inner_apply, hm, mul_assoc, Complex.re_ofReal_mul,
        mul_comm (f a) (conj (f' a))]
      ring
    have h9 : H f + toEuclideanCLM (𝕜 := ℂ) (diagonal fun a => (meanPotential w f a : ℂ)) f
        = (Complex.I * ħ) • f' := by
      have h10 : (Complex.I * ħ) • f' = toEuclideanCLM (𝕜 := ℂ) (hartreeMatrix h w f) f := by
        have := hφ.eq t
        rwa [hφd.deriv] at this
      rw [h10, hartreeMatrix, map_add, _root_.add_apply]
    rw [h8, ← mul_add, ← Complex.add_re, ← inner_add_right, h9, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t₁ t₂

/-! ### The product state -/

/-- The **product state** `φ^{⊗N}`: every particle has the wave function `φ`. -/
noncomputable def productState (N : ℕ) (φ : EuclideanSpace ℂ ι) : PowerSpace ι N :=
  productVector fun _ => φ

variable {f : EuclideanSpace ℂ ι}

omit [DecidableEq ι] in
theorem isSymmetricVector_productState (f : EuclideanSpace ℂ ι) :
    IsSymmetricVector (productState N f) := fun σ => by
  refine PiLp.ext fun x => ?_
  exact Equiv.prod_comp σ fun i => f (x i)

omit [DecidableEq ι] in
theorem norm_productState (hf : ‖f‖ = 1) : ‖productState N f‖ = 1 := by
  rw [@norm_eq_sqrt_re_inner ℂ, productState, inner_productVector]
  simp [hf]

/-- The expectation value of a one-particle operator in the product state. -/
theorem inner_productState_atFactor (hf : ‖f‖ = 1) (j : Fin N) (B : Matrix ι ι ℂ) :
    ⟪productState N f, atFactor j B (productState N f)⟫_ℂ
      = ⟪f, toEuclideanCLM (𝕜 := ℂ) B f⟫_ℂ := by
  rw [productState, atFactor_productVector, inner_productVector,
    Finset.prod_eq_single j (fun i _ hi => ?_) (by simp), Function.update_self]
  rw [Function.update_of_ne hi, inner_self_eq_norm_sq_to_K, hf]
  simp

/-- The expectation value of the interaction of two particles in the product state. -/
theorem inner_productState_pair (hf : ‖f‖ = 1) {i j : Fin N} (hij : i ≠ j) (w : ι → ι → ℝ) :
    ⟪productState N f, coordMul (fun x => w (x i) (x j)) (productState N f)⟫_ℂ
      = ∑ a, ∑ b, (w a b : ℂ) * (‖f a‖ ^ 2 : ℝ) * (‖f b‖ ^ 2 : ℝ) := by
  set P : ι → Matrix ι ι ℂ := fun a => diagonal fun c => ((if c = a then 1 else 0 : ℝ) : ℂ) with hP
  have hsum : coordMul (fun x : Fin N → ι => w (x i) (x j))
      = ∑ a, ∑ b, (w a b : ℂ) • (atFactor i (P a) * atFactor j (P b)) := by
    refine ContinuousLinearMap.ext fun ψ => PiLp.ext fun x => ?_
    simp only [hP, atFactor_diagonal, _root_.sum_apply, _root_.smul_apply, mul_apply_eq_comp,
      WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, coordMul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (x i), Finset.sum_eq_single (x j)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  have hPf : ∀ a, ⟪f, toEuclideanCLM (𝕜 := ℂ) (P a) f⟫_ℂ = (‖f a‖ ^ 2 : ℝ) := by
    intro a
    rw [PiLp.inner_apply, Finset.sum_eq_single a]
    · have : toEuclideanCLM (𝕜 := ℂ) (P a) f a = f a := by
        refine (mulVec_diagonal _ _ a).trans ?_
        simp
      rw [this, inner_self_eq_norm_sq_to_K]
      simp
    · intro c _ hc
      have : toEuclideanCLM (𝕜 := ℂ) (P a) f c = 0 := by
        refine (mulVec_diagonal _ _ c).trans ?_
        simp [hc]
      rw [this, inner_zero_right]
    · simp
  have hterm : ∀ a b, ⟪productState N f, atFactor i (P a) (atFactor j (P b) (productState N f))⟫_ℂ
      = (‖f a‖ ^ 2 : ℝ) * (‖f b‖ ^ 2 : ℝ) := by
    intro a b
    have hff : ⟪f, f⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hf]
      simp
    rw [productState, atFactor_productVector, atFactor_productVector, inner_productVector,
      Function.update_of_ne hij,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
      Function.update_self, Function.update_of_ne hij.symm, Function.update_self, hPf, hPf,
      Finset.prod_eq_one, mul_one]
    intro k hk
    obtain ⟨hkj, hk'⟩ := Finset.mem_erase.1 hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk'), Function.update_of_ne hkj, hff]
  simp only [hsum, _root_.sum_apply, _root_.smul_apply, mul_apply_eq_comp, inner_sum,
    inner_smul_right, hterm, mul_assoc]

/-- **The energy of the product state** is exactly `N` times the energy of one particle in the
equation of Hartree. -/
theorem expectation_productState (hN : 2 ≤ N) (hf : ‖f‖ = 1) (h : Matrix ι ι ℂ)
    (w : ι → ι → ℝ) :
    expectation (nBodyOperator h w) (productState N f) = N * hartreeEnergy h w f := by
  set S : ℝ := ∑ a, ∑ b, w a b * ‖f a‖ ^ 2 * ‖f b‖ ^ 2 with hS
  have hpair : ∀ i, ∀ j ∈ Finset.Ioi i,
      (⟪productState N f, coordMul (fun x => w (x i) (x j)) (productState N f)⟫_ℂ).re = S := by
    intro i j hj
    rw [inner_productState_pair hf (Finset.mem_Ioi.1 hj).ne]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re, hS]
  have hI : coordMul (interaction w)
      = ((((N : ℝ) - 1)⁻¹ : ℝ) : ℂ) • ∑ i : Fin N, ∑ j ∈ Finset.Ioi i,
        coordMul fun x => w (x i) (x j) := by
    refine ContinuousLinearMap.ext fun ψ => PiLp.ext fun x => ?_
    simp only [_root_.smul_apply, _root_.sum_apply, PiLp.smul_apply, WithLp.ofLp_sum,
      Finset.sum_apply, coordMul_apply, smul_eq_mul, interaction, Complex.ofReal_mul,
      Complex.ofReal_sum, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_natCast,
      Complex.ofReal_one, mul_assoc, Finset.sum_mul]
  have hI' : (⟪productState N f, coordMul (interaction w) (productState N f)⟫_ℂ).re
      = ((N : ℝ) - 1)⁻¹ * ∑ i : Fin N, ∑ _j ∈ Finset.Ioi i, S := by
    rw [hI, _root_.smul_apply, inner_smul_right, Complex.re_ofReal_mul]
    simp only [_root_.sum_apply, inner_sum, Complex.re_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hpair i))
  have hcount : 2 * ∑ i : Fin N, ∑ _j ∈ Finset.Ioi i, S = N * (N - 1) * S := by
    rw [two_mul_sum_Ioi (fun _ _ => S) fun _ _ => rfl]
    have : ∀ i : Fin N, ∑ j, (if i = j then 0 else S) = (N - 1) * S := by
      intro i
      have : ∀ j : Fin N, (if i = j then 0 else S) = S - if i = j then S else 0 := fun j => by
        split_ifs <;> simp
      simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h2 : ∑ i : Fin N, ∑ _j ∈ Finset.Ioi i, S = N * (N - 1) * S / 2 := by
    rw [← hcount]; ring
  rw [expectation, nBodyOperator, _root_.add_apply, inner_add_right, Complex.add_re, hI', h2,
    _root_.sum_apply, inner_sum, Complex.re_sum]
  simp only [inner_productState_atFactor hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [hartreeEnergy, expectation, ← hS]
  field_simp

/-- **The ground-state energy is at most `N min E`**: a lower bound of the energy of `N` bosons is
at most `N E(φ)` for every normalized `φ`. -/
theorem le_mul_hartreeEnergy_of_forall_le (hN : 2 ≤ N) (hf : ‖f‖ = 1) {h : Matrix ι ι ℂ}
    {w : ι → ι → ℝ} {c : ℝ} (hc : ∀ ψ : PowerSpace ι N, IsSymmetricVector ψ → ‖ψ‖ = 1 →
      c ≤ expectation (nBodyOperator h w) ψ) :
    c ≤ N * hartreeEnergy h w f := by
  rw [← expectation_productState hN hf]
  exact hc _ (isSymmetricVector_productState f) (norm_productState hf)

end PhysicsMath.CondensedMatter.BoseCondensate
