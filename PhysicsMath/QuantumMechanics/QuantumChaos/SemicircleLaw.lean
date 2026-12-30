module

public import PhysicsMath.Mathematics.SemicircleTransform
public import PhysicsMath.Mathematics.StieltjesConvergence
public import PhysicsMath.QuantumMechanics.QuantumChaos.ResolventVariance

/-!
# Wigner's semicircle law

The density of the levels of a large matrix of the Gaussian unitary or orthogonal ensemble. The
mean of `g_N = (1/N) tr (z - H)⁻¹` tends to the Stieltjes transform of the semicircle and its
fluctuations vanish. Hence for every continuous `f` vanishing at infinity

`(1/N) ∑_i f (E_i) → ∫ f(x) √(4 - x²)/(2π) dx`

in mean square, and so does the fraction of the levels in an interval: **the levels of one large
random matrix, not only on average, have the semicircle density** (Wigner).

## Physical assumptions
That the Hamiltonian of a complicated system behaves like a random matrix of a Gaussian ensemble
is a **statistical assumption**, an input (conjectured for quantum chaotic systems, not proved).
Everything that follows from it is exact. The level density itself is not universal: that of a
physical system is in general not a semicircle.

## Main definitions
- `levels M g`: the eigenvalues of `H = ∑_k g_k M_k`

## Main results
- `semicircle_law_unitary`, `semicircle_law_orthogonal`
- `semicircle_law_fraction_unitary`, `semicircle_law_fraction_orthogonal`

## Not covered
Almost sure convergence; other distributions of the entries; the spacing of neighbouring levels at
large `N` (sine kernel); the edge of the spectrum; the joint density of the eigenvalues.

## References
- E. P. Wigner, *Characteristic Vectors of Bordered Matrices With Infinite Dimensions*, Ann. Math.
  **62**, 548 (1955)
- E. P. Wigner, *On the Distribution of the Roots of Certain Symmetric Matrices*, Ann. Math.
  **67**, 325 (1958)
- L. A. Pastur, *On the spectrum of random matrices*, Theor. Math. Phys. **10**, 67 (1972)
-/

@[expose] public section

open MeasureTheory Matrix Filter Finset PhysicsMath.Mathematics
open scoped Topology BoundedContinuousFunction

namespace PhysicsMath.QuantumMechanics.QuantumChaos

/-- The energy levels: the eigenvalues of the Gaussian matrix `H = ∑_k g_k M_k`. -/
noncomputable def levels {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {M : κ → Matrix ι ι ℂ} (hM : ∀ k, (M k).IsHermitian) (g : κ → ℝ) : ι → ℝ :=
  (isHermitian_gaussianMatrix hM g).eigenvalues

theorem pointAverage_levels {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {M : κ → Matrix ι ι ℂ} (hM : ∀ k, (M k).IsHermitian) (z : {z : ℂ // z.im ≠ 0})
    (g : κ → ℝ) :
    pointAverage (levels hM g) (resolventFunction z) = normalizedResolvent M z.1 g := by
  rw [pointAverage, normalizedResolvent,
    trace_resolventMatrix (isHermitian_gaussianMatrix hM g) z.2]
  simp only [resolventFunction_apply, levels]

/-- Convergence of `g_N` in mean square from its mean and its variance. -/
private theorem tendsto_resolvent {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    {M : ∀ n, κ n → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hM : ∀ n k, (M n k).IsHermitian)
    (z : {z : ℂ // z.im ≠ 0}) {m : ℂ} {V B : ℕ → ℝ}
    (hV : ∀ n, ∫ g, ‖normalizedResolvent (M n) z.1 g
        - ∫ h, normalizedResolvent (M n) z.1 h ∂stdGaussianPi (κ n)‖ ^ 2 ∂stdGaussianPi (κ n)
      ≤ V n)
    (hB : ∀ n, ‖∫ g, normalizedResolvent (M n) z.1 g ∂stdGaussianPi (κ n) - m‖ ≤ B n)
    (hV0 : Tendsto V atTop (𝓝 0)) (hB0 : Tendsto B atTop (𝓝 0)) :
    Tendsto (fun n => ∫ g, ‖normalizedResolvent (M n) z.1 g - m‖ ^ 2 ∂stdGaussianPi (κ n))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => 2 * V n + 2 * B n ^ 2) atTop (𝓝 0) := by
    simpa using (hV0.const_mul 2).add ((hB0.pow 2).const_mul 2)
  refine squeeze_zero (fun n => integral_nonneg fun g => sq_nonneg _) (fun n => ?_) hlim
  set f := normalizedResolvent (M n) z.1 with hf
  set s := ∫ h, f h ∂stdGaussianPi (κ n) with hs
  have hfc : Continuous f := continuous_normalizedResolvent (hM n) z.2
  have hfb := norm_normalizedResolvent_le (hM n) z.2
  have hint : ∀ c : ℂ, Integrable (fun g => ‖f g - c‖ ^ 2) (stdGaussianPi (κ n)) := fun c => by
    refine Integrable.of_bound ((hfc.sub continuous_const).norm.pow 2).aestronglyMeasurable
      ((|z.1.im|⁻¹ + ‖c‖) ^ 2) (.of_forall fun g => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hfb g) le_rfl)) 2
  have hpt : ∀ g, ‖f g - m‖ ^ 2 ≤ 2 * ‖f g - s‖ ^ 2 + 2 * ‖s - m‖ ^ 2 := fun g => by
    have h := norm_add_le (f g - s) (s - m)
    rw [sub_add_sub_cancel] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    nlinarith [sq_nonneg (‖f g - s‖ - ‖s - m‖)]
  have h1 : Integrable (fun g => 2 * ‖f g - s‖ ^ 2) (stdGaussianPi (κ n)) :=
    (hint s).const_mul 2
  refine (integral_mono (hint m) (h1.add (integrable_const _)) hpt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h1 (integrable_const _), integral_const_mul, integral_const, probReal_univ,
    one_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hV n) two_pos.le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB n) 2) two_pos.le)

private theorem tendsto_div_card (a : ℝ) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun n : ℕ => a / (Fintype.card (Fin (n + 1)) : ℝ) ^ k) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (Fintype.card (Fin (n + 1)) : ℝ)) atTop atTop := by
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact ((tendsto_pow_atTop hk).comp h).const_div_atTop a

/-- The resolvents of the unitary ensemble converge to the transform of the semicircle. -/
private theorem resolvent_hyp_unitary (z : {z : ℂ // z.im ≠ 0}) :
    Tendsto (fun n : ℕ => ∫ g, ‖pointAverage
        (levels (isHermitian_unitaryBasis (ι := Fin (n + 1))) g) (resolventFunction z)
        - ∫ t, resolventFunction z t ∂semicircleMeasure‖ ^ 2
          ∂stdGaussianPi ((Fin (n + 1) × Fin (n + 1)) × Fin 2)) atTop (𝓝 0) := by
  obtain ⟨m, hm, him⟩ := exists_semicircle_root z.2
  have hI : ∫ t, resolventFunction z t ∂semicircleMeasure = m := by
    simp only [resolventFunction_apply]
    exact integral_inv_sub_semicircleMeasure z.2 hm him
  simp only [pointAverage_levels, hI]
  exact tendsto_resolvent (fun n => isHermitian_unitaryBasis) z
    (fun n => integral_sq_normalizedResolvent_sub_unitary z.2)
    (fun n => norm_integral_normalizedResolvent_sub_le_unitary z.2 hm him)
    (tendsto_div_card _ two_ne_zero) (tendsto_div_card _ two_ne_zero)

/-- The resolvents of the orthogonal ensemble converge to the transform of the semicircle. -/
private theorem resolvent_hyp_orthogonal (z : {z : ℂ // z.im ≠ 0}) :
    Tendsto (fun n : ℕ => ∫ g, ‖pointAverage
        (levels (isHermitian_orthogonalBasis (ι := Fin (n + 1))) g) (resolventFunction z)
        - ∫ t, resolventFunction z t ∂semicircleMeasure‖ ^ 2
          ∂stdGaussianPi (Fin (n + 1) × Fin (n + 1))) atTop (𝓝 0) := by
  obtain ⟨m, hm, him⟩ := exists_semicircle_root z.2
  have hI : ∫ t, resolventFunction z t ∂semicircleMeasure = m := by
    simp only [resolventFunction_apply]
    exact integral_inv_sub_semicircleMeasure z.2 hm him
  simp only [pointAverage_levels, hI]
  refine tendsto_resolvent (fun n => isHermitian_orthogonalBasis) z
    (fun n => integral_sq_normalizedResolvent_sub_orthogonal z.2)
    (fun n => norm_integral_normalizedResolvent_sub_le_orthogonal z.2 hm him)
    (tendsto_div_card _ two_ne_zero) ?_
  have h := ((tendsto_div_card (4 * (|z.1.im|⁻¹) ^ 4) two_ne_zero).add
    (tendsto_div_card ((|z.1.im|⁻¹) ^ 2) one_ne_zero)).mul_const (|z.1.im|⁻¹)
  simpa only [pow_one, add_zero, zero_mul] using h

private theorem measurable_hyp {κ : Type*} [Fintype κ] {n : ℕ}
    {M : κ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hM : ∀ k, (M k).IsHermitian)
    (z : {z : ℂ // z.im ≠ 0}) :
    Measurable fun g => pointAverage (levels hM g) (resolventFunction z) := by
  simp only [pointAverage_levels]
  exact (continuous_normalizedResolvent hM z.2).measurable

/-- **The semicircle law for the unitary ensemble**: `(1/N) ∑ f(E_i)` tends in mean square to
`∫ f(x) √(4 - x²)/(2π) dx`. -/
theorem semicircle_law_unitary {f : ℝ →ᵇ ℂ} (hf : Tendsto f (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ g, ‖pointAverage
        (levels (isHermitian_unitaryBasis (ι := Fin (n + 1))) g) f
        - ∫ t, f t ∂semicircleMeasure‖ ^ 2
          ∂stdGaussianPi ((Fin (n + 1) × Fin (n + 1)) × Fin 2)) atTop (𝓝 0) :=
  (tendsto_integral_sq_pointAverage (fun z _ => measurable_hyp _ z) resolvent_hyp_unitary
    hf).2

/-- **The semicircle law for the orthogonal ensemble.** -/
theorem semicircle_law_orthogonal {f : ℝ →ᵇ ℂ} (hf : Tendsto f (cocompact ℝ) (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ g, ‖pointAverage
        (levels (isHermitian_orthogonalBasis (ι := Fin (n + 1))) g) f
        - ∫ t, f t ∂semicircleMeasure‖ ^ 2
          ∂stdGaussianPi (Fin (n + 1) × Fin (n + 1))) atTop (𝓝 0) :=
  (tendsto_integral_sq_pointAverage (fun z _ => measurable_hyp _ z) resolvent_hyp_orthogonal
    hf).2

open scoped Classical in
/-- **The fraction of the levels of the unitary ensemble in an interval** tends in mean square to
the integral of the semicircle density over it. -/
theorem semicircle_law_fraction_unitary (a b : ℝ) :
    Tendsto (fun n : ℕ => ∫ g, ((#{i | levels
          (isHermitian_unitaryBasis (ι := Fin (n + 1))) g i ∈ Set.Icc a b} : ℝ) / (n + 1)
        - semicircleMeasure.real (Set.Icc a b)) ^ 2
          ∂stdGaussianPi ((Fin (n + 1) × Fin (n + 1)) × Fin 2)) atTop (𝓝 0) := by
  have : NullSingletonClass semicircleMeasure := by
    unfold semicircleMeasure
    infer_instance
  have h := tendsto_integral_sq_fraction (fun z _ => measurable_hyp _ z) resolvent_hyp_unitary a b
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using h

open scoped Classical in
/-- **The fraction of the levels of the orthogonal ensemble in an interval.** -/
theorem semicircle_law_fraction_orthogonal (a b : ℝ) :
    Tendsto (fun n : ℕ => ∫ g, ((#{i | levels
          (isHermitian_orthogonalBasis (ι := Fin (n + 1))) g i ∈ Set.Icc a b} : ℝ) / (n + 1)
        - semicircleMeasure.real (Set.Icc a b)) ^ 2
          ∂stdGaussianPi (Fin (n + 1) × Fin (n + 1))) atTop (𝓝 0) := by
  have : NullSingletonClass semicircleMeasure := by
    unfold semicircleMeasure
    infer_instance
  have h := tendsto_integral_sq_fraction (fun z _ => measurable_hyp _ z)
    resolvent_hyp_orthogonal a b
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using h

end PhysicsMath.QuantumMechanics.QuantumChaos
