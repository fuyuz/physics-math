module

public import PhysicsMath.Mathematics.SqrtResolventPositivity
public import PhysicsMath.QuantumFieldTheory.FermionicFock.Space
public import PhysicsMath.QuantumFieldTheory.FreeField.OneParticle

/-!
# A scalar field quantized with anticommutators is not local

The free scalar field of mass `M > 0` has the single-particle states `K_t g = e^{iωt} ĝ/√(2ω)`
of `FreeField/OneParticle.lean`. Quantized with commutators it is local
(`FreeField/Locality.lean`). Here the same states are quantized with anticommutators:

`φ(t, g) = a(K_t g) + a(K_t g)†` on the fermionic Fock space.

Then `{φ(t, g), φ(t, h)} = ∫ conj ĝ ĥ / ω dξ`, which is **not zero** for nonnegative test functions
`g, h ≠ 0`, also when their supports are disjoint and hence spacelike separated at the same time.
The field does not commute either. So there is no locality: a particle of spin `0` cannot be
described by a free fermion field of this form.

## Physical assumptions
- The single-particle space of the free scalar field.
- The fermionic quantization of `φ` defined here. It is the hypothesis that is to be refuted.

## Main definitions
- `majorana x = a(x) + a(x)†`
- `anticommutingField hM t g`: the scalar field quantized with anticommutators

## Main results
- `anticomm_anticommutingField`: `{φ(t, g), φ(t, h)} = ∫ conj ĝ ĥ / ω`
- `anticomm_anticommutingField_ne_zero`
- `not_commute_anticommutingField`
- `exists_nonneg_disjoint_tsupport`: spacelike separated test functions of this kind exist

## Not covered
Other fields than `a(K_t g) + a(K_t g)†`; interactions; the general spin–statistics theorem.

## References
- W. Pauli, *The connection between spin and statistics*, Phys. Rev. **58**, 716 (1940)
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open PhysicsMath.Mathematics PhysicsMath.QuantumFieldTheory.FreeField
open scoped InnerProductSpace ComplexConjugate Real SchwartzMap

namespace PhysicsMath.QuantumFieldTheory.FermionicFock

section Majorana

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- The self-adjoint combination `a(x) + a(x)†` on the fermionic Fock space. -/
def majorana (x : L) : FermionFock L →L[ℂ] FermionFock L := annihilate x + create x

theorem majorana_anticomm (x y : L) :
    majorana x * majorana y + majorana y * majorana x = (⟪x, y⟫_ℂ + ⟪y, x⟫_ℂ) • 1 := by
  have h := isCAR_annihilate (L := L)
  have h1 := h.anticomm x y
  have h2 := h.anticomm_star x y
  have h3 := h.anticomm_star y x
  have h4 := h.anticomm_star_star x y
  simp only [star_annihilate] at h2 h3 h4
  rw [add_smul, ← h2, ← h3]
  simp only [majorana, add_mul, mul_add]
  linear_combination (norm := abel) h1 + h4

theorem majorana_mul_self (x : L) : majorana x * majorana x = ((‖x‖ : ℂ) ^ 2) • 1 := by
  have h := majorana_anticomm x x
  rw [← two_smul ℂ (majorana x * majorana x), ← two_mul, mul_smul, inner_self_eq_norm_sq_to_K]
    at h
  exact smul_right_injective _ two_ne_zero h

theorem majorana_fockVacuum (x : L) : majorana x (fockVacuum L) = create x (fockVacuum L) := by
  rw [majorana, _root_.add_apply, annihilate_fockVacuum, zero_add]

/-- The one-particle states `a(x)† Ω` have the norm of `x`. -/
theorem norm_create_fockVacuum (x : L) : ‖create x (fockVacuum L)‖ = ‖x‖ := by
  rw [← star_annihilate]
  have h0 : ‖fockVacuum L‖ = 1 := norm_fockVacuum
  have h1 : ⟪star (annihilate x) (fockVacuum L), star (annihilate x) (fockVacuum L)⟫_ℂ
      = ⟪x, x⟫_ℂ := by
    have h2 := congrArg (fun A => ⟪fockVacuum L, A (fockVacuum L)⟫_ℂ)
      ((isCAR_annihilate (L := L)).anticomm_star x x)
    simp only [_root_.add_apply, mul_apply_eq_comp, annihilate_fockVacuum, map_zero, add_zero,
      _root_.smul_apply, one_apply_eq_self, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
      (fockVacuum L), h0] at h2
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [ContinuousLinearMap.star_eq_adjoint] at h2
    simpa using h2
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h1)

/-- If `a(x) + a(x)†` and `a(y) + a(y)†` commute, then `‖x‖² y = Re⟪x, y⟫ x`: the two
single-particle states are linearly dependent with a real factor. -/
theorem smul_eq_of_commute_majorana {x y : L} (h : Commute (majorana x) (majorana y)) :
    ((‖x‖ : ℂ) ^ 2) • y = ((⟪x, y⟫_ℂ).re : ℂ) • x := by
  have h1 : majorana x * majorana y = ((⟪x, y⟫_ℂ).re : ℂ) • 1 := by
    refine smul_right_injective (FermionFock L →L[ℂ] FermionFock L) (two_ne_zero (α := ℂ)) ?_
    change (2 : ℂ) • (majorana x * majorana y)
      = (2 : ℂ) • (((⟪x, y⟫_ℂ).re : ℂ) • (1 : FermionFock L →L[ℂ] FermionFock L))
    rw [smul_smul, two_smul]
    nth_rewrite 2 [h.eq]
    rw [majorana_anticomm, ← inner_conj_symm y x, Complex.add_conj]
    norm_num
  have h2 : ((‖x‖ : ℂ) ^ 2) • majorana y = ((⟪x, y⟫_ℂ).re : ℂ) • majorana x := by
    have h3 := congrArg (majorana x * ·) h1
    simp only [← mul_assoc, majorana_mul_self, smul_mul_assoc, one_mul, mul_smul_comm,
      mul_one] at h3
    exact h3
  have h4 := congrArg (fun A => A (fockVacuum L)) h2
  simp only [_root_.smul_apply, majorana_fockVacuum] at h4
  have h5 : create (((‖x‖ : ℂ) ^ 2) • y - ((⟪x, y⟫_ℂ).re : ℂ) • x) (fockVacuum L) = 0 := by
    have hc := isCAR_annihilate (L := L)
    have e : ∀ (c d : ℝ), create ((c : ℂ) • y - (d : ℂ) • x)
        = (c : ℂ) • create y - (d : ℂ) • create x := by
      intro c d
      have e1 : (c : ℂ) • y - (d : ℂ) • x = (c : ℂ) • y + ((-d : ℝ) : ℂ) • x := by
        rw [Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
      rw [← star_annihilate, ← star_annihilate, ← star_annihilate, e1, hc.map_add, hc.map_smul,
        hc.map_smul, star_add, star_smul, star_smul]
      simp only [starRingEnd_apply, star_star, sub_eq_add_neg]
      rw [Complex.ofReal_neg, neg_smul]
    rw [← Complex.ofReal_pow, e, _root_.sub_apply, _root_.smul_apply, _root_.smul_apply,
      Complex.ofReal_pow, h4, sub_self]
  have h6 := norm_create_fockVacuum (((‖x‖ : ℂ) ^ 2) • y - ((⟪x, y⟫_ℂ).re : ℂ) • x)
  rw [h5, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at h6
  exact h6

end Majorana

/-! ### The scalar field -/

variable {d : ℕ} {M : ℝ} {g h : TestFunction d}

/-- The scalar field of mass `M` **quantized with anticommutators**,
`φ(t, g) = a(K_t g) + a(K_t g)†`. -/
def anticommutingField (hM : 0 < M) (t : ℝ) (g : TestFunction d) :
    FermionFock (OneParticle d) →L[ℂ] FermionFock (OneParticle d) :=
  majorana (oneParticle hM t g)

/-- `⟪K_t g, K_t h⟫ = ∫ conj ĝ ĥ / (2ω)`. -/
theorem inner_oneParticle_equalTime (hM : 0 < M) (t : ℝ) (g h : TestFunction d) :
    ⟪oneParticle hM t g, oneParticle hM t h⟫_ℂ
      = (∫ ξ, pairing g h ξ / (freq M ξ : ℂ)) / 2 := by
  rw [L2.inner_def, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [oneParticle_ae hM t g, oneParticle_ae hM t h] with ξ h1 h2
  have hr : ((√(2 * freq M ξ) : ℂ)) ^ 2 = 2 * (freq M ξ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg two_pos.le (freq_pos hM ξ).le),
      Complex.ofReal_mul, Complex.ofReal_ofNat]
  have he : conj (Complex.exp (((freq M ξ * t : ℝ) : ℂ) * Complex.I))
      * Complex.exp (((freq M ξ * t : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [mul_comm, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]
    norm_num
  have key : ⟪oneParticle hM t g ξ, oneParticle hM t h ξ⟫_ℂ
      = (conj (Complex.exp (((freq M ξ * t : ℝ) : ℂ) * Complex.I))
          * Complex.exp (((freq M ξ * t : ℝ) : ℂ) * Complex.I))
        * pairing g h ξ / ((√(2 * freq M ξ) : ℂ)) ^ 2 := by
    rw [h1, h2, RCLike.inner_apply, amplitude, amplitude, pairing]
    simp only [pow_zero, mul_one, map_div₀, map_mul, Complex.conj_ofReal]
    ring
  rw [key, he, one_mul, hr]
  ring

/-- **The anticommutator of the field** at equal times is `∫ conj ĝ ĥ / ω dξ`. -/
theorem anticomm_anticommutingField (hM : 0 < M) (t : ℝ) (g h : TestFunction d) :
    anticommutingField hM t g * anticommutingField hM t h
      + anticommutingField hM t h * anticommutingField hM t g
      = (∫ ξ, pairing g h ξ / (freq M ξ : ℂ)) • 1 := by
  rw [anticommutingField, anticommutingField, majorana_anticomm,
    ← inner_conj_symm (oneParticle hM t h), inner_oneParticle_equalTime]
  have h1 : conj (∫ ξ, pairing g h ξ / (freq M ξ : ℂ))
      = ∫ ξ, pairing g h ξ / (freq M ξ : ℂ) := by
    have h2 := conj_integral_even_mul_pairing g h (F := fun ξ => (freq M ξ)⁻¹)
      (fun ξ => by rw [freq_neg])
    simpa only [Complex.ofReal_inv, inv_mul_eq_div] using h2
  rw [map_div₀, h1, map_ofNat, add_halves]

/-- `∫ conj ĝ ĥ / ω dξ > 0` for nonnegative test functions `g, h ≠ 0`. -/
theorem integral_pairing_div_freq_pos (hM : 0 < M) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hg0 : (g : Space d → ℝ) ≠ 0) (hh0 : (h : Space d → ℝ) ≠ 0) :
    0 < (∫ ξ, pairing g h ξ / (freq M ξ : ℂ)).re := by
  have e : ∀ f : TestFunction d, ⇑(testFourier f) = 𝓕 (fun x => (f x : ℂ)) := fun f =>
    SchwartzMap.fourier_coe (toSchwartz f)
  have hi := integrable_pairing g h
  unfold pairing at hi ⊢
  rw [e g, e h] at hi ⊢
  exact integral_fourier_div_sqrt_pos g.continuous h.continuous g.hasCompactSupport
    h.hasCompactSupport hg hh hg0 hh0 hM hi

/-- **The field quantized with anticommutators is not local**: the anticommutator does not vanish
for any nonnegative test functions `g, h ≠ 0`, also when their supports are disjoint. -/
theorem anticomm_anticommutingField_ne_zero (hM : 0 < M) (t : ℝ) (hg : ∀ x, 0 ≤ g x)
    (hh : ∀ x, 0 ≤ h x) (hg0 : (g : Space d → ℝ) ≠ 0) (hh0 : (h : Space d → ℝ) ≠ 0) :
    anticommutingField hM t g * anticommutingField hM t h
      + anticommutingField hM t h * anticommutingField hM t g ≠ 0 := by
  rw [anticomm_anticommutingField]
  have h1 := integral_pairing_div_freq_pos hM hg hh hg0 hh0
  refine smul_ne_zero (fun h2 => ?_) one_ne_zero
  rw [h2, Complex.zero_re] at h1
  exact lt_irrefl 0 h1

/-- Nor do the fields commute, if the supports are disjoint. -/
theorem not_commute_anticommutingField (hM : 0 < M) (t : ℝ) (hg : ∀ x, 0 ≤ g x)
    (hh : ∀ x, 0 ≤ h x) (hg0 : (g : Space d → ℝ) ≠ 0) (hh0 : (h : Space d → ℝ) ≠ 0)
    (hd : Disjoint (tsupport g) (tsupport h)) :
    ¬ Commute (anticommutingField hM t g) (anticommutingField hM t h) := by
  intro hc
  have h1 := smul_eq_of_commute_majorana hc
  set x := oneParticle hM t g with hx
  set y := oneParticle hM t h with hy
  set r := (⟪x, y⟫_ℂ).re with hr
  have hr0 : 0 < r := by
    rw [hr, hx, hy, inner_oneParticle_equalTime, Complex.div_ofNat_re]
    exact div_pos (integral_pairing_div_freq_pos hM hg hh hg0 hh0) two_pos
  -- so the Fourier transforms are proportional
  have h2 : (fun ξ => ((‖x‖ : ℂ) ^ 2) * testFourier h ξ)
      =ᵐ[volume] fun ξ => (r : ℂ) * testFourier g ξ := by
    filter_upwards [oneParticle_ae hM t g, oneParticle_ae hM t h,
      Lp.coeFn_smul ((‖x‖ : ℂ) ^ 2) y, Lp.coeFn_smul (r : ℂ) x] with ξ a1 a2 a3 a4
    rw [h1] at a3
    rw [a4] at a3
    rw [Pi.smul_apply, Pi.smul_apply, hx, hy, a1, a2, smul_eq_mul, smul_eq_mul, ← hx] at a3
    have h0 : Complex.exp (((freq M ξ * t : ℝ) : ℂ) * Complex.I)
        / (√(2 * freq M ξ) : ℂ) ≠ 0 :=
      div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.2
        (Real.sqrt_pos.2 (mul_pos two_pos (freq_pos hM ξ))).ne')
    refine mul_left_cancel₀ h0 ?_
    simp only [amplitude, pow_zero, mul_one] at a3
    linear_combination -a3
  have h3 := Measure.eq_of_ae_eq h2 (continuous_const.mul (testFourier h).continuous)
    (continuous_const.mul (testFourier g).continuous)
  have h4 : ((‖x‖ : ℂ) ^ 2) • toSchwartz h = (r : ℂ) • toSchwartz g := by
    have h5 : 𝓕 (((‖x‖ : ℂ) ^ 2) • toSchwartz h) = 𝓕 ((r : ℂ) • toSchwartz g) := by
      rw [FourierTransform.fourier_smul, FourierTransform.fourier_smul]
      ext ξ
      exact congrFun h3 ξ
    have h6 := congrArg (fun f : 𝓢(Space d, ℂ) => 𝓕⁻ f) h5
    simpa only [FourierTransform.fourierInv_fourier_eq] using h6
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hg0
  have h7 := congrArg (fun f : 𝓢(Space d, ℂ) => f z) h4
  simp only [_root_.smul_apply, toSchwartz_apply, smul_eq_mul] at h7
  have hzh : h z = 0 := image_eq_zero_of_notMem_tsupport
    (Set.disjoint_left.1 hd (subset_tsupport _ hz))
  rw [hzh, Complex.ofReal_zero, mul_zero, eq_comm, mul_eq_zero] at h7
  rcases h7 with h7 | h7
  · exact hr0.ne' (Complex.ofReal_eq_zero.1 h7)
  · exact hz (Complex.ofReal_eq_zero.1 h7)

/-- There are nonnegative test functions `g, h ≠ 0` with disjoint supports. -/
theorem exists_nonneg_disjoint_tsupport (d : ℕ) [NeZero d] :
    ∃ g h : TestFunction d, (∀ x, 0 ≤ g x) ∧ (∀ x, 0 ≤ h x) ∧ (g : Space d → ℝ) ≠ 0 ∧
      (h : Space d → ℝ) ≠ 0 ∧ Disjoint (tsupport g) (tsupport h) := by
  set e : Space d := EuclideanSpace.single 0 4 with he
  have he4 : ‖e‖ = 4 := by simp [he]
  have bump : ∀ c : Space d, ∃ g : TestFunction d, (∀ x, 0 ≤ g x) ∧ g c = 1
      ∧ tsupport g = Metric.closedBall c 1 := by
    intro c
    let φ : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    exact ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, Set.subset_univ _⟩, fun x => φ.nonneg,
      φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)), φ.tsupport_eq⟩
  obtain ⟨g, hg, hg1, hgs⟩ := bump 0
  obtain ⟨h, hh, hh1, hhs⟩ := bump e
  refine ⟨g, h, hg, hh, Function.ne_iff.2 ⟨0, ?_⟩, Function.ne_iff.2 ⟨e, ?_⟩, ?_⟩
  · rw [hg1]
    exact one_ne_zero
  · rw [hh1]
    exact one_ne_zero
  · rw [hgs, hhs]
    refine Metric.closedBall_disjoint_closedBall ?_
    rw [dist_zero, he4]
    norm_num

end PhysicsMath.QuantumFieldTheory.FermionicFock
