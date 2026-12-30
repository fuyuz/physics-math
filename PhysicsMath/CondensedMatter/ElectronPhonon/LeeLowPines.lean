module

public import PhysicsMath.CondensedMatter.ElectronPhonon.Polaron

/-!
# The upper bound of Lee, Low and Pines

A coherent vector with real amplitudes `f` has the energy

`((P - ∑ f_j² k_j)² + ∑ f_j² |k_j|²)/(2m) + ∑ ω_j f_j² + 2 ∑ v_j f_j`

in the state of total momentum `P`, so the lowest energy is at most the minimum of this function.
For modes that are symmetric under `k → -k`, and at `P = 0`, the minimum of the terms of second
order is at `f_j = -v_j/(ω_j + |k_j|²/2m)`, which gives

`E(0) ≤ -∑ v_j²/(ω_j + |k_j|²/(2m))`.

These are upper bounds, not the ground state energy. The bounds are for the finite set of modes of
`Polaron.lean`.

## Physical input
Fröhlich's Hamiltonian at total momentum `P` (`Polaron.lean`). No new postulate. `ħ = 1`.

## Main results
- `BosonModes.polaronEnergy_coherent`: the energy of a coherent vector
- `polaronGroundEnergy_le_coherent`: its bound for the lowest energy
- `polaronGroundEnergy_zero_le`: **the bound of Lee, Low and Pines**

## References
- T. D. Lee, F. E. Low, D. Pines, *The Motion of Slow Electrons in a Polar Crystal*,
  Phys. Rev. 90, 297 (1953)
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.CondensedMatter.ElectronPhonon

variable {κ ι D : Type*} [DecidableEq κ] [Fintype κ] [Fintype ι] [NormedAddCommGroup D]
  [InnerProductSpace ℂ D] {M : BosonModes κ D} {k : κ → EuclideanSpace ℝ ι} {f : κ → ℝ} {ψ : D}

namespace BosonModes

omit [Fintype ι] in
/-- The mean momentum of the vibrations in a coherent vector is `∑ f_j² k_j`. -/
theorem inner_phononMomentum_coherent (h : M.IsCoherent (fun j => (f j : ℂ)) ψ) (i : ι) :
    ⟪ψ, M.phononMomentum k i ψ⟫_ℂ = ((∑ j, f j ^ 2 * k j i : ℝ) : ℂ) * (‖ψ‖ : ℂ) ^ 2 := by
  rw [phononMomentum_apply, inner_sum, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, M.inner_adag_right, h j, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  push_cast
  ring

omit [Fintype ι] in
/-- The mean square of the momentum of the vibrations in a coherent vector is
`(∑ f_j² k_j)² + ∑ f_j² k_j²`. -/
theorem norm_sq_phononMomentum_coherent (h : M.IsCoherent (fun j => (f j : ℂ)) ψ) (i : ι) :
    ‖M.phononMomentum k i ψ‖ ^ 2
      = ((∑ j, f j ^ 2 * k j i) ^ 2 + ∑ j, f j ^ 2 * k j i ^ 2) * ‖ψ‖ ^ 2 := by
  have key : ∀ j l, ⟪M.adag j (M.a j ψ), M.adag l (M.a l ψ)⟫_ℂ
      = ((f j ^ 2 * f l ^ 2 + if j = l then f j ^ 2 else 0 : ℝ) : ℂ) * (‖ψ‖ : ℂ) ^ 2 := by
    intro j l
    have h1 : ⟪M.adag j ψ, M.adag l ψ⟫_ℂ
        = ((f j * f l : ℝ) : ℂ) * (‖ψ‖ : ℂ) ^ 2
          + (if j = l then (1 : ℂ) else 0) * (‖ψ‖ : ℂ) ^ 2 := by
      rw [M.inner_adag, M.a_adag, inner_add_right, M.inner_adag_right, h j, h l, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
      simp only [RCLike.ofReal_eq_complex_ofReal]
      push_cast
      ring
    rw [h j, h l, map_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, h1]
    split_ifs with hjl
    · subst hjl
      push_cast
      ring
    · push_cast
      ring
  have h2 : (‖M.phononMomentum k i ψ‖ : ℂ) ^ 2
      = ⟪M.phononMomentum k i ψ, M.phononMomentum k i ψ⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
  have h3 : (‖M.phononMomentum k i ψ‖ : ℂ) ^ 2
      = ((((∑ j, f j ^ 2 * k j i) ^ 2 + ∑ j, f j ^ 2 * k j i ^ 2) * ‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [h2, phononMomentum_apply, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal, key]
    have e : ∀ j, ∑ l, (k l i : ℂ) * ((k j i : ℂ)
          * (((f j ^ 2 * f l ^ 2 + if j = l then f j ^ 2 else 0 : ℝ) : ℂ) * (‖ψ‖ : ℂ) ^ 2))
        = (((f j ^ 2 * k j i) * (∑ l, f l ^ 2 * k l i) + f j ^ 2 * k j i ^ 2 : ℝ) : ℂ)
          * (‖ψ‖ : ℂ) ^ 2 := by
      intro j
      have h4 : (f j ^ 2 * k j i) * (∑ l, f l ^ 2 * k l i) + f j ^ 2 * k j i ^ 2
          = ∑ l, k l i * (k j i * (f j ^ 2 * f l ^ 2 + if j = l then f j ^ 2 else 0)) := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, Finset.mul_sum]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => by ring) (by ring)
      rw [h4, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      push_cast
      ring
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_mul, ← Complex.ofReal_sum,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← sq]
    push_cast
    ring
  exact_mod_cast h3

/-- **The energy of a coherent vector** with real amplitudes `f`, normalized:
`((P - ∑ f² k)² + ∑ f² k²)/(2m) + ∑ ω f² + 2 ∑ v f`. -/
theorem polaronEnergy_coherent (h : M.IsCoherent (fun j => (f j : ℂ)) ψ) (hψ : ‖ψ‖ = 1)
    (m : ℝ) (ω v : κ → ℝ) (P : EuclideanSpace ℝ ι) :
    M.polaronEnergy k m ω v P ψ
      = (‖P - ∑ j, f j ^ 2 • k j‖ ^ 2 + ∑ j, f j ^ 2 * ‖k j‖ ^ 2) / (2 * m)
        + ∑ j, ω j * f j ^ 2 + 2 * ∑ j, v j * f j := by
  have hi : ∀ i, ‖M.electronMomentum k P i ψ‖ ^ 2
      = (P i - ∑ j, f j ^ 2 * k j i) ^ 2 + ∑ j, f j ^ 2 * k j i ^ 2 := by
    intro i
    rw [electronMomentum_apply, @norm_sub_sq ℂ, norm_sq_phononMomentum_coherent h, hψ,
      inner_smul_left, Complex.conj_ofReal, inner_phononMomentum_coherent h, norm_smul,
      Complex.norm_real, hψ, Complex.ofReal_one, one_pow, mul_one, one_pow, mul_one, mul_one,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re, Real.norm_eq_abs, sq_abs]
    ring
  have hP : ‖P - ∑ j, f j ^ 2 • k j‖ ^ 2 = ∑ i, (P i - ∑ j, f j ^ 2 * k j i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hk : ∑ j, f j ^ 2 * ‖k j‖ ^ 2 = ∑ i, ∑ j, f j ^ 2 * k j i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  have ha : ∀ j, ‖M.a j ψ‖ ^ 2 = f j ^ 2 := fun j => by
    rw [h j, norm_smul, Complex.norm_real, hψ, mul_one, Real.norm_eq_abs, sq_abs]
  have hb : ∀ j, (⟪ψ, M.a j ψ⟫_ℂ).re = f j := fun j => by
    rw [h j, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
    simp
  simp only [polaronEnergy, hi, ha, hb, Finset.sum_add_distrib, hP, hk]

end BosonModes

variable {m : ℝ} {ω v : κ → ℝ}

/-- **The coherent vectors bound the lowest energy** of the polaron. -/
theorem polaronGroundEnergy_le_coherent (hm : 0 < m) (hω : ∀ j, 0 < ω j)
    (P : EuclideanSpace ℝ ι) (f : κ → ℝ) :
    polaronGroundEnergy m ω v k P
      ≤ (‖P - ∑ j, f j ^ 2 • k j‖ ^ 2 + ∑ j, f j ^ 2 * ‖k j‖ ^ 2) / (2 * m)
        + ∑ j, ω j * f j ^ 2 + 2 * ∑ j, v j * f j := by
  have h := polaronGroundEnergy_le (v := v) (k := k) (P := P) hm hω
    (norm_coherentVector (fun j => (f j : ℂ)))
  rwa [BosonModes.polaronEnergy_coherent (isCoherent_coherentVector _)
    (norm_coherentVector _)] at h

/-- **The bound of Lee, Low and Pines** at `P = 0`, for modes that are symmetric under `k → -k`
(a symmetry `σ` of the set of modes reverses the wave vector and keeps frequency and coupling):
`E(0) ≤ -∑ v²/(ω + k²/(2m))`. -/
theorem polaronGroundEnergy_zero_le (hm : 0 < m) (hω : ∀ j, 0 < ω j) (σ : κ ≃ κ)
    (hk : ∀ j, k (σ j) = -k j) (hωσ : ∀ j, ω (σ j) = ω j) (hv : ∀ j, v (σ j) = v j) :
    polaronGroundEnergy m ω v k 0 ≤ -∑ j, v j ^ 2 / (ω j + ‖k j‖ ^ 2 / (2 * m)) := by
  set d : κ → ℝ := fun j => ω j + ‖k j‖ ^ 2 / (2 * m) with hd
  have hd0 : ∀ j, 0 < d j := fun j =>
    add_pos_of_pos_of_nonneg (hω j) (div_nonneg (sq_nonneg _) (by positivity))
  set f : κ → ℝ := fun j => -(v j / d j) with hf
  have hfσ : ∀ j, f (σ j) = f j := fun j => by
    simp only [hf, hd, hv, hωσ, hk, norm_neg]
  have h0 : ∑ j, f j ^ 2 • k j = 0 := by
    have h : ∑ j, f j ^ 2 • k j = -∑ j, f j ^ 2 • k j := by
      conv_lhs => rw [← Equiv.sum_comp σ]
      simp only [hfσ, hk, smul_neg, Finset.sum_neg_distrib]
    have h2 : (2 : ℝ) • ∑ j, f j ^ 2 • k j = 0 := by
      rw [two_smul]
      nth_rw 2 [h]
      rw [add_neg_cancel]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  refine (polaronGroundEnergy_le_coherent hm hω 0 f).trans_eq ?_
  rw [h0, sub_zero, norm_zero, zero_pow two_ne_zero, zero_add, Finset.sum_div,
    ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := (hd0 j).ne'
  have h2 : f j ^ 2 * ‖k j‖ ^ 2 / (2 * m) + ω j * f j ^ 2 = d j * f j ^ 2 := by
    simp only [hd]
    ring
  rw [h2]
  simp only [hf]
  change d j * (-(v j / d j)) ^ 2 + 2 * (v j * -(v j / d j)) = -(v j ^ 2 / d j)
  field_simp
  ring

end PhysicsMath.CondensedMatter.ElectronPhonon
