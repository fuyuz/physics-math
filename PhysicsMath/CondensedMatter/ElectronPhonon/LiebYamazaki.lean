module

public import PhysicsMath.CondensedMatter.ElectronPhonon.Polaron

/-!
# A lower bound that survives the modes of short wavelength (Lieb and Yamazaki)

The bound `H(P) ≥ -∑ v²/ω` becomes worse with every mode that is added, and for Fröhlich's coupling
it diverges when the wavelengths become arbitrarily short. Lieb and Yamazaki use that the coupling
of the modes of short wavelength is a commutator with the momentum of the electron,
`k_j² a_j = ∑_i k_{ji} [p_i, a_j]` with `p = P - K`, so that it is bounded by the kinetic energy.

For every set `S` of modes such that `ω_j > 0` for `j ∈ S`, and `k_j ≠ 0` and `8 m C ≤ ω_j` for
`j ∉ S`, where
`C = ∑_{j ∉ S} v_j²/k_j²`:

`H(P) ≥ -∑_{j ∈ S} v_j²/ω_j - 4 m C`.

The statement holds for every `P` and on every realization of the modes.

## Physical input
Fröhlich's Hamiltonian at total momentum `P` (`Polaron.lean`), for finitely many modes. No new
postulate. `ħ = 1`.

## Main results
- `BosonModes.lieb_yamazaki`: **the lower bound**

## References
- E. H. Lieb, K. Yamazaki, *Ground-State Energy and Effective Mass of the Polaron*,
  Phys. Rev. 111, 728 (1958)
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.CondensedMatter.ElectronPhonon

namespace BosonModes

variable {κ ι D : Type*} [DecidableEq κ] [Fintype κ] [NormedAddCommGroup D]
  [InnerProductSpace ℂ D] (M : BosonModes κ D) (k : κ → EuclideanSpace ℝ ι)

omit [Fintype κ] in
/-- `‖∑ c_j a_j ψ‖² ≤ (∑ c²) (∑ ‖a_j ψ‖²)`. -/
private theorem norm_sq_sum_a_le (s : Finset κ) (c : κ → ℝ) (ψ : D) :
    ‖∑ j ∈ s, (c j : ℂ) • M.a j ψ‖ ^ 2 ≤ (∑ j ∈ s, c j ^ 2) * ∑ j ∈ s, ‖M.a j ψ‖ ^ 2 := by
  have h : ‖∑ j ∈ s, (c j : ℂ) • M.a j ψ‖ ≤ ∑ j ∈ s, |c j| * ‖M.a j ψ‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans_eq ?_
  simp only [sq_abs]

omit [Fintype κ] in
/-- `‖∑ c_j a†_j ψ‖² = ‖∑ c_j a_j ψ‖² + (∑ c²) ‖ψ‖²` for real `c`. -/
private theorem norm_sq_sum_adag (s : Finset κ) (c : κ → ℝ) (ψ : D) :
    ‖∑ j ∈ s, (c j : ℂ) • M.adag j ψ‖ ^ 2
      = ‖∑ j ∈ s, (c j : ℂ) • M.a j ψ‖ ^ 2 + (∑ j ∈ s, c j ^ 2) * ‖ψ‖ ^ 2 := by
  set A : D → D := fun χ => ∑ j ∈ s, (c j : ℂ) • M.a j χ with hA
  set A' : D → D := fun χ => ∑ j ∈ s, (c j : ℂ) • M.adag j χ with hA'
  have hadj : ∀ φ χ, ⟪A' φ, χ⟫_ℂ = ⟪φ, A χ⟫_ℂ := by
    intro φ χ
    simp only [hA, hA', sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, M.inner_adag]
  have hadj' : ∀ φ χ, ⟪χ, A' φ⟫_ℂ = ⟪A χ, φ⟫_ℂ := by
    intro φ χ
    rw [← inner_conj_symm, hadj, inner_conj_symm]
  have hcomm : A (A' ψ) = A' (A ψ) + ((∑ j ∈ s, c j ^ 2 : ℝ) : ℂ) • ψ := by
    have h : ∀ j ∈ s, (c j : ℂ) • M.a j (A' ψ)
        = ∑ l ∈ s, (c l : ℂ) • M.adag l ((c j : ℂ) • M.a j ψ) + (c j : ℂ) ^ 2 • ψ := by
      intro j hj
      have h1 : ∀ l, (c j : ℂ) • M.a j ((c l : ℂ) • M.adag l ψ)
          = (c l : ℂ) • M.adag l ((c j : ℂ) • M.a j ψ)
            + (if j = l then (c j : ℂ) ^ 2 • ψ else 0) := by
        intro l
        rw [map_smul, M.a_adag, map_smul]
        split_ifs with hjl
        · subst hjl
          module
        · module
      simp only [hA', map_sum, Finset.smul_sum, h1, Finset.sum_add_distrib, Finset.sum_ite_eq, hj,
        ite_true]
    have e : A (A' ψ) = ∑ j ∈ s, (c j : ℂ) • M.a j (A' ψ) := rfl
    have e' : A' (A ψ) = ∑ l ∈ s, ∑ j ∈ s, (c l : ℂ) • M.adag l ((c j : ℂ) • M.a j ψ) := by
      simp only [hA, hA', map_sum, Finset.smul_sum]
    rw [e, Finset.sum_congr rfl h, Finset.sum_add_distrib, e', Finset.sum_comm, Complex.ofReal_sum,
      Finset.sum_smul]
    simp only [Complex.ofReal_pow]
  change ‖A' ψ‖ ^ 2 = ‖A ψ‖ ^ 2 + _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ) (A ψ),
    norm_sq_eq_re_inner (𝕜 := ℂ) ψ, hadj, hcomm, inner_add_right, inner_smul_right, map_add,
    hadj', RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_ofReal_mul,
    RCLike.re_to_complex]

omit [DecidableEq κ] [Fintype κ] in
/-- The part of the energy of one mode with `ω > 0` is at least `-(v²/ω) ‖ψ‖²`. -/
private theorem neg_sq_div_mul_le (a ψ : D) {ω : ℝ} (h0 : 0 < ω) (v : ℝ) :
    -(v ^ 2 / ω) * ‖ψ‖ ^ 2 ≤ ω * ‖a‖ ^ 2 + 2 * (v * (⟪ψ, a⟫_ℂ).re) := by
  have h1 : -(‖ψ‖ * ‖a‖) ≤ (⟪ψ, a⟫_ℂ).re ∧
      (⟪ψ, a⟫_ℂ).re ≤ ‖ψ‖ * ‖a‖ := by
    have h := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) ψ a)
    exact abs_le.1 h
  have h2 : -(|v| * ‖ψ‖ * ‖a‖) ≤ v * (⟪ψ, a⟫_ℂ).re := by
    have h := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) ψ a)
    have h' := mul_le_mul_of_nonneg_left h (abs_nonneg v)
    rw [← abs_mul, ← mul_assoc] at h'
    exact (abs_le.1 h').1
  have h3 : 0 ≤ (ω * ‖a‖ - |v| * ‖ψ‖) ^ 2 / ω := div_nonneg (sq_nonneg _) h0.le
  have h4 : (ω * ‖a‖ - |v| * ‖ψ‖) ^ 2 / ω
      = ω * ‖a‖ ^ 2 - 2 * (|v| * ‖ψ‖ * ‖a‖) + v ^ 2 / ω * ‖ψ‖ ^ 2 := by
    have := h0.ne'
    rw [← sq_abs v]
    field_simp
    ring
  linarith

variable [Fintype ι]

omit [Fintype ι] in
/-- The momentum of the electron and `a_j - a†_j`: the commutator with the momentum of the
phonons gives the real part of `⟨ψ, a_j ψ⟩`. -/
private theorem re_inner_electronMomentum_a_sub_adag (P : EuclideanSpace ℝ ι) (ψ : D) (j : κ)
    (i : ι) :
    (⟪M.electronMomentum k P i ψ, M.a j ψ - M.adag j ψ⟫_ℂ).re = k j i * (⟪ψ, M.a j ψ⟫_ℂ).re := by
  set p : ι → D := fun i => M.electronMomentum k P i ψ with hp
  change (⟪p i, M.a j ψ - M.adag j ψ⟫_ℂ).re = _
  have h1 : ⟪p i, M.a j ψ⟫_ℂ = ⟪ψ, M.electronMomentum k P i (M.a j ψ)⟫_ℂ := by
    rw [hp, M.inner_electronMomentum]
  have h2 : M.electronMomentum k P i (M.a j ψ)
      = M.a j (p i) + (k j i : ℂ) • M.a j ψ := by
    rw [hp]
    simp only [electronMomentum_apply, map_sub, map_smul]
    rw [phononMomentum_a]
    module
  have h3 : M.electronMomentum k P i (M.adag j ψ)
      = M.adag j (p i) - (k j i : ℂ) • M.adag j ψ := by
    rw [hp]
    simp only [electronMomentum_apply, map_sub, map_smul]
    rw [phononMomentum_adag]
    module
  have h4 : ⟪p i, M.adag j ψ⟫_ℂ = ⟪ψ, M.electronMomentum k P i (M.adag j ψ)⟫_ℂ := by
    rw [hp, M.inner_electronMomentum]
  have h5 : ⟪ψ, M.a j (p i)⟫_ℂ = conj ⟪p i, M.adag j ψ⟫_ℂ := by
    rw [inner_conj_symm, ← M.inner_adag]
  have h6 : ⟪ψ, M.adag j (p i)⟫_ℂ = conj ⟪p i, M.a j ψ⟫_ℂ := by
    rw [inner_conj_symm, M.inner_adag_right]
  have h7 : ⟪ψ, M.adag j ψ⟫_ℂ = conj ⟪ψ, M.a j ψ⟫_ℂ := by
    rw [inner_conj_symm, M.inner_adag_right]
  have e1 : ⟪p i, M.a j ψ⟫_ℂ
      = conj ⟪p i, M.adag j ψ⟫_ℂ + (k j i : ℂ) * ⟪ψ, M.a j ψ⟫_ℂ := by
    rw [h1, h2, inner_add_right, inner_smul_right, h5]
  have h8 := congrArg Complex.re e1
  simp only [Complex.add_re, Complex.conj_re, Complex.re_ofReal_mul] at h8
  rw [inner_sub_right, Complex.sub_re, h8]
  ring

/-- The coupling to modes with `k_j ≠ 0` is bounded by the kinetic energy of the electron and the
number of quanta in these modes. -/
private theorem neg_kinetic_sub_le_coupling {m : ℝ} (hm : 0 < m) (v : κ → ℝ) (T : Finset κ)
    (hk : ∀ j ∈ T, k j ≠ 0) (P : EuclideanSpace ℝ ι) (ψ : D) :
    -((∑ i, ‖M.electronMomentum k P i ψ‖ ^ 2) / (2 * m))
        - 8 * m * (∑ j ∈ T, v j ^ 2 / ‖k j‖ ^ 2) * (∑ j ∈ T, ‖M.a j ψ‖ ^ 2)
        - 4 * m * (∑ j ∈ T, v j ^ 2 / ‖k j‖ ^ 2) * ‖ψ‖ ^ 2
      ≤ 2 * ∑ j ∈ T, v j * (⟪ψ, M.a j ψ⟫_ℂ).re := by
  set c : ι → κ → ℝ := fun i j => v j * k j i / ‖k j‖ ^ 2 with hc
  set C : ℝ := ∑ j ∈ T, v j ^ 2 / ‖k j‖ ^ 2 with hCdef
  set N : ℝ := ∑ j ∈ T, ‖M.a j ψ‖ ^ 2 with hN
  set p : ι → D := fun i => M.electronMomentum k P i ψ with hp
  set B : ι → D := fun i => ∑ j ∈ T, (c i j : ℂ) • M.a j ψ - ∑ j ∈ T, (c i j : ℂ) • M.adag j ψ
    with hB
  have hkne : ∀ j ∈ T, ‖k j‖ ^ 2 ≠ 0 := fun j hj =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 (hk j hj))
  have hck : ∀ j ∈ T, ∑ i, c i j * k j i = v j := by
    intro j hj
    have h := hkne j hj
    have e : ∑ i, c i j * k j i = v j / ‖k j‖ ^ 2 * ∑ i, k j i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hc]
      ring
    rw [e, ← EuclideanSpace.real_norm_sq_eq, div_mul_cancel₀ _ h]
  have hcC : ∑ i, ∑ j ∈ T, c i j ^ 2 = C := by
    rw [Finset.sum_comm, hCdef]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := hkne j hj
    have e : ∑ i, c i j ^ 2 = v j ^ 2 / (‖k j‖ ^ 2) ^ 2 * ∑ i, k j i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hc]
      ring
    rw [e, ← EuclideanSpace.real_norm_sq_eq]
    field_simp
  have hcoupling : ∑ i, 2 * (⟪p i, B i⟫_ℂ).re = 2 * ∑ j ∈ T, v j * (⟪ψ, M.a j ψ⟫_ℂ).re := by
    have hBi : ∀ i, B i = ∑ j ∈ T, (c i j : ℂ) • (M.a j ψ - M.adag j ψ) := by
      intro i
      simp only [hB, smul_sub, Finset.sum_sub_distrib]
    have h : ∀ i, 2 * (⟪p i, B i⟫_ℂ).re
        = ∑ j ∈ T, c i j * k j i * (2 * (⟪ψ, M.a j ψ⟫_ℂ).re) := by
      intro i
      rw [hBi, inner_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, Complex.re_ofReal_mul]
      linear_combination 2 * c i j * M.re_inner_electronMomentum_a_sub_adag k P ψ j i
    simp only [h]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_mul, hck j hj]
    ring
  -- estimate of the coupling by the kinetic energy and the number of quanta
  have hBsq : ∀ i, ‖B i‖ ^ 2 ≤ 4 * (∑ j ∈ T, c i j ^ 2) * N
      + 2 * (∑ j ∈ T, c i j ^ 2) * ‖ψ‖ ^ 2 := by
    intro i
    have h1 := norm_sq_sum_a_le M T (c i) ψ
    have h2 := norm_sq_sum_adag M T (c i) ψ
    have h3 : ‖B i‖ ^ 2 ≤ 2 * ‖∑ j ∈ T, (c i j : ℂ) • M.a j ψ‖ ^ 2
        + 2 * ‖∑ j ∈ T, (c i j : ℂ) • M.adag j ψ‖ ^ 2 := by
      have h4 := parallelogram_law_with_norm ℂ (∑ j ∈ T, (c i j : ℂ) • M.a j ψ)
        (∑ j ∈ T, (c i j : ℂ) • M.adag j ψ)
      have h5 := sq_nonneg ‖∑ j ∈ T, (c i j : ℂ) • M.a j ψ
        + ∑ j ∈ T, (c i j : ℂ) • M.adag j ψ‖
      simp only [hB]
      linarith
    rw [h2] at h3
    linarith
  have hyoung : ∀ i, -(‖p i‖ ^ 2 / (2 * m)) - 2 * m * ‖B i‖ ^ 2 ≤ 2 * (⟪p i, B i⟫_ℂ).re := by
    intro i
    have h1 := sq_nonneg ‖p i + ((2 * m : ℝ) : ℂ) • B i‖
    rw [@norm_add_sq ℂ, inner_smul_right, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), RCLike.re_to_complex, Complex.re_ofReal_mul] at h1
    have h2 : 0 ≤ (‖p i‖ ^ 2 + 2 * (2 * m * (⟪p i, B i⟫_ℂ).re) + (2 * m * ‖B i‖) ^ 2)
        / (2 * m) := div_nonneg h1 (by positivity)
    have h3 : (‖p i‖ ^ 2 + 2 * (2 * m * (⟪p i, B i⟫_ℂ).re) + (2 * m * ‖B i‖) ^ 2) / (2 * m)
        = ‖p i‖ ^ 2 / (2 * m) + 2 * (⟪p i, B i⟫_ℂ).re + 2 * m * ‖B i‖ ^ 2 := by
      have := hm.ne'
      field_simp
    linarith
  change -((∑ i, ‖p i‖ ^ 2) / (2 * m)) - 8 * m * C * N - 4 * m * C * ‖ψ‖ ^ 2
    ≤ 2 * ∑ j ∈ T, v j * (⟪ψ, M.a j ψ⟫_ℂ).re
  rw [← hcoupling]
  refine le_trans ?_ (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    (show -(‖p i‖ ^ 2 / (2 * m)) - 2 * m * (4 * (∑ j ∈ T, c i j ^ 2) * N
        + 2 * (∑ j ∈ T, c i j ^ 2) * ‖ψ‖ ^ 2) ≤ 2 * (⟪p i, B i⟫_ℂ).re from
      le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (hBsq i) (by positivity)) _)
        (hyoung i)))
  refine le_of_eq ?_
  have e : ∀ i, -(‖p i‖ ^ 2 / (2 * m)) - 2 * m * (4 * (∑ j ∈ T, c i j ^ 2) * N
        + 2 * (∑ j ∈ T, c i j ^ 2) * ‖ψ‖ ^ 2)
      = -(‖p i‖ ^ 2 / (2 * m)) - 8 * m * (∑ j ∈ T, c i j ^ 2) * N
        - 4 * m * (∑ j ∈ T, c i j ^ 2) * ‖ψ‖ ^ 2 := fun i => by ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, ← Finset.mul_sum, hcC]

/-- **The bound of Lieb and Yamazaki.** For every set `S` of modes with `ω_j > 0` such that the other
modes have `k_j ≠ 0` and `8 m C ≤ ω_j`, where `C = ∑_{j ∉ S} v_j²/k_j²`, the energy at any
total momentum is at least `-∑_{j ∈ S} v_j²/ω_j - 4 m C`. -/
theorem lieb_yamazaki {m : ℝ} (hm : 0 < m) {ω v : κ → ℝ} (S : Finset κ) (hS : ∀ j ∈ S, 0 < ω j)
    (hk : ∀ j ∉ S, k j ≠ 0) (hC : ∀ j ∉ S, 8 * m * (∑ l ∈ Sᶜ, v l ^ 2 / ‖k l‖ ^ 2) ≤ ω j)
    (P : EuclideanSpace ℝ ι) (ψ : D) :
    -(∑ j ∈ S, v j ^ 2 / ω j + 4 * m * ∑ j ∈ Sᶜ, v j ^ 2 / ‖k j‖ ^ 2) * ‖ψ‖ ^ 2
      ≤ M.polaronEnergy k m ω v P ψ := by
  set C : ℝ := ∑ j ∈ Sᶜ, v j ^ 2 / ‖k j‖ ^ 2 with hCdef
  set N : ℝ := ∑ j ∈ Sᶜ, ‖M.a j ψ‖ ^ 2 with hN
  set p : ι → D := fun i => M.electronMomentum k P i ψ with hp
  -- the coupling to the modes outside `S`
  have hkin : -((∑ i, ‖p i‖ ^ 2) / (2 * m)) - 8 * m * C * N - 4 * m * C * ‖ψ‖ ^ 2
      ≤ 2 * ∑ j ∈ Sᶜ, v j * (⟪ψ, M.a j ψ⟫_ℂ).re :=
    M.neg_kinetic_sub_le_coupling k hm v Sᶜ (fun j hj => hk j (Finset.mem_compl.1 hj)) P ψ
  -- the modes in `S`
  have hSpart : -(∑ j ∈ S, v j ^ 2 / ω j) * ‖ψ‖ ^ 2
      ≤ ∑ j ∈ S, (ω j * ‖M.a j ψ‖ ^ 2 + 2 * (v j * (⟪ψ, M.a j ψ⟫_ℂ).re)) := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← neg_mul]
    exact neg_sq_div_mul_le _ _ (hS j hj) _
  -- the number of quanta outside `S`
  have hNpart : 8 * m * C * N ≤ ∑ j ∈ Sᶜ, ω j * ‖M.a j ψ‖ ^ 2 := by
    rw [hN, Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (hC j (Finset.mem_compl.1 hj)) (sq_nonneg _)
  have hsplit : ∑ j, ω j * ‖M.a j ψ‖ ^ 2 + 2 * ∑ j, v j * (⟪ψ, M.a j ψ⟫_ℂ).re
      = ∑ j ∈ S, (ω j * ‖M.a j ψ‖ ^ 2 + 2 * (v j * (⟪ψ, M.a j ψ⟫_ℂ).re))
        + ∑ j ∈ Sᶜ, ω j * ‖M.a j ψ‖ ^ 2 + 2 * ∑ j ∈ Sᶜ, v j * (⟪ψ, M.a j ψ⟫_ℂ).re := by
    rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S
      (fun j => v j * (⟪ψ, M.a j ψ⟫_ℂ).re), Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [polaronEnergy]
  change _ ≤ (∑ i, ‖p i‖ ^ 2) / (2 * m) + _ + _
  linarith

end BosonModes

end PhysicsMath.CondensedMatter.ElectronPhonon
