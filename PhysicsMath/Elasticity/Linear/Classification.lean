module

public import Mathlib.Analysis.Matrix.Spectrum
public import PhysicsMath.Elasticity.Linear.Postulates

/-!
# The strain energy of an isotropic body

The three assumptions on `W` leave two constants: the Lamé coefficients.

## Physical assumptions
- `IsQuadraticEnergy`, `IsRotationFree` and `IsIsotropicEnergy` (from `Postulates.lean`).

## Main results
- `energy_iff_exists_hookeEnergy`: the three assumptions hold if and only if
  `W G = lam/2 (tr ε)² + mu tr (ε²)` for some `lam`, `mu`
- `hookeEnergy_injective`: `lam` and `mu` are unique

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §4
-/

@[expose] public section

open scoped Matrix

namespace PhysicsMath.Elasticity.Linear

variable {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}

/-- Adding an antisymmetric matrix does not change the strain. -/
theorem strain_add_antisymm (G : Matrix (Fin 3) (Fin 3) ℝ) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = -A) : strain (G + A) = strain G := by
  rw [strain, strain, Matrix.transpose_add, hA]
  congr 1
  abel

/-- The strain of a rotated gradient is the rotated strain. -/
theorem strain_conj (R G : Matrix (Fin 3) (Fin 3) ℝ) :
    strain (R * G * Rᵀ) = R * strain G * Rᵀ := by
  simp only [strain, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

theorem trace_conj {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1)
    (M : Matrix (Fin 3) (Fin 3) ℝ) : (R * M * Rᵀ).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, hR, Matrix.one_mul]

theorem isQuadraticEnergy_hookeEnergy (lam mu : ℝ) : IsQuadraticEnergy (hookeEnergy lam mu) := by
  refine ⟨LinearMap.mk₂ ℝ (fun G H => lam / 2 * ((strain G).trace * (strain H).trace)
      + mu * (strain G * strain H).trace) ?_ ?_ ?_ ?_, fun G => ?_⟩
  · intro G₁ G₂ H
    simp only [strain, Matrix.transpose_add, Matrix.trace_add, Matrix.trace_smul,
      Matrix.add_mul, Matrix.smul_mul, smul_add, smul_eq_mul]
    ring
  · intro c G H
    simp only [strain, Matrix.transpose_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.add_mul, Matrix.smul_mul, smul_add, smul_eq_mul]
    ring
  · intro G H₁ H₂
    simp only [strain, Matrix.transpose_add, Matrix.trace_add, Matrix.trace_smul,
      Matrix.mul_add, Matrix.mul_smul, smul_add, smul_eq_mul]
    ring
  · intro c G H
    simp only [strain, Matrix.transpose_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.mul_add, Matrix.mul_smul, smul_add, smul_eq_mul]
    ring
  · simp only [hookeEnergy, LinearMap.mk₂_apply, sq]

theorem isRotationFree_hookeEnergy (lam mu : ℝ) : IsRotationFree (hookeEnergy lam mu) := by
  intro G A hA
  rw [hookeEnergy, hookeEnergy, strain_add_antisymm G hA]

theorem isIsotropicEnergy_hookeEnergy (lam mu : ℝ) : IsIsotropicEnergy (hookeEnergy lam mu) := by
  intro R hR _ G
  have hsq : R * strain G * Rᵀ * (R * strain G * Rᵀ) = R * (strain G * strain G) * Rᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rᵀ R, hR, Matrix.one_mul]
  rw [hookeEnergy, hookeEnergy, strain_conj, hsq, trace_conj hR, trace_conj hR]

/-- A rotation-free energy depends on the gradient only through the strain. -/
theorem IsRotationFree.apply_strain (h : IsRotationFree W) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    W (strain G) = W G := by
  have hA : (strain G - G)ᵀ = -(strain G - G) := by
    rw [Matrix.transpose_sub, (isSymm_strain G).eq]
    ext i j
    simp only [strain, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  simpa using h G (strain G - G) hA

/-- A symmetric matrix is diagonal in a suitably rotated frame. -/
theorem exists_rotation_diagonal {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) :
    ∃ (R : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ),
      Rᵀ * R = 1 ∧ R.det = 1 ∧ S = R * Matrix.diagonal d * Rᵀ := by
  have hH : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) with hU
  have hUU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hspec : S = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    rfl
  have hdet : U.det * U.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hUU
  rcases mul_self_eq_one_iff.1 hdet with h | h
  · exact ⟨U, hH.eigenvalues, hUU, h, hspec⟩
  · refine ⟨-U, hH.eigenvalues, by simpa using hUU, ?_, by simpa using hspec⟩
    rw [Matrix.det_neg, h]
    norm_num

/-- An isotropic quadratic energy of a diagonal strain is symmetric in the three principal
strains, so it has only two coefficients. -/
theorem exists_diagonal_energy (hq : IsQuadraticEnergy W) (hi : IsIsotropicEnergy W) :
    ∃ a c : ℝ, ∀ d : Fin 3 → ℝ, W (Matrix.diagonal d)
      = a * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) + 2 * c * (d 0 * d 1 + d 0 * d 2 + d 1 * d 2) := by
  obtain ⟨B, hB⟩ := hq
  -- the cyclic permutation of the axes
  have hcyc : ∀ x y z : ℝ, W (Matrix.diagonal ![y, z, x]) = W (Matrix.diagonal ![x, y, z]) := by
    intro x y z
    have h := hi !![0, 1, 0; 0, 0, 1; 1, 0, 0]
      (by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
      (by simp [Matrix.det_fin_three]) (Matrix.diagonal ![x, y, z])
    rw [← h]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.vecMul_diagonal]
  -- the exchange of the first two axes, with the third reversed to keep the orientation
  have hswap : ∀ x y z : ℝ, W (Matrix.diagonal ![y, x, z]) = W (Matrix.diagonal ![x, y, z]) := by
    intro x y z
    have h := hi !![0, 1, 0; 1, 0, 0; 0, 0, -1]
      (by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
      (by simp [Matrix.det_fin_three]) (Matrix.diagonal ![x, y, z])
    rw [← h]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.vecMul_diagonal]
  set e : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun i => Matrix.diagonal (Pi.single i 1) with he
  have hexp : ∀ x y z : ℝ, W (Matrix.diagonal ![x, y, z])
      = x ^ 2 * B (e 0) (e 0) + y ^ 2 * B (e 1) (e 1) + z ^ 2 * B (e 2) (e 2)
        + x * y * (B (e 0) (e 1) + B (e 1) (e 0)) + x * z * (B (e 0) (e 2) + B (e 2) (e 0))
        + y * z * (B (e 1) (e 2) + B (e 2) (e 1)) := by
    intro x y z
    have hd : Matrix.diagonal ![x, y, z] = x • e 0 + y • e 1 + z • e 2 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [he]
    rw [hB, hd]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have h1 : B (e 1) (e 1) = B (e 0) (e 0) := by
    have := hswap 1 0 0
    rw [hexp, hexp] at this
    linear_combination this
  have h2 : B (e 2) (e 2) = B (e 0) (e 0) := by
    have := hcyc 0 0 1
    rw [hexp, hexp] at this
    linear_combination h1 - this
  have h02 : B (e 0) (e 2) + B (e 2) (e 0) = B (e 0) (e 1) + B (e 1) (e 0) := by
    have := hcyc 1 1 0
    rw [hexp, hexp] at this
    linear_combination this + h1 - h2
  have h12 : B (e 1) (e 2) + B (e 2) (e 1) = B (e 0) (e 1) + B (e 1) (e 0) := by
    have := hcyc 1 0 1
    rw [hexp, hexp] at this
    linear_combination this - h1 + h02
  refine ⟨B (e 0) (e 0), (B (e 0) (e 1) + B (e 1) (e 0)) / 2, fun d => ?_⟩
  have hd : d = ![d 0, d 1, d 2] := by
    ext i
    fin_cases i <;> rfl
  conv_lhs => rw [hd]
  rw [hexp, h1, h2, h02, h12]
  ring

/-- **Strain energy of an isotropic body**: the three assumptions give
`W G = lam/2 (tr ε)² + mu tr (ε²)`. -/
theorem exists_hookeEnergy (hq : IsQuadraticEnergy W) (hr : IsRotationFree W)
    (hi : IsIsotropicEnergy W) : ∃ lam mu : ℝ, ∀ G, W G = hookeEnergy lam mu G := by
  obtain ⟨a, c, h⟩ := exists_diagonal_energy hq hi
  refine ⟨2 * c, a - c, fun G => ?_⟩
  obtain ⟨R, d, hR, hdet, hS⟩ := exists_rotation_diagonal (isSymm_strain G)
  have htr : (strain G).trace = d 0 + d 1 + d 2 := by
    rw [hS, trace_conj hR, Matrix.trace_diagonal, Fin.sum_univ_three]
  have htr2 : (strain G * strain G).trace = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := by
    have hsq : strain G * strain G
        = R * (Matrix.diagonal d * Matrix.diagonal d) * Rᵀ := by
      rw [hS]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Rᵀ R, hR, Matrix.one_mul]
    rw [hsq, trace_conj hR, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fin.sum_univ_three]
    ring
  rw [← hr.apply_strain G, hookeEnergy, htr, htr2]
  conv_lhs => rw [hS]
  rw [hi R hR hdet, h]
  ring

/-- The three assumptions on the strain energy hold if and only if
`W G = lam/2 (tr ε)² + mu tr (ε²)` with `ε = (G + Gᵀ)/2`. -/
theorem energy_iff_exists_hookeEnergy :
    (IsQuadraticEnergy W ∧ IsRotationFree W ∧ IsIsotropicEnergy W) ↔
      ∃ lam mu : ℝ, ∀ G, W G
        = lam / 2 * (strain G).trace ^ 2 + mu * (strain G * strain G).trace := by
  constructor
  · rintro ⟨hq, hr, hi⟩
    exact exists_hookeEnergy hq hr hi
  · rintro ⟨lam, mu, h⟩
    obtain rfl : W = hookeEnergy lam mu := funext h
    exact ⟨isQuadraticEnergy_hookeEnergy lam mu, isRotationFree_hookeEnergy lam mu,
      isIsotropicEnergy_hookeEnergy lam mu⟩

/-- The Lamé coefficients are determined by the energy. -/
theorem hookeEnergy_injective {lam mu lam' mu' : ℝ}
    (h : ∀ G, hookeEnergy lam mu G = hookeEnergy lam' mu' G) : lam = lam' ∧ mu = mu' := by
  have key : ∀ l m : ℝ, hookeEnergy l m !![0, 1, 0; 0, 0, 0; 0, 0, 0] = m / 2 ∧
      hookeEnergy l m !![1, 0, 0; 0, 0, 0; 0, 0, 0] = l / 2 + m := by
    intro l m
    constructor
    all_goals
      simp only [hookeEnergy, strain, Matrix.trace_fin_three, Matrix.mul_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_three]
      simp
      ring
  have h1 := h !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  have h2 := h !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  rw [(key lam mu).1, (key lam' mu').1] at h1
  rw [(key lam mu).2, (key lam' mu').2] at h2
  constructor <;> linarith

/-- Under the three assumptions there is exactly one pair of Lamé coefficients. -/
theorem existsUnique_hookeEnergy (hq : IsQuadraticEnergy W) (hr : IsRotationFree W)
    (hi : IsIsotropicEnergy W) : ∃! p : ℝ × ℝ, ∀ G, W G = hookeEnergy p.1 p.2 G := by
  obtain ⟨lam, mu, h⟩ := exists_hookeEnergy hq hr hi
  refine ⟨(lam, mu), h, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := hookeEnergy_injective fun G => (hp G).symm.trans (h G)
  exact Prod.ext h1 h2

end PhysicsMath.Elasticity.Linear
