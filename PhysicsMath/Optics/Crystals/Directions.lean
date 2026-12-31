module

public import Mathlib.Analysis.Matrix.PosDef
public import PhysicsMath.Mathematics.DiagonalizingFrame
public import PhysicsMath.Optics.Crystals.Basic

/-!
# The two waves in every direction of a crystal

For a real symmetric positive definite permittivity `ε` and every direction `s` there are two
waves. Their displacements `D` are orthogonal to each other and to `s`, and each is an eigenvector
of the projection of `ε⁻¹` to the plane orthogonal to `s`, with the eigenvalue `n⁻²`.

## Physical assumptions
Those of `Crystals/Basic.lean` with `D = εE`.

Not covered: the direction of the rays in a general crystal and refraction at its surface.

## Main results
- `exists_two_crystalWaves`: two values of `n²` (possibly equal) with orthogonal `D`
- `sq_eq_of_isCrystalWave`: there are no other values

## References
- M. Born, E. Wolf, *Principles of Optics*, 7th ed., Cambridge University Press (1999)
- L. D. Landau, E. M. Lifshitz, *Electrodynamics of Continuous Media* (Course of Theoretical
  Physics, vol. 8)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics Matrix

namespace PhysicsMath.Optics.Crystals

variable {ε : Matrix (Fin 3) (Fin 3) ℝ} {s : Fin 3 → ℝ}

/-- A wave in a crystal with `D = d`: `e = ε⁻¹d` and `n²(e - (s·e)s) = d`. -/
private theorem isCrystalWave_of_eigen (hε : ε.PosDef) {n m : ℝ} {d : Fin 3 → ℝ}
    (hn : n ^ 2 * m = 1) (h : ε⁻¹ *ᵥ d - (s ⬝ᵥ (ε⁻¹ *ᵥ d)) • s = m • d) :
    IsCrystalWave ε s n (complexVector (ε⁻¹ *ᵥ d)) ∧ ε *ᵥ (ε⁻¹ *ᵥ d) = d := by
  have hd : ε *ᵥ (ε⁻¹ *ᵥ d) = d := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hε.isUnit),
      one_mulVec]
  refine ⟨?_, hd⟩
  have hr : n ^ 2 • (ε⁻¹ *ᵥ d - (s ⬝ᵥ (ε⁻¹ *ᵥ d)) • s) = d := by
    rw [h, smul_smul, hn, one_smul]
  rw [IsCrystalWave, displacement_complexVector, hd, complexVector_dotProduct]
  conv_rhs => rw [← hr]
  funext i
  simp [complexVector]

/-- **For every direction there are two waves**, with real indices `n₁, n₂` (possibly equal) and
displacements `D = εE` that are orthogonal to each other and to the direction `s`. -/
theorem exists_two_crystalWaves (hε : ε.PosDef) (hs : s ⬝ᵥ s = 1) :
    ∃ (n₁ n₂ : ℝ) (e₁ e₂ : Fin 3 → ℝ), 0 < n₁ ∧ 0 < n₂ ∧
      IsCrystalWave ε s n₁ (complexVector e₁) ∧ IsCrystalWave ε s n₂ (complexVector e₂) ∧
      ε *ᵥ e₁ ≠ 0 ∧ ε *ᵥ e₂ ≠ 0 ∧ (ε *ᵥ e₁) ⬝ᵥ (ε *ᵥ e₂) = 0 ∧
      s ⬝ᵥ (ε *ᵥ e₁) = 0 ∧ s ⬝ᵥ (ε *ᵥ e₂) = 0 := by
  have hη : ε⁻¹.PosDef := hε.inv
  have hsymm : ε⁻¹.IsSymm := by
    simpa [Matrix.IsHermitian, Matrix.IsSymm] using hη.isHermitian
  obtain ⟨d₁, d₂, h11, h22, h12, h1s, h2s, hx, hc⟩ := exists_diagonalizing_frame hsymm hs
  have hx' : d₂ ⬝ᵥ (ε⁻¹ *ᵥ d₁) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, dotProduct_comm, hx]
  have main : ∀ d d' : Fin 3 → ℝ, d ⬝ᵥ d = 1 → d' ⬝ᵥ (ε⁻¹ *ᵥ d) = 0 →
      (∀ v : Fin 3 → ℝ, v = (d ⬝ᵥ v) • d + (d' ⬝ᵥ v) • d' + (s ⬝ᵥ v) • s) →
      ∃ n : ℝ, 0 < n ∧ IsCrystalWave ε s n (complexVector (ε⁻¹ *ᵥ d)) ∧
        ε *ᵥ (ε⁻¹ *ᵥ d) = d := by
    intro d d' hd hdd' hv
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at hd
    set m := d ⬝ᵥ (ε⁻¹ *ᵥ d) with hm
    have hm0 : 0 < m := by simpa using hη.dotProduct_mulVec_pos hd0
    have hn : (√m)⁻¹ ^ 2 * m = 1 := by
      rw [inv_pow, Real.sq_sqrt hm0.le, inv_mul_cancel₀ hm0.ne']
    have h : ε⁻¹ *ᵥ d - (s ⬝ᵥ (ε⁻¹ *ᵥ d)) • s = m • d := by
      have h := hv (ε⁻¹ *ᵥ d)
      rw [hdd', zero_smul, add_zero, ← hm] at h
      exact sub_eq_of_eq_add h
    exact ⟨(√m)⁻¹, inv_pos.2 (Real.sqrt_pos.2 hm0), isCrystalWave_of_eigen hε hn h⟩
  obtain ⟨n₁, hn₁, w₁, e₁⟩ := main d₁ d₂ h11 hx' hc
  obtain ⟨n₂, hn₂, w₂, e₂⟩ := main d₂ d₁ h22 hx fun v => (hc v).trans (by
    rw [add_comm ((d₁ ⬝ᵥ v) • d₁)])
  have ne : ∀ d : Fin 3 → ℝ, d ⬝ᵥ d = 1 → d ≠ 0 := by
    rintro d hd rfl
    simp at hd
  refine ⟨n₁, n₂, ε⁻¹ *ᵥ d₁, ε⁻¹ *ᵥ d₂, hn₁, hn₂, w₁, w₂, ?_⟩
  rw [e₁, e₂, dotProduct_comm s d₁, dotProduct_comm s d₂]
  exact ⟨ne _ h11, ne _ h22, h12, h1s, h2s⟩

/-- The displacement of a wave is orthogonal to its direction. -/
theorem IsCrystalWave.dotProduct_displacement {n : ℝ} {e : Fin 3 → ℂ} (h : IsCrystalWave ε s n e)
    (hs : s ⬝ᵥ s = 1) : complexVector s ⬝ᵥ displacement ε e = 0 := by
  rw [← h, dotProduct_smul, dotProduct_sub, dotProduct_smul, complexVector_dotProduct s s, hs,
    ofReal_one, smul_eq_mul (complexVector s ⬝ᵥ e), mul_one, sub_self, smul_zero]

/-- On a displacement orthogonal to the direction, the field of a wave acts with the factor `n²`. -/
private theorem IsCrystalWave.dotProduct_displacement_eq {n : ℝ} {e a : Fin 3 → ℂ}
    (h : IsCrystalWave ε s n e) (ha : complexVector s ⬝ᵥ a = 0) :
    a ⬝ᵥ displacement ε e = (n : ℂ) ^ 2 * (a ⬝ᵥ e) := by
  rw [← h, dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_comm a (complexVector s),
    ha, smul_zero, sub_zero, smul_eq_mul]

/-- **There are no other values of `n²`**: given two waves with indices `n₁, n₂` whose
displacements are orthogonal and do not vanish, every wave in the same direction with a nonzero
field has `n² = n₁²` or `n² = n₂²`. -/
theorem sq_eq_of_isCrystalWave (hε : ε.PosDef) (hs : s ⬝ᵥ s = 1) {n n₁ n₂ : ℝ}
    {e₁ e₂ : Fin 3 → ℝ} (h₁ : IsCrystalWave ε s n₁ (complexVector e₁))
    (h₂ : IsCrystalWave ε s n₂ (complexVector e₂)) (ne₁ : ε *ᵥ e₁ ≠ 0) (ne₂ : ε *ᵥ e₂ ≠ 0)
    (h12 : (ε *ᵥ e₁) ⬝ᵥ (ε *ᵥ e₂) = 0) {e : Fin 3 → ℂ} (h : IsCrystalWave ε s n e)
    (he : e ≠ 0) : n ^ 2 = n₁ ^ 2 ∨ n ^ 2 = n₂ ^ 2 := by
  have hsymm : ε.IsSymm := by
    simpa [Matrix.IsHermitian, Matrix.IsSymm] using hε.isHermitian
  -- the symmetry of `ε`, for complex amplitudes
  have sym : ∀ a b : Fin 3 → ℂ,
      a ⬝ᵥ displacement ε b = displacement ε a ⬝ᵥ b := by
    intro a b
    rw [displacement, displacement, dotProduct_mulVec, ← mulVec_transpose, ← transpose_map,
      hsymm.eq]
  have inj : displacement ε e ≠ 0 := by
    have hdet : (ε.map ofReal).det ≠ 0 := by
      rw [show (ε.map ofReal).det = (ε.det : ℂ) from (RingHom.map_det ofRealHom ε).symm]
      exact ofReal_ne_zero.2 hε.det_pos.ne'
    exact fun ha => he (eq_zero_of_mulVec_eq_zero hdet ha)
  -- a wave with another index has a displacement orthogonal to that of `e`
  have zero : ∀ (m : ℝ) (f : Fin 3 → ℝ), IsCrystalWave ε s m (complexVector f) → n ^ 2 ≠ m ^ 2 →
      complexVector (ε *ᵥ f) ⬝ᵥ displacement ε e = 0 := by
    intro m f hf hm
    have c := h.dotProduct_displacement_eq (hf.dotProduct_displacement hs)
    have d := hf.dotProduct_displacement_eq (h.dotProduct_displacement hs)
    have s1 : displacement ε (complexVector f) ⬝ᵥ e
        = displacement ε e ⬝ᵥ complexVector f := by
      rw [← sym, dotProduct_comm]
    rw [s1] at c
    rw [dotProduct_comm (displacement ε e) (displacement ε _)] at d
    rw [← displacement_complexVector]
    have hm' : (n : ℂ) ^ 2 - (m : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hm)
    refine (mul_eq_zero.1 (?_ : ((n : ℂ) ^ 2 - (m : ℂ) ^ 2) * _ = 0)).resolve_left hm'
    linear_combination (n : ℂ) ^ 2 * d - (m : ℂ) ^ 2 * c
  by_contra hne
  rw [not_or] at hne
  have orth : ∀ (m : ℝ) (f : Fin 3 → ℝ), IsCrystalWave ε s m (complexVector f) →
      (ε *ᵥ f) ⬝ᵥ s = 0 := by
    intro m f hf
    have a := hf.dotProduct_displacement hs
    rw [displacement_complexVector, complexVector_dotProduct] at a
    rw [dotProduct_comm]
    exact_mod_cast a
  -- the two displacements and `s` are a full orthogonal family
  set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![ε *ᵥ e₁, ε *ᵥ e₂, s] with hM
  have row : ∀ k, M k = ![ε *ᵥ e₁, ε *ᵥ e₂, s] k := fun _ => rfl
  refine inj (eq_zero_of_mulVec_eq_zero_of_pairwise_orthogonal M ?_ (fun i => ?_)
    (funext fun i => ?_))
  · intro i j hij
    have o₁ := orth n₁ e₁ h₁
    have o₂ := orth n₂ e₂ h₂
    simp only [row]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | simp [h12, o₁, o₂, dotProduct_comm (ε *ᵥ e₂) (ε *ᵥ e₁),
          dotProduct_comm s (ε *ᵥ e₁), dotProduct_comm s (ε *ᵥ e₂)]
  · have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hs
    rw [row]
    fin_cases i
    exacts [ne₁, ne₂, hs0]
  · fin_cases i
    exacts [zero n₁ e₁ h₁ hne.1, zero n₂ e₂ h₂ hne.2, h.dotProduct_displacement hs]

end PhysicsMath.Optics.Crystals
