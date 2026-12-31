module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import PhysicsMath.Mathematics.OrthonormalFrame
public import PhysicsMath.Optics.Crystals.Basic

/-!
# The two waves in every direction of a crystal

For a real symmetric positive definite permittivity `ε` and every direction `s` there are two
waves. Their displacements `D` are orthogonal to each other and to `s`, and each is an eigenvector
of the projection of `ε⁻¹` to the plane orthogonal to `s`, with the eigenvalue `n⁻²`.

## Physical assumptions
Those of `Crystals/Basic.lean` with `D = εE`.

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

/-- There is an orthonormal pair orthogonal to `s` on which a symmetric form is diagonal. -/
theorem exists_diagonalizing_frame {η : Matrix (Fin 3) (Fin 3) ℝ} (hη : η.IsSymm)
    (hs : s ⬝ᵥ s = 1) :
    ∃ d₁ d₂ : Fin 3 → ℝ, d₁ ⬝ᵥ d₁ = 1 ∧ d₂ ⬝ᵥ d₂ = 1 ∧ d₁ ⬝ᵥ d₂ = 0 ∧ d₁ ⬝ᵥ s = 0 ∧
      d₂ ⬝ᵥ s = 0 ∧ d₁ ⬝ᵥ (η *ᵥ d₂) = 0 ∧
      ∀ v : Fin 3 → ℝ, v = (d₁ ⬝ᵥ v) • d₁ + (d₂ ⬝ᵥ v) • d₂ + (s ⬝ᵥ v) • s := by
  obtain ⟨f, hf2, -, -, -, hf⟩ := exists_rightHandedFrame s hs
  have uu : f 0 ⬝ᵥ f 0 = 1 := by simp [hf]
  have vv : f 1 ⬝ᵥ f 1 = 1 := by simp [hf]
  have uv : f 0 ⬝ᵥ f 1 = 0 := by simp [hf]
  have us : f 0 ⬝ᵥ s = 0 := by simp [← hf2, hf]
  have vs : f 1 ⬝ᵥ s = 0 := by simp [← hf2, hf]
  have vu : f 1 ⬝ᵥ f 0 = 0 := by rw [dotProduct_comm, uv]
  set a := f 0 ⬝ᵥ (η *ᵥ f 0) - f 1 ⬝ᵥ (η *ᵥ f 1) with ha
  set c := f 0 ⬝ᵥ (η *ᵥ f 1) with hc
  have hc' : f 1 ⬝ᵥ (η *ᵥ f 0) = c := by
    rw [hc, dotProduct_mulVec, ← mulVec_transpose, hη.eq, dotProduct_comm]
  set z : ℂ := (a : ℂ) + ((2 * c : ℝ) : ℂ) * I with hz
  set θ := z.arg / 2 with hθ
  -- the angle at which the mixed component vanishes
  have key : c * Real.cos (2 * θ) - a / 2 * Real.sin (2 * θ) = 0 := by
    have h2 : 2 * θ = z.arg := by rw [hθ]; ring
    have h1 : ‖z‖ * Real.cos z.arg = a := by rw [norm_mul_cos_arg]; simp [hz]
    have h3 : ‖z‖ * Real.sin z.arg = 2 * c := by rw [norm_mul_sin_arg]; simp [hz]
    rw [h2]
    by_cases h0 : ‖z‖ = 0
    · rw [h0, zero_mul] at h1 h3
      have hc0 : c = 0 := by linarith
      simp [hc0, ← h1]
    refine (mul_left_cancel₀ h0 ?_).trans rfl
    rw [mul_zero]
    linear_combination c * h1 - a / 2 * h3
  set C := Real.cos θ with hC
  set S := Real.sin θ with hS
  have hCS : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  refine ⟨C • f 0 + S • f 1, (-S) • f 0 + C • f 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, uu, vv, uv, vu,
      smul_eq_mul]
    linear_combination hCS
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, uu, vv, uv, vu,
      smul_eq_mul]
    linear_combination hCS
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, uu, vv, uv, vu,
      smul_eq_mul]
    ring
  · simp [add_dotProduct, smul_dotProduct, us, vs]
  · simp [add_dotProduct, smul_dotProduct, us, vs]
  · simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, ← hc, hc', smul_eq_mul]
    rw [Real.cos_two_mul', Real.sin_two_mul, ← hC, ← hS] at key
    rw [ha] at key
    linear_combination key
  · intro v
    have h : v = (f 0 ⬝ᵥ v) • f 0 + (f 1 ⬝ᵥ v) • f 1 + (s ⬝ᵥ v) • s := by
      funext i
      have h := fun j => sum_mul_of_orthonormal f hf i j
      have e : ∑ k, (f k ⬝ᵥ v) * f k i = v i := by
        have : ∑ k, (f k ⬝ᵥ v) * f k i = ∑ j, (∑ k, f k i * f k j) * v j := by
          simp only [dotProduct, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        rw [this]
        simp [h]
      rw [Fin.sum_univ_three, hf2] at e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
    conv_lhs => rw [h]
    funext i
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
    linear_combination (-((f 0 ⬝ᵥ v) * f 0 i + (f 1 ⬝ᵥ v) * f 1 i)) * hCS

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
  set σ := complexVector s with hσ
  -- the symmetry of `ε`, for complex amplitudes
  have sym : ∀ a b : Fin 3 → ℂ,
      a ⬝ᵥ displacement ε b = displacement ε a ⬝ᵥ b := by
    intro a b
    rw [displacement, displacement, dotProduct_mulVec, ← mulVec_transpose, ← transpose_map,
      hsymm.eq]
  have inj : ∀ a : Fin 3 → ℂ, displacement ε a = 0 → a = 0 := by
    intro a ha
    have hdet : (ε.map ofReal).det ≠ 0 := by
      have hd : ε.det ≠ 0 := hε.det_pos.ne'
      have : (ε.map ofReal).det = ((ε.det : ℝ) : ℂ) :=
        (RingHom.map_det ofRealHom ε).symm
      rw [this]
      exact ofReal_ne_zero.2 hd
    exact eq_zero_of_mulVec_eq_zero hdet ha
  -- `n² ⟨f, e - (s·e)s⟩ = ⟨f, εe⟩` and the same for the wave `f`
  have pair : ∀ (m : ℝ) (f : Fin 3 → ℝ), IsCrystalWave ε s m (complexVector f) →
      ((n : ℂ) ^ 2 - (m : ℂ) ^ 2) *
        (displacement ε (complexVector f) ⬝ᵥ displacement ε e) = 0 := by
    intro m f hf
    have a := h.dotProduct_displacement hs
    have b := hf.dotProduct_displacement hs
    have c : (n : ℂ) ^ 2 * (displacement ε (complexVector f) ⬝ᵥ e
          - (σ ⬝ᵥ e) * (σ ⬝ᵥ displacement ε (complexVector f)))
        = displacement ε (complexVector f) ⬝ᵥ displacement ε e := by
      conv_rhs => rw [← h]
      rw [dotProduct_smul, dotProduct_sub, dotProduct_smul,
        dotProduct_comm (displacement ε (complexVector f)) σ]
      simp only [smul_eq_mul, hσ]
    have d : (m : ℂ) ^ 2 * (displacement ε e ⬝ᵥ complexVector f
          - (σ ⬝ᵥ complexVector f) * (σ ⬝ᵥ displacement ε e))
        = displacement ε e ⬝ᵥ displacement ε (complexVector f) := by
      conv_rhs => rw [← hf]
      rw [dotProduct_smul, dotProduct_sub, dotProduct_smul,
        dotProduct_comm (displacement ε e) σ]
      simp only [smul_eq_mul, hσ]
    rw [b, mul_zero, sub_zero] at c
    rw [a, mul_zero, sub_zero] at d
    have s1 : displacement ε (complexVector f) ⬝ᵥ e
        = displacement ε e ⬝ᵥ complexVector f := by
      rw [← sym, dotProduct_comm]
    rw [s1] at c
    rw [dotProduct_comm (displacement ε e) (displacement ε _)] at d
    linear_combination (m : ℂ) ^ 2 * c - (n : ℂ) ^ 2 * d
  by_contra hne
  rw [not_or] at hne
  have zero : ∀ (m : ℝ) (f : Fin 3 → ℝ), IsCrystalWave ε s m (complexVector f) → n ^ 2 ≠ m ^ 2 →
      complexVector (ε *ᵥ f) ⬝ᵥ displacement ε e = 0 := by
    intro m f hf hm
    have h0 := pair m f hf
    rw [displacement_complexVector] at h0
    refine (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 ?_)
    exact_mod_cast hm
  have z1 := zero n₁ e₁ h₁ hne.1
  have z2 := zero n₂ e₂ h₂ hne.2
  have zs : σ ⬝ᵥ displacement ε e = 0 := h.dotProduct_displacement hs
  -- the two displacements and `s` span the space
  have hdet : (Matrix.of ![complexVector (ε *ᵥ e₁), complexVector (ε *ᵥ e₂), σ]).det ≠ 0 := by
    have o1 : (ε *ᵥ e₁) ⬝ᵥ s = 0 := by
      have h := h₁.dotProduct_displacement hs
      rw [displacement_complexVector, complexVector_dotProduct] at h
      rw [dotProduct_comm]
      exact_mod_cast h
    have o2 : (ε *ᵥ e₂) ⬝ᵥ s = 0 := by
      have h := h₂.dotProduct_displacement hs
      rw [displacement_complexVector, complexVector_dotProduct] at h
      rw [dotProduct_comm]
      exact_mod_cast h
    set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![ε *ᵥ e₁, ε *ᵥ e₂, s] with hM
    have hMM : M * Mᵀ = diagonal ![(ε *ᵥ e₁) ⬝ᵥ (ε *ᵥ e₁), (ε *ᵥ e₂) ⬝ᵥ (ε *ᵥ e₂), 1] := by
      ext i j
      have row : ∀ k, M k = ![ε *ᵥ e₁, ε *ᵥ e₂, s] k := fun _ => rfl
      have col : (fun l => Mᵀ l j) = M j := rfl
      rw [mul_apply', col, row, row]
      fin_cases i <;> fin_cases j <;>
        simp [h12, o1, o2, hs, dotProduct_comm (ε *ᵥ e₂) (ε *ᵥ e₁),
          dotProduct_comm s (ε *ᵥ e₁), dotProduct_comm s (ε *ᵥ e₂)]
    have hM0 : M.det ≠ 0 := by
      intro h0
      have := congrArg det hMM
      rw [det_mul, h0, zero_mul, det_diagonal, Fin.prod_univ_three] at this
      simp only [cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons, mul_one]
        at this
      rcases mul_eq_zero.1 this.symm with h | h
      · exact ne₁ (dotProduct_self_eq_zero.1 h)
      · exact ne₂ (dotProduct_self_eq_zero.1 h)
    have : (Matrix.of ![complexVector (ε *ᵥ e₁), complexVector (ε *ᵥ e₂), σ])
        = M.map ofReal := by
      ext i j
      fin_cases i <;> simp [hM, hσ, complexVector]
    rw [this, show (M.map ofReal).det = ((M.det : ℝ) : ℂ) from (RingHom.map_det ofRealHom M).symm]
    exact ofReal_ne_zero.2 hM0
  have h0 : displacement ε e = 0 := by
    refine eq_zero_of_mulVec_eq_zero hdet ?_
    funext i
    fin_cases i
    · exact z1
    · exact z2
    · exact zs
  exact he (inj e h0)

end PhysicsMath.Optics.Crystals
