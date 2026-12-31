module

public import PhysicsMath.CondensedMatter.HoneycombModel.Spectrum

/-!
# The two phases of the honeycomb model

Without flux an excitation of wave number `q` costs `2 |f(q)|` with
`f = J_x e^{iq₁} + J_y e^{iq₂} + J_z`. For couplings `J ≥ 0` this has a zero exactly if the three
couplings are the sides of a triangle: the phase without gap. If `J_z ≥ J_x + J_y` the smallest
value is `2 (J_z - J_x - J_y)`.

In a magnetic field the third order of perturbation theory gives the additional term
`Δ(q) = 4κ (sin q₁ - sin q₂ + sin (q₂ - q₁))`. At the zeros of `f` it does not vanish: for a
proper triangle and `κ ≠ 0` there is a gap for every `q`.

## Physical assumptions
Those of `Lattice` for the couplings. The term `Δ` of a magnetic field is an input: it is the third
order of perturbation theory in the field, which is not derived here, and it defines the matrix
`fieldMatrix` of the wave number `q`.

## Main definitions
- `magneticTerm κ θ₁ θ₂`, `fieldMatrix J κ θ₁ θ₂`

## Main results
- `exists_strainedFactor_eq_zero_iff_isTriangle`
- `two_mul_le_norm_bondAmplitude`; the smallest value over all `q` is
  `GrapheneLayers.isLeast_strainedGap`
- `fieldMatrix_mul_self`, `exists_fieldMatrix_eigenvector_iff`
- `magneticTerm_diracPoint`, `exists_field_gap`, `abs_magneticTerm_isotropic`

## Not covered
The derivation of the term of the magnetic field, the braiding of its excitations.

## References
- A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Phys. **321**, 2 (2006),
  doi 10.1016/j.aop.2005.10.005
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.HoneycombModel

open Matrix Complex Real Set
open PhysicsMath.CondensedMatter.GrapheneLayers
open scoped ComplexConjugate

/-- **The phase without gap**: for couplings `J ≥ 0` the number `f(q)` has a zero exactly if the
three couplings are the sides of a triangle. -/
theorem exists_strainedFactor_eq_zero_iff_isTriangle {Jx Jy Jz : ℝ} (hx : 0 ≤ Jx)
    (hy : 0 ≤ Jy) (hz : 0 ≤ Jz) :
    (∃ θ₁ θ₂, strainedFactor Jz Jx Jy θ₁ θ₂ = 0) ↔ IsTriangle Jz Jx Jy := by
  constructor
  · rintro ⟨θ₁, θ₂, h⟩
    exact isTriangle_of_strainedFactor_eq_zero hz hx hy h
  intro ht
  have h1 := ht.le₁
  have h2 := ht.le₂
  have h3 := ht.le₃
  rcases hz.eq_or_lt with z0 | zpos
  · have e : Jx = Jy := by linarith
    refine ⟨0, π, ?_⟩
    rw [strainedFactor, ← z0, e, ofReal_zero, zero_mul, Complex.exp_zero, exp_pi_mul_I]
    ring
  rcases hx.eq_or_lt with x0 | xpos
  · have e : Jz = Jy := by linarith
    refine ⟨0, π, ?_⟩
    rw [strainedFactor, ← x0, e, exp_pi_mul_I, ofReal_zero]
    ring
  rcases hy.eq_or_lt with y0 | ypos
  · have e : Jz = Jx := by linarith
    refine ⟨π, 0, ?_⟩
    rw [strainedFactor, ← y0, e, exp_pi_mul_I, ofReal_zero]
    ring
  exact (GrapheneLayers.exists_strainedFactor_eq_zero_iff zpos xpos ypos).2 ht

/-- **The phase with a gap**: no excitation costs less than `2 (J_z - J_x - J_y)`, on a torus of
any size. -/
theorem two_mul_le_norm_bondAmplitude {L₁ L₂ : ℕ} {J : Fin 3 → ℝ} (hx : 0 ≤ J 0)
    (hy : 0 ≤ J 1) (h : J 0 + J 1 ≤ J 2) (q : Cell L₁ L₂) :
    2 * (J 2 - J 0 - J 1) ≤ 2 * ‖bondAmplitude J q‖ :=
  (isLeast_strainedGap hx hy h).2 ⟨(_, _), rfl⟩

/-! ### The magnetic field -/

/-- The term `Δ(q) = 4κ (sin q₁ - sin q₂ + sin (q₂ - q₁))` of a magnetic field. -/
noncomputable def magneticTerm (κ θ₁ θ₂ : ℝ) : ℝ :=
  4 * κ * (Real.sin θ₁ - Real.sin θ₂ + Real.sin (θ₂ - θ₁))

/-- The matrix of the wave number `q` in a magnetic field. -/
noncomputable def fieldMatrix (Jx Jy Jz κ θ₁ θ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(magneticTerm κ θ₁ θ₂ : ℂ), 2 * I * strainedFactor Jz Jx Jy θ₁ θ₂;
    -(2 * I * conj (strainedFactor Jz Jx Jy θ₁ θ₂)), -(magneticTerm κ θ₁ θ₂ : ℂ)]

variable (Jx Jy Jz κ θ₁ θ₂ : ℝ)

theorem isHermitian_fieldMatrix : (fieldMatrix Jx Jy Jz κ θ₁ θ₂).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fieldMatrix]

/-- `h(q)² = 4 |f(q)|² + Δ(q)²`. -/
theorem fieldMatrix_mul_self :
    fieldMatrix Jx Jy Jz κ θ₁ θ₂ * fieldMatrix Jx Jy Jz κ θ₁ θ₂
      = ((4 * ‖strainedFactor Jz Jx Jy θ₁ θ₂‖ ^ 2 + magneticTerm κ θ₁ θ₂ ^ 2 : ℝ) : ℂ)
        • 1 := by
  set f := strainedFactor Jz Jx Jy θ₁ θ₂ with hf
  have h : f * conj f = (‖f‖ : ℂ) ^ 2 := by rw [mul_conj, normSq_eq_norm_sq, ofReal_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fieldMatrix, ← hf, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination (-4 * f * conj f) * I_sq + 4 * h

/-- **The energies of the wave number `q`** are `± √(4 |f|² + Δ²)`. -/
theorem exists_fieldMatrix_eigenvector_iff (E : ℝ) :
    (∃ ψ : Fin 2 → ℂ, ψ ≠ 0 ∧ fieldMatrix Jx Jy Jz κ θ₁ θ₂ *ᵥ ψ = (E : ℂ) • ψ)
      ↔ E ^ 2 = 4 * ‖strainedFactor Jz Jx Jy θ₁ θ₂‖ ^ 2 + magneticTerm κ θ₁ θ₂ ^ 2 := by
  set f := strainedFactor Jz Jx Jy θ₁ θ₂ with hf
  set Δ := magneticTerm κ θ₁ θ₂ with hΔ
  have hdet : (fieldMatrix Jx Jy Jz κ θ₁ θ₂ - (E : ℂ) • 1).det
      = ((E ^ 2 - (4 * ‖f‖ ^ 2 + Δ ^ 2) : ℝ) : ℂ) := by
    have h : f * conj f = (‖f‖ : ℂ) ^ 2 := by rw [mul_conj, normSq_eq_norm_sq, ofReal_pow]
    simp [det_fin_two, fieldMatrix, ← hf, ← hΔ]
    linear_combination (4 * f * conj f) * I_sq - 4 * h
  have h := exists_mulVec_eq_zero_iff (M := fieldMatrix Jx Jy Jz κ θ₁ θ₂ - (E : ℂ) • 1)
  rw [hdet, ofReal_eq_zero, sub_eq_zero] at h
  rw [← h]
  simp only [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

/-- `Δ` depends on the wave numbers only modulo `2π`, and it is odd. -/
private theorem magneticTerm_congr {κ θ₁ θ₂ φ₁ φ₂ : ℝ} (h₁ : (θ₁ : Real.Angle) = φ₁)
    (h₂ : (θ₂ : Real.Angle) = φ₂) : magneticTerm κ θ₁ θ₂ = magneticTerm κ φ₁ φ₂ := by
  have h3 : ((θ₂ - θ₁ : ℝ) : Real.Angle) = ((φ₂ - φ₁ : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub, Real.Angle.coe_sub, h₁, h₂]
  simp only [magneticTerm, ← Real.Angle.sin_coe, h₁, h₂, h3]

theorem magneticTerm_neg : magneticTerm κ (-θ₁) (-θ₂) = -magneticTerm κ θ₁ θ₂ := by
  simp only [magneticTerm, neg_sub_neg, Real.sin_neg]
  rw [← neg_sub θ₂ θ₁, Real.sin_neg]
  ring

/-- **At the zeros `±(α, -β)` of `f`** the term is `±16κ sin (α/2) sin (β/2) sin ((α+β)/2)`. -/
theorem magneticTerm_diracPoint (κ α β : ℝ) :
    magneticTerm κ α (-β) = 16 * κ * (Real.sin (α / 2) * Real.sin (β / 2)
        * Real.sin ((α + β) / 2))
      ∧ magneticTerm κ (-α) β = -(16 * κ * (Real.sin (α / 2) * Real.sin (β / 2)
        * Real.sin ((α + β) / 2))) := by
  have key : Real.sin α + Real.sin β - Real.sin (α + β)
      = 4 * (Real.sin (α / 2) * Real.sin (β / 2) * Real.sin ((α + β) / 2)) := by
    obtain ⟨a, rfl⟩ : ∃ a, α = 2 * a := ⟨α / 2, by ring⟩
    obtain ⟨b, rfl⟩ : ∃ b, β = 2 * b := ⟨β / 2, by ring⟩
    rw [show (2 * a + 2 * b) / 2 = a + b by ring, show 2 * a + 2 * b = 2 * (a + b) by ring,
      mul_div_cancel_left₀ a two_ne_zero, mul_div_cancel_left₀ b two_ne_zero,
      Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.sin_add, Real.cos_add]
    linear_combination (-2 * Real.sin a * Real.cos a) * Real.sin_sq_add_cos_sq b
      - (2 * Real.sin b * Real.cos b) * Real.sin_sq_add_cos_sq a
  have h : magneticTerm κ α (-β) = 16 * κ * (Real.sin (α / 2) * Real.sin (β / 2)
      * Real.sin ((α + β) / 2)) := by
    rw [magneticTerm, show -β - α = -(α + β) by ring, Real.sin_neg, Real.sin_neg]
    linear_combination (4 * κ) * key
  refine ⟨h, ?_⟩
  rw [← h, ← magneticTerm_neg, neg_neg]

private theorem diracAngle₁_mem {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (s₁ : a < b + c)
    (s₂ : b < a + c) (s₃ : c < a + b) : diracAngle₁ a b c ∈ Ioo 0 π := by
  have hab : 0 < 2 * a * b := by positivity
  have hc : 0 < c := by linarith
  refine ⟨arccos_pos.2 ?_, arccos_lt_pi.2 ?_⟩
  · rw [div_lt_one hab]
    nlinarith [mul_pos (sub_pos.2 s₃) (add_pos (add_pos ha hb) hc)]
  · rw [lt_div_iff₀ hab]
    nlinarith [mul_pos (show (0 : ℝ) < c - a + b by linarith)
      (show (0 : ℝ) < c + a - b by linarith)]

/-- **A magnetic field opens a gap**: for a proper triangle of couplings and `κ ≠ 0` the energies
`±√(4|f|² + Δ²)` stay away from zero. -/
theorem exists_field_gap {Jx Jy Jz κ : ℝ} (s₁ : Jz < Jx + Jy) (s₂ : Jx < Jz + Jy)
    (s₃ : Jy < Jz + Jx) (hκ : κ ≠ 0) :
    ∃ δ > 0, ∀ θ₁ θ₂ : ℝ,
      δ ≤ 4 * ‖strainedFactor Jz Jx Jy θ₁ θ₂‖ ^ 2 + magneticTerm κ θ₁ θ₂ ^ 2 := by
  have hz : 0 < Jz := by linarith
  have hx : 0 < Jx := by linarith
  have hy : 0 < Jy := by linarith
  set g : ℝ × ℝ → ℝ := fun θ =>
    4 * ‖strainedFactor Jz Jx Jy θ.1 θ.2‖ ^ 2 + magneticTerm κ θ.1 θ.2 ^ 2 with hg
  have hpos : ∀ θ, 0 < g θ := by
    intro θ
    rcases eq_or_ne (strainedFactor Jz Jx Jy θ.1 θ.2) 0 with h0 | h0
    swap
    · have := norm_pos_iff.2 h0
      positivity
    have hα := diracAngle₁_mem hz hx s₁ s₂ (by linarith : Jy < Jz + Jx)
    have hβ : diracAngle₂ Jz Jx Jy ∈ Ioo 0 π :=
      diracAngle₁_mem hz hy (by linarith) (by linarith) (by linarith)
    set α := diracAngle₁ Jz Jx Jy with hαd
    set β := diracAngle₂ Jz Jx Jy with hβd
    have hc : 16 * κ * (Real.sin (α / 2) * Real.sin (β / 2) * Real.sin ((α + β) / 2)) ≠ 0 := by
      have p1 : 0 < Real.sin (α / 2) :=
        sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, pi_pos])
      have p2 : 0 < Real.sin (β / 2) :=
        sin_pos_of_pos_of_lt_pi (by linarith [hβ.1]) (by linarith [hβ.2, pi_pos])
      have p3 : 0 < Real.sin ((α + β) / 2) :=
        sin_pos_of_pos_of_lt_pi (by linarith [hα.1, hβ.1]) (by linarith [hα.2, hβ.2])
      exact mul_ne_zero (mul_ne_zero (by norm_num) hκ) (by positivity)
    have hΔ : magneticTerm κ θ.1 θ.2 ≠ 0 := by
      obtain ⟨_, h | h⟩ := (strainedFactor_eq_zero_iff hz hx hy _ _).1 h0
      · rw [magneticTerm_congr (φ₁ := α) (φ₂ := -β) h.1 (by rw [h.2, Real.Angle.coe_neg]),
          (magneticTerm_diracPoint κ α β).1]
        exact hc
      · rw [magneticTerm_congr (φ₁ := -α) (φ₂ := β) (by rw [h.1, Real.Angle.coe_neg]) h.2,
          (magneticTerm_diracPoint κ α β).2]
        exact neg_ne_zero.2 hc
    have := pow_two_pos_of_ne_zero hΔ
    positivity
  have hcont : Continuous g := by
    simp only [hg, strainedFactor, magneticTerm]
    fun_prop
  set K := Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) (2 * π) with hK
  have h2π : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨θ₀, _, hmin⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).exists_isMinOn
    ⟨(0, 0), ⟨le_rfl, h2π.le⟩, le_rfl, h2π.le⟩ hcont.continuousOn
  refine ⟨g θ₀, hpos θ₀, fun θ₁ θ₂ => ?_⟩
  have hred : ∀ x : ℝ, toIcoMod h2π 0 x ∈ Icc 0 (2 * π)
      ∧ ((toIcoMod h2π 0 x : ℝ) : Real.Angle) = x := fun x => by
    have hm := toIcoMod_mem_Ico h2π 0 x
    rw [zero_add] at hm
    refine ⟨Ico_subset_Icc_self hm, ?_⟩
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    refine ⟨-toIcoDiv h2π 0 x, ?_⟩
    rw [toIcoMod, zsmul_eq_mul]
    push_cast
    ring
  have hf : strainedFactor Jz Jx Jy (toIcoMod h2π 0 θ₁) (toIcoMod h2π 0 θ₂)
      = strainedFactor Jz Jx Jy θ₁ θ₂ := by
    have he : ∀ x y : ℝ, (x : Real.Angle) = y → cexp (x * I) = cexp (y * I) := fun x y h => by
      rw [exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_cos, ← ofReal_sin, ← ofReal_sin,
        ← Real.Angle.cos_coe x, ← Real.Angle.cos_coe y, ← Real.Angle.sin_coe x,
        ← Real.Angle.sin_coe y, h]
    rw [strainedFactor, strainedFactor, he _ _ (hred θ₁).2, he _ _ (hred θ₂).2]
  have h := hmin (show (toIcoMod h2π 0 θ₁, toIcoMod h2π 0 θ₂) ∈ K from
    ⟨(hred θ₁).1, (hred θ₂).1⟩)
  rw [mem_ofPred_eq] at h
  simpa only [hg, hf, magneticTerm_congr (hred θ₁).2 (hred θ₂).2] using h

/-- For equal couplings `|Δ| = 6√3 |κ|` at the zeros of `f`. -/
theorem abs_magneticTerm_isotropic {J : ℝ} (hJ : 0 < J) (κ : ℝ) {θ₁ θ₂ : ℝ}
    (h : strainedFactor J J J θ₁ θ₂ = 0) : |magneticTerm κ θ₁ θ₂| = 6 * √3 * |κ| := by
  have harc : ∀ a : ℝ, a = J → diracAngle₁ J J a = 2 * π / 3 := by
    rintro a rfl
    have h1 : (a ^ 2 - a ^ 2 - a ^ 2) / (2 * a * a) = -(1 / 2) := by
      field_simp
      ring
    have h2 : arccos (1 / 2) = π / 3 := by
      rw [← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]
    rw [diracAngle₁, h1, arccos_neg, h2]
    ring
  have h1 : diracAngle₁ J J J = 2 * π / 3 := harc J rfl
  have h2 : diracAngle₂ J J J = 2 * π / 3 := harc J rfl
  have hval : 16 * κ * (Real.sin (2 * π / 3 / 2) * Real.sin (2 * π / 3 / 2)
      * Real.sin ((2 * π / 3 + 2 * π / 3) / 2)) = 6 * √3 * κ := by
    rw [show 2 * π / 3 / 2 = π / 3 by ring,
      show (2 * π / 3 + 2 * π / 3) / 2 = π - π / 3 by ring, Real.sin_pi_sub, sin_pi_div_three]
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    linear_combination (2 * κ * √3) * h3
  have habs : |6 * √3 * κ| = 6 * √3 * |κ| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6 * √3)]
  obtain ⟨_, e | e⟩ := (strainedFactor_eq_zero_iff hJ hJ hJ _ _).1 h <;> rw [h1, h2] at e
  · rw [magneticTerm_congr (φ₁ := 2 * π / 3) (φ₂ := -(2 * π / 3)) e.1
      (by rw [e.2, Real.Angle.coe_neg]), (magneticTerm_diracPoint κ _ _).1, hval, habs]
  · rw [magneticTerm_congr (φ₁ := -(2 * π / 3)) (φ₂ := 2 * π / 3)
      (by rw [e.1, Real.Angle.coe_neg]) e.2, (magneticTerm_diracPoint κ _ _).2, hval, abs_neg,
      habs]

end PhysicsMath.CondensedMatter.HoneycombModel
