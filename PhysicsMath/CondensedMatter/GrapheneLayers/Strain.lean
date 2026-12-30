module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import PhysicsMath.CondensedMatter.Electrons.Graphene

/-!
# Strained graphene: three different hoppings

Strain makes the three nearest-neighbour hoppings of the honeycomb lattice different. With
`t₁, t₂, t₃ > 0` and `θᵢ = k·aᵢ` the two bands are `±|f(θ)|`, `f = t₁ + t₂e^{iθ₁} + t₃e^{iθ₂}`.
The bands touch somewhere exactly if the three numbers are the sides of a triangle. For a proper
triangle there are two inequivalent Dirac points `±(α, -β)`. When the triangle degenerates, the
two points merge into one, which is its own mirror image, and beyond that a gap opens: for
`t₁ ≥ t₂ + t₃` it is `2 (t₁ - t₂ - t₃)`.

## Physical assumptions
Non-interacting electrons, one orbital per atom, real positive hopping between nearest neighbours
only, with one value for each of the three bond directions. The Hamiltonian is an input; how the
hoppings depend on the strain is not modelled.

## Main definitions
- `strainedFactor`: the function `f`
- `strainedCrystal`: the Hamiltonian of the finite crystal
- `IsTriangle`: each of the three numbers is at most the sum of the other two
- `diracAngle₁`, `diracAngle₂`: the angles `α`, `β` of the Dirac points

## Main results
- `charpoly_strainedCrystal`: the bands are `±|f|`
- `strainedFactor_const`, `strainedCrystal_const`: equal hoppings give graphene
- `strainedFactor_eq_zero_iff`: the zeros of `f`
- `exists_strainedFactor_eq_zero_iff`: **the bands touch exactly for a triangle**
- `exists_two_dirac_points`: a proper triangle gives two inequivalent Dirac points
- `exists_merged_dirac_point`: a degenerate triangle gives one
- `isLeast_strainedGap`: the gap `2 (t₁ - t₂ - t₃)`

## Not covered
Further neighbours, the change of the positions of the atoms, the pseudo-magnetic field of a
strain that varies in space.

## References
- P. R. Wallace, *The Band Theory of Graphite*, Phys. Rev. **71**, 622 (1947)
- Y. Hasegawa, R. Konno, H. Nakano, M. Kohmoto, *Zero modes of tight-binding electrons on the
  honeycomb lattice*, Phys. Rev. B **74**, 033413 (2006)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.GrapheneLayers

open Matrix Complex Polynomial Set
open PhysicsMath.CondensedMatter.LatticeVibrations PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.Electrons
open scoped Real ComplexConjugate

/-- The function `f = t₁ + t₂e^{iθ₁} + t₃e^{iθ₂}` of the strained honeycomb lattice. -/
noncomputable def strainedFactor (t₁ t₂ t₃ θ₁ θ₂ : ℝ) : ℂ :=
  t₁ + t₂ * exp (θ₁ * I) + t₃ * exp (θ₂ * I)

/-- With equal hoppings `f` is `t` times the function of graphene. -/
theorem strainedFactor_const (t θ₁ θ₂ : ℝ) :
    strainedFactor t t t θ₁ θ₂ = t * structureFactor θ₁ θ₂ := by
  rw [strainedFactor, structureFactor]
  ring

/-- The Hamiltonian of the honeycomb lattice of `N²` cells with the three hoppings `t₁, t₂, t₃`:
`A` in the cell `x` is joined to `B` in the cells `x`, `x + e₁` and `x + e₂`. -/
noncomputable def strainedCrystal (N : ℕ) (t₁ t₂ t₃ : ℝ) :
    Matrix (Site 2 N × Fin 2) (Site 2 N × Fin 2) ℂ :=
  bipartiteHamiltonian 0 ![t₁, t₂, t₃] ![0, step 0, step 1]

/-- With equal hoppings the crystal is that of graphene. -/
theorem strainedCrystal_const (N : ℕ) (t : ℝ) :
    strainedCrystal N t t t = grapheneHamiltonian N t 0 := by
  have h : (![t, t, t] : Fin 3 → ℝ) = fun _ => t := by
    ext i
    fin_cases i <;> rfl
  rw [strainedCrystal, grapheneHamiltonian, h]

/-- **The bands of the finite crystal** are `±|f(2πκ/N)|`. -/
theorem charpoly_strainedCrystal (N : ℕ) [NeZero N] (t₁ t₂ t₃ : ℝ) :
    (strainedCrystal N t₁ t₂ t₃).charpoly
      = ∏ κ : Site 2 N,
        let E : ℂ := ‖strainedFactor t₁ t₂ t₃ (2 * π * latticePoint κ 0)
          (2 * π * latticePoint κ 1)‖
        (X - C E) * (X + C E) := by
  rw [strainedCrystal, charpoly_bipartite]
  refine Finset.prod_congr rfl fun κ _ => ?_
  have h : ∑ b : Fin 3, ((![t₁, t₂, t₃] : Fin 3 → ℝ) b : ℂ)
        * planeWave κ ((![0, step 0, step 1] : Fin 3 → Site 2 N) b)
      = strainedFactor t₁ t₂ t₃ (2 * π * latticePoint κ 0) (2 * π * latticePoint κ 1) := by
    have zero : planeWave κ 0 = 1 := by simp [planeWave]
    simp [Fin.sum_univ_three, zero, planeWave_step_eq_exp, strainedFactor]
  rw [h, chiralEnergy_zero_mass]

/-! ### The zeros of `f` -/

/-- Each of the three numbers is at most the sum of the other two. -/
structure IsTriangle (t₁ t₂ t₃ : ℝ) : Prop where
  /-- `t₁ ≤ t₂ + t₃`. -/
  le₁ : t₁ ≤ t₂ + t₃
  /-- `t₂ ≤ t₁ + t₃`. -/
  le₂ : t₂ ≤ t₁ + t₃
  /-- `t₃ ≤ t₁ + t₂`. -/
  le₃ : t₃ ≤ t₁ + t₂

/-- Graphene: the equilateral triangle. -/
example : IsTriangle 1 1 1 := ⟨by norm_num, by norm_num, by norm_num⟩

/-- The angle `α` of the Dirac points, `cos α = (t₃² - t₁² - t₂²) / (2t₁t₂)`. -/
noncomputable def diracAngle₁ (t₁ t₂ t₃ : ℝ) : ℝ :=
  Real.arccos ((t₃ ^ 2 - t₁ ^ 2 - t₂ ^ 2) / (2 * t₁ * t₂))

/-- The angle `β` of the Dirac points, `cos β = (t₂² - t₁² - t₃²) / (2t₁t₃)`. -/
noncomputable def diracAngle₂ (t₁ t₂ t₃ : ℝ) : ℝ := diracAngle₁ t₁ t₃ t₂

private theorem re_im_of_strainedFactor_eq_zero {t₁ t₂ t₃ θ₁ θ₂ : ℝ}
    (h : strainedFactor t₁ t₂ t₃ θ₁ θ₂ = 0) :
    t₁ + t₂ * Real.cos θ₁ + t₃ * Real.cos θ₂ = 0
      ∧ t₂ * Real.sin θ₁ + t₃ * Real.sin θ₂ = 0 := by
  have hr := congrArg re h
  have hi := congrArg im h
  simp only [strainedFactor, add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, zero_re, zero_im, zero_add] at hr hi
  exact ⟨hr, hi⟩

private theorem cos_of_strainedFactor_eq_zero {t₁ t₂ t₃ θ₁ θ₂ : ℝ} (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0)
    (h : strainedFactor t₁ t₂ t₃ θ₁ θ₂ = 0) :
    Real.cos θ₁ = (t₃ ^ 2 - t₁ ^ 2 - t₂ ^ 2) / (2 * t₁ * t₂) := by
  obtain ⟨hr, hi⟩ := re_im_of_strainedFactor_eq_zero h
  have hc : t₃ * Real.cos θ₂ = -(t₁ + t₂ * Real.cos θ₁) := by linear_combination hr
  have hs : t₃ * Real.sin θ₂ = -(t₂ * Real.sin θ₁) := by linear_combination hi
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero h₁) h₂)]
  linear_combination (-(t₃ * Real.cos θ₂) + (t₁ + t₂ * Real.cos θ₁)) * hc
    + (-(t₃ * Real.sin θ₂) + t₂ * Real.sin θ₁) * hs
    + t₃ ^ 2 * Real.sin_sq_add_cos_sq θ₂ - t₂ ^ 2 * Real.sin_sq_add_cos_sq θ₁

private theorem norm_ofReal_of_nonneg {t : ℝ} (ht : 0 ≤ t) : ‖(t : ℂ)‖ = t := by
  rw [norm_real, Real.norm_of_nonneg ht]

private theorem norm_mul_exp {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : ‖(t : ℂ) * exp (θ * I)‖ = t := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_ofReal_of_nonneg ht]

/-- If `f` has a zero, the hoppings are the sides of a triangle. -/
theorem isTriangle_of_strainedFactor_eq_zero {t₁ t₂ t₃ θ₁ θ₂ : ℝ} (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂)
    (h₃ : 0 ≤ t₃) (h : strainedFactor t₁ t₂ t₃ θ₁ θ₂ = 0) : IsTriangle t₁ t₂ t₃ := by
  have key : ∀ a b c : ℂ, a + b + c = 0 → ‖a‖ ≤ ‖b‖ + ‖c‖ := fun a b c habc => by
    rw [show a = -(b + c) by linear_combination habc, norm_neg]
    exact norm_add_le b c
  rw [strainedFactor] at h
  refine ⟨?_, ?_, ?_⟩
  · have := key _ _ _ h
    rwa [norm_ofReal_of_nonneg h₁, norm_mul_exp h₂, norm_mul_exp h₃] at this
  · have := key ((t₂ : ℂ) * exp (θ₁ * I)) t₁ ((t₃ : ℂ) * exp (θ₂ * I)) (by linear_combination h)
    rwa [norm_ofReal_of_nonneg h₁, norm_mul_exp h₂, norm_mul_exp h₃] at this
  · have := key ((t₃ : ℂ) * exp (θ₂ * I)) t₁ ((t₂ : ℂ) * exp (θ₁ * I)) (by linear_combination h)
    rwa [norm_ofReal_of_nonneg h₁, norm_mul_exp h₂, norm_mul_exp h₃] at this

/-- `1 - cos² α` is proportional to the square of the area of the triangle (Heron). -/
private theorem one_sub_sq_cos {t₁ t₂ t₃ : ℝ} (h₁ : t₁ ≠ 0) (h₂ : t₂ ≠ 0) :
    1 - ((t₃ ^ 2 - t₁ ^ 2 - t₂ ^ 2) / (2 * t₁ * t₂)) ^ 2
      = (t₁ + t₂ + t₃) * (t₂ + t₃ - t₁) * (t₁ + t₃ - t₂) * (t₁ + t₂ - t₃)
        / (4 * t₁ ^ 2 * t₂ ^ 2) := by
  field_simp
  ring

/-- The same number for `β`: the two expressions are symmetric in `t₂` and `t₃`. -/
private theorem one_sub_sq_cos' {t₁ t₂ t₃ : ℝ} (h₁ : t₁ ≠ 0) (h₃ : t₃ ≠ 0) :
    1 - ((t₂ ^ 2 - t₁ ^ 2 - t₃ ^ 2) / (2 * t₁ * t₃)) ^ 2
      = (t₁ + t₂ + t₃) * (t₂ + t₃ - t₁) * (t₁ + t₃ - t₂) * (t₁ + t₂ - t₃)
        / (4 * t₁ ^ 2 * t₃ ^ 2) := by
  rw [one_sub_sq_cos h₁ h₃]
  ring

section Positive

variable {t₁ t₂ t₃ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃)
include h₁ h₂ h₃

private theorem cos_diracAngle (ht : IsTriangle t₁ t₂ t₃) :
    Real.cos (diracAngle₁ t₁ t₂ t₃) = (t₃ ^ 2 - t₁ ^ 2 - t₂ ^ 2) / (2 * t₁ * t₂)
      ∧ Real.cos (diracAngle₂ t₁ t₂ t₃) = (t₂ ^ 2 - t₁ ^ 2 - t₃ ^ 2) / (2 * t₁ * t₃) := by
  have h : 0 ≤ (t₁ + t₂ + t₃) * (t₂ + t₃ - t₁) * (t₁ + t₃ - t₂) * (t₁ + t₂ - t₃) := by
    have := ht.le₁
    have := ht.le₂
    have := ht.le₃
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith))
      (by linarith)
  have a : ((t₃ ^ 2 - t₁ ^ 2 - t₂ ^ 2) / (2 * t₁ * t₂)) ^ 2 ≤ 1 := by
    rw [← sub_nonneg, one_sub_sq_cos h₁.ne' h₂.ne']
    exact div_nonneg h (by positivity)
  have b : ((t₂ ^ 2 - t₁ ^ 2 - t₃ ^ 2) / (2 * t₁ * t₃)) ^ 2 ≤ 1 := by
    rw [← sub_nonneg, one_sub_sq_cos' h₁.ne' h₃.ne']
    exact div_nonneg h (by positivity)
  rw [sq_le_one_iff_abs_le_one, abs_le] at a b
  exact ⟨Real.cos_arccos a.1 a.2, Real.cos_arccos b.1 b.2⟩

/-- The sines of the two angles are in the ratio of the law of sines. -/
private theorem mul_sin_diracAngle (ht : IsTriangle t₁ t₂ t₃) :
    t₂ * Real.sin (diracAngle₁ t₁ t₂ t₃) = t₃ * Real.sin (diracAngle₂ t₁ t₂ t₃) := by
  have hs : ∀ x : ℝ, 0 ≤ Real.sin (Real.arccos x) := fun x => by
    rw [Real.sin_arccos]
    positivity
  obtain ⟨ca, cb⟩ := cos_diracAngle h₁ h₂ h₃ ht
  simp only [diracAngle₂, diracAngle₁] at ca cb ⊢
  refine (sq_eq_sq₀ (mul_nonneg h₂.le (hs _)) (mul_nonneg h₃.le (hs _))).1 ?_
  rw [mul_pow, mul_pow, Real.sin_sq, Real.sin_sq, ca, cb, one_sub_sq_cos h₁.ne' h₂.ne',
    one_sub_sq_cos' h₁.ne' h₃.ne']
  field_simp

/-- **The zeros of `f`**: there are some only if the hoppings form a triangle, and then they are
`(θ₁, θ₂) = ±(α, -β)` modulo `2π`. -/
theorem strainedFactor_eq_zero_iff (θ₁ θ₂ : ℝ) :
    strainedFactor t₁ t₂ t₃ θ₁ θ₂ = 0 ↔ IsTriangle t₁ t₂ t₃ ∧
      (((θ₁ : Real.Angle) = diracAngle₁ t₁ t₂ t₃
          ∧ (θ₂ : Real.Angle) = -(diracAngle₂ t₁ t₂ t₃ : Real.Angle))
        ∨ ((θ₁ : Real.Angle) = -(diracAngle₁ t₁ t₂ t₃ : Real.Angle)
          ∧ (θ₂ : Real.Angle) = diracAngle₂ t₁ t₂ t₃)) := by
  set α := diracAngle₁ t₁ t₂ t₃ with hα
  set β := diracAngle₂ t₁ t₂ t₃ with hβ
  have self : ∀ x : ℝ, Real.sin x = 0 → (x : Real.Angle) = -(x : Real.Angle) := fun x hx => by
    rw [Real.Angle.eq_neg_self_iff]
    exact Real.Angle.sin_eq_zero_iff.1 (by rwa [Real.Angle.sin_coe])
  constructor
  · intro h
    have ht := isTriangle_of_strainedFactor_eq_zero h₁.le h₂.le h₃.le h
    refine ⟨ht, ?_⟩
    obtain ⟨ca, cb⟩ := cos_diracAngle h₁ h₂ h₃ ht
    have h' : strainedFactor t₁ t₃ t₂ θ₂ θ₁ = 0 := by
      rw [← h, strainedFactor, strainedFactor]
      ring
    have c1 : Real.Angle.cos θ₁ = Real.Angle.cos α := by
      rw [Real.Angle.cos_coe, Real.Angle.cos_coe, ca,
        cos_of_strainedFactor_eq_zero h₁.ne' h₂.ne' h]
    have c2 : Real.Angle.cos θ₂ = Real.Angle.cos β := by
      rw [Real.Angle.cos_coe, Real.Angle.cos_coe, cb,
        cos_of_strainedFactor_eq_zero h₁.ne' h₃.ne' h']
    have hsin := (re_im_of_strainedFactor_eq_zero h).2
    have law := mul_sin_diracAngle h₁ h₂ h₃ ht
    rw [← hα, ← hβ] at law
    have nonneg : 0 ≤ Real.sin α ∧ 0 ≤ Real.sin β := by
      rw [hα, hβ, diracAngle₂, diracAngle₁, diracAngle₁, Real.sin_arccos, Real.sin_arccos]
      exact ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩
    have sin_of : ∀ (x y : ℝ), (x : Real.Angle) = y → Real.sin x = Real.sin y := fun x y e => by
      rw [← Real.Angle.sin_coe, ← Real.Angle.sin_coe, e]
    have sin_of_neg : ∀ (x y : ℝ), (x : Real.Angle) = -(y : Real.Angle) →
        Real.sin x = -Real.sin y := fun x y e => by
      rw [← Real.Angle.sin_coe, e, Real.Angle.sin_neg, Real.Angle.sin_coe]
    -- if both angles have the same sign, their sines vanish
    have zero : t₂ * Real.sin α + t₃ * Real.sin β = 0 →
        Real.sin α = 0 ∧ Real.sin β = 0 := fun e => by
      have a := mul_nonneg h₂.le nonneg.1
      have b := mul_nonneg h₃.le nonneg.2
      exact ⟨(mul_eq_zero.1 (by linarith : t₂ * Real.sin α = 0)).resolve_left h₂.ne',
        (mul_eq_zero.1 (by linarith : t₃ * Real.sin β = 0)).resolve_left h₃.ne'⟩
    rcases Real.Angle.cos_eq_iff_eq_or_eq_neg.1 c1 with e1 | e1 <;>
      rcases Real.Angle.cos_eq_iff_eq_or_eq_neg.1 c2 with e2 | e2
    · rw [sin_of _ _ e1, sin_of _ _ e2] at hsin
      exact Or.inl ⟨e1, e2.trans (self β (zero hsin).2)⟩
    · exact Or.inl ⟨e1, e2⟩
    · exact Or.inr ⟨e1, e2⟩
    · rw [sin_of_neg _ _ e1, sin_of_neg _ _ e2] at hsin
      have z := zero (by linear_combination -hsin)
      exact Or.inr ⟨e1, e2.trans (self β z.2).symm⟩
  · rintro ⟨ht, h⟩
    obtain ⟨ca, cb⟩ := cos_diracAngle h₁ h₂ h₃ ht
    have law := mul_sin_diracAngle h₁ h₂ h₃ ht
    rw [← hα, ← hβ] at law
    rw [← hα] at ca
    rw [← hβ] at cb
    have re0 : t₁ + t₂ * Real.cos α + t₃ * Real.cos β = 0 := by
      rw [ca, cb]
      field_simp
      ring
    have val : ∀ (θ x : ℝ), (θ : Real.Angle) = x → exp (θ * I) = Real.cos x + Real.sin x * I := by
      intro θ x e
      rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← Real.Angle.cos_coe θ, ← Real.Angle.sin_coe θ,
        e, Real.Angle.cos_coe, Real.Angle.sin_coe]
    have re0' : (t₁ : ℂ) + t₂ * Real.cos α + t₃ * Real.cos β = 0 := by exact_mod_cast re0
    have law' : (t₂ : ℂ) * Real.sin α = t₃ * Real.sin β := by exact_mod_cast law
    rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← Real.Angle.coe_neg] at e2
      rw [strainedFactor, val _ _ e1, val _ _ e2, Real.cos_neg, Real.sin_neg, ofReal_neg]
      linear_combination re0' + I * law'
    · rw [← Real.Angle.coe_neg] at e1
      rw [strainedFactor, val _ _ e1, val _ _ e2, Real.cos_neg, Real.sin_neg, ofReal_neg]
      linear_combination re0' - I * law'

/-- **The two bands touch somewhere exactly if the hoppings satisfy the triangle
inequalities.** -/
theorem exists_strainedFactor_eq_zero_iff :
    (∃ θ₁ θ₂, strainedFactor t₁ t₂ t₃ θ₁ θ₂ = 0) ↔ IsTriangle t₁ t₂ t₃ := by
  constructor
  · rintro ⟨θ₁, θ₂, h⟩
    exact ((strainedFactor_eq_zero_iff h₁ h₂ h₃ θ₁ θ₂).1 h).1
  · intro ht
    refine ⟨diracAngle₁ t₁ t₂ t₃, -diracAngle₂ t₁ t₂ t₃, ?_⟩
    exact (strainedFactor_eq_zero_iff h₁ h₂ h₃ _ _).2
      ⟨ht, Or.inl ⟨rfl, Real.Angle.coe_neg _⟩⟩

/-- **Two Dirac points**: for a proper triangle `f` vanishes at `(α, -β)` and at `(-α, β)`, which
differ modulo `2π`, and nowhere else. -/
theorem exists_two_dirac_points (s₁ : t₁ < t₂ + t₃) (s₂ : t₂ < t₁ + t₃) (s₃ : t₃ < t₁ + t₂) :
    ∃ α β : ℝ, strainedFactor t₁ t₂ t₃ α (-β) = 0 ∧ strainedFactor t₁ t₂ t₃ (-α) β = 0
      ∧ (α : Real.Angle) ≠ ((-α : ℝ) : Real.Angle)
      ∧ ∀ θ₁ θ₂ : ℝ, strainedFactor t₁ t₂ t₃ θ₁ θ₂ = 0 →
        ((θ₁ : Real.Angle) = α ∧ (θ₂ : Real.Angle) = ((-β : ℝ) : Real.Angle))
          ∨ ((θ₁ : Real.Angle) = ((-α : ℝ) : Real.Angle) ∧ (θ₂ : Real.Angle) = β) := by
  have ht : IsTriangle t₁ t₂ t₃ := ⟨s₁.le, s₂.le, s₃.le⟩
  refine ⟨diracAngle₁ t₁ t₂ t₃, diracAngle₂ t₁ t₂ t₃, ?_, ?_, ?_, fun θ₁ θ₂ h => ?_⟩
  · exact (strainedFactor_eq_zero_iff h₁ h₂ h₃ _ _).2
      ⟨ht, Or.inl ⟨rfl, Real.Angle.coe_neg _⟩⟩
  · exact (strainedFactor_eq_zero_iff h₁ h₂ h₃ _ _).2
      ⟨ht, Or.inr ⟨Real.Angle.coe_neg _, rfl⟩⟩
  · have hp : 0 < (t₁ + t₂ + t₃) * (t₂ + t₃ - t₁) * (t₁ + t₃ - t₂) * (t₁ + t₂ - t₃) :=
      mul_pos (mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)) (by linarith)
    have a : ((t₃ ^ 2 - t₁ ^ 2 - t₂ ^ 2) / (2 * t₁ * t₂)) ^ 2 < 1 := by
      rw [← sub_pos, one_sub_sq_cos h₁.ne' h₂.ne']
      exact div_pos hp (by positivity)
    rw [sq_lt_one_iff_abs_lt_one, abs_lt] at a
    have pos : 0 < Real.sin (diracAngle₁ t₁ t₂ t₃) :=
      Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.2 a.2)
        ((Real.arccos_le_pi _).lt_of_ne fun h => not_le.2 a.1 (Real.arccos_eq_pi.1 h))
    rw [Real.Angle.coe_neg, Ne, Real.Angle.eq_neg_self_iff, ← Real.Angle.sin_eq_zero_iff,
      Real.Angle.sin_coe]
    exact pos.ne'
  · rw [Real.Angle.coe_neg, Real.Angle.coe_neg]
    exact ((strainedFactor_eq_zero_iff h₁ h₂ h₃ θ₁ θ₂).1 h).2

/-- **The Dirac points have merged**: if one hopping is the sum of the other two, `f` vanishes at
exactly one momentum modulo `2π`, and `θ` and `-θ` are the same there. -/
theorem exists_merged_dirac_point (h : t₁ = t₂ + t₃ ∨ t₂ = t₁ + t₃ ∨ t₃ = t₁ + t₂) :
    ∃ α β : ℝ, strainedFactor t₁ t₂ t₃ α β = 0
      ∧ (α : Real.Angle) = ((-α : ℝ) : Real.Angle) ∧ (β : Real.Angle) = ((-β : ℝ) : Real.Angle)
      ∧ ∀ θ₁ θ₂ : ℝ, strainedFactor t₁ t₂ t₃ θ₁ θ₂ = 0 →
        (θ₁ : Real.Angle) = α ∧ (θ₂ : Real.Angle) = β := by
  have ht : IsTriangle t₁ t₂ t₃ := by
    rcases h with h | h | h <;> exact ⟨by linarith, by linarith, by linarith⟩
  have hp : (t₁ + t₂ + t₃) * (t₂ + t₃ - t₁) * (t₁ + t₃ - t₂) * (t₁ + t₂ - t₃) = 0 := by
    rcases h with h | h | h <;> subst h <;> ring
  obtain ⟨ca, cb⟩ := cos_diracAngle h₁ h₂ h₃ ht
  have self : ∀ x : ℝ, Real.cos x ^ 2 = 1 → (x : Real.Angle) = -(x : Real.Angle) := fun x hx => by
    rw [Real.Angle.eq_neg_self_iff, ← Real.Angle.sin_eq_zero_iff, Real.Angle.sin_coe]
    exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [Real.sin_sq, hx, sub_self])
  have a : (diracAngle₁ t₁ t₂ t₃ : Real.Angle) = -(diracAngle₁ t₁ t₂ t₃ : Real.Angle) := by
    refine self _ ?_
    rw [ca]
    have := one_sub_sq_cos (t₃ := t₃) h₁.ne' h₂.ne'
    rw [hp, zero_div, sub_eq_zero] at this
    exact this.symm
  have b : (diracAngle₂ t₁ t₂ t₃ : Real.Angle) = -(diracAngle₂ t₁ t₂ t₃ : Real.Angle) := by
    refine self _ ?_
    rw [cb]
    have := one_sub_sq_cos' (t₂ := t₂) h₁.ne' h₃.ne'
    rw [hp, zero_div, sub_eq_zero] at this
    exact this.symm
  refine ⟨diracAngle₁ t₁ t₂ t₃, diracAngle₂ t₁ t₂ t₃, ?_, ?_, ?_, fun θ₁ θ₂ hz => ?_⟩
  · exact (strainedFactor_eq_zero_iff h₁ h₂ h₃ _ _).2 ⟨ht, Or.inl ⟨rfl, b⟩⟩
  · rwa [Real.Angle.coe_neg]
  · rwa [Real.Angle.coe_neg]
  · rcases ((strainedFactor_eq_zero_iff h₁ h₂ h₃ θ₁ θ₂).1 hz).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨e1, e2.trans b.symm⟩
    · exact ⟨e1.trans a.symm, e2⟩

end Positive

/-- **The gap of the strongly strained lattice**: for `t₁ ≥ t₂ + t₃` the smallest distance of the
two bands is `2 (t₁ - t₂ - t₃)`. -/
theorem isLeast_strainedGap {t₁ t₂ t₃ : ℝ} (h₂ : 0 ≤ t₂) (h₃ : 0 ≤ t₃) (h : t₂ + t₃ ≤ t₁) :
    IsLeast (range fun θ : ℝ × ℝ => 2 * ‖strainedFactor t₁ t₂ t₃ θ.1 θ.2‖)
      (2 * (t₁ - t₂ - t₃)) := by
  have h₁ : 0 ≤ t₁ := le_trans (add_nonneg h₂ h₃) h
  refine ⟨⟨(π, π), ?_⟩, ?_⟩
  · have e : strainedFactor t₁ t₂ t₃ π π = ((t₁ - t₂ - t₃ : ℝ) : ℂ) := by
      rw [strainedFactor, exp_pi_mul_I]
      push_cast
      ring
    dsimp only
    rw [e, norm_ofReal_of_nonneg (by linarith)]
  · rintro _ ⟨⟨θ₁, θ₂⟩, rfl⟩
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have e : (t₁ : ℂ) = strainedFactor t₁ t₂ t₃ θ₁ θ₂
        - (t₂ : ℂ) * exp (θ₁ * I) - (t₃ : ℂ) * exp (θ₂ * I) := by
      rw [strainedFactor]
      ring
    have := congrArg norm e
    rw [norm_ofReal_of_nonneg h₁] at this
    have b := (norm_sub_le _ _).trans (add_le_add (norm_sub_le
      (strainedFactor t₁ t₂ t₃ θ₁ θ₂) ((t₂ : ℂ) * exp (θ₁ * I)))
      (le_refl ‖(t₃ : ℂ) * exp (θ₂ * I)‖))
    rw [← this, norm_mul_exp h₂, norm_mul_exp h₃] at b
    linarith

end PhysicsMath.CondensedMatter.GrapheneLayers
