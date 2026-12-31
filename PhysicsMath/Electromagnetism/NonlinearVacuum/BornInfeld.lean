module

public import PhysicsMath.Electromagnetism.Electrostatics.Coulomb
public import PhysicsMath.Electromagnetism.NonlinearVacuum.Birefringence
public import PhysicsMath.Mathematics.QuarticRootIntegral
public import PhysicsMath.Mathematics.RadialIntegralThree

/-!
# The theory of Born and Infeld

`L = b² (1 - √(1 - 2S/b² - P²/b⁴))`. On a constant magnetic field `B₀` both indices of
refraction are `√(1 + B₀²/b²)`: the theory has no birefringence. The field of a point charge `q`
is

`E = (q/4π) / √(r⁴ + r₀⁴)` radially, `r₀⁴ = (q/4πb)²`,

everywhere smaller than `b`, and its energy `(2/3) (q²/4πr₀) ∫₀^∞ dx/√(1 + x⁴)` is finite, unlike
that of Coulomb's field.

## Physical assumptions
The equations of `Equations.lean` with the Lagrangian of Born and Infeld, an input with one
constant `b`, the largest field. The energy density of a static electric field is `E·D - L`.
Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `bornInfeld`, `bornInfeldRadius`, `bornInfeldField`

## Main results
- `isBackground_bornInfeld`, `bornInfeld_no_birefringence`: **both waves have
  `n² = 1 + B₀²/b²`**
- `isNonlinearSolution_bornInfeldField`: **the field of a point charge**
- `radius_bornInfeldField_lt`: it is below `b`
- `integral_bornInfeld_energy`: **its energy is finite**
- `not_integrable_coulomb_energy`: Coulomb's field has no finite energy

## References
- M. Born, L. Infeld, *Foundations of the new field theory*, Proc. R. Soc. Lond. A **144**, 425
  (1934)
- G. Boillat, *Nonlinear Electrodynamics: Lagrangians and Equations of Motion*, J. Math. Phys.
  **11**, 941 (1970)
-/

@[expose] public section

namespace PhysicsMath.Electromagnetism.NonlinearVacuum

open Real Matrix MeasureTheory Set Filter PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology

/-- **The Lagrangian of Born and Infeld** `b² (1 - √(1 - 2S/b² - P²/b⁴))`. -/
noncomputable def bornInfeld (b S P : ℝ) : ℝ :=
  b ^ 2 * (1 - √(1 - 2 * S / b ^ 2 - P ^ 2 / b ^ 4))

variable {b S P : ℝ}

private theorem hasDerivAt_radicand_S (b S P : ℝ) :
    HasDerivAt (fun s => 1 - 2 * s / b ^ 2 - P ^ 2 / b ^ 4) (-(2 / b ^ 2)) S := by
  have h := ((((hasDerivAt_id S).const_mul 2).div_const (b ^ 2)).const_sub 1).sub_const
    (P ^ 2 / b ^ 4)
  rwa [mul_one] at h

private theorem hasDerivAt_radicand_P (b S P : ℝ) :
    HasDerivAt (fun p => 1 - 2 * S / b ^ 2 - p ^ 2 / b ^ 4) (-(2 * P / b ^ 4)) P := by
  refine (((hasDerivAt_pow 2 P).div_const (b ^ 4)).const_sub (1 - 2 * S / b ^ 2)).congr_deriv ?_
  rw [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]

private theorem derivS_bornInfeld (hb : b ≠ 0) (h : 0 < 1 - 2 * S / b ^ 2 - P ^ 2 / b ^ 4) :
    derivS (bornInfeld b) S P = (√(1 - 2 * S / b ^ 2 - P ^ 2 / b ^ 4))⁻¹ := by
  have h1 := (((hasDerivAt_radicand_S b S P).sqrt h.ne').const_sub 1).const_mul (b ^ 2)
  refine h1.deriv.trans ?_
  have := (sqrt_pos.2 h).ne'
  field_simp

private theorem derivP_bornInfeld (hb : b ≠ 0) (h : 0 < 1 - 2 * S / b ^ 2 - P ^ 2 / b ^ 4) :
    derivP (bornInfeld b) S P = P / (b ^ 2 * √(1 - 2 * S / b ^ 2 - P ^ 2 / b ^ 4)) := by
  have h1 := (((hasDerivAt_radicand_P b S P).sqrt h.ne').const_sub 1).const_mul (b ^ 2)
  refine h1.deriv.trans ?_
  have := (sqrt_pos.2 h).ne'
  field_simp

private theorem differentiableAt_bornInfeld (h : 0 < 1 - 2 * S / b ^ 2 - P ^ 2 / b ^ 4) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => bornInfeld b p.1 p.2) (S, P) := by
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => 1 - 2 * p.1 / b ^ 2 - p.2 ^ 2 / b ^ 4) (S, P) := by
    fun_prop
  exact ((h1.sqrt h.ne').const_sub 1).const_mul (b ^ 2)

/-- **The derivatives of the Lagrangian of Born and Infeld at a magnetic field** `B₀`:
`L_S = 1/n`, `L_SS = 1/(b² n³)`, `L_PP = 1/(b² n)` with `n² = 1 + B₀²/b²`. -/
theorem isBackground_bornInfeld (hb : b ≠ 0) (B₀ : Space) :
    IsBackground (bornInfeld b) B₀ (√(1 + B₀ ⬝ᵥ B₀ / b ^ 2))⁻¹
      ((b ^ 2 * √(1 + B₀ ⬝ᵥ B₀ / b ^ 2) ^ 3)⁻¹)
      ((b ^ 2 * √(1 + B₀ ⬝ᵥ B₀ / b ^ 2))⁻¹) := by
  have hB : 0 ≤ B₀ ⬝ᵥ B₀ := Finset.sum_nonneg fun i _ => mul_self_nonneg (B₀ i)
  set S₀ := -(B₀ ⬝ᵥ B₀) / 2 with hS₀
  have hu : 1 - 2 * S₀ / b ^ 2 - (0 : ℝ) ^ 2 / b ^ 4 = 1 + B₀ ⬝ᵥ B₀ / b ^ 2 := by
    rw [hS₀]
    ring
  have hu0 : 0 < 1 + B₀ ⬝ᵥ B₀ / b ^ 2 := by positivity
  have hs : √(1 + B₀ ⬝ᵥ B₀ / b ^ 2) ≠ 0 := (sqrt_pos.2 hu0).ne'
  have hs2 : √(1 + B₀ ⬝ᵥ B₀ / b ^ 2) ^ 2 = 1 + B₀ ⬝ᵥ B₀ / b ^ 2 := sq_sqrt hu0.le
  have hcont : Continuous fun p : ℝ × ℝ => 1 - 2 * p.1 / b ^ 2 - p.2 ^ 2 / b ^ 4 := by fun_prop
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (S₀, 0), 0 < 1 - 2 * p.1 / b ^ 2 - p.2 ^ 2 / b ^ 4 :=
    hcont.continuousAt.eventually_const_lt (by simpa only [hu] using hu0)
  have hrad : HasFDerivAt (fun p : ℝ × ℝ => 1 - 2 * p.1 / b ^ 2 - p.2 ^ 2 / b ^ 4)
      ((-(2 / b ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (S₀, 0) := by
    have h1 := ((((hasFDerivAt_fst (𝕜 := ℝ) (p := (S₀, (0 : ℝ)))).const_mul 2).mul_const
      (b ^ 2)⁻¹).const_sub 1).sub (((hasFDerivAt_snd (𝕜 := ℝ) (p := (S₀, (0 : ℝ)))).pow 2
        ).mul_const (b ^ 4)⁻¹)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
    ring
  have hsqrt := hrad.sqrt (by simpa only [hu] using hu0.ne')
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hS₀, derivS_bornInfeld hb (by rw [hu]; exact hu0), hu]
  · rw [← hS₀, derivP_bornInfeld hb (by rw [hu]; exact hu0), zero_div]
  · have h1 := (hasDerivAt_inv (x := √(1 - 2 * S₀ / b ^ 2 - (0 : ℝ) ^ 2 / b ^ 4))
      (by rw [hu]; exact hs)).comp_hasFDerivAt (S₀, (0 : ℝ)) hsqrt
    refine (h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq ?_
    · simp only [hu, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst',
        smul_eq_mul]
      field_simp
    · filter_upwards [hev] with p hp
      rw [derivS_bornInfeld hb hp, Function.comp_apply]
  · have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := (S₀, (0 : ℝ)))).mul
      (((hasDerivAt_inv (x := b ^ 2 * √(1 - 2 * S₀ / b ^ 2 - (0 : ℝ) ^ 2 / b ^ 4))
        (by rw [hu]; exact mul_ne_zero (pow_ne_zero 2 hb) hs)).comp_hasFDerivAt (S₀, (0 : ℝ))
          (hsqrt.const_mul (b ^ 2))))
    refine (h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq ?_
    · simp only [hu, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        ContinuousLinearMap.coe_snd', Function.comp_apply, smul_eq_mul, zero_mul, zero_add]
    · filter_upwards [hev] with p hp
      rw [derivP_bornInfeld hb hp, div_eq_mul_inv, Pi.mul_apply, Function.comp_apply]

/-- **Born and Infeld's theory has no birefringence**: on the field `B z` both linear waves
exist exactly if `ω² (1 + B²/b²) = κ²`. -/
theorem bornInfeld_no_birefringence (hb : b ≠ 0) {B ω κ : ℝ} {m z : Space}
    (h : IsTransverseFrame m z) (hκ : κ ≠ 0) :
    ∃ γ α β : ℝ, IsBackground (bornInfeld b) (B • z) γ α β ∧
      ((∃ b₁ : Space, IsLinearSolution γ α β (B • z) (cosineWave ω (κ • m) z)
          (cosineWave ω (κ • m) b₁)) ↔ ω ^ 2 * (1 + B ^ 2 / b ^ 2) = κ ^ 2)
      ∧ ((∃ e₁ : Space, IsLinearSolution γ α β (B • z) (cosineWave ω (κ • m) e₁)
          (cosineWave ω (κ • m) z)) ↔ ω ^ 2 * (1 + B ^ 2 / b ^ 2) = κ ^ 2) := by
  have hBB : (B • z) ⬝ᵥ (B • z) = B ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, h.unit_field, smul_eq_mul, smul_eq_mul, mul_one, sq]
  have hg := isBackground_bornInfeld hb (B • z)
  rw [hBB] at hg
  have hu0 : 0 < 1 + B ^ 2 / b ^ 2 := by positivity
  set n := √(1 + B ^ 2 / b ^ 2) with hn
  have hn0 : n ≠ 0 := (sqrt_pos.2 hu0).ne'
  have hn2 : n ^ 2 = 1 + B ^ 2 / b ^ 2 := sq_sqrt hu0.le
  have hγ : n⁻¹ ≠ 0 := inv_ne_zero hn0
  refine ⟨_, _, _, hg, ?_, ?_⟩
  · rw [exists_isLinearSolution_parallel_iff h hγ hκ, ← hn2]
    have e : n⁻¹ + (b ^ 2 * n)⁻¹ * B ^ 2 = n⁻¹ * n ^ 2 := by
      rw [hn2]
      ring
    rw [e, show ω ^ 2 * (n⁻¹ * n ^ 2) = n⁻¹ * (ω ^ 2 * n ^ 2) by ring, mul_right_inj' hγ]
  · rw [exists_isLinearSolution_perpendicular_iff h hγ hκ, ← hn2]
    have e : n⁻¹ - (b ^ 2 * n ^ 3)⁻¹ * B ^ 2 = n⁻¹ * (n ^ 2)⁻¹ := by
      have h1 : B ^ 2 / b ^ 2 = n ^ 2 - 1 := by rw [hn2]; ring
      have h2 : (b ^ 2 * n ^ 3)⁻¹ * B ^ 2 = (n ^ 3)⁻¹ * (B ^ 2 / b ^ 2) := by
        rw [mul_inv]
        ring
      rw [h2, h1]
      field_simp
      ring
    have hn2' : n ^ 2 ≠ 0 := pow_ne_zero 2 hn0
    rw [e]
    constructor
    · intro h1
      field_simp at h1
      linear_combination h1
    · intro h1
      rw [← h1]
      field_simp

/-! ### The point charge -/

/-- The radius `r₀ = √(|q|/4πb)` inside which the field of a point charge stops growing. -/
noncomputable def bornInfeldRadius (b q : ℝ) : ℝ := √(|q| / (4 * π * b))

/-- **The field of a point charge**: `(q/4π)/√(r⁴ + r₀⁴)`, radially. -/
noncomputable def bornInfeldField (b q : ℝ) (x : Space) : Space :=
  (q / (4 * π * radius x * √(radius x ^ 4 + bornInfeldRadius b q ^ 4))) • x

variable {q : ℝ}

theorem bornInfeldRadius_pos (hb : 0 < b) (hq : q ≠ 0) : 0 < bornInfeldRadius b q :=
  sqrt_pos.2 (div_pos (abs_pos.2 hq) (mul_pos (mul_pos four_pos pi_pos) hb))

private theorem bornInfeldRadius_pow_four (hb : 0 < b) (q : ℝ) :
    bornInfeldRadius b q ^ 4 = (q / (4 * π * b)) ^ 2 := by
  have h : 0 ≤ |q| / (4 * π * b) :=
    div_nonneg (abs_nonneg q) (mul_pos (mul_pos four_pos pi_pos) hb).le
  rw [bornInfeldRadius, show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt h, div_pow, sq_abs, div_pow]

private theorem dotProduct_bornInfeldField {x : Space} (hx : x ≠ 0) :
    bornInfeldField b q x ⬝ᵥ bornInfeldField b q x
      = (q / (4 * π)) ^ 2 / (radius x ^ 4 + bornInfeldRadius b q ^ 4) := by
  have hr := radius_pos hx
  have hr4 := pow_pos hr 4
  have h4 : 0 ≤ bornInfeldRadius b q ^ 4 := by
    unfold bornInfeldRadius
    positivity
  have hs : 0 < radius x ^ 4 + bornInfeldRadius b q ^ 4 := add_pos_of_pos_of_nonneg hr4 h4
  have hxx : x ⬝ᵥ x = radius x ^ 2 := by rw [radius_sq, radiusSq_eq_dotProduct]
  have hw := sq_sqrt hs.le
  rw [bornInfeldField, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hxx]
  have := (sqrt_pos.2 hs).ne'
  have := hr.ne'
  have := pi_ne_zero
  rw [eq_div_iff hs.ne']
  field_simp
  rw [hw]

/-- **The field stays below `b`** at every point away from the charge. -/
theorem radius_bornInfeldField_lt (hb : 0 < b) (q : ℝ) {x : Space} (hx : x ≠ 0) :
    radius (bornInfeldField b q x) < b := by
  have hr4 := pow_pos (radius_pos hx) 4
  have h4 := bornInfeldRadius_pow_four hb q
  have hs : 0 < radius x ^ 4 + bornInfeldRadius b q ^ 4 :=
    add_pos_of_pos_of_nonneg hr4 (by rw [h4]; positivity)
  refine lt_of_pow_lt_pow_left₀ 2 hb.le ?_
  rw [radius_sq, radiusSq_eq_dotProduct, dotProduct_bornInfeldField hx, div_lt_iff₀ hs, h4]
  have e : b ^ 2 * (radius x ^ 4 + (q / (4 * π * b)) ^ 2)
      = (q / (4 * π)) ^ 2 + b ^ 2 * radius x ^ 4 := by
    have := hb.ne'
    have := pi_ne_zero
    field_simp
    ring
  rw [e]
  exact lt_add_of_pos_right _ (mul_pos (pow_pos hb 2) hr4)

private theorem radicand_pos (hb : 0 < b) (q : ℝ) {x : Space} (hx : x ≠ 0) :
    0 < 1 - 2 * fieldInvariantS (bornInfeldField b q x) 0 / b ^ 2 - (0 : ℝ) ^ 2 / b ^ 4 := by
  have h := pow_lt_pow_left₀ (radius_bornInfeldField_lt hb q hx) (radius_nonneg _) two_ne_zero
  rw [radius_sq, radiusSq_eq_dotProduct] at h
  have e : 1 - 2 * fieldInvariantS (bornInfeldField b q x) 0 / b ^ 2 - (0 : ℝ) ^ 2 / b ^ 4
      = 1 - bornInfeldField b q x ⬝ᵥ bornInfeldField b q x / b ^ 2 := by
    rw [fieldInvariantS, dotProduct_zero]
    ring
  rw [e, sub_pos, div_lt_one (pow_pos hb 2)]
  exact h

/-- The displacement of the field of a point charge is Coulomb's field, and `H` vanishes. -/
private theorem displacement_bornInfeldField (hb : 0 < b) (q : ℝ) {x : Space} (hx : x ≠ 0) :
    displacement (bornInfeld b) (bornInfeldField b q x) 0 = coulombField q x
      ∧ magnetizingField (bornInfeld b) (bornInfeldField b q x) 0 = 0 := by
  have hP : fieldInvariantP (bornInfeldField b q x) 0 = 0 := dotProduct_zero _
  have hpos := radicand_pos hb q hx
  have hDP := derivP_bornInfeld (P := 0) hb.ne' hpos
  rw [zero_div] at hDP
  refine ⟨?_, by rw [magnetizingField, hP, hDP, zero_smul, smul_zero, sub_zero]⟩
  rw [displacement, hP, smul_zero, add_zero, derivS_bornInfeld hb.ne' hpos, bornInfeldField,
    smul_smul, coulombField]
  congr 1
  have hr := radius_pos hx
  have hr4 := pow_pos hr 4
  have h4 := bornInfeldRadius_pow_four hb q
  have hs : 0 < radius x ^ 4 + bornInfeldRadius b q ^ 4 :=
    add_pos_of_pos_of_nonneg hr4 (by rw [h4]; positivity)
  have hrad : 1 - 2 * fieldInvariantS (bornInfeldField b q x) 0 / b ^ 2 - (0 : ℝ) ^ 2 / b ^ 4
      = (radius x ^ 2 / √(radius x ^ 4 + bornInfeldRadius b q ^ 4)) ^ 2 := by
    rw [fieldInvariantS, dotProduct_zero, dotProduct_bornInfeldField hx, div_pow (radius x ^ 2),
      sq_sqrt hs.le, h4]
    have h5 : radius x ^ 4 + (q / (4 * π * b)) ^ 2 ≠ 0 := by
      rw [← h4]
      exact hs.ne'
    have := hb.ne'
    have := pi_ne_zero
    field_simp
    ring
  rw [← bornInfeldField, hrad, sqrt_sq (div_nonneg (sq_nonneg _) (sqrt_nonneg _))]
  have := (sqrt_pos.2 hs).ne'
  have := hr.ne'
  have := pi_ne_zero
  field_simp

private theorem hasFDerivAt_radius {x : Space} (hx : x ≠ 0) :
    ∃ R : Space →L[ℝ] ℝ, HasFDerivAt radius R x ∧ ∀ i, R (Pi.single i 1) = x i / radius x := by
  have h1 : HasFDerivAt (fun y : Space => ∑ i, y i ^ 2)
      (∑ i, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    refine ((hasFDerivAt_apply (𝕜 := ℝ) i x).pow 2).congr_fderiv ?_
    simp
  have h0 : (∑ i, x i ^ 2) ≠ 0 := (radiusSq_pos hx).ne'
  have h2 := h1.sqrt h0
  refine ⟨_, h2, fun i => ?_⟩
  have e : √(∑ i, x i ^ 2) = radius x := rfl
  have hr := (radius_pos hx).ne'
  simp [e, Pi.single_apply]
  field_simp

/-- A central field `g(r) x` with a differentiable profile has no curl. -/
private theorem curl_central {g : ℝ → ℝ} {x : Space} (hx : x ≠ 0)
    (hg : DifferentiableAt ℝ g (radius x)) (i j : Fin 3) :
    partialDeriv i (fun y : Space => g (radius y) * y j) x
      = partialDeriv j (fun y : Space => g (radius y) * y i) x := by
  obtain ⟨R, hR, hRi⟩ := hasFDerivAt_radius hx
  have h : ∀ i j : Fin 3, partialDeriv i (fun y : Space => g (radius y) * y j) x
      = g (radius x) * (Pi.single i 1 : Space) j + x j * (deriv g (radius x) * (x i / radius x)) := by
    intro i j
    have h1 := (hg.hasDerivAt.comp_hasFDerivAt x hR).mul (hasFDerivAt_apply (𝕜 := ℝ) j x)
    rw [partialDeriv, show (fun y : Space => g (radius y) * y j)
      = (g ∘ radius) * fun y => y j from rfl, h1.fderiv]
    simp [hRi]
  rw [h, h]
  have e : (Pi.single i 1 : Space) j = (Pi.single j 1 : Space) i := by
    simp [Pi.single_apply, eq_comm]
  rw [e]
  ring

private theorem differentiableAt_bornInfeldField (hb : 0 < b) (q : ℝ) {x : Space} (hx : x ≠ 0) :
    DifferentiableAt ℝ (bornInfeldField b q) x
      ∧ ∀ i j : Fin 3, partialDeriv i (fun y => bornInfeldField b q y j) x
        = partialDeriv j (fun y => bornInfeldField b q y i) x := by
  have hr := radius_pos hx
  have hs : 0 < radius x ^ 4 + bornInfeldRadius b q ^ 4 :=
    add_pos_of_pos_of_nonneg (pow_pos hr 4) (by rw [bornInfeldRadius_pow_four hb]; positivity)
  set g : ℝ → ℝ := fun r => q / (4 * π * r * √(r ^ 4 + bornInfeldRadius b q ^ 4)) with hg
  have hgd : DifferentiableAt ℝ g (radius x) := by
    refine (differentiableAt_const q).div ?_
      (mul_ne_zero (mul_ne_zero (by positivity) hr.ne') (sqrt_pos.2 hs).ne')
    exact (by fun_prop : DifferentiableAt ℝ (fun r : ℝ => 4 * π * r) (radius x)).mul
      (((differentiableAt_id.pow 4).add_const _).sqrt hs.ne')
  obtain ⟨R, hR, -⟩ := hasFDerivAt_radius hx
  refine ⟨?_, fun i j => curl_central hx hgd i j⟩
  exact ((hgd.comp x hR.differentiableAt).smul differentiableAt_id :
    DifferentiableAt ℝ (fun y => g (radius y) • y) x)

private theorem divergence_coulombField {x : Space} (q : ℝ) (hx : x ≠ 0) :
    ∑ i, partialDeriv i (fun y => coulombField q y i) x = 0 := by
  have h1 : divergence (negGrad (coulombPotential q)) x = 0 := by
    rw [divergence_negGrad, (isHarmonicOn_coulombPotential q).2 x hx, neg_zero]
  have hev : ∀ᶠ y in 𝓝 x, negGrad (coulombPotential q) y = coulombField q y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact negGrad_coulombPotential q hy
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun y => coulombField q y i) =ᶠ[𝓝 x] fun y => negGrad (coulombPotential q) y i := by
    filter_upwards [hev] with y hy
    rw [hy]
  rw [partialDeriv, partialDeriv, e.fderiv_eq]

private theorem differentiableAt_coulombField {x : Space} (q : ℝ) (hx : x ≠ 0) :
    DifferentiableAt ℝ (coulombField q) x := by
  obtain ⟨R, hR, -⟩ := hasFDerivAt_radius hx
  have hr := radius_pos hx
  have h0 : DifferentiableAt ℝ (fun y => 4 * π * radius y ^ 3) x :=
    (hR.differentiableAt.fun_pow 3).const_mul (4 * π)
  have h1 : DifferentiableAt ℝ (fun y => q / (4 * π * radius y ^ 3)) x := by
    simp only [div_eq_mul_inv q]
    exact (h0.fun_inv (mul_ne_zero (by positivity) (pow_ne_zero 3 hr.ne'))).const_mul q
  exact h1.fun_smul differentiableAt_id

/-- **The field of a point charge** solves the equations of Born and Infeld everywhere away from
the charge, with `B = 0`. -/
theorem isNonlinearSolution_bornInfeldField (hb : 0 < b) (q : ℝ) :
    IsNonlinearSolution (bornInfeld b) (fun x => bornInfeldField b q (spatial x)) (fun _ => 0)
      {x | spatial x ≠ 0} := by
  have hev : ∀ x : FourVector, spatial x ≠ 0 → ∀ᶠ y in 𝓝 x,
      displacement (bornInfeld b) (bornInfeldField b q (spatial y)) 0 = coulombField q (spatial y)
        ∧ magnetizingField (bornInfeld b) (bornInfeldField b q (spatial y)) 0 = 0 := by
    intro x hx
    filter_upwards [(isOpen_ne.preimage spatial.continuous).mem_nhds hx] with y hy
    exact displacement_bornInfeldField hb q hy
  have hD : ∀ x : FourVector, spatial x ≠ 0 →
      (fun y => displacement (bornInfeld b) (bornInfeldField b q (spatial y)) 0)
        =ᶠ[𝓝 x] fun y => coulombField q (spatial y) := fun x hx =>
    (hev x hx).mono fun y hy => hy.1
  have hH : ∀ x : FourVector, spatial x ≠ 0 →
      (fun y => magnetizingField (bornInfeld b) (bornInfeldField b q (spatial y)) 0)
        =ᶠ[𝓝 x] fun _ => 0 := fun x hx => (hev x hx).mono fun y hy => hy.2
  have hcomp : ∀ (f : Space → Space) (x : FourVector), DifferentiableAt ℝ f (spatial x) →
      DifferentiableAt ℝ (fun y => f (spatial y)) x := fun f x hf =>
    hf.comp x spatial.differentiableAt
  refine ⟨fun x hx => hcomp _ x (differentiableAt_bornInfeldField hb q hx).1,
    fun _ _ => differentiableAt_const _, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx i => ?_, fun x _ => ?_, fun x hx i => ?_⟩
  · have hP : fieldInvariantP (bornInfeldField b q (spatial x)) 0 = 0 := dotProduct_zero _
    rw [hP]
    exact differentiableAt_bornInfeld (radicand_pos hb q hx)
  · exact (hcomp _ x (differentiableAt_coulombField q hx)).congr_of_eventuallyEq (hD x hx)
  · exact (differentiableAt_const (0 : Space)).congr_of_eventuallyEq (hH x hx)
  · rw [spatialDiv, ← divergence_coulombField q hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (fun y => displacement (bornInfeld b) (bornInfeldField b q (spatial y)) 0 i)
        =ᶠ[𝓝 x] fun y => coulombField q (spatial y) i := (hD x hx).mono fun y hy => by
      exact congrFun hy i
    have hd := differentiableAt_pi.1 (differentiableAt_coulombField q hx) i
    rw [partialDeriv, e.fderiv_eq, ← partialDeriv,
      partialDeriv_succ_comp_spatial (f := fun z => coulombField q z i) hd]
  · have h1 : ∀ (μ : Fin 4) (j : Fin 3), partialDeriv μ
        (fun y => magnetizingField (bornInfeld b) (bornInfeldField b q (spatial y)) 0 j) x = 0 := by
      intro μ j
      have e : (fun y => magnetizingField (bornInfeld b) (bornInfeldField b q (spatial y)) 0 j)
          =ᶠ[𝓝 x] fun _ => (0 : ℝ) := (hH x hx).mono fun y hy => by exact congrFun hy j
      rw [partialDeriv, e.fderiv_eq, fderiv_fun_const]
      rfl
    have h2 : partialDeriv 0
        (fun y => displacement (bornInfeld b) (bornInfeldField b q (spatial y)) 0 i) x = 0 := by
      have e : (fun y => displacement (bornInfeld b) (bornInfeldField b q (spatial y)) 0 i)
          =ᶠ[𝓝 x] fun y => coulombField q (spatial y) i := (hD x hx).mono fun y hy => by
        exact congrFun hy i
      have hd := differentiableAt_pi.1 (differentiableAt_coulombField q hx) i
      rw [partialDeriv, e.fderiv_eq, ← partialDeriv,
        partialDeriv_zero_comp_spatial (f := fun z => coulombField q z i) hd]
    rw [h2, sub_zero]
    fin_cases i <;> simp [spatialCurl, h1]
  · simp [spatialDiv, partialDeriv]
  · have hd := differentiableAt_pi.1 (differentiableAt_bornInfeldField hb q hx).1
    have hc := (differentiableAt_bornInfeldField hb q hx).2
    have h1 : ∀ (i j : Fin 3), partialDeriv i.succ (fun y => bornInfeldField b q (spatial y) j) x
        = partialDeriv i (fun y => bornInfeldField b q y j) (spatial x) := fun i j =>
      partialDeriv_succ_comp_spatial (f := fun z => bornInfeldField b q z j) (hd j) i
    have h0 : partialDeriv 0 (fun _ : FourVector => (0 : Space) i) x = 0 := by
      simp [partialDeriv]
    rw [h0, add_zero]
    have a1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
    have a2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
    have a3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
    rw [spatialCurl, a1, a2, a3]
    simp only [h1]
    fin_cases i <;> simp [hc 1 2, hc 2 0, hc 0 1]

/-- The energy density `E·D - L` of the field of a point charge. -/
private theorem energyDensity_eq (hb : 0 < b) (hq : q ≠ 0) {x : Space} (hx : x ≠ 0) :
    bornInfeldField b q x ⬝ᵥ displacement (bornInfeld b) (bornInfeldField b q x) 0
        - bornInfeld b (fieldInvariantS (bornInfeldField b q x) 0) 0
      = b ^ 2 * (√(radius x ^ 4 + bornInfeldRadius b q ^ 4) - radius x ^ 2) / radius x ^ 2 := by
  have hr := radius_pos hx
  have h4 := bornInfeldRadius_pow_four hb q
  have h0 := bornInfeldRadius_pos hb hq
  have hs : 0 < radius x ^ 4 + bornInfeldRadius b q ^ 4 :=
    add_pos (pow_pos hr 4) (pow_pos h0 4)
  set w := √(radius x ^ 4 + bornInfeldRadius b q ^ 4) with hw
  have hw0 : 0 < w := sqrt_pos.2 hs
  have hw2 : w ^ 2 = radius x ^ 4 + bornInfeldRadius b q ^ 4 := sq_sqrt hs.le
  have hqb : (q / (4 * π)) ^ 2 = b ^ 2 * bornInfeldRadius b q ^ 4 := by
    rw [h4]
    have := hb.ne'
    have := pi_ne_zero
    field_simp
  have hEE : bornInfeldField b q x ⬝ᵥ bornInfeldField b q x
      = b ^ 2 * bornInfeldRadius b q ^ 4 / w ^ 2 := by
    rw [dotProduct_bornInfeldField hx, hqb, hw2]
  have hED : bornInfeldField b q x ⬝ᵥ coulombField q x
      = (q / (4 * π)) ^ 2 / (radius x ^ 2 * w) := by
    have hxx : x ⬝ᵥ x = radius x ^ 2 := by rw [radius_sq, radiusSq_eq_dotProduct]
    rw [bornInfeldField, coulombField, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hxx, ← hw]
    have := hw0.ne'
    have := hr.ne'
    have := pi_ne_zero
    field_simp
  have hL : bornInfeld b (fieldInvariantS (bornInfeldField b q x) 0) 0
      = b ^ 2 * (1 - radius x ^ 2 / w) := by
    have e : 1 - 2 * fieldInvariantS (bornInfeldField b q x) 0 / b ^ 2 - (0 : ℝ) ^ 2 / b ^ 4
        = (radius x ^ 2 / w) ^ 2 := by
      have h5 : bornInfeldRadius b q ^ 4 = w ^ 2 - radius x ^ 4 := by rw [hw2]; ring
      rw [fieldInvariantS, dotProduct_zero, hEE, h5]
      have := hw0.ne'
      have := hb.ne'
      field_simp
      ring
    rw [bornInfeld, e, sqrt_sq (div_nonneg (sq_nonneg _) hw0.le)]
  rw [(displacement_bornInfeldField hb q hx).1, hED, hqb, hL]
  have h5 : bornInfeldRadius b q ^ 4 = w ^ 2 - radius x ^ 4 := by rw [hw2]; ring
  rw [h5]
  have := hw0.ne'
  have := hr.ne'
  field_simp
  ring

/-- **The field of a point charge has the finite energy**
`(2/3) (q²/4πr₀) ∫₀^∞ dx/√(1 + x⁴)`. -/
theorem integral_bornInfeld_energy (hb : 0 < b) (hq : q ≠ 0) :
    IntegrableOn (fun x : Space => bornInfeldField b q x
        ⬝ᵥ displacement (bornInfeld b) (bornInfeldField b q x) 0
        - bornInfeld b (fieldInvariantS (bornInfeldField b q x) 0) 0) {0}ᶜ
      ∧ ∫ x : Space, (bornInfeldField b q x
          ⬝ᵥ displacement (bornInfeld b) (bornInfeldField b q x) 0
          - bornInfeld b (fieldInvariantS (bornInfeldField b q x) 0) 0)
        = 2 / 3 * (q ^ 2 / (4 * π * bornInfeldRadius b q))
          * ∫ t in Ioi (0 : ℝ), (√(1 + t ^ 4))⁻¹ := by
  set r₀ := bornInfeldRadius b q with hr₀
  have h0 : 0 < r₀ := bornInfeldRadius_pos hb hq
  set f : ℝ → ℝ := fun r => b ^ 2 * (√(r ^ 4 + r₀ ^ 4) - r ^ 2) / r ^ 2 with hf
  have hae : (fun x : Space => bornInfeldField b q x
      ⬝ᵥ displacement (bornInfeld b) (bornInfeldField b q x) 0
      - bornInfeld b (fieldInvariantS (bornInfeldField b q x) 0) 0)
        =ᵐ[volume] fun x => f (radius x) := by
    filter_upwards [volume.ae_ne (0 : Space)] with x hx
    exact energyDensity_eq hb hq hx
  -- the radial integral
  have hscale : ∀ t, 0 < t → (t * r₀) ^ 2 * f (t * r₀)
      = b ^ 2 * r₀ ^ 2 * (√(1 + t ^ 4) - t ^ 2) := by
    intro t ht
    have h1 : √((t * r₀) ^ 4 + r₀ ^ 4) = r₀ ^ 2 * √(1 + t ^ 4) := by
      rw [show (t * r₀) ^ 4 + r₀ ^ 4 = (r₀ ^ 2) ^ 2 * (1 + t ^ 4) by ring,
        sqrt_mul (sq_nonneg _), sqrt_sq (sq_nonneg _)]
    have := ht.ne'
    have := h0.ne'
    simp only [hf, h1]
    field_simp
  have hint : IntegrableOn (fun r => r ^ 2 * f r) (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => b ^ 2 * r₀ ^ 2 * (√(1 + t ^ 4) - t ^ 2)) (Ioi 0) :=
      integrableOn_sqrt_one_add_pow_four_sub_sq.const_mul (b ^ 2 * r₀ ^ 2)
    have h2 : IntegrableOn (fun t => (t * r₀) ^ 2 * f (t * r₀)) (Ioi 0) :=
      h1.congr_fun (fun t ht => (hscale t ht).symm) measurableSet_Ioi
    have h3 := (integrableOn_Ioi_comp_mul_right_iff (fun r => r ^ 2 * f r) 0 h0).1 h2
    rwa [zero_mul] at h3
  have hval : ∫ r in Ioi (0 : ℝ), r ^ 2 * f r
      = b ^ 2 * r₀ ^ 3 * (2 / 3 * ∫ t in Ioi (0 : ℝ), (√(1 + t ^ 4))⁻¹) := by
    have h1 := integral_comp_mul_right_Ioi (fun r => r ^ 2 * f r) 0 h0
    rw [zero_mul, setIntegral_congr_fun measurableSet_Ioi hscale, integral_const_mul,
      integral_sqrt_one_add_pow_four_sub_sq, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ h0.ne'] at h1
    rw [← h1]
    ring
  constructor
  · refine Integrable.integrableOn (Integrable.congr ?_ hae.symm)
    have h1 := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (f := f)).2 (by rwa [finrank_euclideanSpace_fin])
    have h2 := (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_of_integrable h1
    refine h2.congr (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, radius_eq_norm]
  · rw [integral_congr_ae hae, integral_comp_radius_fin_three]
    simp only [smul_eq_mul]
    rw [hval]
    have hqb : q ^ 2 = (4 * π * b * r₀ ^ 2) ^ 2 := by
      have h4 := bornInfeldRadius_pow_four hb q
      rw [← hr₀] at h4
      rw [mul_pow (4 * π * b), ← pow_mul, h4]
      have := hb.ne'
      have := pi_ne_zero
      field_simp
    rw [hqb]
    have := h0.ne'
    have := pi_ne_zero
    field_simp

/-- **Coulomb's field has no finite energy**: `E²/2` is not integrable. -/
theorem not_integrable_coulomb_energy (hq : q ≠ 0) :
    ¬ Integrable fun x : Space => coulombField q x ⬝ᵥ coulombField q x / 2 := by
  intro h
  set f : ℝ → ℝ := fun r => (q / (4 * π)) ^ 2 / 2 * (r ^ 4)⁻¹ with hf
  have h1 : Integrable fun x : EuclideanSpace ℝ (Fin 3) => f ‖x‖ := by
    have h2 := (PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_of_integrable h
    refine h2.congr ?_
    filter_upwards [volume.ae_ne (0 : EuclideanSpace ℝ (Fin 3))] with x hx
    have hx' : WithLp.ofLp x ≠ 0 := fun h0 => hx (by
      have := congrArg (WithLp.toLp 2) h0
      simpa using this)
    have hr : radius (WithLp.ofLp x) = ‖x‖ := by rw [radius_eq_norm, WithLp.toLp_ofLp]
    have hxx : WithLp.ofLp x ⬝ᵥ WithLp.ofLp x = ‖x‖ ^ 2 := by
      rw [← hr, radius_sq, radiusSq_eq_dotProduct]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    simp only [Function.comp_apply, coulombField, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hxx, hr, hf]
    have := pi_ne_zero
    field_simp
  have h3 := (integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (f := f)).1 h1
  rw [finrank_euclideanSpace_fin] at h3
  have hc : (q / (4 * π)) ^ 2 / 2 ≠ 0 := by
    have := pi_ne_zero
    positivity
  have h4 : IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Ioi 0) := by
    refine IntegrableOn.congr_fun (Integrable.const_mul h3 ((q / (4 * π)) ^ 2 / 2)⁻¹)
      (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
    have := hr.ne'
    rw [rpow_neg hr.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
    simp only [hf, smul_eq_mul, show 3 - 1 = 2 from rfl]
    have := pi_ne_zero
    field_simp
    norm_num
  exact not_integrableOn_Ioi_rpow _ h4

end PhysicsMath.Electromagnetism.NonlinearVacuum
