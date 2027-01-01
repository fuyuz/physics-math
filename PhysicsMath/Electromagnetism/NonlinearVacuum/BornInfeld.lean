module

public import PhysicsMath.Electromagnetism.NonlinearVacuum.Birefringence

/-!
# The theory of Born and Infeld

`L = b² (1 - √(1 - 2S/b² - P²/b⁴))`. On a constant magnetic field `B₀` both indices of
refraction are `√(1 + B₀²/b²)`: the theory has no birefringence. The field of a point charge is in
`BornInfeldCharge.lean`; that two photons which collide keep the sum of their helicities is in
`ParticlePhysics/LightByLight/CentreOfMomentum.lean`.

## Physical assumptions
The equations of `Equations.lean` with the Lagrangian of Born and Infeld, an input with one
constant `b`, the largest field.
Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `bornInfeld`

## Main results
- `isBackground_bornInfeld`, `bornInfeld_no_birefringence`: **both waves have
  `n² = 1 + B₀²/b²`**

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

/-- `∂L/∂S` of Born and Infeld. -/
theorem derivS_bornInfeld (hb : b ≠ 0) (h : 0 < 1 - 2 * S / b ^ 2 - P ^ 2 / b ^ 4) :
    derivS (bornInfeld b) S P = (√(1 - 2 * S / b ^ 2 - P ^ 2 / b ^ 4))⁻¹ := by
  have h1 := (((hasDerivAt_radicand_S b S P).sqrt h.ne').const_sub 1).const_mul (b ^ 2)
  refine h1.deriv.trans ?_
  have := (sqrt_pos.2 h).ne'
  field_simp

/-- `∂L/∂P` of Born and Infeld. -/
theorem derivP_bornInfeld (hb : b ≠ 0) (h : 0 < 1 - 2 * S / b ^ 2 - P ^ 2 / b ^ 4) :
    derivP (bornInfeld b) S P = P / (b ^ 2 * √(1 - 2 * S / b ^ 2 - P ^ 2 / b ^ 4)) := by
  have h1 := (((hasDerivAt_radicand_P b S P).sqrt h.ne').const_sub 1).const_mul (b ^ 2)
  refine h1.deriv.trans ?_
  have := (sqrt_pos.2 h).ne'
  field_simp

/-- The Lagrangian is differentiable where the root is that of a positive number. -/
theorem differentiableAt_bornInfeld (h : 0 < 1 - 2 * S / b ^ 2 - P ^ 2 / b ^ 4) :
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

end PhysicsMath.Electromagnetism.NonlinearVacuum
