module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.Electromagnetism.NonlinearVacuum.Birefringence

/-!
# The vacuum in a magnetic field is birefringent

Weak slowly varying fields are described by the effective Lagrangian of Heisenberg and Euler,
`L = S + κ (4S² + 7P²)` with `κ = 2α²/45m⁴`. On a magnetic field `B` a wave at a right angle to it
has the index of refraction `n` with `n² = 1 + 14κB²/(1 - 4κB²)` if its electric field is along
`B`, and `n² = (1 - 4κB²)/(1 - 12κB²)` if its magnetic field is along `B`; to first order in `κ`
these are `1 + 7κB²` and `1 + 4κB²`. In SI units the difference is between `3.9` and
`4.0 · 10⁻²⁴ B²/T²`.

## Physical assumptions
The effective Lagrangian is an input: the term of fourth order in the fields of the loop of the
electron, for fields that are weak against `m²/e` and vary little over `1/m`. Its part without
electric field follows from the energies of the Landau levels (`HeisenbergEuler.lean`), and both
weights 4 and 7 from the integrand of Heisenberg, Euler and Schwinger (`LightByLight/Weights.lean`).
The equations of `Electromagnetism/NonlinearVacuum/`. Heaviside–Lorentz units with `ħ = c = 1`;
`α = e²/4π`.

## Main definitions
- `weakFieldCoefficient`, `weakFieldLagrangian`, `indexElectricAlong`, `indexMagneticAlong`

## Main results
- `exists_isLinearSolution_weakField`: **the two dispersion relations**
- `hasDerivAt_indexElectricAlong`, `hasDerivAt_indexMagneticAlong`: **`1 + 7κB²` and
  `1 + 4κB²`**
- `vacuum_birefringence_SI`: **the difference in SI units**

## References
- W. Heisenberg, H. Euler, *Folgerungen aus der Diracschen Theorie des Positrons*, Z. Phys.
  **98**, 714 (1936)
- R. Baier, P. Breitenlohner, *The vacuum refraction index in the presence of external fields*,
  Nuovo Cimento B **47**, 117 (1967)
- S. L. Adler, *Photon splitting and photon dispersion in a strong magnetic field*, Ann. Phys.
  **67**, 599 (1971)
- E. Tiesinga, P. J. Mohr, D. B. Newell, B. N. Taylor, *CODATA recommended values of the
  fundamental physical constants: 2018*, Rev. Mod. Phys. **93**, 025010 (2021): the numbers
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.StrongFields

open Real Matrix PhysicsMath.Electromagnetism.NonlinearVacuum
open PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology

/-- The coefficient `κ = 2α²/45m⁴`. -/
noncomputable def weakFieldCoefficient (α m : ℝ) : ℝ := 2 * α ^ 2 / (45 * m ^ 4)

/-- **The effective Lagrangian of weak fields** `S + κ (4S² + 7P²)`. -/
def weakFieldLagrangian (κ S P : ℝ) : ℝ := S + κ * (4 * S ^ 2 + 7 * P ^ 2)

private theorem derivS_weakField (κ S P : ℝ) :
    derivS (weakFieldLagrangian κ) S P = 1 + 8 * κ * S := by
  refine ((hasDerivAt_id S).add ((((hasDerivAt_pow 2 S).const_mul 4).add_const
    (7 * P ^ 2)).const_mul κ)).deriv.trans ?_
  rw [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
  ring

private theorem derivP_weakField (κ S P : ℝ) :
    derivP (weakFieldLagrangian κ) S P = 14 * κ * P := by
  refine ((((hasDerivAt_pow 2 P).const_mul 7).const_add (4 * S ^ 2)).const_mul κ
    |>.const_add S).deriv.trans ?_
  rw [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
  ring

/-- The derivatives of the effective Lagrangian at a magnetic field `B₀`. -/
theorem isBackground_weakField (κ : ℝ) (B₀ : Space) :
    IsBackground (weakFieldLagrangian κ) B₀ (1 - 4 * κ * (B₀ ⬝ᵥ B₀)) (8 * κ) (14 * κ) where
  derivS_eq := by
    rw [derivS_weakField]
    ring
  derivP_eq := by rw [derivP_weakField, mul_zero]
  hasFDerivAt_derivS := by
    simp only [derivS_weakField]
    refine (((hasFDerivAt_fst (𝕜 := ℝ)).const_mul (8 * κ)).const_add 1).congr_fderiv rfl
  hasFDerivAt_derivP := by
    simp only [derivP_weakField]
    exact (hasFDerivAt_snd (𝕜 := ℝ)).const_mul (14 * κ)

/-- The index of refraction with the electric field along `B`. -/
noncomputable def indexElectricAlong (κ B : ℝ) : ℝ := √(1 + 14 * κ * B ^ 2 / (1 - 4 * κ * B ^ 2))

/-- The index of refraction with the magnetic field along `B`. -/
noncomputable def indexMagneticAlong (κ B : ℝ) : ℝ :=
  √((1 - 4 * κ * B ^ 2) / (1 - 12 * κ * B ^ 2))

/-- **The two dispersion relations** `k = n ω` of light on the magnetic field `B z`, for
`12 κB² < 1`. -/
theorem exists_isLinearSolution_weakField {κ B ω k : ℝ} (hκ : 0 ≤ κ) (hB : 12 * κ * B ^ 2 < 1)
    (hω : 0 ≤ ω) (hk : 0 < k) {m z : Space} (h : IsTransverseFrame m z) :
    ((∃ b₁ : Space, IsLinearSolution (1 - 4 * κ * B ^ 2) (8 * κ) (14 * κ) (B • z)
        (cosineWave ω (k • m) z) (cosineWave ω (k • m) b₁))
      ↔ k = indexElectricAlong κ B * ω)
    ∧ ((∃ e₁ : Space, IsLinearSolution (1 - 4 * κ * B ^ 2) (8 * κ) (14 * κ) (B • z)
        (cosineWave ω (k • m) e₁) (cosineWave ω (k • m) z))
      ↔ k = indexMagneticAlong κ B * ω) := by
  have hκB : 0 ≤ κ * B ^ 2 := mul_nonneg hκ (sq_nonneg B)
  have hγ : 0 < 1 - 4 * κ * B ^ 2 := by linarith
  have h12 : 0 < 1 - 12 * κ * B ^ 2 := by linarith
  have hsq : ∀ x : ℝ, 0 ≤ x → (k = √x * ω ↔ k ^ 2 = x * ω ^ 2) := fun x hx => by
    rw [← sq_eq_sq₀ hk.le (mul_nonneg (sqrt_nonneg x) hω), mul_pow, sq_sqrt hx]
  constructor
  · rw [exists_isLinearSolution_parallel_iff h hγ.ne' hk.ne', indexElectricAlong,
      hsq _ (add_nonneg zero_le_one (div_nonneg (by linarith) hγ.le))]
    have e : (1 + 14 * κ * B ^ 2 / (1 - 4 * κ * B ^ 2)) * ω ^ 2
        = ω ^ 2 * (1 - 4 * κ * B ^ 2 + 14 * κ * B ^ 2) / (1 - 4 * κ * B ^ 2) := by
      rw [eq_div_iff hγ.ne', mul_right_comm, add_mul, one_mul, div_mul_cancel₀ _ hγ.ne', mul_comm]
    rw [e, eq_div_iff hγ.ne', eq_comm, mul_comm (k ^ 2)]
  · rw [exists_isLinearSolution_perpendicular_iff h hγ.ne' hk.ne', indexMagneticAlong,
      hsq _ (div_nonneg hγ.le h12.le)]
    have e : (1 - 4 * κ * B ^ 2) / (1 - 12 * κ * B ^ 2) * ω ^ 2
        = ω ^ 2 * (1 - 4 * κ * B ^ 2) / (1 - 12 * κ * B ^ 2) := by
      ring
    rw [e, eq_div_iff h12.ne', eq_comm,
      show 1 - 4 * κ * B ^ 2 - 8 * κ * B ^ 2 = 1 - 12 * κ * B ^ 2 by ring]

/-- **`n = 1 + 7κB² + …`** with the electric field along `B`. -/
theorem hasDerivAt_indexElectricAlong (B : ℝ) :
    HasDerivAt (fun κ => indexElectricAlong κ B) (7 * B ^ 2) 0 := by
  have h1 : HasDerivAt (fun κ : ℝ => 14 * κ * B ^ 2) (14 * B ^ 2) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul 14).mul_const (B ^ 2)
    rwa [mul_one] at h
  have h2 : HasDerivAt (fun κ : ℝ => 1 - 4 * κ * B ^ 2) (-(4 * B ^ 2)) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul 4).mul_const (B ^ 2)).const_sub 1
    rwa [mul_one] at h
  have h := ((h1.fun_div h2 (by norm_num)).const_add 1).sqrt (by norm_num)
  refine h.congr_deriv ?_
  simp only [mul_zero, zero_mul, sub_zero, zero_div, add_zero, sqrt_one]
  ring

/-- **`n = 1 + 4κB² + …`** with the magnetic field along `B`. -/
theorem hasDerivAt_indexMagneticAlong (B : ℝ) :
    HasDerivAt (fun κ => indexMagneticAlong κ B) (4 * B ^ 2) 0 := by
  have h1 : HasDerivAt (fun κ : ℝ => 1 - 4 * κ * B ^ 2) (-(4 * B ^ 2)) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul 4).mul_const (B ^ 2)).const_sub 1
    rwa [mul_one] at h
  have h2 : HasDerivAt (fun κ : ℝ => 1 - 12 * κ * B ^ 2) (-(12 * B ^ 2)) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul 12).mul_const (B ^ 2)).const_sub 1
    rwa [mul_one] at h
  have h := (h1.fun_div h2 (by norm_num)).sqrt (by norm_num)
  refine h.congr_deriv ?_
  simp only [mul_zero, zero_mul, sub_zero, mul_one, one_pow, div_one, sqrt_one]
  ring

/-- **The difference of the two indices on a field of one tesla**, `3κ/μ₀` with
`κ = 2α²ħ³/45m⁴c⁵` in SI units, is between `3.9` and `4.0 · 10⁻²⁴`. -/
theorem vacuum_birefringence_SI {α ħ me c μ₀ : ℝ} (hα : α = 1 / 137.035999)
    (hħ : ħ = 1.054571817e-34) (hme : me = 9.1093837e-31) (hc : c = 299792458)
    (hμ : μ₀ = 4 * π * 1e-7) :
    3 * (2 * α ^ 2 * ħ ^ 3 / (45 * me ^ 4 * c ^ 5)) / μ₀ ∈ Set.Ioo 3.9e-24 4.0e-24 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  have e : 3 * (2 * α ^ 2 * ħ ^ 3 / (45 * me ^ 4 * c ^ 5)) / μ₀
      = 3 * (2 * α ^ 2 * ħ ^ 3 / (45 * me ^ 4 * c ^ 5)) / (4 * 1e-7) / π := by
    rw [hμ, div_div]
    ring
  rw [e, hα, hħ, hme, hc, Set.mem_Ioo, lt_div_iff₀ pi_pos, div_lt_iff₀ pi_pos]
  constructor
  · refine (mul_lt_mul_of_pos_left h2 (by norm_num)).trans ?_
    norm_num
  · refine lt_trans ?_ (mul_lt_mul_of_pos_left h1 (by norm_num))
    norm_num

end PhysicsMath.ParticlePhysics.StrongFields
