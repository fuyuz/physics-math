module

public import Mathlib.Analysis.Real.Sqrt
public import PhysicsMath.CondensedMatter.Superconductivity.Basic
public import PhysicsMath.Mathematics.SquareOfMin

/-!
# Homogeneous states and the superconducting transition

Without gradients and magnetic field the free energy density is `α|ψ|² + (β/2)|ψ|⁴`. For `α ≥ 0`
its minimum is at `ψ = 0`; for `α < 0` it is `-α²/(2β)`, taken where `|ψ|² = -α/β`. The
thermodynamic critical field `H_c = |α|/√β` is the field whose energy density `H_c²/2` equals the
energy gained by condensation.

With `α = a(T - T_c)` the order parameter grows as `√(T_c - T)` below `T_c`, the equilibrium free
energy is continuously differentiable in `T`, and its second derivative jumps by `a²/β`.

## Physical assumptions
- The theorems are about the minima of the free energy and assume nothing. To read a minimum as the
  equilibrium state goes beyond `Postulates.lean`, which only asks for stationarity.
- `α = a(T - T_c)` with constants `a > 0` and `β > 0` is an input describing the material near the
  transition. The temperature dependence is not derived.

For `α ≥ 0` the whole functional, with gradients and magnetic field, is nonnegative and vanishes
only for `ψ = 0`, `∇×A = 0`. Not covered: that the homogeneous state minimizes the whole functional
for `α < 0` in a space of functions, and fluctuations.

## Main results
- `isLeast_bulkFreeEnergy_of_nonneg`, `isLeast_bulkFreeEnergy_of_neg`
- `criticalField_sq`: `H_c²/2 = α²/(2β)`
- `isLeast_equilibriumFreeEnergy`, `norm_eq_of_equilibrium`
- `hasDerivAt_equilibriumFreeEnergy` and the two one-sided second derivatives at `T_c`
- `integral_freeEnergyDensity_eq_zero_iff`

## References
- M. Tinkham, *Introduction to Superconductivity*, ch. 4
- E. M. Lifshitz, L. P. Pitaevskii, *Statistical Physics*, Part 2, ch. V
-/

@[expose] public section

open MeasureTheory Set PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff

namespace PhysicsMath.CondensedMatter.Superconductivity

variable {α β a Tc T : ℝ} {z : ℂ}

/-- The free energy density `α|ψ|² + (β/2)|ψ|⁴` of a homogeneous state without magnetic field. -/
noncomputable def bulkFreeEnergy (α β : ℝ) (z : ℂ) : ℝ :=
  α * ‖z‖ ^ 2 + β / 2 * ‖z‖ ^ 4

/-- A constant order parameter without vector potential has the density `bulkFreeEnergy`. -/
theorem freeEnergyDensity_const (M : Material) (z : ℂ) (x : Space) :
    freeEnergyDensity M (fun _ => z) 0 x = bulkFreeEnergy M.α M.β z := by
  have hcurl : curl 0 x = 0 := by
    funext i
    fin_cases i <;> simp [curl]
  simp [freeEnergyDensity, bulkFreeEnergy, kineticMomentum, hcurl]

/-- `α|ψ|² + (β/2)|ψ|⁴ = (β/2)(|ψ|² + α/β)² - α²/(2β)`. -/
theorem bulkFreeEnergy_eq_sq (hβ : β ≠ 0) (z : ℂ) :
    bulkFreeEnergy α β z = β / 2 * (‖z‖ ^ 2 + α / β) ^ 2 - α ^ 2 / (2 * β) := by
  unfold bulkFreeEnergy
  field_simp
  ring

theorem bulkFreeEnergy_nonneg (hα : 0 ≤ α) (hβ : 0 ≤ β) (z : ℂ) : 0 ≤ bulkFreeEnergy α β z := by
  unfold bulkFreeEnergy
  positivity

theorem bulkFreeEnergy_eq_zero_iff (hα : 0 ≤ α) (hβ : 0 < β) :
    bulkFreeEnergy α β z = 0 ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [bulkFreeEnergy, h]⟩
  have h1 : 0 ≤ α * ‖z‖ ^ 2 := by positivity
  have h2 : 0 ≤ β / 2 * ‖z‖ ^ 4 := by positivity
  have h3 : β / 2 * ‖z‖ ^ 4 = 0 := by
    unfold bulkFreeEnergy at h
    linarith
  exact norm_eq_zero.1 (eq_zero_of_pow_eq_zero
    ((mul_eq_zero.1 h3).resolve_left (by positivity)))

/-- **Normal state**: for `α ≥ 0` the least bulk free energy is `0`. -/
theorem isLeast_bulkFreeEnergy_of_nonneg (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    IsLeast (range (bulkFreeEnergy α β)) 0 :=
  ⟨⟨0, by simp [bulkFreeEnergy]⟩, forall_mem_range.2 (bulkFreeEnergy_nonneg hα hβ)⟩

/-- The bulk free energy reaches `-α²/(2β)` exactly where `|ψ|² = -α/β`. -/
theorem bulkFreeEnergy_eq_min_iff (hβ : 0 < β) :
    bulkFreeEnergy α β z = -(α ^ 2 / (2 * β)) ↔ ‖z‖ ^ 2 = -α / β := by
  rw [bulkFreeEnergy_eq_sq hβ.ne', sub_eq_neg_self, mul_eq_zero,
    or_iff_right (by positivity : β / 2 ≠ 0), sq_eq_zero_iff, add_eq_zero_iff_eq_neg, neg_div]

/-- **Condensed state**: for `α < 0` the least bulk free energy is `-α²/(2β)`. -/
theorem isLeast_bulkFreeEnergy_of_neg (hα : α ≤ 0) (hβ : 0 < β) :
    IsLeast (range (bulkFreeEnergy α β)) (-(α ^ 2 / (2 * β))) := by
  refine ⟨⟨(√(-α / β) : ℝ), ?_⟩, forall_mem_range.2 fun z => ?_⟩
  · have h : 0 ≤ -α / β := div_nonneg (neg_nonneg.2 hα) hβ.le
    rw [bulkFreeEnergy_eq_min_iff hβ, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt h]
  · rw [bulkFreeEnergy_eq_sq hβ.ne']
    have : 0 ≤ β / 2 * (‖z‖ ^ 2 + α / β) ^ 2 := by positivity
    linarith

/-- The thermodynamic critical field `H_c = |α|/√β`. -/
noncomputable def criticalField (M : Material) : ℝ :=
  |M.α| / √M.β

/-- The energy density `H_c²/2` of the critical field is the condensation energy `α²/(2β)`. -/
theorem criticalField_sq (M : Material) : criticalField M ^ 2 / 2 = M.α ^ 2 / (2 * M.β) := by
  rw [criticalField, div_pow, sq_abs, Real.sq_sqrt M.β_pos.le, div_div, mul_comm]

/-! ### The temperature dependence -/

/-- The equilibrium free energy density for `α = a(T - T_c)`. -/
noncomputable def equilibriumFreeEnergy (a Tc β T : ℝ) : ℝ :=
  -(a ^ 2 / (2 * β)) * min (T - Tc) 0 ^ 2

/-- `equilibriumFreeEnergy` is the least bulk free energy at the temperature `T`. -/
theorem isLeast_equilibriumFreeEnergy (ha : 0 ≤ a) (hβ : 0 < β) (Tc T : ℝ) :
    IsLeast (range (bulkFreeEnergy (a * (T - Tc)) β)) (equilibriumFreeEnergy a Tc β T) := by
  rcases le_total T Tc with h | h
  · have h' : T - Tc ≤ 0 := sub_nonpos.2 h
    have he : equilibriumFreeEnergy a Tc β T = -((a * (T - Tc)) ^ 2 / (2 * β)) := by
      rw [equilibriumFreeEnergy, min_eq_left h']
      ring
    rw [he]
    exact isLeast_bulkFreeEnergy_of_neg (mul_nonpos_of_nonneg_of_nonpos ha h') hβ
  · have h' : 0 ≤ T - Tc := sub_nonneg.2 h
    have he : equilibriumFreeEnergy a Tc β T = 0 := by
      rw [equilibriumFreeEnergy, min_eq_right h', zero_pow two_ne_zero, mul_zero]
    rw [he]
    exact isLeast_bulkFreeEnergy_of_nonneg (mul_nonneg ha h') hβ.le

/-- **The order parameter** of an equilibrium state below `T_c`: `|ψ| = √(a(T_c - T)/β)`. -/
theorem norm_eq_of_equilibrium (hβ : 0 < β) (hT : T ≤ Tc)
    (h : bulkFreeEnergy (a * (T - Tc)) β z = equilibriumFreeEnergy a Tc β T) :
    ‖z‖ = √(a * (Tc - T) / β) := by
  have he : equilibriumFreeEnergy a Tc β T = -((a * (T - Tc)) ^ 2 / (2 * β)) := by
    rw [equilibriumFreeEnergy, min_eq_left (sub_nonpos.2 hT)]
    ring
  rw [he, bulkFreeEnergy_eq_min_iff hβ] at h
  have h' : -(a * (T - Tc)) = a * (Tc - T) := by ring
  rw [← h', ← h, Real.sqrt_sq (norm_nonneg z)]

/-- The first derivative of the equilibrium free energy, continuous at `T_c`. -/
theorem hasDerivAt_equilibriumFreeEnergy (a Tc β T : ℝ) :
    HasDerivAt (equilibriumFreeEnergy a Tc β) (-(a ^ 2 / β) * min (T - Tc) 0) T := by
  have h := ((hasDerivAt_min_zero_sq (T - Tc)).comp_sub_const T Tc).const_mul
    (-(a ^ 2 / (2 * β)))
  exact h.congr_deriv (by ring)

/-- Below `T_c` the derivative of `F'` tends to `-a²/β`. -/
theorem hasDerivWithinAt_deriv_equilibriumFreeEnergy_Iio (a Tc β : ℝ) :
    HasDerivWithinAt (deriv (equilibriumFreeEnergy a Tc β)) (-(a ^ 2 / β)) (Iio Tc) Tc := by
  have hd : deriv (equilibriumFreeEnergy a Tc β) = fun T => -(a ^ 2 / β) * min (T - Tc) 0 :=
    funext fun T => (hasDerivAt_equilibriumFreeEnergy a Tc β T).deriv
  have h : HasDerivAt (fun T => -(a ^ 2 / β) * (T - Tc)) (-(a ^ 2 / β)) Tc := by
    simpa using ((hasDerivAt_id Tc).sub_const Tc).const_mul (-(a ^ 2 / β))
  rw [hd]
  refine h.hasDerivWithinAt.congr (fun T hT => ?_) ?_
  · rw [min_eq_left (sub_nonpos.2 (mem_Iio.1 hT).le)]
  · rw [sub_self, min_self]

/-- Above `T_c` the derivative of `F'` is `0`. With the previous theorem this is the jump of the
second temperature derivative, hence of the specific heat, at the transition. -/
theorem hasDerivWithinAt_deriv_equilibriumFreeEnergy_Ioi (a Tc β : ℝ) :
    HasDerivWithinAt (deriv (equilibriumFreeEnergy a Tc β)) 0 (Ioi Tc) Tc := by
  have hd : deriv (equilibriumFreeEnergy a Tc β) = fun T => -(a ^ 2 / β) * min (T - Tc) 0 :=
    funext fun T => (hasDerivAt_equilibriumFreeEnergy a Tc β T).deriv
  rw [hd]
  refine (hasDerivWithinAt_const Tc (Ioi Tc) (0 : ℝ)).congr (fun T hT => ?_) ?_
  · rw [min_eq_right (sub_nonneg.2 (mem_Ioi.1 hT).le), mul_zero]
  · rw [sub_self, min_self, mul_zero]

/-! ### The whole functional above the transition -/

/-- **Above the transition the normal state without field is the only minimum**: for `α ≥ 0` and
an integrable free energy density, the free energy is nonnegative, and it vanishes exactly for
`ψ = 0` and `∇×A = 0`. -/
theorem integral_freeEnergyDensity_eq_zero_iff {M : Material} (hα : 0 ≤ M.α) {ψ : Space → ℂ}
    {A : Space → Space} (hψ : ContDiff ℝ 1 ψ) (hA : ContDiff ℝ 1 A)
    (hint : Integrable (freeEnergyDensity M ψ A)) :
    0 ≤ ∫ x, freeEnergyDensity M ψ A x ∧
      (∫ x, freeEnergyDensity M ψ A x = 0 ↔ (∀ x, ψ x = 0) ∧ ∀ x, curl A x = 0) := by
  have hm := M.m_pos
  have hβ := M.β_pos
  have hsplit : ∀ x, freeEnergyDensity M ψ A x = bulkFreeEnergy M.α M.β (ψ x)
      + (∑ i, ‖kineticMomentum M A ψ i x‖ ^ 2) / (2 * M.m) + (∑ i, curl A x i ^ 2) / 2 :=
    fun x => by rw [freeEnergyDensity, bulkFreeEnergy]
  have hK : ∀ x, 0 ≤ (∑ i, ‖kineticMomentum M A ψ i x‖ ^ 2) / (2 * M.m) := fun x => by
    positivity
  have hB : ∀ x, 0 ≤ (∑ i, curl A x i ^ 2) / 2 := fun x => by positivity
  have h0 : ∀ x, 0 ≤ freeEnergyDensity M ψ A x := fun x => by
    rw [hsplit]
    exact add_nonneg (add_nonneg (bulkFreeEnergy_nonneg hα hβ.le _) (hK x)) (hB x)
  refine ⟨integral_nonneg h0, fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have hae := (integral_eq_zero_iff_of_nonneg h0 hint).1 h
    have hz : freeEnergyDensity M ψ A = 0 :=
      Measure.eq_of_ae_eq hae (continuous_freeEnergyDensity hψ hA) continuous_const
    have hx : ∀ x, bulkFreeEnergy M.α M.β (ψ x) = 0 ∧ (∑ i, curl A x i ^ 2) / 2 = 0 := by
      intro x
      have h := congrFun hz x
      rw [hsplit, Pi.zero_apply] at h
      have := bulkFreeEnergy_nonneg hα hβ.le (ψ x)
      have := hK x
      have := hB x
      constructor <;> linarith
    refine ⟨fun x => (bulkFreeEnergy_eq_zero_iff hα hβ).1 (hx x).1, fun x => funext fun i => ?_⟩
    have hs : ∑ i, curl A x i ^ 2 = 0 := by linarith [(hx x).2]
    exact eq_zero_of_pow_eq_zero
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (curl A x i)).1 hs i
        (Finset.mem_univ i))
  · have hψ0 : ψ = fun _ => 0 := funext h1
    have hz : ∀ x, freeEnergyDensity M ψ A x = 0 := fun x => by
      simp [freeEnergyDensity, kineticMomentum, hψ0, h2]
    simp [hz]

end PhysicsMath.CondensedMatter.Superconductivity
