module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.ParticlePhysics.VacuumPolarization.BetaFunction

/-!
# The three charged leptons at the mass of the Z boson

With the masses `0.511`, `105.66` and `1776.9 MeV` and `α = 1/137.036` at long distances, the
loops of the electron, the muon and the tau give `0.0310 < Π̂(-M_Z²) < 0.0318` at
`Q = 91.19 GeV`, so that `1/α` falls from `137.0` to about `132.7`.

The quarks bring it further down, to about `129`. That is not calculated here: perturbation theory
does not apply to them at low energies, but the dispersion relation of `Unitarity.lean` with
measured cross sections does.

## Physical assumptions
Those of `RunningCharge.lean`; the masses and `α` are measured numbers put in by hand.

## Main results
- `leptons_polarization_mem`, `leptons_inv_fieldsCharge_mem`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §7.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.VacuumPolarization.Examples

open scoped Real

/-- The masses of the electron, the muon and the tau in MeV. -/
noncomputable def leptonMass : Fin 3 → ℝ := ![0.511, 105.66, 1776.9]

private theorem leptonMass_mem (f : Fin 3) : leptonMass f ∈ Set.Icc 0.511 1776.9 := by
  fin_cases f <;> norm_num [leptonMass]

/-- **The three charged leptons at the mass of the Z**: `0.0310 < Π̂(-M_Z²) < 0.0318`. -/
theorem leptons_polarization_mem :
    fieldsPolarization (1 / 137.036) (fun _ : Fin 3 => 1) (fun _ => -1) leptonMass
      (-91190 ^ 2) ∈ Set.Ioo 0.0310 0.0318 := by
  have hπ := Real.pi_pos
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  have hm : ∀ f, leptonMass f ≠ 0 := fun f =>
    ((by norm_num : (0 : ℝ) < 0.511).trans_le (leptonMass_mem f).1).ne'
  -- each loop is its logarithm up to a small remainder
  set R : Fin 3 → ℝ := fun f => vacuumShift (leptonMass f) 91190
    - 1 / (3 * π) * (Real.log (91190 ^ 2 / leptonMass f ^ 2) - 5 / 3) with hR
  have hRb : ∀ f, 0 ≤ R f ∧ R f ≤ 0.001 := by
    intro f
    have h := vacuumShift_sub_log_mem (hm f) (Q := 91190) (by norm_num)
    refine ⟨h.1, h.2.trans ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have h2 : leptonMass f ^ 2 ≤ 1776.9 ^ 2 :=
      pow_le_pow_left₀ (le_trans (by norm_num) (leptonMass_mem f).1) (leptonMass_mem f).2 2
    have h3 : (2 : ℝ) * 1776.9 ^ 2 ≤ 0.001 * (3.14 * 91190 ^ 2) := by norm_num
    have h4 : 0.001 * (3.14 * 91190 ^ 2) ≤ 0.001 * (π * 91190 ^ 2 : ℝ) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hπ1.le (by norm_num))
        (by norm_num)
    linarith
  set r : ℝ := 91190 ^ 6 / (0.511 * 105.66 * 1776.9) ^ 2 with hr
  have hlogs : ∑ f, Real.log (91190 ^ 2 / leptonMass f ^ 2) = Real.log r := by
    rw [← Real.log_prod fun f _ => div_ne_zero (by norm_num) (pow_ne_zero 2 (hm f))]
    congr 1
    rw [Fin.prod_univ_three, hr]
    simp only [leptonMass, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    norm_num
  have hlo : 45.16 ≤ Real.log r := by
    have h : (2 : ℝ) ^ 64 * (3 / 2) ^ 2 ≤ r := by
      rw [hr]
      norm_num
    have h1 := Real.log_le_log (by positivity) h
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    have h32 : (0.4 : ℝ) ≤ Real.log (3 / 2) := by
      have := Real.le_log_one_add_of_nonneg (x := 1 / 2) (by norm_num)
      norm_num at this ⊢
      linarith
    have h2 := Real.log_two_gt_d9
    push_cast at h1
    linarith only [h1, h2, h32]
  have hhi : Real.log r ≤ 45.75 := by
    have h : r ≤ (2 : ℝ) ^ 66 := by
      rw [hr]
      norm_num
    have h1 : Real.log r ≤ ((66 : ℕ) : ℝ) * Real.log 2 := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by rw [hr]; positivity) h
    have h2 := Real.log_two_lt_d9
    push_cast at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left h2.le (by norm_num)).trans ?_)
    norm_num
  have hsum : fieldsPolarization (1 / 137.036) (fun _ : Fin 3 => 1) (fun _ => -1) leptonMass
      (-91190 ^ 2)
      = 1 / 137.036 * ((Real.log r - 5) / (3 * π) + ∑ f, R f) := by
    have e : ∀ f, vacuumShift (leptonMass f) 91190
        = 1 / (3 * π) * (Real.log (91190 ^ 2 / leptonMass f ^ 2) - 5 / 3) + R f := fun f => by
      simp only [hR]
      ring
    simp only [fieldsPolarization, renormalizedPolarization_neg_sq, e, ← hlogs,
      Fin.sum_univ_three]
    push_cast
    ring
  have hR0 : 0 ≤ ∑ f, R f := Finset.sum_nonneg fun f _ => (hRb f).1
  have hR1 : ∑ f, R f ≤ 0.003 := by
    rw [Fin.sum_univ_three]
    linarith [(hRb 0).2, (hRb 1).2, (hRb 2).2]
  have h1 : 4.249 ≤ (Real.log r - 5) / (3 * π) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : (Real.log r - 5) / (3 * π) ≤ 4.327 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [hsum]
  constructor
  · linarith
  · linarith

/-- **`1/α` at the mass of the Z from the leptons alone**: between `132.6` and `132.8`. -/
theorem leptons_inv_fieldsCharge_mem :
    (fieldsCharge (1 / 137.036) (fun _ : Fin 3 => 1) (fun _ => -1) leptonMass 91190)⁻¹
      ∈ Set.Ioo 132.6 132.8 := by
  have h := leptons_polarization_mem
  rw [fieldsCharge, inv_div]
  generalize fieldsPolarization (1 / 137.036) (fun _ : Fin 3 => 1) (fun _ => -1) leptonMass
    (-91190 ^ 2) = P at h ⊢
  rw [one_div, div_inv_eq_mul]
  obtain ⟨h1, h2⟩ := h
  constructor <;> linarith

end PhysicsMath.ParticlePhysics.VacuumPolarization.Examples
