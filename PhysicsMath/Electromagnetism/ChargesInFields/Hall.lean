module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Electromagnetism.ChargesInFields.Motion

/-!
# Hall's effect in Drude's model

A carrier with friction obeys `(m v)' = q (E + v × B) - m v/τ`. In uniform fields every motion
tends to the one steady velocity. If the current flows along `x` and `B` is along `z`, the steady
state needs a transverse field `E_y = v_x B`: with the current density `j = n q v` this is
`E_y = j B/(n q)`, whose coefficient `1/(n q)` shows the sign of the charge of the carriers, while
`E_x = j/σ` with `σ = n q² τ/m` does not depend on `B`.

## Physical assumptions
- **Drude's equation**: the collisions act as a friction with the relaxation time `τ`
  (an approximation and an input). The conductivity without `B` follows from the Boltzmann
  equation in `CondensedMatter/ElectronTransport/Drude.lean`.
- The fields are given and uniform; one kind of carriers with the density `n`.

Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `IsDriftMotion q m τ E B v`

## Main results
- `IsDriftMotion.sq_sub_steady`: every motion tends to the steady velocity
- `steady_iff`: the steady velocity along `x` and the fields it needs
- `hallEffect`: `E_x = j/σ`, `E_y = j B/(n q)`

## References
- J. D. Jackson, *Classical Electrodynamics*, §7.5
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 1
-/

@[expose] public section

open Filter Matrix PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology

namespace PhysicsMath.Electromagnetism.ChargesInFields

variable {q m τ n b s : ℝ} {E B vs : Space} {v : ℝ → Space}

/-- A velocity of a carrier with friction in uniform fields:
`(m v)' = q (E + v × B) - m v/τ`. -/
def IsDriftMotion (q m τ : ℝ) (E B : Space) (v : ℝ → Space) : Prop :=
  ∀ t, HasDerivAt (fun s => m • v s) (q • (E + v t ⨯₃ B) - (m / τ) • v t) t

/-- A velocity at which the friction balances the Lorentz force. -/
def IsSteadyVelocity (q m τ : ℝ) (E B v : Space) : Prop :=
  q • (E + v ⨯₃ B) = (m / τ) • v

/-- A steady velocity is a motion. -/
theorem IsSteadyVelocity.isDriftMotion (h : IsSteadyVelocity q m τ E B vs) :
    IsDriftMotion q m τ E B fun _ => vs := fun t => by
  rw [h, sub_self]
  exact hasDerivAt_const t (m • vs)

/-- **The approach to the steady state**: the square of the distance of the velocity from a steady
one decays like `e^(-2t/τ)`, for every magnetic field. -/
theorem IsDriftMotion.sq_sub_steady (h : IsDriftMotion q m τ E B v) (hm : m ≠ 0)
    (hs : IsSteadyVelocity q m τ E B vs) (t : ℝ) :
    (v t - vs) ⬝ᵥ (v t - vs) = (v 0 - vs) ⬝ᵥ (v 0 - vs) * Real.exp (-(2 * t / τ)) := by
  have hv : ∀ t, HasDerivAt (fun s => v s - vs)
      ((q / m) • ((v t - vs) ⨯₃ B) - τ⁻¹ • (v t - vs)) t := by
    intro t
    have h1 : HasDerivAt v (m⁻¹ • (q • (E + v t ⨯₃ B) - (m / τ) • v t)) t := by
      refine ((h t).const_smul m⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      rw [Pi.smul_apply, inv_smul_smul₀ hm]
    have e : m⁻¹ • (q • (E + v t ⨯₃ B) - (m / τ) • v t)
        = (q / m) • ((v t - vs) ⨯₃ B) - τ⁻¹ • (v t - vs) := by
      have hE : E = q⁻¹ • ((m / τ) • vs) - vs ⨯₃ B ∨ q = 0 := by
        refine or_iff_not_imp_right.2 fun hq => ?_
        rw [← hs, inv_smul_smul₀ hq, add_sub_cancel_right]
      have key : q • (E + v t ⨯₃ B) - (m / τ) • v t
          = q • ((v t - vs) ⨯₃ B) - (m / τ) • (v t - vs) := by
        rw [LinearMap.map_sub₂, smul_sub (m / τ), ← hs, smul_add, smul_add, smul_sub]
        abel
      rw [key, smul_sub, smul_smul, smul_smul, inv_mul_eq_div,
        show m⁻¹ * (m / τ) = τ⁻¹ by rw [div_eq_mul_inv, inv_mul_cancel_left₀ hm]]
    exact (e ▸ h1).sub_const vs
  have hf : ∀ t, HasDerivAt (fun s => (v s - vs) ⬝ᵥ (v s - vs) * Real.exp (2 * s / τ)) 0 t := by
    intro t
    have hi := hasDerivAt_pi.1 (hv t)
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hi i).mul (hi i)
    have h2 := (((hasDerivAt_id' t).const_mul 2).div_const τ).exp
    refine (h1.mul h2).congr_deriv ?_
    simp only [Fin.sum_univ_three, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.mul_apply]
    ring
  have h0 := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0
  rw [mul_zero, zero_div, Real.exp_zero, mul_one] at h0
  rw [← h0, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- A current along `x` in the field `B = (0, 0, b)` is steady exactly if
`E = (m s/(q τ), s b, 0)`. -/
theorem steady_iff (hq : q ≠ 0) :
    IsSteadyVelocity q m τ E ![0, 0, b] ![s, 0, 0] ↔ E = ![m * s / (q * τ), s * b, 0] := by
  have e : IsSteadyVelocity q m τ E ![0, 0, b] ![s, 0, 0]
      ↔ q • E = q • ![m * s / (q * τ), s * b, 0] := by
    have h : q • (![s, 0, 0] ⨯₃ ![0, 0, b]) + q • ![m * s / (q * τ), s * b, 0]
        = (m / τ) • ![s, 0, 0] := by
      rw [cross_apply]
      funext i
      fin_cases i <;> simp; field_simp
    rw [IsSteadyVelocity, smul_add, ← h, add_comm (q • (![s, 0, 0] ⨯₃ ![0, 0, b]))]
    exact add_left_inj _
  rw [e]
  exact ⟨fun h => smul_right_injective Space hq h, fun h => by rw [h]⟩

/-- **Hall's effect**: in the steady state with the current density `j = n q s` along `x` the
longitudinal field is `j/σ`, `σ = n q² τ/m`, and the transverse field is `j b/(n q)`. -/
theorem hallEffect (hq : q ≠ 0) (hn : n ≠ 0)
    (h : IsSteadyVelocity q m τ E ![0, 0, b] ![s, 0, 0]) :
    E 0 = n * q * s / (n * q ^ 2 * τ / m) ∧ E 1 = (n * q)⁻¹ * (n * q * s) * b ∧ E 2 = 0 := by
  rw [steady_iff hq] at h
  subst h
  refine ⟨?_, ?_, rfl⟩
  · rw [Matrix.cons_val_zero]
    field_simp
  · rw [Matrix.cons_val_one, Matrix.cons_val_zero, inv_mul_cancel_left₀ (mul_ne_zero hn hq)]

end PhysicsMath.Electromagnetism.ChargesInFields
