module

public import PhysicsMath.StatisticalMechanics.RenormalizationGroup.Scaling
public import PhysicsMath.Thermodynamics.StateFunctions.HeatCapacity

/-!
# Rushbrooke's inequality

For a magnet the heat capacities at constant field and at constant magnetization differ by
`C_H - C_M = T (∂M/∂T)_H² / χ_T`, with `χ_T = (∂M/∂H)_T`. Stability (`C_M ≥ 0`, `χ_T > 0`)
therefore gives `C_H ≥ T (∂M/∂T)_H² / χ_T`, and the critical exponents
`C_H ~ τ^{-α}`, `M ~ τ^β`, `χ_T ~ τ^{-γ}` with `τ = (T_c - T) / T_c` obey `α + 2β + γ ≥ 2`,
without any scaling hypothesis.

## Physical assumptions
- The fundamental relation `dU = T dS + H dM` (`IsFundamentalRelation` with the pressure replaced
  by `-H` and the volume by `M`).
- Stability, `C_M ≥ 0` and `χ_T > 0`, and `T → T_c > 0`, as hypotheses.
- The existence of the limits that define the exponents of `C_H`, `χ_T` and of the derivative
  `(∂M/∂T)_H`, whose exponent is `β - 1` if `M ~ τ^β`. That the derivative of `M` behaves like
  the derivative of the power law is an assumption; it does not follow from the behaviour of `M`.

## Main results
- `magnetic_heatCapacity_sub`
- `rushbrooke_inequality`, and `rushbrooke_inequality_of_fundamentalRelation` along a curve of
  equilibrium states

## References
- G. S. Rushbrooke, *On the thermodynamics of the critical region for the Ising problem*,
  J. Chem. Phys. 39, 842 (1963)
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics PhysicsMath.Thermodynamics.StateFunctions
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.RenormalizationGroup

variable {Ω : Set (ℝ × ℝ)} {T H M S U : ℝ × ℝ → ℝ} {x : ℝ × ℝ}

private theorem jacobian_neg_right (f g : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    jacobian f (fun y => -g y) x = -jacobian f g x := by
  have h : fderiv ℝ (fun y => -g y) x = -fderiv ℝ g x := fderiv_fun_neg
  simp only [jacobian, fstDeriv, sndDeriv, h, FunLike.coe_neg, Pi.neg_apply]
  ring

/-- **`C_H - C_M = T (∂M/∂T)_H² / (∂M/∂H)_T`** for a magnetic system, `dU = T dS + H dM`. -/
theorem magnetic_heatCapacity_sub (hF : IsFundamentalRelation Ω T (fun y => -H y) M S U)
    (hx : x ∈ Ω) (hTM : jacobian T M x ≠ 0) (hTH : jacobian T H x ≠ 0) :
    heatCapacity T S H x - heatCapacity T S M x
      = T x * derivAtConst M T H x ^ 2 / derivAtConst M H T x := by
  have hH : heatCapacity T S (fun y => -H y) x = heatCapacity T S H x := by
    simp only [heatCapacity, derivAtConst, jacobian_neg_right, neg_div_neg_eq]
  have h := hF.heatCapacity_sub hx hTM (by rwa [jacobian_neg_right, neg_ne_zero])
  rw [hH] at h
  have e1 : derivAtConst (fun y => -H y) T M x = -(jacobian H M x / jacobian T M x) := by
    rw [derivAtConst, jacobian_swap M, jacobian_neg_right, neg_neg, jacobian_swap H M, neg_div]
  have e2 : derivAtConst (fun y => -H y) M T x = -(jacobian H T x / jacobian M T x) := by
    rw [derivAtConst, jacobian_swap T, jacobian_neg_right, neg_neg, jacobian_swap H T, neg_div]
  rw [h, e1, e2, derivAtConst, derivAtConst, jacobian_swap T H, jacobian_swap M H,
    jacobian_swap T M]
  field_simp

/-- **Rushbrooke's inequality** `α + 2β + γ ≥ 2`. The variable is the distance `τ` from the
critical temperature; `CH`, `CM`, `χ` and `D = ∂M/∂T` are the two heat capacities, the isothermal
susceptibility and the temperature derivative of the magnetization at that distance. -/
theorem rushbrooke_inequality {temp CH CM χ D : ℝ → ℝ} {Tc α β γ : ℝ} (hTc : 0 < Tc)
    (htemp : Tendsto temp (𝓝[>] 0) (𝓝 Tc))
    (hsub : ∀ᶠ τ in 𝓝[>] 0, CH τ - CM τ = temp τ * D τ ^ 2 / χ τ)
    (hCM : ∀ᶠ τ in 𝓝[>] 0, 0 ≤ CM τ) (hχ : ∀ᶠ τ in 𝓝[>] 0, 0 < χ τ)
    (hα : HasCriticalExponent CH (-α)) (hβ : HasCriticalExponent D (β - 1))
    (hγ : HasCriticalExponent χ (-γ)) : 2 ≤ α + 2 * β + γ := by
  have h0 := (htemp.log hTc.ne').div_atBot tendsto_log_nhdsGT_zero
  have hlim := (h0.add (hβ.2.const_mul 2)).sub hγ.2
  have h : -α ≤ 0 + 2 * (β - 1) - -γ := by
    refine le_of_tendsto_of_tendsto hα.2 hlim ?_
    filter_upwards [hsub, hCM, hχ, hβ.1, htemp.eventually (lt_mem_nhds hTc),
      Ioo_mem_nhdsGT zero_lt_one] with τ h1 h2 h3 h4 h5 ⟨h6, h7⟩
    have hD := pow_ne_zero 2 h4
    have hpos : 0 < temp τ * D τ ^ 2 / χ τ :=
      div_pos (mul_pos h5 (lt_of_le_of_ne (sq_nonneg _) hD.symm)) h3
    have hle : temp τ * D τ ^ 2 / χ τ ≤ CH τ := by linarith
    have hlog := log_le_log hpos hle
    rw [log_div (mul_ne_zero h5.ne' hD) h3.ne', log_mul h5.ne' hD, log_pow, Nat.cast_ofNat,
      ← log_abs (D τ), ← log_abs (CH τ)] at hlog
    rw [abs_of_pos h3, ← mul_div_assoc, ← add_div, div_sub_div_same]
    exact div_le_div_of_nonpos_of_le (log_neg h6 h7).le hlog
  linarith

/-- **Rushbrooke's inequality for a thermodynamic system**: along a curve `x τ` of equilibrium
states that approaches the critical temperature, with stability `C_M ≥ 0` and `χ_T > 0`. -/
theorem rushbrooke_inequality_of_fundamentalRelation
    (hF : IsFundamentalRelation Ω T (fun y => -H y) M S U) {x : ℝ → ℝ × ℝ} {Tc α β γ : ℝ}
    (hTc : 0 < Tc) (hT : Tendsto (fun τ => T (x τ)) (𝓝[>] 0) (𝓝 Tc))
    (hx : ∀ᶠ τ in 𝓝[>] 0, x τ ∈ Ω ∧ jacobian T M (x τ) ≠ 0 ∧ jacobian T H (x τ) ≠ 0)
    (hCM : ∀ᶠ τ in 𝓝[>] 0, 0 ≤ heatCapacity T S M (x τ))
    (hχ : ∀ᶠ τ in 𝓝[>] 0, 0 < derivAtConst M H T (x τ))
    (hα : HasCriticalExponent (fun τ => heatCapacity T S H (x τ)) (-α))
    (hβ : HasCriticalExponent (fun τ => derivAtConst M T H (x τ)) (β - 1))
    (hγ : HasCriticalExponent (fun τ => derivAtConst M H T (x τ)) (-γ)) :
    2 ≤ α + 2 * β + γ :=
  rushbrooke_inequality hTc hT
    (hx.mono fun _ h => magnetic_heatCapacity_sub hF h.1 h.2.1 h.2.2) hCM hχ hα hβ hγ

end PhysicsMath.StatisticalMechanics.RenormalizationGroup
