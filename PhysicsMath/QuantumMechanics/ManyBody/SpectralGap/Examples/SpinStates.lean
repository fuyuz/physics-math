module

public import PhysicsMath.QuantumMechanics.ManyBody.Examples.SpinSystem
public import PhysicsMath.QuantumMechanics.ManyBody.SpectralGap.GroundState

/-!
# Spin operators on wave functions, and mean values of diagonal observables

The two examples of this directory use the same spins one half on a line, `Site N`, as
`ManyBody/Examples/SpinSystem`. This file computes how `σᶻ` and `σˣ` act on a wave function
`σ ↦ ψ σ` of the configurations, and the mean values of observables that are diagonal in the
configuration basis. No physical assumption is made.

## Main definitions
- `zSign a`: the value `±1` of `σᶻ` in the basis state `a`
- `flipAt i`: the configuration with the spin at `i` turned over
- `indicatorState p`: the normalized superposition of all configurations that satisfy `p`
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace PhysicsMath.QuantumMechanics.ManyBody.Examples

section Matrices

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]

/-- The matrix elements of an operator of one site. -/
theorem onSite_apply (x : Λ) (a : Matrix (Q x) (Q x) ℂ) (σ τ : Config Q) :
    onSite x a σ τ = if (∀ y, y ≠ x → σ y = τ y) then a (σ x) (τ x) else 0 := by
  change onSites {x} _ σ τ = _
  rw [onSites_apply]
  simp only [mem_singleton]
  rfl

/-- The action of an operator on a wave function. -/
theorem toEuclideanCLM_apply (M : Op Q) (v : StateSpace Q) (σ : Config Q) :
    toEuclideanCLM (𝕜 := ℂ) M v σ = ∑ τ, M σ τ * v τ :=
  congrFun (ofLp_toEuclideanCLM M v) σ

/-- A diagonal operator multiplies the wave function. -/
theorem toEuclideanCLM_diagonal_apply (f : Config Q → ℂ) (v : StateSpace Q) (σ : Config Q) :
    toEuclideanCLM (𝕜 := ℂ) (diagonal f) v σ = f σ * v σ := by
  rw [toEuclideanCLM_apply]
  simp [diagonal_apply, ite_mul]

/-- The mean value of a diagonal observable is its average over `|ψ σ|²`. -/
theorem mean_diagonal (f : Config Q → ℂ) (ψ : StateSpace Q) :
    mean ψ (diagonal f) = ∑ σ, f σ * (‖ψ σ‖ : ℂ) ^ 2 := by
  rw [mean, PiLp.inner_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [toEuclideanCLM_diagonal_apply, RCLike.inner_apply, mul_assoc, Complex.mul_conj']

/-- The mean value of a diagonal observable that is odd under a symmetry of the state vanishes. -/
theorem mean_diagonal_eq_zero (e : Config Q ≃ Config Q) {f : Config Q → ℂ} {ψ : StateSpace Q}
    (hψ : ∀ σ, ψ (e σ) = ψ σ) (hf : ∀ σ, f (e σ) = -f σ) : mean ψ (diagonal f) = 0 := by
  have h : ∑ σ, f σ * (‖ψ σ‖ : ℂ) ^ 2 = -∑ σ, f σ * (‖ψ σ‖ : ℂ) ^ 2 := by
    conv_lhs => rw [← Equiv.sum_comp e]
    simp only [hψ, hf, neg_mul, sum_neg_distrib]
  rw [mean_diagonal]
  exact CharZero.eq_neg_self_iff.1 h

/-- A diagonal observable that is `1` wherever the wave function does not vanish has the mean
value `1`. -/
theorem mean_diagonal_eq_one {f : Config Q → ℂ} {ψ : StateSpace Q} (hψ : ‖ψ‖ = 1)
    (hf : ∀ σ, ψ σ ≠ 0 → f σ = 1) : mean ψ (diagonal f) = 1 := by
  have h : ∀ σ, f σ * (‖ψ σ‖ : ℂ) ^ 2 = (‖ψ σ‖ : ℂ) ^ 2 := by
    intro σ
    by_cases h : ψ σ = 0
    · simp [h]
    · rw [hf σ h, one_mul]
  have h2 : ∑ σ, ‖ψ σ‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  rw [mean_diagonal]
  simp only [h]
  exact_mod_cast h2

/-- The normalized superposition of all configurations that satisfy `p`, with equal amplitudes. -/
noncomputable def indicatorState (p : Config Q → Prop) [DecidablePred p] : StateSpace Q :=
  (‖WithLp.toLp 2 fun σ => if p σ then (1 : ℂ) else 0‖ : ℂ)⁻¹
    • WithLp.toLp 2 fun σ => if p σ then (1 : ℂ) else 0

variable {p : Config Q → Prop} [DecidablePred p]

omit [∀ x, DecidableEq (Q x)] in
/-- The amplitudes of `indicatorState`: one constant where `p` holds, zero elsewhere. -/
theorem indicatorState_apply (σ : Config Q) :
    indicatorState p σ
      = (‖WithLp.toLp 2 fun σ => if p σ then (1 : ℂ) else 0‖ : ℂ)⁻¹ * if p σ then 1 else 0 := rfl

omit [∀ x, DecidableEq (Q x)] in
/-- The unnormalized indicator is not zero if some configuration satisfies `p`. -/
theorem norm_indicator_ne_zero (h : ∃ σ, p σ) :
    ‖WithLp.toLp 2 fun σ => if p σ then (1 : ℂ) else 0‖ ≠ 0 := by
  obtain ⟨σ, hσ⟩ := h
  rw [Ne, norm_eq_zero]
  intro h0
  have h1 := congrArg (fun v : StateSpace Q => v σ) h0
  simp [hσ] at h1

omit [∀ x, DecidableEq (Q x)] in
/-- `indicatorState` is normalized if some configuration satisfies `p`. -/
theorem norm_indicatorState (h : ∃ σ, p σ) : ‖indicatorState p‖ = 1 :=
  norm_smul_inv_norm (norm_ne_zero_iff.1 (norm_indicator_ne_zero h))

omit [∀ x, DecidableEq (Q x)] in
/-- The amplitude of a configuration that satisfies `p` does not vanish. -/
theorem indicatorState_ne_zero {σ : Config Q} (h : p σ) : indicatorState p σ ≠ 0 := by
  rw [indicatorState_apply, ite_eq_left h, mul_one]
  exact inv_ne_zero (Complex.ofReal_ne_zero.2 (norm_indicator_ne_zero ⟨σ, h⟩))

omit [∀ x, DecidableEq (Q x)] in
/-- The wave function of `indicatorState` vanishes exactly outside of `p`. -/
theorem of_indicatorState_ne_zero {σ : Config Q} (h : indicatorState p σ ≠ 0) : p σ := by
  by_contra hp
  exact h (by rw [indicatorState_apply, ite_eq_right hp, mul_zero])

omit [∀ x, DecidableEq (Q x)] in
/-- A symmetry of the set of configurations is a symmetry of the state. -/
theorem indicatorState_comp {σ τ : Config Q} (h : p σ ↔ p τ) :
    indicatorState p σ = indicatorState p τ := by
  simp only [indicatorState_apply, h]

end Matrices

variable {N : ℕ}

/-- The value of `σᶻ` in the basis state `a`: `+1` for `0` (up) and `-1` for `1` (down). -/
def zSign (a : Fin 2) : ℂ := if a = 0 then 1 else -1

/-- Turning a spin over changes the sign of `σᶻ`. -/
theorem zSign_rev (a : Fin 2) : zSign a.rev = -zSign a := by
  fin_cases a <;> simp [zSign]

/-- `(σᶻ)² = 1`. -/
theorem zSign_mul_self (a : Fin 2) : zSign a * zSign a = 1 := by
  fin_cases a <;> simp [zSign]

/-- The configuration with the spin of the site `i` turned over. -/
def flipAt (i : Site N) (σ : Config (Spins N)) : Config (Spins N) :=
  Function.update σ i (σ i).rev

/-- The turned spin. -/
theorem flipAt_same (i : Site N) (σ : Config (Spins N)) : flipAt i σ i = (σ i).rev :=
  Function.update_self ..

/-- The other spins are unchanged. -/
theorem flipAt_of_ne {i j : Site N} (h : j ≠ i) (σ : Config (Spins N)) : flipAt i σ j = σ j :=
  Function.update_of_ne h ..

/-- `σᶻ` is diagonal in the configuration basis. -/
theorem sigmaZ_eq_diagonal (i : Site N) : sigmaZ i = diagonal fun σ => zSign (σ i) := by
  ext σ τ
  rw [sigmaZ, onSite_apply, diagonal_apply]
  have ha : ∀ a b : Fin 2, !![(1 : ℂ), 0; 0, -1] a b = if a = b then zSign a else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [zSign]
  rw [ha, ← ite_and]
  refine ite_congr (propext ⟨fun h => funext fun y => ?_, fun h => ?_⟩) (fun _ => rfl)
    (fun _ => rfl)
  · by_cases hy : y = i
    · exact hy ▸ h.2
    · exact h.1 y hy
  · subst h
    exact ⟨fun _ _ => rfl, rfl⟩

/-- `σˣ` turns over the spin: `(σˣ_i ψ)(σ) = ψ(σ with the spin at i turned over)`. -/
theorem sigmaX_apply (i : Site N) (v : StateSpace (Spins N)) (σ : Config (Spins N)) :
    toEuclideanCLM (𝕜 := ℂ) (sigmaX i) v σ = v (flipAt i σ) := by
  have ha : ∀ a b : Fin 2, !![(0 : ℂ), 1; 1, 0] a b = if b = a.rev then 1 else 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp
  have h : ∀ τ, sigmaX i σ τ = if τ = flipAt i σ then 1 else 0 := by
    intro τ
    rw [sigmaX, onSite_apply, ha, ← ite_and]
    refine ite_congr (propext ⟨fun h => funext fun y => ?_, fun h => ?_⟩) (fun _ => rfl)
      (fun _ => rfl)
    · by_cases hy : y = i
      · subst hy
        rw [flipAt_same]
        exact h.2
      · rw [flipAt_of_ne hy]
        exact (h.1 y hy).symm
    · subst h
      exact ⟨fun y hy => (flipAt_of_ne hy σ).symm, flipAt_same i σ⟩
  rw [toEuclideanCLM_apply]
  simp [h, ite_mul]

/-- `σᶻ_i σᶻ_j` is diagonal. -/
theorem sigmaZ_mul_eq_diagonal (i j : Site N) :
    sigmaZ i * sigmaZ j = diagonal fun σ => zSign (σ i) * zSign (σ j) := by
  rw [sigmaZ_eq_diagonal, sigmaZ_eq_diagonal, diagonal_mul_diagonal]

end PhysicsMath.QuantumMechanics.ManyBody.Examples
