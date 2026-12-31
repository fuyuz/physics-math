module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.ArccosEndpoint

/-!
# The tilted washboard potential of a current biased junction

A junction with a current source `I = s I_c` moves in the potential
`U(φ) = -E_J (cos φ + s φ)` with `E_J = ħ I_c/2e`, and the capacitance `C` plays the role of the
mass `M = (ħ/2e)² C` in `M φ'' = -U'(φ)`. Here `0 ≤ s < 1`.

## Physical assumptions
- The junction and its capacitance are a particle of mass `M` in the potential `U` (the resistance
  is neglected, unlike `Shunted.lean`): the second relation of Josephson and Kirchhoff's rule for the
  current. An input that describes the circuit.
- Classical motion; escape by tunnelling or thermal noise is not treated.

## Main results
- `isLocalMin_washboard_iff`: the minima are at `arcsin s + 2πk`
- `isMaxOn_washboard_barrier`, `washboard_barrier`: the barrier towards larger `φ` is
  `2 E_J (√(1 - s²) - s arccos s)`
- `tendsto_washboard_barrier`: close to `s = 1` it is `(4√2/3) E_J (1 - s)^{3/2}`
- `hasDerivAt_washboardForce`, `isOscillation_washboard`: small oscillations around a minimum have
  the frequency `√(E_J/M) (1 - s²)^{1/4}`

## References
- W. C. Stewart, Appl. Phys. Lett. **12**, 277 (1968), doi 10.1063/1.1651991
- D. E. McCumber, J. Appl. Phys. **39**, 3113 (1968), doi 10.1063/1.1656743
-/

@[expose] public section

open Real Filter Set PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.JosephsonCircuits

variable {EJ s M φ : ℝ}

/-- The potential `-E_J (cos φ + s φ)`. -/
noncomputable def washboard (EJ s φ : ℝ) : ℝ := -(EJ * (cos φ + s * φ))

theorem hasDerivAt_washboard (EJ s φ : ℝ) :
    HasDerivAt (washboard EJ s) (EJ * (sin φ - s)) φ := by
  refine (((hasDerivAt_cos φ).add ((hasDerivAt_id φ).const_mul s)).const_mul EJ).neg.congr_deriv ?_
  ring

private theorem deriv_washboard (EJ s : ℝ) :
    deriv (washboard EJ s) = fun φ => EJ * (sin φ - s) :=
  funext fun φ => (hasDerivAt_washboard EJ s φ).deriv

private theorem hasDerivAt_deriv_washboard (EJ s φ : ℝ) :
    HasDerivAt (fun φ => EJ * (sin φ - s)) (EJ * cos φ) φ :=
  ((hasDerivAt_sin φ).sub_const s).const_mul EJ

private theorem sin_arcsin_add (hs : 0 ≤ s) (hs1 : s ≤ 1) (k : ℤ) :
    sin (arcsin s + k * (2 * π)) = s := by
  rw [sin_add_int_mul_two_pi, sin_arcsin (by linarith) hs1]

private theorem cos_arcsin_add (s : ℝ) (k : ℤ) :
    cos (arcsin s + k * (2 * π)) = √(1 - s ^ 2) := by
  rw [cos_add_int_mul_two_pi, cos_arcsin]

/-- **The minima of the washboard** are at `arcsin s + 2πk`. -/
theorem isLocalMin_washboard_iff (hEJ : 0 < EJ) (hs : 0 ≤ s) (hs1 : s < 1) :
    IsLocalMin (washboard EJ s) φ ↔ ∃ k : ℤ, φ = arcsin s + k * (2 * π) := by
  have hroot : 0 < √(1 - s ^ 2) := sqrt_pos.2 (by nlinarith)
  have h2 : ∀ x, deriv (deriv (washboard EJ s)) x = EJ * cos x := fun x => by
    rw [deriv_washboard]
    exact (hasDerivAt_deriv_washboard EJ s x).deriv
  have hc : ∀ x, ContinuousAt (washboard EJ s) x := fun x =>
    (hasDerivAt_washboard EJ s x).continuousAt
  constructor
  · intro h
    have h0 := h.hasDerivAt_eq_zero (hasDerivAt_washboard EJ s φ)
    have hsin : sin (arcsin s) = sin φ := by
      rw [sin_arcsin (by linarith) hs1.le]
      linarith [(mul_eq_zero.1 h0).resolve_left hEJ.ne']
    obtain ⟨k, hk | hk⟩ := sin_eq_sin_iff.1 hsin
    · exact ⟨k, by rw [hk]; ring⟩
    exfalso
    have hcos : cos φ = -√(1 - s ^ 2) := by
      rw [hk, show (2 * (k : ℝ) + 1) * π - arcsin s = (π - arcsin s) + k * (2 * π) by ring,
        cos_add_int_mul_two_pi, cos_pi_sub, cos_arcsin]
    have hmax : IsLocalMax (washboard EJ s) φ := by
      refine isLocalMax_of_deriv_deriv_neg ?_ (by rw [deriv_washboard]; exact h0) (hc φ)
      rw [h2, hcos]
      exact mul_neg_of_pos_of_neg hEJ (neg_neg_of_pos hroot)
    have hconst : washboard EJ s =ᶠ[𝓝 φ] fun _ => washboard EJ s φ := by
      filter_upwards [h, hmax] with x hx hx'
      exact le_antisymm hx' hx
    have h3 : deriv (deriv (washboard EJ s)) φ = 0 := by
      have h4 : deriv (washboard EJ s) =ᶠ[𝓝 φ] fun _ => 0 := by
        refine hconst.deriv.trans (Eventually.of_forall fun x => ?_)
        rw [deriv_const]
      rw [h4.deriv_eq, deriv_const]
    rw [h2, hcos] at h3
    exact (mul_neg_of_pos_of_neg hEJ (neg_neg_of_pos hroot)).ne h3
  · rintro ⟨k, rfl⟩
    refine isLocalMin_of_deriv_deriv_pos ?_ ?_ (hc _)
    · rw [h2, cos_arcsin_add]
      exact mul_pos hEJ hroot
    · simp only [deriv_washboard, sin_arcsin_add hs hs1.le, sub_self, mul_zero]

/-- The maximum of the potential within one period after the minimum is at `π - arcsin s`. -/
theorem isMaxOn_washboard_barrier (hEJ : 0 ≤ EJ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    IsMaxOn (washboard EJ s) (Icc (arcsin s) (arcsin s + 2 * π)) (π - arcsin s) := by
  set a := arcsin s with ha
  have ha0 : 0 ≤ a := arcsin_nonneg.2 hs
  have ha1 : a ≤ π / 2 := arcsin_le_pi_div_two s
  have hsa : sin a = s := sin_arcsin (by linarith) hs1
  have hmono : ∀ u v, ContinuousOn (washboard EJ s) (Icc u v) := fun u v x _ =>
    (hasDerivAt_washboard EJ s x).continuousAt.continuousWithinAt
  have hsin : ∀ x ∈ Icc a (π - a), s ≤ sin x := fun x hx => by
    rw [← hsa]
    rcases le_total x (π / 2) with h | h
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h hx.1
    rw [← sin_pi_sub x]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith)
      (by linarith [hx.2])
  have hsin' : ∀ x ∈ Icc (π - a) (a + 2 * π), sin x ≤ s := fun x hx => by
    rcases le_total x π with h | h
    · rw [← sin_pi_sub x, ← hsa]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) ha1 (by linarith [hx.1])
    rcases le_total x (2 * π) with h' | h'
    · have h1 : 0 ≤ sin (x - π) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [sin_sub_pi] at h1
      linarith
    · rw [← hsa, ← sin_sub_two_pi x]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) ha1 (by linarith [hx.2])
  intro x hx
  change washboard EJ s x ≤ washboard EJ s (π - a)
  rcases le_total x (π - a) with h | h
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a (π - a)) (hmono _ _)
      (fun y _ => (hasDerivAt_washboard EJ s y).hasDerivWithinAt)
      (fun y hy => ?_) ⟨hx.1, h⟩ (right_mem_Icc.2 (by linarith)) h
    exact mul_nonneg hEJ (sub_nonneg.2 (hsin y (interior_subset hy)))
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (π - a) (a + 2 * π)) (hmono _ _)
      (fun y _ => (hasDerivAt_washboard EJ s y).hasDerivWithinAt)
      (fun y hy => ?_) (left_mem_Icc.2 (by linarith)) ⟨h, hx.2⟩ h
    exact mul_nonpos_of_nonneg_of_nonpos hEJ (sub_nonpos.2 (hsin' y (interior_subset hy)))

/-- **The height of the barrier** `2 E_J (√(1 - s²) - s arccos s)`. -/
theorem washboard_barrier (EJ s : ℝ) :
    washboard EJ s (π - arcsin s) - washboard EJ s (arcsin s)
      = 2 * EJ * (√(1 - s ^ 2) - s * arccos s) := by
  simp only [washboard, cos_pi_sub, cos_arcsin, arccos]
  ring

/-- **Close to the critical current** the barrier is `(4√2/3) E_J (1 - s)^{3/2}`. -/
theorem tendsto_washboard_barrier (EJ : ℝ) :
    Tendsto (fun s => (washboard EJ s (π - arcsin s) - washboard EJ s (arcsin s))
        / ((1 - s) * √(1 - s))) (𝓝[<] 1) (𝓝 (4 * √2 / 3 * EJ)) := by
  have h := tendsto_sqrt_sub_mul_arccos_div.const_mul (2 * EJ)
  rw [show 2 * EJ * (2 * √2 / 3) = 4 * √2 / 3 * EJ by ring] at h
  refine h.congr fun s => ?_
  rw [washboard_barrier, mul_div_assoc]

/-- The force `-U'` near a minimum has the derivative `-M ω²` with `ω² = E_J √(1 - s²)/M`. -/
theorem hasDerivAt_washboardForce (EJ s : ℝ) :
    HasDerivAt (fun φ => -deriv (washboard EJ s) φ) (-(EJ * √(1 - s ^ 2))) (arcsin s) := by
  rw [deriv_washboard]
  refine (hasDerivAt_deriv_washboard EJ s _).neg.congr_deriv ?_
  rw [cos_arcsin]

/-- The frequency `√(E_J/M) (1 - s²)^{1/4}` of small oscillations. -/
noncomputable def plasmaFrequency (EJ M s : ℝ) : ℝ := √(EJ / M) * √(√(1 - s ^ 2))

theorem plasmaFrequency_sq (hEJ : 0 ≤ EJ) (hM : 0 < M) (s : ℝ) :
    plasmaFrequency EJ M s ^ 2 = EJ * √(1 - s ^ 2) / M := by
  rw [plasmaFrequency, mul_pow, sq_sqrt (div_nonneg hEJ hM.le), sq_sqrt (sqrt_nonneg _)]
  ring

/-- **Small oscillations**: `ξ = cos ωt` solves `M ξ'' = F'(a) ξ`, the equation of motion
linearized at the minimum `a = arcsin s`, where `F = -U'`. -/
theorem isOscillation_washboard (hEJ : 0 ≤ EJ) (hM : 0 < M) (s t : ℝ) :
    let ω := plasmaFrequency EJ M s
    M * deriv (deriv fun t => cos (ω * t)) t
      = deriv (fun φ => -deriv (washboard EJ s) φ) (arcsin s) * cos (ω * t) := by
  intro ω
  have h1 : deriv (fun t => cos (ω * t)) = fun t => -sin (ω * t) * ω := funext fun t => by
    have h := ((hasDerivAt_id t).const_mul ω).cos
    simpa using h.deriv
  have h2 : HasDerivAt (fun t => -sin (ω * t) * ω) (-(cos (ω * t) * ω) * ω) t := by
    have h := ((hasDerivAt_id t).const_mul ω).sin.neg.mul_const ω
    simpa using h
  have hω : ω ^ 2 = EJ * √(1 - s ^ 2) / M := plasmaFrequency_sq hEJ hM s
  have hM' : M * ω ^ 2 = EJ * √(1 - s ^ 2) := by
    rw [hω, mul_div_cancel₀ _ hM.ne']
  rw [h1, h2.deriv, (hasDerivAt_washboardForce EJ s).deriv]
  linear_combination -cos (ω * t) * hM'

end PhysicsMath.CondensedMatter.JosephsonCircuits
