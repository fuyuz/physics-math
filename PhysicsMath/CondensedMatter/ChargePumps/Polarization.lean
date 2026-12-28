module

public import PhysicsMath.CondensedMatter.ChargePumps.Basic

/-!
# The pumped charge is the change of the polarization

For a smooth orthonormal frame `V (k, λ)` of the filled states, periodic in the momentum `k`, the
polarization is `p (λ) = (i / 2π) ∫ tr (V† ∂ₖV) dk` (King-Smith and Vanderbilt), in units of the
electron charge times the lattice constant. The charge transported while the cycle is driven from
`0` to `λ` is `p (λ) - p (0)` up to `O(ħ / T)`. Another frame changes `p (λ)` by an integer. If such
a frame exists on the whole cycle and is also periodic in `λ`, the pump transports nothing.

## Physical assumptions
None beyond the description of the system, see `ChargePumps/Basic.lean`.

## Main definitions
- `IsPeriodicFrame P V U`, `polarization V λ`

## Main results
- `exists_abs_transportedCharge_sub_polarization_le`
- `exists_polarization_eq_add_int`: the choice of the frame changes `p` by an integer
- `exists_abs_transportedCharge_le_of_periodicFrame`

## Not covered
The existence of periodic frames, and the polarization of a finite sample with its boundaries.

## References
- R. D. King-Smith, D. Vanderbilt, *Theory of polarization of crystalline solids*, Phys. Rev. B
  **47**, 1651 (1993)
- J. Zak, *Berry's phase for energy bands in solids*, Phys. Rev. Lett. **62**, 2747 (1989)
-/

@[expose] public section

open Matrix Set Complex
open scoped Real

namespace PhysicsMath.CondensedMatter.ChargePumps

open PhysicsMath.QuantumMechanics.AdiabaticTheorem PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.CondensedMatter.ChernInsulators PhysicsMath.Mathematics

variable {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}

/-- A twice continuously differentiable orthonormal frame `V` of the range of `P` on the open set
`U` of momenta and parameters, periodic in the momentum. -/
structure IsPeriodicFrame (P : ℝ × ℝ → Matrix n n ℂ) (V : ℝ × ℝ → Matrix n (Fin r) ℂ)
    (U : Set (ℝ × ℝ)) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- The frame is `C²`. -/
  smooth : ∀ q ∈ U, SmoothMatrixAt 2 V q
  /-- The columns are orthonormal. -/
  isometry : ∀ q ∈ U, (V q)ᴴ * V q = 1
  /-- They span the range of `P`. -/
  proj : ∀ q ∈ U, V q * (V q)ᴴ = P q
  /-- The frame is periodic in the momentum. -/
  periodic : ∀ q, V (q + (2 * π, 0)) = V q

/-- The **polarization** `(i / 2π) ∫ tr (V† ∂ₖV) dk` of the states `V (k, lam)`. -/
noncomputable def polarization (V : ℝ × ℝ → Matrix n (Fin r) ℂ) (lam : ℝ) : ℂ :=
  I / (2 * π) * ∫ k in (0 : ℝ)..2 * π, ((V (k, lam))ᴴ * matrixDeriv (1, 0) V (k, lam)).trace

namespace IsPeriodicFrame

variable {P : ℝ × ℝ → Matrix n n ℂ} {V V' : ℝ × ℝ → Matrix n (Fin r) ℂ} {U U' : Set (ℝ × ℝ)}

/-- The frame as a `ProjectionFrame`. -/
noncomputable def toProjectionFrame (h : IsPeriodicFrame P V U) : ProjectionFrame P U r :=
  orthonormalFrame h.isOpen V h.smooth h.isometry h.proj

omit [DecidableEq n] in
/-- The flux of the curvature through `0 ≤ λ ≤ l` is the change of the polarization. -/
theorem integral_berryCurvature (h : IsPeriodicFrame P V U) {l : ℝ}
    (hl : uIcc 0 (2 * π) ×ˢ uIcc 0 l ⊆ U) :
    -(I / (2 * π)) * (∫ k in (0 : ℝ)..2 * π, ∫ lam in (0 : ℝ)..l, berryCurvature P (k, lam))
      = polarization V l - polarization V 0 := by
  have hper : ∀ y : ℝ, h.toProjectionFrame.connection (0, 1) (2 * π, y)
      = h.toProjectionFrame.connection (0, 1) (0, y) := by
    intro y
    have e : ((2 * π, y) : ℝ × ℝ) = (0, y) + (2 * π, 0) := by simp
    have hd : matrixDeriv (0, 1) V ((0, y) + (2 * π, 0)) = matrixDeriv (0, 1) V (0, y) := by
      ext i j
      have h1 := fderiv_comp_add_right (2 * π, 0) (𝕜 := ℝ) (f := fun q => V q i j) (x := (0, y))
      simp only [h.periodic] at h1
      rw [matrixDeriv_apply, matrixDeriv_apply, h1]
    change ((V (2 * π, y))ᴴ * matrixDeriv (0, 1) V (2 * π, y)).trace
      = ((V (0, y))ᴴ * matrixDeriv (0, 1) V (0, y)).trace
    rw [e, hd, h.periodic]
  have hF := h.toProjectionFrame.integral_curvature hl
  have hc : ∀ y, (∫ x in (0 : ℝ)..2 * π, h.toProjectionFrame.connection (1, 0) (x, y))
      = ∫ k in (0 : ℝ)..2 * π, ((V (k, y))ᴴ * matrixDeriv (1, 0) V (k, y)).trace :=
    fun _ => rfl
  simp only [hper, hc] at hF
  simp only [berryCurvature]
  rw [hF, polarization, polarization]
  ring

omit [DecidableEq n] in
/-- **Another frame changes the polarization by an integer.** -/
theorem exists_polarization_eq_add_int (h : IsPeriodicFrame P V U) (h' : IsPeriodicFrame P V' U')
    {lam : ℝ} (hU : ∀ k, (k, lam) ∈ U) (hU' : ∀ k, (k, lam) ∈ U') :
    ∃ m : ℤ, polarization V' lam = polarization V lam + m := by
  set F := h.toProjectionFrame with hF
  set F' := h'.toProjectionFrame with hF'
  set g : ℝ → Matrix (Fin r) (Fin r) ℂ := fun k => F.transition F' (k, lam) with hg
  set gi : ℝ → Matrix (Fin r) (Fin r) ℂ := fun k => F'.transition F (k, lam) with hgi
  set g' : ℝ → Matrix (Fin r) (Fin r) ℂ :=
    fun k => matrixDeriv (1, 0) (F.transition F') (k, lam) with hg'
  have hs : ∀ k, SmoothMatrixAt 2 (F.transition F') (k, lam) := fun k =>
    (F.smooth_W _ (hU k)).mul (F'.smooth_V _ (hU' k))
  have hd : ∀ k i j, HasDerivAt (fun s => g s i j) (g' k i j) k := by
    intro k i j
    have h1 := ((hs k i j).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ => (s, lam)) k ((hasDerivAt_id k).prodMk (hasDerivAt_const k lam))
    exact h1
  have hinv : ∀ k, gi k * g k = 1 := fun k => by
    rw [hgi, hg]
    exact F'.transition_mul_transition F (hU' k) (hU k) ▸ rfl
  have hadd : ∀ k, F'.connection (1, 0) (k, lam)
      = F.connection (1, 0) (k, lam) + (gi k * g' k).trace := fun k =>
    F.connection_eq_add F' (hU k) (hU' k)
  have hci : ∀ {S : Set (ℝ × ℝ)} (G : ProjectionFrame P S r), (∀ k, (k, lam) ∈ S) →
      Continuous fun k => G.connection (1, 0) (k, lam) := fun G hG =>
    continuous_iff_continuousAt.2 fun k =>
      (G.contDiffAt_connection (hG k)).continuousAt.comp_of_eq
        (Continuous.prodMk continuous_id continuous_const).continuousAt rfl
  have hc : Continuous fun k => (gi k * g' k).trace := by
    have e : (fun k => (gi k * g' k).trace)
        = fun k => F'.connection (1, 0) (k, lam) - F.connection (1, 0) (k, lam) :=
      funext fun k => by rw [hadd]; ring
    rw [e]
    exact (hci F' hU').sub (hci F hU)
  have hexp := exp_integral_trace_eq (g := g) (g' := g') (h := gi) (L := 2 * π)
    (fun k _ => hd k) (fun k _ => hinv k) hc.continuousOn
  have hper : g (2 * π) = g 0 := by
    have e : ((2 * π, lam) : ℝ × ℝ) = (0, lam) + (2 * π, 0) := by simp
    change (V (2 * π, lam))ᴴ * V' (2 * π, lam) = (V (0, lam))ᴴ * V' (0, lam)
    rw [e, h.periodic, h'.periodic]
  have hdet : (g 0).det ≠ 0 := by
    intro h0
    have h1 := congrArg det (hinv 0)
    rw [det_mul, h0, mul_zero, det_one] at h1
    exact zero_ne_one h1
  rw [hper] at hexp
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 ((mul_eq_right₀ hdet).1 hexp)
  refine ⟨-m, ?_⟩
  have hsum : (∫ k in (0 : ℝ)..2 * π, F'.connection (1, 0) (k, lam))
      = (∫ k in (0 : ℝ)..2 * π, F.connection (1, 0) (k, lam))
        + ∫ k in (0 : ℝ)..2 * π, (gi k * g' k).trace := by
    simp only [hadd]
    exact intervalIntegral.integral_add ((hci F hU).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  change I / (2 * π) * (∫ k in (0 : ℝ)..2 * π, F'.connection (1, 0) (k, lam))
    = I / (2 * π) * (∫ k in (0 : ℝ)..2 * π, F.connection (1, 0) (k, lam)) + _
  rw [hsum, hm, mul_add]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  congr 1
  push_cast
  field_simp
  rw [I_sq]
  ring

end IsPeriodicFrame

variable {H : ℝ × ℝ → Matrix n n ℂ} {μ : ℝ}

/-- **The transported charge is the change of the polarization** (King-Smith and Vanderbilt), up to
an error of order `ħ / T`: from `λ = 0` to `λ = l` it is `p (l) - p (0)`. -/
theorem exists_abs_transportedCharge_sub_polarization_le (hH : IsGappedHamiltonian H μ) :
    ∃ K, 0 ≤ K ∧ ∀ (r : ℕ) (V : ℝ × ℝ → Matrix n (Fin r) ℂ) (U : Set (ℝ × ℝ)),
      IsPeriodicFrame hH.filledBand V U → ∀ ħ T : ℝ, 0 < ħ → 0 < T →
      ∀ ρ : ℝ → ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n,
      (∀ k, IsVonNeumannEvolution ħ (pumpHamiltonian (blochObservable hH) T k) (ρ k)) →
      (∀ k, ρ k 0 = bandOperator hH (k, 0)) →
      ∀ l ∈ Icc 0 (2 * π), uIcc 0 (2 * π) ×ˢ uIcc 0 l ⊆ U →
        |transportedCharge ħ (blochObservable hH) T ρ (l * T / (2 * π))
          - (polarization V l - polarization V 0).re| ≤ K * ħ / T := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_transportedCharge_sub_integral_le hH
  refine ⟨K, hK0, fun r V U hV ħ T hħ hT ρ hρ hρ0 l hl hU => ?_⟩
  have h1 := hK ħ T hħ hT ρ hρ hρ0 l hl
  rw [hV.integral_berryCurvature hU] at h1
  refine le_trans ?_ h1
  have h2 := abs_re_le_norm ((transportedCharge ħ (blochObservable hH) T ρ (l * T / (2 * π)) : ℂ)
    - (polarization V l - polarization V 0))
  rwa [sub_re, ofReal_re] at h2

/-- **A pump with a frame that is periodic in momentum and in the cycle transports nothing**, up to
an error of order `ħ / T`. -/
theorem exists_abs_transportedCharge_le_of_periodicFrame (hH : IsGappedHamiltonian H μ)
    {V : ℝ × ℝ → Matrix n (Fin r) ℂ} (hV : IsPeriodicFrame hH.filledBand V univ)
    (hV₂ : ∀ q, V (q + (0, 2 * π)) = V q) :
    ∃ K, 0 ≤ K ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T →
      ∀ ρ : ℝ → ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n,
      (∀ k, IsVonNeumannEvolution ħ (pumpHamiltonian (blochObservable hH) T k) (ρ k)) →
      (∀ k, ρ k 0 = bandOperator hH (k, 0)) →
        |transportedCharge ħ (blochObservable hH) T ρ T| ≤ K * ħ / T := by
  have h0 : chernNumber hH.filledBand = 0 :=
    chernNumber_eq_zero_of_orthonormal V (fun q => hV.smooth q (mem_univ q))
      (fun q => hV.isometry q (mem_univ q)) (fun q => hV.proj q (mem_univ q)) hV.periodic hV₂
  obtain ⟨C, hC, K, hK0, hK⟩ := exists_abs_transportedCharge_sub_chernNumber_le hH
  rw [h0] at hC
  have hC0 : C = 0 := by exact_mod_cast hC.symm
  refine ⟨K, hK0, fun ħ T hħ hT ρ hρ hρ0 => ?_⟩
  have h := hK ħ T hħ hT ρ hρ hρ0
  rwa [hC0, Int.cast_zero, sub_zero] at h

end PhysicsMath.CondensedMatter.ChargePumps
