module

public import PhysicsMath.Mathematics.SzegoLimit
public import PhysicsMath.StatisticalMechanics.QuantumTransport.NumberStatistics
public import PhysicsMath.StatisticalMechanics.QuantumTransport.WavePackets

/-!
# The distribution of the outgoing charge

The number of electrons in `N` successive outgoing packets of one lead is a sum of `N`
independent coin tosses, whose probabilities are the eigenvalues of the Toeplitz matrix of
`g_j = ∑ k, |S_jk|² f k`. By Szegő's limit theorem its cumulant generating function per time is
`(1/2π) ∫ log (1 + (e^λ - 1) g_j)`. If the electrons come from one side only (`f_L = 1`,
`f_R = 0`), `g` is the transmission probability, and this is **Levitov's binomial distribution**:
every attempt, `W/(2π)` of them per time, succeeds with the probability `𝒯(E)`.

## Physical assumptions
Those of `WavePackets`. The `N` outgoing packets are in the state of independent fermions with
their occupation matrix (`fermionState (outgoingOccupation j N)`): a state of independent
fermions, restricted to some of the modes, is again of this kind. This is not derived here.

Not covered: the distribution of the net charge, outgoing minus incoming, for electrons that come
from both sides, at long times; complex counting fields in the limit.

## Main definitions
- `outgoingNumberProbability`

## Main results
- `outgoingNumberProbability_eq_coinDistribution`
- `tendsto_log_momentGenerating_div`:
  `log ⟨e^{λN_out}⟩ / (N τ) → (1/2π) ∫ log (1 + (e^λ - 1) g_j)`
- `outgoingNumberProbability_of_const`: for a constant occupation `c` the distribution is binomial
  for every `N`; with `c = 1` all `N` packets are occupied, without noise

## References
- L. S. Levitov, H. Lee, G. B. Lesovik, *Electron counting statistics and coherent states of
  electric current*, J. Math. Phys. **37**, 4845 (1996)
- A. G. Abanov, D. A. Ivanov, *Allowed charge transfers between coherent conductors driven by a
  time-dependent scatterer*, Phys. Rev. Lett. **100**, 086602 (2008)
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter Real PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.QuantumTransport.ScatteringSystem

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (X : ScatteringSystem κ)

/-- The probability of finding `n` electrons in `N` successive outgoing packets of the
lead `j`. -/
noncomputable def outgoingNumberProbability (j : κ) (N n : ℕ) : ℂ :=
  numberProbability (fermionState (X.outgoingOccupation j N)) 1 univ n

private theorem sum_outgoingNumberProbability_mul_pow (j : κ) (N : ℕ) (z : ℂ) :
    ∑ n ∈ range (N + 1), X.outgoingNumberProbability j N n * z ^ n
      = (1 + (z - 1) • X.outgoingOccupation j N).det := by
  have hC := (X.isOccupationMatrix_outgoingOccupation j N).isHermitian
  have h := sum_numberProbability_mul_pow (U := 1) hC (by simp) univ z
  have hq : modeProjection (1 : Matrix (Fin N) (Fin N) ℂ) univ = 1 := by
    simp [modeProjection]
  rw [Fintype.card_fin, hq, Matrix.one_mul, Matrix.mul_one] at h
  exact h

private theorem outgoingNumberProbability_eq_zero (j : κ) {N n : ℕ} (hn : N < n) :
    X.outgoingNumberProbability j N n = 0 := by
  rw [outgoingNumberProbability, numberProbability]
  refine Finset.sum_eq_zero fun S hS => ?_
  have h := (S ∩ univ).card_le_univ
  rw [(mem_filter.1 hS).2, Fintype.card_fin] at h
  exact absurd h hn.not_ge

/-- **The number of outgoing electrons is a sum of independent coin tosses**, whose
probabilities are the eigenvalues of the occupation matrix of the packets. -/
theorem outgoingNumberProbability_eq_coinDistribution (j : κ) (N : ℕ) :
    X.outgoingNumberProbability j N = coinDistribution fun i =>
      ((X.isOccupationMatrix_outgoingOccupation j N).isHermitian.eigenvalues i : ℂ) := by
  refine eq_coinDistribution_of_forall_sum_mul_pow _ _ (N + 1)
    (fun n hn => X.outgoingNumberProbability_eq_zero j hn) fun z _ => ?_
  rw [sum_outgoingNumberProbability_mul_pow, det_one_add_smul_eq_prod]

/-- The moment generating function `⟨e^{λN_out}⟩` in terms of the eigenvalues. -/
theorem momentGenerating_eq_prod (j : κ) (N : ℕ) (s : ℝ) :
    ∑ n ∈ range (N + 1), X.outgoingNumberProbability j N n * (exp s : ℂ) ^ n
      = ((∏ i, (1 + (exp s - 1)
          * (X.isOccupationMatrix_outgoingOccupation j N).isHermitian.eigenvalues i) : ℝ) : ℂ) := by
  rw [sum_outgoingNumberProbability_mul_pow, det_one_add_smul_eq_prod
    (X.isOccupationMatrix_outgoingOccupation j N).isHermitian, Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  push_cast
  ring

private theorem one_add_mul_pos (s : ℝ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 < 1 + (exp s - 1) * x := by
  have h : 1 + (exp s - 1) * x = (1 - x) + exp s * x := by ring
  rw [h]
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    simp
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 h1) (mul_pos (exp_pos s) h)

/-- **The full counting statistics** of the outgoing charge at long times:
`log ⟨e^{λN_out}⟩ / (N τ) → (1/2π) ∫ log (1 + (e^λ - 1) g_j(E)) dE`. -/
theorem tendsto_log_momentGenerating_div (j : κ) (s : ℝ) :
    Tendsto (fun N : ℕ => log (∑ n ∈ range (N + 1),
        X.outgoingNumberProbability j N n * (exp s : ℂ) ^ n).re / (N * X.packetTime)) atTop
      (𝓝 ((2 * π)⁻¹ * ∫ E in X.lo..X.hi,
        log (1 + (exp s - 1) * X.outgoingDistribution j E))) := by
  set φ : ℝ → ℝ := fun x => log (1 + (exp s - 1) * x) with hφ
  have hφc : ContinuousOn φ (Set.Icc 0 1) :=
    (Continuous.continuousOn (by fun_prop)).log fun x hx => (one_add_mul_pos s hx.1 hx.2).ne'
  have h := (tendsto_sum_eigenvalues_toeplitzMatrix (hab := X.lo_lt_hi)
    (X.isBoundedSymbol_outgoingDistribution j) (X.outgoingDistribution_nonneg j)
    (X.outgoingDistribution_le_one j) hφc).div_const X.packetTime
  have hval : (X.hi - X.lo)⁻¹ * (∫ E in X.lo..X.hi, φ (X.outgoingDistribution j E))
        / X.packetTime
      = (2 * π)⁻¹ * ∫ E in X.lo..X.hi,
          log (1 + (exp s - 1) * X.outgoingDistribution j E) := by
    have hW : X.hi - X.lo ≠ 0 := (sub_pos.2 X.lo_lt_hi).ne'
    rw [packetTime]
    field_simp
    rfl
  rw [hval] at h
  refine h.congr fun N => ?_
  rw [div_div]
  congr 1
  have htr : ∀ (A B : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian),
      A = B → ∑ i, φ (hA.eigenvalues i) = ∑ i, φ (hB.eigenvalues i) := by
    rintro A B hA hB rfl
    rfl
  rw [htr _ _ _ (X.isOccupationMatrix_outgoingOccupation j N).isHermitian
    (X.outgoingOccupation_eq_toeplitzMatrix j N).symm, momentGenerating_eq_prod,
    Complex.ofReal_re, log_prod]
  intro i _
  have hi := (X.isOccupationMatrix_outgoingOccupation j N).eigenvalues_mem_Icc i
  exact (one_add_mul_pos s hi.1 hi.2).ne'

/-- **A constant occupation gives the binomial distribution**, for every number of packets. -/
theorem outgoingNumberProbability_of_const (j : κ) {c : ℝ}
    (hc : ∀ E, X.outgoingDistribution j E = c) (N n : ℕ) :
    X.outgoingNumberProbability j N n = N.choose n * (c : ℂ) ^ n * (1 - (c : ℂ)) ^ (N - n) := by
  have hT : X.outgoingOccupation j N = (c : ℂ) • 1 := by
    rw [outgoingOccupation_eq_toeplitzMatrix]
    ext s t
    have h : (fun E => (X.outgoingDistribution j E : ℂ)) = fun _ => (c : ℂ) * 1 := by
      funext E
      rw [hc, mul_one]
    rw [toeplitzMatrix, of_apply, h, bandCoeff_const_mul, bandCoeff_one, Matrix.smul_apply,
      Matrix.one_apply]
    simp only [sub_eq_zero, Int.natCast_inj, Fin.val_inj, smul_eq_mul]
  have h : X.outgoingNumberProbability j N = coinDistribution fun _ : Fin N => (c : ℂ) := by
    refine eq_coinDistribution_of_forall_sum_mul_pow _ _ (N + 1)
      (fun n hn => X.outgoingNumberProbability_eq_zero j hn) fun z _ => ?_
    have hd : (1 : Matrix (Fin N) (Fin N) ℂ) + (z - 1) • ((c : ℂ) • 1)
        = (1 - (c : ℂ) + c * z) • 1 := by
      rw [smul_smul]
      nth_rewrite 1 [← one_smul ℂ (1 : Matrix (Fin N) (Fin N) ℂ)]
      rw [← add_smul]
      congr 1
      ring
    rw [sum_outgoingNumberProbability_mul_pow, hT, hd, det_smul, det_one, mul_one,
      prod_const, card_univ]
  rw [h, coinDistribution]
  have hw : ∀ S ∈ univ.filter (fun S : Finset (Fin N) => S.card = n),
      coinWeight (fun _ : Fin N => (c : ℂ)) S = (c : ℂ) ^ n * (1 - (c : ℂ)) ^ (N - n) := by
    intro S hS
    rw [coinWeight, prod_const, prod_const, card_compl, Fintype.card_fin, (mem_filter.1 hS).2]
  rw [sum_congr rfl hw, sum_const, ← powerset_univ, ← powersetCard_eq_filter, card_powersetCard,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Levitov's formula**: if the electrons come from the left only, the occupation of the
outgoing states on the right is the transmission probability. -/
theorem outgoingDistribution_of_one_sided (X : ScatteringSystem (Fin 2))
    (h0 : ∀ E, X.f 0 E = 1) (h1 : ∀ E, X.f 1 E = 0) (E : ℝ) :
    X.outgoingDistribution 1 E = X.transmission 1 0 E := by
  rw [outgoingDistribution, Fin.sum_univ_two, h0, h1, mul_one, mul_zero, add_zero]

end PhysicsMath.StatisticalMechanics.QuantumTransport.ScatteringSystem
