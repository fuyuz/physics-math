module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import PhysicsMath.CondensedMatter.Superconductivity.BCS.CriticalTemperature
public import PhysicsMath.CondensedMatter.Superconductivity.BCS.FreeEnergy
public import PhysicsMath.CondensedMatter.Superconductivity.Homogeneous

/-!
# The Ginzburg–Landau coefficients

For small `Δ` the mean-field free energy of the pairing Hamiltonian is

`F(Δ) - F(0) = a |Δ|² + (b/2) |Δ|⁴ + O(|Δ|⁶)`,

that is, the free energy density `bulkFreeEnergy a b Δ` of a homogeneous superconductor in the
theory of Ginzburg and Landau, with

`a = 1/G - (1/2) ∑ tanh (ξ_k/2T) / ξ_k` and
`b = ∑ (tanh (ξ_k/2T) - (ξ_k/2T) / cosh² (ξ_k/2T)) / 4 ξ_k³`

(`1/48 T³` for `ξ_k = 0`). If there is a transition, `a` has the sign of `T - T_c`; with at least
one pair of states `b > 0`.

## Physical assumptions
Those of `MeanField.lean`; `k_B = 1`.

## What is not proved
Only the homogeneous part of the Ginzburg–Landau free energy is obtained: the gradient term, the
coupling to the magnetic field and the effective mass need a `Δ` that varies in space (Gor'kov),
which is not covered. The expansion is one of the mean-field free energy, which is not proved to be
the exact one. The free energy here is the one of the whole system of `n` pairs, not a density.

## Main results
- `bcsFreeEnergy_sub_isBigO`, `thermalFreeEnergy_sub_isBigO`
- `glBeta_pos`, `glAlpha_neg_iff`, `glAlpha_eq_zero_iff`, `glAlpha_pos_iff`
- `glBetaTerm_of_ne_zero`, `glBetaTerm_zero`

## References
- M. Tinkham, *Introduction to Superconductivity*, ch. 3
- L. P. Gor'kov, *Microscopic derivation of the Ginzburg–Landau equations in the theory of
  superconductivity*, Sov. Phys. JETP **9** (1959) 1364 (not covered here)
-/

@[expose] public section

open Real Filter Asymptotics PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Entropy
open scoped Topology

namespace PhysicsMath.CondensedMatter.Superconductivity.BCS

variable {ι : Type*} [Fintype ι] {ξ : ι → ℝ} {G T ε : ℝ}

/-- The coefficient `a = 1/G - (1/2) ∑ tanh (ξ_k/2T) / ξ_k` of `|Δ|²`. -/
noncomputable def glAlpha (ξ : ι → ℝ) (G T : ℝ) : ℝ := 1 / G - pairSum ξ T 0 / 2

/-- The contribution of one pair of states of energy `ε` to the coefficient `b`. -/
noncomputable def glBetaTerm (T ε : ℝ) : ℝ :=
  -(deriv (deriv logCoshSqrt) (ε ^ 2 / (4 * T ^ 2)) / (8 * T ^ 3))

/-- The coefficient `b` of `|Δ|⁴/2`. -/
noncomputable def glBeta (ξ : ι → ℝ) (T : ℝ) : ℝ := ∑ k, glBetaTerm T (ξ k)

theorem glBetaTerm_zero (T : ℝ) : glBetaTerm T 0 = 1 / (48 * T ^ 3) := by
  rw [glBetaTerm, zero_pow two_ne_zero, zero_div, deriv_deriv_logCoshSqrt_zero]
  ring

/-- The usual expression `(tanh (ε/2T) - (ε/2T) / cosh² (ε/2T)) / 4 ε³`. -/
theorem glBetaTerm_of_ne_zero (hT : 0 < T) (hε : ε ≠ 0) :
    glBetaTerm T ε
      = (tanh (ε / (2 * T)) - ε / (2 * T) / cosh (ε / (2 * T)) ^ 2) / (4 * ε ^ 3) := by
  -- both sides are even in `ε`
  wlog h : 0 < ε generalizing ε
  · have h' : 0 < -ε := neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) hε)
    have := this (neg_ne_zero.2 hε) h'
    rw [glBetaTerm, neg_sq, ← glBetaTerm] at this
    rw [this, neg_div, tanh_neg, cosh_neg]
    ring
  set t := ε / (2 * T) with ht
  have ht0 : 0 < t := div_pos h (by positivity)
  have hy : ε ^ 2 / (4 * T ^ 2) = t ^ 2 := by
    rw [ht, div_pow]
    ring
  have hs : √(t ^ 2) = t := sqrt_sq ht0.le
  have hy0 : 0 < t ^ 2 := by positivity
  have he : deriv logCoshSqrt =ᶠ[𝓝 (t ^ 2)] fun z => tanhc √z / 2 := by
    filter_upwards [Ioi_mem_nhds hy0] with z hz
    exact (hasDerivAt_logCoshSqrt (Set.mem_Ioi.1 hz).le).deriv
  have hd : HasDerivAt (fun z => tanhc √z / 2)
      ((1 / cosh t ^ 2 * t - tanh t) / t ^ 2 * (1 / (2 * t)) / 2) (t ^ 2) := by
    have h1 := hasDerivAt_sqrt hy0.ne'
    rw [hs] at h1
    have h2 := hasDerivAt_tanhc ht0.ne'
    rw [← hs] at h2
    have := (h2.comp (t ^ 2) h1).div_const 2
    rwa [hs] at this
  have hε' : ε = 2 * T * t := by
    rw [ht]
    field_simp
  rw [glBetaTerm, hy, he.deriv_eq, hd.deriv, hε']
  field_simp
  ring

/-- **`b > 0`**, the condition under which the Ginzburg–Landau free energy is bounded below. -/
theorem glBeta_pos [Nonempty ι] (hT : 0 < T) (ξ : ι → ℝ) : 0 < glBeta ξ T := by
  refine Finset.sum_pos (fun k _ => neg_pos.2 (div_neg_of_neg_of_pos ?_ (by positivity)))
    Finset.univ_nonempty
  exact deriv_deriv_logCoshSqrt_neg (by positivity)

/-! ### The sign of `a` -/

theorem glAlpha_eq (hG : G ≠ 0) (ξ : ι → ℝ) (T : ℝ) :
    glAlpha ξ G T = (1 - critSum ξ G T) / G := by
  rw [glAlpha, critSum]
  field_simp

/-- `a < 0` exactly below the critical temperature. -/
theorem glAlpha_neg_iff (hG : 0 < G) (h : CanPair ξ G) (hT : 0 < T) :
    glAlpha ξ G T < 0 ↔ T < criticalTemperature ξ G := by
  rw [glAlpha_eq hG.ne', div_neg_iff, ← one_lt_critSum_iff hG h hT, sub_neg, sub_pos]
  exact ⟨fun hh => hh.elim (fun h' => absurd h'.2 hG.not_gt) And.left,
    fun hh => Or.inr ⟨hh, hG⟩⟩

theorem glAlpha_eq_zero_iff (hG : 0 < G) (h : CanPair ξ G) (hT : 0 < T) :
    glAlpha ξ G T = 0 ↔ T = criticalTemperature ξ G := by
  obtain ⟨hTc, he⟩ := criticalTemperature_spec hG h
  have := nonempty_of_critSum_eq_one he
  rw [glAlpha_eq hG.ne', div_eq_zero_iff, or_iff_left hG.ne', sub_eq_zero, ← he]
  exact (strictAntiOn_critSum hG ξ).eq_iff_eq hTc hT

/-- `a > 0` exactly above the critical temperature. -/
theorem glAlpha_pos_iff (hG : 0 < G) (h : CanPair ξ G) (hT : 0 < T) :
    0 < glAlpha ξ G T ↔ criticalTemperature ξ G < T := by
  obtain ⟨hTc, he⟩ := criticalTemperature_spec hG h
  have := nonempty_of_critSum_eq_one he
  rw [glAlpha_eq hG.ne', div_pos_iff_of_pos_right hG, sub_pos, ← he]
  exact (strictAntiOn_critSum hG ξ).lt_iff_gt hT hTc

/-! ### The expansion -/

private theorem analyticAt_term (T ε : ℝ) :
    AnalyticAt ℝ (fun x => ε - 2 * T * (log 2 + logCoshSqrt ((ε ^ 2 + x) / (4 * T ^ 2)))) 0 := by
  have hin : AnalyticAt ℝ (fun x : ℝ => (ε ^ 2 + x) / (4 * T ^ 2)) 0 :=
    (analyticAt_const.add analyticAt_id).div_const
  have hL : AnalyticAt ℝ logCoshSqrt ((ε ^ 2 + 0) / (4 * T ^ 2)) :=
    analyticAt_logCoshSqrt (by positivity)
  exact analyticAt_const.sub (analyticAt_const.mul
    (analyticAt_const.add (hL.comp_of_eq hin rfl)))

private theorem analyticAt_bcsFreeEnergy (ξ : ι → ℝ) (G T : ℝ) :
    AnalyticAt ℝ (bcsFreeEnergy ξ G T) 0 :=
  analyticAt_id.div_const.add (Finset.analyticAt_fun_sum _ fun k _ => analyticAt_term T (ξ k))

/-- The second derivative of the free energy at `x = 0` is `b`. -/
private theorem deriv_deriv_bcsFreeEnergy (hT : 0 < T) (ξ : ι → ℝ) (G : ℝ) :
    deriv (deriv (bcsFreeEnergy ξ G T)) 0 = glBeta ξ T := by
  have hin : ∀ (ε x : ℝ), HasDerivAt (fun x => (ε ^ 2 + x) / (4 * T ^ 2)) (1 / (4 * T ^ 2)) x :=
    fun ε x => ((hasDerivAt_id x).const_add _).div_const _
  have hnear : ∀ k, ∀ᶠ x in 𝓝 (0 : ℝ),
      AnalyticAt ℝ logCoshSqrt ((ξ k ^ 2 + x) / (4 * T ^ 2)) := by
    intro k
    have h : AnalyticAt ℝ logCoshSqrt ((ξ k ^ 2 + 0) / (4 * T ^ 2)) :=
      analyticAt_logCoshSqrt (by positivity)
    exact (hin (ξ k) 0).continuousAt.eventually h.eventually_analyticAt
  have h1 : deriv (bcsFreeEnergy ξ G T) =ᶠ[𝓝 0]
      fun x => 1 / G - ∑ k, deriv logCoshSqrt ((ξ k ^ 2 + x) / (4 * T ^ 2)) / (2 * T) := by
    filter_upwards [eventually_all.2 hnear] with x hx
    have h : ∀ k, HasDerivAt
        (fun x => ξ k - 2 * T * (log 2 + logCoshSqrt ((ξ k ^ 2 + x) / (4 * T ^ 2))))
        (-(deriv logCoshSqrt ((ξ k ^ 2 + x) / (4 * T ^ 2)) / (2 * T))) x := by
      intro k
      have := ((((hx k).differentiableAt.hasDerivAt.comp x (hin (ξ k) x)).const_add
        (log 2)).const_mul (2 * T)).const_sub (ξ k)
      refine this.congr_deriv ?_
      field_simp
      ring
    have hsum := ((hasDerivAt_id x).div_const G).fun_add
      (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => h k)
    refine (hsum.congr_deriv ?_).deriv
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]
  have h2 : HasDerivAt
      (fun x => 1 / G - ∑ k, deriv logCoshSqrt ((ξ k ^ 2 + x) / (4 * T ^ 2)) / (2 * T))
      (-∑ k, deriv (deriv logCoshSqrt) (ξ k ^ 2 / (4 * T ^ 2)) * (1 / (4 * T ^ 2)) / (2 * T))
      0 := by
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => ?_).const_sub _
    have h : AnalyticAt ℝ logCoshSqrt ((ξ k ^ 2 + 0) / (4 * T ^ 2)) :=
      analyticAt_logCoshSqrt (by positivity)
    have := (h.deriv.differentiableAt.hasDerivAt.comp 0 (hin (ξ k) 0)).div_const (2 * T)
    rwa [add_zero] at this
  rw [h1.deriv_eq, h2.deriv, glBeta, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [glBetaTerm]
  field_simp
  ring

/-- The expansion in `x = |Δ|²`: `F(x) = F(0) + a x + (b/2) x² + O(x³)`. -/
theorem bcsFreeEnergy_taylor (hT : 0 < T) (ξ : ι → ℝ) (G : ℝ) :
    (fun x => bcsFreeEnergy ξ G T x - bcsFreeEnergy ξ G T 0
        - (glAlpha ξ G T * x + glBeta ξ T / 2 * x ^ 2))
      =O[𝓝 0] fun x => x ^ 3 := by
  have h := (analyticAt_bcsFreeEnergy ξ G T).hasFPowerSeriesAt.isBigO_sub_partialSum_pow 3
  have h1 : deriv (bcsFreeEnergy ξ G T) 0 = glAlpha ξ G T :=
    (hasDerivAt_bcsFreeEnergy hT ξ G le_rfl).deriv
  refine (h.congr_left fun x => ?_).trans (isBigO_of_le _ fun x => ?_)
  · rw [zero_add, FormalMultilinearSeries.partialSum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
      FormalMultilinearSeries.ofScalars_apply_eq, iteratedDeriv_succ, iteratedDeriv_zero, h1,
      deriv_deriv_bcsFreeEnergy hT, Nat.factorial, smul_eq_mul]
    push_cast
    ring
  · rw [norm_pow, norm_pow, norm_norm]

/-- **The Ginzburg–Landau free energy from the pairing Hamiltonian**:
`F(Δ) - F(0) = bulkFreeEnergy a b Δ + O(|Δ|⁶)`. -/
theorem bcsFreeEnergy_sub_isBigO (hT : 0 < T) (ξ : ι → ℝ) (G : ℝ) :
    (fun Δ : ℂ => bcsFreeEnergy ξ G T (‖Δ‖ ^ 2) - bcsFreeEnergy ξ G T 0
        - bulkFreeEnergy (glAlpha ξ G T) (glBeta ξ T) Δ)
      =O[𝓝 0] fun Δ => ‖Δ‖ ^ 6 := by
  have hx : Tendsto (fun Δ : ℂ => ‖Δ‖ ^ 2) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun Δ : ℂ => ‖Δ‖ ^ 2 := by fun_prop
    simpa using h.tendsto 0
  refine ((bcsFreeEnergy_taylor hT ξ G).comp_tendsto hx).congr (fun Δ => ?_) (fun Δ => ?_)
  · rw [Function.comp_apply, bulkFreeEnergy]
    ring
  · rw [Function.comp_apply, ← pow_mul]

/-- The same for the free energy of the Gibbs state of the mean-field Hamiltonian. -/
theorem thermalFreeEnergy_sub_isBigO {n : ℕ} (hT : 0 < T) (ξ : Fin n → ℝ) (G : ℝ) :
    (fun Δ : ℂ => thermalFreeEnergy (meanFieldHamiltonian ξ G Δ)
          (isHermitian_meanFieldHamiltonian ξ G Δ) (1 / T)
        - thermalFreeEnergy (meanFieldHamiltonian ξ G 0)
          (isHermitian_meanFieldHamiltonian ξ G 0) (1 / T)
        - bulkFreeEnergy (glAlpha ξ G T) (glBeta ξ T) Δ)
      =O[𝓝 0] fun Δ => ‖Δ‖ ^ 6 := by
  refine (bcsFreeEnergy_sub_isBigO hT ξ G).congr_left fun Δ => ?_
  rw [thermalFreeEnergy_meanField hT.ne', thermalFreeEnergy_meanField hT.ne', norm_zero,
    zero_pow two_ne_zero]

end PhysicsMath.CondensedMatter.Superconductivity.BCS
