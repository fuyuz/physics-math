module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhysicsMath.Mathematics.RadialBallIntegrals
public import PhysicsMath.Mathematics.RelativisticRadialIntegrals
public import PhysicsMath.ParticlePhysics.DiracEquation.PlaneWaves

/-!
# The model of Nambu and Jona-Lasinio: a mass without a mass

In the mean-field approximation the four-fermion interaction of massless fermions is replaced by a
mass `M` of the fermions and the energy `M²/(4G)` per volume. The fermions fill the states of
negative energy, `ν` per momentum, with momenta `|p| < Λ`:
`ℰ(M) = M²/(4G) - ν ∫_{|p|<Λ} d³p/(2π)³ √(p² + M²)`.
The minimum is at `M = 0` for `G ≤ G_c = 2π²/(νΛ²)`. For `G > G_c` it is at `±M ≠ 0`, the solution
of the gap equation, and `M = 0` is a local maximum: the chiral symmetry is broken
spontaneously. Unlike in superconductivity, a minimal coupling is needed.

## Physical assumptions
The energy `ℰ` describes the system. Its ingredients are inputs: the **mean-field
approximation** and the **cutoff** `Λ`, on which the results depend. `ν` is the number of filled
states per momentum, `2N` for `N` colours times flavours. The eigenvalues of Dirac's Hamiltonian
are derived (`dirac_eigenvalues`).

## Main definitions
- `momentumIntegral Λ g`: `∫_{|p|<Λ} d³p/(2π)³ g(|p|)`
- `njlEnergy ν G Λ M`, `criticalCoupling ν Λ`, `SolvesGap ν G Λ M`, `dynamicalMass ν G Λ`

## Main results
- `dirac_eigenvalues`: `α·p + β M` has the eigenvalues `±√(p² + M²)`, each twice
- `njlEnergy_eq`, `hasDerivAt_njlEnergy`
- `exists_solvesGap_iff`, `eq_dynamicalMass`
- `isMin_njlEnergy_iff`: **the minima**; `isLocalMax_njlEnergy_zero`
- `tendsto_dynamicalMass`: `M → 0` for `G → G_c`
- `inverseRootIntegral_sq` (in `Mathematics`) is the closed form of the integral of the gap
  equation

## Not covered
Fluctuations around the mean field, other regularizations, confinement.

## References
- Y. Nambu, G. Jona-Lasinio, *Dynamical Model of Elementary Particles Based on an Analogy with
  Superconductivity. I*, Phys. Rev. 122, 345 (1961)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ChiralSymmetry

open Matrix Complex MeasureTheory Set Filter Metric PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
open scoped Topology Real

variable {nu G L M : ℝ}

/-! ### The one-particle states -/

/-- **The energies of a Dirac particle**: for four-component spinors, `α·p + β M` has the
eigenvalues `E` with `E² = |p|² + M²`, each twice. -/
theorem dirac_eigenvalues {m : Type*} [Fintype m] [DecidableEq m] {α : Fin 3 → Matrix m m ℂ}
    {β : Matrix m m ℂ} (h : IsDiracFamily α β) (hcard : Fintype.card m = 4) (M : ℝ)
    (p : Fin 3 → ℝ) {E : ℝ} (hE : E ^ 2 = ∑ i, p i ^ 2 + M ^ 2) (hE0 : E ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (diracMatrix α β M p - (E : ℂ) • 1).mulVecLin) = 2 := by
  have hγ := isDiracFamily_iff_isClifford.1 h
  set q : FourVector := Fin.cons E p with hq
  have h1 : q 1 = p 0 := by rw [hq, ← Fin.succ_zero_eq_one, Fin.cons_succ]
  have h2 : q 2 = p 1 := by rw [hq, ← Fin.succ_one_eq_two, Fin.cons_succ]
  have h3 : q 3 = p 2 := by
    rw [hq, show (3 : Fin 4) = (2 : Fin 3).succ by decide, Fin.cons_succ]
  have h0 : q 0 = E := by rw [hq, Fin.cons_zero]
  have hslash : slash (gammaOf α β) q = β * ((E : ℂ) • 1 - ∑ i, (p i : ℂ) • α i) := by
    have hm : ∀ i : Fin 3, metricSign i.succ = -1 := fun i => by
      fin_cases i <;> simp [metricSign]
    have hm0 : metricSign 0 = 1 := by simp [metricSign]
    have hq' : ∀ i : Fin 3, q i.succ = p i := fun i => by rw [hq, Fin.cons_succ]
    rw [slash, Fin.sum_univ_succ, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [gammaOf, Fin.cons_zero, Fin.cons_succ, hm, hm0, h0, hq', one_mul, neg_one_mul,
      ofReal_neg, neg_smul, Matrix.mul_smul]
  have hker : LinearMap.ker (diracMatrix α β M p - (E : ℂ) • 1).mulVecLin
      = amplitudes (gammaOf α β) M q := by
    ext v
    rw [mem_amplitudes, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec,
      one_mulVec, sub_eq_zero, hslash, diracMatrix, add_mulVec, ← mulVec_mulVec, sub_mulVec,
      smul_mulVec, smul_mulVec, one_mulVec]
    have hbb : ∀ w, β *ᵥ (β *ᵥ w) = w := fun w => by
      rw [mulVec_mulVec, h.beta_mul_self, one_mulVec]
    constructor
    · intro hv
      rw [← hv, add_sub_cancel_left, mulVec_smul, hbb]
    · intro hv
      have h' := congrArg (β *ᵥ ·) hv
      simp only [hbb, mulVec_smul] at h'
      exact (eq_sub_iff_add_eq'.1 h'.symm)
  rw [hker]
  refine finrank_amplitudes_eq_two hγ hcard (fun hq0 => hE0 ?_) ?_
  · rw [← h0, hq0, Pi.zero_apply]
  · rw [minkowski_apply, h0, h1, h2, h3]
    rw [Fin.sum_univ_three] at hE
    linear_combination hE

/-! ### The energy of the vacuum -/

/-- `∫_{|p| < Λ} d³p/(2π)³ g(|p|)`. -/
noncomputable def momentumIntegral (L : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ p in closedBall (0 : EuclideanSpace ℝ (Fin 3)) L, g ‖p‖) / (2 * π) ^ 3

/-- In spherical coordinates, `(1/2π²) ∫₀^Λ p² g(p) dp`. -/
theorem momentumIntegral_eq (hL : 0 ≤ L) (g : ℝ → ℝ) :
    momentumIntegral L g = (∫ r in (0 : ℝ)..L, r ^ 2 * g r) / (2 * π ^ 2) := by
  rw [momentumIntegral, setIntegral_closedBall_norm g hL]
  field_simp
  ring

/-- **The energy density** of the vacuum in the mean-field approximation. -/
noncomputable def njlEnergy (nu G L M : ℝ) : ℝ :=
  M ^ 2 / (4 * G) - nu * momentumIntegral L fun p => √(p ^ 2 + M ^ 2)

/-- The energy as a function of `x = M²`. -/
private noncomputable def njlPotential (nu G L x : ℝ) : ℝ :=
  x / (4 * G) - nu / (2 * π ^ 2) * rootIntegral L x

theorem njlEnergy_eq (hL : 0 ≤ L) (nu G M : ℝ) :
    njlEnergy nu G L M = M ^ 2 / (4 * G) - nu / (2 * π ^ 2) * rootIntegral L (M ^ 2) := by
  rw [njlEnergy, momentumIntegral_eq hL, rootIntegral]
  ring

/-- **The gap equation** `1/(2G) = (ν/2π²) ∫₀^Λ p²/√(p² + M²) dp`. -/
def SolvesGap (nu G L M : ℝ) : Prop :=
  1 / (2 * G) = nu / (2 * π ^ 2) * inverseRootIntegral L (M ^ 2)

/-- The critical coupling `G_c = 2π²/(νΛ²)`. -/
noncomputable def criticalCoupling (nu L : ℝ) : ℝ := 2 * π ^ 2 / (nu * L ^ 2)

theorem hasDerivAt_njlEnergy (hL : 0 ≤ L) (nu G : ℝ) (hM : M ≠ 0) :
    HasDerivAt (njlEnergy nu G L)
      (M * (1 / (2 * G) - nu / (2 * π ^ 2) * inverseRootIntegral L (M ^ 2))) M := by
  have hsq : HasDerivAt (fun M : ℝ => M ^ 2) (2 * M) M := by
    simpa using hasDerivAt_pow 2 M
  have hK : HasDerivAt (fun M => rootIntegral L (M ^ 2))
      (inverseRootIntegral L (M ^ 2) / 2 * (2 * M)) M :=
    HasDerivAt.comp M (h := fun M : ℝ => M ^ 2)
      (hasDerivAt_rootIntegral L (pow_two_pos_of_ne_zero hM)) hsq
  have h := (hsq.div_const (4 * G)).sub (hK.const_mul (nu / (2 * π ^ 2)))
  rw [show njlEnergy nu G L = fun M => M ^ 2 / (4 * G) - nu / (2 * π ^ 2) * rootIntegral L (M ^ 2)
    from funext (njlEnergy_eq hL nu G)]
  refine h.congr_deriv ?_
  ring

private theorem continuous_njlPotential (nu G L : ℝ) : Continuous (njlPotential nu G L) := by
  have h := continuous_rootIntegral L
  unfold njlPotential
  fun_prop

private theorem hasDerivAt_njlPotential (nu G L : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (njlPotential nu G L)
      ((1 / (2 * G) - nu / (2 * π ^ 2) * inverseRootIntegral L x) / 2) x := by
  refine (((hasDerivAt_id x).div_const (4 * G)).sub
    ((hasDerivAt_rootIntegral L hx).const_mul (nu / (2 * π ^ 2)))).congr_deriv ?_
  ring

private theorem njlEnergy_eq_potential (hL : 0 ≤ L) (M : ℝ) :
    njlEnergy nu G L M = njlPotential nu G L (M ^ 2) := njlEnergy_eq hL nu G M

theorem criticalCoupling_pos (hnu : 0 < nu) (hL : 0 < L) : 0 < criticalCoupling nu L := by
  unfold criticalCoupling
  positivity

/-- `G > G_c` exactly if the right side of the gap equation at `M = 0` exceeds the left side. -/
theorem criticalCoupling_lt_iff (hnu : 0 < nu) (hL : 0 < L) (hG : 0 < G) :
    criticalCoupling nu L < G ↔ 1 / (2 * G) < nu / (2 * π ^ 2) * inverseRootIntegral L 0 := by
  have h : nu / (2 * π ^ 2) * (L ^ 2 / 2) = 1 / (2 * criticalCoupling nu L) / 1 := by
    rw [criticalCoupling]
    field_simp
  have hc := criticalCoupling_pos hnu hL
  rw [inverseRootIntegral_zero hL.le, h, div_one,
    one_div_lt_one_div (mul_pos two_pos hG) (mul_pos two_pos hc),
    mul_lt_mul_iff_of_pos_left two_pos]

private theorem exists_sq_solution (hnu : 0 < nu) (hL : 0 < L)
    (h : criticalCoupling nu L < G) :
    ∃ x, 0 < x ∧ 1 / (2 * G) = nu / (2 * π ^ 2) * inverseRootIntegral L x := by
  have hG : 0 < G := (criticalCoupling_pos hnu hL).trans h
  have hc : 0 < nu / (2 * π ^ 2) := by positivity
  set t := 1 / (2 * G) / (nu / (2 * π ^ 2)) with ht
  have ht0 : 0 < t := by positivity
  have h0 : t < inverseRootIntegral L 0 := by
    rw [ht, div_lt_iff₀' hc]
    exact (criticalCoupling_lt_iff hnu hL hG).1 h
  obtain ⟨X, hX, hX0⟩ := (((tendsto_inverseRootIntegral hL.le).eventually_lt_const ht0).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc' hX0.le
    ((continuousOn_inverseRootIntegral hL.le).mono Icc_subset_Ici_self) ⟨hX.le, h0.le⟩
  refine ⟨x, hx.1.lt_of_ne fun e => h0.ne (by rw [← hxt, ← e]), ?_⟩
  rw [hxt, ht, mul_div_cancel₀ _ hc.ne']

/-- **The dynamical mass**: the positive solution of the gap equation for `G > G_c`, and `0`
otherwise. -/
noncomputable def dynamicalMass (nu G L : ℝ) : ℝ :=
  Classical.epsilon fun M => (criticalCoupling nu L < G → 0 < M ∧ SolvesGap nu G L M)
    ∧ (¬criticalCoupling nu L < G → M = 0)

private theorem dynamicalMass_spec (hnu : 0 < nu) (hL : 0 < L) :
    (criticalCoupling nu L < G → 0 < dynamicalMass nu G L
        ∧ SolvesGap nu G L (dynamicalMass nu G L))
      ∧ (¬criticalCoupling nu L < G → dynamicalMass nu G L = 0) := by
  refine Classical.epsilon_spec (p := fun M =>
    (criticalCoupling nu L < G → 0 < M ∧ SolvesGap nu G L M)
      ∧ (¬criticalCoupling nu L < G → M = 0)) ?_
  by_cases h : criticalCoupling nu L < G
  · obtain ⟨x, hx, he⟩ := exists_sq_solution hnu hL h
    refine ⟨√x, fun _ => ⟨Real.sqrt_pos.2 hx, ?_⟩, fun h' => absurd h h'⟩
    rwa [SolvesGap, Real.sq_sqrt hx.le]
  · exact ⟨0, fun h' => absurd h' h, fun _ => rfl⟩

theorem dynamicalMass_pos (hnu : 0 < nu) (hL : 0 < L)
    (h : criticalCoupling nu L < G) : 0 < dynamicalMass nu G L :=
  ((dynamicalMass_spec hnu hL).1 h).1

theorem solvesGap_dynamicalMass (hnu : 0 < nu) (hL : 0 < L)
    (h : criticalCoupling nu L < G) : SolvesGap nu G L (dynamicalMass nu G L) :=
  ((dynamicalMass_spec hnu hL).1 h).2

theorem dynamicalMass_of_le (hnu : 0 < nu) (hL : 0 < L)
    (h : G ≤ criticalCoupling nu L) : dynamicalMass nu G L = 0 :=
  (dynamicalMass_spec hnu hL).2 h.not_gt

/-- For a solution of the gap equation the coupling has the sign of the degeneracy. -/
theorem mul_pos_of_solvesGap (hnu : nu ≠ 0) (hL : 0 < L) (h : SolvesGap nu G L M) :
    0 < G * nu := by
  have hI : 0 < inverseRootIntegral L (M ^ 2) :=
    (inverseRootIntegral_nonneg hL.le (M ^ 2 + 1)).trans_lt (strictAntiOn_inverseRootIntegral hL
      (sq_nonneg M) (add_nonneg (sq_nonneg M) zero_le_one) (lt_add_one _))
  have hG : G ≠ 0 := by
    rintro rfl
    rw [SolvesGap, mul_zero, div_zero, eq_comm] at h
    exact mul_ne_zero (div_ne_zero hnu (by positivity)) hI.ne' h
  have e : G * nu = π ^ 2 / inverseRootIntegral L (M ^ 2) := by
    rw [SolvesGap] at h
    field_simp at h ⊢
    linear_combination -h
  rw [e]
  exact div_pos (by positivity) hI

/-- The gap equation has solutions only for a positive coupling. -/
theorem coupling_pos_of_solvesGap (hnu : 0 < nu) (hL : 0 < L)
    (h : SolvesGap nu G L M) : 0 < G :=
  pos_of_mul_pos_left (mul_pos_of_solvesGap hnu.ne' hL h) hnu.le

/-- **A positive solution of the gap equation exists exactly for `G > G_c`.** -/
theorem exists_solvesGap_iff (hnu : 0 < nu) (hL : 0 < L) :
    (∃ M, 0 < M ∧ SolvesGap nu G L M) ↔ criticalCoupling nu L < G := by
  refine ⟨fun ⟨M, hM, h⟩ => ?_, fun h => ⟨_, dynamicalMass_pos hnu hL h,
    solvesGap_dynamicalMass hnu hL h⟩⟩
  rw [criticalCoupling_lt_iff hnu hL (coupling_pos_of_solvesGap hnu hL h),
    show 1 / (2 * G) = _ from h]
  exact mul_lt_mul_of_pos_left (strictAntiOn_inverseRootIntegral hL self_mem_Ici (sq_nonneg M)
    (pow_pos hM 2)) (by positivity)

/-- **The positive solution is unique.** -/
theorem eq_dynamicalMass (hnu : 0 < nu) (hL : 0 < L) (hM : 0 < M)
    (h : SolvesGap nu G L M) : M = dynamicalMass nu G L := by
  have hG := coupling_pos_of_solvesGap hnu hL h
  have hc := (exists_solvesGap_iff hnu hL).1 ⟨M, hM, h⟩
  have h' := solvesGap_dynamicalMass hnu hL hc
  have hc0 : nu / (2 * π ^ 2) ≠ 0 := by positivity
  have e := mul_left_cancel₀ hc0 (h.symm.trans h')
  have e2 := (strictAntiOn_inverseRootIntegral hL).injOn (sq_nonneg M) (sq_nonneg _) e
  exact (sq_eq_sq₀ hM.le (dynamicalMass_pos hnu hL hc).le).1 e2

/-! ### The minima -/

/-- The potential in `x = M²` has exactly one minimum on `x ≥ 0`. -/
private theorem njlPotential_dynamicalMass_lt (hnu : 0 < nu) (hL : 0 < L) (hG : 0 < G) {x : ℝ}
    (hx : 0 ≤ x) (hne : x ≠ dynamicalMass nu G L ^ 2) :
    njlPotential nu G L (dynamicalMass nu G L ^ 2) < njlPotential nu G L x := by
  have hc : 0 < nu / (2 * π ^ 2) := by positivity
  set x0 := dynamicalMass nu G L ^ 2 with hx0
  have hx00 : 0 ≤ x0 := sq_nonneg _
  -- the derivative is positive beyond the dynamical mass
  have hup : ∀ y, 0 < y → x0 < y → 0 < 1 / (2 * G) - nu / (2 * π ^ 2)
      * inverseRootIntegral L y := by
    intro y hy hxy
    rw [sub_pos]
    by_cases h : criticalCoupling nu L < G
    · rw [show 1 / (2 * G) = _ from solvesGap_dynamicalMass hnu hL h, ← hx0]
      exact mul_lt_mul_of_pos_left (strictAntiOn_inverseRootIntegral hL hx00 hy.le hxy) hc
    · have h0 := not_lt.1 (mt (criticalCoupling_lt_iff hnu hL hG).2 h)
      exact (mul_lt_mul_of_pos_left (strictAntiOn_inverseRootIntegral hL self_mem_Ici hy.le hy)
        hc).trans_le h0
  rcases hne.lt_or_gt with hlt | hgt
  · have h : criticalCoupling nu L < G := by
      by_contra h
      rw [hx0, dynamicalMass_of_le hnu hL (not_lt.1 h), zero_pow two_ne_zero] at hlt
      exact hlt.not_ge hx
    have hanti : StrictAntiOn (njlPotential nu G L) (Icc 0 x0) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 x0)
        (continuous_njlPotential nu G L).continuousOn fun y hy => ?_
      rw [interior_Icc] at hy
      rw [(hasDerivAt_njlPotential nu G L hy.1).deriv,
        show 1 / (2 * G) = _ from solvesGap_dynamicalMass hnu hL h, ← hx0]
      exact div_neg_of_neg_of_pos (sub_neg.2 (mul_lt_mul_of_pos_left
        (strictAntiOn_inverseRootIntegral hL hy.1.le hx00 hy.2) hc)) two_pos
    exact hanti ⟨hx, hlt.le⟩ (right_mem_Icc.2 hx00) hlt
  · have hmono : StrictMonoOn (njlPotential nu G L) (Ici x0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici x0)
        (continuous_njlPotential nu G L).continuousOn fun y hy => ?_
      rw [interior_Ici, mem_Ioi] at hy
      have hy0 := hx00.trans_lt hy
      rw [(hasDerivAt_njlPotential nu G L hy0).deriv]
      exact half_pos (hup y hy0 hy)
    exact hmono self_mem_Ici hgt.le hgt

/-- **The minima of the energy**: `M = 0` for `G ≤ G_c`, and `M = ±dynamicalMass` for
`G > G_c`. -/
theorem isMin_njlEnergy_iff (hnu : 0 < nu) (hL : 0 < L) (hG : 0 < G) (M : ℝ) :
    (∀ N, njlEnergy nu G L M ≤ njlEnergy nu G L N) ↔ M ^ 2 = dynamicalMass nu G L ^ 2 := by
  simp only [njlEnergy_eq_potential hL.le]
  refine ⟨fun h => ?_, fun h N => ?_⟩
  · by_contra hne
    exact (h _).not_gt (njlPotential_dynamicalMass_lt hnu hL hG (sq_nonneg M) hne)
  · rw [h]
    rcases eq_or_ne (N ^ 2) (dynamicalMass nu G L ^ 2) with e | e
    · rw [e]
    · exact (njlPotential_dynamicalMass_lt hnu hL hG (sq_nonneg N) e).le

/-- For `G > G_c` the symmetric point `M = 0` lies higher than the masses up to the dynamical
mass: it is a local maximum. -/
theorem njlEnergy_lt_zero (hnu : 0 < nu) (hL : 0 < L)
    (h : criticalCoupling nu L < G) (hM : M ≠ 0) (hlt : |M| ≤ dynamicalMass nu G L) :
    njlEnergy nu G L M < njlEnergy nu G L 0 := by
  have hc : 0 < nu / (2 * π ^ 2) := by positivity
  set x0 := dynamicalMass nu G L ^ 2 with hx0
  have hanti : StrictAntiOn (njlPotential nu G L) (Icc 0 x0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 x0)
      (continuous_njlPotential nu G L).continuousOn fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hasDerivAt_njlPotential nu G L hy.1).deriv,
      show 1 / (2 * G) = _ from solvesGap_dynamicalMass hnu hL h, ← hx0]
    exact div_neg_of_neg_of_pos (sub_neg.2 (mul_lt_mul_of_pos_left
      (strictAntiOn_inverseRootIntegral hL hy.1.le (sq_nonneg _) hy.2) hc)) two_pos
  have hMx : M ^ 2 ≤ x0 := by
    rw [hx0, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg M) hlt 2
  rw [njlEnergy_eq_potential hL.le, njlEnergy_eq_potential hL.le, zero_pow two_ne_zero]
  exact hanti ⟨le_rfl, sq_nonneg _⟩ ⟨sq_nonneg _, hMx⟩ (pow_two_pos_of_ne_zero hM)

theorem isLocalMax_njlEnergy_zero (hnu : 0 < nu) (hL : 0 < L)
    (h : criticalCoupling nu L < G) : IsLocalMax (njlEnergy nu G L) 0 := by
  have hpos := dynamicalMass_pos hnu hL h
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hpos) hpos] with M hM
  rcases eq_or_ne M 0 with rfl | hM0
  · exact le_rfl
  · exact (njlEnergy_lt_zero hnu hL h hM0 (abs_le.2 ⟨hM.1.le, hM.2.le⟩)).le

/-- **`M → 0` for `G → G_c`.** -/
theorem tendsto_dynamicalMass (hnu : 0 < nu) (hL : 0 < L) :
    Tendsto (fun G => dynamicalMass nu G L) (𝓝[>] criticalCoupling nu L) (𝓝 0) := by
  have hc : 0 < nu / (2 * π ^ 2) := by positivity
  have hGc := criticalCoupling_pos hnu hL
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hlt : nu / (2 * π ^ 2) * inverseRootIntegral L (ε ^ 2)
      < 1 / (2 * criticalCoupling nu L) := by
    have h : 1 / (2 * criticalCoupling nu L)
        = nu / (2 * π ^ 2) * inverseRootIntegral L 0 := by
      rw [inverseRootIntegral_zero hL.le, criticalCoupling]
      field_simp
    rw [h]
    exact mul_lt_mul_of_pos_left (strictAntiOn_inverseRootIntegral hL self_mem_Ici
      (sq_nonneg ε) (pow_pos hε 2)) hc
  have hcont : ContinuousAt (fun G : ℝ => 1 / (2 * G)) (criticalCoupling nu L) :=
    continuousAt_const.div (by fun_prop) (mul_ne_zero two_ne_zero hGc.ne')
  filter_upwards [(hcont.eventually_const_lt hlt).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with G h1 (h2 : criticalCoupling nu L < G)
  have hG := hGc.trans h2
  have hpos := dynamicalMass_pos hnu hL h2
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  by_contra hge
  rw [not_lt] at hge
  have h3 := (strictAntiOn_inverseRootIntegral hL).antitoneOn (sq_nonneg ε) (sq_nonneg _)
    (pow_le_pow_left₀ hε.le hge 2)
  rw [show 1 / (2 * G) = _ from solvesGap_dynamicalMass hnu hL h2] at h1
  exact h1.not_ge (mul_le_mul_of_nonneg_left h3 hc.le)

end PhysicsMath.ParticlePhysics.ChiralSymmetry
