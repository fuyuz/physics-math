module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Kinematics
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.VMinusA

/-!
# The decay of the pion, `π⁻ → ℓ⁻ ν̄`

The pion has no spin, so that the only vector at hand for the current of the quarks is its
four-momentum `P`. Fermi's coupling then gives the amplitude

`(G/√2) f_π V ū(p) P̸ (1 - γ⁵) v(k)`,

with `P = p + k` the sum of the momenta of the lepton and the antineutrino; the constants `f_π`
and `V` occur only as the product `fV`. The sum over the spins of its square is
`4 G² fV² m_ℓ² (p·k)`, and the rate is `G² fV² m_ℓ² m_π (1 - m_ℓ²/m_π²)²/(8π)`. It is
proportional to the square of the mass of the lepton: a lepton without mass would not be
produced at all, and the pion prefers the muon to the electron although there is more phase space
for the electron.

## Physical assumptions
The golden rule (`Postulates.lean`); the free Dirac equation for the lepton and the antineutrino,
which has no mass. The amplitude `pionAmplitude`, with Fermi's `V - A` coupling, is an input.

## Main definitions
- `pionAmplitude`, `pionSquare`

## Main results
- `pionSquare_eq`: `∑ |amplitude|² = 4 G² fV² m_ℓ² (p·k)`
- `isDecayRate_pion_iff`: **the rate**; `isDecayRate_pion_massless_iff`
- `pion_ratio`: `Γ(π → eν)/Γ(π → μν)`

## Not covered
The structure of the pion, which is in the number `f_π`; radiative corrections, which change the
ratio of the rates by about four percent. The pion in flight is in `TimeDilation.lean`.

## References
- R. P. Feynman, M. Gell-Mann, *Theory of the Fermi interaction*, Phys. Rev. **109**, 193 (1958)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex MeasureTheory Filter Set Metric Real PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
open scoped Topology ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The amplitude of the decay of the pion, `(G/√2) fV ū P̸(1 - γ⁵) v`. -/
noncomputable def pionAmplitude (γ : Fin 4 → Matrix n n ℂ) (G fV : ℝ) (P : FourVector)
    (u v : n → ℂ) : ℂ :=
  ((G / √2 * fV : ℝ) : ℂ) * diracBar γ u (slash γ P * (1 - gamma5 γ)) v

/-- The square of the amplitude, summed over the spins of the lepton (momentum `p`, spinors
`u p`) and of the antineutrino (momentum `k`, spinors `v k`). -/
noncomputable def pionSquare (γ : Fin 4 → Matrix n n ℂ) (G fV ml : ℝ)
    (u v : Momentum → Fin 2 → n → ℂ) (p k : Momentum) : ℝ :=
  ∑ s, ∑ t, normSq (pionAmplitude γ G fV (fourMomentum ml p + fourMomentum 0 k) (u p s) (v k t))

/-- **The sum over the spins**: `∑ |amplitude|² = 4 G² fV² m_ℓ² (p·k)`. -/
theorem pionSquare_eq (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (G fV ml : ℝ)
    {u v : Momentum → Fin 2 → n → ℂ} (hu : ∀ p, IsSpinorPair γ ml (fourMomentum ml p) (u p))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) (p k : Momentum) :
    pionSquare γ G fV ml u v p k
      = 4 * G ^ 2 * fV ^ 2 * ml ^ 2 * minkowski (fourMomentum ml p) (fourMomentum 0 k) := by
  set a := fourMomentum ml p with ha
  set b := fourMomentum 0 k with hb
  set c : ℝ := G / √2 * fV with hc
  have hc2 : c ^ 2 = G ^ 2 * fV ^ 2 / 2 := by
    rw [hc, mul_pow, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have haa : minkowski a a = ml ^ 2 := minkowski_fourMomentum_self ml p
  have hbb : minkowski b b = 0 := by
    rw [hb, minkowski_fourMomentum_self, zero_pow two_ne_zero]
  have hdet : fourDet (a + b) b (a + b) a = 0 :=
    det_zero_of_row_eq (i := 0) (j := 2) (by decide) rfl
  have htr : (slash γ (a + b) * (1 - gamma5 γ) * spinSum γ (v k)
      * diracAdjoint γ (slash γ (a + b) * (1 - gamma5 γ)) * spinSum γ (u p)).trace
      = ((8 * ml ^ 2 * minkowski a b : ℝ) : ℂ) := by
    rw [diracAdjoint_slash_chiral h, spinSum_fourMomentum h hcard (by rfl) (hv k),
      spinSum_fourMomentum h hcard (by rfl) (hu p), ← ha, ← hb,
      trace_chiral_current h.toIsClifford hcard, hdet, ofReal_zero, mul_zero, add_zero]
    congr 1
    simp only [map_add, LinearMap.add_apply, haa, hbb, minkowski_comm b a]
    ring
  have hsum : ((pionSquare γ G fV ml u v p k : ℝ) : ℂ)
      = ((c ^ 2 : ℝ) : ℂ) * ∑ s, ∑ t, diracBar γ (u p s) (slash γ (a + b) * (1 - gamma5 γ)) (v k t)
        * conj (diracBar γ (u p s) (slash γ (a + b) * (1 - gamma5 γ)) (v k t)) := by
    simp only [pionSquare, ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_conj, pionAmplitude, ← ha, ← hb, ← hc, map_mul, conj_ofReal, ofReal_pow]
    ring
  apply ofReal_injective
  rw [hsum, sum_diracBar_mul_star h, htr, ← ofReal_mul, hc2]
  congr 1
  ring

/-- **The rate of the decay of the pion**: for a lepton of mass `0 ≤ m_ℓ < M` the golden rule
holds exactly for `Γ = G² fV² m_ℓ² M (1 - m_ℓ²/M²)²/(8π)`. -/
theorem isDecayRate_pion_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (G fV : ℝ)
    {M ml Γ : ℝ} (hml : 0 ≤ ml) (hM : ml < M) {u v : Momentum → Fin 2 → n → ℂ}
    (hu : ∀ p, IsSpinorPair γ ml (fourMomentum ml p) (u p))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) :
    IsDecayRate₂ M ml 0 (pionSquare γ G fV ml u v) Γ
      ↔ Γ = G ^ 2 * fV ^ 2 * ml ^ 2 * M * (1 - ml ^ 2 / M ^ 2) ^ 2 / (8 * π) := by
  have hM0 : 0 < M := hml.trans_lt hM
  set c : ℝ := G ^ 2 * fV ^ 2 * ml ^ 2 with hc
  set f : ℝ → ℝ := fun r => c * (shellEnergy ml r + r) / shellEnergy ml r with hf
  set R : ℝ → ℝ := fun E => (E ^ 2 - ml ^ 2) / (2 * E) with hR
  -- the density of states
  have hdens : ∀ p : Momentum, p ≠ 0 →
      pionSquare γ G fV ml u v p (-p) / (4 * particleEnergy ml p * particleEnergy 0 (-p))
        = f ‖p‖ := by
    intro p hp
    have hr : 0 < ‖p‖ := norm_pos_iff.2 hp
    have h2 : particleEnergy 0 (-p) = ‖p‖ := by
      rw [particleEnergy, norm_neg, shellEnergy_zero_left hr.le]
    have h1 : 0 < shellEnergy ml ‖p‖ := shellEnergy_pos _ hr
    rw [pionSquare_eq h hcard G fV ml hu hv, minkowski_fourMomentum, h2, inner_neg_right,
      real_inner_self_eq_norm_sq, particleEnergy, hf, hc]
    simp only
    field_simp
    ring
  -- continuity and bounds
  have hfr : Continuous fun r => r ^ 2 * f r := by
    rcases eq_or_ne ml 0 with h0 | h0
    · have : f = 0 := by
        funext r
        simp [hf, hc, h0]
      simp only [this, Pi.zero_apply, mul_zero]
      exact continuous_const
    · have hpos : ∀ r, shellEnergy ml r ≠ 0 := fun r =>
        (sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero h0))).ne'
      rw [hf]
      exact (continuous_pow 2).mul (Continuous.div (by fun_prop) (by fun_prop) hpos)
  have hbound : ∀ r, 0 ≤ r → |f r| ≤ 2 * c := by
    intro r hr
    have hc0 : 0 ≤ c := by positivity
    have h1 : r ≤ shellEnergy ml r := le_shellEnergy _ _
    have h2 := shellEnergy_nonneg ml r
    have h3 : (shellEnergy ml r + r) / shellEnergy ml r ≤ 2 :=
      div_le_of_le_mul₀ h2 zero_le_two (by linarith)
    have h4 : 0 ≤ (shellEnergy ml r + r) / shellEnergy ml r := div_nonneg (by linarith) h2
    have h5 : f r = c * ((shellEnergy ml r + r) / shellEnergy ml r) := mul_div_assoc _ _ _
    rw [h5, abs_of_nonneg (mul_nonneg hc0 h4), mul_comm 2]
    exact mul_le_mul_of_nonneg_left h3 hc0
  -- the states below the energy `E` form a ball
  have hstates : ∀ᶠ E in 𝓝 M,
      {p : Momentum | particleEnergy ml p + particleEnergy 0 (-p) ≤ E} = closedBall 0 (R E) := by
    filter_upwards [eventually_gt_nhds hM] with E hE
    have hE0 : 0 < E := hml.trans_lt hE
    ext p
    have h2 : particleEnergy 0 (-p) = ‖p‖ := by
      rw [particleEnergy, norm_neg, shellEnergy_zero_left (norm_nonneg _)]
    rw [mem_ofPred_eq, mem_closedBall_zero_iff, h2, hR, particleEnergy, shellEnergy,
      ← le_sub_iff_add_le, le_div_iff₀ (mul_pos two_pos hE0)]
    have hr := norm_nonneg p
    constructor
    · intro h1
      have h3 := (sqrt_le_iff.1 h1).2
      nlinarith
    · intro h1
      refine sqrt_le_iff.2 ⟨?_, by nlinarith⟩
      nlinarith [sq_nonneg ml, sq_nonneg (E - ‖p‖)]
  have hderiv : HasDerivAt R ((M ^ 2 + ml ^ 2) / (2 * M ^ 2)) M := by
    have h1 := ((hasDerivAt_pow 2 M).sub_const (ml ^ 2)).div ((hasDerivAt_id M).const_mul 2)
      (by simpa using hM0.ne')
    refine h1.congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, mul_one]
    rw [show 2 - 1 = 1 from rfl]
    field_simp
    ring
  have hR0 : 0 < R M := by
    refine div_pos (sub_pos.2 ?_) (mul_pos two_pos hM0)
    exact pow_lt_pow_left₀ hM hml two_ne_zero
  have hae : ∀ᵐ p : Momentum,
      pionSquare γ G fV ml u v p (-p) / (4 * particleEnergy ml p * particleEnergy 0 (-p))
        = f ‖p‖ := by
    filter_upwards [Measure.ae_ne volume (0 : Momentum)] with p hp
    exact hdens p hp
  have hzero : pionSquare γ G fV ml u v 0 (-0)
      / (4 * particleEnergy ml 0 * particleEnergy 0 (-0)) = 0 := by
    have : particleEnergy 0 (-0 : Momentum) = 0 := by
      rw [particleEnergy, neg_zero, norm_zero, shellEnergy_zero_left le_rfl]
    rw [this, mul_zero, div_zero]
  have hall : ∀ p : Momentum,
      pionSquare γ G fV ml u v p (-p) / (4 * particleEnergy ml p * particleEnergy 0 (-p))
        = if p = 0 then 0 else f ‖p‖ := by
    intro p
    split_ifs with hp
    · rw [hp, hzero]
    · exact hdens p hp
  have hrule : IsDecayRate₂ M ml 0 (pionSquare γ G fV ml u v)
      ((2 * M)⁻¹ * ((2 * π) ^ 2)⁻¹
        * (4 * π * (R M ^ 2 * f (R M) * ((M ^ 2 + ml ^ 2) / (2 * M ^ 2))))) := by
    refine isGoldenRate_two_body (C := 2 * c) (fun p => ?_) ?_ (fun p => ?_) hfr hderiv hR0
      hstates fun r hr => ?_
    · exact le_add_of_le_of_nonneg (norm_le_particleEnergy _ _) (particleEnergy_nonneg _ _)
    · rw [funext hall]
      refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
      rw [hf]
      exact ((measurable_const.mul (Continuous.measurable (by fun_prop))).div
        (Continuous.measurable (by fun_prop)))
    · rw [hall]
      split_ifs
      · rw [norm_zero]
        positivity
      · exact hbound _ (norm_nonneg _)
    · rw [← setIntegral_closedBall_norm f hr]
      exact integral_congr_ae (ae_restrict_of_ae hae)
  have hval : (2 * M)⁻¹ * ((2 * π) ^ 2)⁻¹
        * (4 * π * (R M ^ 2 * f (R M) * ((M ^ 2 + ml ^ 2) / (2 * M ^ 2))))
      = G ^ 2 * fV ^ 2 * ml ^ 2 * M * (1 - ml ^ 2 / M ^ 2) ^ 2 / (8 * π) := by
    have hsum : 0 < M ^ 2 + ml ^ 2 := by positivity
    have hE : shellEnergy ml (R M) = (M ^ 2 + ml ^ 2) / (2 * M) := by
      have h1 : R M ^ 2 + ml ^ 2 = ((M ^ 2 + ml ^ 2) / (2 * M)) ^ 2 := by
        rw [hR]
        field_simp
        ring
      rw [shellEnergy, h1, sqrt_sq (div_pos hsum (mul_pos two_pos hM0)).le]
    have hfR : f (R M) = c * (2 * M ^ 2) / (M ^ 2 + ml ^ 2) := by
      rw [hf]
      simp only [hE]
      rw [hR]
      simp only
      field_simp
      ring
    rw [hfR, hR, hc]
    simp only
    field_simp
    ring
  rw [hval] at hrule
  exact ⟨fun h1 => h1.hasDerivAt.unique hrule.hasDerivAt, fun h1 => h1 ▸ hrule⟩

/-- **A lepton without mass is not produced**: the rate vanishes. -/
theorem isDecayRate_pion_massless_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (G fV : ℝ) {M Γ : ℝ} (hM : 0 < M) {u v : Momentum → Fin 2 → n → ℂ}
    (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) :
    IsDecayRate₂ M 0 0 (pionSquare γ G fV 0 u v) Γ ↔ Γ = 0 := by
  rw [isDecayRate_pion_iff h hcard G fV le_rfl hM hu hv, zero_pow two_ne_zero, mul_zero,
    zero_mul, zero_mul, zero_div]

/-- **Suppression by helicity**: the ratio of the rates of `π → eν` and `π → μν`. -/
theorem pion_ratio (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) {G fV M me mμ Γe Γμ : ℝ}
    (hG : G ≠ 0) (hfV : fV ≠ 0) (hme : 0 ≤ me) (hmμ : 0 < mμ) (hMe : me < M) (hMμ : mμ < M)
    {ue uμ v : Momentum → Fin 2 → n → ℂ}
    (hue : ∀ p, IsSpinorPair γ me (fourMomentum me p) (ue p))
    (huμ : ∀ p, IsSpinorPair γ mμ (fourMomentum mμ p) (uμ p))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k))
    (he : IsDecayRate₂ M me 0 (pionSquare γ G fV me ue v) Γe)
    (hμ : IsDecayRate₂ M mμ 0 (pionSquare γ G fV mμ uμ v) Γμ) :
    Γe / Γμ = me ^ 2 / mμ ^ 2 * ((M ^ 2 - me ^ 2) / (M ^ 2 - mμ ^ 2)) ^ 2 := by
  rw [isDecayRate_pion_iff h hcard G fV hme hMe hue hv] at he
  rw [isDecayRate_pion_iff h hcard G fV hmμ.le hMμ huμ hv] at hμ
  have hM : M ≠ 0 := (hmμ.trans hMμ).ne'
  have h1 : M ^ 2 - mμ ^ 2 ≠ 0 := (sub_pos.2 (pow_lt_pow_left₀ hMμ hmμ.le two_ne_zero)).ne'
  have hπ := pi_ne_zero
  have hmμ' := hmμ.ne'
  rw [he, hμ]
  field_simp

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
