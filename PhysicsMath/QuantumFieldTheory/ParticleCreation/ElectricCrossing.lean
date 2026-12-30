module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.QuantumFieldTheory.ParticleCreation.FermionMode
public import PhysicsMath.QuantumMechanics.LandauZener.Sweep

/-!
# The crossing of the two energy levels of a fermion in a constant field

For a fixed momentum a charge in a constant electric field obeys `i χ' = ((k + F t) P + K) χ`,
`F = e E`, where `P² = 1` and `K² = M²` anticommute. This decomposes into crossings of the kind of
Landau and Zener, `(k + F t) σ_z + M σ_x`. A state that starts with negative energy is found with
positive energy in the end with the probability `e^(-π M²/F)`.

## Physical assumptions
The one-particle equation in a given external field, which the particles do not change (an
input), and the Born rule. Units `ħ = c = 1`.

## Main definitions
- `fieldEnergy F k M t`: `√((k + F t)² + M²)`
- `positiveEnergyPart`: the projection onto the positive energies at the time `t`
- `pairProbability F M`: `e^(-π M²/F)`

## Main results
- `tendsto_norm_positiveEnergyPart`: **the probability of a pair in one mode**
- `exists_fieldMode_start_negative`: such solutions exist

## Not covered
Fields that depend on time, the number of pairs at finite times, and the second quantized
field of all modes together (the product over the modes is taken in `PairRate.lean`).

## References
- F. Sauter, *Über das Verhalten eines Elektrons im homogenen elektrischen Feld nach der
  relativistischen Theorie Diracs*, Z. Phys. 69, 742 (1931)
- J. Schwinger, *On Gauge Invariance and Vacuum Polarization*, Phys. Rev. 82, 664 (1951)
-/

@[expose] public section

open Complex Filter PhysicsMath.QuantumMechanics.LandauZener
open scoped InnerProductSpace ComplexConjugate Topology

namespace PhysicsMath.QuantumFieldTheory.ParticleCreation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The energy `√((k + F t)² + M²)` of a mode at the time `t`. -/
noncomputable def fieldEnergy (F k M t : ℝ) : ℝ := √((k + F * t) ^ 2 + M ^ 2)

/-- The **probability of a pair** `e^(-π M²/F)` in a mode with the transverse mass `M` in the
force `F = e E`. -/
noncomputable def pairProbability (F M : ℝ) : ℝ := Real.exp (-(Real.pi * M ^ 2 / F))

/-- The Hamiltonian `(k + F t) P + K` of one mode. -/
noncomputable def crossingHamiltonian (P K : E →L[ℂ] E) (F k t : ℝ) : E →L[ℂ] E :=
  ((k + F * t : ℝ) : ℂ) • P + K

/-- The part `(χ + H χ/ε)/2` of `χ` with positive energy at the time `t`. -/
noncomputable def positiveEnergyPart (P K : E →L[ℂ] E) (F k M t : ℝ) (χ : E) : E :=
  (1 / 2 : ℂ) • (χ + ((fieldEnergy F k M t : ℝ) : ℂ)⁻¹ • crossingHamiltonian P K F k t χ)

variable {P K : E →L[ℂ] E} {F k M : ℝ}

/-- One component of a two-level system with vector amplitudes: a sweep that starts in the first
state. -/
private theorem tendsto_norm_sq_of_sweep {c₁ c₂ : ℝ → ℂ} (hF : 0 < F)
    (h : IsLinearSweep 1 (2 * F) M 0 c₁ c₂) (h0 : Tendsto c₂ atBot (𝓝 0)) :
    Tendsto (fun s => ‖c₁ s‖ ^ 2) atTop
      (𝓝 (pairProbability F M * (‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2))) := by
  set r := ‖c₁ 0‖ ^ 2 + ‖c₂ 0‖ ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  rcases hr0.eq_or_lt with hz | hpos
  · have hc : ∀ s, c₁ s = 0 := fun s => by
      have h1 := h.norm_eq s 0
      rw [← hr, ← hz] at h1
      have h2 : ‖c₁ s‖ ^ 2 = 0 :=
        le_antisymm (by linarith [sq_nonneg ‖c₂ s‖]) (sq_nonneg _)
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 h2)
    rw [← hz, mul_zero]
    simp [hc]
  · set a : ℂ := (((√r)⁻¹ : ℝ) : ℂ) with ha
    have hna : ‖a‖ ^ 2 = r⁻¹ := by
      rw [ha, norm_real, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt hr0]
    have h' : IsLinearSweep 1 (2 * F) M 0 (fun s => a * c₁ s) fun s => a * c₂ s :=
      ⟨fun t => ((h.first t).const_mul a).congr_deriv (by ring),
        fun t => ((h.second t).const_mul a).congr_deriv (by ring)⟩
    have hn : ‖a * c₁ 0‖ ^ 2 + ‖a * c₂ 0‖ ^ 2 = 1 := by
      rw [norm_mul, norm_mul, mul_pow, mul_pow, hna, ← mul_add, ← hr, inv_mul_cancel₀ hpos.ne']
    have hs := (h'.tendsto_of_start_first one_pos (by positivity) continuous_const
      (by simpa using h0.const_mul a) hn).1
    have hP : sweepProbability 1 (2 * F) M = pairProbability F M := by
      rw [sweepProbability, pairProbability, norm_real, Real.norm_eq_abs, sq_abs,
        abs_of_pos (mul_pos two_pos hF)]
      congr 1
      field_simp
    rw [hP] at hs
    refine (hs.mul_const r).congr fun s => ?_
    rw [norm_mul, mul_pow, hna, mul_right_comm, inv_mul_cancel₀ hpos.ne', one_mul]

/-- **The two-level crossing with vector amplitudes**: `u' = -i (p u + M w)`,
`w' = -i (M u - p w)`, `p = k + F t`, and `w → 0` for `t → -∞`. -/
private theorem tendsto_norm_sq_of_crossing [FiniteDimensional ℂ E] {u w : ℝ → E} (hF : 0 < F)
    (hu : ∀ t, HasDerivAt u (-I • (((k + F * t : ℝ) : ℂ) • u t + (M : ℂ) • w t)) t)
    (hw : ∀ t, HasDerivAt w (-I • ((M : ℂ) • u t - ((k + F * t : ℝ) : ℂ) • w t)) t)
    (h0 : Tendsto w atBot (𝓝 0)) {N : ℝ} (hN : ∀ t, ‖u t‖ ^ 2 + ‖w t‖ ^ 2 = N) :
    Tendsto (fun t => ‖u t‖ ^ 2) atTop (𝓝 (pairProbability F M * N)) := by
  set b := stdOrthonormalBasis ℂ E with hb
  set t₀ := k / F with ht₀
  have hshift : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s - t₀) 1 s := fun s =>
    (hasDerivAt_id s).sub_const t₀
  have hp : ∀ s, k + F * (s - t₀) = F * s := fun s => by
    rw [ht₀]
    field_simp
    ring
  set c₁ := fun i s => ⟪b i, u (s - t₀)⟫_ℂ with hc₁
  set c₂ := fun i s => ⟪b i, w (s - t₀)⟫_ℂ with hc₂
  have hsweep : ∀ i, IsLinearSweep 1 (2 * F) M 0 (c₁ i) (c₂ i) := by
    intro i
    have hd : ∀ (f : ℝ → E) (f' : E) (s : ℝ), HasDerivAt f f' (s - t₀) →
        HasDerivAt (fun s => ⟪b i, f (s - t₀)⟫_ℂ) ⟪b i, f'⟫_ℂ s := fun f f' s hf => by
      have h := hf.scomp s (hshift s)
      rw [one_smul] at h
      exact (innerSL ℂ (b i) |>.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h
    refine ⟨fun s => (hd u _ s (hu _)).congr_deriv ?_, fun s => (hd w _ s (hw _)).congr_deriv ?_⟩
    · simp only [hp, inner_smul_right, inner_add_right, hc₁, hc₂, Pi.zero_apply]
      push_cast
      ring
    · simp only [hp, inner_smul_right, inner_sub_right, hc₁, hc₂, Pi.zero_apply, conj_ofReal]
      push_cast
      ring
  have hshiftbot : Tendsto (fun s : ℝ => s - t₀) atBot atBot :=
    tendsto_atBot_add_const_right _ (-t₀) tendsto_id
  have hlim : ∀ i, Tendsto (c₂ i) atBot (𝓝 0) := fun i => by
    have h := (tendsto_const_nhds (x := b i)).inner (𝕜 := ℂ) (h0.comp hshiftbot)
    simpa [hc₂, Function.comp_def] using h
  have hsum : ∀ v : E, ∑ i, ‖⟪b i, v⟫_ℂ‖ ^ 2 = ‖v‖ ^ 2 := fun v => b.sum_sq_norm_inner_right v
  have htot : ∑ i, (‖c₁ i 0‖ ^ 2 + ‖c₂ i 0‖ ^ 2) = N := by
    rw [Finset.sum_add_distrib, hc₁, hc₂]
    simp only [hsum]
    exact hN _
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_norm_sq_of_sweep hF (hsweep i) (hlim i)
  rw [← Finset.mul_sum, htot] at h
  have htop : Tendsto (fun t : ℝ => t + t₀) atTop atTop := tendsto_atTop_add_const_right _ t₀
    tendsto_id
  refine (h.comp htop).congr fun t => ?_
  simp only [Function.comp_apply, hc₁, hsum, add_sub_cancel_right]

private theorem norm_apply_of_mul_self [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    {c : ℝ} (hc : 0 ≤ c) (h : A * A = ((c : ℂ) ^ 2) • 1) (x : E) : ‖A x‖ = c * ‖x‖ := by
  have h1 : ⟪A x, A x⟫_ℂ = ((c : ℂ) ^ 2) * ⟪x, x⟫_ℂ := by
    have hsym : ⟪A x, A x⟫_ℂ = ⟪x, (A * A) x⟫_ℂ := hA.isSymmetric _ _
    rw [hsym, h, _root_.smul_apply, one_apply_eq_self, inner_smul_right]
  simp only [inner_self_eq_norm_sq_to_K] at h1
  refine (pow_left_inj₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) two_ne_zero).1
    (ofReal_injective ?_)
  rw [mul_pow]
  push_cast
  exact h1

/-- Far from the crossing the part with positive energy is the part on which `P` is the sign of the
momentum. -/
private theorem tendsto_positiveEnergyPart_sub {χ : ℝ → E} (hM : 0 ≤ M) (hPn : ∀ x, ‖P x‖ = ‖x‖)
    (hKn : ∀ x, ‖K x‖ = M * ‖x‖) (hnorm : ∀ t, ‖χ t‖ = 1) (σ : ℝ) (l : Filter ℝ) (hσ : |σ| = 1)
    (hl : Tendsto (fun t => σ * (k + F * t)) l atTop) :
    Tendsto (fun t => positiveEnergyPart P K F k M t (χ t)
      - (1 / 2 : ℂ) • (χ t + (σ : ℂ) • P (χ t))) l (𝓝 0) := by
  have hε : ∀ t, k + F * t ≠ 0 → 0 < fieldEnergy F k M t := fun t ht =>
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) (sq_nonneg M))
  have hσ2 : σ * σ = 1 := by
    rw [← abs_mul_abs_self, hσ, one_mul]
  have hpa : Tendsto (fun t => |k + F * t|) l atTop := by
    refine tendsto_atTop_mono (fun t => ?_) hl
    refine (le_abs_self _).trans_eq ?_
    rw [abs_mul, hσ, one_mul]
  have hεtop : Tendsto (fun t => fieldEnergy F k M t) l atTop := by
    refine tendsto_atTop_mono (fun t => ?_) hpa
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg M])
  have hMε : Tendsto (fun t => M / fieldEnergy F k M t) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hεtop
  have hratio : Tendsto (fun t => (k + F * t) / fieldEnergy F k M t - σ) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => M / fieldEnergy F k M t) ?_ hMε
    filter_upwards [hl.eventually_gt_atTop 0] with t ht
    have hp0 : k + F * t ≠ 0 := fun h => by rw [h, mul_zero] at ht; exact ht.false
    have he := hε t hp0
    have hsq : fieldEnergy F k M t ^ 2 = (k + F * t) ^ 2 + M ^ 2 := Real.sq_sqrt (by positivity)
    have hle : σ * (k + F * t) ≤ fieldEnergy F k M t := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, pow_two σ, hσ2, one_mul]
      linarith [sq_nonneg M]
    have hge : fieldEnergy F k M t - M ≤ σ * (k + F * t) := by
      have h1 : fieldEnergy F k M t ≤ σ * (k + F * t) + M := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have e : (σ * (k + F * t) + M) ^ 2
            = (k + F * t) ^ 2 + M ^ 2 + 2 * (σ * (k + F * t) * M) := by
          linear_combination (k + F * t) ^ 2 * hσ2
        rw [e]
        have := mul_nonneg ht.le hM
        linarith
      linarith
    have e : (k + F * t) / fieldEnergy F k M t - σ
        = σ * ((σ * (k + F * t) - fieldEnergy F k M t) / fieldEnergy F k M t) := by
      field_simp
      linear_combination (-(k + F * t)) * hσ2
    rw [Real.norm_eq_abs, e, abs_mul, hσ, one_mul, abs_div, abs_of_pos he]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) he.le
  refine squeeze_zero_norm' (a := fun t =>
    |(k + F * t) / fieldEnergy F k M t - σ| + M / fieldEnergy F k M t) ?_
    (by simpa using hratio.abs.add hMε)
  refine Eventually.of_forall fun t => ?_
  have e : positiveEnergyPart P K F k M t (χ t) - (1 / 2 : ℂ) • (χ t + (σ : ℂ) • P (χ t))
      = (1 / 2 : ℂ) • ((((k + F * t) / fieldEnergy F k M t - σ : ℝ) : ℂ) • P (χ t)
        + ((fieldEnergy F k M t : ℝ) : ℂ)⁻¹ • K (χ t)) := by
    simp only [positiveEnergyPart, crossingHamiltonian, _root_.add_apply, _root_.smul_apply]
    push_cast
    module
  have he0 : 0 ≤ fieldEnergy F k M t := Real.sqrt_nonneg _
  rw [e, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul, norm_smul, hPn, hKn, hnorm, norm_real, norm_inv, norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg he0, mul_one, mul_one, inv_mul_eq_div]

private theorem tendsto_momentum (k : ℝ) {F : ℝ} (hF : 0 < F) :
    Tendsto (fun t => (-1 : ℝ) * (k + F * t)) atBot atTop ∧
      Tendsto (fun t => (1 : ℝ) * (k + F * t)) atTop atTop := by
  constructor
  · have h : Tendsto (fun t => k + F * t) atBot atBot :=
      tendsto_atBot_add_const_left _ k (tendsto_id.const_mul_atBot hF)
    exact (tendsto_neg_atBot_atTop.comp h).congr fun t => (neg_one_mul _).symm
  · have h : Tendsto (fun t => k + F * t) atTop atTop :=
      tendsto_atTop_add_const_left _ k (tendsto_id.const_mul_atTop hF)
    exact h.congr fun t => (one_mul _).symm

variable [CompleteSpace E] [FiniteDimensional ℂ E]

/-- **The probability of a pair in one mode**: a normalized solution of
`i χ' = ((k + F t) P + K) χ` that has no part with positive energy for `t → -∞` has, for
`t → +∞`, the probability `e^(-π M²/F)` to have positive energy. -/
theorem tendsto_norm_positiveEnergyPart (hP : IsSelfAdjoint P) (hP2 : P * P = 1)
    (hK : IsSelfAdjoint K) (hPK : P * K = -(K * P)) (hM : 0 ≤ M) (hK2 : K * K = ((M : ℂ) ^ 2) • 1)
    (hF : 0 < F) {χ : ℝ → E} (hχ : ∀ t, HasDerivAt χ (-I • crossingHamiltonian P K F k t (χ t)) t)
    (h0 : ‖χ 0‖ = 1)
    (hstart : Tendsto (fun t => ‖positiveEnergyPart P K F k M t (χ t)‖) atBot (𝓝 0)) :
    Tendsto (fun t => ‖positiveEnergyPart P K F k M t (χ t)‖ ^ 2) atTop
      (𝓝 (pairProbability F M)) := by
  -- the norm is constant
  have hHs : ∀ t, IsSelfAdjoint (crossingHamiltonian P K F k t) := fun t =>
    (IsSelfAdjoint.smul (conj_ofReal _) hP).add hK
  have hnorm : ∀ t, ‖χ t‖ = 1 := fun t => (norm_eq_of_isSelfAdjoint hHs hχ t 0).trans h0
  have hPn : ∀ x, ‖P x‖ = ‖x‖ := fun x => by
    have := norm_apply_of_mul_self hP zero_le_one (by rw [hP2]; simp) x
    rwa [one_mul] at this
  have hKn : ∀ x, ‖K x‖ = M * ‖x‖ := norm_apply_of_mul_self hK hM hK2
  -- the projections onto the eigenspaces of `P`
  set Pp : E →L[ℂ] E := (1 / 2 : ℂ) • (1 + P) with hPp
  set Pm : E →L[ℂ] E := (1 / 2 : ℂ) • (1 - P) with hPm
  have hPpP : ∀ x, Pp (P x) = Pp x := fun x => by
    have h : P (P x) = x := by
      rw [← mul_apply_eq_comp, hP2, one_apply_eq_self]
    simp only [hPp, _root_.smul_apply, _root_.add_apply, one_apply_eq_self, h]
    rw [add_comm]
  have hpyth : ∀ x, ‖Pp x‖ ^ 2 + ‖Pm x‖ ^ 2 = ‖x‖ ^ 2 := fun x => by
    have h := parallelogram_law_with_norm ℂ x (P x)
    rw [hPn] at h
    simp only [hPp, hPm, _root_.smul_apply, _root_.add_apply, _root_.sub_apply, one_apply_eq_self,
      norm_smul, mul_pow]
    norm_num
    nlinarith
  have hfar := tendsto_positiveEnergyPart_sub (F := F) (k := k) hM hPn hKn hnorm
  obtain ⟨hbot, htop⟩ := tendsto_momentum k hF
  have hm : Tendsto (fun t => Pm (χ t)) atBot (𝓝 0) := by
    have h := (tendsto_zero_iff_norm_tendsto_zero.2 hstart).sub
      (hfar (-1) atBot (by norm_num) hbot)
    rw [sub_zero] at h
    refine h.congr fun t => ?_
    rw [sub_sub_cancel]
    simp only [hPm, _root_.smul_apply, _root_.sub_apply, one_apply_eq_self, ofReal_neg, ofReal_one,
      neg_smul, one_smul, ← sub_eq_add_neg]
  have hfinal : Tendsto (fun t => ‖Pp (χ t)‖ ^ 2) atTop (𝓝 (pairProbability F M)) →
      Tendsto (fun t => ‖positiveEnergyPart P K F k M t (χ t)‖ ^ 2) atTop
        (𝓝 (pairProbability F M)) := by
    intro h
    have h1 := (hfar 1 atTop abs_one htop).norm
    rw [norm_zero] at h1
    have h2 : Tendsto (fun t => ‖positiveEnergyPart P K F k M t (χ t)‖ - ‖Pp (χ t)‖) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm (fun t => ?_) h1
      have e : Pp (χ t) = (1 / 2 : ℂ) • (χ t + ((1 : ℝ) : ℂ) • P (χ t)) := by
        simp only [hPp, _root_.smul_apply, _root_.add_apply, one_apply_eq_self, ofReal_one,
          one_smul]
      rw [e, Real.norm_eq_abs]
      exact abs_norm_sub_norm_le _ _
    have h3 : Tendsto (fun t => ‖Pp (χ t)‖) atTop (𝓝 √(pairProbability F M)) := by
      have := h.sqrt
      simpa only [Real.sqrt_sq (norm_nonneg _)] using this
    have h4 := (h2.add h3).pow 2
    rw [zero_add, Real.sq_sqrt (show 0 ≤ pairProbability F M from (Real.exp_pos _).le)] at h4
    exact h4.congr fun t => by rw [sub_add_cancel]
  refine hfinal ?_
  have hd : ∀ (A : E →L[ℂ] E) (t : ℝ), HasDerivAt (fun t => A (χ t))
      (-I • (((k + F * t : ℝ) : ℂ) • A (P (χ t)) + A (K (χ t)))) t := fun A t => by
    have h := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hχ t)
    refine h.congr_deriv ?_
    simp only [ContinuousLinearMap.coe_restrictScalars', crossingHamiltonian, _root_.add_apply,
      _root_.smul_apply, map_smul, map_add]
  rcases hM.eq_or_lt with hM0 | hMpos
  · -- without transverse mass nothing crosses
    have hK0 : ∀ x, K x = 0 := fun x => norm_eq_zero.1 (by rw [hKn, ← hM0, zero_mul])
    have hu : ∀ t, ‖Pp (χ t)‖ = 1 := by
      have hPpd : ∀ t, HasDerivAt (fun t => Pp (χ t))
          (-I • crossingHamiltonian (1 : E →L[ℂ] E) 0 F k t (Pp (χ t))) t := fun t => by
        refine (hd Pp t).congr_deriv ?_
        rw [hPpP, hK0, map_zero, add_zero]
        simp only [crossingHamiltonian, add_zero, _root_.smul_apply, one_apply_eq_self]
      have hconst : ∀ t, ‖Pp (χ t)‖ = ‖Pp (χ 0)‖ := fun t =>
        norm_eq_of_isSelfAdjoint (H := crossingHamiltonian (1 : E →L[ℂ] E) 0 F k)
          (fun t => by
            rw [crossingHamiltonian, add_zero]
            exact IsSelfAdjoint.smul (conj_ofReal _) (IsSelfAdjoint.one _))
          hPpd t 0
      have hsq : Tendsto (fun t => ‖Pp (χ t)‖ ^ 2) atBot (𝓝 1) := by
        have h := ((hm.norm).pow 2).const_sub 1
        rw [norm_zero, zero_pow two_ne_zero, sub_zero] at h
        refine h.congr fun t => ?_
        rw [sub_eq_iff_eq_add, hpyth, hnorm, one_pow]
      have h1 : ‖Pp (χ 0)‖ ^ 2 = 1 :=
        tendsto_nhds_unique (tendsto_const_nhds.congr fun t => by rw [hconst t]) hsq
      intro t
      rw [hconst]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
    have e : pairProbability F M = 1 := by
      rw [pairProbability, ← hM0, zero_pow two_ne_zero, mul_zero, zero_div, neg_zero,
        Real.exp_zero]
    rw [e]
    exact tendsto_const_nhds.congr fun t => by rw [hu, one_pow]
  -- the two components of the crossing
  set Q : E →L[ℂ] E := (M : ℂ)⁻¹ • K with hQ
  have hMC : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hMpos.ne'
  have hQP : ∀ x, Q (P x) = -P (Q x) := fun x => by
    have h := congrArg (fun A : E →L[ℂ] E => A x) hPK
    simp only [mul_apply_eq_comp, _root_.neg_apply] at h
    rw [hQ, _root_.smul_apply, _root_.smul_apply, map_smul, h, smul_neg, neg_neg]
  have hQK : ∀ x, Q (K x) = (M : ℂ) • x := fun x => by
    have h := congrArg (fun A : E →L[ℂ] E => A x) hK2
    simp only [mul_apply_eq_comp, _root_.smul_apply, one_apply_eq_self] at h
    rw [hQ, _root_.smul_apply, h, smul_smul, sq, ← mul_assoc, inv_mul_cancel₀ hMC, one_mul]
  have hKQ : ∀ x, K x = (M : ℂ) • Q x := fun x => by
    rw [hQ, _root_.smul_apply, smul_inv_smul₀ hMC]
  have hQn : ∀ x, ‖Q x‖ = ‖x‖ := fun x => by
    rw [hQ, _root_.smul_apply, norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hMpos.le,
      hKn, inv_mul_cancel_left₀ hMpos.ne']
  have hwn : ∀ x, ‖Pp (Q x)‖ = ‖Pm x‖ := fun x => by
    have h : Pp (Q x) = Q (Pm x) := by
      simp only [hPp, hPm, _root_.smul_apply, _root_.add_apply, _root_.sub_apply,
        one_apply_eq_self, map_smul, map_sub, hQP, sub_neg_eq_add]
    rw [h, hQn]
  have hres := tendsto_norm_sq_of_crossing (u := fun t => Pp (χ t)) (w := fun t => (Pp * Q) (χ t))
    (k := k) (M := M) (N := 1) hF (fun t => (hd Pp t).congr_deriv ?_)
    (fun t => (hd (Pp * Q) t).congr_deriv ?_) ?_ fun t => ?_
  · rwa [mul_one] at hres
  · rw [mul_apply_eq_comp, hPpP, hKQ, map_smul]
  · simp only [mul_apply_eq_comp, hQP, hQK, map_neg, map_smul, hPpP]
    module
  · refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [mul_apply_eq_comp, hwn]
    simpa using hm.norm
  · rw [mul_apply_eq_comp, hwn, hpyth, hnorm, one_pow]

omit [FiniteDimensional ℂ E] in
/-- **Such solutions exist**, if `P` has an eigenvector with the eigenvalue `1`. -/
theorem exists_fieldMode_start_negative (hP2 : P * P = 1) (hP : IsSelfAdjoint P)
    (hK : IsSelfAdjoint K) (hPK : P * K = -(K * P)) (hM : 0 ≤ M) (hK2 : K * K = ((M : ℂ) ^ 2) • 1)
    (hF : 0 < F) {e : E} (he : ‖e‖ = 1) (hPe : P e = e) :
    ∃ χ : ℝ → E, (∀ t, HasDerivAt χ (-I • crossingHamiltonian P K F k t (χ t)) t) ∧ ‖χ 0‖ = 1 ∧
      Tendsto (fun t => ‖positiveEnergyPart P K F k M t (χ t)‖) atBot (𝓝 0) := by
  have hPn : ∀ x, ‖P x‖ = ‖x‖ := fun x => by
    have := norm_apply_of_mul_self hP zero_le_one (by rw [hP2]; simp) x
    rwa [one_mul] at this
  have hKn : ∀ x, ‖K x‖ = M * ‖x‖ := norm_apply_of_mul_self hK hM hK2
  -- it suffices that the part on which `P = -1` vanishes for early times
  have key : ∀ χ : ℝ → E, (∀ t, ‖χ t‖ = 1) →
      Tendsto (fun t => (1 / 2 : ℂ) • (χ t - P (χ t))) atBot (𝓝 0) →
      Tendsto (fun t => ‖positiveEnergyPart P K F k M t (χ t)‖) atBot (𝓝 0) := by
    intro χ hn h
    have h1 := tendsto_positiveEnergyPart_sub (F := F) (k := k) hM hPn hKn hn (-1) atBot
      (by norm_num) (tendsto_momentum k hF).1
    simp only [ofReal_neg, ofReal_one, neg_smul, one_smul, ← sub_eq_add_neg] at h1
    have h2 := (h1.add h).norm
    rw [add_zero, norm_zero] at h2
    exact h2.congr fun t => by rw [sub_add_cancel]
  rcases hM.eq_or_lt with hM0 | hMpos
  · have hK0 : ∀ x, K x = 0 := fun x => norm_eq_zero.1 (by rw [hKn, ← hM0, zero_mul])
    set θ : ℝ → ℝ := fun t => -(k * t + F * t ^ 2 / 2) with hθ
    have hθd : ∀ t, HasDerivAt θ (-(k + F * t)) t := fun t => by
      refine ((((hasDerivAt_id t).const_mul k).add
        (((hasDerivAt_pow 2 t).const_mul F).div_const 2)).neg).congr_deriv ?_
      push_cast
      ring
    set χ : ℝ → E := fun t => cexp (θ t * I) • e with hχ
    have hn : ∀ t, ‖χ t‖ = 1 := fun t => by
      rw [hχ]
      simp only [norm_smul, norm_exp_ofReal_mul_I, he, mul_one]
    refine ⟨χ, fun t => ?_, hn 0, key χ hn ?_⟩
    · have h := (((hθd t).ofReal_comp.mul_const I).cexp).smul_const e
      refine h.congr_deriv ?_
      simp only [hχ, crossingHamiltonian, _root_.add_apply, _root_.smul_apply, map_smul, hPe, hK0,
        add_zero, smul_smul]
      congr 1
      push_cast
      ring
    · exact tendsto_const_nhds.congr fun t => by
        simp only [hχ, map_smul, hPe, sub_self, smul_zero]
  -- the crossing in the plane of `e` and `f = K e / M`
  have hMC : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hMpos.ne'
  set f : E := (M : ℂ)⁻¹ • K e with hf
  have hKe : K e = (M : ℂ) • f := by rw [hf, smul_inv_smul₀ hMC]
  have hKf : K f = (M : ℂ) • e := by
    have h := congrArg (fun A : E →L[ℂ] E => A e) hK2
    simp only [mul_apply_eq_comp, _root_.smul_apply, one_apply_eq_self] at h
    rw [hf, map_smul, h, smul_smul, sq, ← mul_assoc, inv_mul_cancel₀ hMC, one_mul]
  have hPf : P f = -f := by
    have h := congrArg (fun A : E →L[ℂ] E => A e) hPK
    simp only [mul_apply_eq_comp, _root_.neg_apply, hPe] at h
    rw [hf, map_smul, h, smul_neg]
  have hfn : ‖f‖ = 1 := by
    rw [hf, norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hMpos.le, hKn, he, mul_one,
      inv_mul_cancel₀ hMpos.ne']
  have hef : ⟪e, f⟫_ℂ = 0 := by
    have h1 : ⟪P e, f⟫_ℂ = ⟪e, P f⟫_ℂ := hP.isSymmetric _ _
    rw [hPe, hPf, inner_neg_right] at h1
    exact CharZero.eq_neg_self_iff.1 h1
  obtain ⟨c₁, c₂, hc, h0, hn0⟩ := exists_isLinearSweep_start_first (E₀ := 0) one_pos
    (v := 2 * F) (by positivity) (M : ℂ) continuous_const
  set t₀ := k / F with ht₀
  set χ : ℝ → E := fun t => c₁ (t + t₀) • e + c₂ (t + t₀) • f with hχ
  have hp : ∀ t, F * (t + t₀) = k + F * t := fun t => by
    rw [ht₀]
    field_simp
    ring
  have hn : ∀ t, ‖χ t‖ = 1 := fun t => by
    have horth : ⟪c₁ (t + t₀) • e, c₂ (t + t₀) • f⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, hef, mul_zero, mul_zero]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [norm_smul, norm_smul, he, hfn, mul_one, mul_one] at h
    have h2 := hc.norm_eq (t + t₀) 0
    rw [hn0] at h2
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [sq, hχ]
    exact h.trans (by rw [← h2]; ring)
  refine ⟨χ, fun t => ?_, hn 0, key χ hn ?_⟩
  · have hs : HasDerivAt (fun t => t + t₀) 1 t := (hasDerivAt_id t).add_const t₀
    have h1 := ((hc.first (t + t₀)).scomp t hs).smul_const e
    have h2 := ((hc.second (t + t₀)).scomp t hs).smul_const f
    refine (h1.add h2).congr_deriv ?_
    have hpC : (F : ℂ) * (t + t₀ : ℝ) = (k + F * t : ℝ) := by exact_mod_cast hp t
    have e1 : ((0 : ℝ → ℝ) (t + t₀) : ℂ) + (2 * F : ℝ) * (t + t₀ : ℝ) / 2
        = (k + F * t : ℝ) := by
      rw [Pi.zero_apply, ofReal_zero, zero_add, ← hpC]
      push_cast
      ring
    have e2 : ((0 : ℝ → ℝ) (t + t₀) : ℂ) - (2 * F : ℝ) * (t + t₀ : ℝ) / 2
        = -(k + F * t : ℝ) := by
      rw [Pi.zero_apply, ofReal_zero, zero_sub, ← hpC]
      push_cast
      ring
    simp only [one_smul, e1, e2, hχ, crossingHamiltonian, _root_.add_apply, _root_.smul_apply,
      map_add, map_smul, hPe, hPf, hKe, hKf, conj_ofReal, ofReal_one, div_one]
    module
  · have hsh : Tendsto (fun t => t + t₀) atBot atBot := tendsto_atBot_add_const_right _ t₀
      tendsto_id
    have h := (h0.comp hsh).smul_const f
    rw [zero_smul] at h
    refine h.congr fun t => ?_
    simp only [Function.comp_apply, hχ, map_add, map_smul, hPe, hPf]
    module

end PhysicsMath.QuantumFieldTheory.ParticleCreation
