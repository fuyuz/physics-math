module

public import PhysicsMath.SoftMatter.Electrolytes.GouyChapman

/-!
# The stability of colloids (Derjaguin, Landau, Verwey and Overbeek)

Two charged surfaces in a salt solution repel by the overlap of their double layers, with the
energy `(64nTγ²/κ) e^{-κd}` per area, `γ = tanh(qφ₀/(4T))`, and attract by the van der Waals
forces, `-A/(12πd²)`. At small salt concentration the sum has a barrier with a positive maximum,
which keeps the particles apart; at large concentration it is negative at all distances and they
stick together. At the border the barrier touches zero at `κd = 2`, where
`κ = 1536π εT²γ²/(e²Aq²)`: the critical concentration is proportional to `γ⁴T⁵ε³/(A²q⁶)`, which
for large potentials is the sixth power of the charge of the ions in the rule of Schulze and
Hardy.

## Physical assumptions
- **The repulsion of two weakly overlapping double layers** `(64nTγ²/κ) e^{-κd}` (an input, an
  **approximation** for `κd ≫ 1` of the mean field theory of `Electrolytes/GouyChapman.lean`).
- **The van der Waals attraction** `-A/(12πd²)` of two half spaces (`VanDerWaals.lean`).
- The two energies add, and the surface potential `φ₀` does not depend on the distance.

## Main definitions
- `dlvoEnergy`, `criticalKappa`, `criticalConcentration`

## Main results
- `exists_barrier`: **stability** below the critical concentration
- `dlvoEnergy_neg`: **coagulation** above it
- `dlvoEnergy_critical`: the border
- `tendsto_criticalConcentration`: **the rule of Schulze and Hardy**

## References
- E. J. W. Verwey, *Theory of the Stability of Lyophobic Colloids*, J. Phys. Colloid Chem. **51**,
  631 (1947)
-/

@[expose] public section

open Real Set Filter PhysicsMath.SoftMatter.Electrolytes
open scoped Topology

namespace PhysicsMath.SoftMatter.Colloids

variable {n q T ε γ A d φ0 : ℝ}

/-- The energy per area of two surfaces at the distance `d`: repulsion of the double layers and
van der Waals attraction. -/
noncomputable def dlvoEnergy (n q T ε γ A d : ℝ) : ℝ :=
  64 * n * T * γ ^ 2 / doubleLayerKappa n q T ε * exp (-(doubleLayerKappa n q T ε * d))
    - A / (12 * π * d ^ 2)

/-- The inverse screening length at the border of stability, `1536π εT²γ²/(e²Aq²)`. -/
noncomputable def criticalKappa (q T ε γ A : ℝ) : ℝ :=
  1536 * π * ε * T ^ 2 * γ ^ 2 / (exp 2 * A * q ^ 2)

/-- **The critical concentration**, `(1536π)² ε³T⁵γ⁴/(2e⁴A²q⁶)`. -/
noncomputable def criticalConcentration (q T ε γ A : ℝ) : ℝ :=
  (1536 * π) ^ 2 * ε ^ 3 * T ^ 5 * γ ^ 4 / (2 * exp 4 * A ^ 2 * q ^ 6)

/-- The parameters of a solution and of two surfaces in it. -/
structure IsColloid (q T ε γ A : ℝ) : Prop where
  charge : q ≠ 0
  temperature : 0 < T
  permittivity : 0 < ε
  potential : γ ≠ 0
  hamaker : 0 < A

private theorem kappa_pos (h : IsColloid q T ε γ A) (hn : 0 < n) :
    0 < doubleLayerKappa n q T ε := by
  have := h.permittivity
  have := h.temperature
  have := h.charge
  exact sqrt_pos.2 (by positivity)

private theorem sq_kappa (h : IsColloid q T ε γ A) (hn : 0 < n) :
    doubleLayerKappa n q T ε ^ 2 = 2 * n * q ^ 2 / (ε * T) := by
  have := h.permittivity
  have := h.temperature
  exact sq_sqrt (by positivity)

private theorem criticalKappa_pos (h : IsColloid q T ε γ A) : 0 < criticalKappa q T ε γ A := by
  have := h.permittivity
  have := h.temperature
  have := h.charge
  have := h.potential
  have := h.hamaker
  unfold criticalKappa
  positivity

/-- The concentration is below the critical one exactly if `κ < κ_c`. -/
theorem kappa_lt_criticalKappa_iff (h : IsColloid q T ε γ A) (hn : 0 < n) :
    doubleLayerKappa n q T ε < criticalKappa q T ε γ A ↔ n < criticalConcentration q T ε γ A := by
  have hε := h.permittivity
  have hT := h.temperature
  have hq := h.charge
  have h1 : criticalKappa q T ε γ A ^ 2
      = 2 * criticalConcentration q T ε γ A * q ^ 2 / (ε * T) := by
    have h4 : exp 4 = exp 2 ^ 2 := by
      rw [sq, ← exp_add]
      norm_num
    have := h.hamaker.ne'
    have := (exp_pos 2).ne'
    have := hε.ne'
    have := hT.ne'
    rw [criticalKappa, criticalConcentration, h4]
    field_simp
  rw [← pow_lt_pow_iff_left₀ (kappa_pos h hn).le (criticalKappa_pos h).le two_ne_zero,
    sq_kappa h hn, h1, div_lt_div_iff_of_pos_right (mul_pos hε hT),
    mul_lt_mul_iff_left₀ (sq_pos_of_ne_zero hq), mul_lt_mul_iff_right₀ two_pos]

/-- `d² V(d)` in terms of `y = κd`: `(32εT²γ²/(q²κ)) (y²e^{-y} - 4e^{-2} κ/κ_c)`. -/
private theorem dlvoEnergy_eq (h : IsColloid q T ε γ A) (hn : 0 < n) (hd : d ≠ 0) :
    dlvoEnergy n q T ε γ A d
      = 32 * ε * T ^ 2 * γ ^ 2 / (q ^ 2 * doubleLayerKappa n q T ε) / d ^ 2
        * ((doubleLayerKappa n q T ε * d) ^ 2 * exp (-(doubleLayerKappa n q T ε * d))
          - 4 * exp (-2) * (doubleLayerKappa n q T ε / criticalKappa q T ε γ A)) := by
  have hκ := (kappa_pos h hn).ne'
  have hn' : n = doubleLayerKappa n q T ε ^ 2 * (ε * T) / (2 * q ^ 2) := by
    have := h.charge
    have := h.permittivity.ne'
    have := h.temperature.ne'
    rw [sq_kappa h hn]
    field_simp
  unfold dlvoEnergy
  set κ := doubleLayerKappa n q T ε
  rw [hn', criticalKappa, exp_neg 2]
  have := h.charge
  have := h.permittivity.ne'
  have := h.temperature.ne'
  have := h.potential
  have := h.hamaker.ne'
  have := (exp_pos 2).ne'
  have := pi_ne_zero
  field_simp
  ring

private theorem prefactor_pos (h : IsColloid q T ε γ A) (hn : 0 < n) :
    0 < 32 * ε * T ^ 2 * γ ^ 2 / (q ^ 2 * doubleLayerKappa n q T ε) := by
  have := kappa_pos h hn
  have := h.permittivity
  have := h.temperature
  have := h.charge
  have := h.potential
  positivity

/-- `y² e^{-y} ≤ 4 e^{-2}`, with equality only at `y = 2`. -/
private theorem sq_mul_exp_neg_le {y : ℝ} (hy : 0 ≤ y) : y ^ 2 * exp (-y) ≤ 4 * exp (-2) := by
  have h1 : y / 2 ≤ exp (y / 2 - 1) := by
    have := add_one_le_exp (y / 2 - 1)
    linarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : exp (y / 2 - 1) ^ 2 = exp (-2) * exp y := by
    rw [sq, ← exp_add, ← exp_add]
    ring_nf
  rw [h3] at h2
  have h4 := mul_le_mul_of_nonneg_right h2 (exp_pos (-y)).le
  have h5 : exp (-2) * exp y * exp (-y) = exp (-2) := by
    rw [mul_assoc, ← exp_add y, add_neg_cancel, exp_zero, mul_one]
  rw [h5] at h4
  linear_combination 4 * h4

/-- **Coagulation**: above the critical concentration the surfaces attract at all distances,
`V(d) < 0`. -/
theorem dlvoEnergy_neg (h : IsColloid q T ε γ A) (hn : 0 < n)
    (hc : criticalKappa q T ε γ A < doubleLayerKappa n q T ε) (hd : 0 < d) :
    dlvoEnergy n q T ε γ A d < 0 := by
  have hκ := kappa_pos h hn
  rw [dlvoEnergy_eq h hn hd.ne']
  refine mul_neg_of_pos_of_neg (div_pos (prefactor_pos h hn) (pow_pos hd 2)) (sub_neg.2 ?_)
  refine (sq_mul_exp_neg_le (mul_pos hκ hd).le).trans_lt
    (lt_mul_of_one_lt_right (by positivity) ?_)
  exact (one_lt_div (criticalKappa_pos h)).2 hc

/-- **The border**: at the critical `κ` the energy is nowhere positive and touches zero, with
zero slope, at `κd = 2`. -/
theorem dlvoEnergy_critical (h : IsColloid q T ε γ A) (hn : 0 < n)
    (hc : doubleLayerKappa n q T ε = criticalKappa q T ε γ A) :
    (∀ d, 0 < d → dlvoEnergy n q T ε γ A d ≤ 0)
      ∧ dlvoEnergy n q T ε γ A (2 / doubleLayerKappa n q T ε) = 0
      ∧ HasDerivAt (dlvoEnergy n q T ε γ A) 0 (2 / doubleLayerKappa n q T ε) := by
  have hκ := kappa_pos h hn
  have h1 : doubleLayerKappa n q T ε / criticalKappa q T ε γ A = 1 := by
    rw [← hc, div_self hκ.ne']
  have hle : ∀ d, 0 < d → dlvoEnergy n q T ε γ A d ≤ 0 := fun d hd => by
    rw [dlvoEnergy_eq h hn hd.ne', h1, mul_one]
    exact mul_nonpos_of_nonneg_of_nonpos (div_pos (prefactor_pos h hn) (pow_pos hd 2)).le
      (sub_nonpos.2 (sq_mul_exp_neg_le (mul_pos hκ hd).le))
  have h2 : (0 : ℝ) < 2 / doubleLayerKappa n q T ε := div_pos two_pos hκ
  have h0 : dlvoEnergy n q T ε γ A (2 / doubleLayerKappa n q T ε) = 0 := by
    rw [dlvoEnergy_eq h hn h2.ne', h1, mul_one, mul_div_cancel₀ _ hκ.ne']
    ring
  refine ⟨hle, h0, ?_⟩
  have hmax : IsLocalMax (dlvoEnergy n q T ε γ A) (2 / doubleLayerKappa n q T ε) := by
    filter_upwards [eventually_gt_nhds h2] with d hd
    rw [h0]
    exact hle d hd
  have hdiff : DifferentiableAt ℝ (dlvoEnergy n q T ε γ A) (2 / doubleLayerKappa n q T ε) := by
    unfold dlvoEnergy
    have : (12 * π * (2 / doubleLayerKappa n q T ε) ^ 2) ≠ 0 := by positivity
    fun_prop (disch := assumption)
  exact hmax.deriv_eq_zero ▸ hdiff.hasDerivAt

/-- **Stability**: below the critical concentration the energy has a positive maximum, a barrier
against coagulation. -/
theorem exists_barrier (h : IsColloid q T ε γ A) (hn : 0 < n)
    (hc : doubleLayerKappa n q T ε < criticalKappa q T ε γ A) :
    ∃ d0, 0 < d0 ∧ 0 < dlvoEnergy n q T ε γ A d0
      ∧ ∀ d, 0 < d → dlvoEnergy n q T ε γ A d ≤ dlvoEnergy n q T ε γ A d0 := by
  have hκ := kappa_pos h hn
  set κ := doubleLayerKappa n q T ε with hκdef
  set B := 64 * n * T * γ ^ 2 / κ with hB
  have hB0 : 0 < B := by
    have := h.temperature
    have := h.potential
    positivity
  have hA := h.hamaker
  have h2 : (0 : ℝ) < 2 / κ := div_pos two_pos hκ
  have hV2 : 0 < dlvoEnergy n q T ε γ A (2 / κ) := by
    rw [dlvoEnergy_eq h hn h2.ne', ← hκdef, mul_div_cancel₀ _ hκ.ne']
    refine mul_pos (div_pos (prefactor_pos h hn) (pow_pos h2 2)) (sub_pos.2 ?_)
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (criticalKappa_pos h)).2 hc)
  have hcont : ContinuousOn (dlvoEnergy n q T ε γ A) (Ioi 0) := by
    unfold dlvoEnergy
    refine (Continuous.continuousOn (by fun_prop)).sub
      (continuousOn_const.div (by fun_prop) fun d (hd : 0 < d) => by positivity)
  -- negative near contact
  obtain ⟨a, ha0, ha2, hVa⟩ : ∃ a, 0 < a ∧ a ≤ 2 / κ ∧ ∀ d, 0 < d → d ≤ a →
      dlvoEnergy n q T ε γ A d < 0 := by
    set a := min (2 / κ) (√(A / (12 * π * (2 * B)))) with ha
    have hs : 0 < √(A / (12 * π * (2 * B))) := sqrt_pos.2 (by positivity)
    refine ⟨a, lt_min h2 hs, min_le_left _ _, fun d hd hda => ?_⟩
    have h3 : d ^ 2 ≤ A / (12 * π * (2 * B)) := by
      have := pow_le_pow_left₀ hd.le (hda.trans (min_le_right _ _)) 2
      rwa [sq_sqrt (by positivity)] at this
    have h4 : 2 * B ≤ A / (12 * π * d ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at h3
      linear_combination h3
    have h5 : B * exp (-(κ * d)) ≤ B :=
      mul_le_of_le_one_right hB0.le (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hκ hd).le))
    rw [dlvoEnergy, ← hκdef, ← hB]
    linarith
  -- small far away
  obtain ⟨b, hb2, hVb⟩ : ∃ b, 2 / κ ≤ b ∧ ∀ d, b ≤ d →
      dlvoEnergy n q T ε γ A d < dlvoEnergy n q T ε γ A (2 / κ) := by
    have h3 : Tendsto (fun d => B * exp (-(κ * d))) atTop (𝓝 0) := by
      have := (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hκ)).const_mul B
      rwa [mul_zero] at this
    obtain ⟨b, hb⟩ := (h3.eventually_lt_const hV2).exists_forall_of_atTop
    refine ⟨max b (2 / κ), le_max_right _ _, fun d hd => ?_⟩
    have h4 := hb d ((le_max_left _ _).trans hd)
    have h5 : 0 ≤ A / (12 * π * d ^ 2) := by positivity
    have h6 : dlvoEnergy n q T ε γ A d ≤ B * exp (-(κ * d)) := by
      rw [dlvoEnergy, ← hκdef, ← hB]
      linarith
    exact h6.trans_lt h4
  have h2mem : 2 / κ ∈ Icc a b := ⟨ha2, hb2⟩
  obtain ⟨d0, hd0, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨_, h2mem⟩
    (hcont.mono fun d (hd : d ∈ Icc a b) => ha0.trans_le hd.1)
  have h0 : 0 < dlvoEnergy n q T ε γ A d0 := hV2.trans_le (hmax h2mem)
  refine ⟨d0, ha0.trans_le hd0.1, h0, fun d hd => ?_⟩
  rcases le_or_gt d a with h1 | h1
  · exact ((hVa d hd h1).trans h0).le
  rcases le_or_gt b d with h3 | h3
  · exact ((hVb d h3).trans_le (hmax h2mem)).le
  · exact hmax ⟨h1.le, h3.le⟩

/-- **The rule of Schulze and Hardy**: for high surface potentials, `γ → 1`, the critical
concentration tends to `(1536π)² ε³T⁵/(2e⁴A²q⁶)`, proportional to the inverse sixth power of the
charge of the ions. -/
theorem tendsto_criticalConcentration (hq : q ≠ 0) (hT : T ≠ 0) (ε A : ℝ) :
    Tendsto (fun φ0 => criticalConcentration q T ε (tanh (q * φ0 / (4 * T))) A) atTop
      (𝓝 ((1536 * π) ^ 2 * ε ^ 3 * T ^ 5 / (2 * exp 4 * A ^ 2 * q ^ 6))) := by
  have h1 : Tendsto (fun x => tanh x) atTop (𝓝 1) := by
    have h2 : Tendsto (fun x : ℝ => exp (-(2 * x))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
    have h3 := (h2.const_sub 1).div (h2.const_add 1) (by norm_num)
    rw [sub_zero, add_zero, div_one] at h3
    refine h3.congr fun x => ?_
    have h4 : exp (-(2 * x)) = exp (-x) / exp x := by
      rw [← exp_sub]
      ring_nf
    have := (exp_pos x).ne'
    have := (add_pos (exp_pos x) (exp_pos (-x))).ne'
    simp only [Pi.div_apply]
    rw [tanh_eq, h4]
    field_simp
  have h5 : Tendsto (fun φ0 => tanh (q * φ0 / (4 * T)) ^ 4) atTop (𝓝 1) := by
    have h7 : ∀ c : ℝ, 0 < c → Tendsto (fun φ0 => tanh (c * φ0) ^ 4) atTop (𝓝 1) :=
      fun c hc => by simpa using (h1.comp (tendsto_id.const_mul_atTop hc)).pow 4
    rcases (div_ne_zero hq (mul_ne_zero four_ne_zero hT)).lt_or_gt with h | h
    · refine (h7 _ (neg_pos.2 h)).congr fun φ0 => ?_
      rw [neg_mul, tanh_neg, Even.neg_pow (by decide)]
      ring_nf
    · refine (h7 _ h).congr fun φ0 => ?_
      ring_nf
  have h6 := (h5.const_mul ((1536 * π) ^ 2 * ε ^ 3 * T ^ 5)).div_const
    (2 * exp 4 * A ^ 2 * q ^ 6)
  rw [mul_one] at h6
  exact h6

end PhysicsMath.SoftMatter.Colloids
