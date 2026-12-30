module

public import PhysicsMath.AtomicPhysics.Molecules.TwoCentreOrbitals
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The chemical bond: the molecule ion `H₂⁺`

One electron in the field of two protons fixed at the distance `R`, in atomic units. The states
`ψ_a ± ψ_b` built from the ground states at the two protons have the energies
`E_± = -1/2 + 1/R - (J ± K)/(1 ± S)`. The symmetric one lies below the energy `-1/2` of a hydrogen
atom and a distant proton for suitable `R`: **the molecule is bound**. The antisymmetric one lies
above `-1/2` at every distance.

## Physical assumptions
The inputs describe the system; no postulate is added: one electron, two protons at rest at the
points `a`, `b` (Born and Oppenheimer), Coulomb forces. The energy is taken in the form
`∫ |∇ψ|²/2 - (1/r_a + 1/r_b) ψ² + ψ²/R` for real `ψ`, as for two electrons in
`QuantumMechanics/ManyElectrons/TwoElectronAtom.lean`; `1/R` is the repulsion of the protons.

The statements are about trial states. By the variational principle the energy of a trial state
divided by its norm is an upper bound for the ground state energy at this `R`; the principle is not
proved here for this form. So `E_+ < -1/2` shows binding only with this principle, and
`E_- > -1/2` is a statement about one trial state, not about the first excited state.

## Main results
- `ionEnergy_bondState`: **the energy of `ψ_a ± ψ_b` divided by its norm is `E_±`**
- `ionLevel_bonding_lt`: **`E_+ < -0.56` at `R = 5/2`**
- `lt_ionLevel_antibonding`: `E_- > -1/2` for all `R > 0`
- `tendsto_ionLevel_bonding`, `tendsto_ionLevel_bonding_zero`: `E_+ → -1/2` as `R → ∞`, `+∞` as
  `R → 0`

## Not covered
The exact solution in elliptic coordinates, the minimum of `E_+(R)` over `R`, the motion of the
protons, the neutral molecule `H₂`.

## References
- M. Born, R. Oppenheimer, *Zur Quantentheorie der Molekeln*, Ann. Phys. **389**, 457 (1927)
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §81
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace

namespace PhysicsMath.AtomicPhysics.Molecules

open Mathematics

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- The energy `-1/2 + 1/R - (J + σK)/(1 + σS)` of `ψ_a + σψ_b`, `σ = ±1`. -/
noncomputable def ionLevel (R σ : ℝ) : ℝ :=
  -(1 / 2) + 1 / R - (coulombIntegral R + σ * exchangeIntegral R) / (1 + σ * overlap R)

/-- The state `ψ_a + σ ψ_b` of the ground states at the two protons. -/
noncomputable def bondState (a b : E₃) (σ : ℝ) (x : E₃) : ℝ :=
  atomState (x - a) + σ * atomState (x - b)

/-- The density of the **energy** of the electron at two fixed protons, atomic units, with the
repulsion of the protons. -/
noncomputable def ionEnergyDensity (a b : E₃) (ψ : E₃ → ℝ) (x : E₃) : ℝ :=
  ‖fderiv ℝ ψ x‖ ^ 2 / 2 - (1 / ‖x - a‖ + 1 / ‖x - b‖) * ψ x ^ 2 + ψ x ^ 2 / ‖b - a‖

/-! ### The energy of the two states -/

variable {a b : E₃}

private theorem hasFDerivAt_atomState_sub {x c : E₃} (hx : x ≠ c) :
    HasFDerivAt (fun y => atomState (y - c))
      (innerSL ℝ (-(atomState (x - c) * ‖x - c‖⁻¹) • (x - c))) x := by
  have hr : ‖x - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  have n := (((hasFDerivAt_id x).sub_const c).norm_sq).sqrt (pow_ne_zero 2 hr)
  simp only [id_eq] at n
  have e : (fun y : E₃ => √(‖y - c‖ ^ 2)) = fun y => ‖y - c‖ :=
    funext fun y => sqrt_sq (norm_nonneg _)
  rw [e, sqrt_sq (norm_nonneg _)] at n
  have h := (n.neg.exp).const_mul (√π)⁻¹
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => rfl)).congr_fderiv ?_
  ext v
  simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Pi.neg_apply, innerSL_apply_apply, inner_smul_left,
    conj_trivial, atomState]
  field_simp

private theorem density_bondState {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ionEnergyDensity a b (bondState a b σ) =ᵐ[volume] fun x =>
      (atomState (x - a) ^ 2 + atomState (x - b) ^ 2) / 2
        + σ * (atomState (x - a) * atomState (x - b)
          * ((‖x - a‖ ^ 2 + ‖x - b‖ ^ 2 - ‖b - a‖ ^ 2) / (2 * ‖x - a‖ * ‖x - b‖)))
        - (atomState (x - a) ^ 2 / ‖x - a‖ + atomState (x - b) ^ 2 / ‖x - b‖)
        - (atomState (x - a) ^ 2 / ‖x - b‖ + atomState (x - b) ^ 2 / ‖x - a‖)
        - 2 * σ * (atomState (x - a) * atomState (x - b) / ‖x - a‖
          + atomState (x - b) * atomState (x - a) / ‖x - b‖)
        + (atomState (x - a) ^ 2 + atomState (x - b) ^ 2
          + 2 * σ * (atomState (x - a) * atomState (x - b))) / ‖b - a‖ := by
  have ea : ∀ᵐ x : E₃, x ≠ a := volume.ae_ne a
  have eb : ∀ᵐ x : E₃, x ≠ b := volume.ae_ne b
  filter_upwards [ea, eb] with x h1 h2
  have hr := norm_ne_zero_iff.2 (sub_ne_zero.2 h1)
  have hs := norm_ne_zero_iff.2 (sub_ne_zero.2 h2)
  have hd : fderiv ℝ (bondState a b σ) x
      = innerSL ℝ (-(atomState (x - a) * ‖x - a‖⁻¹) • (x - a)
        + σ • (-(atomState (x - b) * ‖x - b‖⁻¹) • (x - b))) := by
    refine (((hasFDerivAt_atomState_sub h1).add
      ((hasFDerivAt_atomState_sub h2).const_mul σ)).fderiv).trans ?_
    simp only [map_add, map_smul]
  have hcos : ⟪x - a, x - b⟫_ℝ = (‖x - a‖ ^ 2 + ‖x - b‖ ^ 2 - ‖b - a‖ ^ 2) / 2 := by
    have h := norm_sub_sq_real (x - a) (x - b)
    rw [show x - a - (x - b) = b - a by abel] at h
    linear_combination h / 2
  have hn : ‖fderiv ℝ (bondState a b σ) x‖ ^ 2
      = atomState (x - a) ^ 2 + atomState (x - b) ^ 2
        + 2 * σ * (atomState (x - a) * atomState (x - b)
          * ((‖x - a‖ ^ 2 + ‖x - b‖ ^ 2 - ‖b - a‖ ^ 2) / (2 * ‖x - a‖ * ‖x - b‖))) := by
    rw [hd, innerSL_apply_norm, norm_add_sq_real, norm_smul, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hcos]
    simp only [mul_pow, norm_eq_abs, sq_abs, neg_sq, hσ]
    field_simp
    ring
  rw [ionEnergyDensity, hn, bondState]
  have hσ' : (atomState (x - a) + σ * atomState (x - b)) ^ 2
      = atomState (x - a) ^ 2 + atomState (x - b) ^ 2
        + 2 * σ * (atomState (x - a) * atomState (x - b)) := by
    linear_combination atomState (x - b) ^ 2 * hσ
  rw [hσ']
  ring

/-- **The norm of `ψ_a ± ψ_b`** is `2(1 ± S)`. -/
theorem integral_sq_bondState {σ : ℝ} (hσ : σ ^ 2 = 1) (hab : a ≠ b) :
    ∫ x, bondState a b σ x ^ 2 = 2 * (1 + σ * overlap ‖b - a‖) := by
  obtain ⟨ia, va⟩ := integral_sq_orbital a
  obtain ⟨ib, vb⟩ := integral_sq_orbital b
  obtain ⟨hS, vS⟩ := integral_orbital_mul_orbital hab
  have e : ∀ x : E₃, bondState a b σ x ^ 2
      = atomState (x - a) ^ 2 + atomState (x - b) ^ 2
        + 2 * σ * (atomState (x - a) * atomState (x - b)) := fun x => by
    rw [bondState]
    linear_combination atomState (x - b) ^ 2 * hσ
  have iab : Integrable fun x => atomState (x - a) ^ 2 + atomState (x - b) ^ 2 := ia.add ib
  simp only [e]
  rw [integral_add iab (hS.const_mul _), integral_add ia ib, integral_const_mul, va, vb, vS]
  ring

theorem overlap_lt_one {R : ℝ} (hR : 0 < R) : overlap R < 1 := by
  have h := quadratic_le_exp_of_nonneg hR.le
  rw [overlap, exp_neg, inv_mul_lt_iff₀ (exp_pos _), mul_one]
  have := pow_pos hR 2
  linarith

/-- The norm `2(1 ± S)` of `ψ_a ± ψ_b` does not vanish for two different points. -/
theorem one_add_mul_overlap_ne_zero {σ R : ℝ} (hσ : σ ^ 2 = 1) (hR : 0 < R) :
    1 + σ * overlap R ≠ 0 := by
  have h1 := overlap_lt_one hR
  have h0 : 0 ≤ overlap R := by rw [overlap]; positivity
  rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> intro h <;> linarith

/-- **The energy of the states `ψ_a ± ψ_b`**: the density is integrable, and the energy divided by
the norm is `E_± = -1/2 + 1/R - (J ± K)/(1 ± S)`. -/
theorem ionEnergy_bondState {σ : ℝ} (hσ : σ ^ 2 = 1) (hab : a ≠ b) :
    Integrable (ionEnergyDensity a b (bondState a b σ)) ∧
      (∫ x, ionEnergyDensity a b (bondState a b σ) x) / (∫ x, bondState a b σ x ^ 2)
        = ionLevel ‖b - a‖ σ := by
  have hR : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  have hS := one_add_mul_overlap_ne_zero hσ hR
  obtain ⟨ia, va⟩ := integral_sq_orbital a
  obtain ⟨ib, vb⟩ := integral_sq_orbital b
  obtain ⟨ioa, voa⟩ := integral_sq_orbital_div_own a
  obtain ⟨iob, vob⟩ := integral_sq_orbital_div_own b
  obtain ⟨iS, vS⟩ := integral_orbital_mul_orbital hab
  obtain ⟨iC, vC⟩ := integral_orbital_mul_cos hab
  obtain ⟨iJ, vJ⟩ := integral_sq_orbital_div hab
  obtain ⟨iJ', vJ'⟩ := integral_sq_orbital_div hab.symm
  obtain ⟨iK, vK⟩ := integral_orbital_mul_orbital_div hab
  obtain ⟨iK', vK'⟩ := integral_orbital_mul_orbital_div hab.symm
  rw [norm_sub_rev a b] at vJ' vK'
  have h1 := (ia.add ib).div_const 2
  have h2 := h1.add (iC.const_mul σ)
  have h3 := h2.sub (ioa.add iob)
  have h4 := h3.sub (iJ.add iJ')
  have h5 := h4.sub ((iK.add iK').const_mul (2 * σ))
  have h6' := ((ia.add ib).add (iS.const_mul (2 * σ))).div_const ‖b - a‖
  have h6 := h5.add h6'
  refine ⟨h6.congr (density_bondState hσ).symm, ?_⟩
  have hE : ∫ x, ionEnergyDensity a b (bondState a b σ) x
      = 2 * (1 + σ * overlap ‖b - a‖) * ionLevel ‖b - a‖ σ := by
    rw [integral_congr_ae (density_bondState hσ)]
    have e1 := integral_add h5 h6'
    have e2 := integral_sub h4 ((iK.add iK').const_mul (2 * σ))
    have e3 := integral_sub h3 (iJ.add iJ')
    have e4 := integral_sub h2 (ioa.add iob)
    have e5 := integral_add h1 (iC.const_mul σ)
    have e6 := integral_add ia ib
    have e7 := integral_add ioa iob
    have e8 := integral_add iJ iJ'
    have e9 := integral_add iK iK'
    have e10 := integral_add (ia.add ib) (iS.const_mul (2 * σ))
    simp only [Pi.sub_apply, Pi.add_apply] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    rw [e1, e2, e3, e4, e5, integral_div, integral_div, integral_const_mul, integral_const_mul,
      e6, e7, e8, e9, e10, e6, integral_const_mul, va, vb, voa, vob, vJ, vJ', vK, vK', vC, vS,
      ionLevel]
    field_simp
    ring
  rw [hE, integral_sq_bondState hσ hab, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hS)]

/-! ### Binding -/

/-- **The molecule ion is bound**: at `R = 5/2` the symmetric state has an energy below `-0.56`,
that is below the energy `-1/2` of an atom and a distant proton. -/
theorem ionLevel_bonding_lt : ionLevel (5 / 2) 1 < -0.56 := by
  set t := exp (-(5 / 2)) with ht
  have ht0 : 0 < t := exp_pos _
  have h5 : exp (5 / 2) ^ 2 = exp 1 ^ 5 := by
    rw [← exp_natCast_mul, ← exp_natCast_mul]
    norm_num
  have hlo : 11.9 < exp (5 / 2) := by
    refine lt_of_pow_lt_pow_left₀ 2 (exp_pos _).le ?_
    rw [h5]
    exact lt_of_lt_of_le (by norm_num)
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 5)
  have hhi : exp (5 / 2) < 12.5 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [h5]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 5) (by norm_num)
  have htm : t * exp (5 / 2) = 1 := by rw [ht, ← exp_add, neg_add_cancel, exp_zero]
  have h1 : 0.08 < t := by nlinarith
  have h2 : t < 0.085 := by nlinarith
  have h3 : exp (-(2 * (5 / 2))) = t ^ 2 := by
    rw [ht, ← exp_natCast_mul]
    norm_num
  have hS : (0 : ℝ) < 1 + 1 * overlap (5 / 2) := by
    rw [one_mul, overlap]
    positivity
  have key : 0.46 * (1 + 1 * overlap (5 / 2))
      < coulombIntegral (5 / 2) + 1 * exchangeIntegral (5 / 2) := by
    rw [overlap, coulombIntegral, exchangeIntegral, h3, ← ht]
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]
  have := (lt_div_iff₀ hS).2 key
  rw [ionLevel]
  norm_num at this ⊢
  linarith

private theorem one_sub_sq_div_le {R : ℝ} (hR : 0 ≤ R) :
    1 - R ^ 2 / 2 ≤ (1 + R) * exp (-R) := by
  set g : ℝ → ℝ := fun t => (1 + t) * exp (-t) - 1 + t ^ 2 / 2 with hg
  have hd : ∀ t, HasDerivAt g (t * (1 - exp (-t))) t := by
    intro t
    have h := ((((hasDerivAt_id t).const_add 1).mul (hasDerivAt_neg t).exp).sub_const 1).add
      ((hasDerivAt_pow 2 t).div_const 2)
    refine h.congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  have hm : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    have ht0 : (0 : ℝ) < t := ht
    exact mul_nonneg ht0.le (sub_nonneg.2 (exp_le_one_iff.2 (by linarith)))
  have h := hm self_mem_Ici hR hR
  simp only [hg, add_zero, neg_zero, exp_zero, mul_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at h
  linarith

/-- **The antisymmetric state does not bind**: `E_- > -1/2` at every distance. -/
theorem lt_ionLevel_antibonding {R : ℝ} (hR : 0 < R) : -(1 / 2) < ionLevel R (-1) := by
  have hS : (0 : ℝ) < 1 + -1 * overlap R := by
    have := overlap_lt_one hR
    linarith
  have key : (coulombIntegral R + -1 * exchangeIntegral R) / (1 + -1 * overlap R) < 1 / R := by
    rw [div_lt_iff₀ hS, one_div_mul_eq_div, lt_div_iff₀ hR]
    have h1 := one_sub_sq_div_le hR.le
    have h2 : (1 - 2 * R ^ 2 / 3) * exp (-R) < (1 + R) * exp (-R) * exp (-R) :=
      mul_lt_mul_of_pos_right (by have := pow_pos hR 2; linarith) (exp_pos _)
    have h3 : exp (-(2 * R)) = exp (-R) * exp (-R) := by
      rw [← exp_add]
      congr 1
      ring
    have e : (coulombIntegral R + -1 * exchangeIntegral R) * R
        = 1 - exp (-R) * exp (-R) * (R + 1) - exp (-R) * (R + R ^ 2) := by
      rw [coulombIntegral, exchangeIntegral, h3]
      have := hR.ne'
      field_simp
      ring
    rw [e, overlap]
    linear_combination h2
  rw [ionLevel]
  linarith

private theorem tendsto_exp_neg_mul_pow (n : ℕ) :
    Tendsto (fun R : ℝ => exp (-R) * R ^ n) atTop (𝓝 0) := by
  simpa only [mul_comm] using tendsto_pow_mul_exp_neg_atTop_nhds_zero n

/-- **Far apart** the energy tends to that of an atom and a proton, `E_+ → -1/2`. -/
theorem tendsto_ionLevel_bonding : Tendsto (fun R => ionLevel R 1) atTop (𝓝 (-(1 / 2))) := by
  have hinv : Tendsto (fun R : ℝ => 1 / R) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hK : Tendsto exchangeIntegral atTop (𝓝 0) := by
    have h := (tendsto_exp_neg_mul_pow 0).add (tendsto_exp_neg_mul_pow 1)
    rw [add_zero] at h
    refine h.congr fun R => ?_
    rw [exchangeIntegral]
    ring
  have hS : Tendsto overlap atTop (𝓝 0) := by
    have h := ((tendsto_exp_neg_mul_pow 0).add (tendsto_exp_neg_mul_pow 1)).add
      ((tendsto_exp_neg_mul_pow 2).div_const 3)
    rw [add_zero, zero_div, add_zero] at h
    refine h.congr fun R => ?_
    rw [overlap]
    ring
  have hJ : Tendsto coulombIntegral atTop (𝓝 0) := by
    have h2 : Tendsto (fun R : ℝ => exp (-(2 * R))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
    have h := hinv.sub (h2.mul (hinv.const_add 1))
    rw [zero_mul, sub_zero] at h
    exact h
  have h := (hinv.const_add (-(1 / 2))).sub
    ((hJ.add (hK.const_mul 1)).div ((hS.const_mul 1).const_add 1) (by norm_num))
  simp only [mul_zero, add_zero, zero_div, sub_zero] at h
  exact h

/-- **Close together** the protons repel: `E_+ → +∞` as `R → 0`. -/
theorem tendsto_ionLevel_bonding_zero :
    Tendsto (fun R => ionLevel R 1) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun R : ℝ => 1 / R + -(7 / 2)) (𝓝[>] 0) atTop := by
    have h0 : Tendsto (fun R : ℝ => 1 / R) (𝓝[>] 0) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    exact h0.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [self_mem_nhdsWithin] with R (hR : 0 < R)
  have hS : 0 ≤ overlap R := by rw [overlap]; positivity
  have hK : 0 ≤ exchangeIntegral R := by rw [exchangeIntegral]; positivity
  have hK1 : exchangeIntegral R ≤ 1 := by
    rw [exchangeIntegral, exp_neg, inv_mul_le_one₀ (exp_pos _), add_comm]
    exact add_one_le_exp R
  have hJ : coulombIntegral R ≤ 2 := by
    have h1 : 1 - 2 * R ≤ exp (-(2 * R)) := by
      have := add_one_le_exp (-(2 * R))
      linarith
    have e : coulombIntegral R = (1 - exp (-(2 * R))) / R - exp (-(2 * R)) := by
      rw [coulombIntegral]
      ring
    have h2 : (1 - exp (-(2 * R))) / R ≤ 2 := by
      rw [div_le_iff₀ hR]
      linarith
    have := exp_pos (-(2 * R))
    linarith
  have hfrac : (coulombIntegral R + 1 * exchangeIntegral R) / (1 + 1 * overlap R) ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [ionLevel]
  linarith

end PhysicsMath.AtomicPhysics.Molecules
