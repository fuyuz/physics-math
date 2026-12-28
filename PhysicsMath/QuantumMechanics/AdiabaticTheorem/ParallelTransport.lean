module

public import PhysicsMath.Mathematics.BlockCommutator
public import PhysicsMath.Mathematics.ConjugationFlow
public import PhysicsMath.Mathematics.DysonSeries
public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.Basic

/-!
# Kato's parallel transport and the adiabatic theorem for a degenerate level

For a level with the projection `P s`, which may have any rank, the operators `W s` with
`W' = [P', P] W`, `W 0 = 1` are unitary and carry the level along: `W s (P 0) = (P s) (W s)`. A
slowly driven state that starts in the level is, up to the dynamical phase and an error of order
`ħ / T`, transported by `W`.

## Physical assumptions
None beyond the description of the system (`IsGappedLevel`). The Schrödinger equation enters
through `propagator`.

## Main definitions
- `parallelTransport P`: Kato's `W`

## Main results
- `parallelTransport_mem_unitary`, `parallelTransport_mul`: `W` is unitary and
  `W s * P 0 = P s * W s`
- `IsGappedLevel.exists_norm_sub_parallelTransport_le`: **the adiabatic theorem with parallel
  transport**, `‖U t P 0 - exp(-(i/ħ) ∫₀ᵗ E) W (t/T) P 0‖ ≤ C ħ / T`

## Not covered
Several levels that are driven into a crossing, gapless systems, and errors smaller than `ħ / T`
for smooth switching.

## References
- T. Kato, *On the adiabatic theorem of quantum mechanics*, J. Phys. Soc. Jpn. **5**, 435 (1950)
- B. Simon, *Holonomy, the quantum adiabatic theorem, and Berry's phase*, Phys. Rev. Lett. **51**,
  2167 (1983)
-/

@[expose] public section

open Set
open scoped Real

namespace PhysicsMath.QuantumMechanics.AdiabaticTheorem

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The generator `[P', P]` of the parallel transport. -/
noncomputable def transportGenerator (P : ℝ → H →L[ℂ] H) (s : ℝ) : H →L[ℂ] H :=
  deriv P s * P s - P s * deriv P s

/-- **Kato's parallel transport**: the solution of `W' = [P', P] W`, `W 0 = 1`, as a Dyson
series. It is meant for a continuously differentiable family of projections `P`. -/
noncomputable def parallelTransport (P : ℝ → H →L[ℂ] H) : ℝ → H →L[ℂ] H :=
  dysonSeries (transportGenerator P)

variable {P : ℝ → H →L[ℂ] H}

omit [CompleteSpace H] in
theorem continuous_transportGenerator (hP : ContDiff ℝ 1 P) :
    Continuous (transportGenerator P) :=
  ((hP.continuous_deriv le_rfl).mul hP.continuous).sub
    (hP.continuous.mul (hP.continuous_deriv le_rfl))

@[simp]
theorem parallelTransport_zero : parallelTransport P 0 = 1 := dysonSeries_zero _

theorem hasDerivAt_parallelTransport (hP : ContDiff ℝ 1 P) (s : ℝ) :
    HasDerivAt (parallelTransport P) (transportGenerator P s * parallelTransport P s) s :=
  hasDerivAt_dysonSeries (continuous_transportGenerator hP) s

/-- The derivative of a family of projections is self-adjoint. -/
private theorem star_deriv (hproj : ∀ s, IsStarProjection (P s)) (s : ℝ) :
    star (deriv P s) = deriv P s := by
  have h : (fun u => star (P u)) = P := funext fun u => (hproj u).isSelfAdjoint.star_eq
  rw [← deriv.star, h]

theorem star_transportGenerator (hproj : ∀ s, IsStarProjection (P s)) (s : ℝ) :
    star (transportGenerator P s) = -transportGenerator P s := by
  rw [transportGenerator, star_sub, star_mul, star_mul, star_deriv hproj,
    (hproj s).isSelfAdjoint.star_eq, neg_sub]

private theorem hasDerivAt_star_parallelTransport (hP : ContDiff ℝ 1 P)
    (hproj : ∀ s, IsStarProjection (P s)) (s : ℝ) :
    HasDerivAt (fun u => star (parallelTransport P u))
      (-(star (parallelTransport P s) * transportGenerator P s)) s :=
  (hasDerivAt_parallelTransport hP s).star.congr_deriv <| by
    rw [star_mul, star_transportGenerator hproj, mul_neg]

theorem star_parallelTransport_mul_self (hP : ContDiff ℝ 1 P)
    (hproj : ∀ s, IsStarProjection (P s)) (s : ℝ) :
    star (parallelTransport P s) * parallelTransport P s = 1 := by
  have hd : ∀ u, HasDerivAt
      (fun u => star (parallelTransport P u) * parallelTransport P u) 0 u := fun u => by
    refine ((hasDerivAt_star_parallelTransport hP hproj u).mul
      (hasDerivAt_parallelTransport hP u)).congr_deriv ?_
    rw [neg_mul, mul_assoc, neg_add_cancel]
  have := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) s 0
  simpa using this

theorem parallelTransport_mul_star_self (hP : ContDiff ℝ 1 P)
    (hproj : ∀ s, IsStarProjection (P s)) (s : ℝ) :
    parallelTransport P s * star (parallelTransport P s) = 1 :=
  mul_star_self_eq_one_of_hasDerivAt (continuous_transportGenerator hP)
    (star_transportGenerator hproj) (hasDerivAt_parallelTransport hP) parallelTransport_zero s

/-- **The parallel transport is unitary.** -/
theorem parallelTransport_mem_unitary (hP : ContDiff ℝ 1 P)
    (hproj : ∀ s, IsStarProjection (P s)) (s : ℝ) :
    parallelTransport P s ∈ unitary (H →L[ℂ] H) :=
  Unitary.mem_iff.mpr
    ⟨star_parallelTransport_mul_self hP hproj s, parallelTransport_mul_star_self hP hproj s⟩

omit [CompleteSpace H] in
/-- `P' = P' P + P P'` for a differentiable family of idempotents. -/
private theorem deriv_eq_of_idem (hP : ContDiff ℝ 1 P) (hidem : ∀ s, P s * P s = P s) (s : ℝ) :
    deriv P s = deriv P s * P s + P s * deriv P s := by
  have h := ((hP.differentiable one_ne_zero) s).hasDerivAt
  have h2 := h.mul h
  rw [show P * P = P from funext hidem] at h2
  exact h.unique h2

/-- **The parallel transport carries the level along**: `W s * P 0 = P s * W s`. -/
theorem parallelTransport_mul (hP : ContDiff ℝ 1 P) (hproj : ∀ s, IsStarProjection (P s))
    (s : ℝ) : parallelTransport P s * P 0 = P s * parallelTransport P s := by
  have hd : ∀ u, HasDerivAt
      (fun u => star (parallelTransport P u) * P u * parallelTransport P u) 0 u := fun u => by
    have h1 := ((hP.differentiable one_ne_zero) u).hasDerivAt
    refine (((hasDerivAt_star_parallelTransport hP hproj u).mul h1).mul
      (hasDerivAt_parallelTransport hP u)).congr_deriv ?_
    have hidem : P u * P u = P u := (hproj u).isIdempotentElem.eq
    have h2 := deriv_eq_of_idem hP (fun u => (hproj u).isIdempotentElem.eq) u
    have h3 := mul_deriv_mul_eq_zero (hproj u).isIdempotentElem h2
    have key : deriv P u + P u * transportGenerator P u
        - transportGenerator P u * P u = 0 := by
      have e : deriv P u + P u * transportGenerator P u - transportGenerator P u * P u
          = deriv P u - (deriv P u * (P u * P u) + P u * P u * deriv P u)
            + (P u * deriv P u * P u + P u * deriv P u * P u) := by
        rw [transportGenerator]
        noncomm_ring
      rw [e, h3, hidem, ← h2, sub_self, add_zero, add_zero]
    have e : ∀ W Wi : H →L[ℂ] H, (-(Wi * transportGenerator P u) * P u + Wi * deriv P u) * W
          + Wi * P u * (transportGenerator P u * W)
        = Wi * (deriv P u + P u * transportGenerator P u - transportGenerator P u * P u) * W :=
      fun W Wi => by noncomm_ring
    rw [Pi.mul_apply, e, key, mul_zero, zero_mul]
  have h := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) s 0
  simp only [parallelTransport_zero, star_one, one_mul, mul_one] at h
  calc parallelTransport P s * P 0
      = parallelTransport P s
          * (star (parallelTransport P s) * P s * parallelTransport P s) := by rw [h]
    _ = P s * parallelTransport P s := by
        rw [← mul_assoc, ← mul_assoc, parallelTransport_mul_star_self hP hproj, one_mul]

namespace IsGappedLevel

variable {K : ℝ → Observable H} {E : ℝ → ℝ} {g : ℝ}

/-- **The adiabatic theorem with parallel transport**: a state that starts in the level follows,
up to the dynamical phase `exp(-(i/ħ) ∫₀ᵗ E)`, Kato's parallel transport, with an error of at most
`C ħ / T` at all times `0 ≤ t ≤ T`. -/
theorem exists_norm_sub_parallelTransport_le (h : IsGappedLevel K E P g) :
    ∃ C, 0 ≤ C ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T → ∀ t ∈ Icc 0 T,
      ‖propagator ħ (slowHamiltonian K T) t * P 0
        - Complex.exp (-(Complex.I / ħ) * (∫ u in (0 : ℝ)..t, E (u / T) : ℝ))
          • (parallelTransport P (t / T) * P 0)‖ ≤ C * ħ / T := by
  have hP1 : ContDiff ℝ 1 P := h.contDiff_P.of_le one_le_two
  have hproj : ∀ s, IsStarProjection (P s) := fun s => (h.gapped s).proj
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_leakage_le
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) (hP1.continuous_deriv le_rfl).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨C + M * C, add_nonneg hC0 (mul_nonneg hM0 hC0), fun ħ T hħ hT t ht => ?_⟩
  have hε : (ħ / T : ℝ) ≠ 0 := (div_pos hħ hT).ne'
  have hHc : Continuous fun t => (slowHamiltonian K T t : H →L[ℂ] H) :=
    h.contDiff_K.continuous.comp (continuous_id.div_const T)
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ → H →L[ℂ] H,
      V = fun s => propagator ħ (slowHamiltonian K T) (s * T) := ⟨_, rfl⟩
  have hV : ∀ s, HasDerivAt V
      (((-(Complex.I / (ħ / T : ℝ))) • (K s : H →L[ℂ] H)) * V s) s := by
    rw [hVdef]
    exact hasDerivAt_slowPropagator h.contDiff_K.continuous ħ hT.ne'
  have hV0 : V 0 = 1 := by
    rw [hVdef]
    simp only [zero_mul, propagator_zero]
  have hleak : ∀ s ∈ Icc (0 : ℝ) 1, ‖(1 - P s) * V s * P 0‖ ≤ C * (ħ / T) := by
    intro s hs
    have h1 := hC ħ T hħ hT (s * T)
      ⟨mul_nonneg hs.1 hT.le, mul_le_of_le_one_left hT.le hs.2⟩
    rw [mul_div_cancel_right₀ _ hT.ne', mul_div_assoc] at h1
    rw [hVdef]
    exact h1
  set c : ℂ := Complex.I / (ħ / T : ℝ) with hc
  set F : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, E u with hF
  set Φ : ℝ → ℂ := fun s => Complex.exp (c * F s) with hΦ
  have hΦd : ∀ s, HasDerivAt Φ (Φ s * (c * E s)) s := fun s => by
    have h1 : HasDerivAt F (E s) s := h.contDiff_E.continuous.integral_hasStrictDerivAt 0 s
      |>.hasDerivAt
    exact (h1.ofReal_comp.const_mul c).cexp
  have hΦn : ∀ s, ‖Φ s‖ = 1 := fun s => by
    have e : c * F s = ((F s / (ħ / T) : ℝ) : ℂ) * Complex.I := by
      rw [hc]
      push_cast
      ring
    rw [hΦ]
    simp only [e, Complex.norm_exp_ofReal_mul_I]
  set W := parallelTransport P with hW
  set N : ℝ → H →L[ℂ] H := fun s => Φ s • (star (W s) * P s * V s * P 0) with hN
  have hPP : ∀ s, P s * P s = P s := fun s => (hproj s).isIdempotentElem.eq
  have hPK : ∀ s, P s * (K s : H →L[ℂ] H) = (E s : ℂ) • P s := fun s => by
    have h1 := congrArg star (h.gapped s).eigen
    rwa [star_mul, star_smul, (hproj s).isSelfAdjoint.star_eq, (K s).2.star_eq,
      Complex.star_def, Complex.conj_ofReal] at h1
  have hNd : ∀ s, HasDerivAt N
      (Φ s • (star (W s) * (P s * deriv P s) * ((1 - P s) * V s * P 0))) s := fun s => by
    have h1 := ((hP1.differentiable one_ne_zero) s).hasDerivAt
    have h2 := hasDerivAt_star_parallelTransport hP1 hproj s
    have h3 := (hΦd s).smul (((h2.mul h1).mul (hV s)).mul_const (P 0))
    refine h3.congr_deriv ?_
    have hd2 := deriv_eq_of_idem hP1 hPP s
    have hd3 := mul_deriv_mul_eq_zero (hproj s).isIdempotentElem hd2
    have hA : deriv P s - transportGenerator P s * P s = P s * deriv P s := by
      have e : transportGenerator P s * P s
          = deriv P s * (P s * P s) - P s * deriv P s * P s := by
        rw [transportGenerator]
        noncomm_ring
      rw [e, hPP, hd3, sub_zero, sub_eq_iff_eq_add']
      exact hd2
    have hQ : P s * deriv P s * (1 - P s) = P s * deriv P s := by
      rw [mul_sub, mul_one, hd3, sub_zero]
    have e1 : (-(star (W s) * transportGenerator P s) * P s + star (W s) * deriv P s) * V s
          + star (W s) * P s * (((-(Complex.I / (ħ / T : ℝ))) • (K s : H →L[ℂ] H)) * V s)
        = star (W s) * (P s * deriv P s) * V s
          - (c * E s) • (star (W s) * P s * V s) := by
      have e2 : star (W s) * P s * (((-(Complex.I / (ħ / T : ℝ))) • (K s : H →L[ℂ] H)) * V s)
          = -((c * E s) • (star (W s) * P s * V s)) := by
        rw [← hc, smul_mul_assoc, mul_smul_comm, mul_assoc (star (W s)),
          ← mul_assoc (P s), hPK, smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul, neg_smul,
          ← mul_assoc (star (W s))]
      have e3 : -(star (W s) * transportGenerator P s) * P s + star (W s) * deriv P s
          = star (W s) * (P s * deriv P s) := by
        rw [← hA]
        noncomm_ring
      rw [e2, e3, ← sub_eq_add_neg]
    have e4 : star (W s) * (P s * deriv P s) * ((1 - P s) * V s * P 0)
        = star (W s) * (P s * deriv P s) * V s * P 0 := by
      conv_rhs => rw [← hQ]
      simp only [mul_assoc]
    simp only [Pi.mul_apply, ← hW]
    rw [e1, e4, sub_mul, smul_mul_assoc, smul_sub, smul_smul]
    abel
  have hN0 : N 0 = P 0 := by
    have hF0 : F 0 = 0 := by
      simp only [hF, intervalIntegral.integral_same]
    simp only [hN, hΦ, hF0, hV0, hW, parallelTransport_zero, star_one, one_mul, mul_one,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, hPP]
  have hWn : ∀ s, ‖W s‖ ≤ 1 := fun s =>
    norm_le_one_of_star_mul_self (star_parallelTransport_mul_self hP1 hproj s)
  have hs : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  have hNb : ‖N (t / T) - P 0‖ ≤ M * (C * (ħ / T)) := by
    have hb : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖Φ s • (star (W s) * (P s * deriv P s) * ((1 - P s) * V s * P 0))‖
          ≤ M * (C * (ħ / T)) := by
      intro s hs
      rw [norm_smul, hΦn, one_mul]
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ (hleak s hs) (norm_nonneg _) hM0)
      refine (norm_mul_le _ _).trans ?_
      rw [norm_star]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hWn s)).trans ?_
      exact (norm_mul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hproj s).norm_le).trans (hM s hs))
    have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hNd s).hasDerivWithinAt) hb ⟨le_rfl, zero_le_one⟩ hs
    rw [hN0, sub_zero, Real.norm_of_nonneg hs.1] at h1
    exact h1.trans (mul_le_of_le_one_right
      (mul_nonneg hM0 (mul_nonneg hC0 (div_pos hħ hT).le)) hs.2)
  have hphase : Complex.exp (-(Complex.I / ħ) * (∫ u in (0 : ℝ)..t, E (u / T) : ℝ))
      = (Φ (t / T))⁻¹ := by
    rw [hΦ, ← Complex.exp_neg]
    congr 1
    rw [intervalIntegral.integral_comp_div _ hT.ne', zero_div, hc, hF, smul_eq_mul]
    have : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
    have : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    push_cast
    field_simp
  have hVt : V (t / T) = propagator ħ (slowHamiltonian K T) t := by
    rw [hVdef]
    simp only [div_mul_cancel₀ t hT.ne']
  have hsplit : V (t / T) * P 0 - (Φ (t / T))⁻¹ • (W (t / T) * P 0)
      = (1 - P (t / T)) * V (t / T) * P 0
        + (Φ (t / T))⁻¹ • (W (t / T) * (N (t / T) - P 0)) := by
    have hΦ0 : Φ (t / T) ≠ 0 := Complex.exp_ne_zero _
    have e : W (t / T) * N (t / T) = Φ (t / T) • (P (t / T) * V (t / T) * P 0) := by
      simp only [hN, mul_smul_comm, ← mul_assoc]
      rw [parallelTransport_mul_star_self hP1 hproj, one_mul]
    rw [mul_sub, smul_sub, e, inv_smul_smul₀ hΦ0, sub_mul, sub_mul, one_mul]
    abel
  rw [hphase, ← hVt, hsplit]
  refine (norm_add_le _ _).trans ?_
  have h2 : ‖(Φ (t / T))⁻¹ • (W (t / T) * (N (t / T) - P 0))‖ ≤ M * (C * (ħ / T)) := by
    rw [norm_smul, norm_inv, hΦn, inv_one, one_mul]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hWn _)).trans hNb)
  refine (add_le_add (hleak _ hs) h2).trans (le_of_eq ?_)
  ring

end IsGappedLevel

end PhysicsMath.QuantumMechanics.AdiabaticTheorem
