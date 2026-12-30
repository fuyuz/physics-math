module

public import PhysicsMath.ParticlePhysics.DiracEquation.Hydrogen.BoundStates
public import PhysicsMath.ParticlePhysics.DiracEquation.Hydrogen.Weak

/-!
# The bound states of the Dirac atom are eigenfunctions on the whole space

For `|κ| = 1` the states are infinite at the nucleus, like `r^{s-1}`, and the equation was asked
for `x ≠ 0` only. They satisfy it in the weak sense on all of `ℝ³` (`Weak.lean`), since `|u|/r`
behaves like `r^{s-2}` with `s > 0` and is therefore locally integrable.

## Physical assumptions
Those of `BoundStates.lean`.

## Main results
- `weak_minusWave`, `weak_plusWave`: the two forms of `Reduction.lean`
- `weak_minusState`, `weak_plusState`: the bound states

## References
- C. G. Darwin, *The wave equations of the electron*, Proc. R. Soc. Lond. A 118, 654 (1928)
-/

@[expose] public section

open MeasureTheory Set Complex Matrix Filter
open scoped Topology ContDiff

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Mathematics
open PhysicsMath.Electromagnetism.Electrostatics (Space)

variable {M ζ E : ℝ}

/-- `r^t` is integrable near the origin of `ℝ³` for `t > -3`. -/
private theorem integrableOn_radius_rpow {t : ℝ} (ht : -3 < t) (R : ℝ) :
    IntegrableOn (fun y : Space => radius y ^ t) {y | radius y ≤ R} := by
  have hS : MeasurableSet {y : Space | radius y ≤ R} :=
    (isClosed_le continuous_radius continuous_const).measurableSet
  have hw : IntegrableOn (fun r => r ^ 2 * (Iic R).indicator (fun r => r ^ t) r) (Ioi 0) := by
    have h : IntegrableOn (fun r : ℝ => r ^ (t + 2)) (Ioc 0 (max R 0)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_right _ _)).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have h' : IntegrableOn ((Iic R).indicator fun r : ℝ => r ^ (t + 2)) (Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iic]
      exact h.mono_set fun r hr => ⟨hr.2, le_trans hr.1 (le_max_left _ _)⟩
    refine h'.congr_fun (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
    by_cases h1 : r ∈ Iic R
    · rw [indicator_of_mem h1, indicator_of_mem h1, Real.rpow_add hr, Real.rpow_two, mul_comm]
    · rw [indicator_of_notMem h1, indicator_of_notMem h1, mul_zero]
  refine (integrable_indicator_iff hS).1 ?_
  refine (integrable_radial_mul_direction (k := fun _ => 1) continuous_const hw).congr
    (Eventually.of_forall fun y => ?_)
  by_cases h : radius y ≤ R
  · simp [h]
  · simp [h]

/-- A homogeneous pair of polynomials of degree `l` is bounded by a multiple of `r^l`. -/
private theorem exists_norm_spinorEval_le {a : SpinorPoly} {l : ℕ}
    (ha : ∀ i, (a i).IsHomogeneous l) :
    ∃ D, 0 ≤ D ∧ ∀ y : Space, y ≠ 0 → ‖spinorEval a y‖ ≤ D * radius y ^ l := by
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : Space) 1).exists_bound_of_continuousOn
    (differentiable_spinorEval a).continuous.continuousOn
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 (Metric.mem_closedBall_self zero_le_one))
  refine ⟨D, hD0, fun y hy => ?_⟩
  have hr := radius_pos hy
  have h1 : (radius y)⁻¹ • y ∈ Metric.closedBall (0 : Space) 1 := by
    rw [mem_closedBall_zero_iff]
    refine (norm_le_radius _).trans_eq ?_
    rw [radius_smul, abs_of_pos (inv_pos.2 hr), inv_mul_cancel₀ hr.ne']
  have h2 : spinorEval a y = ((radius y : ℝ) : ℂ) ^ l • spinorEval a ((radius y)⁻¹ • y) := by
    rw [← spinorEval_smul_point ha, smul_inv_smul₀ hr.ne']
  rw [h2, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (hD _ h1) (pow_nonneg hr.le _)

private theorem contDiffOn_spinorWave {g f : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ioi 0))
    (hf : ContDiffOn ℝ 1 f (Ioi 0)) (a b : SpinorPoly) :
    ContDiffOn ℝ 1 (spinorWave g f a b) {0}ᶜ := by
  intro y (hy : y ≠ 0)
  have hr : ContDiffAt ℝ 1 (radius (d := 3)) y :=
    contDiff_radiusSq.contDiffAt.sqrt (radiusSq_pos hy).ne'
  have h : ∀ h : ℝ → ℝ, ContDiffOn ℝ 1 h (Ioi 0) →
      ContDiffAt ℝ 1 (fun z : Space => (h (radius z) : ℂ)) y := fun h hh =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp y
      ((hh.contDiffAt (Ioi_mem_nhds (radius_pos hy))).comp y hr)
  have hp : ∀ (p : SpinorPoly) i, ContDiffAt ℝ 1 (fun z : Space => spinorEval p z i) y := by
    intro p i
    have h1 : ∀ q : MvPolynomial (Fin 3) ℂ,
        ContDiff ℝ 1 fun z : Space => MvPolynomial.eval (fun j => (z j : ℂ)) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simpa using contDiff_const
      | add p q hp hq => simpa using hp.add hq
      | mul_X p j hp =>
        simpa using hp.mul (Complex.ofRealCLM.contDiff.comp (contDiff_pi.1 contDiff_id j))
    exact (h1 (p i)).contDiffAt
  refine (contDiffAt_pi.2 fun c => ?_).contDiffWithinAt
  rcases c with c | c
  · exact (h g hg).mul (hp a c)
  · exact (contDiffAt_const.mul (h f hf)).mul (hp b c)

/-- Solutions of the radial equations are continuously differentiable. -/
private theorem contDiffOn_radial {κ : ℝ} {G F : ℝ → ℝ} (h : IsDiracRadialSolution M ζ E κ G F) :
    ContDiffOn ℝ 1 G (Ioi 0) ∧ ContDiffOn ℝ 1 F (Ioi 0) := by
  have hG : ContinuousOn G (Ioi 0) := fun r hr => (h r hr).1.continuousAt.continuousWithinAt
  have hF : ContinuousOn F (Ioi 0) := fun r hr => (h r hr).2.continuousAt.continuousWithinAt
  have hi : ∀ c : ℝ, ContinuousOn (fun r : ℝ => c / r) (Ioi 0) := fun c =>
    continuousOn_const.div continuousOn_id fun r (hr : 0 < r) => hr.ne'
  have h1 : ∀ {H H' : ℝ → ℝ}, (∀ r, 0 < r → HasDerivAt H (H' r) r) → ContinuousOn H' (Ioi 0) →
      ContDiffOn ℝ 1 H (Ioi 0) := by
    intro H H' hH hc
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun r hr => (hH r hr).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), contDiffOn_zero.2 (hc.congr fun r hr => (hH r hr).deriv)⟩
  exact ⟨h1 (fun r hr => (h r hr).1)
      (((hi κ).neg.mul hG).add ((continuousOn_const.add (hi ζ)).mul hF)),
    h1 (fun r hr => (h r hr).2) (((hi κ).mul hF).add ((continuousOn_const.sub (hi ζ)).mul hG))⟩

/-- The wave functions with `|g| ≤ C r^{s-1-l}` and `|f| ≤ C r^{s-2-l}` or the other way round
have `|u|/r` locally integrable. -/
private theorem integrableOn_norm_spinorWave_div {g f : ℝ → ℝ} {a b : SpinorPoly} {k l : ℕ}
    {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (ha : ∀ i, (a i).IsHomogeneous k)
    (hb : ∀ i, (b i).IsHomogeneous l) (hg : ∀ r, 0 < r → |g r| ≤ C * r ^ (s - 1) / r ^ k)
    (hf : ∀ r, 0 < r → |f r| ≤ C * r ^ (s - 1) / r ^ l)
    (hu : ContinuousOn (spinorWave g f a b) {0}ᶜ) (R : ℝ) :
    IntegrableOn (fun y => ‖spinorWave g f a b y‖ / radius y) {y | radius y ≤ R} := by
  obtain ⟨D, hD, haD⟩ := exists_norm_spinorEval_le ha
  obtain ⟨D', hD', hbD⟩ := exists_norm_spinorEval_le hb
  have hm : AEStronglyMeasurable (fun y => ‖spinorWave g f a b y‖ / radius y) volume := by
    have h : ContinuousOn (fun y => ‖spinorWave g f a b y‖ / radius y) {0}ᶜ :=
      (continuous_norm.comp_continuousOn hu).div continuous_radius.continuousOn
        fun y hy => (radius_pos hy).ne'
    have h' := h.aestronglyMeasurable (μ := volume) (measurableSet_singleton _).compl
    rwa [restrict_compl_singleton] at h'
  refine ((integrableOn_radius_rpow (t := s - 2) (by linarith) R).const_mul
    (C * (D + D'))).mono' hm.restrict (ae_restrict_of_ae ?_)
  filter_upwards [volume.ae_ne (0 : Space)] with y hy
  have hr := radius_pos hy
  have hterm : ∀ (h : ℝ) (p : SpinorPoly) (m : ℕ) (B : ℝ), 0 ≤ B →
      |h| ≤ C * radius y ^ (s - 1) / radius y ^ m → ‖spinorEval p y‖ ≤ B * radius y ^ m →
      ∀ i, |h| * ‖spinorEval p y i‖ ≤ C * B * radius y ^ (s - 1) := by
    intro h p m B hB h1 h2 i
    refine (mul_le_mul h1 ((norm_le_pi_norm _ i).trans h2) (norm_nonneg _)
      (div_nonneg (mul_nonneg hC (Real.rpow_nonneg hr.le _)) (pow_nonneg hr.le _))).trans_eq ?_
    have := (pow_pos hr m).ne'
    field_simp
  have hK : 0 ≤ C * (D + D') * radius y ^ (s - 1) :=
    mul_nonneg (mul_nonneg hC (add_nonneg hD hD')) (Real.rpow_nonneg hr.le _)
  have hnorm : ‖spinorWave g f a b y‖ ≤ C * (D + D') * radius y ^ (s - 1) := by
    refine (pi_norm_le_iff_of_nonneg hK).2 fun c => ?_
    rcases c with c | c
    · rw [spinorWave, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      refine (hterm _ a k D hD (hg _ hr) (haD y hy) c).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hD') hC)
        (Real.rpow_nonneg hr.le _)
    · rw [spinorWave, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_neg,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (hterm _ b l D' hD' (hf _ hr) (hbD y hy) c).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hD) hC)
        (Real.rpow_nonneg hr.le _)
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hr.le), div_le_iff₀ hr]
  refine hnorm.trans_eq ?_
  rw [mul_assoc (C * (D + D')), ← Real.rpow_add_one hr.ne']
  congr 2
  ring

/-- The radial functions are bounded by `C r^s`. -/
private theorem exists_abs_radial_le_rpow {κ : ℝ} {N : ℕ} (hM : 0 < M) (hζ : 0 < ζ)
    (h : ζ < |κ|) : ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      |radialG M ζ κ N r| ≤ C * r ^ diracExponent κ ζ ∧
        |radialF M ζ κ N r| ≤ C * r ^ diracExponent κ ζ := by
  obtain ⟨C, hC, hb⟩ := exists_abs_radialG_radialF_le (N := N) hM hζ h
  refine ⟨C, hC, fun r hr => ?_⟩
  have h1 : r ^ diracExponent κ ζ * Real.exp (-(radialRate M ζ κ N / 2) * r)
      ≤ r ^ diracExponent κ ζ := by
    refine mul_le_of_le_one_right (Real.rpow_nonneg hr.le _) (Real.exp_le_one_iff.2 ?_)
    have h2 := mul_pos (radialRate_pos (N := N) hM hζ h) hr
    linarith
  exact ⟨(hb r hr).1.trans (mul_le_mul_of_nonneg_left h1 hC),
    (hb r hr).2.trans (mul_le_mul_of_nonneg_left h1 hC)⟩

private theorem abs_div_pow_le {h C s r : ℝ} (hr : 0 < r) (hh : |h| ≤ C * r ^ s) (m : ℕ) :
    |h / r ^ (m + 1)| ≤ C * r ^ (s - 1) / r ^ m := by
  rw [abs_div, abs_of_pos (pow_pos hr _), Real.rpow_sub_one hr.ne', pow_succ']
  refine (div_le_div_of_nonneg_right hh (mul_pos hr (pow_pos hr m)).le).trans_eq ?_
  have := (pow_pos hr m).ne'
  field_simp

variable {l n J : ℕ} {p : SpinorPoly} {G F : ℝ → ℝ} {s C : ℝ} {φ : Space → SpinorIndex → ℂ}

private theorem contDiffOn_div_pow {h : ℝ → ℝ} (hh : ContDiffOn ℝ 1 h (Ioi 0)) (m : ℕ) :
    ContDiffOn ℝ 1 (fun r => h r / r ^ m) (Ioi 0) :=
  hh.div (contDiffOn_id.pow m) fun _ (hr : 0 < _) => pow_ne_zero m hr.ne'

/-- **The states of the form `minusWave` are eigenfunctions on the whole space**, in the weak
sense, if the radial functions are bounded by `C r^s` with `s > 0`. -/
theorem weak_minusWave (hp : IsSpinorHarmonic l p)
    (h : IsDiracRadialSolution M ζ E (-(l + 1 : ℝ)) G F) (hs0 : 0 < s)
    (hb : ∀ r, 0 < r → |G r| ≤ C * r ^ s ∧ |F r| ≤ C * r ^ s)
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Integrable (fun y => star (diracCoulombHamiltonian M ζ φ y) ⬝ᵥ minusWave l p G F y) ∧
      Integrable (fun y => star (φ y) ⬝ᵥ minusWave l p G F y) ∧
      ∫ y, star (diracCoulombHamiltonian M ζ φ y) ⬝ᵥ minusWave l p G F y
        = (E : ℂ) * ∫ y, star (φ y) ⬝ᵥ minusWave l p G F y := by
  have hC : 0 ≤ C := by
    simpa using (abs_nonneg _).trans (hb 1 one_pos).1
  have hc := contDiffOn_radial h
  have hu : ContDiffOn ℝ 1 (minusWave l p G F) {0}ᶜ :=
    contDiffOn_spinorWave (contDiffOn_div_pow hc.1 _) (contDiffOn_div_pow hc.2 _) _ _
  have heq : ∀ y : Space, y ≠ 0 → diracCoulombHamiltonian M ζ (minusWave l p G F) y
      = (E : ℂ) • minusWave l p G F y := by
    intro y hy
    have hr := radius_pos hy
    have h1 := hamiltonian_minusWave_eq (M := M) (ζ := ζ) (E := E) hp hy (h _ hr).1 (h _ hr).2
    simp only [sub_self, neg_zero, zero_div, ofReal_zero, mul_zero, zero_smul] at h1
    rw [← sub_eq_zero, h1]
    funext c
    rcases c with c | c <;> rfl
  refine weak_eigenfunction hu heq (fun R => ?_) hφ hs
  exact integrableOn_norm_spinorWave_div hs0 hC hp.isHomogeneous hp.isHomogeneous_sigmaMulPoly
    (fun r hr => abs_div_pow_le hr (hb r hr).1 _) (fun r hr => abs_div_pow_le hr (hb r hr).2 _)
    hu.continuousOn R

/-- **The same for the states of the form `plusWave`**. -/
theorem weak_plusWave (hp : IsSpinorHarmonic l p)
    (h : IsDiracRadialSolution M ζ E (l + 1 : ℝ) G F) (hs0 : 0 < s)
    (hb : ∀ r, 0 < r → |G r| ≤ C * r ^ s ∧ |F r| ≤ C * r ^ s)
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Integrable (fun y => star (diracCoulombHamiltonian M ζ φ y) ⬝ᵥ plusWave l p G F y) ∧
      Integrable (fun y => star (φ y) ⬝ᵥ plusWave l p G F y) ∧
      ∫ y, star (diracCoulombHamiltonian M ζ φ y) ⬝ᵥ plusWave l p G F y
        = (E : ℂ) * ∫ y, star (φ y) ⬝ᵥ plusWave l p G F y := by
  have hC : 0 ≤ C := by
    simpa using (abs_nonneg _).trans (hb 1 one_pos).1
  have hc := contDiffOn_radial h
  have hu : ContDiffOn ℝ 1 (plusWave l p G F) {0}ᶜ :=
    contDiffOn_spinorWave (contDiffOn_div_pow hc.1 _) (contDiffOn_div_pow hc.2 _) _ _
  have heq : ∀ y : Space, y ≠ 0 → diracCoulombHamiltonian M ζ (plusWave l p G F) y
      = (E : ℂ) • plusWave l p G F y := by
    intro y hy
    have hr := radius_pos hy
    have h1 := hamiltonian_plusWave_eq (M := M) (ζ := ζ) (E := E) hp hy (h _ hr).1 (h _ hr).2
    simp only [sub_self, neg_zero, zero_div, ofReal_zero, mul_zero, zero_smul] at h1
    rw [← sub_eq_zero, h1]
    funext c
    rcases c with c | c <;> rfl
  refine weak_eigenfunction hu heq (fun R => ?_) hφ hs
  exact integrableOn_norm_spinorWave_div hs0 hC hp.isHomogeneous_sigmaMulPoly hp.isHomogeneous
    (fun r hr => abs_div_pow_le hr (hb r hr).1 _) (fun r hr => abs_div_pow_le hr (hb r hr).2 _)
    hu.continuousOn R

/-- **The states with `κ = -J` are eigenfunctions on the whole space**, in the weak sense. -/
theorem weak_minusState (hM : 0 < M) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hJ : 1 ≤ J) (hJn : J ≤ n)
    (hp : IsSpinorHarmonic (J - 1) p) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Integrable (fun y => star (diracCoulombHamiltonian M ζ φ y) ⬝ᵥ minusState M ζ n J p y) ∧
      Integrable (fun y => star (φ y) ⬝ᵥ minusState M ζ n J p y) ∧
      ∫ y, star (diracCoulombHamiltonian M ζ φ y) ⬝ᵥ minusState M ζ n J p y
        = (diracAtomEnergy M ζ n J : ℂ) * ∫ y, star (φ y) ⬝ᵥ minusState M ζ n J p y := by
  have h1 : ζ < |(-J : ℝ)| := by
    rw [abs_neg, Nat.abs_cast]
    exact hζ1.trans_le (by exact_mod_cast hJ)
  have hl : (((J - 1 : ℕ) : ℝ) + 1) = J := by
    rw [Nat.cast_sub hJ, Nat.cast_one, sub_add_cancel]
  have hE : radialEnergy M ζ (-J) (n - J) = diracAtomEnergy M ζ n J := by
    rw [radialEnergy, diracAtomEnergy, diracExponent, neg_sq, Nat.cast_sub hJn]
  have hsol := isDiracRadialSolution_radial hM hζ h1 (n - J)
  rw [hE] at hsol
  obtain ⟨C, -, hb⟩ := exists_abs_radial_le_rpow (N := n - J) hM hζ h1
  exact weak_minusWave hp (hl.symm ▸ hsol) (diracExponent_pos hζ.le h1) hb hφ hs

/-- **The states with `κ = +J` are eigenfunctions on the whole space**, in the weak sense. -/
theorem weak_plusState (hM : 0 < M) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hJ : 1 ≤ J) (hJn : J ≤ n)
    (hp : IsSpinorHarmonic (J - 1) p) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Integrable (fun y => star (diracCoulombHamiltonian M ζ φ y) ⬝ᵥ plusState M ζ n J p y) ∧
      Integrable (fun y => star (φ y) ⬝ᵥ plusState M ζ n J p y) ∧
      ∫ y, star (diracCoulombHamiltonian M ζ φ y) ⬝ᵥ plusState M ζ n J p y
        = (diracAtomEnergy M ζ n J : ℂ) * ∫ y, star (φ y) ⬝ᵥ plusState M ζ n J p y := by
  have h1 : ζ < |(J : ℝ)| := by
    rw [Nat.abs_cast]
    exact hζ1.trans_le (by exact_mod_cast hJ)
  have hl : (((J - 1 : ℕ) : ℝ) + 1) = J := by
    rw [Nat.cast_sub hJ, Nat.cast_one, sub_add_cancel]
  have hE : radialEnergy M ζ J (n - J) = diracAtomEnergy M ζ n J := by
    rw [radialEnergy, diracAtomEnergy, diracExponent, Nat.cast_sub hJn]
  have hsol := isDiracRadialSolution_radial hM hζ h1 (n - J)
  rw [hE] at hsol
  obtain ⟨C, -, hb⟩ := exists_abs_radial_le_rpow (N := n - J) hM hζ h1
  exact weak_plusWave hp (hl.symm ▸ hsol) (diracExponent_pos hζ.le h1) hb hφ hs

end PhysicsMath.ParticlePhysics.DiracEquation
