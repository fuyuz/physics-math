module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import PhysicsMath.PlasmaPhysics.Confinement.AxisymmetricDisplacements
public import PhysicsMath.PlasmaPhysics.Confinement.Stability

/-!
# The sausage instability of a pinch held by its own current

A straight pinch without axial field, `B_θ = r f(r²)`, `p = P(r²)`. By
`AxisymmetricDisplacements.lean` axisymmetric (`m = 0`) displacements do not lower the energy where
`P' + γP f²/(γP + s f²) ≥ 0`, with `s = r²`. This is Kadomtsev's criterion
`-d ln p/d ln r ≤ 4γ/(2 + γβ)` with `β = 2p/B²`. Where it fails some displacement lowers the energy.
The pressure of a column with a boundary falls to zero, where `d ln p/d ln r` is unbounded:
**every such column is unstable**.

## Physical assumptions
Those of `IsLinearMotion` (`Stability.lean`) about the equilibria of `Pinches.lean` with no axial
field. The displacements have compact support inside the column and do not move a boundary.

## Main results
- `exists_potentialEnergy_neg_of_not_kadomtsev`: **instability** where the criterion fails
- `kadomtsev_iff`: the criterion in terms of `d ln p/d ln r` and `β`
- `exists_not_kadomtsev_of_pressure_edge`: it fails in every column with a boundary
- `exists_unstable_displacement_of_pressure_edge`,
  `exists_unstable_displacement_uniformCurrent`

## Not covered
- The kink (`m = 1`) and higher modes, an axial field, a sharp boundary with surface currents.

## References
- B. B. Kadomtsev, *Hydrodynamic stability of a plasma*, Reviews of Plasma Physics **2**, 153 (1966)
- I. B. Bernstein, E. A. Frieman, M. D. Kruskal, R. M. Kulsrud, *An energy principle for
  hydromagnetic stability problems*, Proc. R. Soc. Lond. A **244**, 17 (1958)
-/

@[expose] public section

open Matrix MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped ContDiff Topology

namespace PhysicsMath.PlasmaPhysics

variable {f P : ℝ → ℝ} {γ : ℝ}

/-- The energy density of the trial displacement `α = A(s) Φ'(z)`, `ζ = b(s) Φ(z)` with
`b = c A - 2A - 2sA'`, `c = 2 s f²/(γP + s f²)`, so that `∇·ξ = c α`. -/
private theorem energyDensity_trial (hf : ContDiff ℝ 1 f) (hP : ContDiff ℝ 1 P)
    (heq : IsStaticEquilibrium (pinchPressure P) (pinchField f fun _ => 0))
    {A b φ Φ : ℝ → ℝ} (hA : Differentiable ℝ A) (hb : Differentiable ℝ b)
    (hφ : Differentiable ℝ φ) (hΦ : ∀ z, HasDerivAt Φ (φ z) z) (x : Fin 3 → ℝ)
    (hbx : b (radSq x)
      = 2 * radSq x * f (radSq x) ^ 2 / (γ * P (radSq x) + radSq x * f (radSq x) ^ 2)
        * A (radSq x) - 2 * A (radSq x) - 2 * radSq x * deriv A (radSq x))
    (hden : A (radSq x) ≠ 0 → γ * P (radSq x) + radSq x * f (radSq x) ^ 2 ≠ 0) :
    energyDensity γ (pinchPressure P) (pinchField f fun _ => 0)
        (axisymmetricDisplacement (fun s z => A s * φ z) (fun _ _ => 0) fun s z => b s * Φ z)
        (axisymmetricDisplacement (fun s z => A s * φ z) (fun _ _ => 0) fun s z => b s * Φ z) x
      = 4 * radSq x * (A (radSq x) * φ (x 2)) ^ 2
        * (deriv P (radSq x) + γ * P (radSq x) * f (radSq x) ^ 2
          / (γ * P (radSq x) + radSq x * f (radSq x) ^ 2)) := by
  have hαd : Differentiable ℝ (Function.uncurry fun s z => A s * φ z) :=
    (hA.comp differentiable_fst).mul (hφ.comp differentiable_snd)
  have hζd : Differentiable ℝ (Function.uncurry fun s z => b s * Φ z) :=
    (hb.comp differentiable_fst).mul
      (Differentiable.comp (fun z => (hΦ z).differentiableAt) differentiable_snd)
  have h0d : Differentiable ℝ (Function.uncurry fun _ _ : ℝ => (0 : ℝ)) :=
    differentiable_const (0 : ℝ)
  have hdiv : vecDiv (axisymmetricDisplacement (fun s z => A s * φ z) (fun _ _ => 0)
        fun s z => b s * Φ z) x
      = 2 * radSq x * f (radSq x) ^ 2 / (γ * P (radSq x) + radSq x * f (radSq x) ^ 2)
        * A (radSq x) * φ (x 2) := by
    rw [vecDiv_axisymmetric hαd h0d hζd]
    have h1 : deriv (fun s => A s * φ (x 2)) (radSq x) = deriv A (radSq x) * φ (x 2) :=
      deriv_mul_const_field _
    have h2 : deriv (fun z => b (radSq x) * Φ z) (x 2) = b (radSq x) * φ (x 2) :=
      ((hΦ (x 2)).const_mul _).deriv
    rw [h1, h2, hbx]
    ring
  rw [energyDensity_axisymmetric hf hP heq hαd h0d hζd x rfl, hdiv]
  rcases eq_or_ne (A (radSq x)) 0 with hA0 | hA0
  · simp [hA0]
  rw [energy_square_add hf hP heq (radSq_nonneg x) (hden hA0)]
  ring

/-- **Instability**: if `P' + γP f²/(γP + s f²) < 0` at one radius, there is a twice continuously
differentiable axisymmetric displacement with compact support and `W < 0`. It can be confined to an
arbitrarily thin layer around that radius. -/
theorem exists_potentialEnergy_neg_of_not_kadomtsev (hf : ContDiff ℝ 2 f) (hP : ContDiff ℝ 2 P)
    (heq : IsStaticEquilibrium (pinchPressure P) (pinchField f fun _ => 0))
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hden : 0 < γ * P s₀ + s₀ * f s₀ ^ 2)
    (hcrit : deriv P s₀ + γ * P s₀ * f s₀ ^ 2 / (γ * P s₀ + s₀ * f s₀ ^ 2) < 0)
    {U : Set ℝ} (hU : U ∈ 𝓝 s₀) :
    ∃ ξ : (Fin 3 → ℝ) → Fin 3 → ℝ, ContDiff ℝ 2 ξ ∧ HasCompactSupport ξ ∧
      (∀ x ∈ tsupport ξ, radSq x ∈ U) ∧
      potentialEnergy γ (pinchPressure P) (pinchField f fun _ => 0) ξ < 0 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hP1 : ContDiff ℝ 1 P := hP.of_le one_le_two
  set d : ℝ → ℝ := fun s => γ * P s + s * f s ^ 2 with hd
  have hdc : ContDiff ℝ 2 d := (contDiff_const.mul hP).add (contDiff_id.mul (hf.pow 2))
  set k : ℝ → ℝ := fun s => deriv P s + γ * P s * f s ^ 2 / d s with hk
  have hkc : ContinuousAt k s₀ :=
    (hP1.continuous_deriv le_rfl).continuousAt.add
      (((continuous_const.mul hP.continuous).mul (hf.continuous.pow 2)).continuousAt.div
        hdc.continuous.continuousAt hden.ne')
  -- an interval around `s₀` on which the criterion fails
  obtain ⟨δ, hδ, hballU⟩ : ∃ δ > 0, ∀ s ∈ Metric.closedBall s₀ δ,
      (0 < s ∧ 0 < d s ∧ k s < 0) ∧ s ∈ U := by
    have h : ∀ᶠ s in 𝓝 s₀, (0 < s ∧ 0 < d s ∧ k s < 0) ∧ s ∈ U :=
      ((eventually_gt_nhds hs₀).and
        ((hdc.continuous.continuousAt.eventually_const_lt hden).and
          (hkc.eventually_lt_const hcrit))).and hU
    exact Metric.nhds_basis_closedBall.eventually_iff.1 h
  have hball := fun s hs => (hballU s hs).1
  let A : ContDiffBump s₀ := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let Φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set φ : ℝ → ℝ := deriv Φ with hφ
  have hΦ : ContDiff ℝ 3 Φ := Φ.contDiff
  have hφc : ContDiff ℝ 2 φ :=
    (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (2 + 1) Φ from Φ.contDiff)).2.2
  have hAc : ContDiff ℝ 2 A := A.contDiff
  have hAd : ContDiff ℝ 2 (deriv A) :=
    (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (2 + 1) A from A.contDiff)).2.2
  -- `c A` with `c = 2 s f²/d`
  set cA : ℝ → ℝ := fun s => 2 * s * f s ^ 2 / d s * A s with hcA
  have hcAc : ContDiff ℝ 2 cA := by
    refine contDiff_iff_contDiffAt.2 fun s => ?_
    by_cases hs : s ∈ tsupport A
    · rw [A.tsupport_eq] at hs
      exact (((contDiff_const.mul contDiff_id).mul (hf.pow 2)).contDiffAt.div hdc.contDiffAt
        (hball s hs).2.1.ne').mul hAc.contDiffAt
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hs] with t ht
      simp only [hcA, ht, Pi.zero_apply, mul_zero]
  set b : ℝ → ℝ := fun s => cA s - 2 * A s - 2 * s * deriv A s with hb
  have hbc : ContDiff ℝ 2 b :=
    (hcAc.sub (contDiff_const.mul hAc)).sub ((contDiff_const.mul contDiff_id).mul hAd)
  set α : ℝ → ℝ → ℝ := fun s z => A s * φ z with hα
  set ζ : ℝ → ℝ → ℝ := fun s z => b s * Φ z with hζ
  have hαc : ContDiff ℝ 2 (Function.uncurry α) :=
    (hAc.comp contDiff_fst).mul (hφc.comp contDiff_snd)
  have hζc : ContDiff ℝ 2 (Function.uncurry ζ) :=
    (hbc.comp contDiff_fst).mul ((hΦ.of_le (by norm_num)).comp contDiff_snd)
  have h0c : ContDiff ℝ 2 (Function.uncurry fun _ _ : ℝ => (0 : ℝ)) := contDiff_const
  set ξ := axisymmetricDisplacement α (fun _ _ => 0) ζ with hξ
  have hξc : ContDiff ℝ 2 ξ := contDiff_axisymmetricDisplacement hαc h0c hζc
  -- the density of the energy
  have hdens : ∀ x, energyDensity γ (pinchPressure P) (pinchField f fun _ => 0) ξ ξ x
      = 4 * radSq x * (A (radSq x) * φ (x 2)) ^ 2 * k (radSq x) := fun x => by
    refine energyDensity_trial hf1 hP1 heq (hAc.differentiable two_ne_zero)
      (hbc.differentiable two_ne_zero) (hφc.differentiable two_ne_zero)
      (fun z => (hΦ.differentiable (by norm_num) z).hasDerivAt) x rfl fun hA => ?_
    have hmem : radSq x ∈ Metric.closedBall s₀ δ := by
      rw [← A.tsupport_eq]
      exact subset_tsupport _ hA
    exact (hball _ hmem).2.1.ne'
  have hle : ∀ x, 4 * radSq x * (A (radSq x) * φ (x 2)) ^ 2 * k (radSq x) ≤ 0 := by
    intro x
    rcases eq_or_ne (A (radSq x)) 0 with hA | hA
    · simp [hA]
    have hmem : radSq x ∈ Metric.closedBall s₀ δ := by
      rw [← A.tsupport_eq]
      exact subset_tsupport _ hA
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by norm_num) (radSq_nonneg x)) (sq_nonneg _)) (hball _ hmem).2.2.le
  -- the displacement vanishes outside the layer and for `|z| > 2`
  have hzero : ∀ x, α (radSq x) (x 2) = 0 → ζ (radSq x) (x 2) = 0 → ξ x = 0 := by
    intro x h1 h2
    funext i
    fin_cases i <;> simp [hξ, axisymmetricDisplacement, h1, h2]
  have hlayer : ∀ x, ξ x ≠ 0 → radSq x ∈ Metric.closedBall s₀ δ := by
    intro x hx
    rw [← A.tsupport_eq]
    by_contra h
    have h' := notMem_tsupport_iff_eventuallyEq.1 h
    have h1 : A (radSq x) = 0 := h'.self_of_nhds
    have h2 : deriv A (radSq x) = 0 := by rw [h'.deriv_eq]; exact deriv_const _ _
    exact hx (hzero x (by simp [hα, h1]) (by simp [hζ, hb, hcA, h1, h2]))
  have hheight : ∀ x, ξ x ≠ 0 → x 2 ∈ Metric.closedBall (0 : ℝ) 2 := by
    intro x hx
    rw [show Metric.closedBall (0 : ℝ) 2 = tsupport Φ from Φ.tsupport_eq.symm]
    by_contra h
    have h' := notMem_tsupport_iff_eventuallyEq.1 h
    have h1 : Φ (x 2) = 0 := h'.self_of_nhds
    have h2 : φ (x 2) = 0 := by rw [hφ, h'.deriv_eq]; exact deriv_const _ _
    exact hx (hzero x (by simp [hα, h2]) (by simp [hζ, h1]))
  have hξs : HasCompactSupport ξ := by
    refine HasCompactSupport.intro (isCompact_tube (s₀ + δ) 2) fun x hx => ?_
    by_contra hne
    have h1 := hlayer x hne
    have h2 := hheight x hne
    rw [Metric.mem_closedBall, Real.dist_eq] at h1
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h2
    exact hx ⟨by linarith [le_abs_self (radSq x - s₀)], h2⟩
  have hsub : tsupport ξ ⊆ radSq ⁻¹' Metric.closedBall s₀ δ :=
    closure_minimal hlayer
      (Metric.isClosed_closedBall.preimage (contDiff_radSq (n := 0)).continuous)
  refine ⟨ξ, hξc, hξs, fun x hx => (hballU _ (hsub hx)).2, ?_⟩
  -- the energy is negative
  obtain ⟨z₀, hz₀⟩ : ∃ z, φ z ≠ 0 := by
    by_contra h
    push Not at h
    have := is_const_of_deriv_eq_zero (hΦ.differentiable (by norm_num)) h 0 3
    rw [Φ.one_of_mem_closedBall (by simp [Φ]), Φ.zero_of_le_dist (by norm_num [Φ])] at this
    exact one_ne_zero this
  set x₀ : Fin 3 → ℝ := ![√s₀, 0, z₀] with hx₀
  have hr : radSq x₀ = s₀ := by simp [radSq, hx₀, Real.sq_sqrt hs₀.le]
  have hcont : Continuous (energyDensity γ (pinchPressure P) (pinchField f fun _ => 0) ξ ξ) :=
    continuous_energyDensity (hP1.comp contDiff_radSq) (contDiff_pinchField hf contDiff_const)
      (hξc.of_le one_le_two) (hξc.of_le one_le_two)
  have hint := integrable_energyDensity (γ := γ) (p := pinchPressure P)
    (B := pinchField f fun _ => 0) (ξ := ξ) (η := ξ) (hP1.comp contDiff_radSq)
    (contDiff_pinchField hf contDiff_const) (hξc.of_le one_le_two) (hξc.of_le one_le_two) hξs
  have hpos : 0 < ∫ x, -energyDensity γ (pinchPressure P) (pinchField f fun _ => 0) ξ ξ x := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := x₀) hcont.neg hint.neg
      (fun x => ?_) ?_
    · rw [Pi.zero_apply, hdens]
      exact neg_nonneg.2 (hle x)
    · rw [hdens, hr, A.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hδ).le),
        one_mul, show x₀ 2 = z₀ from rfl]
      refine neg_ne_zero.2 (mul_neg_of_pos_of_neg ?_ ?_).ne
      · exact mul_pos (mul_pos (by norm_num) hs₀) (sq_pos_of_ne_zero hz₀)
      · exact (hball s₀ (Metric.mem_closedBall_self hδ.le)).2.2
  rw [integral_neg, neg_pos] at hpos
  exact div_neg_of_neg_of_pos hpos two_pos

/-- **Kadomtsev's form of the criterion**: with `p = P(r²)`, `d ln p/d ln r = 2 s P'/P` and
`β = 2p/B_θ² = 2P/(s f²)`, the condition `P' + γP f²/(γP + s f²) ≥ 0` reads
`-d ln p/d ln r ≤ 4γ/(2 + γβ)`. -/
theorem kadomtsev_iff (hγ : 0 ≤ γ) {s p p' a : ℝ} (hs : 0 < s) (hp : 0 < p) (ha : a ≠ 0) :
    0 ≤ p' + γ * p * a ^ 2 / (γ * p + s * a ^ 2)
      ↔ -(2 * s * p' / p) ≤ 4 * γ / (2 + γ * (2 * p / (s * a ^ 2))) := by
  have hb : 0 < s * a ^ 2 := mul_pos hs (sq_pos_of_ne_zero ha)
  have hd : 0 < γ * p + s * a ^ 2 := add_pos_of_nonneg_of_pos (mul_nonneg hγ hp.le) hb
  have hk : 0 < 2 * s / p := div_pos (mul_pos two_pos hs) hp
  have e : 4 * γ / (2 + γ * (2 * p / (s * a ^ 2)))
      = 2 * s / p * (γ * p * a ^ 2 / (γ * p + s * a ^ 2)) := by
    have := hb.ne'
    have := hd.ne'
    have := hp.ne'
    have := hs.ne'
    have h2 : 2 + γ * (2 * p / (s * a ^ 2)) = 2 * (γ * p + s * a ^ 2) / (s * a ^ 2) := by
      field_simp
      ring
    rw [h2]
    field_simp
    ring
  rw [e, show -(2 * s * p' / p) = 2 * s / p * -p' by ring, mul_le_mul_iff_right₀ hk,
    neg_le_iff_add_nonneg']

/-- **The criterion fails in every column with a boundary**: if the pressure is positive at some
radius and zero further out, then `P' + γP f²/(γP + s f²) < 0` somewhere in between. -/
theorem exists_not_kadomtsev_of_pressure_edge (hP : Differentiable ℝ P) (hγ : 0 < γ)
    {s₁ S : ℝ} (hs₁ : 0 < s₁) (h1S : s₁ ≤ S) (h1 : 0 < P s₁) (hS : P S = 0) :
    ∃ s, s₁ ≤ s ∧ s ≤ S ∧ 0 < P s ∧
      deriv P s + γ * P s * f s ^ 2 / (γ * P s + s * f s ^ 2) < 0 := by
  by_contra hc
  push Not at hc
  -- the first zero of the pressure after `s₁`
  set Z := Icc s₁ S ∩ {s | P s ≤ 0} with hZ
  have hZc : IsCompact Z := isCompact_Icc.inter_right (isClosed_le hP.continuous continuous_const)
  obtain ⟨s₂, ⟨hs₂, hP2⟩, hmin⟩ := hZc.exists_isLeast ⟨S, ⟨h1S, le_rfl⟩, hS.le⟩
  have hpos : ∀ s, s₁ ≤ s → s < s₂ → 0 < P s := by
    intro s h h'
    by_contra hn
    exact h'.not_ge (hmin ⟨⟨h, h'.le.trans hs₂.2⟩, not_lt.1 hn⟩)
  -- `P s^γ` does not decrease up to there
  have hmono : MonotoneOn (fun s => P s * s ^ γ) (Icc s₁ s₂) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s₁ s₂)
      (f' := fun s => deriv P s * s ^ γ + P s * (γ * s ^ (γ - 1)))
      (hP.continuous.continuousOn.mul (continuousOn_id.rpow_const fun _ _ => Or.inr hγ.le))
      (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Icc] at hs
      exact ((hP s).hasDerivAt.mul (Real.hasDerivAt_rpow_const
        (Or.inl (hs₁.trans hs.1).ne'))).hasDerivWithinAt
    rw [interior_Icc] at hs
    have hs0 : 0 < s := hs₁.trans hs.1
    have hp := hpos s hs.1.le hs.2
    have hcrit := hc s hs.1.le (hs.2.le.trans hs₂.2) hp
    have hd : 0 < γ * P s + s * f s ^ 2 :=
      add_pos_of_pos_of_nonneg (mul_pos hγ hp) (mul_nonneg hs0.le (sq_nonneg _))
    have hb : γ * P s * f s ^ 2 / (γ * P s + s * f s ^ 2) ≤ γ * P s / s := by
      rw [div_le_div_iff₀ hd hs0]
      have := mul_nonneg (mul_nonneg hγ.le hp.le) (mul_nonneg hγ.le hp.le)
      linear_combination this
    have hk : 0 ≤ deriv P s + γ * P s / s := hcrit.trans (by linarith)
    have e : deriv P s * s ^ γ + P s * (γ * s ^ (γ - 1))
        = (deriv P s + γ * P s / s) * s ^ γ := by
      rw [Real.rpow_sub_one hs0.ne']
      ring
    rw [e]
    exact mul_nonneg hk (Real.rpow_nonneg hs0.le _)
  have := hmono (left_mem_Icc.2 hs₂.1) (right_mem_Icc.2 hs₂.1) hs₂.1
  exact (mul_pos h1 (Real.rpow_pos_of_pos hs₁ γ)).not_ge
    (this.trans (mul_nonpos_of_nonpos_of_nonneg hP2 (Real.rpow_nonneg (hs₁.le.trans hs₂.1) _)))

/-- **Every column held by its own current, with a boundary, is unstable**: if the pressure is
positive at some radius and zero further out, some displacement with compact support inside the
column, where the pressure is positive, has `W < 0`.
By `IsLinearMotion.exponential_growth` the motion that starts there grows exponentially. -/
theorem exists_unstable_displacement_of_pressure_edge (hf : ContDiff ℝ 2 f)
    (hP : ContDiff ℝ 2 P)
    (heq : IsStaticEquilibrium (pinchPressure P) (pinchField f fun _ => 0)) (hγ : 0 < γ)
    {s₁ S : ℝ} (hs₁ : 0 < s₁) (h1S : s₁ ≤ S) (h1 : 0 < P s₁) (hS : P S = 0) :
    ∃ ξ : (Fin 3 → ℝ) → Fin 3 → ℝ, ContDiff ℝ 2 ξ ∧ HasCompactSupport ξ ∧
      (∀ x ∈ tsupport ξ, radSq x < S ∧ 0 < P (radSq x)) ∧
      potentialEnergy γ (pinchPressure P) (pinchField f fun _ => 0) ξ < 0 := by
  obtain ⟨s, h, h', hp, hc⟩ := exists_not_kadomtsev_of_pressure_edge (f := f)
    (hP.differentiable two_ne_zero) hγ hs₁ h1S h1 hS
  have hs : 0 < s := hs₁.trans_le h
  exact exists_potentialEnergy_neg_of_not_kadomtsev hf hP heq hs
    (add_pos_of_pos_of_nonneg (mul_pos hγ hp) (mul_nonneg hs.le (sq_nonneg _))) hc
    ((eventually_lt_nhds (h'.lt_of_ne fun e => hp.ne' (e ▸ hS))).and
      (hP.continuous.continuousAt.eventually_const_lt hp))

/-- The column with a uniform current `J ≠ 0` and `p = (J²/4)(a² - r²)` is unstable, by a
displacement inside the radius `a`. -/
theorem exists_unstable_displacement_uniformCurrent {J a : ℝ} (hγ : 0 < γ) (hJ : J ≠ 0)
    (ha : a ≠ 0) :
    ∃ ξ : (Fin 3 → ℝ) → Fin 3 → ℝ, ContDiff ℝ 2 ξ ∧ HasCompactSupport ξ ∧
      (∀ x ∈ tsupport ξ, radSq x < a ^ 2) ∧
      potentialEnergy γ (pinchPressure fun s => J ^ 2 / 4 * (a ^ 2 - s))
        (pinchField (fun _ => J / 2) fun _ => 0) ξ < 0 := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  obtain ⟨ξ, h1, h2, h3, h4⟩ := exists_unstable_displacement_of_pressure_edge
    (P := fun s => J ^ 2 / 4 * (a ^ 2 - s)) contDiff_const
    (contDiff_const.mul (contDiff_const.sub contDiff_id))
    (isStaticEquilibrium_uniformCurrent J a 0) hγ (s₁ := a ^ 2 / 2) (S := a ^ 2)
    (half_pos ha2) (half_le_self ha2.le)
    (mul_pos (div_pos (sq_pos_of_ne_zero hJ) (by norm_num)) (by linarith))
    (by rw [sub_self, mul_zero])
  exact ⟨ξ, h1, h2, fun x hx => (h3 x hx).1, h4⟩

end PhysicsMath.PlasmaPhysics
