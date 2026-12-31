module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.GlobalFlow

/-!
# The largest energy of a cyclotron (Bethe and Rose)

The frequency of revolution `qB/(γm)` falls as the particle gains energy, while the frequency of
the voltage `V` is fixed; it matches at `γ = γ₀`. Per turn the particle gains `2qV cos φ` in
kinetic energy `T` and its phase slips by `2π(γ/γ₀ - 1)`. With the number of turns `N` as a
continuous variable, `d(sin φ)/dT = (π/qV)(γ/γ₀ - 1)`. From rest the energy can never exceed
`2T₀`, where `T₀ = m(γ₀ - 1)` with `T₀² = 4qVmγ₀/π`, whatever `γ₀` and the first phase; energies
arbitrarily close to it are reached. For small voltages `2T₀ ≈ 4√(qVm/π)`, `22 MeV` for protons
with `100 kV`.

Whether the bound itself is reached is not decided here: for `γ₀ = 1 + T₀/m`, `T = T₀` with
`sin φ = -1` is a state of rest of the two equations.

## Physical assumptions
- Input: the continuous approximation of the gain and the slip per turn, a uniform magnetic
  field and two gaps (the factor two).

Units with `c = 1`.

## Main definitions
- `IsCyclotronSweep qV m γ₀ T φ`, `betheRoseEnergy qV m`

## Main results
- `IsCyclotronSweep.sin_phase_eq`
- `IsCyclotronSweep.le_two_mul_betheRose`, `exists_cyclotronSweep_gt`
- `tendsto_two_mul_betheRose`, `betheRose_proton`

## References
- H. A. Bethe, M. E. Rose, *The Maximum Energy Obtainable from the Cyclotron*, Phys. Rev. **52**,
  1254 (1937), doi 10.1103/PhysRev.52.1254.2
-/

@[expose] public section

open Real Set Filter
open scoped Topology NNReal

namespace PhysicsMath.Electromagnetism.ParticleBeams

open PhysicsMath.Mathematics

/-- The kinetic energy `T` and the phase `φ` as functions of the number of turns. -/
structure IsCyclotronSweep (qV m γ₀ : ℝ) (T φ : ℝ → ℝ) : Prop where
  /-- The gain per turn at two gaps. -/
  hasDerivAt_energy : ∀ N, HasDerivAt T (2 * qV * cos (φ N)) N
  /-- The slip of the phase per turn, `γ = 1 + T/m`. -/
  hasDerivAt_phase : ∀ N, HasDerivAt φ (2 * π * ((1 + T N / m) / γ₀ - 1)) N

/-- The energy `T₀`, the positive root of `πT₀² = 4qV (m + T₀)`. -/
noncomputable def betheRoseEnergy (qV m : ℝ) : ℝ :=
  m * ((4 * qV / (π * m) + √((4 * qV / (π * m)) ^ 2 + 4 * (4 * qV / (π * m)))) / 2)

variable {qV m γ₀ : ℝ} {T φ : ℝ → ℝ}

theorem betheRoseEnergy_pos (hq : 0 < qV) (hm : 0 < m) : 0 < betheRoseEnergy qV m := by
  rw [betheRoseEnergy]
  have : 0 < 4 * qV / (π * m) := by positivity
  positivity

/-- `πT₀² = 4qV (m + T₀)`, i.e. `T₀² = 4qVmγ₀/π` with `T₀ = m(γ₀ - 1)`. -/
theorem betheRoseEnergy_eq (hq : 0 < qV) (hm : 0 < m) :
    π * betheRoseEnergy qV m ^ 2 = 4 * qV * (m + betheRoseEnergy qV m) := by
  set b := 4 * qV / (π * m) with hb
  have hb0 : 0 < b := by positivity
  have hs : √(b ^ 2 + 4 * b) ^ 2 = b ^ 2 + 4 * b := sq_sqrt (by positivity)
  have hx : ((b + √(b ^ 2 + 4 * b)) / 2) ^ 2 = b * ((b + √(b ^ 2 + 4 * b)) / 2) + b := by
    linear_combination hs / 4
  have h4 : π * m * b = 4 * qV := by
    rw [hb]
    field_simp
  rw [betheRoseEnergy, ← hb]
  generalize (b + √(b ^ 2 + 4 * b)) / 2 = x at hx ⊢
  linear_combination π * m ^ 2 * hx + (m * x + m) * h4

private theorem lt_betheRose_iff (hq : 0 < qV) (hm : 0 < m) {τ : ℝ} (hτ : 0 ≤ τ) :
    betheRoseEnergy qV m < τ ↔ 4 * qV * (m + τ) < π * τ ^ 2 := by
  have h0 := betheRoseEnergy_pos hq hm
  have he := betheRoseEnergy_eq hq hm
  set t := betheRoseEnergy qV m
  have hπt : 4 * qV < π * t := by
    refine lt_of_mul_lt_mul_right ?_ h0.le
    have := mul_pos hq hm
    nlinarith
  have key : π * τ ^ 2 - 4 * qV * (m + τ) = (τ - t) * (π * (τ + t) - 4 * qV) := by
    linear_combination he
  have hpos : 0 < π * (τ + t) - 4 * qV := by
    have := mul_nonneg pi_pos.le hτ
    nlinarith
  rw [← sub_pos (b := 4 * qV * (m + τ)), key, mul_pos_iff_of_pos_right hpos, sub_pos]

/-- **The first integral**: `d(sin φ)/dT = (π/qV)(γ/γ₀ - 1)`, integrated. -/
theorem IsCyclotronSweep.sin_phase_eq (h : IsCyclotronSweep qV m γ₀ T φ) (hq : qV ≠ 0)
    (hm : m ≠ 0) (hγ : γ₀ ≠ 0) (N : ℝ) :
    sin (φ N) - π / (2 * qV * m * γ₀) * (T N ^ 2 - 2 * T N * (m * (γ₀ - 1)))
      = sin (φ 0) - π / (2 * qV * m * γ₀) * (T 0 ^ 2 - 2 * T 0 * (m * (γ₀ - 1))) := by
  have hd : ∀ N, HasDerivAt
      (fun N => sin (φ N) - π / (2 * qV * m * γ₀) * (T N ^ 2 - 2 * T N * (m * (γ₀ - 1)))) 0 N := by
    intro N
    have hT := h.hasDerivAt_energy N
    refine ((h.hasDerivAt_phase N).sin.sub
      (((hT.pow 2).sub ((hT.const_mul 2).mul_const _)).const_mul _)).congr_deriv ?_
    field_simp
    push_cast
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) N 0

/-- From rest: `sin φ = sin φ(0) + (π/2qVmγ₀)(T² - 2TT₀₀)` with `T₀₀ = m(γ₀ - 1)`. -/
theorem IsCyclotronSweep.sin_phase_of_rest (h : IsCyclotronSweep qV m γ₀ T φ) (hq : qV ≠ 0)
    (hm : m ≠ 0) (hγ : γ₀ ≠ 0) (h0 : T 0 = 0) (N : ℝ) :
    sin (φ N) = sin (φ 0) + π / (2 * qV * m * γ₀) * (T N ^ 2 - 2 * T N * (m * (γ₀ - 1))) := by
  have e := h.sin_phase_eq hq hm hγ N
  rw [h0, zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero, mul_zero, sub_zero] at e
  linear_combination e

/-- The algebra of the bound: if `-1 ≤ s + K(τ² - 2τa) ≤ 1` for all `0 ≤ τ ≤ T`, then
`T ≤ 2T₀`. -/
private theorem le_of_forall_mem (hq : 0 < qV) (hm : 0 < m) (hγ : 0 < γ₀) {s T₁ : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) (hT : 0 ≤ T₁)
    (h : ∀ τ ∈ Icc 0 T₁, s + π / (2 * qV * m * γ₀) * (τ ^ 2 - 2 * τ * (m * (γ₀ - 1)))
      ∈ Icc (-1 : ℝ) 1) : T₁ ≤ 2 * betheRoseEnergy qV m := by
  set t := betheRoseEnergy qV m with ht
  set a := m * (γ₀ - 1) with ha
  set K := π / (2 * qV * m * γ₀) with hK
  have ht0 : 0 < t := betheRoseEnergy_pos hq hm
  have he : π * t ^ 2 = 4 * qV * (m + t) := betheRoseEnergy_eq hq hm
  have hK0 : 0 < K := by positivity
  have hKγ : K * (2 * qV * (m + a)) = π := by
    rw [hK, ha]
    field_simp
    ring
  have hma : 0 < m + a := by
    rw [ha]
    have := mul_pos hm hγ
    linarith
  obtain ⟨hs1, hs2⟩ := hs
  have hup := (h T₁ ⟨hT, le_rfl⟩).2
  have hlow := (h T₁ ⟨hT, le_rfl⟩).1
  rcases le_or_gt a t with hat | hat
  · have h2K : 2 ≤ K * t ^ 2 := by
      have h1 : K * (2 * qV * (m + a)) ≤ K * (2 * qV * (m + t)) := by
        have := mul_pos hK0 hq
        nlinarith
      have h2 : π * 2 ≤ π * (K * t ^ 2) := by
        rw [show π * (K * t ^ 2) = K * (π * t ^ 2) by ring, he]
        nlinarith
      exact le_of_mul_le_mul_left h2 pi_pos
    rcases le_or_gt a 0 with ha0 | ha0
    · have h1 : K * T₁ ^ 2 ≤ K * t ^ 2 := by
        have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hK0.le hT) ha0
        nlinarith
      have := (sq_le_sq₀ hT ht0.le).1 (le_of_mul_le_mul_left h1 hK0)
      linarith
    rcases le_or_gt a T₁ with haT | haT
    · have hmin := (h a ⟨ha0.le, haT⟩).1
      have h1 : K * (T₁ - a) ^ 2 ≤ K * t ^ 2 := by nlinarith
      have := abs_le_abs_of_nonneg (sub_nonneg.2 haT)
        ((sq_le_sq₀ (sub_nonneg.2 haT) ht0.le).1 (le_of_mul_le_mul_left h1 hK0))
      linarith [abs_of_nonneg (sub_nonneg.2 haT), abs_of_nonneg ht0.le]
    · linarith
  · have ha0 : 0 < a := ht0.trans hat
    have h2K : 2 < K * a ^ 2 := by
      have h1 := (lt_betheRose_iff hq hm ha0.le).1 hat
      have h2 : π * 2 < π * (K * a ^ 2) := by
        rw [show π * (K * a ^ 2) = K * (π * a ^ 2) by ring]
        have := mul_lt_mul_of_pos_left h1 hK0
        nlinarith
      exact lt_of_mul_lt_mul_left h2 pi_pos.le
    have hTa : T₁ < a := by
      refine lt_of_not_ge fun hc => ?_
      have hmin := (h a ⟨ha0.le, hc⟩).1
      nlinarith
    have h1 : K * T₁ * a ≤ 2 := by
      have := mul_nonneg (mul_nonneg hK0.le hT) (sub_nonneg.2 hTa.le)
      nlinarith
    have h2 : π * T₁ * a ≤ 4 * qV * (m + a) := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * qV * (m + a))
      linear_combination this - (T₁ * a) * hKγ
    have h3 : (π * T₁) * a ≤ (π * t) * a := by
      have h4 : (4 * qV * (m + a)) * t ≤ (π * t ^ 2) * a := by
        rw [he]
        have := mul_nonneg (mul_nonneg hq.le hm.le) (sub_nonneg.2 hat.le)
        nlinarith
      have h5 : 4 * qV * (m + a) ≤ π * t * a :=
        le_of_mul_le_mul_right (h4.trans_eq (by ring)) ht0
      linarith
    have := le_of_mul_le_mul_left (le_of_mul_le_mul_right h3 ha0) pi_pos
    linarith

/-- **The limit of the cyclotron**: from rest the energy never exceeds `2T₀`, for any `γ₀ > 0`
and any phase at the start. -/
theorem IsCyclotronSweep.le_two_mul_betheRose (h : IsCyclotronSweep qV m γ₀ T φ) (hq : 0 < qV)
    (hm : 0 < m) (hγ : 0 < γ₀) (h0 : T 0 = 0) {N : ℝ} (hN : 0 ≤ N) :
    T N ≤ 2 * betheRoseEnergy qV m := by
  rcases le_or_gt (T N) 0 with hT | hT
  · linarith [betheRoseEnergy_pos hq hm]
  refine le_of_forall_mem hq hm hγ (s := sin (φ 0)) ⟨neg_one_le_sin _, sin_le_one _⟩ hT.le
    fun τ hτ => ?_
  have hc : ContinuousOn T (Icc 0 N) := fun x _ =>
    (h.hasDerivAt_energy x).continuousAt.continuousWithinAt
  obtain ⟨M, -, hM⟩ := intermediate_value_Icc hN hc (h0.symm ▸ hτ)
  rw [← hM, ← h.sin_phase_of_rest hq.ne' hm.ne' hγ.ne' h0]
  exact ⟨neg_one_le_sin _, sin_le_one _⟩

/-- The equations of the sweep have solutions for all initial values. -/
theorem exists_isCyclotronSweep (qV m γ₀ T₁ φ₁ : ℝ) :
    ∃ T φ : ℝ → ℝ, IsCyclotronSweep qV m γ₀ T φ ∧ T 0 = T₁ ∧ φ 0 = φ₁ := by
  set b : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ p =>
    (2 * qV * cos p.2, 2 * π * ((1 + p.1 / m) / γ₀ - 1)) with hb
  have h1 : LipschitzWith (‖2 * qV‖₊ * (1 * 1)) fun p : ℝ × ℝ => 2 * qV * cos p.2 :=
    (lipschitzWith_smul (2 * qV)).comp (lipschitzWith_cos.comp LipschitzWith.prod_snd)
  have h2 : LipschitzWith (‖2 * π / (m * γ₀)‖₊ * 1)
      fun p : ℝ × ℝ => 2 * π * ((1 + p.1 / m) / γ₀ - 1) := by
    have e : (fun p : ℝ × ℝ => 2 * π * ((1 + p.1 / m) / γ₀ - 1))
        = fun p => 2 * π / (m * γ₀) * p.1 + 2 * π * (1 / γ₀ - 1) := by
      funext p
      ring
    rw [e]
    refine LipschitzWith.of_dist_le_mul fun p r => ?_
    rw [dist_add_right]
    exact ((lipschitzWith_smul (2 * π / (m * γ₀))).comp LipschitzWith.prod_fst).dist_le_mul p r
  obtain ⟨Z, -, h0, hZ⟩ := exists_isTame_flow (b := b) (by
    refine Continuous.prodMk ?_ ?_ <;> fun_prop) fun _ => h1.prodMk h2
  have hd := hZ (T₁, φ₁)
  refine ⟨fun N => (Z N (T₁, φ₁)).1, fun N => (Z N (T₁, φ₁)).2, ⟨fun N => ?_, fun N => ?_⟩,
    by simp [h0], by simp [h0]⟩
  · have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt N (hd N)
    simpa [hb, Function.comp_def] using h
  · have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt N (hd N)
    simpa [hb, Function.comp_def] using h

private theorem IsCyclotronSweep.continuous_energy (h : IsCyclotronSweep qV m γ₀ T φ) :
    Continuous T :=
  continuous_iff_continuousAt.2 fun N => (h.hasDerivAt_energy N).continuousAt

private theorem IsCyclotronSweep.continuous_phase (h : IsCyclotronSweep qV m γ₀ T φ) :
    Continuous φ :=
  continuous_iff_continuousAt.2 fun N => (h.hasDerivAt_phase N).continuousAt

/-- The energy grows while the particle crosses the gap at an accelerating phase. -/
private theorem IsCyclotronSweep.strictMonoOn_energy (h : IsCyclotronSweep qV m γ₀ T φ)
    (hq : 0 < qV) (M : ℝ) (hM : ∀ x ∈ Ioo 0 M, 0 < cos (φ x)) : StrictMonoOn T (Icc 0 M) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 M) h.continuous_energy.continuousOn
    (fun x _ => (h.hasDerivAt_energy x).hasDerivWithinAt)
    fun x hx => by
      rw [interior_Icc] at hx
      exact mul_pos (mul_pos two_pos hq) (hM x hx)

/-- A sweep that starts at rest at the phase `π/2`, with the frequency above that of the particle
at rest, moves into the accelerating phases at once. -/
private theorem IsCyclotronSweep.exists_cos_phase_pos_start (h : IsCyclotronSweep qV m γ₀ T φ)
    (hγ : 1 < γ₀) (h0 : T 0 = 0) (hφ : φ 0 = π / 2) :
    ∃ δ, 0 < δ ∧ ∀ x ∈ Ioc 0 δ, 0 < cos (φ x) := by
  have hγ0 : 0 < γ₀ := by linarith
  have hd : HasDerivAt (fun N => cos (φ N)) (-(2 * π * (1 / γ₀ - 1))) 0 := by
    refine (h.hasDerivAt_phase 0).cos.congr_deriv ?_
    rw [hφ, sin_pi_div_two, h0, zero_div, add_zero]
    ring
  have hpos : 0 < -(2 * π * (1 / γ₀ - 1)) := by
    have : 1 / γ₀ < 1 := (div_lt_one hγ0).2 hγ
    have := mul_neg_of_pos_of_neg two_pi_pos (sub_neg.2 this)
    linarith
  have hev := hd.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  refine ⟨u, hu, fun x hx => ?_⟩
  have h1 := hsub hx
  simp only [mem_ofPred_eq, zero_add, smul_eq_mul, hφ, cos_pi_div_two, sub_zero] at h1
  exact pos_of_mul_pos_right h1 (inv_nonneg.2 hx.1.le)

/-- If the energy stays below `2m(γ₀ - 1) - η`, the particle never loses the accelerating
phase. -/
private theorem IsCyclotronSweep.cos_phase_pos (h : IsCyclotronSweep qV m γ₀ T φ) (hq : 0 < qV)
    (hm : 0 < m) (hγ : 1 < γ₀) (h0 : T 0 = 0) (hφ : φ 0 = π / 2)
    (hsub : π / (2 * qV * m * γ₀) * (m * (γ₀ - 1)) ^ 2 < 2) {η : ℝ} (hη : 0 < η)
    (hc : ∀ N, 0 ≤ N → T N ≤ 2 * (m * (γ₀ - 1)) - η) : ∀ N, 0 < N → 0 < cos (φ N) := by
  set a := m * (γ₀ - 1) with ha
  set K := π / (2 * qV * m * γ₀) with hK
  have hγ0 : 0 < γ₀ := by linarith
  have hK0 : 0 < K := by positivity
  have hsin : ∀ N, sin (φ N) = 1 + K * (T N ^ 2 - 2 * T N * a) := fun N => by
    rw [h.sin_phase_of_rest hq.ne' hm.ne' hγ0.ne' h0, hφ, sin_pi_div_two]
  have hcc : Continuous fun N => cos (φ N) := continuous_cos.comp h.continuous_phase
  have mono := h.strictMonoOn_energy hq
  -- at the start the phase falls below `π/2`
  obtain ⟨δ, hδ0, hδ⟩ := h.exists_cos_phase_pos_start hγ h0 hφ
  have hTδ : 0 < T δ := by
    have := mono δ (fun x hx => hδ x ⟨hx.1, hx.2.le⟩) (left_mem_Icc.2 hδ0.le)
      (right_mem_Icc.2 hδ0.le) hδ0
    rwa [h0] at this
  -- hence `cos φ` stays positive
  intro N hN
  by_contra hneg
  set S := {x | δ ≤ x ∧ cos (φ x) ≤ 0} with hS
  have hSne : S.Nonempty :=
    ⟨N, (lt_of_not_ge fun hle => hneg (hδ N ⟨hN, hle⟩)).le, not_lt.1 hneg⟩
  have hSbdd : BddBelow S := ⟨δ, fun x hx => hx.1⟩
  have hScl : IsClosed S := isClosed_Ici.inter (isClosed_le hcc continuous_const)
  obtain ⟨h1, h2⟩ := hScl.csInf_mem hSne hSbdd
  set N₁ := sInf S
  have hbefore : ∀ x ∈ Ioo 0 N₁, 0 < cos (φ x) := by
    intro x hx
    rcases le_or_gt x δ with hxd | hxd
    · exact hδ x ⟨hx.1, hxd⟩
    · exact lt_of_not_ge fun hle => hx.2.not_ge (csInf_le hSbdd ⟨hxd.le, hle⟩)
  have hδN : δ < N₁ := lt_of_le_of_ne h1 fun e => h2.not_gt (hδ N₁ ⟨e ▸ hδ0, e ▸ le_rfl⟩)
  have hzero : cos (φ N₁) = 0 := by
    refine le_antisymm h2 ?_
    have hsub : Ioo 0 N₁ ⊆ {x | 0 ≤ cos (φ x)} := fun x hx => (hbefore x hx).le
    have := closure_minimal hsub (isClosed_le continuous_const hcc)
    rw [closure_Ioo (hδ0.trans hδN).ne] at this
    exact this (right_mem_Icc.2 (hδ0.trans hδN).le)
  have hTN : T δ < T N₁ :=
    mono N₁ hbefore ⟨hδ0.le, hδN.le⟩ (right_mem_Icc.2 (hδ0.trans hδN).le) hδN
  have hsq : sin (φ N₁) ^ 2 = 1 := by
    have := sin_sq_add_cos_sq (φ N₁)
    rw [hzero] at this
    linear_combination this
  have hTa := hc N₁ (hδ0.trans hδN).le
  have hlt : sin (φ N₁) < 1 := by
    rw [hsin]
    have := mul_pos (mul_pos hK0 (hTδ.trans hTN)) (show 0 < 2 * a - T N₁ by linarith)
    nlinarith
  have hgt : -1 < sin (φ N₁) := by
    rw [hsin]
    have := mul_nonneg hK0.le (sq_nonneg (T N₁ - a))
    nlinarith
  exact hsq.not_lt ((sq_lt_one_iff_abs_lt_one _).2 (abs_lt.2 ⟨hgt, hlt⟩))

/-- For `γ₀` below the critical value and the start at `φ = π/2`, the energy comes arbitrarily
close to `2m(γ₀ - 1)`. -/
private theorem IsCyclotronSweep.exists_gt (h : IsCyclotronSweep qV m γ₀ T φ) (hq : 0 < qV)
    (hm : 0 < m) (hγ : 1 < γ₀) (h0 : T 0 = 0) (hφ : φ 0 = π / 2)
    (hsub : π / (2 * qV * m * γ₀) * (m * (γ₀ - 1)) ^ 2 < 2) {η : ℝ} (hη : 0 < η) :
    ∃ N, 0 ≤ N ∧ 2 * (m * (γ₀ - 1)) - η < T N := by
  set a := m * (γ₀ - 1) with ha
  set K := π / (2 * qV * m * γ₀) with hK
  have hγ0 : 0 < γ₀ := by linarith
  have ha0 : 0 < a := mul_pos hm (by linarith)
  have hK0 : 0 < K := by positivity
  have hsin : ∀ N, sin (φ N) = 1 + K * (T N ^ 2 - 2 * T N * a) := fun N => by
    rw [h.sin_phase_of_rest hq.ne' hm.ne' hγ0.ne' h0, hφ, sin_pi_div_two]
  by_contra hc
  push Not at hc
  have hTc := h.continuous_energy
  have mono := h.strictMonoOn_energy hq
  have hcos := h.cos_phase_pos hq hm hγ h0 hφ hsub hη hc
  -- then the gain per turn is bounded below
  have hT1 : 0 < T 1 := by
    have := mono 1 (fun x hx => hcos x hx.1) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) zero_lt_one
    rwa [h0] at this
  set d := min (K * T 1 * η) (2 - K * a ^ 2) with hd
  have hd0 : 0 < d := lt_min (mul_pos (mul_pos hK0 hT1) hη) (by linarith)
  have hd1 : d ≤ 1 := by
    have h1 := min_le_right (K * T 1 * η) (2 - K * a ^ 2)
    have h2 := neg_one_le_sin (φ 1)
    have h3 := min_le_left (K * T 1 * η) (2 - K * a ^ 2)
    have h4 : K * T 1 * η ≤ K * T 1 * (2 * a - T 1) :=
      mul_le_mul_of_nonneg_left (by linarith [hc 1 zero_le_one]) (mul_pos hK0 hT1).le
    have h5 : K * T 1 * (2 * a - T 1) ≤ K * a ^ 2 := by
      have := mul_nonneg hK0.le (sq_nonneg (T 1 - a))
      nlinarith
    rcases le_total (K * a ^ 2) 1 with h | h <;> linarith
  have hlow : ∀ N, 1 ≤ N → d ≤ cos (φ N) := by
    intro N hN
    have hTN : T 1 ≤ T N := (mono N (fun x hx => hcos x hx.1)).monotoneOn
      ⟨zero_le_one, hN⟩ (right_mem_Icc.2 (zero_le_one.trans hN)) hN
    have hTa := hc N (zero_le_one.trans hN)
    have hup : sin (φ N) ≤ 1 - d := by
      have h1 : K * T 1 * η ≤ K * T N * (2 * a - T N) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTN hK0.le) (by linarith) hη.le
          (mul_nonneg hK0.le (hT1.le.trans hTN))
      have h2 := min_le_left (K * T 1 * η) (2 - K * a ^ 2)
      rw [hsin]
      nlinarith
    have hdn : -1 + d ≤ sin (φ N) := by
      have h1 := min_le_right (K * T 1 * η) (2 - K * a ^ 2)
      have := mul_nonneg hK0.le (sq_nonneg (T N - a))
      rw [hsin]
      nlinarith
    have hsq : d ^ 2 ≤ cos (φ N) ^ 2 := by
      have h1 := sin_sq_add_cos_sq (φ N)
      have h2 := mul_nonneg (sub_nonneg.2 hup) (sub_nonneg.2 hdn)
      nlinarith
    exact (sq_le_sq₀ hd0.le (hcos N (zero_lt_one.trans_le hN)).le).1 hsq
  set N := 1 + (2 * a) / (2 * qV * d) with hN
  have hN1 : 1 ≤ N := le_add_of_nonneg_right (by positivity)
  have hmv := (convex_Ici (1 : ℝ)).mul_sub_le_image_sub_of_le_deriv hTc.continuousOn
    (fun x _ => (h.hasDerivAt_energy x).differentiableAt.differentiableWithinAt)
    (C := 2 * qV * d) (fun x hx => by
      rw [interior_Ici] at hx
      rw [(h.hasDerivAt_energy x).deriv]
      exact mul_le_mul_of_nonneg_left (hlow x (le_of_lt hx)) (by positivity))
    1 self_mem_Ici N hN1 hN1
  have e : 2 * qV * d * (N - 1) = 2 * a := by
    rw [hN, add_sub_cancel_left, mul_div_cancel₀]
    positivity
  have := hc N (zero_le_one.trans hN1)
  linarith

/-- **The limit is approached**: energies arbitrarily close to `2T₀` are reached from rest. -/
theorem exists_cyclotronSweep_gt (hq : 0 < qV) (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (γ₀ : ℝ) (T φ : ℝ → ℝ), 0 < γ₀ ∧ IsCyclotronSweep qV m γ₀ T φ ∧ T 0 = 0 ∧
      ∃ N, 0 ≤ N ∧ 2 * betheRoseEnergy qV m - ε < T N := by
  set t := betheRoseEnergy qV m with ht
  have ht0 : 0 < t := betheRoseEnergy_pos hq hm
  set a := max (t - ε / 4) (t / 2) with ha
  have ha0 : 0 < a := lt_of_lt_of_le (half_pos ht0) (le_max_right _ _)
  have hat : a < t := max_lt (by linarith) (by linarith)
  set γ₀ := 1 + a / m with hγ
  have hγ1 : 1 < γ₀ := lt_add_of_pos_right _ (div_pos ha0 hm)
  have hγ0 : 0 < γ₀ := by linarith
  have ea : m * (γ₀ - 1) = a := by
    rw [hγ, add_sub_cancel_left, mul_div_cancel₀ _ hm.ne']
  obtain ⟨T, φ, h, h0, hφ⟩ := exists_isCyclotronSweep qV m γ₀ 0 (π / 2)
  have hsub : π / (2 * qV * m * γ₀) * (m * (γ₀ - 1)) ^ 2 < 2 := by
    have h1 : π * a ^ 2 < 4 * qV * (m + a) := by
      rcases lt_trichotomy (π * a ^ 2) (4 * qV * (m + a)) with h | h | h
      · exact h
      · have he := betheRoseEnergy_eq hq hm
        rw [← ht] at he
        have key : (a - t) * (π * (a + t) - 4 * qV) = 0 := by linear_combination h - he
        have hπt : 4 * qV < π * t := by
          refine lt_of_mul_lt_mul_right ?_ ht0.le
          have := mul_pos hq hm
          nlinarith
        have hpos : 0 < π * (a + t) - 4 * qV := by
          have := mul_pos pi_pos ha0
          nlinarith
        rcases mul_eq_zero.1 key with h | h
        · exact absurd (sub_eq_zero.1 h) hat.ne
        · exact absurd h hpos.ne'
      · exact absurd ((lt_betheRose_iff hq hm ha0.le).2 h) hat.not_gt
    have e : π / (2 * qV * m * γ₀) * a ^ 2 = π * a ^ 2 / (2 * qV * (m + a)) := by
      rw [hγ]
      field_simp
    rw [ea, e, div_lt_iff₀ (by positivity)]
    linear_combination h1
  obtain ⟨N, hN, hTN⟩ := h.exists_gt hq hm hγ1 h0 hφ hsub (half_pos hε)
  refine ⟨γ₀, T, φ, hγ0, h, h0, N, hN, lt_of_le_of_lt ?_ hTN⟩
  rw [ea]
  linarith [le_max_left (t - ε / 4) (t / 2)]

/-- **Small voltages**: `2T₀ ≈ 4√(qVm/π)`. -/
theorem tendsto_two_mul_betheRose (hm : 0 < m) :
    Tendsto (fun qV => 2 * betheRoseEnergy qV m / (4 * √(qV * m / π))) (𝓝[>] 0) (𝓝 1) := by
  have hf : Tendsto (fun qV => √(4 * qV / (π * m)) / 2 + √(4 * qV / (π * m) / 4 + 1))
      (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun qV => √(4 * qV / (π * m)) / 2 + √(4 * qV / (π * m) / 4 + 1) := by
      fun_prop
    have h := hc.tendsto 0
    simp only [mul_zero, zero_div, sqrt_zero, zero_add, sqrt_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine hf.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with qV (hq : 0 < qV)
  set b := 4 * qV / (π * m) with hb
  have hb0 : 0 < b := by positivity
  have hr : 0 < √b := sqrt_pos.2 hb0
  have hr2 : √b ^ 2 = b := sq_sqrt hb0.le
  have h1 : √(b ^ 2 + 4 * b) = √b * (2 * √(b / 4 + 1)) := by
    have h2 : (2 : ℝ) * √(b / 4 + 1) = √(b + 4) := by
      rw [show b + 4 = 2 ^ 2 * (b / 4 + 1) by ring, sqrt_mul (sq_nonneg _), sqrt_sq zero_le_two]
    rw [h2, ← sqrt_mul hb0.le]
    ring_nf
  have h3 : 4 * √(qV * m / π) = 2 * m * √b := by
    have e : qV * m / π = (m / 2) ^ 2 * b := by
      rw [hb]
      field_simp
      ring
    rw [e, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
    ring
  rw [betheRoseEnergy, ← hb, h1, h3, eq_div_iff (by positivity)]
  linear_combination m * hr2

/-- **Protons** (`m = 938.272 MeV`) with `100 kV`: the limit is `22 MeV`. -/
theorem betheRose_proton :
    21.9 < 2 * betheRoseEnergy 0.1 938.272 ∧ 2 * betheRoseEnergy 0.1 938.272 < 22.1 := by
  have hq : (0 : ℝ) < 0.1 := by norm_num
  have hm : (0 : ℝ) < 938.272 := by norm_num
  have h1 := pi_gt_d2
  have h2 := pi_lt_d2
  constructor
  · have h : ¬ betheRoseEnergy 0.1 938.272 < 10.96 := fun h => by
      have hlt : π * 10.96 ^ 2 < 4 * 0.1 * (938.272 + 10.96) := by
        have := mul_lt_mul_of_pos_right h2 (by norm_num : (0 : ℝ) < 10.96 ^ 2)
        refine this.trans (by norm_num)
      have he := betheRoseEnergy_eq hq hm
      have ht0 := betheRoseEnergy_pos hq hm
      set t := betheRoseEnergy 0.1 938.272
      have : π * t ^ 2 < π * 10.96 ^ 2 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h ht0.le two_ne_zero) pi_pos
      nlinarith
    have := not_lt.1 h
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left this zero_le_two)
  · have h : betheRoseEnergy 0.1 938.272 < 11.05 := by
      refine (lt_betheRose_iff hq hm (by norm_num)).2 (lt_trans (by norm_num)
        (mul_lt_mul_of_pos_right h1 (by norm_num : (0 : ℝ) < 11.05 ^ 2)))
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h two_pos) (by norm_num)

end PhysicsMath.Electromagnetism.ParticleBeams
