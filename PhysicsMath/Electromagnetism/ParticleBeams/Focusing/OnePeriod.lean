module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Instances.AddCircle.Real
public import PhysicsMath.Mathematics.UnimodularRecurrence

/-!
# The map over one period and its ellipse (Courant and Snyder)

A linear focusing system is described across the beam by the displacement `x` and the slope `x'`.
The map over one period (one turn of a ring, one cell of a lattice) is a `2 × 2` matrix `M` of
determinant one. If `|tr M| < 2` it can be written in a unique way as `cos μ + J sin μ` with
`J = (α, β; -γ, -α)`, `β > 0`, `βγ - α² = 1`. The quadratic form `γx² + 2αxx' + βx'²` is the same
after every period, so the states lie on an ellipse, and `|x| ≤ √(εβ)`.

## Physical assumptions
- Input that describes the system: the motion over one period is a linear map of determinant one.
  `HillEquation.lean` derives such a map from the equation `x'' + K(s) x = 0`.

## Main definitions
- `oneTurnMatrix μ α β γ`, `IsTwiss M μ α β γ`, `courantSnyderForm α β γ`

## Main results
- `existsUnique_isTwiss`: the parameters exist and are unique for `|tr M| < 2`
- `courantSnyderForm_mulVec`: the invariant
- `IsTwiss.abs_pow_mulVec_le`, `IsTwiss.exists_lt_abs_pow_mulVec`: `|x_n| ≤ √(εβ)`, and this is
  the best bound if `μ/2π` is irrational
- `exists_unbounded_of_two_lt_abs_trace`: instability for `|tr M| > 2`

## Not covered
The boundary `|tr M| = 2`.

## References
- E. D. Courant, H. S. Snyder, *Theory of the alternating-gradient synchrotron*, Ann. Phys. **3**,
  1 (1958), doi 10.1016/0003-4916(58)90012-5
-/

@[expose] public section

open Matrix Real Set

namespace PhysicsMath.Electromagnetism.ParticleBeams

open PhysicsMath.Mathematics

variable {M : Matrix (Fin 2) (Fin 2) ℝ} {μ ν α β γ : ℝ}

/-- The matrix `cos μ + J sin μ` with `J = (α, β; -γ, -α)`. -/
noncomputable def oneTurnMatrix (μ α β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos μ + α * sin μ, β * sin μ; -(γ * sin μ), cos μ - α * sin μ]

/-- `μ`, `α`, `β`, `γ` are the **Twiss parameters** of the map `M` over one period: the phase
advance and the shape of the invariant ellipse. -/
structure IsTwiss (M : Matrix (Fin 2) (Fin 2) ℝ) (μ α β γ : ℝ) : Prop where
  /-- The amplitude function is positive. -/
  pos : 0 < β
  /-- The normalization of the ellipse. -/
  normalized : β * γ - α ^ 2 = 1
  /-- The phase advance is taken between `0` and `2π`. -/
  mem : μ ∈ Ioo 0 (2 * π)
  /-- The phase advance is not `π`. -/
  sin_ne_zero : sin μ ≠ 0
  /-- The map is `cos μ + J sin μ`. -/
  eq : M = oneTurnMatrix μ α β γ

/-- The **Courant–Snyder invariant** `γx² + 2αxx' + βx'²` of the state `(x, x')`. -/
def courantSnyderForm (α β γ : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  γ * y 0 ^ 2 + 2 * α * y 0 * y 1 + β * y 1 ^ 2

theorem trace_oneTurnMatrix (μ α β γ : ℝ) : (oneTurnMatrix μ α β γ).trace = 2 * cos μ := by
  rw [oneTurnMatrix, trace_fin_two_of]
  ring

theorem det_oneTurnMatrix (h : β * γ - α ^ 2 = 1) : (oneTurnMatrix μ α β γ).det = 1 := by
  rw [oneTurnMatrix, det_fin_two_of]
  linear_combination sin μ ^ 2 * h + sin_sq_add_cos_sq μ

/-- Two maps with the same ellipse add their phases. -/
theorem oneTurnMatrix_mul (h : β * γ - α ^ 2 = 1) :
    oneTurnMatrix μ α β γ * oneTurnMatrix ν α β γ = oneTurnMatrix (μ + ν) α β γ := by
  simp only [oneTurnMatrix, cos_add, sin_add, mul_fin_two]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one]
  · linear_combination (-(sin μ * sin ν)) * h
  · ring
  · ring
  · linear_combination (-(sin μ * sin ν)) * h

theorem oneTurnMatrix_zero (α β γ : ℝ) : oneTurnMatrix 0 α β γ = 1 := by
  simp [oneTurnMatrix, one_fin_two]

/-- **De Moivre**: `n` periods advance the phase `n` times. -/
theorem oneTurnMatrix_pow (h : β * γ - α ^ 2 = 1) (n : ℕ) :
    oneTurnMatrix μ α β γ ^ n = oneTurnMatrix (n * μ) α β γ := by
  induction n with
  | zero => simp [oneTurnMatrix_zero]
  | succ n ih =>
    rw [pow_succ, ih, oneTurnMatrix_mul h]
    push_cast
    ring_nf

/-- The form is invariant under the map of one period. -/
theorem courantSnyderForm_mulVec (h : β * γ - α ^ 2 = 1) (y : Fin 2 → ℝ) :
    courantSnyderForm α β γ (oneTurnMatrix μ α β γ *ᵥ y) = courantSnyderForm α β γ y := by
  simp only [courantSnyderForm, oneTurnMatrix, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  linear_combination ((γ * y 0 ^ 2 + 2 * α * y 0 * y 1 + β * y 1 ^ 2) * sin μ ^ 2) * h
    + (γ * y 0 ^ 2 + 2 * α * y 0 * y 1 + β * y 1 ^ 2) * sin_sq_add_cos_sq μ

/-- `β (γx² + 2αxx' + βx'²) = x² + (αx + βx')²`. -/
theorem mul_courantSnyderForm (h : β * γ - α ^ 2 = 1) (y : Fin 2 → ℝ) :
    β * courantSnyderForm α β γ y = y 0 ^ 2 + (α * y 0 + β * y 1) ^ 2 := by
  rw [courantSnyderForm]
  linear_combination y 0 ^ 2 * h

theorem courantSnyderForm_nonneg (hβ : 0 < β) (h : β * γ - α ^ 2 = 1) (y : Fin 2 → ℝ) :
    0 ≤ courantSnyderForm α β γ y := by
  refine nonneg_of_mul_nonneg_right ?_ hβ
  rw [mul_courantSnyderForm h]
  positivity

/-- **The phase advance and the Courant–Snyder parameters are determined by the matrix.** -/
theorem IsTwiss.unique {μ' α' β' γ' : ℝ} (hT : IsTwiss M μ α β γ) (h : IsTwiss M μ' α' β' γ') :
    μ' = μ ∧ α' = α ∧ β' = β ∧ γ' = γ := by
  have entries : ∀ {μ α β γ : ℝ}, IsTwiss M μ α β γ →
      M 0 0 = cos μ + α * sin μ ∧ M 0 1 = β * sin μ ∧ M 1 0 = -(γ * sin μ) ∧
        M 1 1 = cos μ - α * sin μ := fun h => by simp [h.eq, oneTurnMatrix]
  obtain ⟨d00, d01, d10, d11⟩ := entries hT
  obtain ⟨e00, e01, e10, e11⟩ := entries h
  have hcos : cos μ' = cos μ := by linear_combination (d00 + d11 - e00 - e11) / 2
  have hsin : sin μ' = sin μ := by
    have hsq : sin μ' ^ 2 = sin μ ^ 2 := by rw [sin_sq, sin_sq, hcos]
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 hsq).resolve_right fun hn => ?_
    have h0 : (β' + β) * sin μ = 0 := by
      rw [hn] at e01
      linear_combination e01 - d01
    linarith [(mul_eq_zero.1 h0).resolve_right hT.sin_ne_zero, h.pos, hT.pos]
  have hμ : μ' = μ := by
    have hA : (μ' : Real.Angle) = μ := Real.Angle.cos_sin_inj hcos hsin
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hA
    have hk0 : k = 0 := by
      have h3 : (k : ℝ) < 1 := by
        have : 2 * π * k < 2 * π * 1 := by linarith [h.mem.2, hT.mem.1]
        exact lt_of_mul_lt_mul_left this two_pi_pos.le
      have h4 : (-1 : ℝ) < k := by
        have : 2 * π * (-1) < 2 * π * k := by linarith [h.mem.1, hT.mem.2]
        exact lt_of_mul_lt_mul_left this two_pi_pos.le
      have h3' : k < 1 := by exact_mod_cast h3
      have h4' : -1 < k := by exact_mod_cast h4
      lia
    rw [hk0, Int.cast_zero, mul_zero] at hk
    exact sub_eq_zero.1 hk
  refine ⟨hμ, mul_right_cancel₀ hT.sin_ne_zero ?_, mul_right_cancel₀ hT.sin_ne_zero ?_,
    mul_right_cancel₀ hT.sin_ne_zero ?_⟩
  · rw [hsin, hcos] at e00
    linear_combination d00 - e00
  · rw [hsin] at e01
    linear_combination d01 - e01
  · rw [hsin] at e10
    linear_combination e10 - d10

/-- **The Twiss parameters exist and are unique** if `|tr M| < 2`. -/
theorem existsUnique_isTwiss (hd : M.det = 1) (ht : |M.trace| < 2) :
    ∃! p : ℝ × ℝ × ℝ × ℝ, IsTwiss M p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  rw [trace_fin_two] at h1 h2
  rw [det_fin_two] at hd
  have hb : M 0 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, sub_zero] at hd
    nlinarith [sq_nonneg (M 0 0 - M 1 1)]
  set c := (M 0 0 + M 1 1) / 2 with hc
  have hc1 : -1 < c := by linarith
  have hc2 : c < 1 := by linarith
  have hs : 0 < √(1 - c ^ 2) := sqrt_pos.2 (by nlinarith)
  have hac : 0 < arccos c := arccos_pos.2 hc2
  have hac' : arccos c < π := lt_of_le_of_ne (arccos_le_pi c)
    fun h => hc1.not_ge (arccos_eq_pi.1 h)
  -- the phase advance, chosen by the sign of `M 0 1`
  obtain ⟨μ, hμ, hcos, hsin⟩ : ∃ μ ∈ Ioo 0 (2 * π), cos μ = c ∧ 0 < M 0 1 / sin μ := by
    rcases lt_or_gt_of_ne hb with h | h
    · refine ⟨2 * π - arccos c, ⟨by linarith, by linarith⟩, ?_, ?_⟩
      · rw [cos_two_pi_sub, cos_arccos hc1.le hc2.le]
      · rw [sin_two_pi_sub, sin_arccos]
        exact div_pos_of_neg_of_neg h (neg_neg_of_pos hs)
    · refine ⟨arccos c, ⟨hac, by linarith [pi_pos]⟩, cos_arccos hc1.le hc2.le, ?_⟩
      rw [sin_arccos]
      exact div_pos h hs
  have hs0 : sin μ ≠ 0 := by
    intro h
    rw [h, div_zero] at hsin
    exact lt_irrefl _ hsin
  set α := (M 0 0 - M 1 1) / (2 * sin μ) with hα
  set β := M 0 1 / sin μ with hβ
  set γ := -(M 1 0) / sin μ with hγ
  have hn : β * γ - α ^ 2 = 1 := by
    have hsq := sin_sq_add_cos_sq μ
    rw [hcos, hc] at hsq
    rw [hα, hβ, hγ]
    field_simp
    linear_combination (4 : ℝ) * hd - 4 * hsq
  have heq : M = oneTurnMatrix μ α β γ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [oneTurnMatrix, Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one, hα, hβ, hγ, hcos, hc] <;>
      field_simp <;> ring
  have hT : IsTwiss M μ α β γ := ⟨hsin, hn, hμ, hs0, heq⟩
  refine ⟨(μ, α, β, γ), hT, ?_⟩
  rintro ⟨μ', α', β', γ'⟩ h
  obtain ⟨h1, h2, h3, h4⟩ : μ' = μ ∧ α' = α ∧ β' = β ∧ γ' = γ := hT.unique h
  rw [h1, h2, h3, h4]

/-- The state after `n` periods has `|x_n| ≤ √(εβ)`, `ε` the invariant of the first state. -/
theorem IsTwiss.abs_pow_mulVec_le (h : IsTwiss M μ α β γ) (y : Fin 2 → ℝ) (n : ℕ) :
    |(M ^ n *ᵥ y) 0| ≤ √(courantSnyderForm α β γ y * β) := by
  refine abs_le_sqrt ?_
  have hinv : courantSnyderForm α β γ (M ^ n *ᵥ y) = courantSnyderForm α β γ y := by
    rw [h.eq, oneTurnMatrix_pow h.normalized, courantSnyderForm_mulVec h.normalized]
  rw [← hinv, mul_comm, mul_courantSnyderForm h.normalized]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- With `|tr M| < 2` the whole state stays bounded. -/
theorem IsTwiss.exists_norm_pow_mulVec_le (h : IsTwiss M μ α β γ) (y : Fin 2 → ℝ) :
    ∃ C, ∀ n : ℕ, ‖M ^ n *ᵥ y‖ ≤ C := by
  set ε := courantSnyderForm α β γ y with hε
  refine ⟨max (√(ε * β)) (√(ε * γ)), fun n => ?_⟩
  refine (pi_norm_le_iff_of_nonneg ((sqrt_nonneg _).trans (le_max_left _ _))).2 fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact (h.abs_pow_mulVec_le y n).trans (le_max_left _ _)
  · refine le_trans (abs_le_sqrt ?_) (le_max_right _ _)
    have hinv : courantSnyderForm α β γ (M ^ n *ᵥ y) = ε := by
      rw [hε, h.eq, oneTurnMatrix_pow h.normalized, courantSnyderForm_mulVec h.normalized]
    set z := M ^ n *ᵥ y
    have key : ε * γ = z 1 ^ 2 + (γ * z 0 + α * z 1) ^ 2 := by
      rw [← hinv, courantSnyderForm]
      linear_combination z 1 ^ 2 * h.normalized
    exact key ▸ le_add_of_nonneg_right (sq_nonneg _)

/-- The phases `nμ` of an irrational rotation come close to every angle. -/
private theorem exists_lt_cos_nat_mul_sub (hμ : Irrational (μ / (2 * π))) (θ : ℝ) {r : ℝ}
    (hr : r < 1) : ∃ n : ℕ, r < cos (n * μ - θ) := by
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have hd : DenseRange fun n : ℕ => n • (μ : AddCircle (2 * π)) := by
    rw [← denseRange_zsmul_iff_nsmul]
    exact (AddCircle.denseRange_zsmul_coe_iff (a := μ) (p := 2 * π)).2 hμ
  have hc : Continuous fun a : AddCircle (2 * π) =>
      Real.Angle.cos (a - (θ : AddCircle (2 * π))) :=
    Real.Angle.continuous_cos.comp (continuous_id.sub continuous_const)
  have hopen : IsOpen {a : AddCircle (2 * π) |
      r < Real.Angle.cos (a - (θ : AddCircle (2 * π)))} :=
    isOpen_lt continuous_const hc
  have hne : {a : AddCircle (2 * π) |
      r < Real.Angle.cos (a - (θ : AddCircle (2 * π)))}.Nonempty := by
    refine ⟨(θ : AddCircle (2 * π)), ?_⟩
    rw [Set.mem_ofPred_eq, sub_self]
    exact hr.trans_eq Real.Angle.cos_zero.symm
  obtain ⟨n, hn⟩ := hd.exists_mem_open hopen hne
  refine ⟨n, ?_⟩
  have e : ((n * μ - θ : ℝ) : Real.Angle) = n • (μ : Real.Angle) - (θ : Real.Angle) := by
    rw [Real.Angle.coe_sub, ← nsmul_eq_mul, Real.Angle.coe_nsmul]
  rw [← Real.Angle.cos_coe, e]
  exact hn

/-- **The bound `√(εβ)` is the best possible** if `μ/2π` is irrational. -/
theorem IsTwiss.exists_lt_abs_pow_mulVec (h : IsTwiss M μ α β γ) (hμ : Irrational (μ / (2 * π)))
    (y : Fin 2 → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, √(courantSnyderForm α β γ y * β) - δ < |(M ^ n *ᵥ y) 0| := by
  set R := √(courantSnyderForm α β γ y * β) with hR
  set z : ℂ := ⟨y 0, α * y 0 + β * y 1⟩ with hz
  have hRz : ‖z‖ = R := by
    rw [hR, mul_comm, mul_courantSnyderForm h.normalized, Complex.norm_def, Complex.normSq_apply]
    simp only [hz, sq]
  have hstate : ∀ n : ℕ, (M ^ n *ᵥ y) 0 = R * cos (n * μ - z.arg) := by
    intro n
    have h1 : (M ^ n *ᵥ y) 0
        = cos (n * μ) * y 0 + sin (n * μ) * (α * y 0 + β * y 1) := by
      rw [h.eq, oneTurnMatrix_pow h.normalized]
      simp only [oneTurnMatrix, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val',
        cons_val_zero, cons_val_one, cons_val_fin_one]
      ring
    have hc : R * cos z.arg = y 0 := by rw [← hRz]; exact Complex.norm_mul_cos_arg z
    have hs : R * sin z.arg = α * y 0 + β * y 1 := by
      rw [← hRz]; exact Complex.norm_mul_sin_arg z
    rw [h1, cos_sub, ← hs, ← hc]
    ring
  have hR0 : 0 ≤ R := sqrt_nonneg _
  rcases hR0.eq_or_lt with h0 | h0
  · exact ⟨0, by rw [← h0]; exact lt_of_lt_of_le (by linarith) (abs_nonneg _)⟩
  obtain ⟨n, hn⟩ := exists_lt_cos_nat_mul_sub hμ z.arg (r := 1 - δ / R)
    (by linarith [div_pos hδ h0])
  refine ⟨n, lt_of_lt_of_le ?_ (le_abs_self _)⟩
  rw [hstate]
  have := mul_lt_mul_of_pos_left hn h0
  rwa [mul_sub, mul_one, mul_div_cancel₀ _ h0.ne'] at this

/-- **Instability**: if `|tr M| > 2`, some motion grows without bound. -/
theorem exists_unbounded_of_two_lt_abs_trace (hd : M.det = 1) (ht : 2 < |M.trace|) :
    ∃ y : Fin 2 → ℝ, ∀ C, ∃ n : ℕ, C < ‖M ^ n *ᵥ y‖ := by
  -- a real eigenvalue of modulus larger than one
  obtain ⟨l, hl, hroot⟩ : ∃ l : ℝ, 1 < |l| ∧ l ^ 2 - M.trace * l + 1 = 0 := by
    have hsq : 0 ≤ M.trace ^ 2 - 4 := by
      have h := pow_lt_pow_left₀ ht zero_le_two two_ne_zero
      rw [sq_abs] at h
      linarith
    have hs := sq_sqrt hsq
    have hs0 := sqrt_nonneg (M.trace ^ 2 - 4)
    rcases le_or_gt 0 M.trace with h | h
    · refine ⟨(M.trace + √(M.trace ^ 2 - 4)) / 2, ?_, by linear_combination hs / 4⟩
      rw [abs_of_nonneg h] at ht
      rw [abs_of_nonneg (by positivity)]
      linarith
    · refine ⟨(M.trace - √(M.trace ^ 2 - 4)) / 2, ?_, by linear_combination hs / 4⟩
      rw [abs_of_neg h] at ht
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hdet : (M - l • 1).det = 0 := by
    rw [det_fin_two] at hd ⊢
    rw [trace_fin_two] at hroot
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
      one_apply_ne (zero_ne_one : (0 : Fin 2) ≠ 1),
      one_apply_ne (one_ne_zero : (1 : Fin 2) ≠ 0), mul_zero, sub_zero]
    linear_combination hd + hroot
  obtain ⟨y, hy, hMy⟩ := exists_mulVec_eq_zero_iff.2 hdet
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hMy
  have hpow : ∀ n : ℕ, M ^ n *ᵥ y = l ^ n • y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mulVec_mulVec, hMy, mulVec_smul, ih, smul_smul, pow_succ']
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  refine ⟨y, fun C => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖y‖) hl
  refine ⟨n, ?_⟩
  rw [hpow, norm_smul, norm_pow, Real.norm_eq_abs]
  exact (div_lt_iff₀ hy0).1 hn

end PhysicsMath.Electromagnetism.ParticleBeams
