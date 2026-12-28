module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Order.ProjIcc

/-!
# Continuous orthonormal frames of continuous families of projections

An orthonormal frame of the orthogonal projection `Q` is a matrix `V` with `V†V = 1` and
`V V† = Q`. A frame of a projection near `V V†` is obtained from `V` by projecting and
orthonormalizing, `Q V (V†QV)^{-1/2}`. Repeating this along a parameter gives continuous frames,
and on a circle the mismatch after one turn is removed with the logarithm of a unitary matrix.
Only continuity is used. Pure mathematics; no physical assumption is used.

## Main definitions
- `IsProjFrame Q V`: `V†V = 1` and `V V† = Q`
- `transportFrame Q V`: `Q V (V†QV)^{-1/2}`

## Main results
- `exists_isProjFrame`: every orthogonal projection has an orthonormal frame
- `isProjFrame_transport`: `transportFrame Q V` is a frame of `Q` if `‖Q - V V†‖ < 1`
- `exists_frame_extension`: a continuous frame along `a` extends to a continuous frame of
  `P(y, t)` for `t ∈ [a, b]`
- `exists_periodic_frame_circle`: a periodic family on the line has a periodic continuous frame
- `exists_nhds_periodic_frame`: frames that depend continuously on a parameter
- `exists_periodic_frame`: a family on `ℝ × [a, b]`, periodic in the first variable, has a
  continuous frame periodic in the first variable
-/

@[expose] public section

open Matrix Set
open scoped Real ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace PhysicsMath.Mathematics

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- `V` is an **orthonormal frame** of the projection `Q`: its columns are an orthonormal basis of
the range of `Q`. -/
structure IsProjFrame (Q : Matrix n n ℂ) (V : Matrix n ι ℂ) : Prop where
  /-- The columns are orthonormal. -/
  isometry : Vᴴ * V = 1
  /-- They span the range of `Q`. -/
  proj : V * Vᴴ = Q

/-- Every orthogonal projection of rank `card ι` has an orthonormal frame with the columns
`ι`. -/
theorem exists_isProjFrame {Q : Matrix n n ℂ} (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (hr : Q.trace = Fintype.card ι) : ∃ V : Matrix n ι ℂ, IsProjFrame Q V := by
  set U : Matrix n n ℂ := (hQ.eigenvectorUnitary : Matrix n n ℂ) with hU
  set d : n → ℂ := fun i => (hQ.eigenvalues i : ℂ) with hd
  have h1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  have h2 : Q = U * diagonal d * Uᴴ := by
    conv_lhs => rw [hQ.spectral_theorem]
    rfl
  have h3 : diagonal d * diagonal d = diagonal d := by
    have h : Uᴴ * (Q * Q) * U = Uᴴ * Q * U := by rw [hQQ]
    have e : Uᴴ * Q * U = diagonal d := by
      rw [h2]
      simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
      rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    have e2 : Uᴴ * (Q * Q) * U = diagonal d * diagonal d := by
      have h4 : U * Uᴴ = 1 := mul_eq_one_comm.1 h1
      rw [← e]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, h4, Matrix.one_mul]
    rw [← e2, h, e]
  have h01 : ∀ i, d i = 0 ∨ d i = 1 := by
    intro i
    have h := congrFun (congrFun h3 i) i
    rw [diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at h
    exact (mul_eq_left₀ (a := d i) (b := d i) |> fun _ => by
      rcases eq_or_ne (d i) 0 with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (mul_left_cancel₀ h0 (h.trans (mul_one _).symm)))
  have htr : Q.trace = (Fintype.card {i // d i = 1} : ℂ) := by
    rw [h2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul, trace_diagonal,
      Fintype.card_subtype, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h01 i with h | h <;> simp [h]
  have hc : Fintype.card ι = Fintype.card {i // d i = 1} := by
    exact_mod_cast hr.symm.trans htr
  set e := Fintype.equivOfCardEq hc with he
  set f : ι → n := fun j => (e j).1 with hf
  have hfi : Function.Injective f := Subtype.val_injective.comp e.injective
  refine ⟨U.submatrix id f, ?_, ?_⟩
  · rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, h1,
      submatrix_one _ hfi]
  · rw [h2]
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [submatrix_apply, id_eq, conjTranspose_apply, mul_diagonal]
    have hs : ∑ i, U a i * d i * Uᴴ i b
        = ∑ i : {i // d i = 1}, U a i * star (U b i) := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun i => d i = 1) (by simp)
        fun i => U a i * star (U b i), Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases h01 i with h | h <;> simp [h, conjTranspose_apply]
    exact (e.sum_comp fun i => U a i.1 * star (U b i.1)).trans hs.symm

/-- A matrix of norm below `1` fixes no vector but `0`, and reverses none. -/
theorem eq_zero_of_mulVec_eq_smul {A : Matrix n n ℂ} (hA : ‖A‖ < 1) {u : n → ℂ} {c : ℂ}
    (hc : ‖c‖ = 1) (h : A *ᵥ u = c • u) : u = 0 := by
  have h1 : ‖WithLp.toLp 2 (A *ᵥ u)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 u‖ :=
    l2_opNorm_mulVec A (WithLp.toLp 2 u)
  rw [h, WithLp.toLp_smul, norm_smul, hc, one_mul] at h1
  have h3 : ‖WithLp.toLp 2 u‖ = 0 := by
    by_contra h0
    have : 0 < ‖WithLp.toLp 2 u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact absurd h1 (not_le.2 (mul_lt_of_lt_one_left this hA))
  rw [norm_eq_zero] at h3
  exact congrArg WithLp.ofLp h3

section Transport

variable {Q : Matrix n n ℂ} {V : Matrix n ι ℂ}

/-- The inverse square root of a positive definite matrix. -/
noncomputable def invSqrt (M : Matrix ι ι ℂ) : Matrix ι ι ℂ := CFC.sqrt M⁻¹

/-- The frame of `Q` obtained from `V` by projecting and orthonormalizing:
`Q V (V†QV)^{-1/2}`. -/
noncomputable def transportFrame (Q : Matrix n n ℂ) (V : Matrix n ι ℂ) : Matrix n ι ℂ :=
  Q * V * invSqrt (Vᴴ * Q * V)

omit [DecidableEq n] [Fintype ι] [DecidableEq ι] in
private theorem mul_conjTranspose_self (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    (Q * V)ᴴ * (Q * V) = Vᴴ * Q * V := by
  rw [conjTranspose_mul, hQ.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQQ, ← Matrix.mul_assoc]

theorem posDef_compression (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hV : Vᴴ * V = 1)
    (h : ‖Q - V * Vᴴ‖ < 1) : (Vᴴ * Q * V).PosDef := by
  rw [← mul_conjTranspose_self hQ hQQ]
  refine PosDef.conjTranspose_mul_self _ fun x y hxy => ?_
  set z := x - y with hz
  have h0 : Q *ᵥ (V *ᵥ z) = 0 := by
    rw [mulVec_mulVec, hz, mulVec_sub, hxy, sub_self]
  have h1 : (Q - V * Vᴴ) *ᵥ (V *ᵥ z) = (-1 : ℂ) • (V *ᵥ z) := by
    rw [sub_mulVec, h0, zero_sub, mulVec_mulVec, Matrix.mul_assoc, hV, Matrix.mul_one,
      neg_one_smul]
  have h2 := eq_zero_of_mulVec_eq_smul h (by simp) h1
  have h3 := congrArg (Vᴴ *ᵥ ·) h2
  simp only [mulVec_mulVec, hV, one_mulVec, mulVec_zero] at h3
  exact sub_eq_zero.1 h3

/-- The inverse square root `S` of a positive definite `M`: `S† = S`, `S² = M⁻¹`, `S M S = 1`. -/
theorem invSqrt_spec {M : Matrix ι ι ℂ} (hM : M.PosDef) :
    (invSqrt M)ᴴ = invSqrt M ∧ invSqrt M * invSqrt M = M⁻¹ ∧ invSqrt M * M * invSqrt M = 1 := by
  have h0 : (0 : Matrix ι ι ℂ) ≤ M⁻¹ := nonneg_iff_posSemidef.2 hM.inv.posSemidef
  have h1 : invSqrt M * invSqrt M = M⁻¹ := CFC.sqrt_mul_sqrt_self _ h0
  have h2 : (invSqrt M)ᴴ = invSqrt M :=
    (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M⁻¹)).isHermitian.eq
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det _).1 hM.isUnit
  refine ⟨h2, h1, ?_⟩
  have h3 : invSqrt M * (invSqrt M * M) = 1 := by
    rw [← Matrix.mul_assoc, h1, nonsing_inv_mul _ hdet]
  refine mul_eq_one_comm.1 ?_
  exact h3

/-- **`transportFrame Q V` is a frame of `Q`** if `Q` is near `V V†`. -/
theorem isProjFrame_transport (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) (hV : Vᴴ * V = 1)
    (h : ‖Q - V * Vᴴ‖ < 1) : IsProjFrame Q (transportFrame Q V) := by
  have hM := posDef_compression hQ hQQ hV h
  have hdet : IsUnit (Vᴴ * Q * V).det := (isUnit_iff_isUnit_det _).1 hM.isUnit
  obtain ⟨hS, hSS, hSMS⟩ := invSqrt_spec hM
  set M := Vᴴ * Q * V with hMdef
  set S := invSqrt M with hSdef
  have hT : transportFrame Q V = Q * V * S := rfl
  constructor
  · rw [hT, conjTranspose_mul, hS, Matrix.mul_assoc, ← Matrix.mul_assoc (Q * V)ᴴ,
      mul_conjTranspose_self hQ hQQ, ← hMdef, ← Matrix.mul_assoc]
    exact hSMS
  · set R := Q - Q * V * M⁻¹ * Vᴴ * Q with hR
    have h1 : Vᴴ * R = 0 := by
      have e : Vᴴ * (Q * V * M⁻¹ * Vᴴ * Q) = M * M⁻¹ * (Vᴴ * Q) := by
        simp only [hMdef, Matrix.mul_assoc]
      rw [hR, Matrix.mul_sub, e, mul_nonsing_inv _ hdet, Matrix.one_mul, sub_self]
    have h2 : Q * R = R := by
      rw [hR, Matrix.mul_sub, hQQ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Q, hQQ]
    have h3 : (Q - V * Vᴴ) * R = R := by
      rw [Matrix.sub_mul, h2, Matrix.mul_assoc, h1, Matrix.mul_zero, sub_zero]
    have h4 : R = 0 := by
      ext i j
      have hc : (Q - V * Vᴴ) *ᵥ R.col j = (1 : ℂ) • R.col j := by
        rw [one_smul]
        funext a
        have := congrFun (congrFun h3 a) j
        simpa [mulVec, dotProduct, Matrix.mul_apply, col_apply] using this
      exact congrFun (eq_zero_of_mulVec_eq_smul h (by simp) hc) i
    have h5 : transportFrame Q V * (transportFrame Q V)ᴴ = Q * V * M⁻¹ * Vᴴ * Q := by
      rw [hT, conjTranspose_mul, conjTranspose_mul, hS, hQ.eq, ← hSS]
      simp only [Matrix.mul_assoc]
    rw [h5]
    exact (sub_eq_zero.1 h4).symm

omit [DecidableEq n] in
/-- A frame of `Q` is not changed by the transport to `Q`. -/
theorem transportFrame_eq_self (h : IsProjFrame Q V) : transportFrame Q V = V := by
  have h1 : Vᴴ * Q * V = 1 := by
    rw [← h.proj, ← Matrix.mul_assoc, h.isometry, Matrix.one_mul, h.isometry]
  have h2 : Q * V = V := by rw [← h.proj, Matrix.mul_assoc, h.isometry, Matrix.mul_one]
  rw [transportFrame, h1, invSqrt, inv_one, CFC.sqrt_one, h2, Matrix.mul_one]

omit [DecidableEq n] in
/-- The transported frame depends continuously on the data. -/
theorem continuous_transportFrame {Y : Type*} [TopologicalSpace Y] {Q : Y → Matrix n n ℂ}
    {V : Y → Matrix n ι ℂ} (hQ : Continuous Q) (hV : Continuous V)
    (hM : ∀ y, ((V y)ᴴ * Q y * V y).PosDef) :
    Continuous fun y => transportFrame (Q y) (V y) := by
  have hMc : Continuous fun y => (V y)ᴴ * Q y * V y :=
    (hV.matrix_conjTranspose.matrix_mul hQ).matrix_mul hV
  have hinv : Continuous fun y => ((V y)ᴴ * Q y * V y)⁻¹ := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    refine (continuousAt_matrix_inv _ ?_).comp hMc.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).1 (hM y).isUnit).ne_zero
  have hs : Continuous fun y => invSqrt ((V y)ᴴ * Q y * V y) :=
    CFC.continuousOn_sqrt.comp_continuous hinv fun y =>
      nonneg_iff_posSemidef.2 (hM y).inv.posSemidef
  exact (hQ.matrix_mul hV).matrix_mul hs

end Transport

/-! ### Frames along a parameter -/

variable {Y : Type*} [TopologicalSpace Y]

/-- **A continuous frame at `t = a` extends to `t ∈ [a, b]`**, provided the projections at
parameters at most `δ` apart are near each other. The extension at `y` depends only on the
projections and the initial frame at `y`. -/
theorem exists_frame_extension {P : Y → ℝ → Matrix n n ℂ} {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hP : Continuous fun z : Y × ℝ => P z.1 z.2) (hh : ∀ y t, (P y t).IsHermitian)
    (hi : ∀ y t, P y t * P y t = P y t)
    (hnear : ∀ y, ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, |t - t'| ≤ δ → ‖P y t - P y t'‖ < 1)
    {V₀ : Y → Matrix n ι ℂ} (hV₀ : Continuous V₀) (h₀ : ∀ y, IsProjFrame (P y a) (V₀ y)) :
    ∃ V : Y → ℝ → Matrix n ι ℂ, (Continuous fun z : Y × ℝ => V z.1 z.2)
      ∧ (∀ y, ∀ t ∈ Icc a b, IsProjFrame (P y t) (V y t)) ∧ (∀ y, V y a = V₀ y)
      ∧ ∀ y y', P y = P y' → V₀ y = V₀ y' → V y = V y' := by
  set c : ℕ → ℝ → ℝ := fun i t => min (projIcc a b hab t : ℝ) (a + i * δ) with hc
  have hcc : ∀ i, Continuous (c i) := fun i =>
    (continuous_subtypeVal.comp continuous_projIcc).min continuous_const
  have hmem : ∀ i t, c i t ∈ Icc a b := fun i t =>
    ⟨le_min (projIcc a b hab t).2.1 (le_add_of_nonneg_right (by positivity)),
      (min_le_left _ _).trans (projIcc a b hab t).2.2⟩
  have hstep : ∀ i t, |c (i + 1) t - c i t| ≤ δ := by
    intro i t
    have h1 : c i t ≤ c (i + 1) t := by
      refine min_le_min_left _ (by push_cast; nlinarith)
    have h2 : c (i + 1) t ≤ c i t + δ := by
      simp only [hc]
      rw [← min_add_add_right]
      refine le_min ((min_le_left _ _).trans (le_add_of_nonneg_right hδ.le))
        ((min_le_right _ _).trans_eq (by push_cast; ring))
    rw [abs_of_nonneg (sub_nonneg.2 h1)]
    linarith
  set F : ℕ → Y → ℝ → Matrix n ι ℂ := fun i =>
    Nat.rec (fun y _ => V₀ y) (fun i G y t => transportFrame (P y (c (i + 1) t)) (G y t)) i with hF
  have key : ∀ i, (Continuous fun z : Y × ℝ => F i z.1 z.2)
      ∧ ∀ y t, IsProjFrame (P y (c i t)) (F i y t) := by
    intro i
    induction i with
    | zero =>
      refine ⟨hV₀.comp continuous_fst, fun y t => ?_⟩
      have : c 0 t = a := by
        simp only [hc, Nat.cast_zero, zero_mul, add_zero]
        exact min_eq_right (projIcc a b hab t).2.1
      rw [this]
      exact h₀ y
    | succ i ih =>
      have hn : ∀ y t, ‖P y (c (i + 1) t) - F i y t * (F i y t)ᴴ‖ < 1 := fun y t => by
        rw [(ih.2 y t).proj]
        exact hnear y _ (hmem _ t) _ (hmem _ t) (hstep i t)
      refine ⟨?_, fun y t => isProjFrame_transport (hh _ _) (hi _ _) (ih.2 y t).isometry (hn y t)⟩
      exact continuous_transportFrame
        (hP.comp (continuous_fst.prodMk ((hcc (i + 1)).comp continuous_snd))) ih.1 fun z =>
          posDef_compression (hh _ _) (hi _ _) (ih.2 z.1 z.2).isometry (hn z.1 z.2)
  obtain ⟨N, hN⟩ := exists_nat_ge ((b - a) / δ)
  have hNb : b ≤ a + N * δ := by
    have := (div_le_iff₀ hδ).1 hN
    linarith
  refine ⟨F N, (key N).1, fun y t ht => ?_, fun y => ?_, fun y y' hPy hVy => ?_⟩
  · have : c N t = t := by
      simp only [hc, projIcc_of_mem hab ht]
      exact min_eq_left (ht.2.trans hNb)
    have h := (key N).2 y t
    rwa [this] at h
  · have : ∀ i, F i y a = V₀ y := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        have hca : c (i + 1) a = a := by
          simp only [hc, projIcc_left]
          exact min_eq_left (le_add_of_nonneg_right (by positivity))
        change transportFrame (P y (c (i + 1) a)) (F i y a) = V₀ y
        rw [hca, ih, transportFrame_eq_self (h₀ y)]
    exact this N
  · have : ∀ i, F i y = F i y' := by
      intro i
      induction i with
      | zero => exact funext fun _ => hVy
      | succ i ih =>
        funext t
        change transportFrame (P y (c (i + 1) t)) (F i y t)
          = transportFrame (P y' (c (i + 1) t)) (F i y' t)
        rw [hPy, ih]
    exact this N

/-- A family on `ℝ × ℝ` that is periodic in the first variable is uniformly continuous in the
second one, on compact intervals. -/
theorem exists_near_of_periodic {P : ℝ → ℝ → Matrix n n ℂ}
    (hP : Continuous fun z : ℝ × ℝ => P z.1 z.2) {T : ℝ} (hT : 0 < T)
    (hper : ∀ t, Function.Periodic (fun y => P y t) T) (a b : ℝ) :
    ∃ δ > 0, ∀ y, ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, |t - t'| ≤ δ → ‖P y t - P y t'‖ < 1 := by
  have hK : IsCompact (Icc 0 T ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hP.continuousOn) 1 one_pos
  refine ⟨δ / 2, half_pos hδ, fun y t ht t' ht' htt => ?_⟩
  set y₀ := toIcoMod hT 0 y with hy
  have hy₀ : y₀ ∈ Ico 0 T := by simpa using toIcoMod_mem_Ico hT 0 y
  have h1 : ∀ s, P y s = P y₀ s := fun s => by
    rw [hy, toIcoMod]
    exact ((hper s).sub_zsmul_eq _).symm
  rw [← dist_eq_norm, h1, h1]
  refine h (y₀, t) ⟨Ico_subset_Icc_self hy₀, ht⟩ (y₀, t') ⟨Ico_subset_Icc_self hy₀, ht'⟩ ?_
  rw [Prod.dist_eq, dist_self, Real.dist_eq]
  exact max_lt hδ (htt.trans_lt (half_lt_self hδ))

/-- The unitary matrices `exp (i s arg g)` run from `1` to the unitary matrix `g`. -/
theorem exists_unitary_path {g : Matrix ι ι ℂ} (hg : gᴴ * g = 1) :
    ∃ h : ℝ → Matrix ι ι ℂ, Continuous h ∧ (∀ s, (h s)ᴴ * h s = 1) ∧ h 0 = 1 ∧ h 1 = g := by
  have hg' : g * gᴴ = 1 := mul_eq_one_comm.1 hg
  have hu : g ∈ unitary (Matrix ι ι ℂ) := ⟨hg, hg'⟩
  have hn : IsStarNormal g := isStarNormal_of_mem_unitary hu
  have hfin : (spectrum ℂ g).Finite := Matrix.finite_spectrum g
  set A : Matrix ι ι ℂ := cfc (fun z : ℂ => (Complex.arg z : ℂ)) g with hA
  have hAs : IsSelfAdjoint A := by
    rw [IsSelfAdjoint, hA, ← cfc_star]
    exact cfc_congr fun z _ => Complex.conj_ofReal _
  set X : ℝ → Matrix ι ι ℂ := fun s => ((s : ℂ) * Complex.I) • A with hX
  have hXs : ∀ s, (X s)ᴴ = -X s := fun s => by
    have h : Aᴴ = A := hAs
    change (((s : ℂ) * Complex.I) • A)ᴴ = -(((s : ℂ) * Complex.I) • A)
    simp only [conjTranspose_smul, h, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, neg_smul]
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  refine ⟨fun s => NormedSpace.exp (X s), ?_, fun s => ?_, ?_, ?_⟩
  · have : Continuous X := (Complex.continuous_ofReal.mul continuous_const).smul continuous_const
    exact NormedSpace.exp_continuous.comp this
  · change (NormedSpace.exp (X s))ᴴ * NormedSpace.exp (X s) = 1
    rw [← Matrix.exp_conjTranspose, hXs, ← Matrix.exp_add_of_commute _ _ (Commute.refl (X s)).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  · simp [hX]
  · change NormedSpace.exp (X 1) = g
    have h1 : X 1 = Complex.I • A := by simp [hX]
    have hn' : IsStarNormal (Complex.I • A) := by
      have : Commute (star A) A := by rw [hAs.star_eq]
      exact ⟨by rw [star_smul]; exact (this.smul_left _).smul_right _⟩
    have hcont : ContinuousOn (fun z : ℂ => (Complex.arg z : ℂ)) (spectrum ℂ g) :=
      hfin.continuousOn _
    rw [h1, ← CFC.complex_exp_eq_normedSpace_exp (p := IsStarNormal), hA,
      ← cfc_smul Complex.I _ g hcont,
      ← cfc_comp' Complex.exp (fun z => Complex.I • (Complex.arg z : ℂ)) g
        (Set.Finite.continuousOn (hfin.image _) _) (hfin.continuousOn _)]
    conv_rhs => rw [← cfc_id' ℂ g]
    refine cfc_congr fun z hz => ?_
    have hz1 : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary hu hz
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz1, Complex.ofReal_one, one_mul] at h
    change Complex.exp (Complex.I * (Complex.arg z : ℂ)) = z
    rw [mul_comm, h]

/-- **A periodic continuous frame on the circle**: a continuous family of projections of period
`2π` has a continuous orthonormal frame of period `2π` which starts with a given frame. -/
theorem exists_periodic_frame_circle {P : ℝ → Matrix n n ℂ} (hP : Continuous P)
    (hh : ∀ t, (P t).IsHermitian) (hi : ∀ t, P t * P t = P t)
    (hper : Function.Periodic P (2 * π)) {V₀ : Matrix n ι ℂ} (h₀ : IsProjFrame (P 0) V₀) :
    ∃ V : ℝ → Matrix n ι ℂ, Continuous V ∧ Function.Periodic V (2 * π)
      ∧ ∀ t, IsProjFrame (P t) (V t) := by
  have h2π : (0 : ℝ) ≤ 2 * π := Real.two_pi_pos.le
  obtain ⟨δ, hδ, hnear⟩ : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) (2 * π), ∀ t' ∈ Icc (0 : ℝ) (2 * π),
      |t - t'| ≤ δ → ‖P t - P t'‖ < 1 := by
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous
        (s := Icc (0 : ℝ) (2 * π)) hP.continuousOn) 1 one_pos
    refine ⟨δ / 2, half_pos hδ, fun t ht t' ht' htt => ?_⟩
    rw [← dist_eq_norm]
    exact h t ht t' ht' (htt.trans_lt (half_lt_self hδ))
  obtain ⟨U, hU, hframe, hU0, -⟩ := exists_frame_extension (Y := Unit) (P := fun _ t => P t)
    h2π hδ (hP.comp continuous_snd) (fun _ => hh) (fun _ => hi) (fun _ => hnear)
    (V₀ := fun _ => V₀) continuous_const fun _ => h₀
  set U' : ℝ → Matrix n ι ℂ := U () with hU'
  have hU'c : Continuous U' := hU.comp (continuous_const.prodMk continuous_id)
  have h0 : IsProjFrame (P 0) (U' 0) := hframe () 0 (left_mem_Icc.2 h2π)
  have h1 : IsProjFrame (P 0) (U' (2 * π)) := by
    have h := hframe () (2 * π) (right_mem_Icc.2 h2π)
    have e : P (2 * π) = P 0 := by simpa using hper 0
    rwa [e] at h
  set g : Matrix ι ι ℂ := (U' 0)ᴴ * U' (2 * π) with hg
  have hUg : U' 0 * g = U' (2 * π) := by
    rw [hg, ← Matrix.mul_assoc, h0.proj, ← h1.proj, Matrix.mul_assoc, h1.isometry,
      Matrix.mul_one]
  have hgg : gᴴ * g = 1 := by
    have h : gᴴ * g = (U' 0 * g)ᴴ * (U' 0 * g) := by
      conv_rhs => rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U' 0)ᴴ,
        h0.isometry, Matrix.one_mul]
    rw [h, hUg, h1.isometry]
  obtain ⟨k, hk, hku, hk0, hk1⟩ := exists_unitary_path hgg
  set W : ℝ → Matrix n ι ℂ := fun t => U' t * (k (t / (2 * π)))ᴴ with hW
  have hWc : Continuous W :=
    hU'c.matrix_mul (hk.comp (continuous_id.div_const _)).matrix_conjTranspose
  have hWf : ∀ t ∈ Icc (0 : ℝ) (2 * π), IsProjFrame (P t) (W t) := by
    intro t ht
    have h := hframe () t ht
    have hk' := hku (t / (2 * π))
    have hk'' := mul_eq_one_comm.1 hk'
    refine ⟨?_, ?_⟩
    · rw [hW, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (U' t)ᴴ, h.isometry, Matrix.one_mul, hk'']
    · rw [hW, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc _ (k _), hk', Matrix.one_mul, h.proj]
  have hW01 : W 0 = W (0 + 2 * π) := by
    have hπ : (2 * π) / (2 * π) = 1 := div_self Real.two_pi_pos.ne'
    have hg' : g * gᴴ = 1 := mul_eq_one_comm.1 hgg
    simp only [hW, zero_add, zero_div, hk0, hπ, hk1, conjTranspose_one, Matrix.mul_one]
    rw [← hUg, Matrix.mul_assoc, hg', Matrix.mul_one]
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  set V : ℝ → Matrix n ι ℂ := fun t => AddCircle.liftIco (2 * π) 0 W (t : AddCircle (2 * π))
    with hV
  refine ⟨V, ?_, fun t => ?_, fun t => ?_⟩
  · exact (AddCircle.liftIco_continuous hW01 hWc.continuousOn).comp
      (AddCircle.continuous_mk' _)
  · simp only [hV, AddCircle.coe_add_period]
  · set s := toIcoMod Real.two_pi_pos 0 t with hs
    have hs' : s ∈ Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico _ _ _
    have he : (t : AddCircle (2 * π)) = (s : AddCircle (2 * π)) := by
      rw [hs, toIcoMod, AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero,
        sub_zero]
    have hPs : P t = P s := by
      rw [hs, toIcoMod]
      exact (hper.sub_zsmul_eq _).symm
    have hVs : V t = W s := by
      simp only [hV, he]
      exact AddCircle.liftIco_coe_apply hs'
    rw [hPs, hVs]
    exact hWf s ⟨hs'.1, by simpa using hs'.2.le⟩

/-- **A continuous periodic frame on a strip**: a continuous family of orthogonal projections of
rank `card ι` on `ℝ²`, of period `2π` in the first variable, has on `ℝ × [a, b]` a continuous
orthonormal frame of period `2π` in the first variable. -/
theorem exists_periodic_frame {P : ℝ × ℝ → Matrix n n ℂ} (hP : Continuous P)
    (hh : ∀ k, (P k).IsHermitian) (hi : ∀ k, P k * P k = P k)
    (hper : ∀ x y, P (x + 2 * π, y) = P (x, y)) {a b : ℝ} (hab : a ≤ b)
    (hr : (P (0, a)).trace = Fintype.card ι) :
    ∃ V : ℝ × ℝ → Matrix n ι ℂ, Continuous V ∧ (∀ x y, V (x + 2 * π, y) = V (x, y))
      ∧ ∀ x, ∀ y ∈ Icc a b, IsProjFrame (P (x, y)) (V (x, y)) := by
  obtain ⟨W₀, hW₀⟩ := exists_isProjFrame (ι := ι) (hh (0, a)) (hi (0, a)) hr
  obtain ⟨V₀, hV₀, hV₀p, hV₀f⟩ := exists_periodic_frame_circle (P := fun x => P (x, a))
    (hP.comp (by fun_prop)) (fun _ => hh _) (fun _ => hi _) (fun x => hper x a) hW₀
  have hPc : Continuous fun z : ℝ × ℝ => P (z.1, z.2) := hP
  obtain ⟨δ, hδ, hnear⟩ := exists_near_of_periodic (P := fun x y => P (x, y)) hPc
    Real.two_pi_pos (fun y x => hper x y) a b
  obtain ⟨V, hV, hf, -, heq⟩ := exists_frame_extension (P := fun x y => P (x, y)) hab hδ hPc
    (fun _ _ => hh _) (fun _ _ => hi _) hnear hV₀ hV₀f
  refine ⟨fun k => V k.1 k.2, hV, fun x y => ?_, hf⟩
  exact congrFun (heq (x + 2 * π) x (funext fun t => hper x t) (hV₀p x)) y

/-- **Frames depend continuously on a parameter**: if `V₀` is a continuous periodic frame of
`P t₀` on `ℝ × [a, b]`, then for all `t` near `t₀` there is a continuous periodic frame of `P t`
there, continuous in `(t, k)`. -/
theorem exists_nhds_periodic_frame {T : Type*} [TopologicalSpace T]
    {P : T → ℝ × ℝ → Matrix n n ℂ} (hc : Continuous fun z : T × (ℝ × ℝ) => P z.1 z.2)
    (hh : ∀ t k, (P t k).IsHermitian) (hi : ∀ t k, P t k * P t k = P t k)
    (hper : ∀ t x y, P t (x + 2 * π, y) = P t (x, y)) {a b : ℝ} (hab : a ≤ b) {t₀ : T}
    {V₀ : ℝ × ℝ → Matrix n ι ℂ} (hV₀ : Continuous V₀)
    (hV₀p : ∀ x y, V₀ (x + 2 * π, y) = V₀ (x, y))
    (hf : ∀ x, ∀ y ∈ Icc a b, IsProjFrame (P t₀ (x, y)) (V₀ (x, y))) :
    ∃ N : Set T, IsOpen N ∧ t₀ ∈ N ∧ ∃ V : T → ℝ × ℝ → Matrix n ι ℂ,
      (Continuous fun z : N × (ℝ × ℝ) => V z.1 z.2) ∧ ∀ t ∈ N,
        (∀ x y, V t (x + 2 * π, y) = V t (x, y))
          ∧ ∀ x, ∀ y ∈ Icc a b, IsProjFrame (P t (x, y)) (V t (x, y)) := by
  set c : ℝ → ℝ := fun y => (projIcc a b hab y : ℝ) with hcl
  have hcm : ∀ y, c y ∈ Icc a b := fun y => (projIcc a b _ y).2
  have hcc : Continuous c := continuous_subtypeVal.comp continuous_projIcc
  have hcy : ∀ y ∈ Icc a b, c y = y := fun y hy => by simp only [hcl, projIcc_of_mem _ hy]
  set d : ℝ × ℝ → ℝ × ℝ := fun k => (k.1, c k.2) with hd
  have hdc : Continuous d := continuous_fst.prodMk (hcc.comp continuous_snd)
  -- near `t₀` the projections are near on the whole strip
  have hnear : ∀ᶠ t in 𝓝 t₀, ∀ k : ℝ × ℝ, ‖P t (d k) - P t₀ (d k)‖ < 1 := by
    have hK : IsCompact (Icc (0 : ℝ) (2 * π) ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
    have h : ∀ᶠ t in 𝓝 t₀, ∀ k ∈ Icc (0 : ℝ) (2 * π) ×ˢ Icc a b, ‖P t k - P t₀ k‖ < 1 := by
      refine hK.eventually_forall_of_forall_eventually fun k _ => ?_
      have hf : Continuous fun z : T × (ℝ × ℝ) => ‖P z.1 z.2 - P t₀ z.2‖ :=
        (hc.sub (hc.comp (continuous_const.prodMk continuous_snd))).norm
      have h0 : ‖P t₀ k - P t₀ k‖ < 1 := by rw [sub_self, norm_zero]; exact one_pos
      exact (hf.tendsto (t₀, k)).eventually (Iio_mem_nhds h0)
    filter_upwards [h] with t ht k
    have hp : ∀ t, Function.Periodic (fun x => P t (x, c k.2)) (2 * π) := fun t x =>
      hper t x (c k.2)
    set x₀ := toIcoMod Real.two_pi_pos 0 k.1 with hx
    have hx₀ : x₀ ∈ Ico 0 (2 * π) := by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 k.1
    have e : ∀ t, P t (k.1, c k.2) = P t (x₀, c k.2) := fun t => by
      rw [hx, toIcoMod]
      exact ((hp t).sub_zsmul_eq _).symm
    have := ht (x₀, c k.2) ⟨Ico_subset_Icc_self hx₀, hcm _⟩
    simpa only [hd, e] using this
  obtain ⟨N, hN, hNo, ht₀⟩ := eventually_nhds_iff.1 hnear
  have hframe₀ : ∀ k, IsProjFrame (P t₀ (d k)) (V₀ (d k)) := fun k => hf _ _ (hcm _)
  have hnear' : ∀ t ∈ N, ∀ k, ‖P t (d k) - V₀ (d k) * (V₀ (d k))ᴴ‖ < 1 := fun t ht k => by
    rw [(hframe₀ k).proj]
    exact hN t ht k
  refine ⟨N, hNo, ht₀, fun t k => transportFrame (P t (d k)) (V₀ (d k)), ?_, fun t ht =>
    ⟨fun x y => ?_, fun x y hy => ?_⟩⟩
  · refine continuous_transportFrame (Y := N × (ℝ × ℝ))
      (hc.comp ((continuous_subtypeVal.comp continuous_fst).prodMk (hdc.comp continuous_snd)))
      (hV₀.comp (hdc.comp continuous_snd)) fun z => ?_
    exact posDef_compression (hh _ _) (hi _ _) (hframe₀ _).isometry (hnear' _ z.1.2 _)
  · have h1 : P t (d (x + 2 * π, y)) = P t (d (x, y)) := hper t x (c y)
    have h2 : V₀ (d (x + 2 * π, y)) = V₀ (d (x, y)) := hV₀p x (c y)
    simp only [h1, h2]
  · have h := isProjFrame_transport (hh t (d (x, y))) (hi t _) (hframe₀ (x, y)).isometry
      (hnear' t ht (x, y))
    have e : d (x, y) = (x, y) := by simp only [hd, hcy y hy]
    simpa only [e] using h

end PhysicsMath.Mathematics
