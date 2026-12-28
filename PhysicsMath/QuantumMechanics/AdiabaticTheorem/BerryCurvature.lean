module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import PhysicsMath.Mathematics.RankOneSmooth
public import PhysicsMath.CondensedMatter.ChernInsulators.HallConductance
public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.BerryPhase
public import PhysicsMath.QuantumMechanics.MixedStates.Basic

/-!
# Berry's phase as the flux of a curvature

A unit vector `n(x, y)` that depends on two parameters, for instance the eigenvector of a
non-degenerate level. Berry's phase around the boundary of a rectangle is the integral over the
rectangle of the curvature `-2 Im ⟨∂ₓn, ∂ᵧn⟩`, which is `i tr (P [∂ₓP, ∂ᵧP])` with
`P = |n⟩⟨n|` and therefore does not depend on the phases of the vectors. For the eigenvectors of a
Hamiltonian it is expressed by the matrix elements of `∂H` and the energy differences (Berry's
formula).

## Physical assumptions
None beyond the description of the system: the family `n` (or `H`) is an input. That a slowly
driven state picks up Berry's phase is `AdiabaticTheorem/BerryPhase.lean`.

## Main definitions
- `boundaryBerryPhase n a₁ b₁ a₂ b₂`: Berry's phase around the boundary of a rectangle,
  anticlockwise
- `flatCurvature n q`: `-2 Im ⟨∂ₓn, ∂ᵧn⟩`

## Main results
- `boundaryBerryPhase_eq_integral`: **Berry's phase is the flux of the curvature**
- `flatCurvature_eq_trace`: the curvature is `i tr (P [∂ₓP, ∂ᵧP])`
- `berryCurvature_eq_sum_of_nondegenerate`: **Berry's formula** with the energy denominators

## Not covered
Surfaces other than the image of a rectangle, the Chern number of a closed surface in general,
degenerate levels (`WilczekZee.lean`).

## References
- M. V. Berry, *Quantal phase factors accompanying adiabatic changes*, Proc. R. Soc. Lond. A
  **392**, 45 (1984)
- B. Simon, *Holonomy, the quantum adiabatic theorem, and Berry's phase*, Phys. Rev. Lett. **51**,
  2167 (1983)
-/

@[expose] public section

open Set MeasureTheory InnerProductSpace intervalIntegral Matrix
open scoped InnerProductSpace Real

namespace PhysicsMath.QuantumMechanics.AdiabaticTheorem

open PhysicsMath.QuantumMechanics.MixedStates PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.ChernInsulators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Berry's phase around the boundary** of the rectangle `[a₁, b₁] × [a₂, b₂]`, anticlockwise:
the phases of the lower and right edges minus those of the upper and left edges. -/
noncomputable def boundaryBerryPhase (n : ℝ × ℝ → H) (a₁ b₁ a₂ b₂ : ℝ) : ℝ :=
  berryPhase (fun s => n (a₁ + s, a₂)) (b₁ - a₁) + berryPhase (fun s => n (b₁, a₂ + s)) (b₂ - a₂)
    - berryPhase (fun s => n (a₁ + s, b₂)) (b₁ - a₁)
    - berryPhase (fun s => n (a₁, a₂ + s)) (b₂ - a₂)

/-- The Berry curvature `-2 Im ⟨∂ₓn, ∂ᵧn⟩` of the unit vectors `n`, see
`flatCurvature_eq_trace`. -/
noncomputable def flatCurvature (n : ℝ × ℝ → H) (q : ℝ × ℝ) : ℝ :=
  -2 * (⟪fderiv ℝ n q (1, 0), fderiv ℝ n q (0, 1)⟫_ℂ).im

/-- **Berry's phase around the boundary of a rectangle is the flux of the curvature** through it,
for a twice continuously differentiable family of vectors on a neighbourhood of the rectangle. For
unit vectors the left side is Berry's phase. -/
theorem boundaryBerryPhase_eq_integral {n : ℝ × ℝ → H} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hn : ContDiffOn ℝ 2 n U) {a₁ b₁ a₂ b₂ : ℝ}
    (h : uIcc a₁ b₁ ×ˢ uIcc a₂ b₂ ⊆ U) :
    boundaryBerryPhase n a₁ b₁ a₂ b₂
      = ∫ x in a₁..b₁, ∫ y in a₂..b₂, flatCurvature n (x, y) := by
  have hat : ∀ q ∈ U, ContDiffAt ℝ 2 n q := fun q hq => hn.contDiffAt (hU.mem_nhds hq)
  set A : ℝ × ℝ → ℝ × ℝ → ℝ := fun e q => -(⟪n q, fderiv ℝ n q e⟫_ℂ).im with hA
  have hD : ∀ q ∈ U, ∀ e : ℝ × ℝ, ContDiffAt ℝ 1 (fun q => fderiv ℝ n q e) q := fun q hq e =>
    ((hat q hq).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hAs : ∀ q ∈ U, ∀ e, ContDiffAt ℝ 1 (A e) q := fun q hq e =>
    (Complex.imCLM.contDiff.contDiffAt.comp q
      (((hat q hq).of_le one_le_two).inner ℂ (hD q hq e))).neg
  -- the curl of the connection is the curvature
  have hcurl : ∀ q ∈ U, fderiv ℝ (A (0, 1)) q (1, 0) - fderiv ℝ (A (1, 0)) q (0, 1)
      = flatCurvature n q := by
    intro q hq
    have hnd : DifferentiableAt ℝ n q := (hat q hq).differentiableAt two_ne_zero
    have hder : ∀ e f : ℝ × ℝ, fderiv ℝ (A e) q f
        = -(⟪n q, fderiv ℝ (fun q => fderiv ℝ n q e) q f⟫_ℂ
          + ⟪fderiv ℝ n q f, fderiv ℝ n q e⟫_ℂ).im := by
      intro e f
      have hd := hnd.hasFDerivAt.inner ℂ ((hD q hq e).differentiableAt one_ne_zero).hasFDerivAt
      have h2 : HasFDerivAt (A e) _ q := (Complex.imCLM.hasFDerivAt.comp q hd).neg
      rw [h2.fderiv]
      simp [fderivInnerCLM_apply]
    have hsym : fderiv ℝ (fun q => fderiv ℝ n q (0, 1)) q (1, 0)
        = fderiv ℝ (fun q => fderiv ℝ n q (1, 0)) q (0, 1) := by
      have hs : IsSymmSndFDerivAt ℝ n q := (hat q hq).isSymmSndFDerivAt (by simp)
      have hd : DifferentiableAt ℝ (fderiv ℝ n) q :=
        ((hat q hq).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have key : ∀ a b : ℝ × ℝ, fderiv ℝ (fun x => fderiv ℝ n x b) q a
          = fderiv ℝ (fderiv ℝ n) q a b := by
        intro a b
        rw [fderiv_clm_apply hd (differentiableAt_const b)]
        simp
      rw [key, key, hs]
    rw [hder, hder, hsym, flatCurvature,
      ← inner_conj_symm (fderiv ℝ n q (0, 1)) (fderiv ℝ n q (1, 0))]
    simp only [Complex.add_im, Complex.conj_im]
    ring
  -- Green's theorem
  have hf : ∀ e, ∀ q ∈ U, HasFDerivAt (A e) (fderiv ℝ (A e) q) q := fun e q hq =>
    ((hAs q hq e).differentiableAt one_ne_zero).hasFDerivAt
  have hsub : Ioo (min a₁ b₁) (max a₁ b₁) ×ˢ Ioo (min a₂ b₂) (max a₂ b₂) \ ∅ ⊆ U := by
    refine sdiff_subset.trans (Subset.trans ?_ h)
    exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hAc : ∀ e, ContinuousOn (A e) U := fun e q hq =>
    (hAs q hq e).continuousAt.continuousWithinAt
  have hcont : ∀ e v, ContinuousOn (fun q => fderiv ℝ (A e) q v) U := fun e v q hq =>
    (((hAs q hq e).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have key := integral2_divergence_prod_of_hasFDerivAt_off_countable
    (A (0, 1)) (fun q => -A (1, 0) q) (fderiv ℝ (A (0, 1))) (fun q => -fderiv ℝ (A (1, 0)) q)
    a₁ a₂ b₁ b₂ ∅ countable_empty ((hAc _).mono h) ((hAc _).mono h).neg
    (fun q hq => hf _ q (hsub hq)) (fun q hq => (hf _ q (hsub ⟨hq.1, hq.2⟩)).neg)
    (((hcont _ _).add (hcont (1, 0) (0, 1)).neg |>.mono h).integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc))
  have hcurv : (∫ x in a₁..b₁, ∫ y in a₂..b₂, flatCurvature n (x, y))
      = ∫ x in a₁..b₁, ∫ y in a₂..b₂, fderiv ℝ (A (0, 1)) (x, y) (1, 0)
        + (-fderiv ℝ (A (1, 0)) (x, y)) (0, 1) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    refine intervalIntegral.integral_congr fun y hy => ?_
    simp only [_root_.neg_apply, ← sub_eq_add_neg]
    exact (hcurl _ (h ⟨hx, hy⟩)).symm
  -- the edges as integrals of the connection
  have hx : ∀ y ∈ uIcc a₂ b₂, berryPhase (fun s => n (a₁ + s, y)) (b₁ - a₁)
      = ∫ x in a₁..b₁, A (1, 0) (x, y) := by
    intro y hy
    have e : ∀ s ∈ uIcc 0 (b₁ - a₁), (⟪n (a₁ + s, y), deriv (fun s => n (a₁ + s, y)) s⟫_ℂ).im
        = -A (1, 0) (a₁ + s, y) := by
      intro s hs
      have hm : a₁ + s ∈ uIcc a₁ b₁ := by
        have h1 := (mem_uIcc.1 hs)
        rw [mem_uIcc]
        rcases h1 with ⟨p, q⟩ | ⟨p, q⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
      have hd : HasDerivAt (fun s => n (a₁ + s, y)) (fderiv ℝ n (a₁ + s, y) (1, 0)) s :=
        ((hat _ (h ⟨hm, hy⟩)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt
          (f := fun s : ℝ => (a₁ + s, y)) s
          (((hasDerivAt_id s).const_add a₁).prodMk (hasDerivAt_const s y))
      rw [hd.deriv, hA, neg_neg]
    rw [berryPhase, intervalIntegral.integral_congr e, intervalIntegral.integral_neg, neg_neg,
      intervalIntegral.integral_comp_add_left (fun x => A (1, 0) (x, y)), add_zero,
      add_sub_cancel]
  have hy : ∀ x ∈ uIcc a₁ b₁, berryPhase (fun s => n (x, a₂ + s)) (b₂ - a₂)
      = ∫ y in a₂..b₂, A (0, 1) (x, y) := by
    intro x hx
    have e : ∀ s ∈ uIcc 0 (b₂ - a₂), (⟪n (x, a₂ + s), deriv (fun s => n (x, a₂ + s)) s⟫_ℂ).im
        = -A (0, 1) (x, a₂ + s) := by
      intro s hs
      have hm : a₂ + s ∈ uIcc a₂ b₂ := by
        have h1 := (mem_uIcc.1 hs)
        rw [mem_uIcc]
        rcases h1 with ⟨p, q⟩ | ⟨p, q⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
      have hd : HasDerivAt (fun s => n (x, a₂ + s)) (fderiv ℝ n (x, a₂ + s) (0, 1)) s :=
        ((hat _ (h ⟨hx, hm⟩)).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt
          (f := fun s : ℝ => (x, a₂ + s)) s
          ((hasDerivAt_const s x).prodMk ((hasDerivAt_id s).const_add a₂))
      rw [hd.deriv, hA, neg_neg]
    rw [berryPhase, intervalIntegral.integral_congr e, intervalIntegral.integral_neg, neg_neg,
      intervalIntegral.integral_comp_add_left (fun y => A (0, 1) (x, y)), add_zero,
      add_sub_cancel]
  rw [boundaryBerryPhase, hx a₂ left_mem_uIcc, hx b₂ right_mem_uIcc, hy b₁ right_mem_uIcc,
    hy a₁ left_mem_uIcc, hcurv, key]
  simp only [intervalIntegral.integral_neg]
  ring

/-- The derivative of `|a⟩⟨b|`. -/
private theorem hasDerivAt_rankOne {a b : ℝ → H} {a' b' : H} {t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t => rankOne ℂ (a t) (b t))
      (rankOne ℂ (a t) b' + rankOne ℂ a' (b t)) t := by
  have h : IsBoundedBilinearMap ℝ fun p : H × H => rankOne ℂ p.1 p.2 :=
    { add_left := fun x y z => by simp
      smul_left := fun c x y => by
        rw [← Complex.coe_smul c x, map_smul, _root_.smul_apply, Complex.coe_smul]
      add_right := fun x y z => by simp
      smul_right := fun c x y => by
        rw [← Complex.coe_smul c y, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
      bound := ⟨1, one_pos, fun x y => by rw [one_mul, norm_rankOne]⟩ }
  exact (h.hasFDerivAt (a t, b t)).comp_hasDerivAt t (ha.prodMk hb)

/-- **The curvature does not depend on the phases**: it is `i tr (P [∂ₓP, ∂ᵧP])` with the
projections `P = |n⟩⟨n|`. -/
theorem flatCurvature_eq_trace [FiniteDimensional ℂ H] {n : ℝ × ℝ → H} {q : ℝ × ℝ}
    (hn : ∀ᶠ p in nhds q, ‖n p‖ = 1) (hd : DifferentiableAt ℝ n q) :
    (flatCurvature n q : ℂ) = Complex.I * tr (rankOne ℂ (n q) (n q)
      * (fderiv ℝ (fun p => rankOne ℂ (n p) (n p)) q (1, 0)
          * fderiv ℝ (fun p => rankOne ℂ (n p) (n p)) q (0, 1)
        - fderiv ℝ (fun p => rankOne ℂ (n p) (n p)) q (0, 1)
          * fderiv ℝ (fun p => rankOne ℂ (n p) (n p)) q (1, 0))) := by
  have h1 : ‖n q‖ = 1 := hn.self_of_nhds
  have hnn : ⟪n q, n q⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, h1]
    simp
  have hP : ∀ e : ℝ × ℝ, fderiv ℝ (fun p => rankOne ℂ (n p) (n p)) q e
      = rankOne ℂ (fderiv ℝ n q e) (n q) + rankOne ℂ (n q) (fderiv ℝ n q e) := by
    intro e
    have hl : HasDerivAt _ _ _ := hd.hasFDerivAt.hasLineDerivAt e
    have hr : DifferentiableAt ℝ (fun p => rankOne ℂ (n p) (n p)) q := by
      have h : ContDiff ℝ 1 fun p : H × H => rankOne ℂ p.1 p.2 :=
        contDiff_rankOne contDiff_fst contDiff_snd
      exact (h.differentiable one_ne_zero (n q, n q)).comp q (hd.prodMk hd)
    refine HasDerivAt.unique (hr.hasFDerivAt.hasLineDerivAt e)
      ((hasDerivAt_rankOne hl hl).congr_deriv ?_)
    simp only [zero_smul, add_zero]
    exact add_comm _ _
  have hre : ∀ e : ℝ × ℝ, ⟪fderiv ℝ n q e, n q⟫_ℂ = -⟪n q, fderiv ℝ n q e⟫_ℂ := by
    intro e
    have hl : HasDerivAt _ _ _ := hd.hasFDerivAt.hasLineDerivAt e
    have h2 := hl.inner ℂ hl
    have h3 : HasDerivAt (fun t : ℝ => ⟪n (q + t • e), n (q + t • e)⟫_ℂ) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq ?_
      have hc : Continuous fun t : ℝ => q + t • e := by fun_prop
      have h4 : ∀ᶠ t in nhds (0 : ℝ), ‖n (q + t • e)‖ = 1 :=
        (hc.tendsto' 0 q (by simp)).eventually hn
      filter_upwards [h4] with t ht
      rw [inner_self_eq_norm_sq_to_K, ht]
      simp
    have h4 := h2.unique h3
    simp only [zero_smul, add_zero] at h4
    exact eq_neg_of_add_eq_zero_right h4
  have htr : ∀ a b : H, tr (rankOne ℂ (n q) (n q) * rankOne ℂ a b)
      = ⟪n q, a⟫_ℂ * ⟪b, n q⟫_ℂ := by
    intro a b
    rw [tr_mul_rankOne, rankOne_apply, inner_smul_right]
  have hmul : ∀ a b c d : H, rankOne ℂ a b * rankOne ℂ c d = ⟪b, c⟫_ℂ • rankOne ℂ a d := by
    intro a b c d
    ext x
    simp only [mul_apply_eq_comp, smul_apply, rankOne_apply, inner_smul_right, smul_smul]
    rw [mul_comm]
  have htr' : ∀ (c : ℂ) (a b : H), tr (rankOne ℂ (n q) (n q) * (c • rankOne ℂ a b))
      = c * (⟪n q, a⟫_ℂ * ⟪b, n q⟫_ℂ) := by
    intro c a b
    rw [mul_smul_comm, tr_smul, htr]
  have hsum : ∀ e f : ℝ × ℝ, tr (rankOne ℂ (n q) (n q)
        * ((rankOne ℂ (fderiv ℝ n q e) (n q) + rankOne ℂ (n q) (fderiv ℝ n q e))
          * (rankOne ℂ (fderiv ℝ n q f) (n q) + rankOne ℂ (n q) (fderiv ℝ n q f))))
      = ⟪fderiv ℝ n q e, fderiv ℝ n q f⟫_ℂ
        + ⟪n q, fderiv ℝ n q e⟫_ℂ * ⟪n q, fderiv ℝ n q f⟫_ℂ := by
    intro e f
    have hadd : ∀ A B : H →L[ℂ] H, tr (A + B) = tr A + tr B := fun A B => by
      simp [tr]
    simp only [add_mul, mul_add, hmul, hadd, htr', hnn, hre, one_smul, tr_smul, tr_rankOne]
    ring
  have hsub : ∀ A B : H →L[ℂ] H, tr (A - B) = tr A - tr B := fun A B => by simp [tr]
  rw [hP, hP, mul_sub, hsub, hsum, hsum, flatCurvature,
    ← inner_conj_symm (fderiv ℝ n q (0, 1)) (fderiv ℝ n q (1, 0))]
  have e : ∀ z w : ℂ, z + w - (starRingEnd ℂ z + w) = (2 * z.im : ℝ) * Complex.I := fun z w => by
    rw [add_sub_add_right_eq_sub, Complex.sub_conj]
  rw [mul_comm ⟪n q, fderiv ℝ n q (0, 1)⟫_ℂ, e]
  push_cast
  linear_combination (-(2 * (⟪fderiv ℝ n q (1, 0), fderiv ℝ n q (0, 1)⟫_ℂ).im : ℂ))
    * Complex.I_sq

/-- **Berry's formula**: the curvature of a non-degenerate band `a` of the Hamiltonians `H(k)` is
`∑_{b ≠ a} (⟨a|∂₁H|b⟩⟨b|∂₂H|a⟩ - ⟨a|∂₂H|b⟩⟨b|∂₁H|a⟩) / (E_b - E_a)²`. It is large where
another level comes close. Berry's phase of the band is the integral of `i` times it, see
`flatCurvature_eq_trace`. -/
theorem berryCurvature_eq_sum_of_nondegenerate {m : Type*} [Fintype m] [DecidableEq m]
    {Ham P : ℝ × ℝ → Matrix m m ℂ} {U : Matrix m m ℂ} {E : m → ℝ} {a : m} {k : ℝ × ℝ}
    (hH : SmoothMatrixAt 1 Ham k) (hP : SmoothMatrixAt 1 P k) (hidem : ∀ q, P q * P q = P q)
    (hcomm : ∀ q, Ham q * P q = P q * Ham q) (h : IsEigenbasis (Ham k) (P k) U E {a}) :
    berryCurvature P k = ∑ b ∈ ({a} : Finset m)ᶜ,
      ((Uᴴ * matrixDeriv (1, 0) Ham k * U) a b * (Uᴴ * matrixDeriv (0, 1) Ham k * U) b a
        - (Uᴴ * matrixDeriv (0, 1) Ham k * U) a b * (Uᴴ * matrixDeriv (1, 0) Ham k * U) b a)
          / ((E b - E a : ℝ) : ℂ) ^ 2 := by
  rw [← kuboSum_eq_berryCurvature hH hP hidem hcomm h, kuboSum, Finset.sum_singleton]

end PhysicsMath.QuantumMechanics.AdiabaticTheorem
