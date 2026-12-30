module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import PhysicsMath.Mathematics.MaximumPrinciple

/-!
# The equation `Δu = κ² u`

Maximum principle for the screened Poisson (modified Helmholtz) equation on `Fin d → ℝ`, and what
follows for bounded solutions on the whole space and on a half-space. Pure analysis; no physical
assumption is used.

## Main results
- `le_of_forall_frontier_le_of_mul_le_laplacian`: maximum principle for `k u ≤ Δu`, `k > 0`
- `eq_zero_of_laplacian_eq_of_bounded`: a bounded solution on the whole space vanishes
- `abs_le_mul_exp_of_halfSpace`: a bounded solution on a half-space decays at least as
  `M exp(-κ x_i)`, where `M` bounds it on the boundary
- `laplacian_sq`: `Δ(f²) = 2 |∇f|² + 2 f Δf`
- `eq_zero_of_laplacian_eq_of_sum_sq_eventually_eq`: with `Δv = c v`, `c > 0`, and `|v|` constant
  near a point, `v` and its first derivatives vanish there

## References
- L. C. Evans, *Partial Differential Equations*, §6.4
-/

@[expose] public section

open Filter Set Metric
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {d : ℕ} {u f : (Fin d → ℝ) → ℝ} {U : Set (Fin d → ℝ)} {x : Fin d → ℝ} {κ M C k : ℝ}

/-- **Maximum principle**: if `k u ≤ Δu` with `k > 0` on a bounded open set, then `u` is at most
`M ≥ 0` if it is at most `M` on the boundary. -/
theorem le_of_forall_frontier_le_of_mul_le_laplacian (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hc : ContinuousOn u (closure U)) (h2 : ContDiffOn ℝ 2 u U)
    (hk : 0 < k) (hΔ : ∀ y ∈ U, k * u y ≤ laplacian u y) (hM0 : 0 ≤ M)
    (hM : ∀ y ∈ frontier U, u y ≤ M) (hx : x ∈ U) : u x ≤ M := by
  obtain ⟨z, hz, hzmax⟩ := hb.isCompact_closure.exists_isMaxOn ⟨x, subset_closure hx⟩ hc
  refine (hzmax (subset_closure hx)).trans ?_
  by_cases hzU : z ∈ U
  · have huz : ContDiffAt ℝ 2 u z := h2.contDiffAt (hU.mem_nhds hzU)
    have hlm : IsLocalMax u z := hzmax.isLocalMax (mem_of_superset (hU.mem_nhds hzU)
      subset_closure)
    have hle : laplacian u z ≤ 0 := Finset.sum_nonpos fun i _ =>
      partialDeriv_partialDeriv_nonpos_of_isLocalMax huz hlm i
    exact (nonpos_of_mul_nonpos_right ((hΔ z hzU).trans hle) hk).trans hM0
  · exact hM z (by rw [hU.frontier_eq]; exact ⟨hz, hzU⟩)

/-- The comparison function `|x|² + 2d/κ²` satisfies `Δφ ≤ κ² φ`. -/
theorem laplacian_radiusSq_le (hκ : 0 < κ) (x : Fin d → ℝ) :
    laplacian radiusSq x ≤ κ ^ 2 * (radiusSq x + 2 * d / κ ^ 2) := by
  rw [laplacian_radiusSq, mul_add, mul_div_cancel₀ _ (pow_pos hκ 2).ne']
  exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg κ) (radiusSq_nonneg x))

theorem sq_norm_le_radiusSq (x : Fin d → ℝ) : ‖x‖ ^ 2 ≤ radiusSq x := by
  rw [← radius_sq]
  exact pow_le_pow_left₀ (norm_nonneg x) (norm_le_radius x) 2

/-- `∂_j exp(-κ x_i) = -κ δ_ij exp(-κ x_i)`. -/
theorem partialDeriv_exp_neg_mul (κ c : ℝ) (i j : Fin d) (x : Fin d → ℝ) :
    partialDeriv j (fun y => c * Real.exp (-κ * y i)) x
      = (if i = j then -κ else 0) * (c * Real.exp (-κ * x i)) := by
  have h : HasFDerivAt (fun y : Fin d → ℝ => c * Real.exp (-κ * y i))
      (c • (Real.exp (-κ * x i)
        • ((-κ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i))) x :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.const_mul
      (-κ)).exp).const_mul c
  rw [partialDeriv, h.fderiv]
  simp only [_root_.smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  split
  · ring
  · ring

theorem contDiff_const_mul_exp_neg_mul (κ c : ℝ) (i : Fin d) {n : ℕ∞ω} :
    ContDiff ℝ n fun y : Fin d → ℝ => c * Real.exp (-κ * y i) :=
  contDiff_const.mul (contDiff_const.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff).exp

/-- `Δ exp(-κ x_i) = κ² exp(-κ x_i)`. -/
theorem laplacian_exp_neg_mul (κ c : ℝ) (i : Fin d) (x : Fin d → ℝ) :
    laplacian (fun y => c * Real.exp (-κ * y i)) x = κ ^ 2 * (c * Real.exp (-κ * x i)) := by
  have h : ∀ j : Fin d, partialDeriv j (partialDeriv j fun y => c * Real.exp (-κ * y i)) x
      = if i = j then κ ^ 2 * (c * Real.exp (-κ * x i)) else 0 := by
    intro j
    have h1 : partialDeriv j (fun y : Fin d → ℝ => c * Real.exp (-κ * y i))
        = fun y => ((if i = j then -κ else 0) * c) * Real.exp (-κ * y i) := by
      funext y
      rw [partialDeriv_exp_neg_mul, mul_assoc]
    rw [h1, partialDeriv_exp_neg_mul]
    split
    · ring
    · ring
  rw [laplacian, Finset.sum_congr rfl fun j _ => h j, Finset.sum_ite_eq]
  exact ite_eq_left (Finset.mem_univ i)

/-- One side of the decay estimate on a half-space. -/
theorem le_mul_exp_of_halfSpace (i : Fin d) (hκ : 0 < κ)
    (hc : ContinuousOn u {y | 0 ≤ y i}) (h2 : ContDiffOn ℝ 2 u {y | 0 < y i})
    (hΔ : ∀ y, 0 < y i → laplacian u y = κ ^ 2 * u y) (hC : ∀ y, 0 ≤ y i → u y ≤ C)
    (hM0 : 0 ≤ M) (hM : ∀ y, y i = 0 → u y ≤ M) (hx : 0 < x i) :
    u x ≤ M * Real.exp (-κ * x i) := by
  set c : ℝ := 2 * d / κ ^ 2 with hcdef
  have hc0 : 0 ≤ c := by positivity
  set H : Set (Fin d → ℝ) := {y | 0 < y i} with hH
  have hHo : IsOpen H := isOpen_lt continuous_const (continuous_apply i)
  have key : ∀ ε > 0, u x ≤ M * Real.exp (-κ * x i) + ε * (radiusSq x + c) := by
    intro ε hε
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ‖x‖ < R ∧ C ≤ ε * R ^ 2 := by
      have h1 : Tendsto (fun R : ℝ => ε * R ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop hε
      exact ((eventually_gt_atTop ‖x‖).and (h1.eventually_ge_atTop C)).exists
    set w : (Fin d → ℝ) → ℝ := fun y =>
      u y + (-1) * (M * Real.exp (-κ * y i)) + (-ε) * (radiusSq y + c) with hw
    set U : Set (Fin d → ℝ) := H ∩ ball 0 R with hU
    have hUo : IsOpen U := hHo.inter isOpen_ball
    have hclH : closure H ⊆ {y : Fin d → ℝ | 0 ≤ y i} :=
      closure_minimal (fun y hy => le_of_lt (α := ℝ) hy)
        (isClosed_le continuous_const (continuous_apply i))
    have hcl : closure U ⊆ {y : Fin d → ℝ | 0 ≤ y i} :=
      (closure_mono inter_subset_left).trans hclH
    have hwc : ContinuousOn w (closure U) := by
      have := hc.mono hcl
      simp only [hw]
      fun_prop
    have hquad : ∀ {n : ℕ∞ω}, ContDiff ℝ n fun y : Fin d → ℝ => radiusSq y + c :=
      contDiff_radiusSq.add contDiff_const
    have hw2 : ContDiffOn ℝ 2 w U :=
      ((h2.mono inter_subset_left).add (contDiffOn_const.mul
        (contDiff_const_mul_exp_neg_mul κ M i).contDiffOn)).add
          (contDiffOn_const.mul hquad.contDiffOn)
    have hwΔ : ∀ y ∈ U, κ ^ 2 * w y ≤ laplacian w y := by
      intro y hy
      have huy : ContDiffAt ℝ 2 u y := h2.contDiffAt (hHo.mem_nhds hy.1)
      have he : ContDiffAt ℝ 2 (fun z : Fin d → ℝ => M * Real.exp (-κ * z i)) y :=
        (contDiff_const_mul_exp_neg_mul κ M i).contDiffAt
      have h1 : ContDiffAt ℝ 2 (fun z => u z + (-1) * (M * Real.exp (-κ * z i))) y :=
        huy.add (contDiffAt_const.mul he)
      have hq : laplacian (fun z : Fin d → ℝ => radiusSq z + c) y
          = laplacian radiusSq y := by
        have h := laplacian_add_const_mul (f := radiusSq) (g := fun _ => c)
          (contDiff_radiusSq.contDiffAt (x := y)) contDiffAt_const 1
        simpa using h
      have hL : laplacian w y = κ ^ 2 * u y + (-1) * (κ ^ 2 * (M * Real.exp (-κ * y i)))
          + (-ε) * laplacian radiusSq y := by
        simp only [hw]
        rw [laplacian_add_const_mul h1 hquad.contDiffAt, laplacian_add_const_mul huy he,
          hΔ y hy.1, laplacian_exp_neg_mul, hq]
      rw [hL]
      have := mul_le_mul_of_nonneg_left (laplacian_radiusSq_le hκ y) hε.le
      rw [← hcdef] at this
      simp only [hw]
      linear_combination this
    have hwfr : ∀ y ∈ frontier U, w y ≤ 0 := by
      intro y hy
      have hyi : 0 ≤ y i := hcl (frontier_subset_closure hy)
      have hq0 : 0 ≤ ε * (radiusSq y + c) :=
        mul_nonneg hε.le (add_nonneg (radiusSq_nonneg y) hc0)
      have he0 : 0 ≤ M * Real.exp (-κ * y i) := mul_nonneg hM0 (Real.exp_pos _).le
      simp only [hw]
      rcases frontier_inter_subset H (ball 0 R) hy with ⟨hyf, -⟩ | ⟨-, hyf⟩
      · have hy0 : y i = 0 := by
          have hsub := (continuous_apply i : Continuous fun y : Fin d → ℝ => y i)
            |>.frontier_preimage_subset (Ioi (0 : ℝ))
          have := hsub hyf
          rwa [frontier_Ioi] at this
        have h1 := hM y hy0
        rw [hy0, mul_zero, Real.exp_zero, mul_one]
        linarith
      · have hyR : ‖y‖ = R := by
          simpa [dist_eq_norm] using mem_sphere.1 (frontier_ball_subset_sphere hyf)
        have h1 : R ^ 2 ≤ radiusSq y + c := by
          rw [← hyR]
          exact (sq_norm_le_radiusSq y).trans (le_add_of_nonneg_right hc0)
        have h3 := mul_le_mul_of_nonneg_left h1 hε.le
        linarith [hC y hyi, hR.2]
    have hxU : x ∈ U := ⟨hx, mem_ball_zero_iff.2 hR.1⟩
    have := le_of_forall_frontier_le_of_mul_le_laplacian hUo
      (isBounded_ball.subset inter_subset_right) hwc hw2 (pow_pos hκ 2) hwΔ le_rfl hwfr hxU
    simp only [hw] at this
    linarith
  have hlim : Tendsto (fun ε : ℝ => M * Real.exp (-κ * x i) + ε * (radiusSq x + c)) (𝓝[>] 0)
      (𝓝 (M * Real.exp (-κ * x i))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ ?_)
    rw [zero_mul, add_zero]
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

/-- **Decay on a half-space**: a bounded solution of `Δu = κ² u` in `x_i > 0`, continuous up to
the boundary, with `|u| ≤ M` on the boundary satisfies `|u x| ≤ M exp(-κ x_i)`. -/
theorem abs_le_mul_exp_of_halfSpace (i : Fin d) (hκ : 0 < κ)
    (hc : ContinuousOn u {y | 0 ≤ y i}) (h2 : ContDiffOn ℝ 2 u {y | 0 < y i})
    (hΔ : ∀ y, 0 < y i → laplacian u y = κ ^ 2 * u y) (hC : ∀ y, 0 ≤ y i → |u y| ≤ C)
    (hM : ∀ y, y i = 0 → |u y| ≤ M) (hx : 0 ≤ x i) : |u x| ≤ M * Real.exp (-κ * x i) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 rfl)
  rcases hx.eq_or_lt with hx0 | hx0
  · rw [← hx0, mul_zero, Real.exp_zero, mul_one]
    exact hM x hx0.symm
  have hn2 : ContDiffOn ℝ 2 (fun y => (-1) * u y) {y : Fin d → ℝ | 0 < y i} :=
    contDiffOn_const.mul h2
  have hnΔ : ∀ y : Fin d → ℝ, 0 < y i →
      laplacian (fun y => (-1) * u y) y = κ ^ 2 * ((-1) * u y) := by
    intro y hy
    have h := laplacian_add_const_mul (f := fun _ => 0) (g := u) (x := y) contDiffAt_const
      (h2.contDiffAt ((isOpen_lt continuous_const (continuous_apply i)).mem_nhds hy)) (-1)
    simp only [zero_add, laplacian_const] at h
    rw [h, hΔ y hy]
    ring
  have h1 := le_mul_exp_of_halfSpace (C := C) i hκ hc h2 hΔ
    (fun y hy => (le_abs_self _).trans (hC y hy)) hM0
    (fun y hy => (le_abs_self _).trans (hM y hy)) hx0
  have h3 := le_mul_exp_of_halfSpace (u := fun y => (-1) * u y) (C := C) i hκ
    (continuousOn_const.mul hc) hn2 hnΔ
    (fun y hy => by rw [neg_one_mul]; exact (neg_le_abs _).trans (hC y hy)) hM0
    (fun y hy => by rw [neg_one_mul]; exact (neg_le_abs _).trans (hM y hy)) hx0
  exact abs_le.2 ⟨by linarith, h1⟩

/-- **On the whole space** the only bounded solution of `Δu = κ² u` with `κ > 0` is zero. -/
theorem eq_zero_of_laplacian_eq_of_bounded (hκ : 0 < κ) (h2 : ContDiff ℝ 2 u)
    (hΔ : ∀ y, laplacian u y = κ ^ 2 * u y) (hC : ∀ y, |u y| ≤ C) (x : Fin d → ℝ) :
    u x = 0 := by
  cases d with
  | zero =>
    have h := hΔ x
    rw [laplacian, Fin.sum_univ_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (pow_pos hκ 2).ne'
  | succ n =>
    -- Apply the half-space estimate to translates, ever further from the boundary.
    have key : ∀ t : ℝ, 0 ≤ t → |u x| ≤ C * Real.exp (-κ * t) := by
      intro t ht
      set v : Fin (n + 1) → ℝ := Function.update x 0 (x 0 - t) with hv
      set g : (Fin (n + 1) → ℝ) → ℝ := fun y => u (y + v) with hg
      have hg2 : ContDiff ℝ 2 g := h2.comp (contDiff_id.add contDiff_const)
      have hshift : ∀ (i : Fin (n + 1)) (h : (Fin (n + 1) → ℝ) → ℝ),
          partialDeriv i (fun y => h (y + v)) = fun y => partialDeriv i h (y + v) := by
        intro i h
        funext y
        rw [partialDeriv, partialDeriv, fderiv_comp_add_right]
      have hgΔ : ∀ y, laplacian g y = κ ^ 2 * g y := by
        intro y
        have : laplacian g y = laplacian u (y + v) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hg, hshift i u, hshift i (partialDeriv i u)]
        rw [this, hΔ]
      have h := abs_le_mul_exp_of_halfSpace (u := g) (C := C) (M := C)
        (x := Function.update 0 0 t) 0 hκ hg2.continuous.continuousOn hg2.contDiffOn
        (fun y _ => hgΔ y) (fun y _ => hC _) (fun y _ => hC _) (by simpa using ht)
      have he : Function.update (0 : Fin (n + 1) → ℝ) 0 t + v = x := by
        funext j
        rcases eq_or_ne j 0 with rfl | hj
        · simp [hv]
        · simp [hv, hj]
      simpa only [hg, he, Function.update_self] using h
    have hlim : Tendsto (fun t : ℝ => C * Real.exp (-κ * t)) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.comp
        ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos hκ))
      simpa using h.const_mul C
    exact abs_nonpos_iff.1 (ge_of_tendsto hlim ((eventually_ge_atTop 0).mono key))

/-- `Δ(f²) = 2 ∑ (∂_i f)² + 2 f Δf`. -/
theorem laplacian_sq (hf : ContDiffAt ℝ 2 f x) :
    laplacian (fun y => f y ^ 2) x
      = 2 * ∑ i, partialDeriv i f x ^ 2 + 2 * f x * laplacian f x := by
  have h : ∀ i, partialDeriv i (partialDeriv i fun y => f y ^ 2) x
      = 2 * partialDeriv i f x ^ 2 + 2 * f x * partialDeriv i (partialDeriv i f) x := by
    intro i
    have h1 : partialDeriv i (fun y => f y ^ 2)
        =ᶠ[𝓝 x] fun y => 2 * f y * partialDeriv i f y := by
      filter_upwards [hf.eventually (by simp)] with y hy
      have hd := (hy.differentiableAt two_ne_zero).hasFDerivAt.pow 2
      simp [partialDeriv, hd.fderiv]
    have hfd := (hf.differentiableAt two_ne_zero).hasFDerivAt
    have hpd := (differentiableAt_partialDeriv_of_contDiffAt hf i).hasFDerivAt
    have h2 := (hfd.const_mul 2).mul hpd
    rw [partialDeriv_congr_of_eventuallyEq h1]
    have h3 : (fun y => 2 * f y * partialDeriv i f y)
        = (fun y => 2 * f y) * partialDeriv i f := by
      funext y
      rw [Pi.mul_apply]
    rw [h3, partialDeriv, h2.fderiv]
    simp only [partialDeriv, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  simp only [laplacian, h, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- If `Δv_i = c v_i` at `x` with `c > 0` and `∑ v_i²` is constant near `x`, then all `v_i` and
their first derivatives vanish at `x`. -/
theorem eq_zero_of_laplacian_eq_of_sum_sq_eventually_eq {d : ℕ} {ι : Type*} [Fintype ι]
    {v : ι → (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} {c C : ℝ} (hv : ∀ i, ContDiff ℝ 2 (v i))
    (hc : 0 < c) (hΔ : ∀ i, laplacian (v i) x = c * v i x)
    (hsum : (fun y => ∑ i, v i y ^ 2) =ᶠ[𝓝 x] fun _ => C) (i : ι) :
    v i x = 0 ∧ ∀ k, partialDeriv k (v i) x = 0 := by
  have h0 := laplacian_congr_of_eventuallyEq hsum
  rw [laplacian_const] at h0
  have hlap : laplacian (fun y => ∑ i, v i y ^ 2) x = ∑ i, laplacian (fun y => v i y ^ 2) x := by
    simp only [laplacian]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ =>
      partialDeriv_partialDeriv_sum (fun i => (hv i).pow 2) k x
  have hterm : ∀ i, laplacian (fun y => v i y ^ 2) x
      = 2 * ∑ k, partialDeriv k (v i) x ^ 2 + 2 * c * v i x ^ 2 := by
    intro i
    rw [laplacian_sq (hv i).contDiffAt, hΔ i]
    ring
  rw [hlap] at h0
  have hc' : 0 < 2 * c := mul_pos two_pos hc
  have hnn : ∀ i, 0 ≤ 2 * ∑ k, partialDeriv k (v i) x ^ 2 := fun i =>
    mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
    rw [hterm]
    exact add_nonneg (hnn i) (mul_nonneg hc'.le (sq_nonneg _))).1 h0
  have h := hz i (Finset.mem_univ i)
  rw [hterm] at h
  have h1 := (add_eq_zero_iff_of_nonneg (hnn i) (mul_nonneg hc'.le (sq_nonneg _))).1 h
  refine ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h1.2).resolve_left hc'.ne'), fun k => ?_⟩
  have h2 := (mul_eq_zero.1 h1.1).resolve_left two_ne_zero
  exact eq_zero_of_pow_eq_zero
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 h2 k (Finset.mem_univ k))

end PhysicsMath.Mathematics
