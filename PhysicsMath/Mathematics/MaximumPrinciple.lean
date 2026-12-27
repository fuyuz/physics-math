module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import PhysicsMath.Mathematics.Radius

/-!
# Harmonic functions and the maximum principle

The Laplacian on `Fin d → ℝ`, the weak maximum principle and what follows for the uniqueness of
harmonic functions. Pure analysis; no physical assumption is used.

## Main definitions
- `laplacian f x = ∑ ∂_i ∂_i f`
- `IsHarmonicOn u U`: `u` is `C²` on `U` and `Δu = 0` there

## Main results
- `le_of_forall_frontier_le`: the weak maximum principle for subharmonic functions
- `IsHarmonicOn.eqOn_of_eqOn_frontier`: uniqueness for given boundary values
- `IsHarmonicOn.eqOn_zero_of_tendsto`: uniqueness on unbounded sets with decay at infinity

## References
- L. C. Evans, *Partial Differential Equations*, §2.2
-/

@[expose] public section

open Filter Set Metric
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {d : ℕ} {u v : (Fin d → ℝ) → ℝ} {U : Set (Fin d → ℝ)} {x : Fin d → ℝ}

/-- The Laplacian `Δf = ∑ ∂_i ∂_i f`. -/
noncomputable def laplacian (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i, partialDeriv i (partialDeriv i f) x

theorem partialDeriv_congr_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : (Fin d → ℝ) → E} (h : f =ᶠ[𝓝 x] g) (i : Fin d) :
    partialDeriv i f x = partialDeriv i g x := by
  simp only [partialDeriv, h.fderiv_eq]

theorem partialDeriv_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : (Fin d → ℝ) → E} (h : f =ᶠ[𝓝 x] g) (i : Fin d) :
    partialDeriv i f =ᶠ[𝓝 x] partialDeriv i g :=
  h.eventuallyEq_nhds.mono fun _ hy => partialDeriv_congr_of_eventuallyEq hy i

theorem laplacian_congr_of_eventuallyEq {f g : (Fin d → ℝ) → ℝ} (h : f =ᶠ[𝓝 x] g) :
    laplacian f x = laplacian g x :=
  Finset.sum_congr rfl fun i _ =>
    partialDeriv_congr_of_eventuallyEq (partialDeriv_eventuallyEq h i) i

theorem differentiableAt_partialDeriv_of_contDiffAt {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin d) : DifferentiableAt ℝ (partialDeriv i f) x :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

/-- `Δ(f + c g) = Δf + c Δg` at a point where both are `C²`. -/
theorem laplacian_add_const_mul {f g : (Fin d → ℝ) → ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (c : ℝ) :
    laplacian (fun y => f y + c * g y) x = laplacian f x + c * laplacian g x := by
  simp only [laplacian, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : partialDeriv i (fun y => f y + c * g y)
      =ᶠ[𝓝 x] fun y => partialDeriv i f y + c * partialDeriv i g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    have hfd := hfy.differentiableAt two_ne_zero
    have hgd := hgy.differentiableAt two_ne_zero
    rw [partialDeriv_add hfd (hgd.const_mul c), partialDeriv_const_mul c hgd]
  have hfd := differentiableAt_partialDeriv_of_contDiffAt hf i
  have hgd := differentiableAt_partialDeriv_of_contDiffAt hg i
  rw [partialDeriv_congr_of_eventuallyEq h, partialDeriv_add hfd (hgd.const_mul c),
    partialDeriv_const_mul c hgd]

/-- `Δ|x|² = 2d`. -/
theorem laplacian_radiusSq (x : Fin d → ℝ) : laplacian radiusSq x = 2 * d := by
  have h : ∀ i : Fin d, partialDeriv i radiusSq = fun y => 2 * y i := by
    intro i
    funext y
    have h0 : y + (0 : ℝ) • (Pi.single i 1 : Fin d → ℝ) = y := by simp
    have h1 := hasDerivAt_line_partialDeriv (f := radiusSq) (x := y) (i := i) (t := 0)
      (contDiff_radiusSq.contDiffAt.differentiableAt (n := 1) one_ne_zero)
    rw [h0] at h1
    simpa using h1.unique (hasDerivAt_radiusSq_line y i 0)
  have h2 : ∀ i : Fin d, partialDeriv i (partialDeriv i radiusSq) x = 2 := by
    intro i
    have hp : partialDeriv i (fun y : Fin d → ℝ => y i) x = 1 := by
      have hc : HasFDerivAt (fun y : Fin d → ℝ => y i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt
      simp [partialDeriv, hc.fderiv]
    rw [h, partialDeriv_const_mul _ (differentiableAt_apply i x), hp, mul_one]
  simp [laplacian, h2, mul_comm]

/-- The second derivative along a coordinate line is not positive at a local maximum. -/
theorem partialDeriv_partialDeriv_nonpos_of_isLocalMax {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x) (i : Fin d) :
    partialDeriv i (partialDeriv i f) x ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  set e : Fin d → ℝ := Pi.single i 1
  have h0 : x + (0 : ℝ) • e = x := by simp
  have hline : Tendsto (fun s : ℝ => x + s • e) (𝓝 0) (𝓝 x) :=
    Continuous.tendsto' (by fun_prop) _ _ h0
  have hd1 : deriv (fun s : ℝ => f (x + s • e)) =ᶠ[𝓝 0]
      fun s => partialDeriv i f (x + s • e) := by
    filter_upwards [hline.eventually (hf.eventually (by simp))] with s hs
    exact (hasDerivAt_line_partialDeriv (hs.differentiableAt two_ne_zero)).deriv
  have hd2 : deriv (deriv fun s : ℝ => f (x + s • e)) 0 = partialDeriv i (partialDeriv i f) x := by
    rw [hd1.deriv_eq]
    have := hasDerivAt_line_partialDeriv (f := partialDeriv i f) (x := x) (i := i) (t := 0)
      (by rw [h0]; exact differentiableAt_partialDeriv_of_contDiffAt hf i)
    rw [h0] at this
    exact this.deriv
  have hmax' : IsLocalMax (fun s : ℝ => f (x + s • e)) 0 := by
    have := hline.eventually hmax
    simpa only [IsLocalMax, IsMaxFilter, h0] using this
  have hmin : IsLocalMin (fun s : ℝ => f (x + s • e)) 0 := by
    refine isLocalMin_of_deriv_deriv_pos (by rwa [hd2]) hmax'.deriv_eq_zero ?_
    refine ContinuousAt.comp (f := fun s : ℝ => x + s • e) (g := f) ?_ (by fun_prop)
    rw [h0]
    exact hf.continuousAt
  have hconst : (fun s : ℝ => f (x + s • e)) =ᶠ[𝓝 0] fun _ => f x := by
    filter_upwards [hmax', hmin] with s h₁ h₂
    simp only [h0] at h₁ h₂
    exact le_antisymm h₁ h₂
  have : deriv (deriv fun s : ℝ => f (x + s • e)) 0 = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  exact hpos.ne' (hd2.symm.trans this)

/-- **Weak maximum principle**: a subharmonic function on a bounded open set is bounded by its
values on the boundary. -/
theorem le_of_forall_frontier_le [NeZero d] (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hc : ContinuousOn u (closure U)) (h2 : ContDiffOn ℝ 2 u U)
    (hΔ : ∀ y ∈ U, 0 ≤ laplacian u y) {M : ℝ} (hM : ∀ y ∈ frontier U, u y ≤ M) (hx : x ∈ U) :
    u x ≤ M := by
  have hK : IsCompact (closure U) := hb.isCompact_closure
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (continuous_radiusSq (d := d)).continuousOn
  have key : ∀ ε > 0, u x ≤ M + ε * C := by
    intro ε hε
    have hcv : ContinuousOn (fun y => u y + ε * radiusSq y) (closure U) := by fun_prop
    obtain ⟨z, hz, hzmax⟩ := hK.exists_isMaxOn ⟨x, subset_closure hx⟩ hcv
    have hzU : z ∉ U := by
      intro hzU
      have huz : ContDiffAt ℝ 2 u z := h2.contDiffAt (hU.mem_nhds hzU)
      have hlm : IsLocalMax (fun y => u y + ε * radiusSq y) z :=
        hzmax.isLocalMax (mem_of_superset (hU.mem_nhds hzU) subset_closure)
      have hle : laplacian (fun y => u y + ε * radiusSq y) z ≤ 0 :=
        Finset.sum_nonpos fun i _ => partialDeriv_partialDeriv_nonpos_of_isLocalMax
          (huz.add (contDiffAt_const.mul contDiff_radiusSq.contDiffAt)) hlm i
      rw [laplacian_add_const_mul huz contDiff_radiusSq.contDiffAt, laplacian_radiusSq] at hle
      have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
      have := hΔ z hzU
      have : 0 < ε * (2 * (d : ℝ)) := by positivity
      linarith
    have hzf : z ∈ frontier U := by
      rw [hU.frontier_eq]
      exact ⟨hz, hzU⟩
    have h1 : u x + ε * radiusSq x ≤ u z + ε * radiusSq z :=
      hzmax (subset_closure hx)
    have h3 : radiusSq z ≤ C := (le_abs_self _).trans (hC z hz)
    have h4 := mul_le_mul_of_nonneg_left h3 hε.le
    have h5 := mul_nonneg hε.le (radiusSq_nonneg x)
    linarith [hM z hzf]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x (subset_closure hx))
  refine (key (δ / (C + 1)) (by positivity)).trans ?_
  have : δ / (C + 1) * C ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- `u` is harmonic on `U`: it is `C²` there and `Δu = 0`. -/
structure IsHarmonicOn (u : (Fin d → ℝ) → ℝ) (U : Set (Fin d → ℝ)) : Prop where
  contDiffOn : ContDiffOn ℝ 2 u U
  laplacian_eq_zero : ∀ x ∈ U, laplacian u x = 0

@[simp]
theorem laplacian_const (c : ℝ) (x : Fin d → ℝ) : laplacian (fun _ => c) x = 0 := by
  have h : ∀ i : Fin d, partialDeriv i (fun _ : Fin d → ℝ => c) = fun _ => 0 := fun i =>
    funext fun y => partialDeriv_const i c y
  simp [laplacian, h]

theorem IsHarmonicOn.mono {V : Set (Fin d → ℝ)} (h : IsHarmonicOn u U) (hV : V ⊆ U) :
    IsHarmonicOn u V :=
  ⟨h.contDiffOn.mono hV, fun x hx => h.laplacian_eq_zero x (hV hx)⟩

theorem IsHarmonicOn.add_const_mul (hu : IsHarmonicOn u U) (hv : IsHarmonicOn v U)
    (hU : IsOpen U) (c : ℝ) : IsHarmonicOn (fun y => u y + c * v y) U := by
  refine ⟨hu.contDiffOn.add (contDiffOn_const.mul hv.contDiffOn), fun x hx => ?_⟩
  rw [laplacian_add_const_mul (hu.contDiffOn.contDiffAt (hU.mem_nhds hx))
    (hv.contDiffOn.contDiffAt (hU.mem_nhds hx)), hu.laplacian_eq_zero x hx,
    hv.laplacian_eq_zero x hx, mul_zero, add_zero]

/-- A harmonic function whose absolute value is at most `M` on the boundary of a bounded open set
is at most `M` in absolute value inside. -/
theorem IsHarmonicOn.abs_le [NeZero d] (h : IsHarmonicOn u U) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hc : ContinuousOn u (closure U)) {M : ℝ}
    (hM : ∀ y ∈ frontier U, |u y| ≤ M) (hx : x ∈ U) : |u x| ≤ M := by
  have hn : IsHarmonicOn (fun y => 0 + (-1) * u y) U :=
    IsHarmonicOn.add_const_mul ⟨contDiffOn_const, fun y _ => laplacian_const 0 y⟩ h hU (-1)
  have h1 := le_of_forall_frontier_le hU hb hc h.contDiffOn
    (fun y hy => (h.laplacian_eq_zero y hy).ge) (fun y hy => (le_abs_self _).trans (hM y hy)) hx
  have h2 := le_of_forall_frontier_le (u := fun y => 0 + (-1) * u y) (M := M) hU hb
    (by fun_prop) hn.contDiffOn (fun y hy => (hn.laplacian_eq_zero y hy).ge)
    (fun y hy => by linarith [(neg_le_abs (u y)).trans (hM y hy)]) hx
  exact _root_.abs_le.2 ⟨by linarith, h1⟩

/-- **Uniqueness**: two harmonic functions on a bounded open set that agree on its boundary are
equal. -/
theorem IsHarmonicOn.eqOn_of_eqOn_frontier [NeZero d] (hu : IsHarmonicOn u U)
    (hv : IsHarmonicOn v U) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hcu : ContinuousOn u (closure U)) (hcv : ContinuousOn v (closure U))
    (h : EqOn u v (frontier U)) : EqOn u v U := by
  intro x hx
  have := (hu.add_const_mul hv hU (-1)).abs_le (M := 0) hU hb (by fun_prop)
    (fun y hy => by simp [h hy]) hx
  have := abs_nonpos_iff.1 this
  linarith

/-- **Uniqueness with decay**: a harmonic function on an open set, possibly unbounded, that
vanishes on the boundary and tends to zero at infinity is zero. -/
theorem IsHarmonicOn.eqOn_zero_of_tendsto [NeZero d] (h : IsHarmonicOn u U) (hU : IsOpen U)
    (hc : ContinuousOn u (closure U)) (h0 : EqOn u 0 (frontier U))
    (hlim : Tendsto u (cocompact (Fin d → ℝ) ⊓ 𝓟 U) (𝓝 0)) : EqOn u 0 U := by
  intro x hx
  refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  have hev : ∀ᶠ y in cocompact (Fin d → ℝ), y ∈ U → |u y| < ε := by
    rw [← eventually_inf_principal]
    filter_upwards [hlim.eventually (ball_mem_nhds (0 : ℝ) hε)] with y hy
    simpa [Real.dist_eq] using hy
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 hev
  obtain ⟨R, hR⟩ := (hK.isBounded.insert x).subset_ball (0 : Fin d → ℝ)
  have hbig : ∀ y ∈ closure U, R ≤ dist y 0 → |u y| ≤ ε := by
    intro y hy hyR
    have hsub : closure U ∩ Kᶜ ⊆ closure (U ∩ Kᶜ) := by
      rw [inter_comm, inter_comm U]
      exact hK.isClosed.isOpen_compl.inter_closure
    have hyK : y ∉ K := fun hyK =>
      (mem_ball.1 (hR (mem_insert_of_mem _ hyK))).not_ge hyR
    have hne : NeBot (𝓝[U ∩ Kᶜ] y) := mem_closure_iff_nhdsWithin_neBot.1 (hsub ⟨hy, hyK⟩)
    have hct : Tendsto (fun z => |u z|) (𝓝[U ∩ Kᶜ] y) (𝓝 |u y|) :=
      ((hc y hy).mono (inter_subset_left.trans subset_closure)).abs
    refine le_of_tendsto hct ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hKs hz.2 hz.1).le
  have hV : IsOpen (U ∩ ball 0 R) := hU.inter isOpen_ball
  refine (h.mono inter_subset_left).abs_le hV (isBounded_ball.subset inter_subset_right)
    (hc.mono (closure_mono inter_subset_left)) (fun y hy => ?_)
    ⟨hx, hR (mem_insert _ _)⟩
  have hycl : y ∈ closure U := closure_mono inter_subset_left (frontier_subset_closure hy)
  rcases frontier_inter_subset U (ball 0 R) hy with ⟨hyf, -⟩ | ⟨-, hyf⟩
  · simp [h0 hyf, hε.le]
  · exact hbig y hycl (mem_sphere.1 (frontier_ball_subset_sphere hyf)).ge

end PhysicsMath.Mathematics
