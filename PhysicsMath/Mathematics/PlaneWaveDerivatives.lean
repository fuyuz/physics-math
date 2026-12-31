module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhysicsMath.Mathematics.CrossCurl
public import PhysicsMath.Mathematics.ProductRule

/-!
# Derivatives of real plane waves

A field `g(k·x - ω t) a` on spacetime `(t, x₁, x₂, x₃)` with a constant vector `a`: its partial
derivatives, curl and divergence. Pure analysis; no physical assumption is used.

## Main results
- `partialDeriv_zero_wave`, `partialDeriv_succ_wave`, `partialDeriv_time_mul_wave`
- `spatialCurl_wave`: `∇ × (g a) = g' k × a`
- `spatialDiv_wave`: `∇ · (g a) = g' k · a`
- `eq_zero_of_forall_sin_wavePhase`
-/

@[expose] public section

open Matrix

namespace PhysicsMath.Mathematics

/-- The phase `k·x - ω t` of a plane wave, a linear function of the event. -/
noncomputable def wavePhase (k : Fin 3 → ℝ) (ω : ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ∑ j, k j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j.succ
    - ω • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0

variable {k : Fin 3 → ℝ} {ω g' : ℝ} {g : ℝ → ℝ} {x : Fin 4 → ℝ}

theorem wavePhase_apply (k : Fin 3 → ℝ) (ω : ℝ) (x : Fin 4 → ℝ) :
    wavePhase k ω x = ∑ j, k j * x j.succ - ω * x 0 := by
  simp [wavePhase]

theorem wavePhase_single_zero : wavePhase k ω (Pi.single 0 1) = -ω := by
  simp [wavePhase_apply, Fin.succ_ne_zero]

theorem wavePhase_single_succ (j : Fin 3) : wavePhase k ω (Pi.single j.succ 1) = k j := by
  have h : (0 : Fin 4) ≠ j.succ := (Fin.succ_ne_zero j).symm
  simp [wavePhase_apply, Pi.single_apply, Fin.succ_inj, h]

theorem wavePhase_single (κ : Fin 4) :
    wavePhase k ω (Pi.single κ 1) = (Matrix.vecCons (-ω) k : Fin 4 → ℝ) κ := by
  refine Fin.cases ?_ (fun j => ?_) κ
  · simp [wavePhase_single_zero]
  · simp [wavePhase_single_succ]

theorem contDiff_wavePhase {n : WithTop ℕ∞} : ContDiff ℝ n (wavePhase k ω) :=
  (wavePhase k ω).contDiff

theorem partialDeriv_wave (hg : HasDerivAt g g' (wavePhase k ω x)) (a : ℝ) (κ : Fin 4) :
    partialDeriv κ (fun y => g (wavePhase k ω y) * a) x
      = g' * a * wavePhase k ω (Pi.single κ 1) := by
  have h : HasFDerivAt (fun y => g (wavePhase k ω y) * a)
      (a • (g' • wavePhase k ω)) x :=
    (hg.comp_hasFDerivAt x (wavePhase k ω).hasFDerivAt).mul_const a
  rw [partialDeriv, h.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

/-- `∂_t (g a) = -ω g' a`. -/
theorem partialDeriv_zero_wave (hg : HasDerivAt g g' (wavePhase k ω x)) (a : ℝ) :
    partialDeriv 0 (fun y => g (wavePhase k ω y) * a) x = -ω * (g' * a) := by
  rw [partialDeriv_wave hg, wavePhase_single_zero, mul_comm]

/-- `∂_j (g a) = k_j g' a`. -/
theorem partialDeriv_succ_wave (hg : HasDerivAt g g' (wavePhase k ω x)) (a : ℝ) (j : Fin 3) :
    partialDeriv j.succ (fun y => g (wavePhase k ω y) * a) x = k j * (g' * a) := by
  rw [partialDeriv_wave hg, wavePhase_single_succ, mul_comm]

/-- `∇ × (g a) = g' k × a`. -/
theorem spatialCurl_wave (hg : HasDerivAt g g' (wavePhase k ω x)) (a : Fin 3 → ℝ) :
    spatialCurl (fun y => g (wavePhase k ω y) • a) x = g' • (k ⨯₃ a) := by
  have h : ∀ j i : Fin 3, partialDeriv j.succ (fun y => g (wavePhase k ω y) * a i) x
      = k j * (g' * a i) := fun j i => partialDeriv_succ_wave hg (a i) j
  have h1 := h 0
  have h2 := h 1
  have h3 := h 2
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc] at h1 h2 h3
  funext i
  fin_cases i <;> simp [spatialCurl, h1, h2, h3, cross_apply] <;> ring

/-- `∇ · (g a) = g' k · a`. -/
theorem spatialDiv_wave (hg : HasDerivAt g g' (wavePhase k ω x)) (a : Fin 3 → ℝ) :
    spatialDiv (fun y => g (wavePhase k ω y) • a) x = g' * (k ⬝ᵥ a) := by
  simp only [spatialDiv, Pi.smul_apply, smul_eq_mul, partialDeriv_succ_wave hg, dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- The derivatives of an amplitude `f(t)` times a standing profile `F(q·x)`. -/
theorem partialDeriv_time_mul_wave {q : Fin 3 → ℝ} {f F : ℝ → ℝ} {F' : ℝ} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f (x 0))
    (hF : HasDerivAt F F' (wavePhase q 0 x)) (c : Fin 4) :
    partialDeriv c (fun y => f (y 0) * F (wavePhase q 0 y)) x
      = (if c = 0 then deriv f (x 0) else 0) * F (wavePhase q 0 x)
        + f (x 0) * (F' * wavePhase q 0 (Pi.single c 1)) := by
  have h1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => f (y 0)) x :=
    hf.comp x (differentiableAt_apply 0 x)
  have h2 : DifferentiableAt ℝ (fun y => F (wavePhase q 0 y)) x :=
    (hF.comp_hasFDerivAt x (wavePhase q 0).hasFDerivAt).differentiableAt
  have h3 : partialDeriv c (fun y => f (y 0)) x = if c = 0 then deriv f (x 0) else 0 := by
    have h4 : HasFDerivAt (fun y : Fin 4 → ℝ => f (y 0)) (deriv f (x 0)
        • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
      hf.hasDerivAt.comp_hasFDerivAt (f := fun y : Fin 4 → ℝ => y 0) x
        (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x)
    rw [partialDeriv, h4.fderiv]
    simp [Pi.single_apply, eq_comm]
  have h5 : partialDeriv c (fun y => F (wavePhase q 0 y)) x
      = F' * wavePhase q 0 (Pi.single c 1) := by
    simpa using partialDeriv_wave hF 1 c
  rw [partialDeriv_mul h1 h2, h3, h5]

/-- The square of a nonzero wave vector is positive. -/
theorem sum_sq_pos {ι : Type*} [Fintype ι] {q : ι → ℝ} (hq : q ≠ 0) : 0 < ∑ i, q i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_iff.2 hi⟩

/-- A constant `c` with `c sin(k·x - ω t) = 0` at every event is zero, unless both `k` and `ω`
vanish. -/
theorem eq_zero_of_forall_sin_wavePhase (hk : k ≠ 0 ∨ ω ≠ 0) {c : ℝ}
    (h : ∀ x, Real.sin (wavePhase k ω x) * c = 0) : c = 0 := by
  have hx : ∃ x, wavePhase k ω x = Real.pi / 2 := by
    have hL : wavePhase k ω ≠ 0 := by
      intro h0
      rcases hk with hk | hω
      · refine hk (funext fun j => ?_)
        rw [← wavePhase_single_succ (k := k) (ω := ω) j, h0]
        simp
      · refine hω (neg_eq_zero.1 ?_)
        rw [← wavePhase_single_zero (k := k) (ω := ω), h0]
        simp
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 hL
    refine ⟨(Real.pi / 2 / wavePhase k ω y) • y, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (by simpa using hy)]
  obtain ⟨x, hx⟩ := hx
  have := h x
  rwa [hx, Real.sin_pi_div_two, one_mul] at this

end PhysicsMath.Mathematics
