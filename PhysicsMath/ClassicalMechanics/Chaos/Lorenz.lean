module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Function.Jacobian
public import PhysicsMath.Mathematics.DetDerivative
public import PhysicsMath.Mathematics.FlowVariation
public import PhysicsMath.Mathematics.GlobalFlow

/-!
# The equations of Lorenz: trapping region and contraction of volumes

`x' = σ(y - x)`, `y' = r x - y - x z`, `z' = x y - b z` with `σ, r, b > 0`, written for
`w = (x, y, z)`. The quadratic function `V = r x² + σ y² + σ (z - 2r)²` decreases outside a
bounded region. So every solution exists for all later times and ends up in a fixed ball, and
since the divergence of the field is the negative constant `-(σ + 1 + b)`, volumes shrink
exponentially: a bounded invariant set has volume zero. `LorenzEquilibria` treats the steady
states.

## Physical assumptions
The equations are an input: they are a truncation of the equations of convection to three modes.
`FluidDynamics/Convection/Lorenz.lean` derives them, with the term that the truncation neglects;
they are not a good approximation of a fluid far above the onset of convection.
The same equations hold exactly for one resonant mode of a laser
(`Optics/Lasers/MaxwellBloch.lean`).

## Main definitions
- `lorenzField`, `IsLorenzSolution`: solutions for `t ≥ 0`
- `lorenzEnergy`: the function `V`

## Main results
- `hasDerivWithinAt_lorenzEnergy`: `V' = -2σ (r x² + y² + b (z - r)² - b r²)`
- `exists_isLorenzSolution`: a solution exists for every initial value and all `t ≥ 0`
- `exists_forall_eventually_norm_le`: there is a ball that every solution enters and does not
  leave
- `trace_lorenzDeriv`: the divergence
- `volume_lorenzSolutions`: volumes shrink like `e^{-(σ+1+b)t}`
- `volume_eq_zero_of_isBounded_invariant`

## Not covered
The strange attractor, its dimension, and chaos of the solutions; no statement is made about the
long-time behaviour beyond the trapping region.

## References
- E. N. Lorenz, *Deterministic nonperiodic flow*, J. Atmos. Sci. **20**, 130 (1963)
-/

@[expose] public section

open MeasureTheory Set Filter Metric Real PhysicsMath.Mathematics
open scoped Topology NNReal ContDiff

namespace PhysicsMath.ClassicalMechanics.Chaos

variable {σ r b : ℝ}

/-- The vector field of the equations of Lorenz. -/
def lorenzField (σ r b : ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![σ * (w 1 - w 0), r * w 0 - w 1 - w 0 * w 2, w 0 * w 1 - b * w 2]

/-- A solution of the equations of Lorenz for all times `t ≥ 0`. -/
def IsLorenzSolution (σ r b : ℝ) (x : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt x (lorenzField σ r b (x t)) (Ici 0) t

/-- The function `V = r x² + σ y² + σ (z - 2r)²`. -/
def lorenzEnergy (σ r : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  r * w 0 ^ 2 + σ * w 1 ^ 2 + σ * (w 2 - 2 * r) ^ 2

theorem contDiff_lorenzField (σ r b : ℝ) : ContDiff ℝ ∞ (lorenzField σ r b) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [lorenzField] <;> fun_prop

theorem continuous_lorenzEnergy (σ r : ℝ) : Continuous (lorenzEnergy σ r) := by
  unfold lorenzEnergy
  fun_prop

/-- **The balance of `V`** along solutions. -/
theorem hasDerivWithinAt_lorenzEnergy {x : ℝ → Fin 3 → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (lorenzField σ r b (x t)) s t) :
    HasDerivWithinAt (fun t => lorenzEnergy σ r (x t))
      (-(2 * σ) * (r * x t 0 ^ 2 + x t 1 ^ 2 + b * (x t 2 - r) ^ 2 - b * r ^ 2)) s t := by
  have h := hasDerivWithinAt_pi.1 hx
  have h' := ((((h 0).pow 2).const_mul r).add (((h 1).pow 2).const_mul σ)).add
    ((((h 2).sub_const (2 * r)).pow 2).const_mul σ)
  refine h'.congr_deriv ?_
  simp [lorenzField]
  ring

/-- A level of `V` above which `V` decreases at least at the rate `2σ`. -/
noncomputable def lorenzLevel (σ r b : ℝ) : ℝ :=
  max 1 (max σ (2 * σ / b)) * (b * r ^ 2 + 1) + 2 * σ * r ^ 2

private theorem deriv_bound (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) {w : Fin 3 → ℝ}
    (h : lorenzLevel σ r b ≤ lorenzEnergy σ r w) :
    -(2 * σ) * (r * w 0 ^ 2 + w 1 ^ 2 + b * (w 2 - r) ^ 2 - b * r ^ 2) ≤ -(2 * σ) := by
  set M := max 1 (max σ (2 * σ / b)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMσ : σ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMb : 2 * σ ≤ M * b :=
    (div_le_iff₀ hb).1 (le_trans (le_max_right _ _) (le_max_right _ _))
  set W := r * w 0 ^ 2 + w 1 ^ 2 + b * (w 2 - r) ^ 2 with hW
  have hVW : lorenzEnergy σ r w ≤ M * W + 2 * σ * r ^ 2 := by
    have h1 : r * w 0 ^ 2 ≤ M * (r * w 0 ^ 2) :=
      le_mul_of_one_le_left (mul_nonneg hr.le (sq_nonneg _)) hM1
    have h2 : σ * w 1 ^ 2 ≤ M * w 1 ^ 2 := mul_le_mul_of_nonneg_right hMσ (sq_nonneg _)
    have h3 : 2 * σ * (w 2 - r) ^ 2 ≤ M * b * (w 2 - r) ^ 2 :=
      mul_le_mul_of_nonneg_right hMb (sq_nonneg _)
    have h4 : σ * (w 2 - 2 * r) ^ 2 ≤ 2 * σ * (w 2 - r) ^ 2 + 2 * σ * r ^ 2 := by
      have := mul_nonneg hσ.le (sq_nonneg (w 2 - r + r))
      nlinarith
    have e : M * W = M * (r * w 0 ^ 2) + M * w 1 ^ 2 + M * b * (w 2 - r) ^ 2 := by
      rw [hW]
      ring
    unfold lorenzEnergy
    linarith
  have h5 : b * r ^ 2 + 1 ≤ W := by
    have h6 : M * (b * r ^ 2 + 1) ≤ M * W := by
      have := h.trans hVW
      rw [lorenzLevel, ← hM] at this
      linarith
    exact le_of_mul_le_mul_left h6 (lt_of_lt_of_le one_pos hM1)
  have h7 : 2 * σ * 1 ≤ 2 * σ * (W - b * r ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- A curve cannot cross a level of `V` above `lorenzLevel` upwards. -/
private theorem energy_le_of_barrier (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) {C T : ℝ}
    (hC : lorenzLevel σ r b ≤ C) {x : ℝ → Fin 3 → ℝ} (hcont : ContinuousOn x (Icc 0 T))
    (h0 : lorenzEnergy σ r (x 0) ≤ C)
    (hd : ∀ t ∈ Ico 0 T, lorenzEnergy σ r (x t) = C →
      HasDerivWithinAt x (lorenzField σ r b (x t)) (Ici t) t)
    (hex : ∀ t ∈ Ico 0 T, ∃ v, HasDerivWithinAt x v (Ici t) t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    lorenzEnergy σ r (x t) ≤ C := by
  have hdV : ∀ t ∈ Ico 0 T, ∃ v,
      HasDerivWithinAt (fun t => lorenzEnergy σ r (x t)) v (Ici t) t ∧
        (lorenzEnergy σ r (x t) = C → v < 0) := by
    intro t ht
    by_cases h : lorenzEnergy σ r (x t) = C
    · refine ⟨_, hasDerivWithinAt_lorenzEnergy (hd t ht h), fun _ => ?_⟩
      exact (deriv_bound hσ hr hb (hC.trans_eq h.symm)).trans_lt (by linarith)
    obtain ⟨v, hv⟩ := hex t ht
    have hx := hasDerivWithinAt_pi.1 hv
    exact ⟨_, ((((hx 0).pow 2).const_mul r).add (((hx 1).pow 2).const_mul σ)).add
      ((((hx 2).sub_const (2 * r)).pow 2).const_mul σ), fun h' => absurd h' h⟩
  choose! v hv hneg using hdV
  exact image_le_of_deriv_right_lt_deriv_boundary'
    ((continuous_lorenzEnergy σ r).comp_continuousOn hcont) hv h0 continuousOn_const
    (fun _ _ => hasDerivWithinAt_const _ _ C) hneg ht

/-- **The region `V ≤ C` is not left** by any solution, for `C ≥ lorenzLevel`. -/
theorem IsLorenzSolution.lorenzEnergy_le (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b)
    {x : ℝ → Fin 3 → ℝ} (hx : IsLorenzSolution σ r b x) {C s t : ℝ}
    (hC : lorenzLevel σ r b ≤ C) (hs : 0 ≤ s) (hVs : lorenzEnergy σ r (x s) ≤ C) (hst : s ≤ t) :
    lorenzEnergy σ r (x t) ≤ C := by
  have hmaps : MapsTo (fun u => u + s) (Ici (0 : ℝ)) (Ici 0) := fun u hu =>
    add_nonneg (mem_Ici.1 hu) hs
  have hd : ∀ u, 0 ≤ u →
      HasDerivWithinAt (fun u => x (u + s)) (lorenzField σ r b (x (u + s))) (Ici 0) u := by
    intro u hu
    have h := (hx (u + s) (add_nonneg hu hs)).scomp u
      ((hasDerivWithinAt_id u (Ici 0)).add_const s) hmaps
    rwa [one_smul] at h
  have h := energy_le_of_barrier hσ hr hb hC (x := fun u => x (u + s)) (T := t - s)
    (fun u hu => (hd u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (by simpa using hVs)
    (fun u hu _ => (hd u hu.1).mono (Ici_subset_Ici.2 hu.1))
    (fun u hu => ⟨_, (hd u hu.1).mono (Ici_subset_Ici.2 hu.1)⟩)
    (t := t - s) ⟨sub_nonneg.2 hst, le_rfl⟩
  rwa [sub_add_cancel] at h

/-- The points of the region `V ≤ C` are bounded. -/
private theorem norm_le_of_lorenzEnergy_le (hσ : 0 < σ) (hr : 0 < r) {C : ℝ}
    {w : Fin 3 → ℝ} (h : lorenzEnergy σ r w ≤ C) :
    ‖w‖ ≤ C / r + C / σ + 2 * r + 1 := by
  unfold lorenzEnergy at h
  have h0 : 0 ≤ r * w 0 ^ 2 := mul_nonneg hr.le (sq_nonneg _)
  have h1 : 0 ≤ σ * w 1 ^ 2 := mul_nonneg hσ.le (sq_nonneg _)
  have h2 : 0 ≤ σ * (w 2 - 2 * r) ^ 2 := mul_nonneg hσ.le (sq_nonneg _)
  have hC : 0 ≤ C := by linarith
  have key : ∀ c a : ℝ, 0 < c → c * a ^ 2 ≤ C → |a| ≤ C / c + 1 := by
    intro c a hc hca
    have h3 : a ^ 2 ≤ C / c := (le_div_iff₀ hc).2 (by linarith)
    nlinarith [sq_abs a, sq_nonneg (|a| - 1), abs_nonneg a]
  have hCr : 0 ≤ C / r := div_nonneg hC hr.le
  have hCσ : 0 ≤ C / σ := div_nonneg hC hσ.le
  have k0 := key r (w 0) hr (by linarith)
  have k1 := key σ (w 1) hσ (by linarith)
  have k2 := key σ (w 2 - 2 * r) hσ (by linarith)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    linarith
  · simp only [Fin.mk_one, Fin.isValue]
    linarith
  · simp only [Fin.reduceFinMk]
    have := abs_le.1 k2
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩

/-- The flow of a smoothly cut off Lorenz field: it describes all solutions that start with
`V ≤ C`. -/
private theorem exists_cutoff_flow (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) {C : ℝ}
    (hC : lorenzLevel σ r b ≤ C) :
    ∃ (G : (Fin 3 → ℝ) → Fin 3 → ℝ) (Z : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (K : ℝ≥0),
      ContDiff ℝ 1 G ∧ LipschitzWith K G ∧ IsFlow (fun _ => G) Z
      ∧ (∀ w, lorenzEnergy σ r w ≤ C → G =ᶠ[𝓝 w] lorenzField σ r b)
      ∧ (∀ w, lorenzEnergy σ r w ≤ C → IsLorenzSolution σ r b (fun t => Z t w)
          ∧ ∀ t, 0 ≤ t → lorenzEnergy σ r (Z t w) ≤ C) := by
  set R : ℝ := |C / r + C / σ + 2 * r + 1| + 1 with hR
  have hR0 : 0 < R := by positivity
  let χ : ContDiffBump (0 : Fin 3 → ℝ) := ⟨R, R + 1, hR0, lt_add_one R⟩
  set G : (Fin 3 → ℝ) → Fin 3 → ℝ := fun w => χ w • lorenzField σ r b w with hG
  have hGc : ContDiff ℝ 1 G :=
    χ.contDiff.smul ((contDiff_lorenzField σ r b).of_le (by norm_num))
  obtain ⟨K, hK⟩ := hGc.lipschitzWith_of_hasCompactSupport
    (χ.hasCompactSupport.smul_right (f' := lorenzField σ r b)) one_ne_zero
  obtain ⟨Z, _, hZ0, hZd⟩ := exists_isTame_flow (b := fun _ => G) (K := K)
    (hGc.continuous.comp continuous_snd) fun _ => hK
  have heq : ∀ w, lorenzEnergy σ r w ≤ C → G =ᶠ[𝓝 w] lorenzField σ r b := by
    intro w hw
    have hwR : w ∈ ball (0 : Fin 3 → ℝ) R := by
      rw [mem_ball_zero_iff, hR]
      exact (norm_le_of_lorenzEnergy_le hσ hr hw).trans_lt
        ((le_abs_self _).trans_lt (lt_add_one _))
    filter_upwards [isOpen_ball.mem_nhds hwR] with v hv
    rw [hG]
    dsimp only
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hv), one_smul]
  refine ⟨G, Z, K, hGc, hK, ⟨hZ0, hZd⟩, heq, fun w hw => ?_⟩
  have hsol : ∀ t, lorenzEnergy σ r (Z t w) ≤ C →
      HasDerivAt (fun s => Z s w) (lorenzField σ r b (Z t w)) t := by
    intro t ht
    have h := hZd w t
    rwa [(heq _ ht).eq_of_nhds] at h
  have hV : ∀ t, 0 ≤ t → lorenzEnergy σ r (Z t w) ≤ C := by
    intro t ht
    exact energy_le_of_barrier hσ hr hb hC (x := fun s => Z s w) (T := t)
      (fun s _ => (hZd w s).continuousAt.continuousWithinAt) (by rwa [hZ0])
      (fun s _ hs => (hsol s hs.le).hasDerivWithinAt)
      (fun s _ => ⟨_, (hZd w s).hasDerivWithinAt⟩) ⟨ht, le_rfl⟩
  exact ⟨fun t ht => (hsol t (hV t ht)).hasDerivWithinAt, hV⟩

/-- **Global existence**: through every initial value there is a solution for all `t ≥ 0`. -/
theorem exists_isLorenzSolution (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) (w : Fin 3 → ℝ) :
    ∃ x, x 0 = w ∧ IsLorenzSolution σ r b x := by
  obtain ⟨G, Z, K, _, _, hZ, _, h⟩ := exists_cutoff_flow hσ hr hb
    (le_max_left (lorenzLevel σ r b) (lorenzEnergy σ r w))
  exact ⟨fun t => Z t w, hZ.zero w, (h w (le_max_right _ _)).1⟩

/-- Every solution reaches the region `V ≤ lorenzLevel`. -/
private theorem exists_lorenzEnergy_le (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b)
    {x : ℝ → Fin 3 → ℝ} (hx : IsLorenzSolution σ r b x) :
    ∃ t, 0 ≤ t ∧ lorenzEnergy σ r (x t) ≤ lorenzLevel σ r b := by
  by_contra h
  simp only [not_exists, not_and, not_le] at h
  set f : ℝ → ℝ := fun t => lorenzEnergy σ r (x t) + 2 * σ * t with hf
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f
      (-(2 * σ) * (r * x t 0 ^ 2 + x t 1 ^ 2 + b * (x t 2 - r) ^ 2 - b * r ^ 2) + 2 * σ * 1)
      (Ici 0) t := fun t ht =>
    (hasDerivWithinAt_lorenzEnergy (hx t ht)).add ((hasDerivWithinAt_id t _).const_mul (2 * σ))
  have hanti : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    have := deriv_bound hσ hr hb (h t (interior_subset ht)).le
    linarith
  set T := lorenzEnergy σ r (x 0) / (2 * σ) with hT
  have hV0 : 0 ≤ lorenzEnergy σ r (x 0) := by
    unfold lorenzEnergy
    have := mul_nonneg hr.le (sq_nonneg (x 0 0))
    have := mul_nonneg hσ.le (sq_nonneg (x 0 1))
    have := mul_nonneg hσ.le (sq_nonneg (x 0 2 - 2 * r))
    linarith
  have hT0 : 0 ≤ T := div_nonneg hV0 (by positivity)
  have h1 := hanti self_mem_Ici hT0 hT0
  have h2 : 2 * σ * T = lorenzEnergy σ r (x 0) := by
    rw [hT]
    field_simp
  have h3 := h T hT0
  have h4 : 0 ≤ lorenzLevel σ r b := by
    unfold lorenzLevel
    have := mul_nonneg hb.le (sq_nonneg r)
    have : 0 ≤ max 1 (max σ (2 * σ / b)) := zero_le_one.trans (le_max_left _ _)
    positivity
  simp only [hf, mul_zero, add_zero] at h1
  linarith

/-- **The trapping region**: there is a ball that every solution enters and does not leave
again. -/
theorem exists_forall_eventually_norm_le (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) :
    ∃ R, ∀ x, IsLorenzSolution σ r b x → ∀ᶠ t in atTop, ‖x t‖ ≤ R := by
  refine ⟨lorenzLevel σ r b / r + lorenzLevel σ r b / σ + 2 * r + 1, fun x hx => ?_⟩
  obtain ⟨s, hs, hV⟩ := exists_lorenzEnergy_le hσ hr hb hx
  filter_upwards [eventually_ge_atTop s] with t ht
  exact norm_le_of_lorenzEnergy_le hσ hr (hx.lorenzEnergy_le hσ hr hb le_rfl hs hV ht)

/-- The derivative of the Lorenz field. -/
def lorenzJacobian (σ r b : ℝ) (w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-σ, σ, 0; r - w 2, -1, -w 0; w 1, w 0, -b]

theorem hasFDerivAt_lorenzField (σ r b : ℝ) (w : Fin 3 → ℝ) :
    HasFDerivAt (lorenzField σ r b)
      (Matrix.mulVecLin (lorenzJacobian σ r b w)).toContinuousLinearMap w := by
  refine hasFDerivAt_pi'' fun i => ?_
  have h : ∀ j : Fin 3, HasFDerivAt (fun v : Fin 3 → ℝ => v j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) w :=
    fun j => hasFDerivAt_apply j w
  fin_cases i
  · refine (((h 1).sub (h 0)).const_mul σ).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [lorenzJacobian, dotProduct, Fin.sum_univ_three]
    ring
  · refine ((((h 0).const_mul r).sub (h 1)).sub ((h 0).mul (h 2))).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp [lorenzJacobian, dotProduct, Fin.sum_univ_three]
    ring
  · refine (((h 0).mul (h 1)).sub ((h 2).const_mul b)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp [lorenzJacobian, dotProduct, Fin.sum_univ_three]
    ring

/-- **The divergence of the field** is `-(σ + 1 + b)` everywhere. -/
theorem trace_lorenzDeriv (σ r b : ℝ) (w : Fin 3 → ℝ) :
    LinearMap.trace ℝ (Fin 3 → ℝ) (fderiv ℝ (lorenzField σ r b) w).toLinearMap
      = -(σ + 1 + b) := by
  rw [(hasFDerivAt_lorenzField σ r b w).fderiv, LinearMap.coe_toContinuousLinearMap,
    Matrix.trace_mulVecLin_eq, lorenzJacobian, Matrix.trace_fin_three_of]
  ring

/-- **Volumes shrink like `e^{-(σ+1+b)t}`**: the states at time `t` of the solutions that start in
a bounded set `A` fill exactly this fraction of its volume. -/
theorem volume_lorenzSolutions (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b) {A : Set (Fin 3 → ℝ)}
    (hA : Bornology.IsBounded A) (hAm : MeasurableSet A) {t : ℝ} (ht : 0 ≤ t) :
    volume {w | ∃ x, IsLorenzSolution σ r b x ∧ x 0 ∈ A ∧ x t = w}
      = ENNReal.ofReal (exp (-(σ + 1 + b) * t)) * volume A := by
  obtain ⟨R, hR⟩ := hA.exists_norm_le
  -- a level of `V` above the whole set
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin 3 → ℝ) R).bddAbove_image
    (continuous_lorenzEnergy σ r).continuousOn
  set C := max (lorenzLevel σ r b) M with hC
  obtain ⟨G, Z, K, hGc, hK, hZ, heq, hsol⟩ := exists_cutoff_flow hσ hr hb (le_max_left _ M)
  have hAC : ∀ w ∈ A, lorenzEnergy σ r w ≤ C := fun w hw =>
    have h : w ∈ closedBall (0 : Fin 3 → ℝ) R := mem_closedBall_zero_iff.2 (hR w hw)
    (hM (mem_image_of_mem _ h)).trans (le_max_right _ _)
  -- the derivative of the flow and its determinant
  have hdiff : ∀ t, Differentiable ℝ (Z t) := fun t =>
    hZ.differentiable (fun _ => hK) (b' := fun _ => fderiv ℝ G)
      (fun _ w => (hGc.differentiable one_ne_zero w).hasFDerivAt)
      ((hGc.continuous_fderiv one_ne_zero).comp continuous_snd) t
  have hdet : ∀ t, 0 ≤ t → ∀ w ∈ A, (fderiv ℝ (Z t) w).det = exp (-(σ + 1 + b) * t) := by
    intro t ht w hw
    set d : ℝ → ℝ := fun s => (fderiv ℝ (Z s) w).det * exp ((σ + 1 + b) * s) with hd
    have hder : ∀ s, 0 ≤ s → HasDerivAt d 0 s := by
      intro s hs
      have hV := (hsol w (hAC w hw)).2 s hs
      have hW := hZ.hasDerivAt_fderiv (fun _ => hK) (hGc.continuous.comp continuous_snd)
        (b' := fun _ => fderiv ℝ G)
        (fun _ w => (hGc.differentiable one_ne_zero w).hasFDerivAt)
        ((hGc.continuous_fderiv one_ne_zero).comp continuous_snd) s w
      have h1 := hasDerivAt_det_of_linear_ode hW
      rw [(heq _ hV).fderiv_eq, trace_lorenzDeriv] at h1
      have h2 := h1.mul (((hasDerivAt_id s).const_mul (σ + 1 + b)).exp)
      refine h2.congr_deriv ?_
      simp only [id]
      ring
    have hconst : d t = d 0 := by
      refine constant_of_has_deriv_right_zero (a := 0) (b := t)
        (fun s hs => (hder s hs.1).continuousAt.continuousWithinAt)
        (fun s hs => (hder s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
    have h0 : fderiv ℝ (Z 0) w = ContinuousLinearMap.id ℝ (Fin 3 → ℝ) := by
      have : Z 0 = id := funext hZ.zero
      rw [this, fderiv_id]
    have h1 : d 0 = 1 := by
      simp only [hd, h0, mul_zero, exp_zero, mul_one]
      exact LinearMap.det_id
    rw [h1] at hconst
    rw [neg_mul, exp_neg]
    exact eq_inv_of_mul_eq_one_left hconst
  -- the states at time `t` are the image of `A` under the flow
  have himage : {w | ∃ x, IsLorenzSolution σ r b x ∧ x 0 ∈ A ∧ x t = w} = Z t '' A := by
    have huniq : ∀ x, IsLorenzSolution σ r b x → x 0 ∈ A → x t = Z t (x 0) := by
      intro x hx hx0
      have hV0 := hAC _ hx0
      have h1 := (hsol (x 0) hV0).1
      -- uniqueness for the cut off field
      have h : EqOn x (fun s => Z s (x 0)) (Icc 0 t) := by
        have hG : ∀ y : ℝ → Fin 3 → ℝ, IsLorenzSolution σ r b y →
            lorenzEnergy σ r (y 0) ≤ C → ∀ s ∈ Ico (0 : ℝ) t,
              HasDerivWithinAt y (G (y s)) (Ici s) s := by
          intro y hy hy0 s hs
          have hV := hy.lorenzEnergy_le hσ hr hb (le_max_left _ M) le_rfl hy0 hs.1
          rw [(heq _ hV).eq_of_nhds]
          exact (hy s hs.1).mono (Ici_subset_Ici.2 hs.1)
        refine ODE_solution_unique (v := fun _ => G) (fun _ => hK)
          (fun s hs => (hx s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
          (hG x hx hV0)
          (fun s hs => (h1 s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
          (hG _ h1 (by rwa [hZ.zero])) (by rw [hZ.zero])
      exact h ⟨ht, le_rfl⟩
    ext w
    constructor
    · rintro ⟨x, hx, hx0, rfl⟩
      exact ⟨x 0, hx0, (huniq x hx hx0).symm⟩
    · rintro ⟨v, hv, rfl⟩
      have h1 := (hsol v (hAC v hv)).1
      refine ⟨fun s => Z s v, h1, ?_, rfl⟩
      simpa only [hZ.zero] using hv
  have hinj : InjOn (Z t) A := by
    obtain ⟨Y, _, hleft, _⟩ := hZ.exists_inverse (hGc.continuous.comp continuous_snd)
      (fun _ => hK) t
    exact hleft.injective.injOn
  rw [himage, ← lintegral_abs_det_fderiv_eq_addHaar_image volume hAm
    (f' := fun w => fderiv ℝ (Z t) w)
    (fun w _ => (hdiff t w).hasFDerivAt.hasFDerivWithinAt) hinj,
    setLIntegral_congr_fun
      (g := fun _ => ENNReal.ofReal (exp (-(σ + 1 + b) * t))) hAm, setLIntegral_const]
  intro w hw
  simp only [hdet t ht w hw, abs_of_pos (exp_pos _)]

/-- **A bounded invariant set has volume zero.** Invariant means that every point of the set is,
for every `t ≥ 0`, the state at time `t` of a solution that starts in the set. -/
theorem volume_eq_zero_of_isBounded_invariant (hσ : 0 < σ) (hr : 0 < r) (hb : 0 < b)
    {S : Set (Fin 3 → ℝ)} (hS : Bornology.IsBounded S)
    (hinv : ∀ t, 0 ≤ t → ∀ w ∈ S, ∃ x, IsLorenzSolution σ r b x ∧ x 0 ∈ S ∧ x t = w) :
    volume S = 0 := by
  obtain ⟨R, hR⟩ := hS.exists_norm_le
  set A : Set (Fin 3 → ℝ) := closedBall 0 R with hA
  have hSA : S ⊆ A := fun w hw => mem_closedBall_zero_iff.2 (hR w hw)
  have hAfin : volume A ≠ ⊤ := measure_closedBall_lt_top.ne
  have hle : ∀ t, 0 ≤ t → volume S ≤ ENNReal.ofReal (exp (-(σ + 1 + b) * t)) * volume A := by
    intro t ht
    rw [← volume_lorenzSolutions hσ hr hb isBounded_closedBall measurableSet_closedBall ht]
    refine measure_mono fun w hw => ?_
    obtain ⟨x, hx, hx0, hxt⟩ := hinv t ht w hw
    exact ⟨x, hx, hSA hx0, hxt⟩
  have hlim : Tendsto (fun t => ENNReal.ofReal (exp (-(σ + 1 + b) * t)) * volume A) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun t => exp (-(σ + 1 + b) * t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -(σ + 1 + b) < 0))
    have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hAfin)
    rwa [ENNReal.ofReal_zero, zero_mul] at h2
  exact le_antisymm (ge_of_tendsto hlim ((eventually_ge_atTop 0).mono hle)) zero_le

end PhysicsMath.ClassicalMechanics.Chaos
