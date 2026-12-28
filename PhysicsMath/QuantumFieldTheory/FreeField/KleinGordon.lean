module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import PhysicsMath.Mathematics.CompactParametricDeriv
public import PhysicsMath.Mathematics.PhaseIntegral
public import PhysicsMath.QuantumFieldTheory.FreeField.OneParticle

/-!
# The Klein–Gordon equation

`∂ₜ²u = Δu - m²u` in `d` space dimensions (`c = 1`): its solution with the initial data `u = 0`,
`∂ₜu = h` as a Fourier integral, and the finite speed of propagation.

The finite speed of propagation is proved with the energy `∫ w e dx`,
`e = ½ (u_t² + |∇u|² + m² u²)`, with a smooth weight `w` whose support shrinks with speed `1`.
It does not increase. No condition on the solution at infinity is needed.

## Physical assumptions
- None beyond the equation itself, which is the equation of motion of the free field.

## Main definitions
- `SolvesKleinGordon m u`: `u` is a `C²` solution
- `kgSolution hm h`: the solution with `u(0) = 0`, `∂ₜu(0) = h`

## Main results
- `solvesKleinGordon_kgSolution`, `kgSolution_zero`, `deriv_kgSolution_zero`
- `ofReal_kgSolution`: `u(t, x) = ∫ sin(ωt)/ω · ĥ(ξ) e^{2πi ξ·x} dξ`
- `SolvesKleinGordon.eq_zero_of_cone`: **finite speed of propagation**

## References
- W. Gordon, *Der Comptoneffekt nach der Schrödingerschen Theorie*, Z. Phys. **40**, 117 (1926)
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric FourierTransform SchwartzMap PhysicsMath.Mathematics
open scoped InnerProductSpace ComplexConjugate Real ContDiff Topology Laplacian

namespace PhysicsMath.QuantumFieldTheory.FreeField

variable {d : ℕ} {m : ℝ}

/-- `u` is a twice continuously differentiable solution of the Klein–Gordon equation
`∂ₜ²u = Δu - m²u`. -/
structure SolvesKleinGordon (m : ℝ) (u : ℝ → Space d → ℝ) : Prop where
  /-- `u` is `C²` in time and space together. -/
  contDiff : ContDiff ℝ 2 fun p : ℝ × Space d => u p.1 p.2
  /-- The Klein–Gordon equation. -/
  equation : ∀ t x, deriv (deriv fun s => u s x) t = Δ (u t) x - m ^ 2 * u t x

/-! ### Directional derivatives in spacetime -/

/-- The derivative of a function on spacetime in the direction `v`. -/
def dirDeriv (v : ℝ × Space d) (f : ℝ × Space d → ℝ) (p : ℝ × Space d) : ℝ := fderiv ℝ f p v

/-- The `i`-th coordinate direction of space. -/
def spaceDir (i : Fin d) : ℝ × Space d := (0, EuclideanSpace.basisFun (Fin d) ℝ i)

theorem contDiff_dirDeriv {f : ℝ × Space d → ℝ} {n : ℕ∞ω} (hf : ContDiff ℝ (n + 1) f)
    (v : ℝ × Space d) : ContDiff ℝ n (dirDeriv v f) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

theorem hasDerivAt_time {f : ℝ × Space d → ℝ} (hf : Differentiable ℝ f) (t : ℝ) (x : Space d) :
    HasDerivAt (fun s => f (s, x)) (dirDeriv (1, 0) f (t, x)) t :=
  (hf (t, x)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem fderiv_space {f : ℝ × Space d → ℝ} (hf : Differentiable ℝ f) (t : ℝ) (x v : Space d) :
    fderiv ℝ (fun y => f (t, y)) x v = dirDeriv (0, v) f (t, x) := by
  have h : HasFDerivAt (fun y => f (t, y))
      (fderiv ℝ f (t, x) ∘L ContinuousLinearMap.inr ℝ ℝ (Space d)) x :=
    (hf (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  rw [h.fderiv]
  rfl

theorem deriv_deriv_time {f : ℝ × Space d → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) (x : Space d) :
    deriv (deriv fun s => f (s, x)) t = dirDeriv (1, 0) (dirDeriv (1, 0) f) (t, x) := by
  have h : (deriv fun s => f (s, x)) = fun s => dirDeriv (1, 0) f (s, x) :=
    funext fun s => (hasDerivAt_time (hf.differentiable two_ne_zero) s x).deriv
  rw [h]
  exact (hasDerivAt_time ((contDiff_dirDeriv (n := 1) hf _).differentiable one_ne_zero)
    t x).deriv

theorem laplacian_space {f : ℝ × Space d → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) (x : Space d) :
    Δ (fun y => f (t, y)) x = ∑ i, dirDeriv (spaceDir i) (dirDeriv (spaceDir i) f) (t, x) := by
  have hg : ContDiff ℝ 2 fun y => f (t, y) := hf.comp (contDiff_prodMk_right t)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  set v := EuclideanSpace.basisFun (Fin d) ℝ i with hv
  have h1 : fderiv ℝ (fun y => fderiv ℝ (fun z => f (t, z)) y v) x v
      = fderiv ℝ (fderiv ℝ fun z => f (t, z)) x v v := by
    rw [fderiv_clm_apply (((hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) x)
      (differentiableAt_const v)]
    simp
  have h2 : (fun y => fderiv ℝ (fun z => f (t, z)) y v)
      = fun y => dirDeriv (0, v) f (t, y) :=
    funext fun y => fderiv_space (hf.differentiable two_ne_zero) t y v
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← h1, h2, fderiv_space ((contDiff_dirDeriv (n := 1) hf _).differentiable one_ne_zero)]
  rfl

/-- The Klein–Gordon equation in terms of the directional derivatives. -/
theorem solvesKleinGordon_iff {u : ℝ → Space d → ℝ}
    (hu : ContDiff ℝ 2 fun p : ℝ × Space d => u p.1 p.2) :
    SolvesKleinGordon m u ↔ ∀ t x,
      dirDeriv (1, 0) (dirDeriv (1, 0) fun p => u p.1 p.2) (t, x)
        = (∑ i, dirDeriv (spaceDir i) (dirDeriv (spaceDir i) fun p => u p.1 p.2) (t, x))
          - m ^ 2 * u t x := by
  have h1 := deriv_deriv_time hu
  have h2 := laplacian_space hu
  constructor
  · intro h t x
    rw [← h1, ← h2]
    exact h.equation t x
  · intro h
    exact ⟨hu, fun t x => (h1 t x).trans ((h t x).trans (by rw [← h2]))⟩

/-- Time reversal of a solution is a solution. -/
theorem SolvesKleinGordon.neg_time {u : ℝ → Space d → ℝ} (h : SolvesKleinGordon m u) :
    SolvesKleinGordon m fun t x => u (-t) x := by
  refine ⟨h.contDiff.comp ((contDiff_fst.neg).prodMk contDiff_snd), fun t x => ?_⟩
  have e : (deriv fun s => u (-s) x) = fun s => -deriv (fun r => u r x) (-s) :=
    funext fun s => deriv_comp_neg (fun r => u r x) s
  rw [e, deriv.fun_neg, deriv_comp_neg (deriv fun r => u r x), neg_neg]
  exact h.equation (-t) x

/-! ### Finite speed of propagation -/

/-- **Finite speed of propagation**, forward in time. -/
theorem SolvesKleinGordon.eq_zero_of_cone_of_nonneg {u : ℝ → Space d → ℝ}
    (h : SolvesKleinGordon m u) (hm : 0 < m) {x₀ x : Space d} {R t : ℝ} (ht : 0 ≤ t)
    (h0 : ∀ y, ‖y - x₀‖ < R → u 0 y = 0 ∧ deriv (fun s => u s y) 0 = 0)
    (hx : t + ‖x - x₀‖ < R) : u t x = 0 := by
  set U : ℝ × Space d → ℝ := fun p => u p.1 p.2 with hU
  have hUc : ContDiff ℝ 2 U := h.contDiff
  have heq := (solvesKleinGordon_iff (m := m) h.contDiff).1 h
  set Ut := dirDeriv (1, 0) U with hUt
  set Ui : Fin d → ℝ × Space d → ℝ := fun i => dirDeriv (spaceDir i) U with hUi
  have hUtc : ContDiff ℝ 1 Ut := contDiff_dirDeriv (n := 1) hUc _
  have hUic : ∀ i, ContDiff ℝ 1 (Ui i) := fun i => contDiff_dirDeriv (n := 1) hUc _
  -- the radius, smoothed
  set ε := (R - t - ‖x - x₀‖) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  set σ : Space d → ℝ := fun y => √(ε ^ 2 + ‖y - x₀‖ ^ 2) with hσ
  have hpos : ∀ y : Space d, 0 < ε ^ 2 + ‖y - x₀‖ ^ 2 := fun y =>
    add_pos_of_pos_of_nonneg (pow_pos hε 2) (sq_nonneg _)
  have hσc : ContDiff ℝ 2 σ :=
    (contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)).sqrt fun y => (hpos y).ne'
  have hσr : ∀ y, ‖y - x₀‖ ≤ σ y := fun y => by
    rw [hσ, ← Real.sqrt_sq (norm_nonneg (y - x₀))]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hσx : σ x < R - t := by
    have h1 : σ x ≤ ‖x - x₀‖ + ε := by
      refine (Real.sqrt_le_left (add_nonneg (norm_nonneg _) hε.le)).2 ?_
      nlinarith [norm_nonneg (x - x₀)]
    linarith
  have hσd : ∀ y v, fderiv ℝ σ y v = ⟪y - x₀, v⟫_ℝ / σ y := by
    intro y v
    have h1 : HasFDerivAt (fun z : Space d => ε ^ 2 + ‖z - x₀‖ ^ 2)
        (2 • (innerSL ℝ (y - x₀))) y := by
      have h2 := ((hasFDerivAt_id y).sub_const x₀).norm_sq.const_add (ε ^ 2)
      simpa using h2
    rw [(h1.sqrt (hpos y).ne').fderiv]
    simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      hσ]
    ring
  -- the weight, the energy density and the energy
  set χ : ℝ → ℝ := expNegInvGlue with hχ
  have hχc : ContDiff ℝ 2 χ := expNegInvGlue.contDiff
  set w : ℝ × Space d → ℝ := fun p => χ (R - p.1 - σ p.2) with hw
  set e : ℝ × Space d → ℝ :=
    fun p => (Ut p ^ 2 + (∑ i, Ui i p ^ 2) + m ^ 2 * U p ^ 2) / 2 with he
  have hwc : ContDiff ℝ 1 w :=
    (hχc.of_le one_le_two).comp ((contDiff_const.sub contDiff_fst).sub
      ((hσc.of_le one_le_two).comp contDiff_snd))
  have hec : ContDiff ℝ 1 e :=
    (((hUtc.pow 2).add (ContDiff.sum fun i _ => (hUic i).pow 2)).add
      (contDiff_const.mul ((hUc.of_le one_le_two).pow 2))).div_const 2
  have he0 : ∀ p, 0 ≤ e p := fun p => div_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    zero_le_two
  set F : ℝ × Space d → ℝ := fun p => w p * e p with hF
  have hFc : ContDiff ℝ 1 F := hwc.mul hec
  set K : Set (Space d) := closedBall x₀ (R + 1) with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hχ0 : ∀ s, -1 < s → ∀ y ∉ K, R - s - σ y < 0 := by
    intro s hs y hy
    have h1 : R + 1 < ‖y - x₀‖ := by simpa [hK, dist_eq_norm] using hy
    linarith [hσr y]
  have hwK : ∀ s, -1 < s → ∀ y ∉ K, w (s, y) = 0 := fun s hs y hy =>
    expNegInvGlue.zero_of_nonpos (hχ0 s hs y hy).le
  set G : ℝ → ℝ := fun s => ∫ y, F (s, y) with hG
  have hderiv : ∀ s, 0 ≤ s → ∃ D ≤ 0, HasDerivAt G D s := by
    intro s hs
    have hsub : ∀ q ∈ ball s 1, ∀ y ∉ K, F (q, y) = 0 := by
      intro q hq y hy
      rw [mem_ball, Real.dist_eq] at hq
      have h1 : -1 < q := by linarith [(abs_lt.1 hq).1]
      simp only [hF, hwK q h1 y hy, zero_mul]
    refine ⟨_, ?_, hasDerivAt_integral_prod hFc hKc one_pos hsub⟩
    set a : Space d → ℝ := fun y => deriv χ (R - s - σ y) with ha
    set W : Space d → ℝ := fun y => w (s, y) with hWdef
    have hWc : ContDiff ℝ 1 W := hwc.comp (contDiff_prodMk_right s)
    have hWs : HasCompactSupport W :=
      HasCompactSupport.intro hKc fun y hy => hwK s (by linarith) y hy
    have has : HasCompactSupport a := by
      refine HasCompactSupport.intro hKc fun y hy => ?_
      have h1 : χ =ᶠ[𝓝 (R - s - σ y)] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (hχ0 s (by linarith) y hy)] with q hq
        exact expNegInvGlue.zero_of_nonpos (le_of_lt hq)
      simp only [ha, h1.deriv_eq, deriv_const]
    have hac : Continuous a :=
      ((hχc.of_le one_le_two).continuous_deriv le_rfl).comp
        (continuous_const.sub hσc.continuous)
    have hχd : ∀ q, HasDerivAt χ (deriv χ q) q := fun q =>
      (hχc.differentiable two_ne_zero q).hasDerivAt
    -- the derivatives of the weight
    have hWt : ∀ y, dirDeriv (1, 0) w (s, y) = -a y := by
      intro y
      have h1 := hasDerivAt_time (hwc.differentiable one_ne_zero) s y
      have h2 : HasDerivAt (fun q => w (q, y)) (-a y) s := by
        have h3 : HasDerivAt (fun q => R - q - σ y) (-1) s :=
          ((hasDerivAt_id' s).const_sub R).sub_const (σ y)
        exact ((hχd _).comp s h3).congr_deriv (by rw [ha]; ring)
      exact h1.unique h2
    set b : Fin d → Space d → ℝ := fun i y =>
      ⟪y - x₀, EuclideanSpace.basisFun (Fin d) ℝ i⟫_ℝ / σ y with hb
    have hWi : ∀ i y, fderiv ℝ W y (EuclideanSpace.basisFun (Fin d) ℝ i) = -(a y * b i y) := by
      intro i y
      have h1 : HasFDerivAt W (deriv χ (R - s - σ y) • (-(fderiv ℝ σ y))) y :=
        (hχd _).comp_hasFDerivAt y
          ((hσc.differentiable two_ne_zero y).hasFDerivAt.const_sub (R - s))
      rw [h1.fderiv, _root_.smul_apply, _root_.neg_apply, hσd, smul_eq_mul, mul_neg]
    have hbσ : ∀ y, ∑ i, b i y ^ 2 ≤ 1 := by
      intro y
      have hσp : 0 < σ y := Real.sqrt_pos.2 (hpos y)
      simp only [hb, div_pow, ← Finset.sum_div]
      rw [div_le_one (pow_pos hσp 2), (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_inner_left]
      exact pow_le_pow_left₀ (norm_nonneg _) (hσr y) 2
    -- integrability
    have hslice : Continuous fun y : Space d => ((s, y) : ℝ × Space d) :=
      continuous_const.prodMk continuous_id
    have hci : ∀ f : Space d → ℝ, Continuous f → Integrable fun y => W y * f y := fun f hf =>
      (hWc.continuous.mul hf).integrable_of_hasCompactSupport hWs.mul_right
    have hai : ∀ f : Space d → ℝ, Continuous f → Integrable fun y => a y * f y := fun f hf =>
      (hac.mul hf).integrable_of_hasCompactSupport has.mul_right
    have hUtsc : Continuous fun y => Ut (s, y) := hUtc.continuous.comp hslice
    have hUisc : ∀ i, Continuous fun y => Ui i (s, y) := fun i => (hUic i).continuous.comp hslice
    have hbc : ∀ i, Continuous (b i) := fun i =>
      ((continuous_id.sub continuous_const).inner continuous_const).div hσc.continuous
        fun y => (Real.sqrt_pos.2 (hpos y)).ne'
    set Utt : Space d → ℝ := fun y => dirDeriv (1, 0) Ut (s, y) with hUtt
    set Uii : Fin d → Space d → ℝ :=
      fun i y => dirDeriv (spaceDir i) (Ui i) (s, y) with hUii
    set Uti : Fin d → Space d → ℝ :=
      fun i y => dirDeriv (spaceDir i) Ut (s, y) with hUti
    have hdc : ∀ (v : ℝ × Space d) (f : ℝ × Space d → ℝ), ContDiff ℝ 1 f →
        Continuous fun y => dirDeriv v f (s, y) := fun v f hf =>
      (contDiff_dirDeriv (n := 0) hf v).continuous.comp hslice
    have hUttc : Continuous Utt := hdc _ _ hUtc
    have hUiic : ∀ i, Continuous (Uii i) := fun i => hdc _ _ (hUic i)
    have hUtic : ∀ i, Continuous (Uti i) := fun i => hdc _ _ hUtc
    have hec : Continuous fun y => e (s, y) := hec.continuous.comp hslice
    -- the time derivative of the integrand
    have hdF : ∀ y, fderiv ℝ F (s, y) (1, 0) = -(a y * e (s, y))
        + W y * (Ut (s, y) * Utt y + (∑ i, Ui i (s, y) * Uti i y)
          + m ^ 2 * (U (s, y) * Ut (s, y))) := by
      intro y
      have h1 := hasDerivAt_time (hFc.differentiable one_ne_zero) s y
      have h2 := hasDerivAt_time (hwc.differentiable one_ne_zero) s y
      rw [hWt] at h2
      have hi : ∀ i, HasDerivAt (fun q => Ui i (q, y)) (Uti i y) s := by
        intro i
        refine (hasDerivAt_time ((hUic i).differentiable one_ne_zero) s y).congr_deriv ?_
        -- partial derivatives commute
        have hsym := (hUc.contDiffAt (x := (s, y))).isSymmSndFDerivAt (by simp)
        have hdf : DifferentiableAt ℝ (fderiv ℝ U) (s, y) :=
          (hUc.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero _
        have h3 : ∀ v w : ℝ × Space d, dirDeriv w (dirDeriv v U) (s, y)
            = fderiv ℝ (fderiv ℝ U) (s, y) w v := by
          intro v w
          change fderiv ℝ (fun p => fderiv ℝ U p v) (s, y) w = _
          rw [fderiv_clm_apply hdf (differentiableAt_const v)]
          simp
        simp only [hUi, hUti, hUt]
        rw [h3, h3]
        exact hsym _ _
      have hsum : HasDerivAt (fun q => ∑ i, Ui i (q, y) ^ 2)
          (∑ i, 2 * Ui i (s, y) * Uti i y) s :=
        HasDerivAt.fun_sum fun i _ => ((hi i).pow 2).congr_deriv (by push_cast; ring)
      have h3 : HasDerivAt (fun q => e (q, y))
          (Ut (s, y) * Utt y + (∑ i, Ui i (s, y) * Uti i y)
            + m ^ 2 * (U (s, y) * Ut (s, y))) s := by
        have ht := hasDerivAt_time (hUtc.differentiable one_ne_zero) s y
        have hu := hasDerivAt_time (hUc.differentiable two_ne_zero) s y
        refine ((((ht.pow 2).add hsum).add ((hu.pow 2).const_mul (m ^ 2))).div_const
          2).congr_deriv ?_
        have hs2 : ∑ i, 2 * Ui i (s, y) * Uti i y = 2 * ∑ i, Ui i (s, y) * Uti i y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hs2]
        simp only [← hUt]
        push_cast
        ring
      rw [show fderiv ℝ F (s, y) (1, 0) = dirDeriv (1, 0) F (s, y) from rfl,
        h1.unique (h2.mul h3), neg_mul]
    -- integration by parts in space
    have hparts : ∀ i, ∫ y, W y * (Ui i (s, y) * Uti i y)
        = (∫ y, a y * (b i y * Ui i (s, y) * Ut (s, y)))
          - ∫ y, W y * (Uii i y * Ut (s, y)) := by
      intro i
      set v := EuclideanSpace.basisFun (Fin d) ℝ i with hv
      set f : Space d → ℝ := fun y => W y * Ui i (s, y) with hf
      set g : Space d → ℝ := fun y => Ut (s, y) with hg
      have hUis : ContDiff ℝ 1 fun y => Ui i (s, y) := (hUic i).comp (contDiff_prodMk_right s)
      have hfd : ∀ y, DifferentiableAt ℝ f y := fun y =>
        (hWc.differentiable one_ne_zero y).mul (hUis.differentiable one_ne_zero y)
      have hgd : ∀ y, DifferentiableAt ℝ g y := fun y =>
        (hUtc.comp (contDiff_prodMk_right s)).differentiable one_ne_zero y
      have hfv : ∀ y, fderiv ℝ f y v
          = -(a y * (b i y * Ui i (s, y))) + W y * Uii i y := by
        intro y
        have h2 : fderiv ℝ (fun z => Ui i (s, z)) y v = Uii i y :=
          fderiv_space ((hUic i).differentiable one_ne_zero) s y v
        rw [hf, fderiv_fun_mul (hWc.differentiable one_ne_zero y)
          (hUis.differentiable one_ne_zero y)]
        simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, h2]
        rw [show fderiv ℝ W y v = -(a y * b i y) from hWi i y]
        ring
      have hgv : ∀ y, fderiv ℝ g y v = Uti i y := fun y =>
        fderiv_space (hUtc.differentiable one_ne_zero) s y v
      have i1 : Integrable fun y => a y * (b i y * Ui i (s, y) * Ut (s, y)) :=
        hai _ (((hbc i).mul (hUisc i)).mul hUtsc)
      have i2 : Integrable fun y => W y * (Uii i y * Ut (s, y)) := hci _ ((hUiic i).mul hUtsc)
      have e1 : (fun y => fderiv ℝ f y v * g y) = fun y =>
          -(a y * (b i y * Ui i (s, y) * Ut (s, y))) + W y * (Uii i y * Ut (s, y)) := by
        funext y
        rw [hfv, hg]
        ring
      have e2 : (fun y => f y * fderiv ℝ g y v) = fun y => W y * (Ui i (s, y) * Uti i y) := by
        funext y
        rw [hgv, hf, mul_assoc]
      have e3 : (fun y => f y * g y) = fun y => W y * (Ui i (s, y) * Ut (s, y)) := by
        funext y
        rw [hf, hg, mul_assoc]
      have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f)
        (g := g) (v := v) (by rw [e1]; exact i1.neg.add i2)
        (by rw [e2]; exact hci _ ((hUisc i).mul (hUtic i)))
        (by rw [e3]; exact hci _ ((hUisc i).mul hUtsc))
        (fun y _ => hfd y) (fun y _ => hgd y)
      have i1' : Integrable fun y => -(a y * (b i y * Ui i (s, y) * Ut (s, y))) := i1.neg
      rw [e2, e1, integral_add i1' i2, integral_neg] at key
      rw [key]
      ring
    have i1 : Integrable fun y => a y * e (s, y) := hai _ hec
    have i2 : Integrable fun y => W y * (Ut (s, y) * Utt y) := hci _ (hUtsc.mul hUttc)
    have i3 : ∀ i, Integrable fun y => W y * (Ui i (s, y) * Uti i y) := fun i =>
      hci _ ((hUisc i).mul (hUtic i))
    have i4 : Integrable fun y => W y * (m ^ 2 * (U (s, y) * Ut (s, y))) :=
      hci _ (continuous_const.mul ((hUc.continuous.comp hslice).mul hUtsc))
    have i5 : ∀ i, Integrable fun y => a y * (b i y * Ui i (s, y) * Ut (s, y)) := fun i =>
      hai _ (((hbc i).mul (hUisc i)).mul hUtsc)
    have i6 : ∀ i, Integrable fun y => W y * (Uii i y * Ut (s, y)) := fun i =>
      hci _ ((hUiic i).mul hUtsc)
    have i3s : Integrable fun y => ∑ i, W y * (Ui i (s, y) * Uti i y) :=
      integrable_finsetSum _ fun i _ => i3 i
    have i5s : Integrable fun y => ∑ i, a y * (b i y * Ui i (s, y) * Ut (s, y)) :=
      integrable_finsetSum _ fun i _ => i5 i
    have i6s : Integrable fun y => ∑ i, W y * (Uii i y * Ut (s, y)) :=
      integrable_finsetSum _ fun i _ => i6 i
    -- the equation of motion removes everything but the boundary terms of the weight
    have hzero : (∫ y, W y * (Ut (s, y) * Utt y)) - (∫ y, ∑ i, W y * (Uii i y * Ut (s, y)))
        + ∫ y, W y * (m ^ 2 * (U (s, y) * Ut (s, y))) = 0 := by
      have i26 : Integrable fun y => W y * (Ut (s, y) * Utt y)
          - ∑ i, W y * (Uii i y * Ut (s, y)) := i2.sub i6s
      rw [← integral_sub i2 i6s, ← integral_add i26 i4]
      refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
      have h1 : Utt y = (∑ i, Uii i y) - m ^ 2 * U (s, y) := heq s y
      have h2 : ∑ i, W y * (Uii i y * Ut (s, y)) = W y * ((∑ i, Uii i y) * Ut (s, y)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
      simp only [Pi.zero_apply]
      rw [h1, h2]
      ring
    have hD : ∫ y, fderiv ℝ F (s, y) (1, 0)
        = -∫ y, (a y * e (s, y) - ∑ i, a y * (b i y * Ui i (s, y) * Ut (s, y))) := by
      have j1 : Integrable fun y => -(a y * e (s, y)) := i1.neg
      have j2 : Integrable fun y => W y * (Ut (s, y) * Utt y)
          + ∑ i, W y * (Ui i (s, y) * Uti i y) := i2.add i3s
      have j3 : Integrable fun y => W y * (Ut (s, y) * Utt y)
          + (∑ i, W y * (Ui i (s, y) * Uti i y))
          + W y * (m ^ 2 * (U (s, y) * Ut (s, y))) := j2.add i4
      have e1 : ∫ y, fderiv ℝ F (s, y) (1, 0)
          = -(∫ y, a y * e (s, y)) + ((∫ y, W y * (Ut (s, y) * Utt y))
            + (∑ i, ∫ y, W y * (Ui i (s, y) * Uti i y))
            + ∫ y, W y * (m ^ 2 * (U (s, y) * Ut (s, y)))) := by
        rw [← integral_neg, ← integral_finsetSum _ fun i _ => i3 i, ← integral_add i2 i3s,
          ← integral_add j2 i4, ← integral_add j1 j3]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [hdF, mul_add, Finset.mul_sum]
      rw [e1, integral_sub i1 i5s, integral_finsetSum _ fun i _ => i5 i,
        Finset.sum_congr rfl fun i _ => hparts i, Finset.sum_sub_distrib,
        ← integral_finsetSum _ fun i _ => i6 i]
      linear_combination hzero
    rw [hD, neg_nonpos]
    refine integral_nonneg fun y => ?_
    have ha0 : 0 ≤ a y := expNegInvGlue.monotone.deriv_nonneg
    have h1 : ∑ i, a y * (b i y * Ui i (s, y) * Ut (s, y))
        = a y * ∑ i, Ui i (s, y) * (b i y * Ut (s, y)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, Ui i (s, y) * (b i y * Ut (s, y)) ≤ e (s, y) := by
      have h3 : ∑ i, Ui i (s, y) * (b i y * Ut (s, y))
          ≤ ∑ i, (Ui i (s, y) ^ 2 + b i y ^ 2 * Ut (s, y) ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ => by
          nlinarith [sq_nonneg (Ui i (s, y) - b i y * Ut (s, y))]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul] at h3
      have h4 := mul_le_mul_of_nonneg_right (hbσ y) (sq_nonneg (Ut (s, y)))
      have h5 := mul_nonneg (sq_nonneg m) (sq_nonneg (U (s, y)))
      simp only [he]
      linarith
    rw [Pi.zero_apply, h1, ← mul_sub]
    exact mul_nonneg ha0 (sub_nonneg.2 h2)
  -- the energy vanishes at the start, so it vanishes later
  have hG0 : G 0 = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    rcases le_or_gt (R - 0 - σ y) 0 with hc | hc
    · simp only [hF, hw, Pi.zero_apply]
      rw [show χ (R - 0 - σ y) = 0 from expNegInvGlue.zero_of_nonpos hc, zero_mul]
    have hy : ‖y - x₀‖ < R := by linarith [hσr y]
    have hU0 : U (0, y) = 0 := (h0 y hy).1
    have hUt0 : Ut (0, y) = 0 :=
      (hasDerivAt_time (hUc.differentiable two_ne_zero) 0 y).deriv.symm.trans (h0 y hy).2
    have hUi0 : ∀ i, Ui i (0, y) = 0 := by
      intro i
      have h1 : (fun z => U (0, z)) =ᶠ[𝓝 y] fun _ => 0 := by
        have ho : IsOpen {z : Space d | ‖z - x₀‖ < R} :=
          isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
        filter_upwards [ho.mem_nhds hy] with z hz using (h0 z hz).1
      have h2 := fderiv_space (hUc.differentiable two_ne_zero) 0 y
        (EuclideanSpace.basisFun (Fin d) ℝ i)
      rw [h1.fderiv_eq] at h2
      simpa [hUi, spaceDir] using h2.symm
    simp [hF, he, hU0, hUt0, hUi0]
  have hF0 : ∀ q y, 0 ≤ F (q, y) := fun q y => mul_nonneg (expNegInvGlue.nonneg _) (he0 _)
  have hGt : G t ≤ 0 := by
    have hD : ∀ q ∈ Icc (0 : ℝ) t, ∃ D ≤ 0, HasDerivAt G D q := fun q hq => hderiv q hq.1
    have hanti : AntitoneOn G (Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (fun q hq => ?_) (fun q hq => ?_)
        fun q hq => ?_
      · obtain ⟨D, _, hD'⟩ := hD q hq
        exact hD'.continuousAt.continuousWithinAt
      · obtain ⟨D, _, hD'⟩ := hD q (interior_subset hq)
        exact hD'.differentiableAt.differentiableWithinAt
      · obtain ⟨D, hD0, hD'⟩ := hD q (interior_subset hq)
        rw [hD'.deriv]
        exact hD0
    exact (hanti (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht).trans_eq hG0
  have hFt : F (t, x) = 0 := by
    have hslice : Continuous fun y => F (t, y) :=
      hFc.continuous.comp (continuous_const.prodMk continuous_id)
    have hs : HasCompactSupport fun y => F (t, y) :=
      HasCompactSupport.intro hKc fun y hy => by
        simp only [hF, hwK t (by linarith) y hy, zero_mul]
    have h1 : ∫ y, F (t, y) = 0 := le_antisymm hGt (integral_nonneg (hF0 t))
    rw [integral_eq_zero_iff_of_nonneg (hF0 t) (hslice.integrable_of_hasCompactSupport hs),
      hslice.ae_eq_iff_eq volume (continuous_zero : Continuous (0 : Space d → ℝ))] at h1
    exact congrFun h1 x
  have hwx : 0 < w (t, x) := expNegInvGlue.pos_of_pos (by linarith)
  have hex : e (t, x) = 0 := (mul_eq_zero.1 hFt).resolve_left hwx.ne'
  have h1 : m ^ 2 * U (t, x) ^ 2 = 0 := by
    have h2 : 0 ≤ ∑ i, Ui i (t, x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 := sq_nonneg (Ut (t, x))
    have h4 := mul_nonneg (sq_nonneg m) (sq_nonneg (U (t, x)))
    simp only [he] at hex
    linarith
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 hm.ne'))

/-- **Finite speed of propagation** for the Klein–Gordon equation: if `u` and `∂ₜu` vanish at
`t = 0` in the ball of radius `R` around `x₀`, then `u(t, x) = 0` for `|t| + |x - x₀| < R`. -/
theorem SolvesKleinGordon.eq_zero_of_cone {u : ℝ → Space d → ℝ} (h : SolvesKleinGordon m u)
    (hm : 0 < m) {x₀ x : Space d} {R t : ℝ}
    (h0 : ∀ y, ‖y - x₀‖ < R → u 0 y = 0 ∧ deriv (fun s => u s y) 0 = 0)
    (hx : |t| + ‖x - x₀‖ < R) : u t x = 0 := by
  rcases le_total 0 t with ht | ht
  · exact h.eq_zero_of_cone_of_nonneg hm ht h0 (by rwa [abs_of_nonneg ht] at hx)
  · have h' := h.neg_time.eq_zero_of_cone_of_nonneg hm (neg_nonneg.2 ht) (x₀ := x₀) (x := x)
      (R := R) (fun y hy => ?_) (by rwa [abs_of_nonpos ht] at hx)
    · simpa using h'
    · refine ⟨by simpa using (h0 y hy).1, ?_⟩
      rw [deriv_comp_neg (fun r => u r y), neg_zero, (h0 y hy).2, neg_zero]

/-! ### The solution with initial data `u = 0`, `∂ₜu = h` -/

/-- The wave covector `(σ ω(ξ), 2π ξ)` of a plane wave. -/
def waveCovector (m σ : ℝ) (ξ : Space d) : (ℝ × Space d) →L[ℝ] ℝ :=
  (σ * freq m ξ) • ContinuousLinearMap.fst ℝ ℝ (Space d)
    + (2 * π) • (innerSL ℝ ξ ∘L ContinuousLinearMap.snd ℝ ℝ (Space d))

theorem waveCovector_apply (m σ : ℝ) (ξ : Space d) (p : ℝ × Space d) :
    waveCovector m σ ξ p = σ * freq m ξ * p.1 + 2 * π * ⟪ξ, p.2⟫_ℝ := rfl

/-- The amplitude `ĥ / ω`. -/
def waveAmplitude (m : ℝ) (h : TestFunction d) (ξ : Space d) : ℂ :=
  testFourier h ξ / (freq m ξ : ℂ)

/-- The superposition of the plane waves with positive (`σ = 1`) or negative (`σ = -1`)
frequency. -/
def planeWaves (m σ : ℝ) (h : TestFunction d) : ℝ × Space d → ℂ :=
  phaseIntegral volume (waveCovector m σ) (waveAmplitude m h)

theorem hasIntegrableMoments_wave (hm : 0 < m) {σ : ℝ} (hσ : |σ| = 1) (h : TestFunction d) :
    HasIntegrableMoments volume (waveCovector m σ) (waveAmplitude (d := d) m h) := by
  have hc := continuous_freq (d := d) m
  have hk : Continuous (waveCovector (d := d) m σ) := by
    have h1 : Continuous fun ξ : Space d => innerSL ℝ ξ ∘L ContinuousLinearMap.snd ℝ ℝ (Space d) :=
      (innerSL ℝ).continuous.clm_comp continuous_const
    unfold waveCovector
    fun_prop
  have ha : Continuous (waveAmplitude (d := d) m h) :=
    (testFourier h).continuous.div (Complex.continuous_ofReal.comp hc) fun ξ =>
      Complex.ofReal_ne_zero.2 (freq_pos hm ξ).ne'
  refine ⟨hk.aestronglyMeasurable, ha.aestronglyMeasurable, fun n => ?_⟩
  have hkb : ∀ ξ : Space d, ‖waveCovector m σ ξ‖ ≤ m + 4 * π * ‖ξ‖ := by
    intro ξ
    have h1 : ‖waveCovector m σ ξ‖ ≤ freq m ξ + 2 * π * ‖ξ‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_pos (freq_pos hm ξ)]
        exact mul_le_of_le_one_right (freq_pos hm ξ).le (ContinuousLinearMap.norm_fst_le _ _ _)
      · rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le]
        refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        rw [innerSL_apply_norm]
        exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _)
    have h2 := freq_le m ξ
    rw [abs_of_pos hm] at h2
    linarith
  have hab : ∀ ξ : Space d, ‖waveAmplitude m h ξ‖ ≤ ‖testFourier h ξ‖ / m := by
    intro ξ
    rw [waveAmplitude, norm_div, Complex.norm_real, Real.norm_of_nonneg (freq_pos hm ξ).le]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hm (le_freq m ξ)
  have hint : Integrable fun ξ : Space d => 2 ^ (n - 1) / m
      * (m ^ n * (‖ξ‖ ^ 0 * ‖testFourier h ξ‖)
        + (4 * π) ^ n * (‖ξ‖ ^ n * ‖testFourier h ξ‖)) :=
    ((((testFourier h).integrable_pow_mul volume 0).const_mul _).add
      (((testFourier h).integrable_pow_mul volume n).const_mul _)).const_mul _
  refine hint.mono' ((hk.norm.pow n).mul ha.norm).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  have h4π : 0 ≤ 4 * π * ‖ξ‖ := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
  have h1 : ‖waveCovector m σ ξ‖ ^ n ≤ 2 ^ (n - 1) * (m ^ n + (4 * π * ‖ξ‖) ^ n) :=
    (pow_le_pow_left₀ (norm_nonneg _) (hkb ξ) n).trans (add_pow_le hm.le h4π n)
  refine (mul_le_mul h1 (hab ξ) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow (4 * π)]
  ring

/-- The **solution** of the Klein–Gordon equation with `u = 0`, `∂ₜu = h` at `t = 0`. -/
def kgSolution (m : ℝ) (h : TestFunction d) (t : ℝ) (x : Space d) : ℝ :=
  ((planeWaves m 1 h (t, x) - planeWaves m (-1) h (t, x)) / (2 * Complex.I)).re

/-- The real part of `z / 2i`, as a linear map. -/
def halfImag : ℂ →L[ℝ] ℝ := Complex.reCLM ∘L
  ((2 * Complex.I)⁻¹ • ContinuousLinearMap.id ℝ ℂ)

theorem halfImag_apply (z : ℂ) : halfImag z = (z / (2 * Complex.I)).re := by
  rw [div_eq_inv_mul]
  rfl

theorem kgSolution_eq (m : ℝ) (h : TestFunction d) :
    (fun p : ℝ × Space d => kgSolution m h p.1 p.2)
      = fun p => halfImag (planeWaves m 1 h p - planeWaves m (-1) h p) := by
  funext p
  rw [halfImag_apply]
  rfl

private theorem abs_one' : |(1 : ℝ)| = 1 := abs_one

private theorem abs_neg_one' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]

theorem contDiff_kgSolution (hm : 0 < m) (h : TestFunction d) :
    ContDiff ℝ 2 fun p : ℝ × Space d => kgSolution m h p.1 p.2 := by
  rw [kgSolution_eq]
  exact halfImag.contDiff.comp
    ((contDiff_phaseIntegral (hasIntegrableMoments_wave hm abs_one' h) 2).sub
      (contDiff_phaseIntegral (hasIntegrableMoments_wave hm abs_neg_one' h) 2))

/-- The amplitude of a directional derivative of a superposition of plane waves. -/
def waveDeriv (m σ : ℝ) (v : ℝ × Space d) (c : Space d → ℂ) (ξ : Space d) : ℂ :=
  (((waveCovector m σ ξ v : ℝ) : ℂ) * Complex.I) • c ξ

theorem dirDeriv_halfImag {c₁ c₂ : Space d → ℂ}
    (h1 : HasIntegrableMoments volume (waveCovector m 1) c₁)
    (h2 : HasIntegrableMoments volume (waveCovector (d := d) m (-1)) c₂) (v : ℝ × Space d) :
    dirDeriv v (fun p => halfImag (phaseIntegral volume (waveCovector m 1) c₁ p
        - phaseIntegral volume (waveCovector m (-1)) c₂ p))
      = fun p => halfImag
        (phaseIntegral volume (waveCovector m 1) (waveDeriv m 1 v c₁) p
          - phaseIntegral volume (waveCovector m (-1)) (waveDeriv m (-1) v c₂) p) := by
  funext p
  have hf : Differentiable ℝ fun p => halfImag (phaseIntegral volume (waveCovector m 1) c₁ p
      - phaseIntegral volume (waveCovector m (-1)) c₂ p) := fun q =>
    halfImag.differentiableAt.comp q ((hasFDerivAt_phaseIntegral h1 q).differentiableAt.sub
      (hasFDerivAt_phaseIntegral h2 q).differentiableAt)
  have hl : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h3 : HasDerivAt (fun s : ℝ => halfImag
      (phaseIntegral volume (waveCovector m 1) c₁ (p + s • v)
        - phaseIntegral volume (waveCovector m (-1)) c₂ (p + s • v)))
      (dirDeriv v (fun p => halfImag (phaseIntegral volume (waveCovector m 1) c₁ p
        - phaseIntegral volume (waveCovector m (-1)) c₂ p)) p) 0 := by
    have h4 : HasFDerivAt (fun p => halfImag (phaseIntegral volume (waveCovector m 1) c₁ p
        - phaseIntegral volume (waveCovector m (-1)) c₂ p))
        (fderiv ℝ (fun p => halfImag (phaseIntegral volume (waveCovector m 1) c₁ p
          - phaseIntegral volume (waveCovector m (-1)) c₂ p)) p) (p + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact (hf p).hasFDerivAt
    exact h4.comp_hasDerivAt 0 hl
  have h5 := halfImag.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_phaseIntegral_line h1 p v 0).sub (hasDerivAt_phaseIntegral_line h2 p v 0))
  refine h3.unique (h5.congr_deriv ?_)
  rw [zero_smul, add_zero]
  rfl

/-- The Fourier solution solves the Klein–Gordon equation. -/
theorem solvesKleinGordon_kgSolution (hm : 0 < m) (h : TestFunction d) :
    SolvesKleinGordon m (kgSolution m h) := by
  refine (solvesKleinGordon_iff (contDiff_kgSolution hm h)).2 fun t x => ?_
  have h1 := hasIntegrableMoments_wave hm abs_one' h
  have h2 := hasIntegrableMoments_wave hm abs_neg_one' h
  have hd : ∀ v w : ℝ × Space d,
      dirDeriv w (dirDeriv v fun p => kgSolution m h p.1 p.2) (t, x)
        = halfImag (phaseIntegral volume (waveCovector m 1)
              (waveDeriv m 1 w (waveDeriv m 1 v (waveAmplitude m h))) (t, x)
          - phaseIntegral volume (waveCovector m (-1))
              (waveDeriv m (-1) w (waveDeriv m (-1) v (waveAmplitude m h))) (t, x)) := by
    intro v w
    rw [kgSolution_eq, planeWaves, planeWaves, dirDeriv_halfImag h1 h2,
      dirDeriv_halfImag (c₁ := waveDeriv m 1 v (waveAmplitude m h))
        (c₂ := waveDeriv m (-1) v (waveAmplitude m h)) (h1.lineDeriv v) (h2.lineDeriv v)]
  have hu : kgSolution m h t x = halfImag (planeWaves m 1 h (t, x) - planeWaves m (-1) h (t, x)) :=
    congrFun (kgSolution_eq m h) (t, x)
  have key : ∀ σ : ℝ, |σ| = 1 →
      phaseIntegral volume (waveCovector m σ)
          (waveDeriv m σ (1, 0) (waveDeriv m σ (1, 0) (waveAmplitude m h))) (t, x)
        = (∑ i, phaseIntegral volume (waveCovector m σ)
            (waveDeriv m σ (spaceDir i) (waveDeriv m σ (spaceDir i) (waveAmplitude m h))) (t, x))
          - (m ^ 2 : ℝ) • planeWaves m σ h (t, x) := by
    intro σ hσ
    have hi := hasIntegrableMoments_wave (d := d) hm hσ h
    have hint : ∀ v : ℝ × Space d, Integrable fun ξ =>
        Complex.exp (((waveCovector m σ ξ (t, x) : ℝ) : ℂ) * Complex.I)
          • waveDeriv m σ v (waveDeriv m σ v (waveAmplitude m h)) ξ := fun v =>
      ((hi.lineDeriv v).lineDeriv v).integrable (t, x)
    rw [planeWaves, phaseIntegral, phaseIntegral]
    simp only [phaseIntegral]
    rw [← integral_finsetSum _ fun i _ => hint (spaceDir i), ← integral_smul,
      ← integral_sub (integrable_finsetSum _ fun i _ => hint (spaceDir i))
        ((hi.integrable (t, x)).fun_smul (m ^ 2 : ℝ))]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
    have hξ : ∑ i, waveCovector m σ ξ (spaceDir i) ^ 2 = freq m ξ ^ 2 - m ^ 2 := by
      have e : ∀ i, waveCovector m σ ξ (spaceDir i)
          = 2 * π * ⟪ξ, EuclideanSpace.basisFun (Fin d) ℝ i⟫_ℝ := by
        intro i
        rw [waveCovector_apply, spaceDir, mul_zero, zero_add]
      simp only [e, mul_pow (2 * π)]
      rw [← Finset.mul_sum, (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_inner_left, freq_sq]
      ring
    have ht : waveCovector m σ ξ (1, 0) = σ * freq m ξ := by
      rw [waveCovector_apply, inner_zero_right, mul_zero, add_zero, mul_one]
    have hw : ∀ v, waveDeriv m σ v (waveDeriv m σ v (waveAmplitude m h)) ξ
        = -((waveCovector m σ ξ v : ℂ) ^ 2 * waveAmplitude m h ξ) := by
      intro v
      simp only [waveDeriv, smul_eq_mul]
      linear_combination ((waveCovector m σ ξ v : ℂ) ^ 2 * waveAmplitude m h ξ) * Complex.I_sq
    simp only [hw, smul_eq_mul, Complex.real_smul]
    rw [← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_mul, ht]
    have hξ' : ∑ i, (waveCovector m σ ξ (spaceDir i) : ℂ) ^ 2
        = (freq m ξ : ℂ) ^ 2 - (m : ℂ) ^ 2 := by
      exact_mod_cast hξ
    have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
    rw [hξ', Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination (-(Complex.exp (((waveCovector m σ ξ (t, x) : ℝ) : ℂ) * Complex.I)
      * (freq m ξ : ℂ) ^ 2 * waveAmplitude m h ξ)) * hσ'
  simp only [hd]
  rw [key 1 abs_one', key (-1) abs_neg_one', hu, ← map_sum, ← smul_eq_mul (m ^ 2), ← map_smul,
    ← map_sub, Finset.sum_sub_distrib, smul_sub]
  congr 1
  abel

/-- The integral `∫ sin(ωt)/ω ĥ(ξ) e^{2πiξ·x} dξ` is real and is the solution. -/
theorem ofReal_kgSolution (hm : 0 < m) (h : TestFunction d) (t : ℝ) (x : Space d) :
    (kgSolution m h t x : ℂ) = ∫ ξ, ((Real.sin (freq m ξ * t) / freq m ξ : ℝ) : ℂ)
      * testFourier h ξ * (𝐞 ⟪ξ, x⟫_ℝ : ℂ) := by
  set I := ∫ ξ, ((Real.sin (freq m ξ * t) / freq m ξ : ℝ) : ℂ)
      * testFourier h ξ * (𝐞 ⟪ξ, x⟫_ℝ : ℂ) with hI
  have h1 := (hasIntegrableMoments_wave hm abs_one' h).integrable (t, x)
  have h2 := (hasIntegrableMoments_wave hm abs_neg_one' h).integrable (t, x)
  have he : (planeWaves m 1 h (t, x) - planeWaves m (-1) h (t, x)) / (2 * Complex.I) = I := by
    rw [planeWaves, planeWaves, phaseIntegral, phaseIntegral, ← integral_sub h1 h2,
      ← integral_div, hI]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have hs : Complex.exp ((((freq m ξ * t) : ℝ) : ℂ) * Complex.I)
          - Complex.exp (((-(freq m ξ * t) : ℝ) : ℂ) * Complex.I)
        = 2 * Complex.I * (Real.sin (freq m ξ * t) : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
        Complex.sin_neg, Complex.ofReal_sin]
      ring
    have hw : ∀ σ : ℝ, Complex.exp (((waveCovector m σ ξ (t, x) : ℝ) : ℂ) * Complex.I)
        = Complex.exp (((σ * (freq m ξ * t) : ℝ) : ℂ) * Complex.I) * (𝐞 ⟪ξ, x⟫_ℝ : ℂ) := by
      intro σ
      rw [Real.fourierChar_apply, ← Complex.exp_add, waveCovector_apply]
      congr 1
      push_cast
      ring
    simp only [hw, one_mul, neg_one_mul, smul_eq_mul, waveAmplitude, Complex.ofReal_div]
    have h0 : (freq m ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (freq_pos hm ξ).ne'
    rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    linear_combination ((𝐞 ⟪ξ, x⟫_ℝ : ℂ) * testFourier h ξ / (freq m ξ : ℂ)) * hs
  have hr : conj I = I := by
    rw [hI, ← integral_conj, ← integral_neg_eq_self (fun ξ : Space d =>
      ((Real.sin (freq m ξ * t) / freq m ξ : ℝ) : ℂ) * testFourier h ξ * (𝐞 ⟪ξ, x⟫_ℝ : ℂ))]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    simp only [map_mul, Complex.conj_ofReal, freq_neg, testFourier_neg, inner_neg_left,
      AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rw [kgSolution, he]
  exact Complex.conj_eq_iff_re.1 hr

/-- The solution vanishes at `t = 0`. -/
theorem kgSolution_zero (hm : 0 < m) (h : TestFunction d) (x : Space d) :
    kgSolution m h 0 x = 0 := by
  have h1 := ofReal_kgSolution hm h 0 x
  simp only [mul_zero, Real.sin_zero, zero_div, Complex.ofReal_zero, zero_mul,
    integral_zero] at h1
  exact_mod_cast h1

/-- The time derivative of the solution at `t = 0` is `h`. -/
theorem deriv_kgSolution_zero (hm : 0 < m) (h : TestFunction d) (x : Space d) :
    deriv (fun s => kgSolution m h s x) 0 = h x := by
  have h1 := hasIntegrableMoments_wave hm abs_one' h
  have h2 := hasIntegrableMoments_wave hm abs_neg_one' h
  have hd := (hasDerivAt_time ((contDiff_kgSolution hm h).differentiable two_ne_zero) 0 x).deriv
  rw [hd, kgSolution_eq, planeWaves, planeWaves, dirDeriv_halfImag h1 h2]
  beta_reduce
  rw [halfImag_apply]
  have i1 := (h1.lineDeriv (1, 0)).integrable (0, x)
  have i2 := (h2.lineDeriv (1, 0)).integrable (0, x)
  have he : (phaseIntegral volume (waveCovector m 1) (waveDeriv m 1 (1, 0) (waveAmplitude m h))
          (0, x)
        - phaseIntegral volume (waveCovector m (-1)) (waveDeriv m (-1) (1, 0) (waveAmplitude m h))
          (0, x)) / (2 * Complex.I)
      = 𝓕⁻ (testFourier h : Space d → ℂ) x := by
    unfold waveDeriv
    rw [phaseIntegral, phaseIntegral, ← integral_sub i1 i2, ← integral_div, Real.fourierInv_eq]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have h0 : (freq m ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (freq_pos hm ξ).ne'
    have hw : ∀ σ : ℝ, Complex.exp (((waveCovector m σ ξ (0, x) : ℝ) : ℂ) * Complex.I)
        = (𝐞 ⟪ξ, x⟫_ℝ : ℂ) := by
      intro σ
      rw [Real.fourierChar_apply, waveCovector_apply, mul_zero, zero_add]
    have ht : ∀ σ : ℝ, waveCovector m σ ξ (1, 0) = σ * freq m ξ := by
      intro σ
      rw [waveCovector_apply, inner_zero_right, mul_zero, add_zero, mul_one]
    simp only [hw, ht, smul_eq_mul, waveAmplitude, Circle.smul_def]
    rw [div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    push_cast
    field_simp
    ring
  have hinv : 𝓕⁻ (testFourier h : Space d → ℂ) x = (h x : ℂ) := by
    have e : 𝓕⁻ (testFourier h) = toSchwartz h := by
      rw [testFourier]
      exact FourierTransform.fourierInv_fourier_eq _
    rw [← SchwartzMap.fourierInv_coe, e, toSchwartz_apply]
  rw [he, hinv, Complex.ofReal_re]

end PhysicsMath.QuantumFieldTheory.FreeField
