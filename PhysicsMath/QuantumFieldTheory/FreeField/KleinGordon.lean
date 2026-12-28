module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import PhysicsMath.Mathematics.CompactParametricDeriv
public import PhysicsMath.QuantumFieldTheory.FreeField.OneParticle

/-!
# The Klein–Gordon equation

`∂ₜ²u = Δu - m²u` in `d` space dimensions (`c = 1`) and the finite speed of propagation of its
solutions.

The finite speed of propagation is proved with the energy `∫ w e dx`,
`e = ½ (u_t² + |∇u|² + m² u²)`, with a smooth weight `w` whose support shrinks with speed `1`.
It does not increase. No condition on the solution at infinity is needed.

## Physical assumptions
- None beyond the equation itself, which is the equation of motion of the free field.

## Main definitions
- `SolvesKleinGordon m u`: `u` is a `C²` solution

## Main results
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

end PhysicsMath.QuantumFieldTheory.FreeField
