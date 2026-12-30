module

public import PhysicsMath.Mathematics.MaximumPrinciple
public import PhysicsMath.Mathematics.PseudoRiemannian.Linearized
public import PhysicsMath.Relativity.General.EinsteinEquation
public import PhysicsMath.Relativity.General.NewtonianLimit.Motion

/-!
# The Newtonian limit

The static weak-field metric, in the coordinates `(x⁰ = c t, z)` with `z ∈ ℝ³`, is

`g = diag(1 + 2 Φ/c², -(1 - 2 Φ/c²), -(1 - 2 Φ/c²), -(1 - 2 Φ/c²))`.

The smallness of the potential is made precise by replacing `Φ` with `ε Φ` and differentiating at
`ε = 0`, where the metric is flat. Every statement below is exact.

* **Motion.** The coordinate acceleration `d²z/dt²` of a geodesic is computed exactly. At `ε = 0` it
  vanishes, and its derivative is `-∇Φ (1 + |v|²/c²) + 4 (v·∇Φ) v/c²`: Newton's `-∇Φ` for slow
  particles.
* **Field equation.** At `ε = 0` the Einstein tensor vanishes, and its derivative has the single
  component `G_00 = 2 ΔΦ/c²`. With matter at rest of density `ε ρ`, `T_00 = ε ρ c²`, Einstein's
  equation holds to first order in `ε` if and only if `ΔΦ = κ c⁴ ρ / 2`. This is Poisson's equation
  `ΔΦ = 4 π G ρ` exactly when `κ = 8 π G / c⁴`.

The linearized Einstein tensor is the case `h_ab = (2 Φ/c²) δ_ab` of the linearization around a
constant metric (`Mathematics/PseudoRiemannian/Linearized.lean`).

The metric is an input. That it solves the field equation beyond first order is not claimed, and it
does not.

## Physical assumptions
- Free fall, `IsFreeFall` (from `General/Postulates.lean`), and Einstein's equation,
  `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`).
- The source is dust at rest: `T_00 = ρ c²` to first order, all other components zero.

## Main results
The motion is in `NewtonianLimit/Motion.lean`:
- `IsGeodesic.deriv_deriv_eq_coordinateAcceleration`: the geodesic equation in terms of the
  coordinate time
- `coordinateAcceleration_staticMetric`, `hasDerivAt_coordinateAcceleration`: Newton's law

The field equation is here:
- `hasDerivAt_einstein_staticMetric`: the linearized Einstein tensor
- `firstOrder_einsteinEquation_iff`, `firstOrder_einsteinEquation_iff_poisson`: Poisson's equation

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §87, §99
- R. M. Wald, *General Relativity*, §4.4
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.SpaceTime.Minkowski

namespace PhysicsMath.Relativity.General

variable {W : Set (Fin 3 → ℝ)} {hW : IsOpen W} {Φ : (Fin 3 → ℝ) → ℝ} {hΦ : ContDiffOn ℝ ∞ Φ W}
  {c ε : ℝ} {y : Fin 4 → ℝ}

/-! ### Einstein's equation -/

/-- The static potential as a perturbation `h_ab = (2 Φ/c²) δ_ab` of the Minkowski metric. -/
private noncomputable def staticPerturbation (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (c : ℝ) : FlatPerturbation 4 where
  background := minkowskiMatrix
  background_isSymm := minkowskiMatrix_isSymm
  background_det_ne_zero := minkowskiMatrix_det_ne_zero
  domain := (Fin.tail : (Fin 4 → ℝ) → Fin 3 → ℝ) ⁻¹' W
  isOpen_domain := isOpen_preimage_tail hW
  toFun z := (2 * (Φ (Fin.tail z) / c ^ 2)) • 1
  smooth z hz a b := by
    have h : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => Φ (Fin.tail z) / c ^ 2) z :=
      ((hΦ.contDiffAt (hW.mem_nhds hz)).comp z contDiff_tail.contDiffAt).div_const _
    exact (contDiffAt_const.mul h).mul contDiffAt_const
  isSymm _ _ := Matrix.isSymm_one.smul _

private theorem staticPerturbation_toFun (ε : ℝ) (z : Fin 4 → ℝ) :
    ((staticPerturbation hW hΦ c).metric ε).toFun z = (staticMetric W hW Φ hΦ c ε).toFun z := by
  rw [staticMetric_apply, FlatPerturbation.metric_toFun]
  ext a b
  by_cases h : a = b
  · subst h
    simp only [staticPerturbation, minkowskiMatrix, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul]
    ring
  · simp [staticPerturbation, minkowskiMatrix, h]

/-- The second derivatives of the perturbation: only the spatial ones survive. -/
private theorem secondDeriv_staticPerturbation (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hy : Fin.tail y ∈ W) (a b : Fin 4) :
    secondDeriv (staticPerturbation hW hΦ c).toFun y a b
      = (2 * partialDeriv a (partialDeriv b fun z => Φ (Fin.tail z) / c ^ 2) y) • 1 := by
  set ψ : (Fin 4 → ℝ) → ℝ := fun z => Φ (Fin.tail z) / c ^ 2 with hψ
  have hψs : ∀ z : Fin 4 → ℝ, Fin.tail z ∈ W → ContDiffAt ℝ ∞ ψ z := fun z hz =>
    ((hΦ.contDiffAt (hW.mem_nhds hz)).comp z contDiff_tail.contDiffAt).div_const _
  ext i j
  have h : (fun z => (staticPerturbation hW hΦ c).toFun z i j)
      = fun z => 2 * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j * ψ z := by
    funext z
    simp only [staticPerturbation, Matrix.smul_apply, smul_eq_mul, hψ]
    ring
  have h1 : ∀ z ∈ (Fin.tail : (Fin 4 → ℝ) → Fin 3 → ℝ) ⁻¹' W,
      partialDeriv b (fun w => 2 * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j * ψ w) z
        = 2 * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j * partialDeriv b ψ z := fun z hz =>
    partialDeriv_const_mul _ (differentiableAt_of_smooth (hψs z hz))
  rw [secondDeriv_apply, h, partialDeriv_congr (Filter.eventually_of_mem
      ((isOpen_preimage_tail hW).mem_nhds hy) h1),
    partialDeriv_const_mul _ (differentiableAt_of_smooth
      (contDiffAt_partialDeriv (hψs y hy))), Matrix.smul_apply, smul_eq_mul]
  ring

/-- The linearized Ricci tensor of a static potential is `δ_bd ΔΦ/c²`. -/
private theorem linRicci_staticPerturbation (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hy : Fin.tail y ∈ W) :
    linRicci minkowskiMatrix (secondDeriv (staticPerturbation hW hΦ c).toFun y)
      = (laplacian Φ (Fin.tail y) / c ^ 2) • 1 := by
  set ψ : (Fin 4 → ℝ) → ℝ := fun z => Φ (Fin.tail z) / c ^ 2 with hψ
  set s : Fin 4 → Fin 4 → ℝ := fun a b => partialDeriv a (partialDeriv b ψ) y with hs
  have hsec : ∀ a b, secondDeriv (staticPerturbation hW hΦ c).toFun y a b
      = (2 * s a b) • (1 : Matrix (Fin 4) (Fin 4) ℝ) :=
    fun a b => secondDeriv_staticPerturbation hW hΦ hy a b
  -- the second derivatives of the potential
  have hfirst : ∀ f, partialDeriv f ψ =ᶠ[𝓝 y] fun z => Fin.cases (motive := fun _ => ℝ) 0
      (fun i => partialDeriv i Φ (Fin.tail z) / c ^ 2) f := fun f =>
    Filter.eventually_of_mem ((isOpen_preimage_tail hW).mem_nhds hy)
      fun z hz => partialDeriv_potential hW hΦ hz f
  have htime : ∀ e, s e 0 = 0 := fun e => by
    simp only [hs]
    rw [partialDeriv_congr (hfirst 0)]
    simp
  have hsecond : ∀ (e : Fin 4) (i : Fin 3), s e i.succ
      = Fin.cases (motive := fun _ => ℝ) 0
          (fun j => partialDeriv j (partialDeriv i Φ) (Fin.tail y) / c ^ 2) e := fun e i => by
    have hd : DifferentiableAt ℝ (partialDeriv i Φ) (Fin.tail y) :=
      differentiableAt_of_smooth (contDiffAt_partialDeriv (hΦ.contDiffAt (hW.mem_nhds hy)))
    have h : (fun w => partialDeriv i Φ w / c ^ 2)
        = fun w => (c ^ 2)⁻¹ * partialDeriv i Φ w := by
      funext w; rw [div_eq_inv_mul]
    simp only [hs]
    rw [partialDeriv_congr (hfirst i.succ)]
    simp only [Fin.cases_succ]
    rw [partialDeriv_comp_tail (f := fun w => partialDeriv i Φ w / c ^ 2)
      (by simpa only [div_eq_mul_inv] using hd.mul_const (c ^ 2)⁻¹)]
    refine Fin.cases rfl (fun j => ?_) e
    simp only [Fin.cases_succ]
    rw [h, partialDeriv_const_mul _ hd, div_eq_inv_mul]
  have hzero : ∀ e, s 0 e = 0 := fun e => by
    refine Fin.cases (htime 0) (fun i => ?_) e
    rw [hsecond, Fin.cases_zero]
  have hlap : ∑ a, metricSign a * s a a = -(laplacian Φ (Fin.tail y) / c ^ 2) := by
    rw [Fin.sum_univ_succ, htime, mul_zero, zero_add, laplacian, Finset.sum_div,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : metricSign i.succ = -1 := by fin_cases i <;> simp [metricSign]
    rw [hsecond, Fin.cases_succ, h1, neg_one_mul]
  have hsum : ∑ a, metricSign a = -2 := by
    simp [Fin.sum_univ_four, metricSign]
    norm_num
  have hsign : ∀ a b : Fin 4, s a b * (metricSign a + metricSign b + 2) = 0 := fun a b => by
    refine Fin.cases ?_ (fun i => ?_) a
    · rw [hzero, zero_mul]
    refine Fin.cases ?_ (fun j => ?_) b
    · rw [htime, zero_mul]
    have h1 : ∀ k : Fin 3, metricSign k.succ = -1 := fun k => by fin_cases k <;> simp [metricSign]
    rw [h1, h1]
    ring
  ext b d
  have h : linRicci minkowskiMatrix
        (secondDeriv (staticPerturbation hW hΦ c).toFun y) b d
      = ∑ a, metricSign a * (s b a * (1 : Matrix (Fin 4) (Fin 4) ℝ) a d
          + s a d * (1 : Matrix (Fin 4) (Fin 4) ℝ) b a
          - s a a * (1 : Matrix (Fin 4) (Fin 4) ℝ) b d
          - s b d * (1 : Matrix (Fin 4) (Fin 4) ℝ) a a) := by
    simp only [linRicci, linRiemann, minkowskiMatrix_inv, Matrix.of_apply]
    simp only [minkowskiMatrix, Matrix.diagonal_mul, Matrix.of_apply, linRiemannLower, hsec,
      Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h2 : ∑ a, metricSign a * (s b a * (1 : Matrix (Fin 4) (Fin 4) ℝ) a d
          + s a d * (1 : Matrix (Fin 4) (Fin 4) ℝ) b a
          - s a a * (1 : Matrix (Fin 4) (Fin 4) ℝ) b d
          - s b d * (1 : Matrix (Fin 4) (Fin 4) ℝ) a a)
      = s b d * (metricSign b + metricSign d) - (∑ a, metricSign a * s a a)
          * (1 : Matrix (Fin 4) (Fin 4) ℝ) b d - (∑ a, metricSign a) * s b d := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · simp [Matrix.one_apply]
        ring
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by rw [Matrix.one_apply_eq, mul_one]
  rw [h, h2, hlap, hsum, Matrix.smul_apply, smul_eq_mul]
  linear_combination hsign b d

/-- **The linearized Einstein tensor** of a static potential: at `ε = 0` it vanishes, and its
derivative has the single component `G_00 = 2 ΔΦ/c²`. It is the case `h_ab = (2 Φ/c²) δ_ab` of
the linearized Einstein tensor around a constant metric. -/
theorem hasDerivAt_einstein_staticMetric (hy : Fin.tail y ∈ W) (a b : Fin 4) :
    (staticMetric W hW Φ hΦ c 0).einstein y a b = 0 ∧
      HasDerivAt (fun ε => (staticMetric W hW Φ hΦ c ε).einstein y a b)
        (Matrix.single 0 0 (2 * laplacian Φ (Fin.tail y) / c ^ 2) a b) 0 := by
  set p := staticPerturbation hW hΦ c with hp
  have hmem : y ∈ p.domain := hy
  have htoFun : ∀ ε, (p.metric ε).toFun = (staticMetric W hW Φ hΦ c ε).toFun :=
    fun ε => funext fun z => staticPerturbation_toFun ε z
  have heq : ∀ ε, (staticMetric W hW Φ hΦ c ε).einstein y = (p.metric ε).einstein y := fun ε => by
    have h : (staticMetric W hW Φ hΦ c ε).toFun =ᶠ[𝓝 y] (p.metric ε).toFun := by rw [htoFun]
    rw [ChartMetric.einstein, ChartMetric.einstein, ChartMetric.ricci_congr h,
      ChartMetric.scalarCurvature_congr h, htoFun]
  simp only [heq]
  refine ⟨by rw [p.einstein_metric_zero, Matrix.zero_apply], ?_⟩
  refine (p.hasEntryDerivAt_einstein hmem a b).congr_deriv ?_
  have hric : linRicci p.background (secondDeriv p.toFun y)
      = (laplacian Φ (Fin.tail y) / c ^ 2) • 1 := linRicci_staticPerturbation hW hΦ hy
  have hbg : p.background = minkowskiMatrix := by simp only [hp, staticPerturbation]
  have hscalar : linScalar p.background (secondDeriv p.toFun y)
      = -2 * (laplacian Φ (Fin.tail y) / c ^ 2) := by
    rw [linScalar, hric, hbg, minkowskiMatrix_inv, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, minkowskiMatrix, Matrix.trace_diagonal]
    simp [Fin.sum_univ_four, metricSign]
    ring
  rw [linEinstein, hric, hscalar, hbg]
  fin_cases a <;> fin_cases b <;> simp [Matrix.single, minkowskiMatrix, metricSign] <;> ring

/-- The stress-energy tensor `T_00 = ρ c²` of matter at rest with the mass density `ρ`, to first
order in the density. -/
noncomputable def restingDust (ρ : (Fin 3 → ℝ) → ℝ) (c : ℝ) (y : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.single 0 0 (ρ (Fin.tail y) * c ^ 2)

/-- **Einstein's equation at first order**: for the potential `εΦ` and the density `ερ`, the
derivative in `ε` of `G - κ T` vanishes at the point exactly when `ΔΦ = κ c⁴ ρ / 2` there. -/
theorem firstOrder_einsteinEquation_iff (hc : c ≠ 0) (hy : Fin.tail y ∈ W)
    (ρ : (Fin 3 → ℝ) → ℝ) (κ : ℝ) :
    (∀ a b, HasDerivAt (fun ε => (staticMetric W hW Φ hΦ c ε).einstein y a b
        - κ * restingDust (fun z => ε * ρ z) c y a b) 0 0)
      ↔ laplacian Φ (Fin.tail y) = κ * c ^ 4 * ρ (Fin.tail y) / 2 := by
  have h : ∀ a b, HasDerivAt (fun ε => (staticMetric W hW Φ hΦ c ε).einstein y a b
      - κ * restingDust (fun z => ε * ρ z) c y a b)
      (Matrix.single 0 0 (2 * laplacian Φ (Fin.tail y) / c ^ 2
        - κ * (ρ (Fin.tail y) * c ^ 2)) a b) 0 := by
    intro a b
    have hT : HasDerivAt (fun ε => κ * restingDust (fun z => ε * ρ z) c y a b)
        (κ * Matrix.single 0 0 (ρ (Fin.tail y) * c ^ 2) a b) 0 := by
      refine HasDerivAt.const_mul κ ?_
      simp only [restingDust, Matrix.single_apply]
      split
      · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ρ (Fin.tail y))).mul_const (c ^ 2)
      · exact hasDerivAt_const _ _
    refine ((hasDerivAt_einstein_staticMetric hy a b).2.fun_sub hT).congr_deriv ?_
    simp only [Matrix.single_apply]
    split <;> ring
  have hiff : 2 * laplacian Φ (Fin.tail y) / c ^ 2 - κ * (ρ (Fin.tail y) * c ^ 2) = 0
      ↔ laplacian Φ (Fin.tail y) = κ * c ^ 4 * ρ (Fin.tail y) / 2 := by
    rw [sub_eq_zero, div_eq_iff (pow_ne_zero 2 hc)]
    constructor
    · intro e
      linear_combination (1 / 2 : ℝ) * e
    · intro e
      linear_combination (2 : ℝ) * e
  rw [← hiff]
  constructor
  · intro h0
    simpa using (h 0 0).unique (h0 0 0)
  · intro e a b
    refine (h a b).congr_deriv ?_
    rw [e, Matrix.single_zero, Matrix.zero_apply]

/-- **Poisson's equation**: with `κ = 8 π G / c⁴`, Einstein's equation at first order is
`ΔΦ = 4 π G ρ`. -/
theorem firstOrder_einsteinEquation_iff_poisson (hc : c ≠ 0) (hy : Fin.tail y ∈ W)
    (ρ : (Fin 3 → ℝ) → ℝ) (G : ℝ) :
    (∀ a b, HasDerivAt (fun ε => (staticMetric W hW Φ hΦ c ε).einstein y a b
        - 8 * Real.pi * G / c ^ 4 * restingDust (fun z => ε * ρ z) c y a b) 0 0)
      ↔ laplacian Φ (Fin.tail y) = 4 * Real.pi * G * ρ (Fin.tail y) := by
  rw [firstOrder_einsteinEquation_iff hc hy]
  have h : 8 * Real.pi * G / c ^ 4 * c ^ 4 * ρ (Fin.tail y) / 2
      = 4 * Real.pi * G * ρ (Fin.tail y) := by
    field_simp
    ring
  rw [h]

/-- **The coupling is fixed**: if a potential solves Poisson's equation `ΔΦ = 4 π G ρ` and
Einstein's equation at first order, at a point with matter, then `κ = 8 π G / c⁴`. -/
theorem coupling_eq_of_poisson (hc : c ≠ 0) (hy : Fin.tail y ∈ W) {ρ : (Fin 3 → ℝ) → ℝ}
    {κ G : ℝ} (hρ : ρ (Fin.tail y) ≠ 0)
    (hP : laplacian Φ (Fin.tail y) = 4 * Real.pi * G * ρ (Fin.tail y))
    (hE : ∀ a b, HasDerivAt (fun ε => (staticMetric W hW Φ hΦ c ε).einstein y a b
      - κ * restingDust (fun z => ε * ρ z) c y a b) 0 0) :
    κ = 8 * Real.pi * G / c ^ 4 := by
  have h := (firstOrder_einsteinEquation_iff hc hy ρ κ).1 hE
  rw [hP] at h
  rw [eq_div_iff (pow_ne_zero 4 hc)]
  exact mul_right_cancel₀ hρ (by linear_combination -2 * h)

end PhysicsMath.Relativity.General
