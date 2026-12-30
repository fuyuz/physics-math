module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.GaugeTheory.Instantons.Instanton
public import PhysicsMath.Mathematics.RadialLaplacianPointwise

/-!
# The ansatz of 't Hooft: many instantons

For a positive function `f` on `ℝ⁴` let `A_μ = -∑_a η_aμν ∂_ν log f · t_a`. Then
`*F = -s F` at every point where `Δf = 0`, with the sign `s` of the symbols `η`. So every positive
harmonic function gives a solution of the Yang-Mills equations; with
`f = 1 + ∑_i ρ_i²/|x - x_i|²` it consists of instantons of the sizes `ρ_i` at the places `x_i`, a
solution away from the points `x_i`, where the potential is singular (the singularities can be
removed by gauge transformations, which is not shown here).

## Physical assumptions
The Euclidean Yang-Mills equations are an input that describes the system.

## Main definitions
- `thooftPotential s f`
- `multiInstantonProfile ρ c = 1 + ∑_i ρ_i²/|x - c_i|²`

## Main results
- `dualStrength_thooftPotential`: `*F = -s F` where `Δf = 0`
- `sum_covAdj_fieldStrength_thooftPotential`: the Yang-Mills equations where `f` is harmonic
- `multiInstanton_solves`

## Not covered
The charge of these fields, and the removal of the singularities.

## References
- R. Jackiw, C. Nohl, C. Rebbi, *Conformal properties of pseudoparticle configurations*,
  Phys. Rev. D **15**, 1642 (1977)
-/

@[expose] public section

open Real Matrix Filter PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.GaugeTheory.YangMills
open scoped ContDiff Matrix.Norms.Operator Topology

namespace PhysicsMath.GaugeTheory.Instantons

variable {s : ℝ} {f : FourVector → ℝ} {x : FourVector}

/-- **The ansatz of 't Hooft** `A_μ = -∑_a η_aμν ∂_ν log f · t_a`. -/
noncomputable def thooftPotential (s : ℝ) (f : FourVector → ℝ) : Potential 2 :=
  su2Potential fun x a μ =>
    -∑ ν, thooftSymbol s a μ ν * partialDeriv ν (fun y => log (f y)) x

private theorem contDiffAt_component {m : ℕ∞ω} (hf : ContDiffAt ℝ (m + 1) f x) (h0 : f x ≠ 0)
    (s : ℝ) (a : Fin 3) (μ : Fin 4) :
    ContDiffAt ℝ m (fun y => -∑ ν, thooftSymbol s a μ ν * partialDeriv ν (fun z => log (f z)) y)
      x := by
  refine (ContDiffAt.sum fun ν _ => contDiffAt_const.mul ?_).neg
  exact (((hf.log h0).fderiv_right (m := m) le_rfl).clm_apply contDiffAt_const)

theorem contDiffAt_thooftPotential {m : ℕ∞ω} (hf : ContDiffAt ℝ (m + 1) f x) (h0 : f x ≠ 0)
    (s : ℝ) : ContDiffAt ℝ m (thooftPotential s f) x :=
  contDiffAt_su2Potential fun a μ => contDiffAt_component hf h0 s a μ

/-- The second derivatives of `log f`: `∂_μ∂_ν log f = ∂_μ∂_ν f / f - v_μ v_ν` with
`v = ∂f / f`. -/
private theorem partialDeriv_partialDeriv_log (hf : ContDiffAt ℝ 2 f x) (h0 : f x ≠ 0)
    (μ ν : Fin 4) :
    partialDeriv μ (partialDeriv ν fun y => log (f y)) x
      = partialDeriv μ (partialDeriv ν f) x / f x
        - (partialDeriv μ f x / f x) * (partialDeriv ν f x / f x) := by
  have hev : (partialDeriv ν fun y => log (f y))
      =ᶠ[𝓝 x] fun y => partialDeriv ν f y * (f y)⁻¹ := by
    filter_upwards [hf.eventually (by simp), hf.continuousAt.eventually_ne h0] with y hy hy0
    rw [partialDeriv, ((hy.differentiableAt two_ne_zero).hasFDerivAt.log hy0).fderiv,
      _root_.smul_apply, smul_eq_mul, mul_comm, partialDeriv]
  have hd : DifferentiableAt ℝ (partialDeriv ν f) x :=
    differentiableAt_partialDeriv_of_contDiffAt hf ν
  have hfd : DifferentiableAt ℝ f x := hf.differentiableAt two_ne_zero
  have hi : HasFDerivAt (fun y => (f y)⁻¹) ((-(f x ^ 2)⁻¹) • fderiv ℝ f x) x :=
    (hasDerivAt_inv h0).comp_hasFDerivAt x hfd.hasFDerivAt
  have h := (hd.hasFDerivAt.mul hi).fderiv
  rw [partialDeriv_congr_of_eventuallyEq hev, partialDeriv]
  refine (congrArg (fun T : FourVector →L[ℝ] ℝ => T (Pi.single μ 1)) h).trans ?_
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, partialDeriv]
  field_simp
  ring

/-- The field strength of the ansatz, with `v = ∂ log f` and `M = ∂∂ log f - v v`, where `f` is
harmonic, which is the condition `tr M / 2 + |v|² = 0`. -/
private theorem fieldStrength_thooftPotential (hs : s ^ 2 = 1) (hf : ContDiffAt ℝ 2 f x)
    (h0 : f x ≠ 0) :
    let v : Fin 4 → ℝ := fun κ => partialDeriv κ (fun y => log (f y)) x
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun κ l =>
      partialDeriv κ (partialDeriv l fun y => log (f y)) x - v κ * v l
    M.trace / 2 + ∑ κ, v κ ^ 2 = 0 → ∀ μ ν, fieldStrength (thooftPotential s f) x μ ν
      = su2Combination fun a => (thooftSymbol s a * M + M * thooftSymbol s a) μ ν
        - M.trace / 2 * thooftSymbol s a μ ν := by
  intro v M htr μ ν
  have hL : ContDiffAt ℝ 2 (fun y => log (f y)) x := hf.log h0
  set H : Matrix (Fin 4) (Fin 4) ℝ :=
    fun κ l => partialDeriv κ (partialDeriv l fun y => log (f y)) x with hH
  have hHs : ∀ κ l, H κ l = H l κ := fun κ l => partialDeriv_comm_of_contDiffAt hL κ l
  have hM : M = fun κ l => H κ l - v κ * v l := rfl
  have hv : v = fun κ => partialDeriv κ (fun y => log (f y)) x := rfl
  have hd : ∀ a κ, DifferentiableAt ℝ (fun y =>
      -∑ l, thooftSymbol s a κ l * partialDeriv l (fun z => log (f z)) y) x := fun a κ =>
    (contDiffAt_component (m := 1) hf h0 s a κ).differentiableAt one_ne_zero
  have hLd : ∀ l, DifferentiableAt ℝ (partialDeriv l fun z => log (f z)) x := fun l =>
    differentiableAt_partialDeriv_of_contDiffAt hL l
  have hdα : ∀ a α β, partialDeriv α
      (fun y => -∑ l, thooftSymbol s a β l * partialDeriv l (fun z => log (f z)) y) x
      = -∑ l, thooftSymbol s a β l * H α l := by
    intro a α β
    rw [partialDeriv_neg, partialDeriv_sum fun l _ => (hLd l).const_mul _]
    congr 1
    exact Finset.sum_congr rfl fun l _ => partialDeriv_const_mul _ (hLd l)
  have hαv : ∀ κ, (fun b => -∑ l, thooftSymbol s b κ l * v l)
      = -fun b => (thooftSymbol s b *ᵥ v) κ := fun κ => rfl
  unfold thooftPotential
  rw [fieldStrength_su2Potential hd]
  congr 1
  funext a
  unfold su2Strength
  rw [hdα, hdα, hαv, hαv]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  rw [crossProduct_thooftSymbol_mulVec hs]
  have htr' : M.trace / 2 = -∑ κ, v κ ^ 2 := by linear_combination htr
  have h1 : (thooftSymbol s a * M) μ ν
      = (∑ l, thooftSymbol s a μ l * H ν l) - (thooftSymbol s a *ᵥ v) μ * v ν := by
    simp only [Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hM, hHs ν l]
    ring
  have h2 : (M * thooftSymbol s a) μ ν
      = -(∑ l, thooftSymbol s a ν l * H μ l) + v μ * (thooftSymbol s a *ᵥ v) ν := by
    simp only [Matrix.mul_apply, mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [thooftSymbol_antisymm s a l ν]
    simp only [hM]
    ring
  rw [Matrix.add_apply, h1, h2, htr']
  ring

/-- **The duality of the ansatz**: at a point where `f` is harmonic, `*F = -s F`. -/
theorem dualStrength_thooftPotential (hs : s ^ 2 = 1) (hf : ContDiffAt ℝ 2 f x) (h0 : f x ≠ 0)
    (hΔ : laplacian f x = 0) :
    dualStrength (thooftPotential s f) x
      = fun μ ν => (-s) • fieldStrength (thooftPotential s f) x μ ν := by
  have hL : ContDiffAt ℝ 2 (fun y => log (f y)) x := hf.log h0
  set v : Fin 4 → ℝ := fun κ => partialDeriv κ (fun y => log (f y)) x with hv
  set H : Matrix (Fin 4) (Fin 4) ℝ :=
    fun κ l => partialDeriv κ (partialDeriv l fun y => log (f y)) x with hH
  set M : Matrix (Fin 4) (Fin 4) ℝ := fun κ l => H κ l - v κ * v l with hM
  have hHs : ∀ κ l, H κ l = H l κ := fun κ l => partialDeriv_comm_of_contDiffAt hL κ l
  have hMs : M.IsSymm := Matrix.IsSymm.ext fun κ l => by
    simp only [hM, hHs l κ, mul_comm (v l)]
  -- the trace condition is `Δf = 0`
  have htr : M.trace / 2 + ∑ κ, v κ ^ 2 = 0 := by
    have hvf : ∀ κ, v κ = partialDeriv κ f x / f x := fun κ => by
      simp only [hv, partialDeriv,
        ((hf.differentiableAt two_ne_zero).hasFDerivAt.log h0).fderiv, _root_.smul_apply,
        smul_eq_mul]
      rw [inv_mul_eq_div]
    have hd : ∀ κ, M κ κ = partialDeriv κ (partialDeriv κ f) x / f x - 2 * v κ ^ 2 := fun κ => by
      simp only [hM, hH]
      rw [partialDeriv_partialDeriv_log hf h0, ← hvf]
      ring
    have h1 : M.trace = laplacian f x / f x - 2 * ∑ κ, v κ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, hd, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_div, laplacian]
    rw [h1, hΔ]
    ring
  -- the components of the field strength
  have hF := fieldStrength_thooftPotential hs hf h0 htr
  have hdual := fun a => dualTwoForm_thooftSymbol_anticommutator hs a hMs
  set G : Fin 4 → Fin 4 → Fin 3 → ℝ := fun μ ν a =>
    (thooftSymbol s a * M + M * thooftSymbol s a) μ ν - M.trace / 2 * thooftSymbol s a μ ν with hG
  have hG' : dualTwoForm G = fun μ ν => (-s) • G μ ν := by
    funext μ ν a
    have h1 := map_dualTwoForm (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a) G μ ν
    exact h1.trans (congrFun (congrFun (hdual a) μ) ν)
  have hF' : fieldStrength (thooftPotential s f) x = fun μ ν => su2Combination (G μ ν) :=
    funext fun μ => funext fun ν => hF μ ν
  funext μ ν
  unfold dualStrength
  rw [hF', ← map_dualTwoForm su2Combination G μ ν, hG', map_smul]

/-- **The Yang-Mills equations** hold at every point near which `f` is a harmonic function
without zeros. -/
theorem sum_covAdj_fieldStrength_thooftPotential (hs : s ^ 2 = 1) (hf : ContDiffAt ℝ 3 f x)
    (h0 : f x ≠ 0) (hΔ : ∀ᶠ y in 𝓝 x, laplacian f y = 0) (ν : Fin 4) :
    ∑ μ, covAdj (thooftPotential s f)
      (fun y => fieldStrength (thooftPotential s f) y μ ν) x μ = 0 := by
  refine sum_covAdj_fieldStrength_eq_zero_of_eventually (s := -s)
    (contDiffAt_thooftPotential (m := 2) hf h0 s) (neg_ne_zero.2 (by rintro rfl; norm_num at hs))
    ?_ ν
  filter_upwards [hf.eventually (by simp), hf.continuousAt.eventually_ne h0, hΔ] with y hy hy0 hyΔ
  exact dualStrength_thooftPotential hs (hy.of_le (by norm_num)) hy0 hyΔ

/-! ### Many instantons -/

variable {ι : Type*} [Fintype ι] {ρ : ι → ℝ} {c : ι → FourVector}

/-- The harmonic function `1 + ∑_i ρ_i²/|x - c_i|²` with poles at the points `c_i`. -/
noncomputable def multiInstantonProfile (ρ : ι → ℝ) (c : ι → FourVector) (x : FourVector) : ℝ :=
  1 + ∑ i, ρ i ^ 2 / radiusSq (x - c i)

theorem multiInstantonProfile_pos (ρ : ι → ℝ) (c : ι → FourVector) (x : FourVector) :
    0 < multiInstantonProfile ρ c x :=
  add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (radiusSq_nonneg _))

private theorem contDiffAt_pole {m : ℕ∞ω} {a : FourVector} (hx : x ≠ a) (r : ℝ) :
    ContDiffAt ℝ m (fun y => r / radiusSq (y - a)) x :=
  contDiffAt_const.div (contDiff_radiusSq.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))
    (radiusSq_pos (sub_ne_zero.2 hx)).ne'

theorem contDiffAt_multiInstantonProfile {m : ℕ∞ω} (hx : ∀ i, x ≠ c i) :
    ContDiffAt ℝ m (multiInstantonProfile ρ c) x :=
  contDiffAt_const.add (ContDiffAt.sum fun i _ => contDiffAt_pole (hx i) _)

private theorem partialDeriv_comp_sub (g : FourVector → ℝ) (a : FourVector) (i : Fin 4) :
    partialDeriv i (fun y => g (y - a)) = fun y => partialDeriv i g (y - a) := by
  funext y
  simp only [partialDeriv, fderiv_comp_sub]

/-- `1/|x|²` is harmonic in four dimensions, away from the origin. -/
private theorem laplacian_inv_radiusSq {y : FourVector} (hy : y ≠ 0) :
    laplacian (fun z : FourVector => (radiusSq z)⁻¹) y = 0 := by
  have h : (fun z : FourVector => (radiusSq z)⁻¹) = fun z => (radius z ^ 2)⁻¹ := by
    funext z
    rw [radius_sq]
  have hr := (radius_pos hy).ne'
  have h1 : ∀ r : ℝ, r ≠ 0 → HasDerivAt (fun r : ℝ => (r ^ 2)⁻¹) (-2 * (r ^ 3)⁻¹) r := by
    intro r hr
    refine ((hasDerivAt_pow 2 r).fun_inv (pow_ne_zero 2 hr)).congr_deriv ?_
    push_cast
    field_simp
  have h2 : HasDerivAt (fun r : ℝ => -2 * (r ^ 3)⁻¹) (6 * (radius y ^ 4)⁻¹) (radius y) := by
    refine (((hasDerivAt_pow 3 (radius y)).fun_inv (pow_ne_zero 3 hr)).const_mul
      (-2)).congr_deriv ?_
    push_cast
    field_simp
    ring
  rw [h, laplacian_comp_radius (u := fun r => (r ^ 2)⁻¹) (u' := fun r => -2 * (r ^ 3)⁻¹) hy
    ((isOpen_ne.eventually_mem hr).mono fun r hr => h1 r hr) h2]
  push_cast
  field_simp
  ring

/-- The profile is harmonic away from the points `c_i`. -/
theorem laplacian_multiInstantonProfile (hx : ∀ i, x ≠ c i) :
    laplacian (multiInstantonProfile ρ c) x = 0 := by
  have hpole : ∀ i (κ : Fin 4), ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℝ (fun z => ρ i ^ 2 / radiusSq (z - c i)) y := fun i _ =>
    (isOpen_ne.eventually_mem (hx i)).mono fun y hy =>
      (contDiffAt_pole (m := 1) hy _).differentiableAt one_ne_zero
  have h1 : ∀ κ, (partialDeriv κ (multiInstantonProfile ρ c))
      =ᶠ[𝓝 x] fun y => ∑ i, partialDeriv κ (fun z => ρ i ^ 2 / radiusSq (z - c i)) y := by
    intro κ
    filter_upwards [eventually_all.2 fun i => hpole i κ] with y hy
    unfold multiInstantonProfile
    rw [partialDeriv_add (differentiableAt_const _) (DifferentiableAt.fun_sum fun i _ => hy i),
      partialDeriv_const, zero_add, partialDeriv_sum fun i _ => hy i]
  have h2 : ∀ κ, partialDeriv κ (partialDeriv κ (multiInstantonProfile ρ c)) x
      = ∑ i, partialDeriv κ (partialDeriv κ fun z => ρ i ^ 2 / radiusSq (z - c i)) x := by
    intro κ
    rw [partialDeriv_congr_of_eventuallyEq (h1 κ), partialDeriv_sum fun i _ =>
      differentiableAt_partialDeriv_of_contDiffAt (contDiffAt_pole (hx i) _) κ]
  unfold laplacian
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hy : x - c i ≠ 0 := sub_ne_zero.2 (hx i)
  have h3 : (fun z => ρ i ^ 2 / radiusSq (z - c i))
      = fun z => (fun w : FourVector => ρ i ^ 2 * (radiusSq w)⁻¹) (z - c i) := by
    funext z
    rw [div_eq_mul_inv]
  have h4 : ∀ κ, partialDeriv κ (partialDeriv κ fun z => ρ i ^ 2 / radiusSq (z - c i)) x
      = ρ i ^ 2 * partialDeriv κ (partialDeriv κ fun w : FourVector => (radiusSq w)⁻¹)
          (x - c i) := by
    intro κ
    have hinv : ContDiffAt ℝ 2 (fun w : FourVector => (radiusSq w)⁻¹) (x - c i) :=
      contDiff_radiusSq.contDiffAt.inv (radiusSq_pos hy).ne'
    have h5 : (partialDeriv κ fun w : FourVector => ρ i ^ 2 * (radiusSq w)⁻¹)
        =ᶠ[𝓝 (x - c i)] fun w => ρ i ^ 2
          * partialDeriv κ (fun w : FourVector => (radiusSq w)⁻¹) w := by
      filter_upwards [hinv.eventually (by simp)] with w hw
      exact partialDeriv_const_mul _ (hw.differentiableAt two_ne_zero)
    rw [h3, partialDeriv_comp_sub (fun w : FourVector => ρ i ^ 2 * (radiusSq w)⁻¹) (c i) κ,
      partialDeriv_comp_sub (partialDeriv κ fun w : FourVector => ρ i ^ 2 * (radiusSq w)⁻¹) (c i) κ]
    beta_reduce
    rw [partialDeriv_congr_of_eventuallyEq h5,
      partialDeriv_const_mul _ (differentiableAt_partialDeriv_of_contDiffAt hinv κ)]
  simp only [h4, ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (laplacian_inv_radiusSq hy)

/-- **Many instantons**: away from the points `c_i` the ansatz with
`f = 1 + ∑_i ρ_i²/|x - c_i|²` satisfies `*F = -s F` and solves the Yang-Mills equations, for any
number of instantons of any sizes at any places. -/
theorem multiInstanton_solves (hs : s ^ 2 = 1) (hx : ∀ i, x ≠ c i) :
    (dualStrength (thooftPotential s (multiInstantonProfile ρ c)) x
        = fun μ ν => (-s) • fieldStrength (thooftPotential s (multiInstantonProfile ρ c)) x μ ν) ∧
      ∀ ν, ∑ μ, covAdj (thooftPotential s (multiInstantonProfile ρ c))
        (fun y => fieldStrength (thooftPotential s (multiInstantonProfile ρ c)) y μ ν) x μ = 0 := by
  have h0 := (multiInstantonProfile_pos ρ c x).ne'
  refine ⟨dualStrength_thooftPotential hs (contDiffAt_multiInstantonProfile hx) h0
    (laplacian_multiInstantonProfile hx), fun ν =>
    sum_covAdj_fieldStrength_thooftPotential hs (contDiffAt_multiInstantonProfile hx) h0 ?_ ν⟩
  have h : ∀ᶠ y in 𝓝 x, ∀ i, y ≠ c i := eventually_all.2 fun i => isOpen_ne.eventually_mem (hx i)
  exact h.mono fun y hy => laplacian_multiInstantonProfile hy

end PhysicsMath.GaugeTheory.Instantons
