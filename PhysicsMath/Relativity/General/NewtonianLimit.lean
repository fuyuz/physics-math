module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import PhysicsMath.Mathematics.PseudoRiemannian.Diagonal
public import PhysicsMath.Mathematics.PseudoRiemannian.Linearized
public import PhysicsMath.Mathematics.TimeSpaceSplit
public import PhysicsMath.Relativity.General.EinsteinEquation
public import PhysicsMath.Relativity.General.FreeFall
public import PhysicsMath.SpaceTime.Minkowski.Basic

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
- `IsGeodesic.deriv_deriv_eq_coordinateAcceleration`: the geodesic equation in terms of the
  coordinate time
- `coordinateAcceleration_staticMetric`, `hasDerivAt_coordinateAcceleration`: Newton's law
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

/-! ### The coordinate acceleration -/

/-- The acceleration `d²z^i/dt²` that the geodesic equation gives to a particle at the event `x`
with the coordinate velocity `v = dz/dt`, where `x⁰ = c t`: with `u = (c, v)`,
`d²z^i/dt² = -(Γ^i_{αβ} u^α u^β - Γ^0_{αβ} u^α u^β v^i / c)`. -/
noncomputable def coordinateAcceleration (g : ChartMetric 4) (c : ℝ) (x : Fin 4 → ℝ)
    (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => -(geodesicTerm g x (Fin.cons c v) i.succ
    - geodesicTerm g x (Fin.cons c v) 0 * v i / c)

private theorem geodesicTerm_smul (g : ChartMetric 4) (x v : Fin 4 → ℝ) (s : ℝ) :
    geodesicTerm g x (s • v) = s ^ 2 • geodesicTerm g x v := by
  simp only [geodesicTerm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, smul_smul,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring_nf

/-- **The geodesic equation in the coordinate time**: if a geodesic is the graph
`x^i(λ) = z^i(x⁰(λ)/c)` of a path `z(t)`, then `z''` is the coordinate acceleration, wherever
`x⁰` changes with `λ`. -/
theorem IsGeodesic.deriv_deriv_eq_coordinateAcceleration {g : ChartMetric 4} {x : ℝ → Fin 4 → ℝ}
    (hx : IsGeodesic g x) {c : ℝ} (hc : c ≠ 0) {z : ℝ → Fin 3 → ℝ} (hz : ContDiff ℝ 2 z)
    (hgraph : ∀ l (i : Fin 3), x l i.succ = z (x l 0 / c) i) (l : ℝ) (h0 : deriv x l 0 ≠ 0) :
    deriv (deriv z) (x l 0 / c)
      = coordinateAcceleration g c (x l) (deriv z (x l 0 / c)) := by
  funext i
  have hxd : ∀ s, HasDerivAt x (deriv x s) s := fun s =>
    (hx.contDiff.differentiable two_ne_zero s).hasDerivAt
  have hτ : ∀ s, HasDerivAt (fun s => x s 0 / c) (deriv x s 0 / c) s := fun s =>
    (hasDerivAt_pi.1 (hxd s) 0).div_const c
  have hzd : ∀ t, HasDerivAt z (deriv z t) t := fun t =>
    (hz.differentiable two_ne_zero t).hasDerivAt
  have hzdd : ∀ t, HasDerivAt (deriv z) (deriv (deriv z) t) t := fun t =>
    (hz.differentiable_deriv_two t).hasDerivAt
  have hvel : ∀ s (j : Fin 3),
      deriv x s j.succ = deriv z (x s 0 / c) j * (deriv x s 0 / c) := fun s j => by
    have h1 := (hasDerivAt_pi.1 (hzd (x s 0 / c)) j).comp s (hτ s)
    have h2 := hasDerivAt_pi.1 (hxd s) j.succ
    have he : (fun s => x s j.succ) = (fun t => z t j) ∘ fun s => x s 0 / c :=
      funext fun s => hgraph s j
    rw [he] at h2
    exact h2.unique h1
  have hacc := hasDerivAt_pi.1 (hx.equation l)
  have h2 : HasDerivAt (fun s => deriv x s i.succ)
      (deriv (deriv z) (x l 0 / c) i * (deriv x l 0 / c) * (deriv x l 0 / c)
        + deriv z (x l 0 / c) i * (-geodesicTerm g (x l) (deriv x l) 0 / c)) l := by
    rw [show (fun s => deriv x s i.succ)
      = fun s => deriv z (x s 0 / c) i * (deriv x s 0 / c) from funext fun s => hvel s i]
    exact ((hasDerivAt_pi.1 (hzdd (x l 0 / c)) i).comp l (hτ l)).mul ((hacc 0).div_const c)
  have heq := (hacc i.succ).unique h2
  have hu : deriv x l = (deriv x l 0 / c) • (Fin.cons c (deriv z (x l 0 / c)) : Fin 4 → ℝ) := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [hc]
    · simp [hvel, mul_comm]
  set s := deriv x l 0 / c with hs
  have hs0 : s ≠ 0 := div_ne_zero h0 hc
  rw [hu, geodesicTerm_smul] at heq
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at heq
  simp only [coordinateAcceleration]
  apply mul_left_cancel₀ (pow_ne_zero 2 hs0)
  linear_combination -heq

/-! ### Weak fields -/

/-- The metric `g_ab = η_ab + 2 φ δ_ab`, on the part of `U` where it is invertible. -/
noncomputable def weakFieldMetric (U : Set (Fin 4 → ℝ)) (hU : IsOpen U) (φ : (Fin 4 → ℝ) → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ U) : ChartMetric 4 :=
  ChartMetric.ofDiagonal (U ∩ φ ⁻¹' {s | ∀ a, metricSign a + 2 * s ≠ 0})
    (hφ.continuousOn.isOpen_inter_preimage hU (by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun a =>
        isOpen_ne_fun (by fun_prop) continuous_const))
    (fun a y => metricSign a + 2 * φ y)
    (fun _ => contDiffOn_const.add (contDiffOn_const.mul (hφ.mono Set.inter_subset_left)))
    (fun _ hy a => hy.2 a)

/-- The numerator of the Christoffel symbols of a weak field, for the derivatives `d` of the
potential: `δ_ab d_c + δ_ac d_b - δ_cb d_a`. -/
def weakFieldNumerator (d : Fin 4 → ℝ) (a c b : Fin 4) : ℝ :=
  (if a = b then d c else 0) + (if a = c then d b else 0) - (if c = b then d a else 0)

theorem christoffel_weakFieldMetric {U : Set (Fin 4 → ℝ)} {hU : IsOpen U}
    {φ : (Fin 4 → ℝ) → ℝ} {hφ : ContDiffOn ℝ ∞ φ U} {y : Fin 4 → ℝ}
    (hy : y ∈ (weakFieldMetric U hU φ hφ).domain) (c a b : Fin 4) :
    (weakFieldMetric U hU φ hφ).christoffel y c a b
      = weakFieldNumerator (fun e => partialDeriv e φ y) a c b / (metricSign a + 2 * φ y) := by
  have hd : DifferentiableAt ℝ φ y :=
    differentiableAt_of_smooth (hφ.contDiffAt (hU.mem_nhds hy.1))
  have hp : ∀ e (a : Fin 4), partialDeriv e (fun z => metricSign a + 2 * φ z) y
      = 2 * partialDeriv e φ y := fun e a => by
    rw [partialDeriv_add (differentiableAt_const _) (hd.const_mul 2), partialDeriv_const,
      zero_add, partialDeriv_const_mul 2 hd]
  have h2 : metricSign a + 2 * φ y ≠ 0 := hy.2 a
  have hy' : y ∈ U ∩ φ ⁻¹' {s | ∀ a, metricSign a + 2 * s ≠ 0} := hy
  unfold weakFieldMetric
  rw [ChartMetric.christoffel_ofDiagonal hy']
  simp only [hp, weakFieldNumerator]
  split_ifs <;> field_simp <;> ring

/-! ### The static potential -/

variable {W : Set (Fin 3 → ℝ)} {hW : IsOpen W} {Φ : (Fin 3 → ℝ) → ℝ} {hΦ : ContDiffOn ℝ ∞ Φ W}
  {c ε : ℝ} {y : Fin 4 → ℝ}

theorem isOpen_preimage_tail (hW : IsOpen W) :
    IsOpen ((Fin.tail : (Fin 4 → ℝ) → Fin 3 → ℝ) ⁻¹' W) :=
  hW.preimage (continuous_pi fun i => continuous_apply i.succ)

/-- The static weak-field metric `diag(1 + 2εΦ/c², -(1 - 2εΦ/c²) δ_ij)` of the potential `εΦ`,
where `Φ` is smooth on the open set `W` of space. -/
noncomputable def staticMetric (W : Set (Fin 3 → ℝ)) (hW : IsOpen W) (Φ : (Fin 3 → ℝ) → ℝ)
    (hΦ : ContDiffOn ℝ ∞ Φ W) (c ε : ℝ) : ChartMetric 4 :=
  weakFieldMetric (Fin.tail ⁻¹' W) (isOpen_preimage_tail hW)
    (fun y => ε * (Φ (Fin.tail y) / c ^ 2))
    (contDiffOn_const.mul
      ((hΦ.comp contDiff_tail.contDiffOn fun _ h => h).div_const (c ^ 2)))

/-- The entries of the static metric are those in the header. -/
theorem staticMetric_apply (y : Fin 4 → ℝ) :
    (staticMetric W hW Φ hΦ c ε).toFun y = Matrix.diagonal fun a =>
      metricSign a + 2 * (ε * (Φ (Fin.tail y) / c ^ 2)) := rfl

private theorem partialDeriv_comp_tail {f : (Fin 3 → ℝ) → ℝ}
    (hf : DifferentiableAt ℝ f (Fin.tail y)) (e : Fin 4) :
    partialDeriv e (fun z => f (Fin.tail z)) y
      = Fin.cases (motive := fun _ => ℝ) 0 (fun i => partialDeriv i f (Fin.tail y)) e := by
  rw [partialDeriv_comp (φ := Fin.tail) hf ((contDiff_tail (n := ∞)).differentiable (by simp) y)]
  have h : ∀ i : Fin 3, partialDeriv e (fun z => Fin.tail z i) y
      = (Pi.single e 1 : Fin 4 → ℝ) i.succ := fun i => partialDeriv_coord e i.succ y
  simp only [h]
  refine Fin.cases ?_ (fun j => ?_) e
  · simp [Fin.succ_ne_zero]
  · simp [Pi.single_apply]

/-- The derivatives `∂_e (Φ/c²)` in spacetime: the potential does not depend on time. -/
private theorem partialDeriv_potential (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hy : Fin.tail y ∈ W) (e : Fin 4) :
    partialDeriv e (fun z => Φ (Fin.tail z) / c ^ 2) y
      = Fin.cases (motive := fun _ => ℝ) 0
          (fun i => partialDeriv i Φ (Fin.tail y) / c ^ 2) e := by
  have hd : DifferentiableAt ℝ Φ (Fin.tail y) :=
    differentiableAt_of_smooth (hΦ.contDiffAt (hW.mem_nhds hy))
  have h : (fun w => Φ w / c ^ 2) = fun w => (c ^ 2)⁻¹ * Φ w := by
    funext w; rw [div_eq_inv_mul]
  rw [partialDeriv_comp_tail (f := fun w => Φ w / c ^ 2)
    (by simpa only [div_eq_mul_inv] using hd.mul_const (c ^ 2)⁻¹)]
  refine Fin.cases rfl (fun i => ?_) e
  simp only [Fin.cases_succ]
  rw [h, partialDeriv_const_mul _ hd, div_eq_inv_mul]

private theorem partialDeriv_eps_potential (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hy : Fin.tail y ∈ W) (e : Fin 4) :
    partialDeriv e (fun z => ε * (Φ (Fin.tail z) / c ^ 2)) y
      = ε * partialDeriv e (fun z => Φ (Fin.tail z) / c ^ 2) y := by
  have h : DifferentiableAt ℝ (fun z => Φ (Fin.tail z)) y :=
    (differentiableAt_of_smooth (hΦ.contDiffAt (hW.mem_nhds hy))).comp y
      ((contDiff_tail (n := ∞)).differentiable (by simp) y)
  exact partialDeriv_const_mul _
    (by simpa only [div_eq_mul_inv] using h.mul_const (c ^ 2)⁻¹)

/-! ### Newton's law of motion -/

/-- The coordinate acceleration in the static metric with the potential `Φ`:
`-∇Φ (1 + |v|²/c²) / h + 2 (v·∇Φ) v/c² (1/h + 1/f)`, with `f = 1 + 2Φ/c²` and `h = 1 - 2Φ/c²`. -/
noncomputable def weakFieldAcceleration (Φ : (Fin 3 → ℝ) → ℝ) (c : ℝ) (z v : Fin 3 → ℝ) :
    Fin 3 → ℝ := fun i =>
  -(partialDeriv i Φ z * (1 + (∑ j, v j ^ 2) / c ^ 2)) / (1 - 2 * Φ z / c ^ 2)
    + 2 * (∑ j, v j * partialDeriv j Φ z) * v i / c ^ 2
      * (1 / (1 - 2 * Φ z / c ^ 2) + 1 / (1 + 2 * Φ z / c ^ 2))

/-- The exact acceleration of a freely falling particle in the static metric. -/
theorem coordinateAcceleration_staticMetric (hc : c ≠ 0)
    (hy : y ∈ (staticMetric W hW Φ hΦ c ε).domain) (v : Fin 3 → ℝ) :
    coordinateAcceleration (staticMetric W hW Φ hΦ c ε) c y v
      = weakFieldAcceleration (fun z => ε * Φ z) c (Fin.tail y) v := by
  have hyW : Fin.tail y ∈ W := hy.1
  have hd : DifferentiableAt ℝ Φ (Fin.tail y) :=
    differentiableAt_of_smooth (hΦ.contDiffAt (hW.mem_nhds hyW))
  have hf : (1 : ℝ) + 2 * (ε * (Φ (Fin.tail y) / c ^ 2)) ≠ 0 := by
    simpa [metricSign] using hy.2 0
  have hh : (-1 : ℝ) + 2 * (ε * (Φ (Fin.tail y) / c ^ 2)) ≠ 0 := by
    simpa [metricSign] using hy.2 1
  have hf' : (1 : ℝ) + 2 * (ε * Φ (Fin.tail y)) / c ^ 2 ≠ 0 := by
    convert hf using 1; ring
  have hh' : (1 : ℝ) - 2 * (ε * Φ (Fin.tail y)) / c ^ 2 ≠ 0 := by
    intro h
    apply hh
    linear_combination -h
  have hf'' : c ^ 2 + 2 * (ε * Φ (Fin.tail y)) ≠ 0 := by
    intro h
    apply hf'
    field_simp
    linear_combination h
  have hh'' : c ^ 2 - 2 * (ε * Φ (Fin.tail y)) ≠ 0 := by
    intro h
    apply hh'
    field_simp
    linear_combination h
  have hG : ∀ (a : Fin 4) (u : Fin 4 → ℝ), geodesicTerm (staticMetric W hW Φ hΦ c ε) y u a
      = (∑ b, ∑ d, u b * (weakFieldNumerator
          (fun e => ε * Fin.cases (motive := fun _ => ℝ) 0
            (fun i => partialDeriv i Φ (Fin.tail y) / c ^ 2) e) a b d * u d))
        / (metricSign a + 2 * (ε * (Φ (Fin.tail y) / c ^ 2))) := fun a u => by
    simp only [geodesicTerm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    unfold staticMetric at hy ⊢
    rw [christoffel_weakFieldMetric hy]
    have he : (fun e => partialDeriv e (fun z => ε * (Φ (Fin.tail z) / c ^ 2)) y)
        = fun e => ε * Fin.cases (motive := fun _ => ℝ) 0
          (fun i => partialDeriv i Φ (Fin.tail y) / c ^ 2) e := funext fun e => by
      rw [partialDeriv_eps_potential hW hΦ hyW, partialDeriv_potential hW hΦ hyW]
    rw [he]
    ring
  funext i
  have hdε : ∀ j, partialDeriv j (fun z => ε * Φ z) (Fin.tail y)
      = ε * partialDeriv j Φ (Fin.tail y) := fun j => partialDeriv_const_mul _ hd
  simp only [coordinateAcceleration, weakFieldAcceleration, hG, hdε]
  have h1 : metricSign i.succ = -1 := by fin_cases i <;> rfl
  have h0 : metricSign 0 = 1 := rfl
  have e1 : (-1 : ℝ) + 2 * (ε * (Φ (Fin.tail y) / c ^ 2))
      = -((c ^ 2 - 2 * (ε * Φ (Fin.tail y))) / c ^ 2) := by
    field_simp
    ring
  have e0 : (1 : ℝ) + 2 * (ε * (Φ (Fin.tail y) / c ^ 2))
      = (c ^ 2 + 2 * (ε * Φ (Fin.tail y))) / c ^ 2 := by
    field_simp
  rw [h1, h0, e1, e0]
  have u0 : (Fin.cons c v : Fin 4 → ℝ) 0 = c := rfl
  have u1 : (Fin.cons c v : Fin 4 → ℝ) 1 = v 0 := rfl
  have u2 : (Fin.cons c v : Fin 4 → ℝ) 2 = v 1 := rfl
  have u3 : (Fin.cons c v : Fin 4 → ℝ) 3 = v 2 := rfl
  set D : Fin 4 → ℝ := fun e => ε * Fin.cases (motive := fun _ => ℝ) 0
    (fun i => partialDeriv i Φ (Fin.tail y) / c ^ 2) e with hD
  have D0 : D 0 = 0 := mul_zero ε
  have D1 : D 1 = ε * (partialDeriv 0 Φ (Fin.tail y) / c ^ 2) := rfl
  have D2 : D 2 = ε * (partialDeriv 1 Φ (Fin.tail y) / c ^ 2) := rfl
  have D3 : D 3 = ε * (partialDeriv 2 Φ (Fin.tail y) / c ^ 2) := rfl
  have s0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
  have s1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl
  have s2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  clear_value D
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, s0, s1, s2, weakFieldNumerator,
      Fin.sum_univ_four, Fin.sum_univ_three, u0, u1, u2, u3, D0, D1, D2, D3]
    simp (config := { decide := true }) only [ite_true, ite_false]
    field_simp
    ring

/-- **Newton's law of motion** at first order: the acceleration vanishes for `Φ = 0`, and its
derivative in `ε` is `-∇Φ (1 + |v|²/c²) + 4 (v·∇Φ) v/c²`. -/
theorem hasDerivAt_coordinateAcceleration (hc : c ≠ 0) (hy : Fin.tail y ∈ W) (v : Fin 3 → ℝ)
    (i : Fin 3) :
    coordinateAcceleration (staticMetric W hW Φ hΦ c 0) c y v i = 0 ∧
      HasDerivAt (fun ε => coordinateAcceleration (staticMetric W hW Φ hΦ c ε) c y v i)
        (-(partialDeriv i Φ (Fin.tail y) * (1 + (∑ j, v j ^ 2) / c ^ 2))
          + 4 * (∑ j, v j * partialDeriv j Φ (Fin.tail y)) * v i / c ^ 2) 0 := by
  have hd : DifferentiableAt ℝ Φ (Fin.tail y) :=
    differentiableAt_of_smooth (hΦ.contDiffAt (hW.mem_nhds hy))
  have hmem : ∀ᶠ ε in 𝓝 (0 : ℝ), y ∈ (staticMetric W hW Φ hΦ c ε).domain := by
    have h : ∀ a : Fin 4, ∀ᶠ ε in 𝓝 (0 : ℝ),
        metricSign a + 2 * (ε * (Φ (Fin.tail y) / c ^ 2)) ≠ 0 := fun a => by
      refine ContinuousAt.eventually_ne (by fun_prop) ?_
      fin_cases a <;> norm_num [metricSign]
    filter_upwards [eventually_all.2 h] with ε hε
    exact ⟨hy, hε⟩
  have hdε : ∀ ε j, partialDeriv j (fun z => ε * Φ z) (Fin.tail y)
      = ε * partialDeriv j Φ (Fin.tail y) := fun ε j => partialDeriv_const_mul _ hd
  set P := partialDeriv i Φ (Fin.tail y) * (1 + (∑ j, v j ^ 2) / c ^ 2) with hP
  set Q := 2 * (∑ j, v j * partialDeriv j Φ (Fin.tail y)) * v i / c ^ 2 with hQ
  set k := 2 * Φ (Fin.tail y) / c ^ 2 with hk
  set F : ℝ → ℝ := fun ε => ε * (-P / (1 - ε * k) + Q * (1 / (1 - ε * k) + 1 / (1 + ε * k)))
    with hF
  have heq : (fun ε => coordinateAcceleration (staticMetric W hW Φ hΦ c ε) c y v i)
      =ᶠ[𝓝 0] F := by
    filter_upwards [hmem] with ε hε
    rw [coordinateAcceleration_staticMetric hc hε]
    have h1 : 2 * (ε * Φ (Fin.tail y)) / c ^ 2 = ε * k := by rw [hk]; ring
    have h2 : ∑ j, v j * (ε * partialDeriv j Φ (Fin.tail y))
        = ε * ∑ j, v j * partialDeriv j Φ (Fin.tail y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [weakFieldAcceleration, hdε, h1, h2, hF, hP, hQ]
    ring
  refine ⟨?_, ?_⟩
  · rw [heq.eq_of_nhds]
    simp [hF]
  · have hD : DifferentiableAt ℝ
        (fun ε => -P / (1 - ε * k) + Q * (1 / (1 - ε * k) + 1 / (1 + ε * k))) 0 := by
      fun_prop (disch := simp)
    have h := (hasDerivAt_id (0 : ℝ)).mul hD.hasDerivAt
    refine (h.congr_of_eventuallyEq heq).congr_deriv ?_
    simp only [id_eq, zero_mul, sub_zero, add_zero, div_one, one_mul]
    rw [hQ]
    ring

/-! ### Einstein's equation -/

/-- The Laplacian `ΔΦ = ∑_i ∂_i ∂_i Φ` in space. -/
noncomputable def spatialLaplacian (Φ : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) : ℝ :=
  ∑ i, partialDeriv i (partialDeriv i Φ) z

/-- The static potential as a perturbation `h_ab = (2 Φ/c²) δ_ab` of the Minkowski metric. -/
private noncomputable def staticPerturbation (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (c : ℝ) : FlatPerturbation 4 where
  background := Matrix.diagonal metricSign
  background_isSymm := Matrix.diagonal_transpose _
  background_det_ne_zero := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro a _
    fin_cases a <;> norm_num [metricSign]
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
    simp only [staticPerturbation, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq, smul_eq_mul]
    ring
  · simp [staticPerturbation, h]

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
    linRicci (Matrix.diagonal metricSign) (secondDeriv (staticPerturbation hW hΦ c).toFun y)
      = (spatialLaplacian Φ (Fin.tail y) / c ^ 2) • 1 := by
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
  have hlap : ∑ a, metricSign a * s a a = -(spatialLaplacian Φ (Fin.tail y) / c ^ 2) := by
    rw [Fin.sum_univ_succ, htime, mul_zero, zero_add, spatialLaplacian, Finset.sum_div,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : metricSign i.succ = -1 := by fin_cases i <;> rfl
    rw [hsecond, Fin.cases_succ, h1, neg_one_mul]
  have hinv : (Matrix.diagonal metricSign)⁻¹ = Matrix.diagonal metricSign := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    fin_cases a <;> norm_num [metricSign]
  have hsum : ∑ a, metricSign a = -2 := by
    simp [Fin.sum_univ_four, metricSign]
    norm_num
  have hsign : ∀ a b : Fin 4, s a b * (metricSign a + metricSign b + 2) = 0 := fun a b => by
    refine Fin.cases ?_ (fun i => ?_) a
    · rw [hzero, zero_mul]
    refine Fin.cases ?_ (fun j => ?_) b
    · rw [htime, zero_mul]
    have h1 : ∀ k : Fin 3, metricSign k.succ = -1 := fun k => by fin_cases k <;> rfl
    rw [h1, h1]
    ring
  ext b d
  have h : linRicci (Matrix.diagonal metricSign)
        (secondDeriv (staticPerturbation hW hΦ c).toFun y) b d
      = ∑ a, metricSign a * (s b a * (1 : Matrix (Fin 4) (Fin 4) ℝ) a d
          + s a d * (1 : Matrix (Fin 4) (Fin 4) ℝ) b a
          - s a a * (1 : Matrix (Fin 4) (Fin 4) ℝ) b d
          - s b d * (1 : Matrix (Fin 4) (Fin 4) ℝ) a a) := by
    simp only [linRicci, linRiemann, hinv, Matrix.of_apply, Matrix.diagonal_mul, linRiemannLower,
      hsec, Matrix.smul_apply, smul_eq_mul]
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
        (Matrix.single 0 0 (2 * spatialLaplacian Φ (Fin.tail y) / c ^ 2) a b) 0 := by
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
      = (spatialLaplacian Φ (Fin.tail y) / c ^ 2) • 1 := linRicci_staticPerturbation hW hΦ hy
  have hbg : p.background = Matrix.diagonal metricSign := by rw [hp]; rfl
  have hinv : p.background⁻¹ = Matrix.diagonal metricSign := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hbg, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    fin_cases a <;> norm_num [metricSign]
  have hscalar : linScalar p.background (secondDeriv p.toFun y)
      = -2 * (spatialLaplacian Φ (Fin.tail y) / c ^ 2) := by
    rw [linScalar, hric, hinv, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      Matrix.trace_diagonal]
    simp [Fin.sum_univ_four, metricSign]
    ring
  rw [linEinstein, hric, hscalar, hbg]
  fin_cases a <;> fin_cases b <;> simp [Matrix.single, metricSign] <;> ring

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
      ↔ spatialLaplacian Φ (Fin.tail y) = κ * c ^ 4 * ρ (Fin.tail y) / 2 := by
  have h : ∀ a b, HasDerivAt (fun ε => (staticMetric W hW Φ hΦ c ε).einstein y a b
      - κ * restingDust (fun z => ε * ρ z) c y a b)
      (Matrix.single 0 0 (2 * spatialLaplacian Φ (Fin.tail y) / c ^ 2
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
  have hiff : 2 * spatialLaplacian Φ (Fin.tail y) / c ^ 2 - κ * (ρ (Fin.tail y) * c ^ 2) = 0
      ↔ spatialLaplacian Φ (Fin.tail y) = κ * c ^ 4 * ρ (Fin.tail y) / 2 := by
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
      ↔ spatialLaplacian Φ (Fin.tail y) = 4 * Real.pi * G * ρ (Fin.tail y) := by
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
    (hP : spatialLaplacian Φ (Fin.tail y) = 4 * Real.pi * G * ρ (Fin.tail y))
    (hE : ∀ a b, HasDerivAt (fun ε => (staticMetric W hW Φ hΦ c ε).einstein y a b
      - κ * restingDust (fun z => ε * ρ z) c y a b) 0 0) :
    κ = 8 * Real.pi * G / c ^ 4 := by
  have h := (firstOrder_einsteinEquation_iff hc hy ρ κ).1 hE
  rw [hP] at h
  rw [eq_div_iff (pow_ne_zero 4 hc)]
  exact mul_right_cancel₀ hρ (by linear_combination -2 * h)

end PhysicsMath.Relativity.General
