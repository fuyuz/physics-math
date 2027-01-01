module

public import PhysicsMath.ContinuumMechanics.Foundations.Equations
public import PhysicsMath.Mathematics.PseudoRiemannian.Coordinates
public import PhysicsMath.Relativity.Cosmology.Examples.Flat

/-!
# Newtonian cosmology

A uniform medium without pressure that expands about the origin: `ρ = ρ₀/a³`, `v = (a'/a) x`, with
its gravitational potential `Φ = (2πG/3) ρ |x|²`. These fields solve the continuity equation and
Poisson's equation, and they solve Euler's equation in the field `-∇Φ` exactly if
`a'' = -(4πG/3) ρ a` (Milne and McCrea). This is the acceleration equation of the relativistic dust
universe.

The equations are those of `ContinuumMechanics/Foundations/Equations.lean` at the events whose time
lies in the set `s` for which `a` is defined; the structures `SolvesContinuity` and
`SolvesMomentum` themselves ask for fields at all times, which an expanding universe of dust does
not have. Here `t` is the Newtonian time, not `x⁰`.

## Physical assumptions
- Conservation of mass and balance of momentum of a continuum (`ContinuumMechanics`), in their
  differential form.
- Newton's law of gravity in the form of Poisson's equation `ΔΦ = 4π G ρ`.

## Inputs
The form of the fields. That the potential grows like `|x|²` is a boundary condition at infinity,
which Poisson's equation does not fix.

## Main definitions
- `cosmicDensity`, `hubbleFlow`, `cosmicPotential`

## Main results
- `cosmic_continuity`, `cosmic_poisson`
- `cosmic_euler_iff`: Euler's equation ↔ `a'' = -(4πG/3) ρ a`
- `newtonian_acceleration_of_friedmann`: the relativistic dust universe obeys the same equation

## References
- W. H. McCrea, E. A. Milne, *Newtonian universes and the curvature of space*, Q. J. Math. os-5,
  73 (1934)
-/

@[expose] public section

open Set Real Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.ContinuumMechanics PhysicsMath.Relativity.Cosmology
open scoped Topology

namespace PhysicsMath.Astrophysics.StructureFormation

/-- The uniform density `ρ₀/a(t)³` of the expanding medium. -/
noncomputable def cosmicDensity (ρ₀ : ℝ) (a : ℝ → ℝ) : ScalarField := fun x => ρ₀ / a (x 0) ^ 3

/-- The **Hubble flow** `v = (a'/a) x`: every particle moves away from the origin with a speed in
proportion to its distance. -/
noncomputable def hubbleFlow (a a' : ℝ → ℝ) : VectorField :=
  fun x i => a' (x 0) / a (x 0) * x i.succ

/-- The gravitational potential `(2πG/3) ρ |x|²` of the uniform medium. -/
noncomputable def cosmicPotential (G ρ₀ : ℝ) (a : ℝ → ℝ) : ScalarField :=
  fun x => 2 * π * G / 3 * cosmicDensity ρ₀ a x * ∑ i : Fin 3, x i.succ ^ 2

variable {G ρ₀ : ℝ} {a a' a'' : ℝ → ℝ} {s : Set ℝ} {x : Event}

private theorem hasDerivAt_density (ρ₀ : ℝ) {t : ℝ} (ha : HasDerivAt a (a' t) t) (h0 : a t ≠ 0) :
    HasDerivAt (fun t => ρ₀ / a t ^ 3) (-3 * (ρ₀ / a t ^ 3) * (a' t / a t)) t := by
  refine ((hasDerivAt_const t ρ₀).fun_div (ha.fun_pow 3) (pow_ne_zero 3 h0)).congr_deriv ?_
  push_cast
  field_simp
  ring

private theorem partialDeriv_hubbleFlow (ha : HasDerivAt a (a' (x 0)) (x 0))
    (ha' : HasDerivAt a' (a'' (x 0)) (x 0)) (h0 : a (x 0) ≠ 0) (i : Fin 3) (c : Fin 4) :
    partialDeriv c (fun y => hubbleFlow a a' y i) x
      = (if c = 0 then a'' (x 0) / a (x 0) - (a' (x 0) / a (x 0)) ^ 2 else 0) * x i.succ
        + a' (x 0) / a (x 0) * (if c = i.succ then 1 else 0) := by
  have hH : HasDerivAt (fun t => a' t / a t) (a'' (x 0) / a (x 0) - (a' (x 0) / a (x 0)) ^ 2)
      (x 0) := by
    refine (ha'.fun_div ha h0).congr_deriv ?_
    field_simp
  exact partialDeriv_coord_mul (F := fun t => a' t / a t) (G := fun r => r) (i := 0)
    (j := i.succ) hH (hasDerivAt_id' _) c

/-- **The continuity equation** holds at every event where `a` is twice differentiable and not
zero. -/
theorem cosmic_continuity (ha : HasDerivAt a (a' (x 0)) (x 0))
    (ha' : HasDerivAt a' (a'' (x 0)) (x 0)) (h0 : a (x 0) ≠ 0) :
    partialDeriv 0 (cosmicDensity ρ₀ a) x
      + spatialDiv (fun y j => cosmicDensity ρ₀ a y * hubbleFlow a a' y j) x = 0 := by
  have hρ := hasDerivAt_density (a' := a') ρ₀ ha h0
  have h1 : partialDeriv 0 (cosmicDensity ρ₀ a) x
      = -3 * (ρ₀ / a (x 0) ^ 3) * (a' (x 0) / a (x 0)) :=
    (partialDeriv_coord (F := fun t => ρ₀ / a t ^ 3) (k := 0) hρ 0).trans (ite_eq_left rfl)
  have h2 : ∀ j : Fin 3,
      partialDeriv j.succ (fun y => cosmicDensity ρ₀ a y * hubbleFlow a a' y j) x
        = ρ₀ / a (x 0) ^ 3 * (a' (x 0) / a (x 0)) := fun j => by
    have e : (fun y => cosmicDensity ρ₀ a y * hubbleFlow a a' y j)
        = fun y => (fun t => ρ₀ / a t ^ 3 * (a' t / a t)) (y 0) * y j.succ := by
      funext y
      simp only [cosmicDensity, hubbleFlow]
      ring
    have hF := hρ.fun_mul (ha'.fun_div ha h0)
    rw [e, partialDeriv_coord_mul (F := fun t => ρ₀ / a t ^ 3 * (a' t / a t)) (G := fun r => r)
      (i := 0) (j := j.succ) hF (hasDerivAt_id' _), ite_eq_right (Fin.succ_ne_zero j),
      ite_eq_left rfl]
    ring
  rw [h1, spatialDiv]
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `∂_i Φ = (4πG/3) ρ x_i`. -/
theorem partialDeriv_cosmicPotential (ha : HasDerivAt a (a' (x 0)) (x 0)) (h0 : a (x 0) ≠ 0)
    (i : Fin 3) :
    partialDeriv i.succ (cosmicPotential G ρ₀ a) x
      = 4 * π * G / 3 * cosmicDensity ρ₀ a x * x i.succ := by
  have hc := (hasDerivAt_density (a' := a') ρ₀ ha h0).const_mul (2 * π * G / 3)
  have hsq : ∀ k : Fin 3, HasDerivAt (fun r : ℝ => r ^ 2) (2 * x k.succ) (x k.succ) := fun k => by
    refine (hasDerivAt_pow 2 (x k.succ)).congr_deriv ?_
    push_cast
    ring
  have e : cosmicPotential G ρ₀ a
      = fun y => ∑ k : Fin 3, (fun t => 2 * π * G / 3 * (ρ₀ / a t ^ 3)) (y 0)
          * (fun r => r ^ 2) (y k.succ) := by
    funext y
    rw [cosmicPotential, cosmicDensity, Finset.mul_sum]
  have hd : ∀ k : Fin 3, DifferentiableAt ℝ
      (fun y : Event => (fun t => 2 * π * G / 3 * (ρ₀ / a t ^ 3)) (y 0)
        * (fun r => r ^ 2) (y k.succ)) x := fun k =>
    (hc.differentiableAt.comp x (differentiableAt_apply 0 x)).fun_mul
      ((hsq k).differentiableAt.comp x (differentiableAt_apply k.succ x))
  rw [e, partialDeriv_sum fun k _ => hd k]
  have h : ∀ k : Fin 3, partialDeriv i.succ
      (fun y : Event => (fun t => 2 * π * G / 3 * (ρ₀ / a t ^ 3)) (y 0)
        * (fun r => r ^ 2) (y k.succ)) x
      = if i = k then 4 * π * G / 3 * cosmicDensity ρ₀ a x * x i.succ else 0 := fun k => by
    rw [partialDeriv_coord_mul (F := fun t => 2 * π * G / 3 * (ρ₀ / a t ^ 3))
      (G := fun r => r ^ 2) (i := 0) (j := k.succ) hc (hsq k), ite_eq_right (Fin.succ_ne_zero i)]
    simp only [zero_mul, zero_add, Fin.succ_inj, cosmicDensity]
    split_ifs with hik
    · rw [hik]
      ring
    · rw [mul_zero]
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Poisson's equation** `ΔΦ = 4π G ρ`. -/
theorem cosmic_poisson (hs : IsOpen s) (ha : ∀ t ∈ s, HasDerivAt a (a' t) t)
    (h0 : ∀ t ∈ s, a t ≠ 0) (hx : x 0 ∈ s) :
    spatialLaplacian (cosmicPotential G ρ₀ a) x = 4 * π * G * cosmicDensity ρ₀ a x := by
  have hn : {y : Event | y 0 ∈ s} ∈ 𝓝 x :=
    (hs.preimage (continuous_apply 0)).mem_nhds hx
  have h : ∀ i : Fin 3,
      partialDeriv i.succ (partialDeriv i.succ (cosmicPotential G ρ₀ a)) x
        = 4 * π * G / 3 * cosmicDensity ρ₀ a x := fun i => by
    have he : partialDeriv i.succ (cosmicPotential G ρ₀ a)
        =ᶠ[𝓝 x] fun y => (fun t => 4 * π * G / 3 * (ρ₀ / a t ^ 3)) (y 0) * y i.succ :=
      eventually_of_mem hn fun y hy =>
        partialDeriv_cosmicPotential (ha _ hy) (h0 _ hy) i
    have hc := (hasDerivAt_density (a' := a') ρ₀ (ha _ hx) (h0 _ hx)).const_mul (4 * π * G / 3)
    rw [partialDeriv, he.fderiv_eq, ← partialDeriv,
      partialDeriv_coord_mul (F := fun t => 4 * π * G / 3 * (ρ₀ / a t ^ 3)) (G := fun r => r)
        (i := 0) (j := i.succ) hc (hasDerivAt_id' _), ite_eq_right (Fin.succ_ne_zero i),
      ite_eq_left rfl, cosmicDensity]
    ring
  simp only [spatialLaplacian, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- `ρ (∂_t v_i + v_j ∂_j v_i) = ρ (a''/a) x_i`. -/
private theorem materialDeriv_hubbleFlow (ha : HasDerivAt a (a' (x 0)) (x 0))
    (ha' : HasDerivAt a' (a'' (x 0)) (x 0)) (h0 : a (x 0) ≠ 0) (i : Fin 3) :
    materialDeriv (hubbleFlow a a') (fun y => hubbleFlow a a' y i) x
      = a'' (x 0) / a (x 0) * x i.succ := by
  simp only [materialDeriv, partialDeriv_hubbleFlow (a'' := a'') ha ha' h0, ite_true,
    Fin.succ_ne_zero, ite_false, zero_mul, zero_add, (Fin.succ_ne_zero _).symm, mul_zero,
    add_zero, Fin.succ_inj, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [hubbleFlow]
  ring

/-- **Euler's equation is the acceleration equation**: the Hubble flow of a medium with
`ρ₀ ≠ 0` and without pressure satisfies `ρ (∂_t v + (v·∇) v) = -ρ ∇Φ` at all events if and only if
`a'' = -(4πG/3) ρ a`. -/
theorem cosmic_euler_iff (hρ : ρ₀ ≠ 0) (ha : ∀ t ∈ s, HasDerivAt a (a' t) t)
    (ha' : ∀ t ∈ s, HasDerivAt a' (a'' t) t) (h0 : ∀ t ∈ s, a t ≠ 0) :
    (∀ x : Event, x 0 ∈ s → ∀ i,
        cosmicDensity ρ₀ a x
            * materialDeriv (hubbleFlow a a') (fun y => hubbleFlow a a' y i) x
          = tensorDivergence (fun _ => 0) x i
            + cosmicDensity ρ₀ a x * -partialDeriv i.succ (cosmicPotential G ρ₀ a) x)
      ↔ ∀ t ∈ s, a'' t = -(4 * π * G / 3) * (ρ₀ / a t ^ 3) * a t := by
  have h0σ : ∀ (x : Event) i, tensorDivergence (fun _ => 0) x i = 0 := fun x i => by
    simp [tensorDivergence]
  have key : ∀ x : Event, x 0 ∈ s → ∀ i : Fin 3,
      (cosmicDensity ρ₀ a x
            * materialDeriv (hubbleFlow a a') (fun y => hubbleFlow a a' y i) x
          = tensorDivergence (fun _ => 0) x i
            + cosmicDensity ρ₀ a x * -partialDeriv i.succ (cosmicPotential G ρ₀ a) x
        ↔ a'' (x 0) / a (x 0) * x i.succ
          = -(4 * π * G / 3 * (ρ₀ / a (x 0) ^ 3)) * x i.succ) := fun x hx i => by
    have hne : cosmicDensity ρ₀ a x ≠ 0 := div_ne_zero hρ (pow_ne_zero 3 (h0 _ hx))
    rw [materialDeriv_hubbleFlow (ha _ hx) (ha' _ hx) (h0 _ hx),
      partialDeriv_cosmicPotential (ha _ hx) (h0 _ hx), h0σ, zero_add, mul_right_inj' hne]
    simp only [cosmicDensity, neg_mul]
  constructor
  · intro h t ht
    have h1 := (key (event t fun _ => 1) ht 0).1 (h _ ht 0)
    simp only [event_zero, event_succ, mul_one] at h1
    rw [(div_eq_iff (h0 t ht)).1 h1]
    ring
  · intro h x hx i
    refine (key x hx i).2 ?_
    rw [h _ hx]
    have := h0 _ hx
    field_simp

/-- **The relativistic dust universe obeys the Newtonian equation**: with `κ = 8πG/c⁴` and the mass
density `ρ = ε/c²` the scale factor as a function of the time `t = x⁰/c` satisfies
`a'' = -(4πG/3) ρ a`. -/
theorem newtonian_acceleration_of_friedmann {b : ScaleFactor} {c k t : ℝ} {ε : ℝ → ℝ}
    (hc : c ≠ 0)
    (hF : FriedmannEquations b k 0 (8 * π * G / c ^ 4) ε (fun _ => 0) (c * t))
    (ht : c * t ∈ b.times) :
    deriv (deriv fun t => b.toFun (c * t)) t
      = -(4 * π * G / 3) * (ε (c * t) / c ^ 2) * b.toFun (c * t) := by
  have hd : (deriv fun t => b.toFun (c * t)) = fun t => c * deriv b.toFun (c * t) :=
    funext fun t => by simpa using deriv_comp_mul_left c b.toFun t
  have h2 := hF.acceleration
  rw [mul_zero, add_zero, zero_div, add_zero, div_eq_iff (b.ne_zero ht)] at h2
  rw [hd, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, h2]
  field_simp
  ring

/-- The Einstein–de Sitter universe `a = t^(2/3)` with `ρ₀ = 1/(6πG)` is an example. -/
theorem einsteinDeSitter_acceleration (hG : G ≠ 0) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (powerScaleFactor (2 / 3)).toFun) t
      = -(4 * π * G / 3) * (1 / (6 * π * G) / (powerScaleFactor (2 / 3)).toFun t ^ 3)
        * (powerScaleFactor (2 / 3)).toFun t := by
  have h3 : (powerScaleFactor (2 / 3)).toFun t ^ 3 = t ^ 2 := by
    change (t ^ (2 / 3 : ℝ)) ^ 3 = t ^ 2
    rw [← rpow_natCast, ← rpow_mul ht.le,
      show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, rpow_natCast]
  rw [(powerScaleFactor_deriv _ ht).2, h3]
  have := pi_ne_zero
  have := ht.ne'
  field_simp
  ring

end PhysicsMath.Astrophysics.StructureFormation
