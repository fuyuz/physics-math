module

public import PhysicsMath.ContinuumMechanics.Foundations.Basic
public import PhysicsMath.Mathematics.MaximumPrinciple
public import PhysicsMath.Mathematics.ProductRule

/-!
# The linear equations of sound

Small disturbances of a fluid at rest: the pressure `p` and the velocity `v` obey
`∂_t p + ρ₀c² ∇·v = 0` and `ρ₀ ∂_t v = -∇p`. `Linearization.lean` derives these equations from the
equation of continuity and Euler's equation; this file draws the consequences.

## Physical assumptions
- The linear equations of sound (`SolvesAcousticsOn`). They are the first order of the equations
  of an ideal fluid in the size of the disturbance, so they are an **approximation** for small
  disturbances.
- The density `ρ₀` of the fluid at rest and the speed `c` are constants of the fluid (inputs).

## Main definitions
- `SolvesAcousticsOn ρ₀ c s p v`: the equations on a set `s` of events
- `acousticEnergy`, `planeWavePressure`, `planeWaveVelocity`

## Main results
- `SolvesAcousticsOn.wave`: `∂_t² p = c² Δp`
- `SolvesAcousticsOn.partialDeriv_zero_spatialCurl`: the rotation of `v` does not change in time
- `SolvesAcousticsOn.energy_balance`: `∂_t e + ∇·(p v) = 0`
- `solvesAcousticsOn_of_potential`: a solution of the wave equation gives a solution with
  `p = -ρ₀ ∂_t φ`, `v = ∇φ`
- `solvesAcousticsOn_planeWave`, `acousticEnergy_planeWave`: in a plane wave the kinetic and the
  potential energy are equal and the intensity is `p²/(ρ₀c)`

## Not covered
Boundaries, viscosity and the conduction of heat (`Absorption/`), a fluid that flows or whose
state depends on the place.
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics Filter
open scoped Topology

namespace PhysicsMath.FluidDynamics.Sound

/-- **The linear equations of sound** on the set `s` of events, for the pressure `p` and the
velocity `v` of the disturbance of a fluid at rest with density `ρ₀` and speed of sound `c`. -/
structure SolvesAcousticsOn (ρ₀ c : ℝ) (s : Set Event) (p : ScalarField) (v : VectorField) :
    Prop where
  differentiable_pressure : ∀ x ∈ s, DifferentiableAt ℝ p x
  differentiable_velocity : ∀ x ∈ s, DifferentiableAt ℝ v x
  /-- Conservation of mass: `∂_t p + ρ₀c² ∇·v = 0`. -/
  mass : ∀ x ∈ s, partialDeriv 0 p x + ρ₀ * c ^ 2 * spatialDiv v x = 0
  /-- Newton's law: `ρ₀ ∂_t v = -∇p`. -/
  momentum : ∀ x ∈ s, ∀ i : Fin 3,
    ρ₀ * partialDeriv 0 (fun y => v y i) x = -partialDeriv i.succ p x

variable {ρ₀ c : ℝ} {s : Set Event} {p : ScalarField} {v : VectorField} {x : Event}

/-- **The wave equation** `∂_t² p = c² Δp` for the pressure. -/
theorem SolvesAcousticsOn.wave (h : SolvesAcousticsOn ρ₀ c s p v) (hs : IsOpen s)
    (hp : ContDiffOn ℝ 2 p s) (hv : ContDiffOn ℝ 2 v s) (hx : x ∈ s) :
    partialDeriv 0 (partialDeriv 0 p) x = c ^ 2 * spatialLaplacian p x := by
  have hpx : ContDiffAt ℝ 2 p x := hp.contDiffAt (hs.mem_nhds hx)
  have hvx : ∀ i, ContDiffAt ℝ 2 (fun y => v y i) x := fun i =>
    contDiffAt_pi.1 (hv.contDiffAt (hs.mem_nhds hx)) i
  have hd : ∀ (μ : Fin 4) (i : Fin 3), DifferentiableAt ℝ (partialDeriv μ fun y => v y i) x :=
    fun μ i => differentiableAt_partialDeriv_of_contDiffAt (hvx i) μ
  have hsum : DifferentiableAt ℝ (fun y => ∑ i : Fin 3, partialDeriv i.succ (fun z => v z i) y) x :=
    DifferentiableAt.fun_sum fun i _ => hd _ i
  have hmass : partialDeriv 0 p =ᶠ[𝓝 x]
      fun y => -(ρ₀ * c ^ 2) * ∑ i : Fin 3, partialDeriv i.succ (fun z => v z i) y := by
    filter_upwards [hs.mem_nhds hx] with y hy
    have := h.mass y hy
    rw [spatialDiv] at this
    linear_combination this
  have hmom : ∀ i : Fin 3, ρ₀ * partialDeriv i.succ (partialDeriv 0 fun z => v z i) x
      = -partialDeriv i.succ (partialDeriv i.succ p) x := by
    intro i
    have he : (fun y => ρ₀ * partialDeriv 0 (fun z => v z i) y)
        =ᶠ[𝓝 x] fun y => -partialDeriv i.succ p y := by
      filter_upwards [hs.mem_nhds hx] with y hy using h.momentum y hy i
    have h2 := partialDeriv_congr_of_eventuallyEq he i.succ
    rwa [partialDeriv_const_mul _ (hd 0 i), partialDeriv_neg] at h2
  have h0 := partialDeriv_congr_of_eventuallyEq hmass 0
  rw [h0, partialDeriv_const_mul _ hsum, partialDeriv_sum fun i _ => hd _ i, spatialLaplacian,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialDeriv_comm_of_contDiffAt (hvx i) 0 i.succ]
  linear_combination (-(c ^ 2)) * hmom i

/-- **The rotation of the velocity does not change in time**: sound has no vortices of its own. -/
theorem SolvesAcousticsOn.partialDeriv_zero_spatialCurl (h : SolvesAcousticsOn ρ₀ c s p v)
    (hρ : ρ₀ ≠ 0) (hs : IsOpen s) (hp : ContDiffOn ℝ 2 p s) (hv : ContDiffOn ℝ 2 v s)
    (hx : x ∈ s) (i : Fin 3) : partialDeriv 0 (fun y => spatialCurl v y i) x = 0 := by
  have hpx : ContDiffAt ℝ 2 p x := hp.contDiffAt (hs.mem_nhds hx)
  have hvx : ∀ i, ContDiffAt ℝ 2 (fun y => v y i) x := fun i =>
    contDiffAt_pi.1 (hv.contDiffAt (hs.mem_nhds hx)) i
  have hd : ∀ (μ : Fin 4) (i : Fin 3), DifferentiableAt ℝ (partialDeriv μ fun y => v y i) x :=
    fun μ i => differentiableAt_partialDeriv_of_contDiffAt (hvx i) μ
  -- `∂_t ∂_j v_k = -∂_j ∂_k p / ρ₀`
  have key : ∀ j k : Fin 3, partialDeriv 0 (partialDeriv j.succ fun y => v y k) x
      = -partialDeriv j.succ (partialDeriv k.succ p) x / ρ₀ := by
    intro j k
    rw [partialDeriv_comm_of_contDiffAt (hvx k)]
    have he : (partialDeriv 0 fun y => v y k)
        =ᶠ[𝓝 x] fun y => -partialDeriv k.succ p y / ρ₀ := by
      filter_upwards [hs.mem_nhds hx] with y hy
      rw [eq_div_iff hρ, mul_comm]
      exact h.momentum y hy k
    have h1 := partialDeriv_congr_of_eventuallyEq he j.succ
    rw [h1, partialDeriv_div_const (differentiableAt_partialDeriv_of_contDiffAt hpx _).fun_neg,
      partialDeriv_neg]
  have sym : ∀ j k : Fin 3, partialDeriv 0 (partialDeriv j.succ fun y => v y k) x
      = partialDeriv 0 (partialDeriv k.succ fun y => v y j) x := fun j k => by
    rw [key, key, partialDeriv_comm_of_contDiffAt hpx]
  have e1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  have e2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  have e3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  fin_cases i <;>
    simp only [spatialCurl, Fin.reduceFinMk, Matrix.cons_val, e1, e2, e3,
      partialDeriv_sub (hd _ _) (hd _ _)]
  · rw [sym 1 2, sub_self]
  · rw [sym 2 0, sub_self]
  · rw [sym 0 1, sub_self]

/-- The **energy of sound** per volume `ρ₀|v|²/2 + p²/(2ρ₀c²)`: kinetic and potential. -/
noncomputable def acousticEnergy (ρ₀ c : ℝ) (p : ScalarField) (v : VectorField) : ScalarField :=
  fun x => ρ₀ * (∑ i, v x i ^ 2) / 2 + p x ^ 2 / (2 * ρ₀ * c ^ 2)

/-- **The balance of energy** `∂_t e + ∇·(p v) = 0`: the flux of the energy of sound is `p v`. -/
theorem SolvesAcousticsOn.energy_balance (h : SolvesAcousticsOn ρ₀ c s p v) (hρ : ρ₀ ≠ 0)
    (hc : c ≠ 0) (hx : x ∈ s) :
    partialDeriv 0 (acousticEnergy ρ₀ c p v) x + spatialDiv (fun y i => p y * v y i) x = 0 := by
  have hp := h.differentiable_pressure x hx
  have hv : ∀ i, DifferentiableAt ℝ (fun y => v y i) x :=
    differentiableAt_pi.1 (h.differentiable_velocity x hx)
  have he : acousticEnergy ρ₀ c p v = fun y => ρ₀ / 2 * ∑ i, v y i * v y i
      + (2 * ρ₀ * c ^ 2)⁻¹ * (p y * p y) := by
    funext y
    simp only [acousticEnergy, sq]
    ring
  have hsum : DifferentiableAt ℝ (fun y => ∑ i, v y i * v y i) x :=
    DifferentiableAt.fun_sum fun i _ => (hv i).fun_mul (hv i)
  have h0 : partialDeriv 0 (acousticEnergy ρ₀ c p v) x
      = ρ₀ * ∑ i, v x i * partialDeriv 0 (fun y => v y i) x
        + p x * partialDeriv 0 p x / (ρ₀ * c ^ 2) := by
    rw [he, partialDeriv_add (hsum.const_mul _) ((hp.fun_mul hp).const_mul _),
      partialDeriv_const_mul _ hsum, partialDeriv_const_mul _ (hp.fun_mul hp),
      partialDeriv_sum (f := fun i y => v y i * v y i) fun i _ => (hv i).fun_mul (hv i),
      partialDeriv_mul hp hp]
    simp only [fun i => partialDeriv_mul (i := (0 : Fin 4)) (hv i) (hv i)]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · field_simp
      ring
  have h1 : spatialDiv (fun y i => p y * v y i) x
      = ∑ i : Fin 3, v x i * partialDeriv i.succ p x + p x * spatialDiv v x := by
    rw [spatialDiv, spatialDiv, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partialDeriv_mul hp (hv i)]
    ring
  have h2 : ρ₀ * ∑ i, v x i * partialDeriv 0 (fun y => v y i) x
      = -∑ i : Fin 3, v x i * partialDeriv i.succ p x := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by linear_combination v x i * h.momentum x hx i
  have h3 : p x * partialDeriv 0 p x / (ρ₀ * c ^ 2) = -(p x * spatialDiv v x) := by
    rw [div_eq_iff (mul_ne_zero hρ (pow_ne_zero 2 hc))]
    linear_combination p x * h.mass x hx
  rw [h0, h1, h2, h3]
  ring

/-- **A velocity potential**: if `∂_t² φ = c² Δφ` on the open set `s`, then `p = -ρ₀ ∂_t φ` and
`v = ∇φ` solve the equations of sound there. -/
theorem solvesAcousticsOn_of_potential (ρ₀ : ℝ) {c : ℝ} {s : Set Event} {φ : ScalarField}
    (hs : IsOpen s) (hφ : ContDiffOn ℝ 2 φ s)
    (hwave : ∀ x ∈ s, partialDeriv 0 (partialDeriv 0 φ) x = c ^ 2 * spatialLaplacian φ x) :
    SolvesAcousticsOn ρ₀ c s (fun x => -ρ₀ * partialDeriv 0 φ x)
      (fun x i => partialDeriv i.succ φ x) := by
  have hφx : ∀ x ∈ s, ContDiffAt ℝ 2 φ x := fun x hx => hφ.contDiffAt (hs.mem_nhds hx)
  have hd : ∀ x ∈ s, ∀ μ, DifferentiableAt ℝ (partialDeriv μ φ) x := fun x hx μ =>
    differentiableAt_partialDeriv_of_contDiffAt (hφx x hx) μ
  refine ⟨fun x hx => (hd x hx 0).const_mul _,
    fun x hx => differentiableAt_pi.2 fun i => hd x hx _, fun x hx => ?_, fun x hx i => ?_⟩
  · rw [partialDeriv_const_mul _ (hd x hx 0), hwave x hx]
    simp only [spatialDiv, spatialLaplacian]
    ring
  · rw [partialDeriv_const_mul _ (hd x hx 0), partialDeriv_comm_of_contDiffAt (hφx x hx) 0]
    ring

/-- The pressure `f(n·x - ct)` of a **plane wave** in the direction `n`. -/
def planeWavePressure (c : ℝ) (n : Fin 3 → ℝ) (f : ℝ → ℝ) : ScalarField :=
  fun x => f (∑ i, n i * x i.succ - c * x 0)

/-- The velocity `n p/(ρ₀c)` of a plane wave. -/
noncomputable def planeWaveVelocity (ρ₀ c : ℝ) (n : Fin 3 → ℝ) (f : ℝ → ℝ) : VectorField :=
  fun x i => n i * planeWavePressure c n f x / (ρ₀ * c)

/-- The derivatives of a multiple of a plane wave: `∂_t = -u ∂_n` along the direction `n`. -/
theorem partialDeriv_const_mul_planeWavePressure {n : Fin 3 → ℝ} {f : ℝ → ℝ}
    (hf : Differentiable ℝ f)
    (u A : ℝ) (x : Event) :
    DifferentiableAt ℝ (fun y => A * planeWavePressure u n f y) x ∧
      partialDeriv 0 (fun y => A * planeWavePressure u n f y) x
        = -u * (A * deriv f (∑ i, n i * x i.succ - u * x 0)) ∧
      ∀ i : Fin 3, partialDeriv i.succ (fun y => A * planeWavePressure u n f y) x
        = n i * (A * deriv f (∑ i, n i * x i.succ - u * x 0)) := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x
  have h1 : HasFDerivAt (fun y : Event => ∑ i : Fin 3, n i * y i.succ)
      (∑ i : Fin 3, n i • ContinuousLinearMap.proj (R := ℝ) i.succ) x :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply (𝕜 := ℝ) i.succ x).const_mul (n i)
  have h : HasFDerivAt (fun y => A * planeWavePressure u n f y) _ x :=
    ((hf _).hasDerivAt.comp_hasFDerivAt x (h1.sub (h0.const_mul u))).const_mul A
  refine ⟨h.differentiableAt, ?_, fun i => ?_⟩
  · rw [partialDeriv, h.fderiv]
    simp [Fin.succ_ne_zero]
    ring
  · rw [partialDeriv, h.fderiv]
    simp [Pi.single_apply, Fin.succ_inj, (Fin.succ_ne_zero i).symm]
    ring

/-- **Plane waves of any form** are solutions, for a unit vector `n`. -/
theorem solvesAcousticsOn_planeWave (hρ : ρ₀ ≠ 0) (hc : c ≠ 0) {n : Fin 3 → ℝ}
    (hn : ∑ i, n i ^ 2 = 1) {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    SolvesAcousticsOn ρ₀ c Set.univ (planeWavePressure c n f) (planeWaveVelocity ρ₀ c n f) := by
  set p := planeWavePressure c n f with hp
  have hder : ∀ x : Event, ∃ d, DifferentiableAt ℝ p x ∧ partialDeriv 0 p x = -c * d ∧
      ∀ i : Fin 3, partialDeriv i.succ p x = n i * d := by
    intro x
    have h := partialDeriv_const_mul_planeWavePressure (n := n) hf c 1 x
    simp only [one_mul] at h
    exact ⟨_, h⟩
  have hd : ∀ x, DifferentiableAt ℝ p x := fun x => (hder x).choose_spec.1
  have hv : ∀ i, (fun y => planeWaveVelocity ρ₀ c n f y i) = fun y => n i / (ρ₀ * c) * p y :=
    fun i => funext fun y => by
      simp only [planeWaveVelocity, hp]
      ring
  have hvd : ∀ i x, DifferentiableAt ℝ (fun y => planeWaveVelocity ρ₀ c n f y i) x :=
    fun i x => by
      rw [hv]
      exact (hd x).const_mul _
  refine ⟨fun x _ => hd x, fun x _ => differentiableAt_pi.2 fun i => hvd i x, fun x _ => ?_,
    fun x _ i => ?_⟩
  · obtain ⟨d, -, h0, h1⟩ := hder x
    have hdiv : spatialDiv (planeWaveVelocity ρ₀ c n f) x = d / (ρ₀ * c) := by
      have : ∀ i : Fin 3, partialDeriv i.succ (fun y => planeWaveVelocity ρ₀ c n f y i) x
          = n i ^ 2 * (d / (ρ₀ * c)) := fun i => by
        rw [hv, partialDeriv_const_mul _ (hd x), h1]
        ring
      simp only [spatialDiv, this, ← Finset.sum_mul, hn, one_mul]
    rw [hdiv, h0]
    field_simp
    ring
  · obtain ⟨d, -, h0, h1⟩ := hder x
    rw [hv, partialDeriv_const_mul _ (hd x), h0, h1]
    field_simp

/-- **In a plane wave** the kinetic and the potential energy are equal, `e = p²/(ρ₀c²)`, and the
flux of energy is `p v = c e n`: the intensity is `p²/(ρ₀c)`. -/
theorem acousticEnergy_planeWave (hρ : ρ₀ ≠ 0) (hc : c ≠ 0) {n : Fin 3 → ℝ}
    (hn : ∑ i, n i ^ 2 = 1) (f : ℝ → ℝ) (x : Event) :
    let p := planeWavePressure c n f
    let v := planeWaveVelocity ρ₀ c n f
    ρ₀ * (∑ i, v x i ^ 2) / 2 = p x ^ 2 / (2 * ρ₀ * c ^ 2) ∧
      acousticEnergy ρ₀ c p v x = p x ^ 2 / (ρ₀ * c ^ 2) ∧
      ∀ i, p x * v x i = c * acousticEnergy ρ₀ c p v x * n i := by
  intro p v
  have h1 : ∑ i, v x i ^ 2 = (p x / (ρ₀ * c)) ^ 2 := by
    have : ∀ i, v x i ^ 2 = n i ^ 2 * (p x / (ρ₀ * c)) ^ 2 := fun i => by
      simp only [v, p, planeWaveVelocity]
      ring
    simp only [this, ← Finset.sum_mul, hn, one_mul]
  have h2 : ρ₀ * (∑ i, v x i ^ 2) / 2 = p x ^ 2 / (2 * ρ₀ * c ^ 2) := by
    rw [h1]
    field_simp
  have h3 : acousticEnergy ρ₀ c p v x = p x ^ 2 / (ρ₀ * c ^ 2) := by
    rw [acousticEnergy, h2]
    field_simp
    ring
  refine ⟨h2, h3, fun i => ?_⟩
  have hv : v x i = n i * p x / (ρ₀ * c) := rfl
  rw [h3, hv]
  field_simp

end PhysicsMath.FluidDynamics.Sound
