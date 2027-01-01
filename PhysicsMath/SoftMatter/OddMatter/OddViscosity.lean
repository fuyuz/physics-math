module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import PhysicsMath.ContinuumMechanics.Foundations.IsotropicResponse
public import PhysicsMath.SoftMatter.OddMatter.OddWaves

/-!
# Odd viscosity in the plane

A fluid of spinning particles can have the viscous stress

`σ°_ij = -η (∂*_i v_j + ∂_i v*_j)`,  `v* = (v_y, -v_x)`

(the sign and the factor of `η` are conventions, Avron 1998). In terms of the velocity gradient it
is `oddStress 0 0 (-η) 0`: an odd modulus of the velocity instead of the displacement. The stress is
`σ_ij`, the `i`-th component of the force per length on a line with normal `e_j`.

## Physical assumptions
The constitutive law `planeFluidStress` with constant `μ` and `η` is an input that describes the
system (Banerjee et al. 2017), as are the constant density and the incompressibility.

## Main results
- `oddViscousStress_eq`: the formula with `v*`
- `oddViscousStress_power`, `isOddViscous_iff`: **it does no work**, and in the plane the isotropic
  symmetric stresses that never dissipate are exactly these
- `isotropic_dissipationless_eq_zero`: **in three dimensions an isotropic linear viscous stress has
  no such part**
- `divergence_oddViscousStress`: for an incompressible flow `∂_j σ°_ij = -η ∂_i ω`
- `solvesPlaneFlow_iff`: **`(v, p)` solves the equations with `η` iff `(v, p + η ω)` solves those of
  Navier and Stokes**
- `boundaryForce_eq`, `boundaryTorque_eq`: on a closed curve, such as the wall of a body, the total
  force is that of the fluid without `η` with the pressure `p + η ω`, and the total torque differs
  from it by `-2η` times the flux through the curve; the flux of a rigid motion vanishes
- `torque_growing_cylinder`: **a cylinder whose radius grows feels the torque `-2η dA/dt`**

## Not covered
Existence of solutions, boundary conditions other than those said, three-dimensional fluids with a
preferred axis (there odd viscosities exist), and compressible flows.

## References
- J. E. Avron, *Odd viscosity*, J. Stat. Phys. **92**, 543 (1998)
- D. Banerjee, A. Souslov, A. G. Abanov, V. Vitelli, *Odd viscosity in chiral active fluids*,
  Nat. Commun. **8**, 1573 (2017)
- S. Ganeshan, A. G. Abanov, *Odd viscosity in two-dimensional incompressible fluids*, Phys. Rev.
  Fluids **2**, 094101 (2017)
-/

@[expose] public section

open Real Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped Matrix

namespace PhysicsMath.SoftMatter.OddMatter

/-- The odd viscous stress of the velocity gradient `G` with the odd viscosity `η`. -/
def oddViscousStress (η : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  oddStress 0 0 (-η) 0 G

/-- The formula of Avron: `σ°_ij = -η (∂*_i v_j + ∂_i v*_j)` with `∂* = (∂_y, -∂_x)` and
`v* = (v_y, -v_x)`, where `G_ij = ∂_j v_i`. -/
theorem oddViscousStress_eq (η : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    oddViscousStress η G i j
      = -η * ((∑ k, !![(0 : ℝ), 1; -1, 0] i k * G j k)
        + ∑ k, !![(0 : ℝ), 1; -1, 0] j k * G k i) := by
  fin_cases i <;> fin_cases j <;>
    simp [oddViscousStress, oddStress, dilation, shearStraight, shearDiagonal,
      Fin.sum_univ_two] <;> ring

/-- **No dissipation**: the odd stress does no work. -/
theorem oddViscousStress_power (η : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) :
    ∑ i, ∑ j, oddViscousStress η G i j * G i j = 0 := by
  simp [oddViscousStress, oddStress, dilation, shearStraight, shearDiagonal, Fin.sum_univ_two]
  ring

/-- **All isotropic stresses of a plane fluid that never dissipate**: a linear, isotropic and
symmetric viscous stress whose power vanishes for every velocity gradient is an odd viscous
stress. -/
theorem isOddViscous_iff {C : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ} :
    (IsPlaneIsotropic C ∧ (∀ G, (C G).IsSymm) ∧ ∀ G, ∑ i, ∑ j, C G i j * G i j = 0)
      ↔ ∃ η : ℝ, ∀ G, C G = oddViscousStress η G := by
  constructor
  · rintro ⟨hC, hs, hp⟩
    obtain ⟨B, μ, K, A, D, E, h⟩ := isPlaneIsotropic_iff.1 hC
    have hA : A = 0 := by
      have h1 := (hs 1).apply 0 1
      rw [h] at h1
      simp [oddStress, rotationStress, dilation, localRotation, shearStraight,
        shearDiagonal] at h1
      linarith
    have hE : E = 0 := by
      have h1 := (hs !![0, -1; 1, 0]).apply 0 1
      rw [h] at h1
      simp [oddStress, rotationStress, dilation, localRotation, shearStraight,
        shearDiagonal] at h1
      linarith
    have hB : B = 0 := by
      have h1 := hp 1
      rw [h] at h1
      simp [oddStress, rotationStress, dilation, localRotation, shearStraight, shearDiagonal,
        Fin.sum_univ_two] at h1
      linarith
    have hμ : μ = 0 := by
      have h1 := hp !![1, 0; 0, -1]
      rw [h] at h1
      simp [oddStress, rotationStress, dilation, localRotation, shearStraight, shearDiagonal,
        Fin.sum_univ_two] at h1
      linarith
    have hD : D = 0 := by
      have h1 := hp !![1, -1; 1, 1]
      rw [h] at h1
      simp [oddStress, rotationStress, dilation, localRotation, shearStraight, shearDiagonal,
        Fin.sum_univ_two, hA, hE, hB, hμ] at h1
      linarith
    refine ⟨-K, fun G => ?_⟩
    rw [h, oddViscousStress, neg_neg, hA, hE, hB, hμ, hD]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oddStress, rotationStress]
  · rintro ⟨η, h⟩
    have h0 : ∀ G, rotationStress 0 0 G = 0 := by
      intro G
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rotationStress]
    refine ⟨isPlaneIsotropic_iff.2 ⟨0, 0, -η, 0, 0, 0, fun G => ?_⟩, fun G => ?_, fun G => ?_⟩
    · rw [h, h0, add_zero, oddViscousStress]
    · rw [h]
      exact (isSymm_oddStress_iff 0 0 (-η) 0).2 rfl G
    · rw [h]
      exact oddViscousStress_power η G

/-- **Three dimensions**: an isotropic linear viscous stress that never dissipates vanishes. There is
no odd viscosity without a preferred direction. -/
theorem isotropic_dissipationless_eq_zero
    {C : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ} :
    (IsIsotropicResponse C ∧ ∀ G, ∑ i, ∑ j, C G i j * G i j = 0) ↔ C = 0 := by
  constructor
  · rintro ⟨hC, hp⟩
    obtain ⟨lam, mu, kappa, h⟩ := isIsotropicResponse_iff.1 hC
    have h1 := hp (Matrix.single 0 1 1)
    have h2 := hp (Matrix.single 1 0 1 + Matrix.single 0 1 1)
    have h3 := hp (Matrix.single 0 0 1)
    rw [h] at h1 h2 h3
    simp [isotropicStress, Fin.sum_univ_three, Matrix.single_apply,
      Matrix.one_apply] at h1 h2 h3
    have hmu : mu = 0 := by linarith
    have hk : kappa = 0 := by linarith
    have hl : lam = 0 := by linarith
    refine LinearMap.ext fun G => ?_
    rw [h, hk, hmu, hl]
    simp [isotropicStress]
  · rintro rfl
    refine ⟨fun R _ _ G => by simp, fun G => by simp⟩

/-- Every isotropic linear response in three dimensions is symmetric, `C_ijkl = C_klij`: it has no
odd part. -/
theorem isotropic_response_symmetric
    {C : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ} (hC : IsIsotropicResponse C)
    (G H : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ i, ∑ j, C G i j * H i j = ∑ i, ∑ j, C H i j * G i j := by
  obtain ⟨lam, mu, kappa, h⟩ := isIsotropicResponse_iff.1 hC
  rw [h, h]
  simp only [isotropicStress, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace_fin_three,
    Fin.sum_univ_three]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero]
  ring

/-! ### Incompressible flows -/

/-- The divergence `∂_j v_j` of a velocity field in the plane. -/
noncomputable def planeDivergence (w : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  dilation (planeGradient w x)

/-- The vorticity `ω = ∂_x v_y - ∂_y v_x`. -/
noncomputable def planeVorticity (w : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  localRotation (planeGradient w x)

/-- The stress `-p 1 + μ (G + Gᵀ) + σ°` of a plane fluid with viscosity `μ` and odd viscosity `η`,
`G` the velocity gradient. -/
noncomputable def planeFluidStress (μ η : ℝ) (p : (Fin 2 → ℝ) → ℝ)
    (w : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -(p x) • 1 + μ • (planeGradient w x + (planeGradient w x)ᵀ)
    + oddViscousStress η (planeGradient w x)

/-- **An incompressible flow** of a plane fluid with constant density `ρ`: `ρ Dv/Dt = div σ`. -/
structure SolvesPlaneFlow (ρ μ η : ℝ) (v : PlaneDisplacement) (p : ℝ → (Fin 2 → ℝ) → ℝ) :
    Prop where
  contDiff_velocity : ∀ t, ContDiff ℝ 2 (v t)
  contDiff_pressure : ∀ t, ContDiff ℝ 1 (p t)
  differentiable_time : ∀ x i, Differentiable ℝ fun s => v s x i
  incompressible : ∀ t x, planeDivergence (v t) x = 0
  eq : ∀ t x i, ρ * (deriv (fun s => v s x i) t
      + ∑ j, v t x j * partialDeriv j (fun y => v t y i) x)
    = ∑ j, partialDeriv j (fun y => planeFluidStress μ η (p t) (v t) y i j) x

variable {w : (Fin 2 → ℝ) → Fin 2 → ℝ}

theorem contDiff_planeGradient (hw : ContDiff ℝ 2 w) (i j : Fin 2) :
    ContDiff ℝ 1 fun x => planeGradient w x i j :=
  contDiff_partialDeriv (n := 1) (contDiff_pi.1 hw i)

theorem contDiff_planeVorticity (hw : ContDiff ℝ 2 w) : ContDiff ℝ 1 (planeVorticity w) :=
  (contDiff_planeGradient hw 1 0).sub (contDiff_planeGradient hw 0 1)

/-- **The force of the odd stress is a gradient**: for a `C²` field with `div v = 0`,
`∂_j σ°_ij = -η ∂_i ω`. -/
theorem divergence_oddViscousStress (hw : ContDiff ℝ 2 w) (hd : ∀ x, planeDivergence w x = 0)
    (η : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    ∑ j, partialDeriv j (fun y => oddViscousStress η (planeGradient w y) i j) x
      = -η * partialDeriv i (planeVorticity w) x := by
  set d : Fin 2 → Fin 2 → (Fin 2 → ℝ) → ℝ := fun k l => partialDeriv l (fun y => w y k) with hdd
  have hg : ∀ k l y, DifferentiableAt ℝ (d k l) y := fun k l y =>
    (contDiff_planeGradient hw k l).differentiable one_ne_zero y
  -- the derivatives of the incompressibility condition
  have hdiv : ∀ m, partialDeriv m (d 0 0) x + partialDeriv m (d 1 1) x = 0 := by
    intro m
    have h0 : (fun y => d 0 0 y + d 1 1 y) = fun _ => (0 : ℝ) := funext hd
    rw [← partialDeriv_add (hg 0 0 x) (hg 1 1 x), h0, partialDeriv_const]
  have hcomm : ∀ k, partialDeriv 0 (d k 1) x = partialDeriv 1 (d k 0) x := fun k =>
    partialDeriv_comm (contDiff_pi.1 hw k) 0 1 x
  have hvort : partialDeriv i (planeVorticity w) x
      = partialDeriv i (d 1 0) x - partialDeriv i (d 0 1) x :=
    partialDeriv_sub (hg 1 0 x) (hg 0 1 x)
  have lin : ∀ (a b : ℝ) (k l m n j : Fin 2),
      partialDeriv j (fun y => a * d k l y + b * d m n y) x
        = a * partialDeriv j (d k l) x + b * partialDeriv j (d m n) x := by
    intro a b k l m n j
    rw [partialDeriv_add ((hg k l x).const_mul a) ((hg m n x).const_mul b),
      partialDeriv_const_mul _ (hg k l x), partialDeriv_const_mul _ (hg m n x)]
  have h00 : (fun y => oddViscousStress η (planeGradient w y) 0 0)
      = fun y => -η * d 0 1 y + -η * d 1 0 y := by
    funext y
    simp only [oddViscousStress, oddStress, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      dilation, shearStraight, shearDiagonal, planeGradient, hdd]
    ring
  have h01 : (fun y => oddViscousStress η (planeGradient w y) 0 1)
      = fun y => η * d 0 0 y + -η * d 1 1 y := by
    funext y
    simp only [oddViscousStress, oddStress, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      cons_val_one, dilation, shearStraight, shearDiagonal, planeGradient, hdd]
    ring
  have h10 : (fun y => oddViscousStress η (planeGradient w y) 1 0)
      = fun y => η * d 0 0 y + -η * d 1 1 y := by
    funext y
    simp only [oddViscousStress, oddStress, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      cons_val_one, dilation, shearStraight, shearDiagonal, planeGradient, hdd]
    ring
  have h11 : (fun y => oddViscousStress η (planeGradient w y) 1 1)
      = fun y => η * d 0 1 y + η * d 1 0 y := by
    funext y
    simp only [oddViscousStress, oddStress, of_apply, cons_val', cons_val_fin_one,
      cons_val_one, dilation, shearStraight, shearDiagonal, planeGradient, hdd]
    ring
  rw [Fin.sum_univ_two, hvort]
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [h00, h01, lin, lin]
    linear_combination (-2 * η) * hcomm 0 + (-η) * hdiv 1
  · simp only [Fin.mk_one]
    rw [h10, h11, lin, lin]
    linear_combination (-2 * η) * hcomm 1 + η * hdiv 0

/-- The odd viscosity only shifts the pressure: the forces per area agree. -/
theorem divergence_planeFluidStress {p : (Fin 2 → ℝ) → ℝ} (hp : ContDiff ℝ 1 p)
    (hw : ContDiff ℝ 2 w) (hd : ∀ x, planeDivergence w x = 0) (μ η : ℝ) (x : Fin 2 → ℝ)
    (i : Fin 2) :
    ∑ j, partialDeriv j (fun y => planeFluidStress μ η p w y i j) x
      = ∑ j, partialDeriv j
          (fun y => planeFluidStress μ 0 (fun z => p z + η * planeVorticity w z) w y i j) x := by
  have hG : ∀ k l, DifferentiableAt ℝ (fun y => planeGradient w y k l) x := fun k l =>
    (contDiff_planeGradient hw k l).differentiable one_ne_zero x
  have hpx : DifferentiableAt ℝ p x := hp.differentiable one_ne_zero x
  have hω : DifferentiableAt ℝ (planeVorticity w) x :=
    (contDiff_planeVorticity hw).differentiable one_ne_zero x
  have hodd : ∀ j, DifferentiableAt ℝ
      (fun y => oddViscousStress η (planeGradient w y) i j) x := by
    intro j
    have h00 := hG 0 0
    have h01 := hG 0 1
    have h10 := hG 1 0
    have h11 := hG 1 1
    fin_cases i <;> fin_cases j <;>
      simp only [oddViscousStress, oddStress, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
        cons_val_one, dilation, shearStraight, shearDiagonal, Fin.zero_eta, Fin.mk_one] <;>
      fun_prop
  set e : Fin 2 → ℝ := fun j => (1 : Matrix (Fin 2) (Fin 2) ℝ) i j with he
  have hvisc : ∀ j, DifferentiableAt ℝ
      (fun y => μ * (planeGradient w y i j + planeGradient w y j i)) x :=
    fun j => ((hG i j).add (hG j i)).const_mul μ
  have hL : ∀ j, partialDeriv j (fun y => planeFluidStress μ η p w y i j) x
      = -(e j) * partialDeriv j p x
        + partialDeriv j (fun y => μ * (planeGradient w y i j + planeGradient w y j i)) x
        + partialDeriv j (fun y => oddViscousStress η (planeGradient w y) i j) x := by
    intro j
    have hfun : (fun y => planeFluidStress μ η p w y i j)
        = fun y => (-(e j) * p y + μ * (planeGradient w y i j + planeGradient w y j i))
          + oddViscousStress η (planeGradient w y) i j := by
      funext y
      simp only [planeFluidStress, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        smul_eq_mul, he]
      ring
    rw [hfun, partialDeriv_add ((hpx.const_mul _).fun_add (hvisc j)) (hodd j),
      partialDeriv_add (hpx.const_mul _) (hvisc j), partialDeriv_const_mul _ hpx]
  have hR : ∀ j, partialDeriv j
        (fun y => planeFluidStress μ 0 (fun z => p z + η * planeVorticity w z) w y i j) x
      = -(e j) * (partialDeriv j p x + η * partialDeriv j (planeVorticity w) x)
        + partialDeriv j (fun y => μ * (planeGradient w y i j + planeGradient w y j i)) x := by
    intro j
    have hfun : (fun y => planeFluidStress μ 0 (fun z => p z + η * planeVorticity w z) w y i j)
        = fun y => -(e j) * (p y + η * planeVorticity w y)
          + μ * (planeGradient w y i j + planeGradient w y j i) := by
      funext y
      have h0 : oddViscousStress 0 (planeGradient w y) i j = 0 := by
        fin_cases i <;> fin_cases j <;> simp [oddViscousStress, oddStress]
      simp only [planeFluidStress, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        smul_eq_mul, h0, add_zero, he]
      ring
    have hq : DifferentiableAt ℝ (fun y => p y + η * planeVorticity w y) x :=
      hpx.add (hω.const_mul η)
    rw [hfun, partialDeriv_add (hq.const_mul _) (hvisc j), partialDeriv_const_mul _ hq,
      partialDeriv_add hpx (hω.const_mul η), partialDeriv_const_mul _ hω]
  have h := divergence_oddViscousStress hw hd η x i
  have hsum : ∑ j, e j * partialDeriv j (planeVorticity w) x
      = partialDeriv i (planeVorticity w) x := by
    simp [he, Matrix.one_apply]
  simp only [hL, hR, Finset.sum_add_distrib, h, ← hsum]
  simp only [Fin.sum_univ_two]
  ring

/-- **The odd viscosity cannot be seen in the velocity of an incompressible flow**: `(v, p)` solves
the equations with the odd viscosity `η` if and only if `(v, p + η ω)` solves those of Navier and
Stokes. -/
theorem solvesPlaneFlow_iff {ρ μ η : ℝ} {v : PlaneDisplacement} {p : ℝ → (Fin 2 → ℝ) → ℝ} :
    SolvesPlaneFlow ρ μ η v p
      ↔ SolvesPlaneFlow ρ μ 0 v (fun t x => p t x + η * planeVorticity (v t) x) := by
  have hp : ∀ t, ContDiff ℝ 2 (v t) → (ContDiff ℝ 1 (p t)
      ↔ ContDiff ℝ 1 fun x => p t x + η * planeVorticity (v t) x) := by
    intro t hv
    have hω : ContDiff ℝ 1 fun x => η * planeVorticity (v t) x :=
      contDiff_const.mul (contDiff_planeVorticity hv)
    refine ⟨fun h => h.add hω, fun h => ?_⟩
    have h2 := h.sub hω
    simpa only [add_sub_cancel_right] using h2
  constructor
  · intro h
    refine ⟨h.contDiff_velocity, fun t => (hp t (h.contDiff_velocity t)).1 (h.contDiff_pressure t),
      h.differentiable_time, h.incompressible, fun t x i => ?_⟩
    rw [h.eq t x i]
    exact divergence_planeFluidStress (h.contDiff_pressure t) (h.contDiff_velocity t)
      (h.incompressible t) μ η x i
  · intro h
    have hc : ∀ t, ContDiff ℝ 1 (p t) := fun t =>
      (hp t (h.contDiff_velocity t)).2 (h.contDiff_pressure t)
    refine ⟨h.contDiff_velocity, hc, h.differentiable_time, h.incompressible, fun t x i => ?_⟩
    rw [h.eq t x i]
    exact (divergence_planeFluidStress (hc t) (h.contDiff_velocity t)
      (h.incompressible t) μ η x i).symm

/-! ### Forces on walls -/

/-- The total force on the closed curve `γ` (counterclockwise, derivative `γ'`, period `T`) from the
stress `σ`: `∮ σ n ds` with `n ds = (dy, -dx)`, the outward normal. -/
noncomputable def boundaryForce (σ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (γ γ' : ℝ → Fin 2 → ℝ) (T : ℝ) (i : Fin 2) : ℝ :=
  ∫ s in (0)..T, (σ (γ s) *ᵥ ![γ' s 1, -γ' s 0]) i

/-- The total torque `∮ (x - c) × σ n ds` about the point `c`. -/
noncomputable def boundaryTorque (σ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ)
    (γ γ' : ℝ → Fin 2 → ℝ) (T : ℝ) : ℝ :=
  ∫ s in (0)..T, ((γ s 0 - c 0) * (σ (γ s) *ᵥ ![γ' s 1, -γ' s 0]) 1
    - (γ s 1 - c 1) * (σ (γ s) *ᵥ ![γ' s 1, -γ' s 0]) 0)

/-- The flux `∮ v · n ds` out of the closed curve. -/
noncomputable def boundaryFlux (w : (Fin 2 → ℝ) → Fin 2 → ℝ) (γ γ' : ℝ → Fin 2 → ℝ) (T : ℝ) :
    ℝ :=
  ∫ s in (0)..T, (w (γ s) 0 * γ' s 1 - w (γ s) 1 * γ' s 0)

/-- A closed `C¹` curve and a flow that is differentiable and incompressible at its points, with a
velocity gradient and a pressure that are continuous along it. -/
structure IsAdmissibleBoundary (w : (Fin 2 → ℝ) → Fin 2 → ℝ) (p : (Fin 2 → ℝ) → ℝ)
    (γ γ' : ℝ → Fin 2 → ℝ) (T : ℝ) : Prop where
  hasDerivAt : ∀ s, HasDerivAt γ (γ' s) s
  continuous_deriv : Continuous γ'
  closed : γ T = γ 0
  differentiableAt : ∀ s, DifferentiableAt ℝ w (γ s)
  incompressible : ∀ s, planeDivergence w (γ s) = 0
  continuous_gradient : Continuous fun s => planeGradient w (γ s)
  continuous_pressure : Continuous fun s => p (γ s)

variable {p : (Fin 2 → ℝ) → ℝ} {γ γ' : ℝ → Fin 2 → ℝ} {T : ℝ}

/-- The chain rule along the curve: `d v(γ(s)) = G γ' ds`. -/
theorem hasDerivAt_velocity_along (h : IsAdmissibleBoundary w p γ γ' T) (s : ℝ) (i : Fin 2) :
    HasDerivAt (fun r => w (γ r) i) ((planeGradient w (γ s) *ᵥ γ' s) i) s := by
  have hw : DifferentiableAt ℝ (fun y => w y i) (γ s) :=
    differentiableAt_pi.1 (h.differentiableAt s) i
  refine (hw.hasFDerivAt.comp_hasDerivAt s (h.hasDerivAt s)).congr_deriv ?_
  rw [fderiv_apply_eq_sum]
  simp [mulVec, dotProduct, planeGradient, mul_comm]

/-- The traction of the fluid with `η` is that of the fluid without it with the pressure `p + η ω`,
minus `2η` times the derivative of the velocity along the curve. -/
private theorem traction_eq (μ η : ℝ) {x : Fin 2 → ℝ} (hd : planeDivergence w x = 0)
    (τ : Fin 2 → ℝ) (i : Fin 2) :
    (planeFluidStress μ η p w x *ᵥ ![τ 1, -τ 0]) i
      = (planeFluidStress μ 0 (fun z => p z + η * planeVorticity w z) w x *ᵥ ![τ 1, -τ 0]) i
        - 2 * η * (planeGradient w x *ᵥ τ) i := by
  have h11 : planeGradient w x 1 1 = -planeGradient w x 0 0 := by
    simp only [planeDivergence, dilation] at hd
    linarith
  fin_cases i <;>
    simp [planeFluidStress, oddViscousStress, oddStress, dilation, shearStraight, shearDiagonal,
      planeVorticity, localRotation, mulVec, dotProduct, Fin.sum_univ_two, h11] <;> ring

/-- The odd stress depends continuously on the velocity gradient. -/
theorem continuous_oddViscousStress (η : ℝ) : Continuous (oddViscousStress η) := by
  refine continuous_matrix fun i j => ?_
  have h : ∀ k l : Fin 2, Continuous fun G : Matrix (Fin 2) (Fin 2) ℝ => G k l :=
    fun k l => continuous_id.matrix_elem k l
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  fin_cases i <;> fin_cases j <;>
    simp only [oddViscousStress, oddStress, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      cons_val_one, dilation, shearStraight, shearDiagonal, Fin.zero_eta, Fin.mk_one] <;>
    fun_prop

private theorem continuous_traction (h : IsAdmissibleBoundary w p γ γ' T) (μ η : ℝ) (i : Fin 2) :
    Continuous fun s => (planeFluidStress μ η p w (γ s) *ᵥ ![γ' s 1, -γ' s 0]) i := by
  have hG := h.continuous_gradient
  have hσ : Continuous fun s => planeFluidStress μ η p w (γ s) :=
    ((h.continuous_pressure.neg.smul continuous_const).add
      ((hG.add hG.matrix_transpose).const_smul μ)).add ((continuous_oddViscousStress η).comp hG)
  have h0 : Continuous fun s => γ' s 0 := (continuous_apply 0).comp h.continuous_deriv
  have h1 : Continuous fun s => γ' s 1 := (continuous_apply 1).comp h.continuous_deriv
  have hn : Continuous fun s => ![γ' s 1, -γ' s 0] := by
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact h1
    · exact h0.neg
  exact (continuous_apply i).comp (hσ.matrix_mulVec hn)

private theorem shifted (h : IsAdmissibleBoundary w p γ γ' T) (η : ℝ) :
    IsAdmissibleBoundary w (fun z => p z + η * planeVorticity w z) γ γ' T := by
  refine { h with continuous_pressure := ?_ }
  have h10 := h.continuous_gradient.matrix_elem 1 0
  have h01 := h.continuous_gradient.matrix_elem 0 1
  exact h.continuous_pressure.add (continuous_const.mul (h10.sub h01))

/-- **Total force on a wall**: `η` enters only through the shift `η ω` of the pressure. -/
theorem boundaryForce_eq (h : IsAdmissibleBoundary w p γ γ' T) (μ η : ℝ) (i : Fin 2) :
    boundaryForce (planeFluidStress μ η p w) γ γ' T i
      = boundaryForce (planeFluidStress μ 0 (fun z => p z + η * planeVorticity w z) w) γ γ' T i := by
  have hc := continuous_traction (shifted h η) μ 0 i
  have hv : Continuous fun s => (planeGradient w (γ s) *ᵥ γ' s) i :=
    (continuous_apply i).comp (h.continuous_gradient.matrix_mulVec h.continuous_deriv)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
    (fun s _ => hasDerivAt_velocity_along h s i) (hv.intervalIntegrable _ _)
  rw [h.closed, sub_self] at hi
  unfold boundaryForce
  rw [intervalIntegral.integral_congr fun s _ => traction_eq μ η (h.incompressible s) (γ' s) i,
    intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      ((hv.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul, hi,
    mul_zero, sub_zero]

/-- **Total torque on a wall**: beyond the shift of the pressure, `η` gives `-2η` times the flux
through the curve. -/
theorem boundaryTorque_eq (h : IsAdmissibleBoundary w p γ γ' T) (μ η : ℝ) (c : Fin 2 → ℝ) :
    boundaryTorque (planeFluidStress μ η p w) c γ γ' T
      = boundaryTorque (planeFluidStress μ 0 (fun z => p z + η * planeVorticity w z) w) c γ γ' T
        - 2 * η * boundaryFlux w γ γ' T := by
  have hc := continuous_traction (shifted h η) μ 0
  have hγ : Continuous γ := continuous_iff_continuousAt.2 fun s => (h.hasDerivAt s).continuousAt
  have hγi : ∀ i, Continuous fun s => γ s i - c i := fun i =>
    ((continuous_apply i).comp hγ).sub continuous_const
  have hw : ∀ i, Continuous fun s => w (γ s) i := fun i =>
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_velocity_along h s i).continuousAt
  have h0 : Continuous fun s => γ' s 0 := (continuous_apply 0).comp h.continuous_deriv
  have h1 : Continuous fun s => γ' s 1 := (continuous_apply 1).comp h.continuous_deriv
  have hv : ∀ i, Continuous fun s => (planeGradient w (γ s) *ᵥ γ' s) i := fun i =>
    (continuous_apply i).comp (h.continuous_gradient.matrix_mulVec h.continuous_deriv)
  -- the derivative of `(x - c) × v` along the curve
  set L : ℝ → ℝ := fun s => (γ' s 0 * w (γ s) 1 + (γ s 0 - c 0) * (planeGradient w (γ s) *ᵥ γ' s) 1)
    - (γ' s 1 * w (γ s) 0 + (γ s 1 - c 1) * (planeGradient w (γ s) *ᵥ γ' s) 0) with hL
  have hLc : Continuous L :=
    ((h0.mul (hw 1)).add ((hγi 0).mul (hv 1))).sub ((h1.mul (hw 0)).add ((hγi 1).mul (hv 0)))
  have hLd : ∀ s, HasDerivAt (fun r => (γ r 0 - c 0) * w (γ r) 1 - (γ r 1 - c 1) * w (γ r) 0)
      (L s) s := fun s =>
    (((hasDerivAt_pi.1 (h.hasDerivAt s) 0).sub_const (c 0)).mul
        (hasDerivAt_velocity_along h s 1)).sub
      (((hasDerivAt_pi.1 (h.hasDerivAt s) 1).sub_const (c 1)).mul
        (hasDerivAt_velocity_along h s 0))
  have hLi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T) (fun s _ => hLd s)
    (hLc.intervalIntegrable _ _)
  rw [h.closed, sub_self] at hLi
  set F : ℝ → ℝ := fun s => w (γ s) 0 * γ' s 1 - w (γ s) 1 * γ' s 0 with hF
  have hFc : Continuous F := ((hw 0).mul h1).sub ((hw 1).mul h0)
  set M : ℝ → ℝ := fun s => (γ s 0 - c 0)
      * (planeFluidStress μ 0 (fun z => p z + η * planeVorticity w z) w (γ s)
          *ᵥ ![γ' s 1, -γ' s 0]) 1
    - (γ s 1 - c 1)
      * (planeFluidStress μ 0 (fun z => p z + η * planeVorticity w z) w (γ s)
          *ᵥ ![γ' s 1, -γ' s 0]) 0 with hM
  have hMc : Continuous M := ((hγi 0).mul (hc 1)).sub ((hγi 1).mul (hc 0))
  have hpt : ∀ s, (γ s 0 - c 0) * (planeFluidStress μ η p w (γ s) *ᵥ ![γ' s 1, -γ' s 0]) 1
      - (γ s 1 - c 1) * (planeFluidStress μ η p w (γ s) *ᵥ ![γ' s 1, -γ' s 0]) 0
      = M s - 2 * η * L s - 2 * η * F s := by
    intro s
    rw [traction_eq μ η (h.incompressible s) (γ' s) 0,
      traction_eq μ η (h.incompressible s) (γ' s) 1]
    simp only [hM, hL, hF]
    ring
  have i1 : IntervalIntegrable (fun s => M s - 2 * η * L s) MeasureTheory.volume 0 T :=
    (hMc.sub (hLc.const_mul _)).intervalIntegrable _ _
  unfold boundaryTorque boundaryFlux
  rw [intervalIntegral.integral_congr fun s _ => hpt s,
    intervalIntegral.integral_sub i1 ((hFc.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_sub (hMc.intervalIntegrable _ _)
      ((hLc.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hLi, mul_zero,
    sub_zero]

/-- **A rigid body**: if on the curve the velocity is that of a rigid motion `U + Ω (-y, x)`, no
fluid crosses the curve; then `η` enters the total torque, as the force, only through the pressure
shift. -/
theorem boundaryFlux_eq_zero_of_rigid (hγ : ∀ s, HasDerivAt γ (γ' s) s) (hc : Continuous γ')
    (hT : γ T = γ 0) {U : Fin 2 → ℝ} {Ω : ℝ}
    (hr : ∀ s, w (γ s) = ![U 0 - Ω * γ s 1, U 1 + Ω * γ s 0]) : boundaryFlux w γ γ' T = 0 := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun s => (hγ s).continuousAt
  have hd : ∀ s, HasDerivAt
      (fun r => U 0 * γ r 1 - U 1 * γ r 0 - Ω / 2 * (γ r 0 ^ 2 + γ r 1 ^ 2))
      (w (γ s) 0 * γ' s 1 - w (γ s) 1 * γ' s 0) s := by
    intro s
    have a := hasDerivAt_pi.1 (hγ s) 0
    have b := hasDerivAt_pi.1 (hγ s) 1
    refine (((b.const_mul (U 0)).sub (a.const_mul (U 1))).sub
      (((a.fun_pow 2).add (b.fun_pow 2)).const_mul (Ω / 2))).congr_deriv ?_
    rw [hr]
    simp only [cons_val_zero, cons_val_one, cons_val_fin_one]
    push_cast
    ring
  have hi : IntervalIntegrable (fun s => w (γ s) 0 * γ' s 1 - w (γ s) 1 * γ' s 0)
      MeasureTheory.volume 0 T := by
    refine Continuous.intervalIntegrable ?_ _ _
    simp only [hr, cons_val_zero, cons_val_one, cons_val_fin_one]
    fun_prop
  rw [boundaryFlux, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi, hT,
    sub_self]

/-! ### A growing cylinder -/

/-- The potential flow `v = a x / |x|²` outside a cylinder whose radius grows. -/
noncomputable def sourceFlow (a : ℝ) : (Fin 2 → ℝ) → Fin 2 → ℝ :=
  fun x i => a * x i / (x 0 ^ 2 + x 1 ^ 2)

/-- The velocity gradient of the source flow. -/
theorem planeGradient_sourceFlow (a : ℝ) {x : Fin 2 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 ≠ 0) :
    DifferentiableAt ℝ (sourceFlow a) x ∧ planeGradient (sourceFlow a) x
      = (a / (x 0 ^ 2 + x 1 ^ 2) ^ 2) •
        !![x 1 ^ 2 - x 0 ^ 2, -(2 * x 0 * x 1); -(2 * x 0 * x 1), x 0 ^ 2 - x 1 ^ 2] := by
  have hr : HasFDerivAt (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2)
      ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
        + (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) x := by
    refine (((hasFDerivAt_apply 0 x).pow 2).add ((hasFDerivAt_apply 1 x).pow 2)).congr_fderiv ?_
    ext v
    simp
  have hnum : ∀ i : Fin 2, HasFDerivAt (fun y : Fin 2 → ℝ => a * y i)
      (a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i) x := fun i =>
    (hasFDerivAt_apply i x).const_mul a
  have hcomp : ∀ i : Fin 2, HasFDerivAt (fun y => sourceFlow a y i)
      ((a * x i) • ((-((x 0 ^ 2 + x 1 ^ 2) ^ 2)⁻¹) •
          ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
            + (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1))
        + (x 0 ^ 2 + x 1 ^ 2)⁻¹ •
          (a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i)) x := by
    intro i
    have hinv := (hasDerivAt_inv hx).comp_hasFDerivAt x hr
    have h := (hnum i).mul hinv
    have hfun : (fun y => sourceFlow a y i)
        = fun y => a * y i * (y 0 ^ 2 + y 1 ^ 2)⁻¹ := by
      funext y
      rw [sourceFlow, div_eq_mul_inv]
    rw [hfun]
    exact h
  refine ⟨differentiableAt_pi.2 fun i => (hcomp i).differentiableAt, ?_⟩
  ext i j
  rw [planeGradient, of_apply, partialDeriv, (hcomp i).fderiv]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same, ne_eq, one_ne_zero, zero_ne_one,
      not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul, Matrix.smul_apply, of_apply, cons_val',
      cons_val_zero, cons_val_fin_one, cons_val_one] <;> field_simp <;> ring

/-- **A growing cylinder feels a torque**: on the circle of radius `R`, the fluid with the source
flow `a x/|x|²` and a constant pressure exerts the torque `-4π η a = -2η dA/dt`, where
`dA/dt = 2π a` is the rate at which the area of the cylinder grows. -/
theorem torque_growing_cylinder (μ η a q : ℝ) {R : ℝ} (hR : R ≠ 0) :
    boundaryTorque (planeFluidStress μ η (fun _ => q) (sourceFlow a)) 0
        (fun s => ![R * cos s, R * sin s]) (fun s => ![-(R * sin s), R * cos s]) (2 * π)
      = -(2 * η) * (2 * π * a) := by
  set γ : ℝ → Fin 2 → ℝ := fun s => ![R * cos s, R * sin s] with hγ
  set γ' : ℝ → Fin 2 → ℝ := fun s => ![-(R * sin s), R * cos s] with hγ'
  have hr : ∀ s, γ s 0 ^ 2 + γ s 1 ^ 2 = R ^ 2 := by
    intro s
    simp only [hγ, cons_val_zero, cons_val_one, cons_val_fin_one]
    linear_combination R ^ 2 * sin_sq_add_cos_sq s
  have hr0 : ∀ s, γ s 0 ^ 2 + γ s 1 ^ 2 ≠ 0 := fun s => by
    rw [hr]
    exact pow_ne_zero 2 hR
  have hG : ∀ s, planeGradient (sourceFlow a) (γ s) = (a / R ^ 4) •
      !![γ s 1 ^ 2 - γ s 0 ^ 2, -(2 * γ s 0 * γ s 1);
        -(2 * γ s 0 * γ s 1), γ s 0 ^ 2 - γ s 1 ^ 2] := by
    intro s
    rw [(planeGradient_sourceFlow a (hr0 s)).2, hr]
    congr 1
    ring
  have hγ0 : ∀ i, Continuous fun s => γ s i := by
    intro i
    fin_cases i <;> simp [hγ] <;> fun_prop
  have hadm : IsAdmissibleBoundary (sourceFlow a) (fun _ => q) γ γ' (2 * π) := by
    refine ⟨fun s => ?_, ?_, ?_, fun s => (planeGradient_sourceFlow a (hr0 s)).1, fun s => ?_,
      ?_, continuous_const⟩
    · refine hasDerivAt_pi.2 fun i => ?_
      fin_cases i
      · simpa [hγ, hγ'] using (hasDerivAt_cos s).const_mul R
      · simpa [hγ, hγ'] using (hasDerivAt_sin s).const_mul R
    · refine continuous_pi fun i => ?_
      fin_cases i <;> simp [hγ'] <;> fun_prop
    · simp [hγ]
    · simp only [planeDivergence, dilation, hG, Matrix.smul_apply, of_apply, cons_val',
        cons_val_zero, cons_val_fin_one, cons_val_one, smul_eq_mul]
      ring
    · simp only [hG]
      have h0 := hγ0 0
      have h1 := hγ0 1
      refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have hflux : boundaryFlux (sourceFlow a) γ γ' (2 * π) = 2 * π * a := by
    have h : ∀ s, sourceFlow a (γ s) 0 * γ' s 1 - sourceFlow a (γ s) 1 * γ' s 0 = a := by
      intro s
      simp only [sourceFlow, hr]
      simp only [hγ, hγ', cons_val_zero, cons_val_one, cons_val_fin_one]
      field_simp
      linear_combination a * cos_sq_add_sin_sq s
    simp only [boundaryFlux, h, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hns : boundaryTorque (planeFluidStress μ 0
      (fun z => q + η * planeVorticity (sourceFlow a) z) (sourceFlow a)) 0 γ γ' (2 * π) = 0 := by
    have h : ∀ s, (γ s 0 - (0 : Fin 2 → ℝ) 0)
          * (planeFluidStress μ 0 (fun z => q + η * planeVorticity (sourceFlow a) z)
              (sourceFlow a) (γ s) *ᵥ ![γ' s 1, -γ' s 0]) 1
        - (γ s 1 - (0 : Fin 2 → ℝ) 1)
          * (planeFluidStress μ 0 (fun z => q + η * planeVorticity (sourceFlow a) z)
              (sourceFlow a) (γ s) *ᵥ ![γ' s 1, -γ' s 0]) 0 = 0 := by
      intro s
      have hn : ![γ' s 1, -γ' s 0] = γ s := by
        ext i
        fin_cases i <;> simp [hγ, hγ']
      simp only [hn, planeFluidStress, oddViscousStress, oddStress, neg_zero, zero_mul,
        add_zero, Pi.zero_apply, sub_zero, hG, mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, of_apply, cons_val',
        cons_val_zero, cons_val_fin_one, cons_val_one, smul_eq_mul, Matrix.one_apply_eq,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, mul_zero, zero_add,
        neg_mul, sub_self]
      ring
    simp only [boundaryTorque, h, intervalIntegral.integral_zero]
  rw [boundaryTorque_eq hadm, hns, hflux]
  ring

end PhysicsMath.SoftMatter.OddMatter
