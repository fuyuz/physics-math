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

The forces on walls are in `OddViscosityForces.lean`.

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

/-- The odd viscous stress in components. -/
theorem oddViscousStress_entries (η : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) :
    oddViscousStress η G = !![-η * (G 0 1 + G 1 0), η * (G 0 0 - G 1 1);
      η * (G 0 0 - G 1 1), η * (G 0 1 + G 1 0)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oddViscousStress, oddStress, planeDilation, shearStraight, shearDiagonal]

/-- The formula of Avron: `σ°_ij = -η (∂*_i v_j + ∂_i v*_j)` with `∂* = (∂_y, -∂_x)` and
`v* = (v_y, -v_x)`, where `G_ij = ∂_j v_i`. -/
theorem oddViscousStress_eq (η : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    oddViscousStress η G i j
      = -η * ((∑ k, !![(0 : ℝ), 1; -1, 0] i k * G j k)
        + ∑ k, !![(0 : ℝ), 1; -1, 0] j k * G k i) := by
  fin_cases i <;> fin_cases j <;>
    simp [oddViscousStress, oddStress, planeDilation, shearStraight, shearDiagonal,
      Fin.sum_univ_two] <;> ring

/-- **No dissipation**: the odd stress does no work. -/
theorem oddViscousStress_power (η : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) :
    ∑ i, ∑ j, oddViscousStress η G i j * G i j = 0 := by
  simp [oddViscousStress, oddStress, planeDilation, shearStraight, shearDiagonal, Fin.sum_univ_two]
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
      simp [oddStress, rotationStress, planeDilation, localRotation, shearStraight,
        shearDiagonal] at h1
      linarith
    have hE : E = 0 := by
      have h1 := (hs !![0, -1; 1, 0]).apply 0 1
      rw [h] at h1
      simp [oddStress, rotationStress, planeDilation, localRotation, shearStraight,
        shearDiagonal] at h1
      linarith
    have hB : B = 0 := by
      have h1 := hp 1
      rw [h] at h1
      simp [oddStress, rotationStress, planeDilation, localRotation, shearStraight, shearDiagonal,
        Fin.sum_univ_two] at h1
      linarith
    have hμ : μ = 0 := by
      have h1 := hp !![1, 0; 0, -1]
      rw [h] at h1
      simp [oddStress, rotationStress, planeDilation, localRotation, shearStraight, shearDiagonal,
        Fin.sum_univ_two] at h1
      linarith
    have hD : D = 0 := by
      have h1 := hp !![1, -1; 1, 1]
      rw [h] at h1
      simp [oddStress, rotationStress, planeDilation, localRotation, shearStraight, shearDiagonal,
        Fin.sum_univ_two, hA, hE, hB, hμ] at h1
      linarith
    refine ⟨-K, fun G => ?_⟩
    rw [h, oddViscousStress, neg_neg, hA, hE, hB, hμ, hD]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oddStress, rotationStress]
  · rintro ⟨η, h⟩
    refine ⟨isPlaneIsotropic_iff.2 ⟨0, 0, -η, 0, 0, 0, fun G => ?_⟩, fun G => ?_, fun G => ?_⟩
    · rw [h, rotationStress_zero, add_zero, oddViscousStress]
    · rw [h]
      exact (isSymm_oddStress_iff 0 0 (-η) 0).2 rfl G
    · rw [h]
      exact oddViscousStress_power η G

/-- **Three dimensions**: an isotropic linear viscous stress that never dissipates vanishes. There
is no odd viscosity without a preferred direction. -/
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
  planeDilation (planeGradient w x)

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
    simp only [oddViscousStress_entries, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      planeGradient, hdd]
    ring
  have h01 : (fun y => oddViscousStress η (planeGradient w y) 0 1)
      = fun y => η * d 0 0 y + -η * d 1 1 y := by
    funext y
    simp only [oddViscousStress_entries, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      cons_val_one, planeGradient, hdd]
    ring
  have h10 : (fun y => oddViscousStress η (planeGradient w y) 1 0)
      = fun y => η * d 0 0 y + -η * d 1 1 y := by
    funext y
    simp only [oddViscousStress_entries, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      cons_val_one, planeGradient, hdd]
    ring
  have h11 : (fun y => oddViscousStress η (planeGradient w y) 1 1)
      = fun y => η * d 0 1 y + η * d 1 0 y := by
    funext y
    simp only [oddViscousStress_entries, of_apply, cons_val', cons_val_fin_one,
      cons_val_one, planeGradient, hdd]
    ring
  rw [Fin.sum_univ_two, hvort]
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [h00, h01, lin, lin]
    linear_combination (-2 * η) * hcomm 0 + (-η) * hdiv 1
  · simp only [Fin.mk_one]
    rw [h10, h11, lin, lin]
    linear_combination (-2 * η) * hcomm 1 + η * hdiv 0

theorem differentiableAt_oddViscousStress (η : ℝ) {G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {x : Fin 2 → ℝ} (hG : ∀ k l, DifferentiableAt ℝ (fun y => G y k l) x) (i j : Fin 2) :
    DifferentiableAt ℝ (fun y => oddViscousStress η (G y) i j) x := by
  have h00 := hG 0 0
  have h01 := hG 0 1
  have h10 := hG 1 0
  have h11 := hG 1 1
  fin_cases i <;> fin_cases j <;>
    simp only [oddViscousStress_entries, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      cons_val_one, Fin.zero_eta, Fin.mk_one] <;>
    fun_prop

/-- The derivative of the stress splits into pressure, ordinary viscosity and odd viscosity. -/
private theorem partialDeriv_planeFluidStress {q : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hq : DifferentiableAt ℝ q x) (hw : ContDiff ℝ 2 w) (μ η : ℝ) (i j : Fin 2) :
    partialDeriv j (fun y => planeFluidStress μ η q w y i j) x
      = -((1 : Matrix (Fin 2) (Fin 2) ℝ) i j) * partialDeriv j q x
        + partialDeriv j (fun y => μ * (planeGradient w y i j + planeGradient w y j i)) x
        + partialDeriv j (fun y => oddViscousStress η (planeGradient w y) i j) x := by
  have hG : ∀ k l, DifferentiableAt ℝ (fun y => planeGradient w y k l) x := fun k l =>
    (contDiff_planeGradient hw k l).differentiable one_ne_zero x
  have hvisc : DifferentiableAt ℝ
      (fun y => μ * (planeGradient w y i j + planeGradient w y j i)) x :=
    ((hG i j).add (hG j i)).const_mul μ
  have hfun : (fun y => planeFluidStress μ η q w y i j)
      = fun y => (-((1 : Matrix (Fin 2) (Fin 2) ℝ) i j) * q y
          + μ * (planeGradient w y i j + planeGradient w y j i))
        + oddViscousStress η (planeGradient w y) i j := by
    funext y
    simp only [planeFluidStress, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
      smul_eq_mul]
    ring
  rw [hfun, partialDeriv_add ((hq.const_mul _).fun_add hvisc)
      (differentiableAt_oddViscousStress η hG i j),
    partialDeriv_add (hq.const_mul _) hvisc, partialDeriv_const_mul _ hq]

/-- The odd viscosity only shifts the pressure: the forces per area agree. -/
theorem divergence_planeFluidStress {p : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hp : DifferentiableAt ℝ p x) (hw : ContDiff ℝ 2 w) (hd : ∀ x, planeDivergence w x = 0)
    (μ η : ℝ) (i : Fin 2) :
    ∑ j, partialDeriv j (fun y => planeFluidStress μ η p w y i j) x
      = ∑ j, partialDeriv j
          (fun y => planeFluidStress μ 0 (fun z => p z + η * planeVorticity w z) w y i j) x := by
  have hω : DifferentiableAt ℝ (planeVorticity w) x :=
    (contDiff_planeVorticity hw).differentiable one_ne_zero x
  have h0 : ∀ j, partialDeriv j (fun y => oddViscousStress 0 (planeGradient w y) i j) x = 0 := by
    intro j
    have hz : (fun y => oddViscousStress 0 (planeGradient w y) i j) = fun _ => 0 := by
      funext y
      fin_cases i <;> fin_cases j <;> simp [oddViscousStress_entries]
    rw [hz, partialDeriv_const]
  have hq : ∀ j, partialDeriv j (fun z => p z + η * planeVorticity w z) x
      = partialDeriv j p x + η * partialDeriv j (planeVorticity w) x := fun j => by
    rw [partialDeriv_add hp (hω.const_mul η), partialDeriv_const_mul _ hω]
  have hsum : ∑ j, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * partialDeriv j (planeVorticity w) x
      = partialDeriv i (planeVorticity w) x := by
    simp [Matrix.one_apply]
  have h := divergence_oddViscousStress hw hd η x i
  have hq' : DifferentiableAt ℝ (fun z => p z + η * planeVorticity w z) x :=
    hp.add (hω.const_mul η)
  simp only [partialDeriv_planeFluidStress hp hw, partialDeriv_planeFluidStress hq' hw, h0, hq,
    Finset.sum_add_distrib, add_zero, h, ← hsum]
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
    exact divergence_planeFluidStress ((h.contDiff_pressure t).differentiable one_ne_zero x)
      (h.contDiff_velocity t) (h.incompressible t) μ η i
  · intro h
    have hc : ∀ t, ContDiff ℝ 1 (p t) := fun t =>
      (hp t (h.contDiff_velocity t)).2 (h.contDiff_pressure t)
    refine ⟨h.contDiff_velocity, hc, h.differentiable_time, h.incompressible, fun t x i => ?_⟩
    rw [h.eq t x i]
    exact (divergence_planeFluidStress ((hc t).differentiable one_ne_zero x)
      (h.contDiff_velocity t) (h.incompressible t) μ η i).symm

end PhysicsMath.SoftMatter.OddMatter
