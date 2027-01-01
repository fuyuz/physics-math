module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import PhysicsMath.Mathematics.LinearFormWork
public import PhysicsMath.Mathematics.PlaneRotationMatrix

/-!
# Odd elasticity in the plane

A linear solid whose stress need not come from an energy. The stress `σ_ij` is the `i`-th component
of the force per length on a line with normal `e_j`, and the displacement gradient is
`G_ij = ∂_j u_i`, so the work per area in a deformation is `∫ σ_ij dG_ij`. In terms of the dilation
`θ = G₀₀ + G₁₁`, the rotation `ω = G₁₀ - G₀₁` and the shears `s₁ = G₀₀ - G₁₁`, `s₂ = G₀₁ + G₁₀` the
stress of an isotropic solid without stress from rotations is

`σ = (B θ) 1 + (A θ) [[0,1],[-1,0]] + (μ s₁ + K s₂) [[1,0],[0,-1]] + (-K s₁ + μ s₂) [[0,1],[1,0]]`

with the bulk modulus `B`, the shear modulus `μ`, the odd modulus `K` (a shear stress turned by 45°
against the shear) and the modulus `A` (a torque from compression). The signs of `K` and `A` are
conventions; with this one the matrix of the waves is `[[B + μ, K], [-(K + A), μ]]`
(`OddWaves.lean`).

## Physical assumptions
The linear response of the solid is an input that describes the system (an active solid; Scheibner
et al. 2020): no derivation from particles is given here. Isotropy is a hypothesis of the
classification.

## Main results
- `work_eq_zero_iff_symmetric_iff_energy`: **the work in every closed cycle of deformations vanishes
  iff `C_ijkl = C_klij` iff there is an energy**
- `isPlaneIsotropic_iff`: the linear responses without preferred direction (rotations, not
  reflections) have six moduli; `isPlaneIsotropic_and_rotationFree_iff`: **four moduli**
  `B, μ, K, A` if rotations cause no stress; `oddStress_injective`
- `isSymm_oddStress_iff`: no net torque iff `A = 0`
- `oddStress_reflect`: `K` and `A` change sign under reflections
- `symmetric_oddStress_iff`: there is an energy iff `K = 0` and `A = 0`
- `work_shear_cycle`, `work_shear_circle`: **the work in a cycle of the two shears is
  `-K ∮ (s₁ ds₂ - s₂ ds₁)`**, twice `K` times the enclosed area: an engine
- `uniaxial_stress`, `exists_uniaxial_stress`: Poisson's ratio
  `(μ(B-μ) - K²)/(μ(B+μ) + K²)` and the odd ratio `B K/(μ(B+μ) + K²)`

## Not covered
Three dimensions, nonlinear elasticity, the microscopic origin of the moduli (such as springs with a
transverse force), and boundaries.

## References
- C. Scheibner, A. Souslov, D. Banerjee, P. Surówka, W. T. M. Irvine, V. Vitelli, *Odd elasticity*,
  Nat. Phys. **16**, 475 (2020)
- M. Fruchart, C. Scheibner, V. Vitelli, *Odd viscosity and odd elasticity*, Annu. Rev. Condens.
  Matter Phys. **14**, 471 (2023)
-/

@[expose] public section

open Real Matrix PhysicsMath.Mathematics
open scoped Matrix

namespace PhysicsMath.SoftMatter.OddMatter

/-- The dilation `θ = G₀₀ + G₁₁`. -/
def planeDilation (G : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := G 0 0 + G 1 1

/-- The local rotation `ω = G₁₀ - G₀₁`. -/
def localRotation (G : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := G 1 0 - G 0 1

/-- The shear `s₁ = G₀₀ - G₁₁` (stretching along the first axis). -/
def shearStraight (G : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := G 0 0 - G 1 1

/-- The shear `s₂ = G₀₁ + G₁₀` (stretching along the diagonal). -/
def shearDiagonal (G : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := G 0 1 + G 1 0

/-- **The stress of an odd elastic solid** with the moduli `B, μ, K, A`. -/
def oddStress (B μ K A : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![B * planeDilation G + μ * shearStraight G + K * shearDiagonal G,
      A * planeDilation G - K * shearStraight G + μ * shearDiagonal G;
    -(A * planeDilation G) - K * shearStraight G + μ * shearDiagonal G,
      B * planeDilation G - μ * shearStraight G - K * shearDiagonal G]

/-- The further stress `ω (D 1 - E [[0,1],[-1,0]])` that a rotation can cause if the rotation of the
body is not free. -/
def rotationStress (D E : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![D * localRotation G, E * localRotation G; -(E * localRotation G), D * localRotation G]

@[simp] theorem rotationStress_zero (G : Matrix (Fin 2) (Fin 2) ℝ) : rotationStress 0 0 G = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationStress]

/-- A linear response without preferred direction: it commutes with the rotations of the plane. -/
def IsPlaneIsotropic (C : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ R : Matrix (Fin 2) (Fin 2) ℝ, Rᵀ * R = 1 → R.det = 1 → ∀ G, C (R * G * Rᵀ) = R * C G * Rᵀ

/-- Any response of the form `oddStress + rotationStress` is isotropic. -/
theorem stress_rotate (B μ K A D E : ℝ) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1)
    (G : Matrix (Fin 2) (Fin 2) ℝ) :
    oddStress B μ K A (!![c, -s; s, c] * G * !![c, -s; s, c]ᵀ)
          + rotationStress D E (!![c, -s; s, c] * G * !![c, -s; s, c]ᵀ)
      = !![c, -s; s, c] * (oddStress B μ K A G + rotationStress D E G) * !![c, -s; s, c]ᵀ := by
  set R : Matrix (Fin 2) (Fin 2) ℝ := !![c, -s; s, c] with hR
  have hRG : ∀ H : Matrix (Fin 2) (Fin 2) ℝ, R * H * Rᵀ
      = !![c * c * H 0 0 - c * s * (H 0 1 + H 1 0) + s * s * H 1 1,
          c * s * (H 0 0 - H 1 1) + c * c * H 0 1 - s * s * H 1 0;
        c * s * (H 0 0 - H 1 1) - s * s * H 0 1 + c * c * H 1 0,
          s * s * H 0 0 + c * s * (H 0 1 + H 1 0) + c * c * H 1 1] := by
    intro H
    rw [hR, conj_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
        Fin.zero_eta, Fin.mk_one] <;> ring
  have e1 : planeDilation (R * G * Rᵀ) = planeDilation G := by
    rw [hRG]
    simp only [planeDilation, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one]
    linear_combination (G 0 0 + G 1 1) * h
  have e2 : localRotation (R * G * Rᵀ) = localRotation G := by
    rw [hRG]
    simp only [localRotation, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one]
    linear_combination (G 1 0 - G 0 1) * h
  have e3 : shearStraight (R * G * Rᵀ)
      = (c ^ 2 - s ^ 2) * shearStraight G - 2 * c * s * shearDiagonal G := by
    rw [hRG]
    simp only [shearStraight, shearDiagonal, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      cons_val_one]
    ring
  have e4 : shearDiagonal (R * G * Rᵀ)
      = 2 * c * s * shearStraight G + (c ^ 2 - s ^ 2) * shearDiagonal G := by
    rw [hRG]
    simp only [shearStraight, shearDiagonal, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
      cons_val_one]
    ring
  rw [hRG (oddStress B μ K A G + rotationStress D E G)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [oddStress, rotationStress, e1, e2, e3, e4, Matrix.add_apply, of_apply, cons_val',
      cons_val_zero, cons_val_fin_one, cons_val_one, Fin.zero_eta, Fin.mk_one]
  · linear_combination -(B * planeDilation G + D * localRotation G) * h
  · linear_combination -(A * planeDilation G + E * localRotation G) * h
  · linear_combination (A * planeDilation G + E * localRotation G) * h
  · linear_combination -(B * planeDilation G + D * localRotation G) * h

/-- The displacement gradient as dilation, rotation and the two shears. -/
theorem eq_sum_dilation_rotation_shear (G : Matrix (Fin 2) (Fin 2) ℝ) :
    G = (planeDilation G / 2) • 1 + (localRotation G / 2) • !![0, -1; 1, 0]
      + (shearStraight G / 2) • !![1, 0; 0, -1] + (shearDiagonal G / 2) • !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeDilation, localRotation, shearStraight, shearDiagonal] <;> ring

private theorem conj_quarterTurn (H : Matrix (Fin 2) (Fin 2) ℝ) :
    !![0, -1; 1, 0] * H * !![(0 : ℝ), -1; 1, 0]ᵀ = !![H 1 1, -H 1 0; -H 0 1, H 0 0] := by
  rw [conj_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- An isotropic response commutes with the turn by a right angle. -/
private theorem IsPlaneIsotropic.map_quarterTurn
    {C : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ} (hC : IsPlaneIsotropic C)
    (G : Matrix (Fin 2) (Fin 2) ℝ) :
    C !![G 1 1, -G 1 0; -G 0 1, G 0 0] = !![C G 1 1, -C G 1 0; -C G 0 1, C G 0 0] := by
  have h := hC !![0, -1; 1, 0] (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [det_fin_two]) G
  rwa [conj_quarterTurn, conj_quarterTurn] at h

/-- The stress of a deformation that a right angle leaves unchanged has this symmetry too. -/
private theorem IsPlaneIsotropic.entries_of_invariant
    {C : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ} (hC : IsPlaneIsotropic C)
    {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : !![G 1 1, -G 1 0; -G 0 1, G 0 0] = G) :
    C G 1 1 = C G 0 0 ∧ C G 1 0 = -C G 0 1 := by
  have h := hC.map_quarterTurn G
  rw [hG] at h
  have h00 := congrFun₂ h 0 0
  have h01 := congrFun₂ h 0 1
  simp only [of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one] at h00 h01
  exact ⟨h00.symm, by linarith⟩

/-- The stress of a deformation that a right angle reverses is reversed by it too. -/
private theorem IsPlaneIsotropic.entries_of_reversed
    {C : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ} (hC : IsPlaneIsotropic C)
    {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : !![G 1 1, -G 1 0; -G 0 1, G 0 0] = -G) :
    C G 1 1 = -C G 0 0 ∧ C G 1 0 = C G 0 1 := by
  have h := hC.map_quarterTurn G
  rw [hG, map_neg] at h
  have h00 := congrFun₂ h 0 0
  have h01 := congrFun₂ h 0 1
  simp only [Matrix.neg_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one] at h00 h01
  exact ⟨by linarith, by linarith⟩

/-- **The two shears respond alike**: the stress of the diagonal shear follows from that of the
straight shear, by the rotation with cosine `3/5` and sine `4/5`. -/
private theorem IsPlaneIsotropic.map_diagonalShear
    {C : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ} (hC : IsPlaneIsotropic C) :
    C !![0, 1; 1, 0]
      = !![-C !![1, 0; 0, -1] 0 1, C !![1, 0; 0, -1] 0 0;
          C !![1, 0; 0, -1] 0 0, C !![1, 0; 0, -1] 0 1] := by
  have hS := hC.entries_of_reversed (G := !![1, 0; 0, -1]) (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp)
  have h := hC !![3/5, -(4/5); 4/5, 3/5] (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
    (by rw [det_fin_two_of]; norm_num) !![1, 0; 0, -1]
  have h1 : !![3/5, -(4/5); 4/5, 3/5] * !![1, 0; 0, -1] * !![(3/5 : ℝ), -(4/5); 4/5, 3/5]ᵀ
      = (-(7/25) : ℝ) • !![1, 0; 0, -1] + (24/25 : ℝ) • !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [h1, map_add, map_smul, map_smul, conj_fin_two] at h
  have k00 := congrFun₂ h 0 0
  have k01 := congrFun₂ h 0 1
  have k10 := congrFun₂ h 1 0
  have k11 := congrFun₂ h 1 1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply, cons_val',
    cons_val_zero, cons_val_fin_one, cons_val_one, hS.1, hS.2] at k00 k01 k10 k11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, Fin.zero_eta,
      Fin.mk_one] <;> linarith

/-- **Isotropic linear responses of the plane** have six moduli. -/
theorem isPlaneIsotropic_iff
    {C : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ} :
    IsPlaneIsotropic C
      ↔ ∃ B μ K A D E : ℝ, ∀ G, C G = oddStress B μ K A G + rotationStress D E G := by
  constructor
  swap
  · rintro ⟨B, μ, K, A, D, E, h⟩ R hR hd G
    obtain ⟨c, s, hcs, rfl⟩ := exists_rotation_eq hR hd
    rw [h, h]
    exact stress_rotate B μ K A D E hcs G
  intro hC
  have hI := hC.entries_of_invariant (G := 1) (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp)
  have hJ := hC.entries_of_invariant (G := !![0, -1; 1, 0]) (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp)
  have hS := hC.entries_of_reversed (G := !![1, 0; 0, -1]) (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp)
  refine ⟨C 1 0 0 / 2, C !![1, 0; 0, -1] 0 0 / 2, -(C !![1, 0; 0, -1] 0 1) / 2, C 1 0 1 / 2,
    C !![0, -1; 1, 0] 0 0 / 2, C !![0, -1; 1, 0] 0 1 / 2, fun G => ?_⟩
  conv_lhs => rw [eq_sum_dilation_rotation_shear G]
  simp only [map_add, map_smul, hC.map_diagonalShear]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oddStress, rotationStress, hI.1, hI.2, hJ.1, hJ.2, hS.1, hS.2] <;> ring

/-- **Four moduli**: an isotropic response for which a rotation of the body causes no stress is
`oddStress B μ K A`. -/
theorem isPlaneIsotropic_and_rotationFree_iff
    {C : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ} :
    (IsPlaneIsotropic C ∧ C !![0, -1; 1, 0] = 0)
      ↔ ∃ B μ K A : ℝ, ∀ G, C G = oddStress B μ K A G := by
  constructor
  · rintro ⟨hC, hr⟩
    obtain ⟨B, μ, K, A, D, E, h⟩ := isPlaneIsotropic_iff.1 hC
    rw [h] at hr
    have h00 := congrFun₂ hr 0 0
    have h01 := congrFun₂ hr 0 1
    simp [oddStress, rotationStress, planeDilation, localRotation, shearStraight,
      shearDiagonal] at h00 h01
    have hD : D = 0 := by linarith
    have hE : E = 0 := by linarith
    exact ⟨B, μ, K, A, fun G => by rw [h, hD, hE, rotationStress_zero, add_zero]⟩
  · rintro ⟨B, μ, K, A, h⟩
    refine ⟨isPlaneIsotropic_iff.2
      ⟨B, μ, K, A, 0, 0, fun G => by rw [h, rotationStress_zero, add_zero]⟩, ?_⟩
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oddStress, planeDilation, shearStraight, shearDiagonal]

/-- The four moduli are determined by the response. -/
theorem oddStress_injective {B μ K A B' μ' K' A' : ℝ}
    (h : ∀ G, oddStress B μ K A G = oddStress B' μ' K' A' G) :
    B = B' ∧ μ = μ' ∧ K = K' ∧ A = A' := by
  have h1 := h 1
  have h2 := h !![1, 0; 0, -1]
  have a := congrFun₂ h1 0 0
  have b := congrFun₂ h1 0 1
  have c := congrFun₂ h2 0 0
  have d := congrFun₂ h2 0 1
  simp [oddStress, planeDilation, shearStraight, shearDiagonal] at a b c d
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **No net torque**: the stress is symmetric for every deformation iff `A = 0`. -/
theorem isSymm_oddStress_iff (B μ K A : ℝ) :
    (∀ G, (oddStress B μ K A G).IsSymm) ↔ A = 0 := by
  constructor
  · intro h
    have h1 := (h 1).apply 0 1
    simp [oddStress, planeDilation, shearStraight, shearDiagonal] at h1
    linarith
  · intro h G
    refine IsSymm.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [oddStress, h]

/-- **`K` and `A` are odd under reflections**: the mirror image of a solid has the moduli
`-K` and `-A`. -/
theorem oddStress_reflect (B μ K A : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) :
    oddStress B μ K A (!![1, 0; 0, -1] * G * !![1, 0; 0, -1])
      = !![1, 0; 0, -1] * oddStress B μ (-K) (-A) G * !![1, 0; 0, -1] := by
  have h : ∀ H : Matrix (Fin 2) (Fin 2) ℝ, !![1, 0; 0, -1] * H * !![(1 : ℝ), 0; 0, -1]
      = !![H 0 0, -H 0 1; -H 1 0, H 1 1] := by
    intro H
    have ht : !![(1 : ℝ), 0; 0, -1]ᵀ = !![1, 0; 0, -1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hc := conj_fin_two 1 0 0 (-1) H
    rw [ht] at hc
    rw [hc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h, h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oddStress, planeDilation, shearStraight, shearDiagonal] <;> ring

/-! ### Work and energy -/

variable (C : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)

/-- The bilinear form `(G, H) ↦ σ_ij(G) H_ij`: the power per area for the deformation rate `H` at
the deformation `G`. -/
noncomputable def powerForm :
    (Fin 2 → Fin 2 → ℝ) →L[ℝ] (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun G H => ∑ i, ∑ j, C (of G) i j * H i j)
        (fun G₁ G₂ H => by
          have h : C (of (G₁ + G₂)) = C (of G₁) + C (of G₂) := map_add C (of G₁) (of G₂)
          simp only [h, Matrix.add_apply, add_mul, Finset.sum_add_distrib])
        (fun c G H => by
          have h : C (of (c • G)) = c • C (of G) := map_smul C c (of G)
          simp only [h, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
        (fun G H₁ H₂ => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
        (fun c G H => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]))

theorem powerForm_apply (G H : Fin 2 → Fin 2 → ℝ) :
    powerForm C G H = ∑ i, ∑ j, C (of G) i j * H i j := rfl

/-- The work per area `∮ σ_ij dG_ij` along the path `γ` of displacement gradients with the velocity
`γ'`, from the time `0` to `T`. -/
noncomputable def cycleWork (γ γ' : ℝ → Fin 2 → Fin 2 → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0)..T, ∑ i, ∑ j, C (of (γ t)) i j * γ' t i j

/-- **Work and energy.** These are equivalent: `C_ijkl = C_klij`; no closed `C¹` cycle of
deformations does work; there is an elastic energy `W` with `∂W/∂G_ij = σ_ij`. -/
theorem work_eq_zero_iff_symmetric_iff_energy :
    ((∀ G H : Fin 2 → Fin 2 → ℝ, powerForm C G H = powerForm C H G)
        ↔ ∀ (γ γ' : ℝ → Fin 2 → Fin 2 → ℝ) (T : ℝ), (∀ t, HasDerivAt γ (γ' t) t) →
          Continuous γ' → γ T = γ 0 → cycleWork C γ γ' T = 0)
      ∧ ((∀ G H : Fin 2 → Fin 2 → ℝ, powerForm C G H = powerForm C H G)
        ↔ ∃ W : (Fin 2 → Fin 2 → ℝ) → ℝ, ∀ G, HasFDerivAt W (powerForm C G) G) :=
  ⟨symmetric_iff_forall_loop_integral_eq_zero (powerForm C),
    symmetric_iff_exists_primitive (powerForm C)⟩

/-- The odd elastic solid has an energy if and only if `K = 0` and `A = 0`. -/
theorem symmetric_oddStress_iff {B μ K A : ℝ} (hC : ∀ G, C G = oddStress B μ K A G) :
    (∀ G H : Fin 2 → Fin 2 → ℝ, powerForm C G H = powerForm C H G) ↔ K = 0 ∧ A = 0 := by
  have key : ∀ G H : Fin 2 → Fin 2 → ℝ, powerForm C G H - powerForm C H G
      = -A * (planeDilation (of G) * localRotation (of H)
          - localRotation (of G) * planeDilation (of H))
        + 2 * K * (shearDiagonal (of G) * shearStraight (of H)
          - shearStraight (of G) * shearDiagonal (of H)) := by
    intro G H
    simp only [powerForm_apply, hC, oddStress, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_fin_one, cons_val_one, planeDilation, localRotation, shearStraight,
      shearDiagonal]
    ring
  constructor
  · intro h
    have h1 := key (of.symm !![1, 0; 0, -1]) (of.symm !![0, 1; 1, 0])
    have h2 := key (of.symm (1 : Matrix (Fin 2) (Fin 2) ℝ)) (of.symm !![0, -1; 1, 0])
    rw [h, sub_self] at h1 h2
    simp [planeDilation, localRotation, shearStraight, shearDiagonal] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hK, hA⟩ G H
    rw [← sub_eq_zero, key, hK, hA]
    ring

/-! ### The work of a cycle of shears -/

/-- The displacement gradient with the shears `s₁ = a`, `s₂ = b` and no dilation and rotation. -/
noncomputable def shearPath (a b : ℝ) : Fin 2 → Fin 2 → ℝ := ![![a / 2, b / 2], ![b / 2, -a / 2]]

theorem hasDerivAt_shearPath {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => shearPath (a s) (b s)) (shearPath a' b') t := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  fin_cases i <;> fin_cases j <;> simp only [shearPath, Fin.zero_eta, Fin.mk_one, cons_val',
    cons_val_zero, cons_val_fin_one, cons_val_one]
  · exact ha.div_const 2
  · exact hb.div_const 2
  · exact hb.div_const 2
  · exact ha.fun_neg.div_const 2

/-- **The work in a closed cycle of shears** `(s₁, s₂) = (a, b)` is `-K ∮ (a db - b da)`: `-2K`
times the enclosed area, counted positive for a cycle that turns counterclockwise. The moduli `B`,
`μ`, `A` do not contribute. -/
theorem work_shear_cycle {B μ K A : ℝ} (hC : ∀ G, C G = oddStress B μ K A G) {a b a' b' : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (a' t) t) (hb : ∀ t, HasDerivAt b (b' t) t) (ha' : Continuous a')
    (hb' : Continuous b') {T : ℝ} (haT : a T = a 0) (hbT : b T = b 0) :
    cycleWork C (fun t => shearPath (a t) (b t)) (fun t => shearPath (a' t) (b' t)) T
      = -K * ∫ t in (0)..T, (a t * b' t - b t * a' t) := by
  have hac : Continuous a := continuous_iff_continuousAt.2 fun t => (ha t).continuousAt
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun t => (hb t).continuousAt
  have hpow : ∀ t, ∑ i, ∑ j, C (of (shearPath (a t) (b t))) i j * shearPath (a' t) (b' t) i j
      = μ * (a t * a' t + b t * b' t) + -K * (a t * b' t - b t * a' t) := by
    intro t
    simp only [hC, oddStress, shearPath, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, planeDilation, shearStraight, shearDiagonal]
    ring
  have hd : ∀ t, HasDerivAt (fun s => μ / 2 * (a s ^ 2 + b s ^ 2))
      (μ * (a t * a' t + b t * b' t)) t := by
    intro t
    refine ((((ha t).fun_pow 2).fun_add ((hb t).fun_pow 2)).const_mul (μ / 2)).congr_deriv ?_
    push_cast
    ring
  have i1 : IntervalIntegrable (fun t => μ * (a t * a' t + b t * b' t))
      MeasureTheory.volume 0 T := Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun t => -K * (a t * b' t - b t * a' t))
      MeasureTheory.volume 0 T := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [cycleWork]
  simp only [hpow]
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) i1, haT, hbT, sub_self, zero_add, intervalIntegral.integral_const_mul]

/-- **A circle of shears** of radius `r`, turning counterclockwise, takes the work `-2πK r²` from
outside: for `K > 0` the solid delivers work, and it takes work in the other direction. -/
theorem work_shear_circle {B μ K A : ℝ} (hC : ∀ G, C G = oddStress B μ K A G) (r : ℝ) :
    cycleWork C (fun t => shearPath (r * cos t) (r * sin t))
        (fun t => shearPath (r * -sin t) (r * cos t)) (2 * π)
      = -(2 * π * K * r ^ 2) := by
  rw [work_shear_cycle C hC (a := fun t => r * cos t) (b := fun t => r * sin t)
    (fun t => (hasDerivAt_cos t).const_mul r) (fun t => (hasDerivAt_sin t).const_mul r)
    (by fun_prop) (by fun_prop) (by simp) (by simp)]
  have h : ∀ t, r * cos t * (r * cos t) - r * sin t * (r * -sin t) = r ^ 2 := by
    intro t
    linear_combination r ^ 2 * sin_sq_add_cos_sq t
  simp only [h, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-! ### Uniaxial stress -/

/-- **Uniaxial stress with free sides** (`A = 0`): stretching along the first axis by `G₀₀`, the
side contracts by `ν G₀₀` with `ν = (μ(B-μ) - K²)/(μ(B+μ) + K²)`, and the body is sheared by
`(G₀₁ + G₁₀)/2 = ν° G₀₀` with `ν° = B K/(μ(B+μ) + K²)`. -/
theorem uniaxial_stress {B μ K σ : ℝ} (hd : μ * (B + μ) + K ^ 2 ≠ 0)
    {G : Matrix (Fin 2) (Fin 2) ℝ} (h : oddStress B μ K 0 G = !![σ, 0; 0, 0]) :
    G 1 1 = -((μ * (B - μ) - K ^ 2) / (μ * (B + μ) + K ^ 2)) * G 0 0
      ∧ (G 0 1 + G 1 0) / 2 = B * K / (μ * (B + μ) + K ^ 2) * G 0 0 := by
  have h01 := congrFun₂ h 0 1
  have h11 := congrFun₂ h 1 1
  simp only [oddStress, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
    planeDilation, shearStraight, shearDiagonal] at h01 h11
  have e1 : (μ * (B + μ) + K ^ 2) * G 1 1 = -(μ * (B - μ) - K ^ 2) * G 0 0 := by
    linear_combination μ * h11 + K * h01
  have e2 : (μ * (B + μ) + K ^ 2) * ((G 0 1 + G 1 0) / 2) = B * K * G 0 0 := by
    linear_combination ((B + μ) / 2) * h01 - (K / 2) * h11
  constructor
  · rw [← neg_div, div_mul_eq_mul_div, eq_div_iff hd]
    linear_combination e1
  · rw [div_mul_eq_mul_div, eq_div_iff hd]
    linear_combination e2

/-- For `B ≠ 0` and `(μ, K) ≠ 0` every uniaxial stress has a deformation. -/
theorem exists_uniaxial_stress {B μ K : ℝ} (hB : B ≠ 0) (hm : μ ^ 2 + K ^ 2 ≠ 0) (σ : ℝ) :
    ∃ G : Matrix (Fin 2) (Fin 2) ℝ, oddStress B μ K 0 G = !![σ, 0; 0, 0] := by
  set θ := σ / (2 * B) with hθ
  set s := σ * μ / (2 * (μ ^ 2 + K ^ 2)) with hs
  set d := σ * K / (2 * (μ ^ 2 + K ^ 2)) with hd
  refine ⟨!![(θ + s) / 2, d / 2; d / 2, (θ - s) / 2], ?_⟩
  have h1 : B * θ = σ / 2 := by
    rw [hθ]
    field_simp
  have h2 : μ * s + K * d = σ / 2 := by
    rw [hs, hd]
    field_simp
  have h3 : K * s = μ * d := by
    rw [hs, hd]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [oddStress, planeDilation, shearStraight, shearDiagonal, of_apply, cons_val',
      cons_val_zero, cons_val_fin_one, cons_val_one, Fin.zero_eta, Fin.mk_one]
  · linear_combination h1 + h2
  · linear_combination -h3
  · linear_combination -h3
  · linear_combination h1 - h2

end PhysicsMath.SoftMatter.OddMatter
