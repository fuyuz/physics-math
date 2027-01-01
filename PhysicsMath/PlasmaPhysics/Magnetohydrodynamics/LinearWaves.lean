module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import PhysicsMath.Mathematics.PlaneWaveDerivatives
public import PhysicsMath.PlasmaPhysics.Magnetohydrodynamics.Basic

/-!
# Waves of small amplitude in a compressible magnetized plasma

Small disturbances `ρ₁`, `v`, `B₁` of a fluid at rest with the constant density `ρ₀`, the sound
speed `c_s` and the uniform field `B₀`. Plane waves are of three kinds: the Alfvén wave and the
slow and the fast magnetosonic wave.

## Physical assumptions
The equations of ideal magnetohydrodynamics (`Basic.lean`), **linearized** about the uniform state
(`SolvesLinearMHD`): put `ρ = ρ₀ + ρ₁`, `B = B₀ + B₁` and `p = p₀ + c_s² ρ₁` into them and drop
all products of the small quantities `ρ₁`, `v`, `B₁`. The relation `p₁ = c_s² ρ₁` describes the
fluid. The linearization itself is not derived here.

## Main results
- `solvesLinearMHD_planeWave_iff`: the equations for the amplitudes of a plane wave
- `solvesLinearMHD_planeWave_iff_displacement`: for `ω ≠ 0` a plane wave is given by a
  displacement `ξ` with `ω² ξ = (c_s² + v_A²) k (k·ξ) - (k·v_A)[k (v_A·ξ) + v_A (k·ξ) - (k·v_A) ξ]`
- `exists_mhdWaveOperator_eigenvector_iff`: **the dispersion relation**: `ω² = (k·v_A)²` (Alfvén) or
  `ω⁴ - (c_s² + v_A²) k² ω² + k² (k·v_A)² c_s² = 0` (slow and fast)
- `slow_le_alfven_le_fast`: both magnetosonic `ω²` are real and `0 ≤ slow ≤ Alfvén ≤ fast`
- `im_eq_zero_of_mhd_dispersion`: **the uniform state is stable**: every `ω` is real

## Not covered
- The initial value problem; only plane waves are treated.
- Instabilities of non-uniform and confined plasmas (see `Confinement/`), and waves beyond the fluid
  description.

## References
- H. Alfvén, *Existence of electromagnetic-hydrodynamic waves*, Nature **150**, 405 (1942)
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.PlasmaPhysics

/-- The **linearized equations** of ideal magnetohydrodynamics about a fluid at rest with the
density `ρ₀`, the sound speed `cs` and the uniform magnetic field `B₀`. -/
structure SolvesLinearMHD (ρ₀ cs : ℝ) (B₀ : Fin 3 → ℝ) (ρ₁ : ScalarField) (v B₁ : VectorField) :
    Prop where
  contDiff_density : ContDiff ℝ 1 ρ₁
  contDiff_velocity : ContDiff ℝ 1 v
  contDiff_field : ContDiff ℝ 1 B₁
  /-- `∂_t ρ₁ + ρ₀ ∇·v = 0`. -/
  continuity : ∀ x, partialDeriv 0 ρ₁ x + ρ₀ * spatialDiv v x = 0
  /-- `ρ₀ ∂_t v = -c_s² ∇ρ₁ + (∇ × B₁) × B₀`. -/
  momentum : ∀ x i, ρ₀ * partialDeriv 0 (fun y => v y i) x
    = -(cs ^ 2 * partialDeriv i.succ ρ₁ x) + (spatialCurl B₁ x ⨯₃ B₀) i
  /-- `∂_t B₁ = ∇ × (v × B₀)`. -/
  induction : ∀ x i, partialDeriv 0 (fun y => B₁ y i) x = spatialCurl (fun y => v y ⨯₃ B₀) x i
  /-- `∇·B₁ = 0`. -/
  div_free : ∀ x, spatialDiv B₁ x = 0

/-- **The amplitudes of a plane wave** `ρ₁ = r cos θ`, `v = u cos θ`, `B₁ = b cos θ` with
`θ = k·x - ωt`. -/
theorem solvesLinearMHD_planeWave_iff (ρ₀ cs ω r : ℝ) (B₀ k u b : Fin 3 → ℝ) :
    SolvesLinearMHD ρ₀ cs B₀ (fun x => Real.cos (wavePhase k ω x) * r)
        (fun x => Real.cos (wavePhase k ω x) • u) (fun x => Real.cos (wavePhase k ω x) • b) ↔
      ω * r = ρ₀ * (k ⬝ᵥ u) ∧ (ρ₀ * ω) • u = (cs ^ 2 * r) • k - (k ⨯₃ b) ⨯₃ B₀ ∧
        ω • b = -(k ⨯₃ (u ⨯₃ B₀)) ∧ k ⬝ᵥ b = 0 := by
  have hcos : ∀ x : Event, HasDerivAt Real.cos (-Real.sin (wavePhase k ω x)) (wavePhase k ω x) :=
    fun x => Real.hasDerivAt_cos _
  have hc : ContDiff ℝ 1 fun x : Event => Real.cos (wavePhase k ω x) :=
    (wavePhase k ω).contDiff.cos
  have hw : ∀ a : Fin 3 → ℝ, ContDiff ℝ 1 fun x : Event => Real.cos (wavePhase k ω x) • a :=
    fun a => hc.smul contDiff_const
  have hcross : (fun x : Event => (Real.cos (wavePhase k ω x) • u) ⨯₃ B₀)
      = fun x => Real.cos (wavePhase k ω x) • (u ⨯₃ B₀) := by
    funext x
    rw [map_smul, LinearMap.smul_apply]
  -- each equation is `sin θ` times an equation for the amplitudes
  have h1 : ∀ x : Event, partialDeriv 0 (fun x => Real.cos (wavePhase k ω x) * r) x
      + ρ₀ * spatialDiv (fun x => Real.cos (wavePhase k ω x) • u) x
      = Real.sin (wavePhase k ω x) * (ω * r - ρ₀ * (k ⬝ᵥ u)) := by
    intro x
    rw [partialDeriv_zero_wave (hcos x), spatialDiv_wave (hcos x)]
    ring
  have h2 : ∀ (x : Event) i, ρ₀ * partialDeriv 0 (fun y => (Real.cos (wavePhase k ω y) • u) i) x
      - (-(cs ^ 2 * partialDeriv i.succ (fun x => Real.cos (wavePhase k ω x) * r) x)
        + (spatialCurl (fun x => Real.cos (wavePhase k ω x) • b) x ⨯₃ B₀) i)
      = Real.sin (wavePhase k ω x)
        * ((ρ₀ * ω) • u - ((cs ^ 2 * r) • k - (k ⨯₃ b) ⨯₃ B₀)) i := by
    intro x i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [partialDeriv_zero_wave (hcos x), partialDeriv_succ_wave (hcos x),
      spatialCurl_wave (hcos x), map_smul, LinearMap.smul_apply]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have h3 : ∀ (x : Event) i, partialDeriv 0 (fun y => (Real.cos (wavePhase k ω y) • b) i) x
      - spatialCurl (fun y => (Real.cos (wavePhase k ω y) • u) ⨯₃ B₀) x i
      = Real.sin (wavePhase k ω x) * (ω • b - -(k ⨯₃ (u ⨯₃ B₀))) i := by
    intro x i
    rw [hcross, spatialCurl_wave (hcos x)]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [partialDeriv_zero_wave (hcos x)]
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have h4 : ∀ x : Event, spatialDiv (fun x => Real.cos (wavePhase k ω x) • b) x
      = Real.sin (wavePhase k ω x) * -(k ⬝ᵥ b) := by
    intro x
    rw [spatialDiv_wave (hcos x)]
    ring
  by_cases hk : k ≠ 0 ∨ ω ≠ 0
  swap
  · -- a constant disturbance
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ ω = 0 := by simpa [not_or] using hk
    have hθ : ∀ x, Real.sin (wavePhase 0 0 x) = 0 := fun x => by simp [wavePhase_apply]
    refine iff_of_true ⟨hc.mul contDiff_const, hw u, hw b, fun x => ?_, fun x i => ?_,
      fun x i => ?_, fun x => ?_⟩ (by simp)
    · rw [h1, hθ, zero_mul]
    · exact sub_eq_zero.1 (by rw [h2, hθ, zero_mul])
    · exact sub_eq_zero.1 (by rw [h3, hθ, zero_mul])
    · rw [h4, hθ, zero_mul]
  have hz := fun c => eq_zero_of_forall_sin_wavePhase (c := c) hk
  constructor
  · intro h
    refine ⟨sub_eq_zero.1 (hz _ fun x => ?_), funext fun i => sub_eq_zero.1 (hz _ fun x => ?_),
      funext fun i => sub_eq_zero.1 (hz _ fun x => ?_), neg_eq_zero.1 (hz _ fun x => ?_)⟩
    · rw [← h1]
      exact h.continuity x
    · rw [← Pi.sub_apply, ← h2]
      exact sub_eq_zero.2 (h.momentum x i)
    · rw [← Pi.sub_apply, ← h3]
      exact sub_eq_zero.2 (h.induction x i)
    · rw [← h4]
      exact h.div_free x
  · rintro ⟨e1, e2, e3, e4⟩
    refine ⟨hc.mul contDiff_const, hw u, hw b, fun x => ?_, fun x i => ?_, fun x i => ?_,
      fun x => ?_⟩
    · rw [h1, e1, sub_self, mul_zero]
    · exact sub_eq_zero.1 (by rw [h2, e2, sub_self, Pi.zero_apply, mul_zero])
    · exact sub_eq_zero.1 (by rw [h3, e3, sub_self, Pi.zero_apply, mul_zero])
    · rw [h4, e4, neg_zero, mul_zero]

/-- The operator `ξ ↦ (c_s² + v_A²) k (k·ξ) - (k·v_A)[k (v_A·ξ) + v_A (k·ξ) - (k·v_A) ξ]` whose
eigenvalues are the `ω²` of the waves with the wave vector `k`. -/
def mhdWaveOperator (cs : ℝ) (vA k ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ((cs ^ 2 + vA ⬝ᵥ vA) * (k ⬝ᵥ ξ)) • k
    - (k ⬝ᵥ vA) • ((vA ⬝ᵥ ξ) • k + (k ⬝ᵥ ξ) • vA - (k ⬝ᵥ vA) • ξ)

/-- The Alfvén velocity `v_A = B₀/√ρ₀`. -/
noncomputable def alfvenVelocity (ρ₀ : ℝ) (B₀ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (√ρ₀)⁻¹ • B₀

/-- The force on a fluid displaced by `ξ`, per mass. -/
theorem mhdWaveOperator_alfvenVelocity {ρ₀ : ℝ} (hρ : 0 < ρ₀) (cs : ℝ) (B₀ k ξ : Fin 3 → ℝ) :
    mhdWaveOperator cs (alfvenVelocity ρ₀ B₀) k ξ
      = (cs ^ 2 * (k ⬝ᵥ ξ)) • k + ρ₀⁻¹ • ((k ⨯₃ (k ⨯₃ (ξ ⨯₃ B₀))) ⨯₃ B₀) := by
  have hc : (√ρ₀)⁻¹ ^ 2 = ρ₀⁻¹ := by rw [inv_pow, Real.sq_sqrt hρ.le]
  funext i
  simp only [mhdWaveOperator, alfvenVelocity, ← hc]
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- **A wave with `ω ≠ 0` is described by the displacement `ξ`** of the fluid: `u = -ω ξ`,
`r = -ρ₀ k·ξ`, `b = k × (ξ × B₀)`, with `ω² ξ` given by `mhdWaveOperator`. -/
theorem solvesLinearMHD_planeWave_iff_displacement {ρ₀ ω : ℝ} (hρ : 0 < ρ₀) (hω : ω ≠ 0)
    (cs r : ℝ) (B₀ k u b : Fin 3 → ℝ) :
    SolvesLinearMHD ρ₀ cs B₀ (fun x => Real.cos (wavePhase k ω x) * r)
        (fun x => Real.cos (wavePhase k ω x) • u) (fun x => Real.cos (wavePhase k ω x) • b) ↔
      ∃ ξ : Fin 3 → ℝ, u = -(ω • ξ) ∧ r = -(ρ₀ * (k ⬝ᵥ ξ)) ∧ b = k ⨯₃ (ξ ⨯₃ B₀) ∧
        ω ^ 2 • ξ = mhdWaveOperator cs (alfvenVelocity ρ₀ B₀) k ξ := by
  have hρ0 := hρ.ne'
  rw [solvesLinearMHD_planeWave_iff]
  simp only [mhdWaveOperator_alfvenVelocity hρ]
  -- the momentum equation in terms of the displacement
  have key : ∀ ξ : Fin 3 → ℝ, (ρ₀ * ω) • -(ω • ξ)
        = (cs ^ 2 * -(ρ₀ * (k ⬝ᵥ ξ))) • k - (k ⨯₃ (k ⨯₃ (ξ ⨯₃ B₀))) ⨯₃ B₀ ↔
      ω ^ 2 • ξ = (cs ^ 2 * (k ⬝ᵥ ξ)) • k + ρ₀⁻¹ • ((k ⨯₃ (k ⨯₃ (ξ ⨯₃ B₀))) ⨯₃ B₀) := by
    intro ξ
    simp only [funext_iff, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    refine forall_congr' fun i => ?_
    constructor
    · intro h
      field_simp
      linear_combination -h
    · intro h
      field_simp at h
      linear_combination -h
  constructor
  · rintro ⟨e1, e2, e3, -⟩
    obtain ⟨ξ, rfl⟩ : ∃ ξ : Fin 3 → ℝ, u = -(ω • ξ) :=
      ⟨-(ω⁻¹ • u), by rw [smul_neg, neg_neg, smul_inv_smul₀ hω]⟩
    have hr : r = -(ρ₀ * (k ⬝ᵥ ξ)) := by
      rw [dotProduct_neg, dotProduct_smul, smul_eq_mul] at e1
      exact mul_left_cancel₀ hω (by linear_combination e1)
    have hb : b = k ⨯₃ (ξ ⨯₃ B₀) := by
      refine smul_right_injective _ hω (e3.trans ?_)
      simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, neg_neg]
    rw [hr, hb] at e2
    exact ⟨ξ, rfl, hr, hb, (key ξ).1 e2⟩
  · rintro ⟨ξ, rfl, rfl, rfl, h⟩
    refine ⟨?_, (key ξ).2 h, ?_, dot_self_cross _ _⟩
    · rw [dotProduct_neg, dotProduct_smul, smul_eq_mul]
      ring
    · simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, neg_neg]

/-- **The dispersion relation**: `mhdWaveOperator` has the eigenvalue `lam = ω²` iff `lam` is the
Alfvén value `(k·v_A)²` or a root of the magnetosonic polynomial. -/
theorem exists_mhdWaveOperator_eigenvector_iff (cs lam : ℝ) (vA k : Fin 3 → ℝ) :
    (∃ ξ ≠ 0, lam • ξ = mhdWaveOperator cs vA k ξ) ↔
      (lam - (k ⬝ᵥ vA) ^ 2)
        * (lam ^ 2 - (cs ^ 2 + vA ⬝ᵥ vA) * (k ⬝ᵥ k) * lam
          + (k ⬝ᵥ k) * (k ⬝ᵥ vA) ^ 2 * cs ^ 2) = 0 := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
    (if i = j then lam - (k ⬝ᵥ vA) ^ 2 else 0) - (cs ^ 2 + vA ⬝ᵥ vA) * k i * k j
      + (k ⬝ᵥ vA) * (k i * vA j + vA i * k j) with hM
  have hmul : ∀ ξ, M *ᵥ ξ = lam • ξ - mhdWaveOperator cs vA k ξ := by
    intro ξ
    funext i
    fin_cases i <;>
      simp [hM, mhdWaveOperator, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hdet : M.det = (lam - (k ⬝ᵥ vA) ^ 2)
      * (lam ^ 2 - (cs ^ 2 + vA ⬝ᵥ vA) * (k ⬝ᵥ k) * lam
        + (k ⬝ᵥ k) * (k ⬝ᵥ vA) ^ 2 * cs ^ 2) := by
    rw [det_fin_three]
    simp [hM, dotProduct, Fin.sum_univ_three]
    ring
  rw [← hdet, ← exists_mulVec_eq_zero_iff]
  simp only [hmul, sub_eq_zero]

/-- The square of the frequency of the **slow magnetosonic wave**. -/
noncomputable def slowFrequencySq (cs : ℝ) (vA k : Fin 3 → ℝ) : ℝ :=
  ((cs ^ 2 + vA ⬝ᵥ vA) * (k ⬝ᵥ k)
    - √(((cs ^ 2 + vA ⬝ᵥ vA) * (k ⬝ᵥ k)) ^ 2 - 4 * ((k ⬝ᵥ k) * (k ⬝ᵥ vA) ^ 2 * cs ^ 2))) / 2

/-- The square of the frequency of the **fast magnetosonic wave**. -/
noncomputable def fastFrequencySq (cs : ℝ) (vA k : Fin 3 → ℝ) : ℝ :=
  ((cs ^ 2 + vA ⬝ᵥ vA) * (k ⬝ᵥ k)
    + √(((cs ^ 2 + vA ⬝ᵥ vA) * (k ⬝ᵥ k)) ^ 2 - 4 * ((k ⬝ᵥ k) * (k ⬝ᵥ vA) ^ 2 * cs ^ 2))) / 2

private theorem dot_self_nonneg (a : Fin 3 → ℝ) : 0 ≤ a ⬝ᵥ a :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)

private theorem sq_dot_le (a b : Fin 3 → ℝ) : (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  simp only [dotProduct, ← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ a b

private theorem discriminant_nonneg (cs : ℝ) (vA k : Fin 3 → ℝ) :
    0 ≤ ((cs ^ 2 + vA ⬝ᵥ vA) * (k ⬝ᵥ k)) ^ 2
      - 4 * ((k ⬝ᵥ k) * (k ⬝ᵥ vA) ^ 2 * cs ^ 2) := by
  have h : (k ⬝ᵥ k) * (k ⬝ᵥ vA) ^ 2 * cs ^ 2
      ≤ (k ⬝ᵥ k) * ((k ⬝ᵥ k) * (vA ⬝ᵥ vA)) * cs ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sq_dot_le k vA) (dot_self_nonneg k))
      (sq_nonneg cs)
  nlinarith [sq_nonneg ((k ⬝ᵥ k) * (cs ^ 2 - vA ⬝ᵥ vA))]

/-- The magnetosonic polynomial has the roots `slowFrequencySq` and `fastFrequencySq`. -/
theorem magnetosonic_polynomial_eq (cs : ℝ) (vA k : Fin 3 → ℝ) (z : ℂ) :
    z ^ 2 - (cs ^ 2 + vA ⬝ᵥ vA : ℝ) * (k ⬝ᵥ k : ℝ) * z
        + (k ⬝ᵥ k : ℝ) * (k ⬝ᵥ vA : ℝ) ^ 2 * (cs : ℂ) ^ 2
      = (z - slowFrequencySq cs vA k) * (z - fastFrequencySq cs vA k) := by
  have hs : slowFrequencySq cs vA k + fastFrequencySq cs vA k = (cs ^ 2 + vA ⬝ᵥ vA) * (k ⬝ᵥ k) := by
    rw [slowFrequencySq, fastFrequencySq]
    ring
  have hp : slowFrequencySq cs vA k * fastFrequencySq cs vA k
      = (k ⬝ᵥ k) * (k ⬝ᵥ vA) ^ 2 * cs ^ 2 := by
    rw [slowFrequencySq, fastFrequencySq]
    linear_combination (-(1 / 4 : ℝ)) * Real.sq_sqrt (discriminant_nonneg cs vA k)
  have hs' := congrArg (fun r : ℝ => (r : ℂ)) hs
  have hp' := congrArg (fun r : ℝ => (r : ℂ)) hp
  push_cast at hs' hp' ⊢
  linear_combination z * hs' - hp'

/-- **Ordering of the three waves**: `0 ≤ slow ≤ Alfvén ≤ fast`. -/
theorem slow_le_alfven_le_fast (cs : ℝ) (vA k : Fin 3 → ℝ) :
    0 ≤ slowFrequencySq cs vA k ∧ slowFrequencySq cs vA k ≤ (k ⬝ᵥ vA) ^ 2 ∧
      (k ⬝ᵥ vA) ^ 2 ≤ fastFrequencySq cs vA k := by
  set S := (cs ^ 2 + vA ⬝ᵥ vA) * (k ⬝ᵥ k) with hS
  set Q := (k ⬝ᵥ k) * (k ⬝ᵥ vA) ^ 2 * cs ^ 2 with hQ
  have hS0 : 0 ≤ S := mul_nonneg (add_nonneg (sq_nonneg _) (dot_self_nonneg _))
    (dot_self_nonneg _)
  have hQ0 : 0 ≤ Q := mul_nonneg (mul_nonneg (dot_self_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hslow : slowFrequencySq cs vA k = (S - √(S ^ 2 - 4 * Q)) / 2 := by
    rw [slowFrequencySq]
  have hfast : fastFrequencySq cs vA k = (S + √(S ^ 2 - 4 * Q)) / 2 := by
    rw [fastFrequencySq]
  have h0 : √(S ^ 2 - 4 * Q) ≤ S := (Real.sqrt_le_left hS0).2 (by linarith)
  -- the polynomial is not positive at the Alfvén value
  have hA : (2 * (k ⬝ᵥ vA) ^ 2 - S) ^ 2 ≤ S ^ 2 - 4 * Q := by
    have h := mul_nonneg (sq_nonneg (k ⬝ᵥ vA))
      (sub_nonneg.2 ((sq_dot_le k vA).trans_eq (mul_comm _ _)))
    rw [hS, hQ]
    linear_combination 4 * h
  have h1 := Real.abs_le_sqrt hA
  rw [abs_le] at h1
  refine ⟨?_, ?_, ?_⟩
  · rw [hslow]
    linarith
  · rw [hslow]
    linarith [h1.1]
  · rw [hfast]
    linarith [h1.2]

/-- **The uniform state is stable**: every complex frequency that satisfies the dispersion relation
is real. -/
theorem im_eq_zero_of_mhd_dispersion {cs : ℝ} {vA k : Fin 3 → ℝ} {ω : ℂ}
    (h : (ω ^ 2 - (k ⬝ᵥ vA : ℝ) ^ 2)
      * ((ω ^ 2) ^ 2 - (cs ^ 2 + vA ⬝ᵥ vA : ℝ) * (k ⬝ᵥ k : ℝ) * ω ^ 2
        + (k ⬝ᵥ k : ℝ) * (k ⬝ᵥ vA : ℝ) ^ 2 * (cs : ℂ) ^ 2) = 0) : ω.im = 0 := by
  have hreal : ∀ r : ℝ, 0 ≤ r → ω ^ 2 = r → ω.im = 0 := by
    intro r hr hω
    have him := congrArg Complex.im hω
    have hre := congrArg Complex.re hω
    simp only [sq, Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re] at him hre
    rcases mul_eq_zero.1 (by linarith : ω.re * ω.im = 0) with h0 | h0
    · rw [h0, mul_zero, zero_sub] at hre
      exact mul_self_eq_zero.1
        (le_antisymm (by linarith) (mul_self_nonneg _))
    · exact h0
  obtain ⟨h1, h2, h3⟩ := slow_le_alfven_le_fast cs vA k
  rw [magnetosonic_polynomial_eq, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    sub_eq_zero] at h
  rcases h with h | h | h
  · exact hreal _ (sq_nonneg (k ⬝ᵥ vA)) (by rw [h, Complex.ofReal_pow])
  · exact hreal _ h1 h
  · exact hreal _ ((sq_nonneg _).trans h3) h

end PhysicsMath.PlasmaPhysics
