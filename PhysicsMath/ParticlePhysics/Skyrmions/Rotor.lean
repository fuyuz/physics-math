module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.RealDeriv
public import PhysicsMath.Mathematics.BoseMomentumIntegrals
public import PhysicsMath.ParticlePhysics.Skyrmions.Hedgehog

/-!
# The rotating hedgehog

For the hedgehog `U₀` a rotation in isospace is a rotation in space,
`A U₀(x) A† = U₀(R(A) x)`. A slowly rotating Skyrmion `U(t) = A(t) U₀ A(t)†`, with
`A† Ȧ = (i/2) ω·τ`, has the kinetic energy `½ Λ |ω|²` with

  `Λ = (16π/3) ∫₀^∞ r² sin² f (1 + f'² + sin² f / r²) dr`.

## Physical assumptions
Those of `Energy.lean`. The kinetic energy `∫ (|J₀|² + ∑ᵢ |J₀ × Jᵢ|²) d³x`, with `J₀` the current of
the time derivative, is an input: it is the one of the Lorentz invariant Lagrangian whose static
part is the energy of Skyrme. The rigid rotation is an ansatz (Adkins, Nappi and Witten 1983).

## Main definitions
- `isoRotation A`: the rotation `R(A)`
- `skyrmeTimeCurrent Φ t x`, `skyrmeKineticEnergy Φ t`
- `rotatingHedgehog f a`: `A U₀ A†` with `A = σ(a)`
- `angularVelocity a a'`
- `skyrmeMomentOfInertia f`: `Λ`

## Main results
- `chiralAction_self_hedgehogField`: `A U₀(x) A† = U₀(R(A) x)`
- `conjTranspose_mul_sigmaMatrix_angularVelocity`: `A†Ȧ = (i/2) ω·τ`, and
  `angularVelocity_dotProduct_self`: `|ω|² = 4 |ȧ|²`
- `skyrmeKineticEnergy_rotatingHedgehog`: the kinetic energy is `½ Λ |ω|²`

## References
- G. S. Adkins, C. R. Nappi, E. Witten, *Static properties of nucleons in the Skyrme model*,
  Nucl. Phys. B **228**, 552 (1983)
-/

@[expose] public section

open MeasureTheory Set Filter Matrix Complex PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.ChiralSymmetry
open scoped Topology ContDiff Real

namespace PhysicsMath.ParticlePhysics.Skyrmions

variable {A : Matrix (Fin 2) (Fin 2) ℂ}

/-! ### Isospin rotations -/

/-- The rotation `R(A)` of the pion fields under `U ↦ A U A†`. -/
noncomputable def isoRotation (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (chiralRotation A A).submatrix Fin.succ Fin.succ

private theorem chiralRotation_self_zero (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) :
    (∀ i, chiralRotation A A i 0 = (Pi.single 0 1 : Fin 4 → ℝ) i)
      ∧ ∀ j, chiralRotation A A 0 j = (Pi.single 0 1 : Fin 4 → ℝ) j := by
  constructor
  · intro i
    exact congrFun ((chiralAction_vacuum_iff hA hA).2 rfl) i
  · intro j
    have h := (forall_chiralAction_sigma_iff hA hA).2 rfl (Pi.single j 1)
    refine h.trans ?_
    simp only [Pi.single_apply, eq_comm]

/-- `A (σ + i π·τ) A† = σ + i (R(A) π)·τ`. -/
theorem chiralAction_self_cons (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) (c : ℝ)
    (v : Fin 3 → ℝ) : chiralAction A A (Fin.cons c v) = Fin.cons c (isoRotation A *ᵥ v) := by
  obtain ⟨hcol, hrow⟩ := chiralRotation_self_zero hA
  rw [← chiralRotation_mulVec]
  funext i
  rw [mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [hrow, Fin.succ_ne_zero]
  · simp [hcol, Fin.succ_ne_zero, isoRotation, mulVec, dotProduct]

theorem isoRotation_transpose_mul_self (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) :
    (isoRotation A)ᵀ * isoRotation A = 1 := by
  obtain ⟨-, hrow⟩ := chiralRotation_self_zero hA
  ext i j
  have h := congrFun (congrFun (chiralRotation_transpose_mul_self hA hA) i.succ) j.succ
  rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
  simp only [transpose_apply, hrow, Pi.single_eq_of_ne (Fin.succ_ne_zero i), zero_mul,
    zero_add, Matrix.one_apply, Fin.succ_inj] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact h

private theorem isoRotation_dotProduct (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ)
    (v w : Fin 3 → ℝ) : (isoRotation A *ᵥ v) ⬝ᵥ (isoRotation A *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, isoRotation_transpose_mul_self hA,
    one_mulVec]

/-- **A rotation in isospace is a rotation in space** for the hedgehog:
`A U₀(x) A† = U₀(R(A) x)`. -/
theorem chiralAction_self_hedgehogField (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) (f : ℝ → ℝ)
    (x : Fin 3 → ℝ) :
    chiralAction A A (hedgehogField f x) = hedgehogField f (isoRotation A *ᵥ x) := by
  have hr : radius (isoRotation A *ᵥ x) = radius x := by
    rw [radius, radius, radiusSq_eq_dotProduct, radiusSq_eq_dotProduct,
      isoRotation_dotProduct hA]
  rw [hedgehogField, hedgehogField, chiralAction_self_cons hA, hr, mulVec_smul]

/-! ### The currents of a rotated field -/

private theorem sigma_unique {c c' : ℝ} {y y' : Fin 3 → ℝ}
    (h : (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + I • sigmaDot y
      = (c' : ℂ) • 1 + I • sigmaDot y') : y = y' := by
  have h00 := congrArg Complex.im (congrFun (congrFun h 0) 0)
  have h01 := congrFun (congrFun h 0) 1
  have hre := congrArg Complex.re h01
  have him := congrArg Complex.im h01
  simp [sigmaDot_eq_of] at h00 hre him
  funext a
  fin_cases a
  · exact him
  · exact hre
  · exact h00

/-- The rotation acts on the coefficients in the frame by `R(A)`. -/
private theorem frame_chiralAction (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) (v w : Fin 4 → ℝ) :
    (fun a => quaternionFrame (chiralAction A A v) a ⬝ᵥ chiralAction A A w)
      = isoRotation A *ᵥ fun a => quaternionFrame v a ⬝ᵥ w := by
  have hA1 : Aᴴ * A = 1 := mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 hA).1
  have hA2 : A * Aᴴ = 1 := mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 hA).1
  have hconj : ∀ (c : ℝ) (y : Fin 3 → ℝ),
      A * ((c : ℂ) • 1 + I • sigmaDot y) * Aᴴ
        = (c : ℂ) • 1 + I • sigmaDot (isoRotation A *ᵥ y) := by
    intro c y
    have hs : ∀ (c : ℝ) (y : Fin 3 → ℝ),
        sigmaMatrix (Fin.cons c y) = (c : ℂ) • 1 + I • sigmaDot y := fun _ _ => rfl
    rw [← hs, ← hs, ← chiralAction_self_cons hA, sigmaMatrix_chiralAction hA hA]
  have h : (sigmaMatrix (chiralAction A A v))ᴴ * sigmaMatrix (chiralAction A A w)
      = A * ((sigmaMatrix v)ᴴ * sigmaMatrix w) * Aᴴ := by
    rw [sigmaMatrix_chiralAction hA hA, sigmaMatrix_chiralAction hA hA]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ A, hA1, Matrix.one_mul]
  rw [conjTranspose_sigmaMatrix_mul, conjTranspose_sigmaMatrix_mul, hconj] at h
  exact sigma_unique h

/-- The spatial current of `A U A†` is that of `U`, rotated. -/
private theorem skyrmeCurrent_rotated (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ)
    {φ : (Fin 3 → ℝ) → Fin 4 → ℝ} {x : Fin 3 → ℝ} (hφ : DifferentiableAt ℝ φ x) (i : Fin 3) :
    skyrmeCurrent (fun y => chiralAction A A (φ y)) x i
      = isoRotation A *ᵥ skyrmeCurrent φ x i := by
  have hd : partialDeriv i (fun y => chiralAction A A (φ y)) x
      = chiralAction A A (partialDeriv i φ x) := by
    simp only [← chiralRotation_mulVec]
    exact partialDeriv_mulVec hφ i
  have h := frame_chiralAction hA (φ x) (partialDeriv i φ x)
  rw [← hd] at h
  exact h

/-! ### The motion -/

/-- The current `J₀` of the time derivative of a field `Φ t x`. -/
noncomputable def skyrmeTimeCurrent (Φ : ℝ → (Fin 3 → ℝ) → Fin 4 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  fun a => quaternionFrame (Φ t x) a ⬝ᵥ deriv (fun s => Φ s x) t

/-- **The kinetic energy** `∫ (|J₀|² + ∑ᵢ |J₀ × Jᵢ|²) d³x`. It is meaningful if the density is
integrable. -/
noncomputable def skyrmeKineticEnergy (Φ : ℝ → (Fin 3 → ℝ) → Fin 4 → ℝ) (t : ℝ) : ℝ :=
  ∫ x, (skyrmeTimeCurrent Φ t x ⬝ᵥ skyrmeTimeCurrent Φ t x
    + ∑ i, (skyrmeTimeCurrent Φ t x ⨯₃ skyrmeCurrent (Φ t) x i)
      ⬝ᵥ (skyrmeTimeCurrent Φ t x ⨯₃ skyrmeCurrent (Φ t) x i))

/-- The rotating hedgehog `A(t) U₀ A(t)†` with `A = a₀ + i a⃗·τ`. -/
noncomputable def rotatingHedgehog (f : ℝ → ℝ) (a : ℝ → Fin 4 → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    Fin 4 → ℝ :=
  chiralAction (sigmaMatrix (a t)) (sigmaMatrix (a t)) (hedgehogField f x)

/-- The angular velocity of `A = σ(a)` with `ȧ = a'`. -/
def angularVelocity (a a' : Fin 4 → ℝ) : Fin 3 → ℝ :=
  (2 : ℝ) • fun i => quaternionFrame a i ⬝ᵥ a'

private theorem dotProduct_frame_self (v : Fin 4 → ℝ) :
    (fun a => quaternionFrame v a ⬝ᵥ v) = 0 := by
  funext a
  fin_cases a <;> simp [quaternionFrame, dotProduct, Fin.sum_univ_four] <;> ring

theorem sigmaMatrix_mem_specialUnitaryGroup {a : Fin 4 → ℝ} (ha : a ⬝ᵥ a = 1) :
    sigmaMatrix a ∈ specialUnitaryGroup (Fin 2) ℂ := by
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 ?_, ?_⟩
  · have h0 : sigmaDot 0 = 0 := by simp [sigmaDot]
    rw [star_eq_conjTranspose, conjTranspose_sigmaMatrix_mul, dotProduct_frame_self, ha, h0,
      smul_zero, add_zero, ofReal_one, one_smul]
  · have h : fieldSq a = 1 := by
      simpa only [fieldSq, dotProduct, ← sq] using ha
    rw [det_sigmaMatrix, h, ofReal_one]

/-- **The angular velocity**: `A†Ȧ = (i/2) ω·τ` for a unit `a` with `a·ȧ = 0`. -/
theorem conjTranspose_mul_sigmaMatrix_angularVelocity {a a' : Fin 4 → ℝ} (h : a ⬝ᵥ a' = 0) :
    (sigmaMatrix a)ᴴ * sigmaMatrix a' = (I / 2) • sigmaDot (angularVelocity a a') := by
  rw [conjTranspose_sigmaMatrix_mul, h, ofReal_zero, zero_smul, zero_add, angularVelocity,
    sigmaDot_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- `|ω|² = 4 |ȧ|²`. -/
theorem angularVelocity_dotProduct_self {a a' : Fin 4 → ℝ} (ha : a ⬝ᵥ a = 1)
    (h : a ⬝ᵥ a' = 0) : angularVelocity a a' ⬝ᵥ angularVelocity a a' = 4 * (a' ⬝ᵥ a') := by
  have hs := sum_dotProduct_quaternionFrame a a' a'
  rw [ha, h, one_mul, mul_zero, sub_zero] at hs
  rw [angularVelocity, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, dotProduct, hs]
  ring

/-- The vector `k` with `U₀† (ω·τ) U₀ - ω·τ = 4 k·τ` for `w = ω/2`. -/
private theorem conj_sub_sigmaDot (c s : ℝ) (u w : Fin 3 → ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hu : u ⬝ᵥ u = 1) :
    (sigmaMatrix (Fin.cons c (s • u)))ᴴ * (I • sigmaDot w) * sigmaMatrix (Fin.cons c (s • u))
        - I • sigmaDot w
      = I • sigmaDot ((2 : ℝ) • (-(s ^ 2) • (w - (u ⬝ᵥ w) • u) - (c * s) • (w ⨯₃ u))) := by
  have hc : (c : ℂ) ^ 2 = 1 - (s : ℂ) ^ 2 := by
    exact_mod_cast eq_sub_of_add_eq hcs
  have hu' : (u 0 : ℂ) ^ 2 = 1 - (u 1 : ℂ) ^ 2 - (u 2 : ℂ) ^ 2 := by
    have : u 0 ^ 2 = 1 - u 1 ^ 2 - u 2 ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_three] at hu
      linear_combination hu
    exact_mod_cast this
  have e : sigmaMatrix (Fin.cons c (s • u)) = (c : ℂ) • 1 + I • sigmaDot (s • u) := rfl
  have h5 : I ^ 5 = I := by rw [pow_succ, I_pow_four, one_mul]
  have h6 : I ^ 6 = -1 := by rw [pow_succ, h5, I_mul_I]
  rw [e, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one,
    conjTranspose_sigmaDot]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaDot_eq_of, Matrix.mul_apply, Fin.sum_univ_two, cross_apply, dotProduct,
      Fin.sum_univ_three, vecHead, vecTail] <;>
    ring_nf <;> simp only [I_sq, I_pow_three, I_pow_four, h5, h6, hc, hu'] <;> ring

/-- The time current of the rotating hedgehog. -/
private theorem skyrmeTimeCurrent_rotatingHedgehog {f : ℝ → ℝ} {a : ℝ → Fin 4 → ℝ} {t : ℝ}
    {a' : Fin 4 → ℝ} (ha : ∀ s, a s ⬝ᵥ a s = 1) (hd : HasDerivAt a a' t)
    (haa : a t ⬝ᵥ a' = 0) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    let c := Real.cos (f (radius x))
    let s := Real.sin (f (radius x))
    let u := (radius x)⁻¹ • x
    let w := fun i => quaternionFrame (a t) i ⬝ᵥ a'
    skyrmeTimeCurrent (rotatingHedgehog f a) t x = isoRotation (sigmaMatrix (a t))
      *ᵥ ((2 : ℝ) • (-(s ^ 2) • (w - (u ⬝ᵥ w) • u) - (c * s) • (w ⨯₃ u))) := by
  intro c s u w
  set A := sigmaMatrix (a t) with hAdef
  set A' := sigmaMatrix a' with hA'def
  set ψ := hedgehogField f x with hψ
  set U := sigmaMatrix ψ with hUdef
  have hA : ∀ s, sigmaMatrix (a s) ∈ specialUnitaryGroup (Fin 2) ℂ := fun s =>
    sigmaMatrix_mem_specialUnitaryGroup (ha s)
  have hu : u ⬝ᵥ u = 1 := by
    have := (radius_pos hx).ne'
    simp only [u]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← radiusSq_eq_dotProduct,
      ← radius_sq]
    field_simp
  have hψc : ψ = Fin.cons c (s • u) := by
    rw [hψ, hedgehogField, smul_smul, ← div_eq_mul_inv]
  have hψ1 : ψ ⬝ᵥ ψ = 1 := by
    rw [hψc]
    have h : (Fin.cons c (s • u) : Fin 4 → ℝ) ⬝ᵥ Fin.cons c (s • u) = c ^ 2 + s ^ 2 * (u ⬝ᵥ u) := by
      simp [dotProduct, Fin.sum_univ_succ (n := 3), sq, Finset.mul_sum, mul_mul_mul_comm]
    rw [h, hu, mul_one, Real.cos_sq_add_sin_sq]
  -- the field and its time derivative
  set Φ : ℝ → Fin 4 → ℝ := fun s => chiralAction (sigmaMatrix (a s)) (sigmaMatrix (a s)) ψ
    with hΦ
  have hent : ∀ (v : ℝ → Fin 4 → ℝ) (v' : Fin 4 → ℝ), HasDerivAt v v' t → ∀ i j,
      HasDerivAt (fun s => sigmaMatrix (v s) i j) (sigmaMatrix v' i j) t := by
    intro v v' hv i j
    let L : (Fin 4 → ℝ) →ₗ[ℝ] ℂ :=
      { toFun := fun v => sigmaMatrix v i j
        map_add' := fun v w => by simp [sigmaMatrix_add]
        map_smul' := fun c v => by simp [sigmaMatrix_smul] }
    exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t hv
  have hΦm : ∀ s, sigmaMatrix (Φ s) = sigmaMatrix (a s) * U * (sigmaMatrix (a s))ᴴ :=
    fun s => sigmaMatrix_chiralAction (hA s) (hA s) ψ
  have hprod : ∀ i j, HasDerivAt (fun s => sigmaMatrix (Φ s) i j)
      ((A' * U * Aᴴ + A * U * A'ᴴ) i j) t := by
    intro i j
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
      (HasDerivAt.fun_sum (u := Finset.univ) fun l (_ : l ∈ Finset.univ) =>
        (hent a a' hd i l).mul_const (U l k)).fun_mul (hent a a' hd j k).star
    have e : (fun s => sigmaMatrix (Φ s) i j) = fun s =>
        ∑ k, (∑ l, sigmaMatrix (a s) i l * U l k) * star (sigmaMatrix (a s) j k) := by
      funext s
      rw [hΦm]
      simp only [Matrix.mul_apply, conjTranspose_apply]
    rw [e]
    refine h.congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_add_distrib,
      ← hAdef, ← hA'def]
  have hΦd : DifferentiableAt ℝ Φ t := by
    refine differentiableAt_pi.2 fun k => ?_
    have hre : ∀ i j, DifferentiableAt ℝ (fun s => (sigmaMatrix (Φ s) i j).re) t := fun i j =>
      (reCLM.hasFDerivAt.comp_hasDerivAt t (hprod i j)).differentiableAt
    have him : ∀ i j, DifferentiableAt ℝ (fun s => (sigmaMatrix (Φ s) i j).im) t := fun i j =>
      (imCLM.hasFDerivAt.comp_hasDerivAt t (hprod i j)).differentiableAt
    have e : (fun s => Φ s k) = fun s => fieldOfMatrix (sigmaMatrix (Φ s)) k := by
      funext s
      rw [fieldOfMatrix_sigmaMatrix]
    rw [e]
    fin_cases k
    · exact hre 0 0
    · exact him 0 1
    · exact hre 0 1
    · exact him 0 0
  have hD : sigmaMatrix (deriv Φ t) = A' * U * Aᴴ + A * U * A'ᴴ :=
    Matrix.ext fun i j => (hent Φ _ hΦd.hasDerivAt i j).unique (hprod i j)
  -- the product `U†U̇`
  have hA1 : Aᴴ * A = 1 :=
    mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (hA t)).1
  have hU1 : Uᴴ * U = 1 :=
    mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1
      (sigmaMatrix_mem_specialUnitaryGroup hψ1)).1
  have hX : Aᴴ * A' = I • sigmaDot w := by
    rw [conjTranspose_sigmaMatrix_mul, haa, ofReal_zero, zero_smul, zero_add]
  have hX' : A'ᴴ * A = -(I • sigmaDot w) := by
    have h := congrArg conjTranspose hX
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul,
      conjTranspose_sigmaDot] at h
    rw [h, Complex.star_def, conj_I, neg_smul]
  have hkey : (sigmaMatrix (Φ t))ᴴ * sigmaMatrix (deriv Φ t)
      = A * (Uᴴ * (I • sigmaDot w) * U - I • sigmaDot w) * Aᴴ := by
    have hA2 : A * Aᴴ = 1 :=
      mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 (hA t)).1
    have h1 : A * Uᴴ * Aᴴ * (A' * U * Aᴴ) = A * (Uᴴ * (Aᴴ * A') * U) * Aᴴ := by
      simp only [Matrix.mul_assoc]
    have h2 : A * Uᴴ * Aᴴ * (A * U * A'ᴴ) = A * (A'ᴴ * A) * Aᴴ := by
      have : A * Uᴴ * Aᴴ * (A * U * A'ᴴ) = A * (Uᴴ * ((Aᴴ * A) * (U * A'ᴴ))) := by
        simp only [Matrix.mul_assoc]
      rw [this, hA1, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ, hU1, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.mul_assoc, hA2, Matrix.mul_one]
    have e : (A * U * Aᴴ)ᴴ = A * Uᴴ * Aᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hΦm, ← hAdef, e, hD, Matrix.mul_add, h1, h2, hX, hX', sub_eq_add_neg, Matrix.mul_add,
      Matrix.add_mul]
  set k := (2 : ℝ) • (-(s ^ 2) • (w - (u ⬝ᵥ w) • u) - (c * s) • (w ⨯₃ u)) with hk
  have hconj : A * (I • sigmaDot k) * Aᴴ = I • sigmaDot (isoRotation A *ᵥ k) := by
    have hs : ∀ y : Fin 3 → ℝ, sigmaMatrix (Fin.cons 0 y) = I • sigmaDot y := by
      intro y
      change ((0 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + I • sigmaDot y = _
      rw [ofReal_zero, zero_smul, zero_add]
    rw [← hs, ← hs, ← chiralAction_self_cons (hA t), sigmaMatrix_chiralAction (hA t) (hA t)]
  rw [show Uᴴ * (I • sigmaDot w) * U - I • sigmaDot w = I • sigmaDot k by
      rw [hUdef, hψc]
      exact conj_sub_sigmaDot c s u w (Real.cos_sq_add_sin_sq _) hu,
    hconj, conjTranspose_sigmaMatrix_mul] at hkey
  have h0 : ((0 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + I • sigmaDot (isoRotation A *ᵥ k)
      = I • sigmaDot (isoRotation A *ᵥ k) := by
    rw [ofReal_zero, zero_smul, zero_add]
  exact sigma_unique (hkey.trans h0.symm)

/-! ### The moment of inertia -/

/-- The moment of inertia `Λ = (16π/3) ∫₀^∞ r² sin² f (1 + f'² + sin² f / r²) dr`. -/
noncomputable def skyrmeMomentOfInertia (f : ℝ → ℝ) : ℝ :=
  16 * π / 3 * ∫ r in Ioi (0 : ℝ),
    r ^ 2 * (Real.sin (f r) ^ 2 * (1 + deriv f r ^ 2 + Real.sin (f r) ^ 2 / r ^ 2))

/-- **The kinetic energy of the rotating hedgehog** is `½ Λ |ω|²`. -/
theorem skyrmeKineticEnergy_rotatingHedgehog {f : ℝ → ℝ} {a : ℝ → Fin 4 → ℝ} {t : ℝ}
    {a' : Fin 4 → ℝ} (hf : ∀ r, 0 < r → DifferentiableAt ℝ f r) (ha : ∀ s, a s ⬝ᵥ a s = 1)
    (hd : HasDerivAt a a' t)
    (hi : IntegrableOn (fun r => r ^ 2
      * (Real.sin (f r) ^ 2 * (1 + deriv f r ^ 2 + Real.sin (f r) ^ 2 / r ^ 2))) (Ioi 0)) :
    skyrmeKineticEnergy (rotatingHedgehog f a) t = skyrmeMomentOfInertia f / 2
      * (angularVelocity (a t) a' ⬝ᵥ angularVelocity (a t) a') := by
  -- `a · ȧ = 0`
  have haa : a t ⬝ᵥ a' = 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
      (hasDerivAt_pi.1 hd k).fun_mul (hasDerivAt_pi.1 hd k)
    have e : (fun s => ∑ k, a s k * a s k) = fun _ => 1 := funext ha
    rw [e] at h
    have h2 := h.unique (hasDerivAt_const t 1)
    simp only [mul_comm (a' _), Finset.sum_add_distrib] at h2
    rw [dotProduct]
    linarith
  set Ω := angularVelocity (a t) a' with hΩ
  set g : ℝ → ℝ := fun r => Real.sin (f r) ^ 2 * (1 + deriv f r ^ 2 + Real.sin (f r) ^ 2 / r ^ 2)
    with hg
  -- the density
  have hdens : ∀ x : Fin 3 → ℝ, x ≠ 0 →
      (skyrmeTimeCurrent (rotatingHedgehog f a) t x ⬝ᵥ skyrmeTimeCurrent (rotatingHedgehog f a) t x
        + ∑ i, (skyrmeTimeCurrent (rotatingHedgehog f a) t x
            ⨯₃ skyrmeCurrent (rotatingHedgehog f a t) x i)
          ⬝ᵥ (skyrmeTimeCurrent (rotatingHedgehog f a) t x
            ⨯₃ skyrmeCurrent (rotatingHedgehog f a t) x i))
        = (Ω ⬝ᵥ Ω) * g (radius x)
          - ∑ i, ∑ j, Ω i * Ω j * (x i * x j * (g (radius x) / radius x ^ 2)) := by
    intro x hx
    have hr := (radius_pos hx).ne'
    have hA := sigmaMatrix_mem_specialUnitaryGroup (ha t)
    have hfx := hf _ (radius_pos hx)
    set c := Real.cos (f (radius x)) with hc
    set s := Real.sin (f (radius x)) with hs
    set u := (radius x)⁻¹ • x with hudef
    set w := fun i => quaternionFrame (a t) i ⬝ᵥ a' with hw
    have hu : u ⬝ᵥ u = 1 := by
      rw [hudef, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← radiusSq_eq_dotProduct, ← radius_sq]
      field_simp
    have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    set k := (2 : ℝ) • (-(s ^ 2) • (w - (u ⬝ᵥ w) • u) - (c * s) • (w ⨯₃ u)) with hk
    have hJ0 : skyrmeTimeCurrent (rotatingHedgehog f a) t x
        = isoRotation (sigmaMatrix (a t)) *ᵥ k :=
      skyrmeTimeCurrent_rotatingHedgehog ha hd haa hx
    have hφd : DifferentiableAt ℝ (hedgehogField f) x :=
      differentiableAt_hedgehogField hx hfx
    have hJ : ∀ i, skyrmeCurrent (rotatingHedgehog f a t) x i
        = isoRotation (sigmaMatrix (a t)) *ᵥ skyrmeCurrent (hedgehogField f) x i :=
      fun i => skyrmeCurrent_rotated hA hφd i
    have hinv : ∀ p q : Fin 3 → ℝ,
        ((isoRotation (sigmaMatrix (a t)) *ᵥ p) ⨯₃ (isoRotation (sigmaMatrix (a t)) *ᵥ q))
          ⬝ᵥ ((isoRotation (sigmaMatrix (a t)) *ᵥ p) ⨯₃ (isoRotation (sigmaMatrix (a t)) *ᵥ q))
        = (p ⨯₃ q) ⬝ᵥ (p ⨯₃ q) := by
      intro p q
      simp only [cross_dot_cross, isoRotation_dotProduct hA]
    have hku : u ⬝ᵥ k = 0 := by
      have h1 : u ⬝ᵥ (w ⨯₃ u) = 0 := dot_cross_self _ _
      rw [hk, dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_sub,
        dotProduct_smul, hu, h1]
      simp
    have hkk : k ⬝ᵥ k = s ^ 2 * (Ω ⬝ᵥ Ω - (u ⬝ᵥ Ω) ^ 2) := by
      have hΩw : Ω = (2 : ℝ) • w := rfl
      have hu1 : u 0 ^ 2 = 1 - u 1 ^ 2 - u 2 ^ 2 := by
        simp only [dotProduct, Fin.sum_univ_three] at hu
        linear_combination hu
      have hc2 : c ^ 2 = 1 - s ^ 2 := eq_sub_of_add_eq hcs
      rw [hk, hΩw]
      simp [cross_apply, dotProduct, Fin.sum_univ_three, vecHead, vecTail]
      ring_nf
      simp only [hc2, show u 0 ^ 4 = (u 0 ^ 2) ^ 2 by ring,
        show u 0 ^ 3 = u 0 ^ 2 * u 0 by ring, hu1]
      ring
    have hb : (c * s / radius x) ^ 2 + (s ^ 2 / radius x) ^ 2 = (s / radius x) ^ 2 := by
      field_simp
      linear_combination s ^ 2 * hcs
    rw [hJ0, isoRotation_dotProduct hA]
    simp only [hJ, hinv]
    rw [skyrmeCurrent_hedgehogField hx hfx, ← hc, ← hs, ← hudef,
      sum_cross_axialMatrix_sq hu hku, hkk]
    have hsum : ∑ i, ∑ j, Ω i * Ω j * (x i * x j * (g (radius x) / radius x ^ 2))
        = (u ⬝ᵥ Ω) ^ 2 * g (radius x) := by
      rw [hudef]
      simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
      ring
    have hgx : g (radius x) = s ^ 2 * (1 + deriv f (radius x) ^ 2 + (s / radius x) ^ 2) := by
      rw [div_pow]
    rw [hsum, add_assoc (deriv f (radius x) ^ 2), hb, hgx]
    ring
  -- the integrals
  have hg4 : IntegrableOn (fun r => r ^ 4 * (g r / r ^ 2)) (Ioi 0) := by
    refine hi.congr_fun (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
    have := hr.ne'
    simp only [hg]
    field_simp
  have hG : Integrable fun x : Fin 3 → ℝ => g (radius x) :=
    integrable_comp_radius_fin_three (w := g) hi
  have hint := fun i j => integral_apply_mul_apply_mul_radius (f := fun r => g r / r ^ 2) hg4 i j
  have hrr : ∫ p : Fin 3 → ℝ, radius p ^ 2 * (g (radius p) / radius p ^ 2)
      = ∫ p : Fin 3 → ℝ, g (radius p) := by
    refine integral_congr_ae ((ae_iff.2 (measure_mono_null (t := {0}) (fun x hx => ?_)
      (measure_singleton 0))))
    by_contra h0
    exact hx (mul_div_cancel₀ _ (pow_ne_zero 2 (radius_pos h0).ne'))
  have hTi : ∀ i, Integrable fun x : Fin 3 → ℝ =>
      ∑ j, Ω i * Ω j * (x i * x j * (g (radius x) / radius x ^ 2)) := fun i =>
    integrable_finsetSum _ fun j _ => (hint i j).1.const_mul _
  have hrad : ∫ p : Fin 3 → ℝ, g (radius p)
      = 4 * π * ∫ r in Ioi (0 : ℝ), r ^ 2 * g r := by
    rw [integral_comp_radius_fin_three g]
    simp only [smul_eq_mul]
  have hsum : ∫ x : Fin 3 → ℝ, ∑ i, ∑ j, Ω i * Ω j * (x i * x j * (g (radius x) / radius x ^ 2))
      = (Ω ⬝ᵥ Ω) * (∫ p : Fin 3 → ℝ, g (radius p)) / 3 := by
    rw [integral_finsetSum _ fun i _ => hTi i]
    have h : ∀ i, ∫ x : Fin 3 → ℝ, ∑ j, Ω i * Ω j * (x i * x j * (g (radius x) / radius x ^ 2))
        = Ω i * Ω i * ((∫ p : Fin 3 → ℝ, g (radius p)) / 3) := by
      intro i
      rw [integral_finsetSum _ fun j _ => (hint i j).1.const_mul _]
      simp only [integral_const_mul, (hint i _).2, hrr, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    simp only [h, ← Finset.sum_mul, dotProduct]
    ring
  rw [skyrmeKineticEnergy, integral_congr_ae (g := fun x => (Ω ⬝ᵥ Ω) * g (radius x)
      - ∑ i, ∑ j, Ω i * Ω j * (x i * x j * (g (radius x) / radius x ^ 2)))
    ((ae_iff.2 (measure_mono_null (t := {0}) (fun x hx => not_not.1 fun h0 => hx (hdens x h0))
      (measure_singleton 0))))]
  rw [integral_sub (hG.const_mul _) (integrable_finsetSum _ fun i _ => hTi i), integral_const_mul,
    hsum, hrad, skyrmeMomentOfInertia]
  ring

end PhysicsMath.ParticlePhysics.Skyrmions
