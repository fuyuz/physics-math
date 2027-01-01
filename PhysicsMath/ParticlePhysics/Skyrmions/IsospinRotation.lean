module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.RealDeriv
public import PhysicsMath.ParticlePhysics.Skyrmions.Hedgehog

/-!
# Isospin rotations of the hedgehog

For the hedgehog `U₀` a rotation in isospace is a rotation in space,
`A U₀(x) A† = U₀(R(A) x)`. This file computes the currents of a slowly rotating Skyrmion
`U(t) = A(t) U₀ A(t)†`, with `A† Ȧ = (i/2) ω·τ`.

## Physical assumptions
Those of `Energy.lean`. The kinetic energy `∫ (|J₀|² + ∑ᵢ |J₀ × Jᵢ|²) d³x`, with `J₀` the current of
the time derivative, is an input: it is the one of the Lorentz invariant Lagrangian whose static
part is the energy of Skyrme. The rigid rotation is an ansatz (Adkins, Nappi and Witten 1983).

## Main definitions
- `isoRotation A`: the rotation `R(A)`
- `skyrmeTimeCurrent Φ t x`, `skyrmeKineticEnergy Φ t`
- `rotatingHedgehog f a`: `A U₀ A†` with `A = σ(a)`
- `angularVelocity a a'`

## Main results
- `chiralAction_self_hedgehogField`: `A U₀(x) A† = U₀(R(A) x)`, and
  `isoRotation_transpose_mul_self`, `det_isoRotation`: `R(A)` is a rotation
- `conjTranspose_mul_sigmaMatrix_angularVelocity`: `A†Ȧ = (i/2) ω·τ`, and
  `angularVelocity_dotProduct_self`: `|ω|² = 4 |ȧ|²`
- `skyrmeCurrent_rotated`, `skyrmeTimeCurrent_rotatingHedgehog`: the currents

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

/-- `R(A)` is a rotation: its determinant is `1`. -/
theorem det_isoRotation (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) : (isoRotation A).det = 1 := by
  obtain ⟨-, hrow⟩ := chiralRotation_self_zero hA
  have h := det_chiralRotation hA hA
  rw [det_succ_row_zero, Fin.sum_univ_succ] at h
  simpa [hrow, Fin.succ_ne_zero, isoRotation] using h

theorem isoRotation_dotProduct (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ)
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

/-- `A (c 1 + i y·τ) A† = c 1 + i (R(A) y)·τ`. -/
private theorem conj_sigma (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) (c : ℝ) (y : Fin 3 → ℝ) :
    A * ((c : ℂ) • 1 + I • sigmaDot y) * Aᴴ = (c : ℂ) • 1 + I • sigmaDot (isoRotation A *ᵥ y) := by
  have hs : ∀ (c : ℝ) (y : Fin 3 → ℝ),
      sigmaMatrix (Fin.cons c y) = (c : ℂ) • 1 + I • sigmaDot y := fun _ _ => rfl
  rw [← hs, ← hs, ← chiralAction_self_cons hA, sigmaMatrix_chiralAction hA hA]

/-- The same for the part without `1`. -/
private theorem conj_I_smul_sigmaDot (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) (y : Fin 3 → ℝ) :
    A * (I • sigmaDot y) * Aᴴ = I • sigmaDot (isoRotation A *ᵥ y) := by
  simpa only [ofReal_zero, zero_smul, zero_add] using conj_sigma hA 0 y

/-- The rotation acts on the coefficients in the frame by `R(A)`. -/
private theorem frame_chiralAction (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ) (v w : Fin 4 → ℝ) :
    (fun a => quaternionFrame (chiralAction A A v) a ⬝ᵥ chiralAction A A w)
      = isoRotation A *ᵥ fun a => quaternionFrame v a ⬝ᵥ w := by
  have hA1 : Aᴴ * A = 1 := mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 hA).1
  have h : (sigmaMatrix (chiralAction A A v))ᴴ * sigmaMatrix (chiralAction A A w)
      = A * ((sigmaMatrix v)ᴴ * sigmaMatrix w) * Aᴴ := by
    rw [sigmaMatrix_chiralAction hA hA, sigmaMatrix_chiralAction hA hA]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ A, hA1, Matrix.one_mul]
  rw [conjTranspose_sigmaMatrix_mul, conjTranspose_sigmaMatrix_mul, conj_sigma hA] at h
  exact sigma_unique h

/-- The spatial current of `A U A†` is that of `U`, rotated. -/
theorem skyrmeCurrent_rotated (hA : A ∈ specialUnitaryGroup (Fin 2) ℂ)
    {φ : (Fin 3 → ℝ) → Fin 4 → ℝ} {x : Fin 3 → ℝ} (hφ : DifferentiableAt ℝ φ x) (i : Fin 3) :
    skyrmeCurrent (fun y => chiralAction A A (φ y)) x i
      = isoRotation A *ᵥ skyrmeCurrent φ x i := by
  have hd : partialDeriv i (fun y => chiralAction A A (φ y)) x
      = chiralAction A A (partialDeriv i φ x) := by
    simp only [← chiralRotation_mulVec]
    exact partialDeriv_matrix_mulVec _ hφ i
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

/-- The derivative of the elements of `σ + i π·τ`. -/
private theorem hasDerivAt_sigmaMatrix_apply {v : ℝ → Fin 4 → ℝ} {v' : Fin 4 → ℝ} {t : ℝ}
    (hv : HasDerivAt v v' t) (i j : Fin 2) :
    HasDerivAt (fun s => sigmaMatrix (v s) i j) (sigmaMatrix v' i j) t :=
  (sigmaMatrixEntry i j).hasFDerivAt.comp_hasDerivAt t hv

/-- The time derivative of `A(t) U A(t)†` is `Ȧ U A† + A U Ȧ†`, in the four fields. -/
private theorem sigmaMatrix_deriv_chiralAction {a : ℝ → Fin 4 → ℝ} {a' : Fin 4 → ℝ} {t : ℝ}
    (ha : ∀ s, sigmaMatrix (a s) ∈ specialUnitaryGroup (Fin 2) ℂ) (hd : HasDerivAt a a' t)
    (ψ : Fin 4 → ℝ) :
    sigmaMatrix (deriv (fun s => chiralAction (sigmaMatrix (a s)) (sigmaMatrix (a s)) ψ) t)
      = sigmaMatrix a' * sigmaMatrix ψ * (sigmaMatrix (a t))ᴴ
        + sigmaMatrix (a t) * sigmaMatrix ψ * (sigmaMatrix a')ᴴ := by
  set Φ : ℝ → Fin 4 → ℝ := fun s => chiralAction (sigmaMatrix (a s)) (sigmaMatrix (a s)) ψ
    with hΦ
  have hprod : ∀ i j, HasDerivAt (fun s => sigmaMatrix (Φ s) i j)
      ((sigmaMatrix a' * sigmaMatrix ψ * (sigmaMatrix (a t))ᴴ
        + sigmaMatrix (a t) * sigmaMatrix ψ * (sigmaMatrix a')ᴴ) i j) t := by
    intro i j
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
      (HasDerivAt.fun_sum (u := Finset.univ) fun l (_ : l ∈ Finset.univ) =>
        (hasDerivAt_sigmaMatrix_apply hd i l).mul_const (sigmaMatrix ψ l k)).fun_mul
          (hasDerivAt_sigmaMatrix_apply hd j k).star
    have e : (fun s => sigmaMatrix (Φ s) i j) = fun s =>
        ∑ k, (∑ l, sigmaMatrix (a s) i l * sigmaMatrix ψ l k)
          * star (sigmaMatrix (a s) j k) := by
      funext s
      rw [hΦ, sigmaMatrix_chiralAction (ha s) (ha s)]
      simp only [Matrix.mul_apply, conjTranspose_apply]
    rw [e]
    refine h.congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_add_distrib]
  have hΦd : DifferentiableAt ℝ Φ t := by
    have hre : ∀ i j, DifferentiableAt ℝ (fun s => (sigmaMatrix (Φ s) i j).re) t := fun i j =>
      (reCLM.hasFDerivAt.comp_hasDerivAt t (hprod i j)).differentiableAt
    have him : ∀ i j, DifferentiableAt ℝ (fun s => (sigmaMatrix (Φ s) i j).im) t := fun i j =>
      (imCLM.hasFDerivAt.comp_hasDerivAt t (hprod i j)).differentiableAt
    refine differentiableAt_pi.2 fun k => ?_
    have e : (fun s => Φ s k) = fun s => fieldOfMatrix (sigmaMatrix (Φ s)) k := by
      funext s
      rw [fieldOfMatrix_sigmaMatrix]
    rw [e]
    fin_cases k
    · exact hre 0 0
    · exact him 0 1
    · exact hre 0 1
    · exact him 0 0
  exact Matrix.ext fun i j =>
    (hasDerivAt_sigmaMatrix_apply hΦd.hasDerivAt i j).unique (hprod i j)

/-- For unitary `A`, `U`: `(A U A†)† (A' U A† + A U A'†) = A (U† (A†A') U + A'†A) A†`. -/
private theorem conjTranspose_conj_mul_deriv {A A' U : Matrix (Fin 2) (Fin 2) ℂ}
    (hA1 : Aᴴ * A = 1) (hA2 : A * Aᴴ = 1) (hU1 : Uᴴ * U = 1) :
    (A * U * Aᴴ)ᴴ * (A' * U * Aᴴ + A * U * A'ᴴ)
      = A * (Uᴴ * (Aᴴ * A') * U + A'ᴴ * A) * Aᴴ := by
  have h1 : A * Uᴴ * Aᴴ * (A' * U * Aᴴ) = A * (Uᴴ * (Aᴴ * A') * U) * Aᴴ := by
    simp only [Matrix.mul_assoc]
  have h2 : A * Uᴴ * Aᴴ * (A * U * A'ᴴ) = A * (A'ᴴ * A) * Aᴴ := by
    have : A * Uᴴ * Aᴴ * (A * U * A'ᴴ) = A * (Uᴴ * ((Aᴴ * A) * (U * A'ᴴ))) := by
      simp only [Matrix.mul_assoc]
    rw [this, hA1, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ, hU1, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, hA2, Matrix.mul_one]
  have e : (A * U * Aᴴ)ᴴ = A * Uᴴ * Aᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e, Matrix.mul_add, h1, h2, Matrix.mul_add, Matrix.add_mul]

/-- The time current of the rotating hedgehog. -/
theorem skyrmeTimeCurrent_rotatingHedgehog {f : ℝ → ℝ} {a : ℝ → Fin 4 → ℝ} {t : ℝ}
    {a' : Fin 4 → ℝ} (ha : ∀ s, a s ⬝ᵥ a s = 1) (hd : HasDerivAt a a' t)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    let c := Real.cos (f (radius x))
    let s := Real.sin (f (radius x))
    let u := (radius x)⁻¹ • x
    let w := fun i => quaternionFrame (a t) i ⬝ᵥ a'
    skyrmeTimeCurrent (rotatingHedgehog f a) t x = isoRotation (sigmaMatrix (a t))
      *ᵥ ((2 : ℝ) • (-(s ^ 2) • (w - (u ⬝ᵥ w) • u) - (c * s) • (w ⨯₃ u))) := by
  intro c s u w
  have haa : a t ⬝ᵥ a' = 0 := dotProduct_deriv_eq_zero hd ha
  have hA : ∀ s, sigmaMatrix (a s) ∈ specialUnitaryGroup (Fin 2) ℂ := fun s =>
    sigmaMatrix_mem_specialUnitaryGroup (ha s)
  have hu : u ⬝ᵥ u = 1 := dotProduct_self_inv_radius_smul hx
  set ψ := hedgehogField f x with hψ
  have hψc : ψ = Fin.cons c (s • u) := by
    rw [hψ, hedgehogField, smul_smul, ← div_eq_mul_inv]
  have hψ1 : ψ ⬝ᵥ ψ = 1 := by
    have h : (Fin.cons c (s • u) : Fin 4 → ℝ) ⬝ᵥ Fin.cons c (s • u)
        = c * c + (s • u) ⬝ᵥ (s • u) := cons_dotProduct_cons _ _ _ _
    rw [hψc, h, smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul, mul_one, ← sq,
      ← sq, Real.cos_sq_add_sin_sq]
  -- the product `U†U̇`
  have hA1 : (sigmaMatrix (a t))ᴴ * sigmaMatrix (a t) = 1 :=
    mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (hA t)).1
  have hA2 : sigmaMatrix (a t) * (sigmaMatrix (a t))ᴴ = 1 :=
    mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 (hA t)).1
  have hU1 : (sigmaMatrix ψ)ᴴ * sigmaMatrix ψ = 1 :=
    mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1
      (sigmaMatrix_mem_specialUnitaryGroup hψ1)).1
  have hX : (sigmaMatrix (a t))ᴴ * sigmaMatrix a' = I • sigmaDot w := by
    rw [conjTranspose_sigmaMatrix_mul, haa, ofReal_zero, zero_smul, zero_add]
  have hX' : (sigmaMatrix a')ᴴ * sigmaMatrix (a t) = -(I • sigmaDot w) := by
    have h := congrArg conjTranspose hX
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul,
      conjTranspose_sigmaDot] at h
    rw [h, Complex.star_def, conj_I, neg_smul]
  set k := (2 : ℝ) • (-(s ^ 2) • (w - (u ⬝ᵥ w) • u) - (c * s) • (w ⨯₃ u)) with hk
  have hrot : (sigmaMatrix ψ)ᴴ * (I • sigmaDot w) * sigmaMatrix ψ - I • sigmaDot w
      = I • sigmaDot k := by
    rw [hψc]
    exact conj_sub_sigmaDot c s u w (Real.cos_sq_add_sin_sq _) hu
  set Φ : ℝ → Fin 4 → ℝ := fun s => chiralAction (sigmaMatrix (a s)) (sigmaMatrix (a s)) ψ
    with hΦ
  have hkey : (sigmaMatrix (Φ t))ᴴ * sigmaMatrix (deriv Φ t)
      = I • sigmaDot (isoRotation (sigmaMatrix (a t)) *ᵥ k) := by
    rw [hΦ, sigmaMatrix_deriv_chiralAction hA hd, sigmaMatrix_chiralAction (hA t) (hA t),
      conjTranspose_conj_mul_deriv hA1 hA2 hU1, hX, hX', ← sub_eq_add_neg, hrot,
      conj_I_smul_sigmaDot (hA t)]
  rw [conjTranspose_sigmaMatrix_mul] at hkey
  have h0 : ((0 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      + I • sigmaDot (isoRotation (sigmaMatrix (a t)) *ᵥ k)
      = I • sigmaDot (isoRotation (sigmaMatrix (a t)) *ᵥ k) := by
    rw [ofReal_zero, zero_smul, zero_add]
  exact sigma_unique (hkey.trans h0.symm)

end PhysicsMath.ParticlePhysics.Skyrmions
