module

public import PhysicsMath.Optics.NegativeRefraction.Interface

/-!
# The flat lens: a slab with `ε = μ = -1`

A slab `0 ≤ z ≤ d` with `ε = μ = -1` in vacuum brings the rays from a point at the distance `a < d`
in front of it together once inside and once at the distance `d - a` behind it (Veselago). Pendry:
also the decaying waves `e^{-κz}` pass without reflection; they grow as `e^{κz}` inside, so that
every Fourier component of the field in the source plane appears again in the image plane.

## Physical assumptions
Those of `NegativeRefraction/Interface.lean`: `ε = μ = -1` at one frequency. The idealization
leaves out **losses and dispersion**. They limit the resolution of any real slab: the waves with a
large transverse wave number are amplified by `e^{κd}` here, without bound.

One component with the transverse wave number `q` is treated, with `q² + β² = ω²`; `β` is the
normal wave number, real for a propagating wave and `iκ` for a decaying one. Behind the slab there
is only the wave that goes on in the direction `β`; this is the radiation condition.

Not covered: a source and its field as a superposition of components.

## Main results
- `slab_iff`: the conditions at both faces have exactly one solution, without reflection
- `slab_image`: the field behind at `z = 2d - a` equals the incident field at `z = -a`
- `slab_amplification`: a decaying wave is amplified by `e^{κd}` across the slab
- `slabRay_eq_zero`: the two points where the rays meet

## References
- V. G. Veselago, *The electrodynamics of substances with simultaneously negative values of ε
  and μ*, Sov. Phys. Usp. **10**, 509 (1968)
- J. B. Pendry, *Negative Refraction Makes a Perfect Lens*, Phys. Rev. Lett. **85**, 3966 (2000)
-/

@[expose] public section

open Complex PhysicsMath.SpaceTime.Minkowski PhysicsMath.Optics.Interfaces

namespace PhysicsMath.Optics.NegativeRefraction

/-! ### Rays -/

/-- A ray from the source at the distance `a` in front of the slab, with the slope `s` outside and
`-s` inside, as `ε = μ = -1` refracts it. -/
noncomputable def slabRay (a d s z : ℝ) : ℝ :=
  if z ≤ 0 then s * (z + a) else if z ≤ d then s * (a - z) else s * (a - d) + s * (z - d)

/-- **All rays meet again** inside at `z = a` and behind the slab at `z = 2d - a`. -/
theorem slabRay_eq_zero {a d : ℝ} (ha : 0 < a) (had : a < d) (s : ℝ) :
    slabRay a d s (-a) = 0 ∧ slabRay a d s a = 0 ∧ slabRay a d s (2 * d - a) = 0 := by
  have h1 : -a ≤ 0 := by linarith
  have h2 : ¬a ≤ 0 := by linarith
  have h3 : a ≤ d := had.le
  have h4 : ¬2 * d - a ≤ 0 := by linarith
  have h5 : ¬2 * d - a ≤ d := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [slabRay, ite_eq_left h1, neg_add_cancel, mul_zero]
  · rw [slabRay, ite_eq_right h2, ite_eq_left h3, sub_self, mul_zero]
  · rw [slabRay, ite_eq_right h4, ite_eq_right h5]
    ring

/-! ### Waves -/

/-- The plane wave with the wave vector `(q, 0, k)` and the amplitudes `A = E_y`, `B = H_y`:
its electric field. -/
noncomputable def componentE (ε ω q : ℝ) (k A B : ℂ) : VectorField ℂ :=
  planeWave ![(q : ℂ), 0, k] ω (waveE ε ω q k A B)

/-- The field `B` of this wave. -/
noncomputable def componentB (μ ω q : ℝ) (k A B : ℂ) : VectorField ℂ :=
  planeWave ![(q : ℂ), 0, k] ω (waveB μ ω q k A B)

/-- Each component solves Maxwell's equations with `ε = μ = ±1`. -/
theorem maxwellSigned_component {ε ω q : ℝ} (hε : ε ^ 2 = 1) (hω : ω ≠ 0) {k : ℂ}
    (h : (q : ℂ) ^ 2 + k ^ 2 = ω ^ 2) (A B : ℂ) (x : FourVector) :
    MaxwellSigned ε ε (componentE ε ω q k A B) (componentB ε ω q k A B) x := by
  have hε0 : ε ≠ 0 := by
    rintro rfl
    norm_num at hε
  have hεc : (ε : ℂ) * ε = 1 := by
    rw [← sq]
    exact_mod_cast hε
  exact (maxwellSigned_planeWave_iff hε0 hε0 _ _ _ _ x).2
    (isSignedWave_waveE hε0 hω (by rw [h, hεc, one_mul]) A B)

/-- The tangential components of `E` and of `H = B/μ` of two fields agree on the plane
`z = z₀`. -/
def TangentialAt (z₀ μ₁ μ₂ : ℝ) (E₁ B₁ E₂ B₂ : VectorField ℂ) : Prop :=
  ∀ x : FourVector, x 3 = z₀ → (E₁ x 0 = E₂ x 0 ∧ E₁ x 1 = E₂ x 1) ∧
    μ₁⁻¹ • B₁ x 0 = μ₂⁻¹ • B₂ x 0 ∧ μ₁⁻¹ • B₁ x 1 = μ₂⁻¹ • B₂ x 1

private theorem phase_component (ω q : ℝ) (k : ℂ) (x : FourVector) :
    phase ![(q : ℂ), 0, k] ω x
      = exp (I * (q * x 1 - ω * x 0)) * exp (I * k * x 3) := by
  rw [phase, phaseExponent_apply, ← exp_add]
  congr 1
  simp
  ring

/-- **The slab reflects nothing, and the solution is unique.** Incident wave `(A, B)` and reflected
wave `(Ar, Br)` in front, two waves `(C₁, D₁)`, `(C₂, D₂)` inside and one wave `(At, Bt)` behind
satisfy the conditions at both faces exactly if nothing is reflected, only the wave with the
mirrored wave vector runs inside, and the transmitted amplitudes are `e^{-2iβd}` times the
incident ones. -/
theorem slab_iff {d ω q : ℝ} (hω : ω ≠ 0) {β : ℂ} (hβ : β ≠ 0)
    (A B Ar Br C₁ D₁ C₂ D₂ At Bt : ℂ) :
    (TangentialAt 0 1 (-1)
        (componentE 1 ω q β A B + componentE 1 ω q (-β) Ar Br)
        (componentB 1 ω q β A B + componentB 1 ω q (-β) Ar Br)
        (componentE (-1) ω q β C₁ D₁ + componentE (-1) ω q (-β) C₂ D₂)
        (componentB (-1) ω q β C₁ D₁ + componentB (-1) ω q (-β) C₂ D₂) ∧
      TangentialAt d (-1) 1
        (componentE (-1) ω q β C₁ D₁ + componentE (-1) ω q (-β) C₂ D₂)
        (componentB (-1) ω q β C₁ D₁ + componentB (-1) ω q (-β) C₂ D₂)
        (componentE 1 ω q β At Bt) (componentB 1 ω q β At Bt))
    ↔ Ar = 0 ∧ Br = 0 ∧ C₁ = 0 ∧ D₁ = 0 ∧ C₂ = A ∧ D₂ = B
      ∧ At = exp (-(2 * I * β * d)) * A ∧ Bt = exp (-(2 * I * β * d)) * B := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  set u : ℂ := exp (I * β * d) with hu
  have hu0 : u ≠ 0 := exp_ne_zero _
  have um : exp (I * -β * d) = u⁻¹ := by
    rw [hu, ← exp_neg]
    congr 1
    ring
  have u2 : exp (-(2 * I * β * d)) = u⁻¹ * u⁻¹ := by
    rw [hu, ← exp_neg, ← exp_add]
    congr 1
    ring
  rw [u2]
  constructor
  · rintro ⟨h0, hd⟩
    have a := h0 ![0, 0, 0, 0] rfl
    have b := hd ![0, 0, 0, d] rfl
    simp only [Pi.add_apply, componentE, componentB, planeWave, waveE, waveB, phase_component,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, real_smul,
      ofReal_inv, ofReal_neg, ofReal_one, ofReal_zero, mul_zero, sub_self, exp_zero, mul_one,
      one_mul, ← hu, um] at a b
    obtain ⟨⟨ax, ay⟩, hx, hy⟩ := a
    obtain ⟨⟨bx, bY⟩, bhx, bhy⟩ := b
    field_simp at ax hx hy bx bhx bhy
    have s1 : A - Ar = C₂ - C₁ := by linear_combination -hx
    have s2 : B - Br = D₂ - D₁ := by linear_combination ax
    have hC₂ : C₂ = A := by linear_combination (-(1 : ℂ) / 2) * ay - s1 / 2
    have hC₁ : C₁ = Ar := by linear_combination (-(1 : ℂ) / 2) * ay + s1 / 2
    have hD₂ : D₂ = B := by linear_combination (-(1 : ℂ) / 2) * hy - s2 / 2
    have hD₁ : D₁ = Br := by linear_combination (-(1 : ℂ) / 2) * hy + s2 / 2
    have t1 : C₁ * u - C₂ * u⁻¹ = -(At * u) := by
      field_simp
      linear_combination bhx
    have t2 : D₁ * u - D₂ * u⁻¹ = -(Bt * u) := by
      field_simp
      linear_combination -bx
    have c0 : C₁ = 0 := by
      have : C₁ * u = 0 := by linear_combination (bY + t1) / 2
      exact (mul_eq_zero.1 this).resolve_right hu0
    have d0 : D₁ = 0 := by
      have e : D₁ * u + D₂ * u⁻¹ = Bt * u := by
        field_simp
        linear_combination bhy
      have : D₁ * u = 0 := by linear_combination (e + t2) / 2
      exact (mul_eq_zero.1 this).resolve_right hu0
    refine ⟨by rw [← hC₁, c0], by rw [← hD₁, d0], c0, d0, hC₂, hD₂, ?_, ?_⟩
    · refine mul_right_cancel₀ hu0 ?_
      rw [c0, zero_mul, zero_sub, neg_inj, hC₂] at t1
      rw [← t1]
      field_simp
    · refine mul_right_cancel₀ hu0 ?_
      rw [d0, zero_mul, zero_sub, neg_inj, hD₂] at t2
      rw [← t2]
      field_simp
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    constructor <;> intro x hx <;>
      simp only [Pi.add_apply, componentE, componentB, planeWave, waveE, waveB, phase_component,
        Matrix.cons_val_zero, Matrix.cons_val_one, real_smul,
        ofReal_inv, ofReal_neg, ofReal_one, ofReal_zero, mul_zero, zero_mul, exp_zero, mul_one,
        zero_div, neg_zero, add_zero, zero_add, hx, ← hu, um] <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> first | trivial | ring1 | field_simp

/-- **The image**: the field behind the slab at `z = 2d - a` equals the incident field at
`z = -a`, for every component, propagating or decaying. -/
theorem slab_image (d ω q a t x y : ℝ) (β A B : ℂ) :
    componentE 1 ω q β (exp (-(2 * I * β * d)) * A) (exp (-(2 * I * β * d)) * B)
        ![t, x, y, 2 * d - a] = componentE 1 ω q β A B ![t, x, y, -a] ∧
      componentB 1 ω q β (exp (-(2 * I * β * d)) * A) (exp (-(2 * I * β * d)) * B)
        ![t, x, y, 2 * d - a] = componentB 1 ω q β A B ![t, x, y, -a] := by
  have key : exp (-(2 * I * β * d)) * exp (I * β * (2 * d - a : ℝ))
      = exp (I * β * (-a : ℝ)) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  have p : ∀ z : ℝ, phase ![(q : ℂ), 0, β] ω ![t, x, y, z]
      = exp (I * (q * x - ω * t)) * exp (I * β * z) := fun z => by
    rw [phase_component]
    rfl
  constructor <;> funext i <;>
    simp only [componentE, componentB, planeWave, p, ← key] <;>
    fin_cases i <;>
    simp only [waveE, waveB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

/-- **A decaying wave is amplified**: for `β = iκ` the tangential electric field of the wave inside
the slab at `z = d` is `e^{κd}` times that of the incident wave at `z = 0`. -/
theorem slab_amplification (d ω q κ t x y : ℝ) (A B : ℂ) (i : Fin 2) :
    componentE (-1) ω q (-(I * κ)) A B ![t, x, y, d] i.castSucc
      = Real.exp (κ * d) * componentE 1 ω q (I * κ) A B ![t, x, y, 0] i.castSucc := by
  have e : exp (I * -(I * κ) * d) = Real.exp (κ * d) := by
    rw [ofReal_exp]
    congr 1
    push_cast
    linear_combination (-(κ : ℂ) * d) * I_sq
  have p : ∀ (k : ℂ) (z : ℝ), phase ![(q : ℂ), 0, k] ω ![t, x, y, z]
      = exp (I * (q * x - ω * t)) * exp (I * k * z) := fun k z => by
    rw [phase_component]
    rfl
  simp only [componentE, planeWave, p, e, ofReal_zero, mul_zero, exp_zero, mul_one]
  fin_cases i <;>
    simp only [waveE, Fin.zero_eta, Fin.mk_one, Fin.castSucc_zero, Fin.castSucc_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_neg, ofReal_one, mul_neg, mul_one,
      neg_mul, neg_div_neg_eq] <;>
    ring

end PhysicsMath.Optics.NegativeRefraction
