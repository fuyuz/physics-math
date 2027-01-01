module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import PhysicsMath.Mathematics.CircularVectors

/-!
# The theorem of Landau and Yang: no decay of a particle of spin one into two photons

In the rest frame of a particle that decays into two photons the amplitude is a function
`A(n, ε₁, ε₂, e)` of the direction `n` of the first photon (the second moves along `-n`), linear in
the polarizations `ε₁, ε₂ ⊥ n` of the photons and in the polarization `e ∈ ℂ³` of the particle, and
invariant under the rotations of all four. Such an amplitude has the form

`A = (a ε₁·ε₂ + b n·(ε₁×ε₂)) (e·n)`.

The photons are bosons: `A(n, ε₁, ε₂, e) = A(-n, ε₂, ε₁, e)`. Both terms change their sign under
this exchange, so `A = 0`: **a particle of spin one cannot decay into two photons**. Hence
`Z⁰ → γγ` is forbidden, and a particle that is seen to decay into two photons, as the Higgs boson
of 125 GeV, does not have spin one. A particle of spin zero can:
`A = a ε₁·ε₂ + b n·(ε₁×ε₂)`. The first term belongs to a scalar (parallel linear polarizations),
the second to a pseudoscalar such as `π⁰` (perpendicular polarizations). For the two photons of
positronium compare `annihilationOfState_eq_zero_iff` in `PairProcesses/Positronium.lean`: the
triplet does not annihilate into two photons.

## Physical assumptions
Rotation invariance, linearity in the three polarizations, transversality of the photons and Bose
symmetry. No parity, no gauge invariance beyond transversality, no continuity.

## Main definitions
- `IsTransverse`, `rotatePol`, `IsScalarDecayAmplitude`, `IsVectorDecayAmplitude`,
  `IsExchangeSymmetric`

## Main results
- `IsScalarDecayAmplitude.exists_eq`, `isScalarDecayAmplitude_form`: the amplitudes of spin zero
- `IsVectorDecayAmplitude.exists_eq`: the amplitudes of spin one
- `IsVectorDecayAmplitude.eq_zero`: **the theorem of Landau and Yang**
- `exists_eq_of_scalar`, `exists_eq_of_pseudoscalar`: parity

## Not covered
Particles of higher spin; decays into two photons off the mass shell or into two different
massless particles of spin one, which are allowed.

## References
- L. D. Landau, *On the angular momentum of a system of two photons*, Dokl. Akad. Nauk SSSR **60**,
  207 (1948)
- C. N. Yang, *Selection rules for the dematerialization of a particle into two photons*, Phys.
  Rev. **77**, 242 (1950)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.LightByLight

open Matrix Complex PhysicsMath.Mathematics

/-- The polarization `ε` is across the direction `n`. -/
def IsTransverse (n : Fin 3 → ℝ) (ε : Fin 3 → ℂ) : Prop := ofRealVec n ⬝ᵥ ε = 0

/-- A real matrix applied to a complex polarization. -/
noncomputable def rotatePol (R : Matrix (Fin 3) (Fin 3) ℝ) (ε : Fin 3 → ℂ) : Fin 3 → ℂ :=
  R.map ofRealHom *ᵥ ε

/-- **An amplitude of the decay of a particle of spin zero** into two photons. -/
structure IsScalarDecayAmplitude
    (A : (Fin 3 → ℝ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ) : Prop where
  /-- Additive in the first polarization. -/
  add_left : ∀ n ε ε' η, n ⬝ᵥ n = 1 → IsTransverse n ε → IsTransverse n ε' → IsTransverse n η →
    A n (ε + ε') η = A n ε η + A n ε' η
  /-- Homogeneous in the first polarization. -/
  smul_left : ∀ n (c : ℂ) ε η, n ⬝ᵥ n = 1 → IsTransverse n ε → IsTransverse n η →
    A n (c • ε) η = c * A n ε η
  /-- Additive in the second polarization. -/
  add_right : ∀ n ε η η', n ⬝ᵥ n = 1 → IsTransverse n ε → IsTransverse n η → IsTransverse n η' →
    A n ε (η + η') = A n ε η + A n ε η'
  /-- Homogeneous in the second polarization. -/
  smul_right : ∀ n (c : ℂ) ε η, n ⬝ᵥ n = 1 → IsTransverse n ε → IsTransverse n η →
    A n ε (c • η) = c * A n ε η
  /-- Invariant under rotations. -/
  rotation : ∀ R ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ n ε η, n ⬝ᵥ n = 1 → IsTransverse n ε →
    IsTransverse n η → A (R *ᵥ n) (rotatePol R ε) (rotatePol R η) = A n ε η

/-- **An amplitude of the decay of a particle of spin one** into two photons: `e` is the
polarization of the particle. -/
structure IsVectorDecayAmplitude
    (A : (Fin 3 → ℝ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ) : Prop where
  /-- Additive in the first polarization. -/
  add_left : ∀ n ε ε' η e, n ⬝ᵥ n = 1 → IsTransverse n ε → IsTransverse n ε' →
    IsTransverse n η → A n (ε + ε') η e = A n ε η e + A n ε' η e
  /-- Homogeneous in the first polarization. -/
  smul_left : ∀ n (c : ℂ) ε η e, n ⬝ᵥ n = 1 → IsTransverse n ε → IsTransverse n η →
    A n (c • ε) η e = c * A n ε η e
  /-- Additive in the second polarization. -/
  add_right : ∀ n ε η η' e, n ⬝ᵥ n = 1 → IsTransverse n ε → IsTransverse n η →
    IsTransverse n η' → A n ε (η + η') e = A n ε η e + A n ε η' e
  /-- Homogeneous in the second polarization. -/
  smul_right : ∀ n (c : ℂ) ε η e, n ⬝ᵥ n = 1 → IsTransverse n ε → IsTransverse n η →
    A n ε (c • η) e = c * A n ε η e
  /-- Additive in the polarization of the particle. -/
  add_particle : ∀ n ε η e e', n ⬝ᵥ n = 1 → IsTransverse n ε → IsTransverse n η →
    A n ε η (e + e') = A n ε η e + A n ε η e'
  /-- Homogeneous in the polarization of the particle. -/
  smul_particle : ∀ n (c : ℂ) ε η e, n ⬝ᵥ n = 1 → IsTransverse n ε → IsTransverse n η →
    A n ε η (c • e) = c * A n ε η e
  /-- Invariant under rotations. -/
  rotation : ∀ R ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ n ε η e, n ⬝ᵥ n = 1 →
    IsTransverse n ε → IsTransverse n η →
    A (R *ᵥ n) (rotatePol R ε) (rotatePol R η) (rotatePol R e) = A n ε η e

/-- **Bose symmetry** of the two photons of a particle of spin one:
`A(n, ε₁, ε₂, e) = A(-n, ε₂, ε₁, e)`. -/
def IsExchangeSymmetric
    (A : (Fin 3 → ℝ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ) : Prop :=
  ∀ n ε η e, n ⬝ᵥ n = 1 → IsTransverse n ε → IsTransverse n η → A n ε η e = A (-n) η ε e

/-! ### Frames and rotations -/

/-- A right-handed orthonormal frame `f 0, f 1, f 2`. -/
private structure IsRightFrame (f : Fin 3 → Fin 3 → ℝ) : Prop where
  orth : ∀ k l, f k ⬝ᵥ f l = if k = l then 1 else 0
  right : f 0 ⬝ᵥ (f 1 ⨯₃ f 2) = 1

private theorem exists_isRightFrame {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    ∃ f, IsRightFrame f ∧ f 2 = n := by
  obtain ⟨f, h2, -, h12, -, horth⟩ := exists_rightHandedFrame n hn
  exact ⟨f, ⟨horth, by rw [h12, horth, ite_eq_left rfl]⟩, h2⟩

/-- The rotation (or reflection) that takes an orthonormal frame into another one. -/
private theorem frame_mulVec {f g : Fin 3 → Fin 3 → ℝ}
    (hf : ∀ k l, f k ⬝ᵥ f l = if k = l then 1 else 0)
    (hg : ∀ k l, g k ⬝ᵥ g l = if k = l then 1 else 0) :
    ∃ R ∈ orthogonalGroup (Fin 3) ℝ, (∀ k, R *ᵥ f k = g k) ∧
      R.det = (f 0 ⬝ᵥ (f 1 ⨯₃ f 2)) * (g 0 ⬝ᵥ (g 1 ⨯₃ g 2)) := by
  have horth : ∀ h : Fin 3 → Fin 3 → ℝ, (∀ k l, h k ⬝ᵥ h l = if k = l then 1 else 0) →
      Matrix.of h * (Matrix.of h)ᵀ = 1 := by
    intro h hh
    ext k l
    rw [Matrix.one_apply, ← hh k l]
    rfl
  have hdet : ∀ h : Fin 3 → Fin 3 → ℝ, (Matrix.of h).det = h 0 ⬝ᵥ (h 1 ⨯₃ h 2) := by
    intro h
    rw [triple_product_eq_det]
    congr 1
    ext i j
    fin_cases i <;> rfl
  have hf' := mul_eq_one_comm.1 (horth f hf)
  refine ⟨(Matrix.of g)ᵀ * Matrix.of f, ?_, fun k => ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.of f),
      horth f hf, Matrix.one_mul, mul_eq_one_comm.1 (horth g hg)]
  · have e : Matrix.of f *ᵥ f k = Pi.single k 1 := by
      funext l
      rw [Pi.single_apply]
      exact hf l k
    rw [← mulVec_mulVec, e, mulVec_single_one]
    rfl
  · rw [det_mul, det_transpose, hdet, hdet, mul_comm]

private theorem exists_rotation {f g : Fin 3 → Fin 3 → ℝ} (hf : IsRightFrame f)
    (hg : IsRightFrame g) :
    ∃ R ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ k, R *ᵥ f k = g k := by
  obtain ⟨R, hR, hk, hd⟩ := frame_mulVec hf.orth hg.orth
  rw [hf.right, hg.right, one_mul] at hd
  exact ⟨R, mem_specialOrthogonalGroup_iff.2 ⟨hR, hd⟩, hk⟩

private theorem rotatePol_ofRealVec (R : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    rotatePol R (ofRealVec x) = ofRealVec (R *ᵥ x) := by
  funext i
  exact (RingHom.map_mulVec ofRealHom R x i).symm

private theorem ofRealVec_dot (x y : Fin 3 → ℝ) :
    ofRealVec x ⬝ᵥ ofRealVec y = ((x ⬝ᵥ y : ℝ) : ℂ) := by
  simp [dotProduct, ofRealVec]

private theorem ofRealVec_neg (x : Fin 3 → ℝ) : ofRealVec (-x) = (-1 : ℂ) • ofRealVec x := by
  funext i
  simp [ofRealVec]

private theorem isTransverse_ofRealVec {n x : Fin 3 → ℝ} (h : n ⬝ᵥ x = 0) :
    IsTransverse n (ofRealVec x) := by
  rw [IsTransverse, ofRealVec_dot, h, ofReal_zero]

private theorem IsTransverse.smul {n : Fin 3 → ℝ} {ε : Fin 3 → ℂ} (h : IsTransverse n ε)
    (c : ℂ) : IsTransverse n (c • ε) := by
  rw [IsTransverse, dotProduct_smul, h, smul_zero]

/-- A vector is the sum of its components along a frame. -/
private theorem eq_sum_frame {f : Fin 3 → Fin 3 → ℝ}
    (hf : ∀ k l, f k ⬝ᵥ f l = if k = l then 1 else 0) (e : Fin 3 → ℂ) :
    e = (ofRealVec (f 0) ⬝ᵥ e) • ofRealVec (f 0) + (ofRealVec (f 1) ⬝ᵥ e) • ofRealVec (f 1)
      + (ofRealVec (f 2) ⬝ᵥ e) • ofRealVec (f 2) := by
  funext i
  have h : ∀ j : Fin 3, (∑ k, (f k i : ℂ) * f k j) = if i = j then 1 else 0 := fun j => by
    have := congrArg ofRealHom (sum_mul_of_orthonormal f hf i j)
    simpa only [map_sum, map_mul, apply_ite ofRealHom, map_one, map_zero,
      ofRealHom_eq_coe] using this
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Fin.sum_univ_three] at h0 h1 h2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three, ofRealVec]
  have hi : e i = (if i = 0 then 1 else 0) * e 0 + (if i = 1 then 1 else 0) * e 1
      + (if i = 2 then 1 else 0) * e 2 := by
    fin_cases i <;> simp
  rw [hi, ← h0, ← h1, ← h2]
  ring

/-- The two photons' invariants `ε·η` and `n·(ε×η)` in the components along a frame. -/
private theorem invariants_frame {f : Fin 3 → Fin 3 → ℝ} (hf : IsRightFrame f) {ε η : Fin 3 → ℂ}
    (hε : IsTransverse (f 2) ε) (hη : IsTransverse (f 2) η) :
    ∃ α β γ δ : ℂ, ε = α • ofRealVec (f 0) + β • ofRealVec (f 1) ∧
      η = γ • ofRealVec (f 0) + δ • ofRealVec (f 1) ∧ ε ⬝ᵥ η = α * γ + β * δ ∧
      ofRealVec (f 2) ⬝ᵥ (ε ⨯₃ η) = α * δ - β * γ := by
  have expand : ∀ v : Fin 3 → ℂ, IsTransverse (f 2) v →
      v = (ofRealVec (f 0) ⬝ᵥ v) • ofRealVec (f 0)
        + (ofRealVec (f 1) ⬝ᵥ v) • ofRealVec (f 1) := by
    intro v hv
    conv_lhs => rw [eq_sum_frame hf.orth v]
    rw [show ofRealVec (f 2) ⬝ᵥ v = 0 from hv, zero_smul, add_zero]
  set α := ofRealVec (f 0) ⬝ᵥ ε
  set β := ofRealVec (f 1) ⬝ᵥ ε
  set γ := ofRealVec (f 0) ⬝ᵥ η
  set δ := ofRealVec (f 1) ⬝ᵥ η
  have e1 : ε = α • ofRealVec (f 0) + β • ofRealVec (f 1) := expand ε hε
  have e2 : η = γ • ofRealVec (f 0) + δ • ofRealVec (f 1) := expand η hη
  have horth : ∀ k l, ofRealVec (f k) ⬝ᵥ ofRealVec (f l) = if k = l then 1 else 0 := by
    intro k l
    rw [ofRealVec_dot, hf.orth]
    split_ifs <;> simp
  have hc : ofRealVec (f 2) ⬝ᵥ (ofRealVec (f 0) ⨯₃ ofRealVec (f 1)) = 1 := by
    have hcr : ofRealVec (f 0) ⨯₃ ofRealVec (f 1) = ofRealVec (f 0 ⨯₃ f 1) := by
      funext i
      fin_cases i <;> simp [cross_apply, ofRealVec]
    rw [hcr, ofRealVec_dot, triple_product_permutation, hf.right, ofReal_one]
  refine ⟨α, β, γ, δ, e1, e2, ?_, ?_⟩
  · rw [e1, e2]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, horth,
      smul_eq_mul, ↓reduceIte, Fin.reduceEq]
    ring
  · rw [e1, e2]
    have hanti : ofRealVec (f 1) ⨯₃ ofRealVec (f 0)
        = -(ofRealVec (f 0) ⨯₃ ofRealVec (f 1)) := (cross_anticomm _ _).symm
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self, hanti,
      smul_zero, add_zero, zero_add, dotProduct_add, dotProduct_smul, dotProduct_neg, hc,
      smul_eq_mul]
    ring

/-! ### Spin zero -/

/-- The vectors of a frame across its third vector. -/
private theorem isTransverse_frame {f : Fin 3 → Fin 3 → ℝ} (hf : IsRightFrame f) :
    IsTransverse (f 2) (ofRealVec (f 0)) ∧ IsTransverse (f 2) (ofRealVec (f 1))
      ∧ f 2 ⬝ᵥ f 2 = 1 :=
  ⟨isTransverse_ofRealVec (by rw [hf.orth]; rfl), isTransverse_ofRealVec (by rw [hf.orth]; rfl),
    by rw [hf.orth, ite_eq_left rfl]⟩

/-- **Spin zero**: every amplitude is `a ε·η + b n·(ε×η)` with two constants `a`, `b`. -/
theorem IsScalarDecayAmplitude.exists_eq
    {A : (Fin 3 → ℝ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ} (h : IsScalarDecayAmplitude A) :
    ∃ a b : ℂ, ∀ n ε η, n ⬝ᵥ n = 1 → IsTransverse n ε → IsTransverse n η →
      A n ε η = a * (ε ⬝ᵥ η) + b * (ofRealVec n ⬝ᵥ (ε ⨯₃ η)) := by
  obtain ⟨g, hg, -⟩ := exists_isRightFrame (n := ![0, 0, 1])
    (by simp [dotProduct, Fin.sum_univ_three])
  obtain ⟨g0, g1, gn⟩ := isTransverse_frame hg
  refine ⟨A (g 2) (ofRealVec (g 0)) (ofRealVec (g 0)),
    A (g 2) (ofRealVec (g 0)) (ofRealVec (g 1)), fun n ε η hn hε hη => ?_⟩
  obtain ⟨f, hf, rfl⟩ := exists_isRightFrame hn
  obtain ⟨f0, f1, fn⟩ := isTransverse_frame hf
  -- the values on the frame do not depend on the direction
  obtain ⟨R, hR, hRk⟩ := exists_rotation hg hf
  have hrot : ∀ k l : Fin 3, IsTransverse (g 2) (ofRealVec (g k)) →
      IsTransverse (g 2) (ofRealVec (g l)) →
      A (f 2) (ofRealVec (f k)) (ofRealVec (f l))
        = A (g 2) (ofRealVec (g k)) (ofRealVec (g l)) := by
    intro k l hk hl
    have := h.rotation R hR (g 2) _ _ gn hk hl
    rwa [rotatePol_ofRealVec, rotatePol_ofRealVec, hRk, hRk, hRk] at this
  -- a quarter turn about `n`
  have hq : IsRightFrame ![f 1, -f 0, f 2] := by
    constructor
    · intro k l
      fin_cases k <;> fin_cases l <;> simp [hf.orth]
    · simp only [cons_val_zero, cons_val_one, cons_val, map_neg, LinearMap.neg_apply,
        dotProduct_neg]
      rw [triple_product_permutation, ← cross_anticomm, dotProduct_neg, neg_neg,
        triple_product_permutation, ← triple_product_permutation, hf.right]
  obtain ⟨Q, hQ, hQk⟩ := exists_rotation hf hq
  have q0 : Q *ᵥ f 0 = f 1 := hQk 0
  have q1 : Q *ᵥ f 1 = -f 0 := hQk 1
  have q2 : Q *ᵥ f 2 = f 2 := hQk 2
  have huu : A (f 2) (ofRealVec (f 1)) (ofRealVec (f 1))
      = A (f 2) (ofRealVec (f 0)) (ofRealVec (f 0)) := by
    have := h.rotation Q hQ (f 2) _ _ fn f0 f0
    rwa [rotatePol_ofRealVec, q0, q2] at this
  have huv : A (f 2) (ofRealVec (f 1)) (ofRealVec (f 0))
      = -A (f 2) (ofRealVec (f 0)) (ofRealVec (f 1)) := by
    have h1 := h.rotation Q hQ (f 2) _ _ fn f0 f1
    rw [rotatePol_ofRealVec, rotatePol_ofRealVec, q0, q1, q2, ofRealVec_neg,
      h.smul_right _ _ _ _ fn f1 f0] at h1
    linear_combination -h1
  obtain ⟨α, β, γ, δ, e1, e2, i1, i2⟩ := invariants_frame hf hε hη
  have hexp : A (f 2) ε η = α * γ * A (f 2) (ofRealVec (f 0)) (ofRealVec (f 0))
      + α * δ * A (f 2) (ofRealVec (f 0)) (ofRealVec (f 1))
      + β * γ * A (f 2) (ofRealVec (f 1)) (ofRealVec (f 0))
      + β * δ * A (f 2) (ofRealVec (f 1)) (ofRealVec (f 1)) := by
    have hη' : IsTransverse (f 2) (γ • ofRealVec (f 0) + δ • ofRealVec (f 1)) := e2 ▸ hη
    rw [e1, e2, h.add_left _ _ _ _ fn (f0.smul α) (f1.smul β) hη',
      h.smul_left _ _ _ _ fn f0 hη', h.smul_left _ _ _ _ fn f1 hη',
      h.add_right _ _ _ _ fn f0 (f0.smul γ) (f1.smul δ),
      h.add_right _ _ _ _ fn f1 (f0.smul γ) (f1.smul δ), h.smul_right _ _ _ _ fn f0 f0,
      h.smul_right _ _ _ _ fn f0 f1, h.smul_right _ _ _ _ fn f1 f0,
      h.smul_right _ _ _ _ fn f1 f1]
    ring
  rw [hexp, huu, huv, i1, i2, ← hrot 0 0 g0 g0, ← hrot 0 1 g0 g1]
  ring

private theorem rotatePol_dot {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (x y : Fin 3 → ℂ) :
    rotatePol R x ⬝ᵥ rotatePol R y = x ⬝ᵥ y := by
  have h := (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 (mem_specialOrthogonalGroup_iff.1 hR).1
  have h' : (R.map ofRealHom)ᵀ * R.map ofRealHom = 1 := by
    rw [← transpose_map, ← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [rotatePol, rotatePol, dotProduct_mulVec, vecMul_mulVec, h', vecMul_one]

/-- A rotation does not change the triple product. -/
private theorem rotatePol_triple {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (x y z : Fin 3 → ℂ) :
    rotatePol R x ⬝ᵥ (rotatePol R y ⨯₃ rotatePol R z) = x ⬝ᵥ (y ⨯₃ z) := by
  have hd : (R.map ofRealHom).det = 1 := by
    have h := RingHom.map_det ofRealHom R
    rw [(mem_specialOrthogonalGroup_iff.1 hR).2, map_one] at h
    exact h.symm
  have e : Matrix.of ![rotatePol R x, rotatePol R y, rotatePol R z]
      = Matrix.of ![x, y, z] * (R.map ofRealHom)ᵀ := by
    ext i j
    fin_cases i <;>
      simp [rotatePol, mulVec, vecMul, dotProduct, mul_comm]
  have h1 : ∀ u v w : Fin 3 → ℂ, u ⬝ᵥ (v ⨯₃ w) = (Matrix.of ![u, v, w]).det :=
    fun u v w => triple_product_eq_det u v w
  rw [h1, h1, e, det_mul, det_transpose, hd, mul_one]

/-- **Both terms are allowed for spin zero**: `a ε·η + b n·(ε×η)` satisfies all conditions. -/
theorem isScalarDecayAmplitude_form (a b : ℂ) :
    IsScalarDecayAmplitude fun n ε η => a * (ε ⬝ᵥ η) + b * (ofRealVec n ⬝ᵥ (ε ⨯₃ η)) where
  add_left n ε ε' η _ _ _ _ := by
    simp only [add_dotProduct, map_add, LinearMap.add_apply, dotProduct_add]
    ring
  smul_left n c ε η _ _ _ := by
    simp only [smul_dotProduct, map_smul, LinearMap.smul_apply, dotProduct_smul, smul_eq_mul]
    ring
  add_right n ε η η' _ _ _ _ := by
    simp only [dotProduct_add, map_add]
    ring
  smul_right n c ε η _ _ _ := by
    simp only [dotProduct_smul, map_smul, smul_eq_mul]
    ring
  rotation R hR n ε η _ _ _ := by
    simp only [← rotatePol_ofRealVec, rotatePol_dot hR, rotatePol_triple hR]

/-- **Bose symmetry holds for both terms of spin zero**: they do not change under
`(n, ε, η) → (-n, η, ε)`. -/
theorem scalarDecayAmplitude_exchange (a b : ℂ) (n : Fin 3 → ℝ) (ε η : Fin 3 → ℂ) :
    a * (η ⬝ᵥ ε) + b * (ofRealVec (-n) ⬝ᵥ (η ⨯₃ ε))
      = a * (ε ⬝ᵥ η) + b * (ofRealVec n ⬝ᵥ (ε ⨯₃ η)) := by
  rw [dotProduct_comm η, ofRealVec_neg, neg_one_smul, neg_dotProduct, ← cross_anticomm ε,
    dotProduct_neg, neg_neg]

/-! ### Parity and linear polarizations -/

private theorem values_on_axes {f : Fin 3 → Fin 3 → ℝ} (hf : IsRightFrame f) (a b : ℂ) :
    a * (ofRealVec (f 0) ⬝ᵥ ofRealVec (f 0))
        + b * (ofRealVec (f 2) ⬝ᵥ (ofRealVec (f 0) ⨯₃ ofRealVec (f 0))) = a
      ∧ a * (ofRealVec (f 0) ⬝ᵥ ofRealVec (f 1))
        + b * (ofRealVec (f 2) ⬝ᵥ (ofRealVec (f 0) ⨯₃ ofRealVec (f 1))) = b := by
  have hcr : ofRealVec (f 0) ⨯₃ ofRealVec (f 1) = ofRealVec (f 0 ⨯₃ f 1) := by
    funext i
    fin_cases i <;> simp [cross_apply, ofRealVec]
  constructor
  · rw [cross_self, dotProduct_zero, mul_zero, add_zero, ofRealVec_dot, hf.orth,
      ite_eq_left rfl, ofReal_one, mul_one]
  · rw [hcr, ofRealVec_dot, ofRealVec_dot, triple_product_permutation, hf.right, hf.orth, ite_eq_right (by decide), ofReal_zero, ofReal_one, mul_zero, zero_add,
      mul_one]

/-- An amplitude that takes the factor `χ` under a reflection: the constants obey `a = χa` and
`b = -χb`. -/
private theorem reflection_constants {A : (Fin 3 → ℝ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ} {χ a b : ℂ}
    (hP : ∀ R ∈ orthogonalGroup (Fin 3) ℝ, R.det = -1 → ∀ n ε η, n ⬝ᵥ n = 1 →
      IsTransverse n ε → IsTransverse n η →
      A (R *ᵥ n) (rotatePol R ε) (rotatePol R η) = χ * A n ε η)
    (h : IsScalarDecayAmplitude A)
    (hab : ∀ n ε η, n ⬝ᵥ n = 1 → IsTransverse n ε → IsTransverse n η →
      A n ε η = a * (ε ⬝ᵥ η) + b * (ofRealVec n ⬝ᵥ (ε ⨯₃ η))) :
    a = χ * a ∧ b = -(χ * b) := by
  obtain ⟨f, hf, -⟩ := exists_isRightFrame (n := ![0, 0, 1])
    (by simp [dotProduct, Fin.sum_univ_three])
  obtain ⟨f0, f1, fn⟩ := isTransverse_frame hf
  have hg : ∀ k l : Fin 3, ![f 0, -f 1, f 2] k ⬝ᵥ ![f 0, -f 1, f 2] l
      = if k = l then 1 else 0 := by
    intro k l
    fin_cases k <;> fin_cases l <;> simp [hf.orth]
  obtain ⟨R, hR, hk, hd⟩ := frame_mulVec hf.orth hg
  have hd' : R.det = -1 := by
    rw [hd, hf.right, one_mul]
    simp only [cons_val_zero, cons_val_one, cons_val, map_neg, LinearMap.neg_apply,
      dotProduct_neg, hf.right]
  have r0 : R *ᵥ f 0 = f 0 := hk 0
  have r1 : R *ᵥ f 1 = -f 1 := hk 1
  have r2 : R *ᵥ f 2 = f 2 := hk 2
  obtain ⟨va, vb⟩ := values_on_axes hf a b
  rw [← hab _ _ _ fn f0 f0] at va
  rw [← hab _ _ _ fn f0 f1] at vb
  constructor
  · have h1 := hP R hR hd' _ _ _ fn f0 f0
    rwa [rotatePol_ofRealVec, r0, r2, va] at h1
  · have h1 := hP R hR hd' _ _ _ fn f0 f1
    rw [rotatePol_ofRealVec, rotatePol_ofRealVec, r0, r1, r2, ofRealVec_neg,
      h.smul_right _ _ _ _ fn f0 f1, vb] at h1
    linear_combination -h1

/-- **A scalar decays into photons of parallel linear polarizations**: if the amplitude is also
invariant under reflections, it is `a ε·η`. -/
theorem exists_eq_of_scalar {A : (Fin 3 → ℝ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ}
    (h : IsScalarDecayAmplitude A)
    (hP : ∀ R ∈ orthogonalGroup (Fin 3) ℝ, R.det = -1 → ∀ n ε η, n ⬝ᵥ n = 1 →
      IsTransverse n ε → IsTransverse n η →
      A (R *ᵥ n) (rotatePol R ε) (rotatePol R η) = A n ε η) :
    ∃ a : ℂ, ∀ n ε η, n ⬝ᵥ n = 1 → IsTransverse n ε → IsTransverse n η →
      A n ε η = a * (ε ⬝ᵥ η) := by
  obtain ⟨a, b, hab⟩ := h.exists_eq
  have hb := (reflection_constants (χ := 1) (by simpa only [one_mul] using hP) h hab).2
  rw [one_mul] at hb
  have hb0 : b = 0 := by linear_combination hb / 2
  refine ⟨a, fun n ε η hn hε hη => ?_⟩
  rw [hab n ε η hn hε hη, hb0, zero_mul, add_zero]

/-- **A pseudoscalar, such as `π⁰`, decays into photons of perpendicular linear
polarizations**: if the amplitude changes its sign under reflections, it is `b n·(ε×η)`. -/
theorem exists_eq_of_pseudoscalar {A : (Fin 3 → ℝ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ}
    (h : IsScalarDecayAmplitude A)
    (hP : ∀ R ∈ orthogonalGroup (Fin 3) ℝ, R.det = -1 → ∀ n ε η, n ⬝ᵥ n = 1 →
      IsTransverse n ε → IsTransverse n η →
      A (R *ᵥ n) (rotatePol R ε) (rotatePol R η) = -A n ε η) :
    ∃ b : ℂ, ∀ n ε η, n ⬝ᵥ n = 1 → IsTransverse n ε → IsTransverse n η →
      A n ε η = b * (ofRealVec n ⬝ᵥ (ε ⨯₃ η)) := by
  obtain ⟨a, b, hab⟩ := h.exists_eq
  have ha := (reflection_constants (χ := -1) (by simpa only [neg_one_mul] using hP) h hab).1
  have ha0 : a = 0 := by linear_combination ha / 2
  refine ⟨b, fun n ε η hn hε hη => ?_⟩
  rw [hab n ε η hn hε hη, ha0, zero_mul, zero_add]

/-! ### Spin one -/

/-- **Spin one**: every amplitude is `(a ε·η + b n·(ε×η)) (e·n)`. -/
theorem IsVectorDecayAmplitude.exists_eq
    {A : (Fin 3 → ℝ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ}
    (h : IsVectorDecayAmplitude A) :
    ∃ a b : ℂ, ∀ n ε η e, n ⬝ᵥ n = 1 → IsTransverse n ε → IsTransverse n η →
      A n ε η e = (a * (ε ⬝ᵥ η) + b * (ofRealVec n ⬝ᵥ (ε ⨯₃ η))) * (ofRealVec n ⬝ᵥ e) := by
  -- for `e` along `n` the amplitude is one of spin zero
  have hS : IsScalarDecayAmplitude fun n ε η => A n ε η (ofRealVec n) :=
    { add_left := fun n ε ε' η hn h1 h2 h3 => h.add_left n ε ε' η _ hn h1 h2 h3
      smul_left := fun n c ε η hn h1 h2 => h.smul_left n c ε η _ hn h1 h2
      add_right := fun n ε η η' hn h1 h2 h3 => h.add_right n ε η η' _ hn h1 h2 h3
      smul_right := fun n c ε η hn h1 h2 => h.smul_right n c ε η _ hn h1 h2
      rotation := fun R hR n ε η hn h1 h2 => by
        have := h.rotation R hR n ε η (ofRealVec n) hn h1 h2
        rwa [rotatePol_ofRealVec] at this }
  obtain ⟨a, b, hab⟩ := hS.exists_eq
  refine ⟨a, b, fun n ε η e hn hε hη => ?_⟩
  rw [← hab n ε η hn hε hη, mul_comm]
  obtain ⟨f, hf, rfl⟩ := exists_isRightFrame hn
  obtain ⟨f0, f1, fn⟩ := isTransverse_frame hf
  -- a half turn about `n`: components of `e` across `n` do not contribute
  have hq : IsRightFrame ![-f 0, -f 1, f 2] := by
    constructor
    · intro k l
      fin_cases k <;> fin_cases l <;> simp [hf.orth]
    · simp only [cons_val_zero, cons_val_one, cons_val, map_neg, LinearMap.neg_apply,
        dotProduct_neg, neg_dotProduct, neg_neg, hf.right]
  obtain ⟨Q, hQ, hQk⟩ := exists_rotation hf hq
  have q0 : Q *ᵥ f 0 = -f 0 := hQk 0
  have q1 : Q *ᵥ f 1 = -f 1 := hQk 1
  have q2 : Q *ᵥ f 2 = f 2 := hQk 2
  have hneg : ∀ v, IsTransverse (f 2) v → v = (ofRealVec (f 0) ⬝ᵥ v) • ofRealVec (f 0)
      + (ofRealVec (f 1) ⬝ᵥ v) • ofRealVec (f 1) → rotatePol Q v = (-1 : ℂ) • v := by
    intro v _ hv
    conv_lhs => rw [hv]
    have e : rotatePol Q ((ofRealVec (f 0) ⬝ᵥ v) • ofRealVec (f 0)
        + (ofRealVec (f 1) ⬝ᵥ v) • ofRealVec (f 1))
        = (ofRealVec (f 0) ⬝ᵥ v) • rotatePol Q (ofRealVec (f 0))
          + (ofRealVec (f 1) ⬝ᵥ v) • rotatePol Q (ofRealVec (f 1)) := by
      simp only [rotatePol, mulVec_add, mulVec_smul]
    rw [e, rotatePol_ofRealVec, rotatePol_ofRealVec, q0, q1, ofRealVec_neg, ofRealVec_neg]
    conv_rhs => rw [hv]
    module
  have htr : ∀ v, IsTransverse (f 2) v → rotatePol Q v = (-1 : ℂ) • v := by
    intro v hv
    refine hneg v hv ?_
    conv_lhs => rw [eq_sum_frame hf.orth v]
    rw [show ofRealVec (f 2) ⬝ᵥ v = 0 from hv, zero_smul, add_zero]
  have hzero : ∀ w, IsTransverse (f 2) w → A (f 2) ε η w = 0 := by
    intro w hw
    have h1 := h.rotation Q hQ (f 2) ε η w fn hε hη
    rw [q2, htr ε hε, htr η hη, htr w hw, h.smul_left _ _ _ _ _ fn hε (hη.smul _),
      h.smul_right _ _ _ _ _ fn hε hη, h.smul_particle _ _ _ _ _ fn hε hη] at h1
    linear_combination (-(1 / 2 : ℂ)) * h1
  conv_lhs => rw [eq_sum_frame hf.orth e]
  rw [h.add_particle _ _ _ _ _ fn hε hη, h.add_particle _ _ _ _ _ fn hε hη,
    h.smul_particle _ _ _ _ _ fn hε hη, h.smul_particle _ _ _ _ _ fn hε hη,
    h.smul_particle _ _ _ _ _ fn hε hη, hzero _ f0, hzero _ f1, mul_zero, mul_zero, zero_add,
    zero_add]

/-- **The theorem of Landau and Yang**: the amplitude of the decay of a particle of spin one into
two photons vanishes. -/
theorem IsVectorDecayAmplitude.eq_zero
    {A : (Fin 3 → ℝ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ}
    (h : IsVectorDecayAmplitude A) (hB : IsExchangeSymmetric A) {n : Fin 3 → ℝ}
    {ε η : Fin 3 → ℂ} (hn : n ⬝ᵥ n = 1) (hε : IsTransverse n ε) (hη : IsTransverse n η)
    (e : Fin 3 → ℂ) : A n ε η e = 0 := by
  obtain ⟨a, b, hab⟩ := h.exists_eq
  have hn' : (-n) ⬝ᵥ (-n) = 1 := by rwa [neg_dotProduct_neg]
  have htr : ∀ v, IsTransverse n v → IsTransverse (-n) v := fun v hv => by
    rw [IsTransverse, ofRealVec_neg, neg_one_smul, neg_dotProduct, neg_eq_zero]
    exact hv
  have h1 := hB n ε η e hn hε hη
  rw [hab _ _ _ _ hn' (htr η hη) (htr ε hε), scalarDecayAmplitude_exchange a b n,
    ofRealVec_neg, neg_one_smul, neg_dotProduct, mul_neg, ← hab n ε η e hn hε hη] at h1
  linear_combination h1 / 2

/-- **Bose symmetry is what forbids the decay**: `(ε·η)(e·n)` satisfies all other conditions and
does not vanish. -/
theorem exists_isVectorDecayAmplitude_ne_zero :
    ∃ A, IsVectorDecayAmplitude A ∧ ∃ n ε η e, n ⬝ᵥ n = 1 ∧ IsTransverse n ε ∧
      IsTransverse n η ∧ A n ε η e ≠ 0 := by
  refine ⟨fun n ε η e => (ε ⬝ᵥ η) * (ofRealVec n ⬝ᵥ e), ?_, ![0, 0, 1], ![1, 0, 0], ![1, 0, 0],
    ![0, 0, 1], by simp [dotProduct, Fin.sum_univ_three],
    by simp [IsTransverse, dotProduct, Fin.sum_univ_three, ofRealVec],
    by simp [IsTransverse, dotProduct, Fin.sum_univ_three, ofRealVec],
    by simp [dotProduct, Fin.sum_univ_three, ofRealVec]⟩
  constructor
  case rotation =>
    intro R hR n ε η e _ _ _
    simp only [← rotatePol_ofRealVec, rotatePol_dot hR]
  all_goals
    intros
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring

end PhysicsMath.ParticlePhysics.LightByLight
