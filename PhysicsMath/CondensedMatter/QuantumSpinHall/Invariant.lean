module

public import PhysicsMath.CondensedMatter.QuantumSpinHall.Basic
public import PhysicsMath.Mathematics.ProjectionTransport
public import PhysicsMath.Mathematics.SewingSign

/-!
# The `ℤ₂` invariant of a two-dimensional insulator with time reversal symmetry

A band with time reversal symmetry, `Θ² = -1`, has `C = 0`, but two such bands need not be
deformable into each other while keeping the symmetry (Kane and Mele). The obstruction is a sign
`(-1)^ν`, defined here in the way of Fu and Kane. On the half `0 ≤ k₂ ≤ π` of the Brillouin zone
the filled states have a continuous orthonormal basis `V(k)` of period `2π` in `k₁`. On the two
lines `k₂ = 0` and `k₂ = π`, which time reversal maps to themselves, the matrix
`w(k₁) = V(-k₁, k₂)† W V̄(k₁, k₂)` satisfies `w(-k₁) = -w(k₁)ᵀ`, and each line has the sign
`Pf w(0) Pf w(π) / √(det w(0)) √(det w(π))` with a continuous square root. The invariant is the
product of the two signs; it does not depend on the basis.

## Physical assumptions
Non-interacting electrons, translation invariance, time reversal symmetry with `Θ² = -1`, and a
gap, so that the filled states depend continuously on the momentum. The family `P(k)` and the
matrix `W` are inputs that describe the system. Only continuity is used.

## Main definitions
- `IsStripFrame P V a b`: a continuous orthonormal basis of the filled states on `a ≤ k₂ ≤ b`,
  of period `2π` in `k₁`
- `sewing W V k₂`: `w(k₁) = V(-k₁, k₂)† W V̄(k₁, k₂)`
- `z2Sign W V`: the product of the signs of the lines `k₂ = 0` and `k₂ = π`
- `z2Invariant W P`: the invariant `(-1)^ν` of the band

## Main results
- `IsKramersFamily.exists_stripFrame`: there is a continuous basis on every strip
- `IsStripFrame.isSewing`: `w(-k₁) = -w(k₁)ᵀ`
- `z2Invariant_eq`: **the invariant does not depend on the basis**
- `z2Invariant_eq_one_or`: it is `±1`

## Not covered
Interactions; disorder (there is no crystal momentum without translation invariance); the three
dimensional invariants; the general bulk–edge correspondence.

## References
- C. L. Kane, E. J. Mele, *Z₂ topological order and the quantum spin Hall effect*, Phys. Rev.
  Lett. **95**, 146802 (2005)
- L. Fu, C. L. Kane, *Time reversal polarization and a Z₂ adiabatic spin pump*, Phys. Rev. B
  **74**, 195312 (2006)
- J. E. Moore, L. Balents, *Topological invariants of time-reversal-invariant band structures*,
  Phys. Rev. B **75**, 121306 (2007)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumSpinHall

open Matrix Complex Set
open PhysicsMath.Mathematics
open scoped Real ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}

/-- `V` is a **continuous orthonormal basis of the states of `P` on the strip** `a ≤ k₂ ≤ b`, of
period `2π` in `k₁`. -/
structure IsStripFrame (P : ℝ × ℝ → Matrix n n ℂ) (V : ℝ × ℝ → Matrix n (Fin r × Fin 2) ℂ)
    (a b : ℝ) : Prop where
  /-- The basis depends continuously on the momentum. -/
  continuous : Continuous V
  /-- Period `2π` in `k₁`. -/
  periodic : ∀ x y, V (x + 2 * π, y) = V (x, y)
  /-- On the strip it is an orthonormal basis of the range of `P`. -/
  frame : ∀ x, ∀ y ∈ Icc a b, IsProjFrame (P (x, y)) (V (x, y))

/-- The **sewing matrix** `w(k₁) = V(-k₁, k₂)† W V̄(k₁, k₂)` on the line `k₂`. -/
def sewing (W : Matrix n n ℂ) (V : ℝ × ℝ → Matrix n (Fin r × Fin 2) ℂ) (y x : ℝ) :
    Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ :=
  (V (-x, y))ᴴ * W * (V (x, y)).map (starRingEnd ℂ)

/-- The product of the signs of the lines `k₂ = 0` and `k₂ = π`. -/
noncomputable def z2Sign (W : Matrix n n ℂ) (V : ℝ × ℝ → Matrix n (Fin r × Fin 2) ℂ) : ℂ :=
  sewingSign (sewing W V 0) * sewingSign (sewing W V π)

open Classical in
/-- The **`ℤ₂` invariant** `(-1)^ν` of a band with time reversal symmetry: the sign `z2Sign` of a
continuous basis on the half of the Brillouin zone. It is `1` if there is no such basis. -/
noncomputable def z2Invariant (W : Matrix n n ℂ) (P : ℝ × ℝ → Matrix n n ℂ) : ℂ :=
  if h : ∃ r : ℕ, ∃ V : ℝ × ℝ → Matrix n (Fin r × Fin 2) ℂ, IsStripFrame P V 0 π then
    z2Sign W h.choose_spec.choose
  else 1

variable {W : Matrix n n ℂ} {P : ℝ × ℝ → Matrix n n ℂ}
  {V V' : ℝ × ℝ → Matrix n (Fin r × Fin 2) ℂ} {a b y : ℝ}

omit [DecidableEq n] in
/-- The rank of a band with a basis is even: `tr P = 2r`. -/
theorem IsStripFrame.trace_eq (hV : IsStripFrame P V a b) (hy : y ∈ Icc a b) (x : ℝ) :
    (P (x, y)).trace = (2 * r : ℕ) := by
  have h := hV.frame x y hy
  rw [← h.proj, trace_mul_comm, h.isometry, trace_one, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, mul_comm]

/-- **There is a continuous periodic basis on every strip.** -/
theorem IsKramersFamily.exists_stripFrame (hP : IsKramersFamily W P) (hab : a ≤ b) :
    ∃ r : ℕ, ∃ V : ℝ × ℝ → Matrix n (Fin r × Fin 2) ℂ, IsStripFrame P V a b := by
  obtain ⟨r, hr⟩ := hP.exists_rank_eq_two_mul
  have hper : ∀ x y, P (x + 2 * π, y) = P (x, y) := fun x y => by
    have h := hP.periodic_fst (x, y)
    rwa [Prod.mk_add_mk, add_zero] at h
  obtain ⟨V, hV, hVp, hVf⟩ := exists_periodic_frame (ι := Fin r × Fin 2) hP.continuous
    hP.isHermitian hP.idem hper hab (by
      rw [hr, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm])
  exact ⟨r, V, hV, hVp, hVf⟩

/-- On the lines `k₂ = 0` and `k₂ = π` the basis at `k` and the time reversed basis at `-k`
span the same states. -/
theorem isProjFrame_timeReversed (hP : IsKramersFamily W P) (hV : IsStripFrame P V a b)
    (hy : y ∈ Icc a b) (hline : y = 0 ∨ y = π) (x : ℝ) :
    IsProjFrame (P (-x, y)) (W * (V (x, y)).map (starRingEnd ℂ)) := by
  have h := hV.frame x y hy
  have hk : P (-(x, y)) = P (-x, y) := by
    rcases hline with rfl | rfl
    · rw [Prod.neg_mk, neg_zero]
    · have := hP.periodic_snd (-(x, π))
      rw [← this]
      congr 1
      exact Prod.ext (add_zero _) (by simp [two_mul])
  have hc : ((V (x, y)).map (starRingEnd ℂ))ᴴ = (V (x, y))ᴴ.map (starRingEnd ℂ) := rfl
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hP.unitary, Matrix.one_mul,
      hc, ← Matrix.map_mul, h.isometry, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [conjTranspose_mul, hc, Matrix.mul_assoc, ← Matrix.mul_assoc ((V (x, y)).map _),
      ← Matrix.map_mul, h.proj, ← Matrix.mul_assoc, hP.symm, hk]

/-- **The sewing matrix of a line that time reversal preserves** is unitary and satisfies
`w(-k₁) = -w(k₁)ᵀ`. -/
theorem IsStripFrame.isSewing (hV : IsStripFrame P V a b) (hP : IsKramersFamily W P)
    (hy : y ∈ Icc a b) (hline : y = 0 ∨ y = π) : IsSewing (sewing W V y) where
  continuous := by
    refine ((hV.continuous.comp (by fun_prop)).matrix_conjTranspose.matrix_mul
      continuous_const).matrix_mul ((hV.continuous.comp (by fun_prop)).matrix_map
        continuous_conj)
  periodic x := by
    have h : V (-(x + 2 * π), y) = V (-x, y) := by
      have h := hV.periodic (-(x + 2 * π)) y
      rw [show -(x + 2 * π) + 2 * π = -x by ring] at h
      exact h.symm
    rw [sewing, sewing, h, hV.periodic]
  unitary x := by
    have h := isProjFrame_timeReversed hP hV hy hline x
    have h' := hV.frame (-x) y hy
    rw [sewing, Matrix.mul_assoc, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (V (-x, y)), h'.proj, ← h.proj, Matrix.mul_assoc,
      h.isometry, Matrix.mul_one, h.isometry]
  neg x := by
    have hsq : Wᵀ = -W := by
      have h1 : W.map (starRingEnd ℂ) * Wᵀ = 1 := by
        have h := congrArg (fun M => M.map (starRingEnd ℂ)) hP.unitary
        simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
        have e : Wᴴ.map (starRingEnd ℂ) = Wᵀ := by
          ext i j
          simp
        rw [e] at h
        exact mul_eq_one_comm.1 h
      have h := congrArg (· * Wᵀ) hP.sq_neg
      simp only [Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul] at h
      calc Wᵀ = -(-Wᵀ) := (neg_neg _).symm
        _ = -W := by rw [← h]
    have h1 : ((V (x, y)).map (starRingEnd ℂ))ᵀ = (V (x, y))ᴴ := rfl
    have h2 : (V (-x, y))ᴴᵀ = (V (-x, y)).map (starRingEnd ℂ) := rfl
    rw [sewing, sewing, neg_neg, transpose_mul, transpose_mul, h1, h2, hsq, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- **Two bases give the same product of signs**: the change of basis multiplies the sign of each
line by `(-1)^m`, with the winding number `m` of its determinant, which is the same on both
lines. -/
theorem z2Sign_eq_of_isStripFrame (hP : IsKramersFamily W P) (hV : IsStripFrame P V 0 π)
    (hV' : IsStripFrame P V' 0 π) : z2Sign W V = z2Sign W V' := by
  set g : ℝ × ℝ → Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ := fun k => (V k)ᴴ * V' k with hg
  have hgc : Continuous g := hV.continuous.matrix_conjTranspose.matrix_mul hV'.continuous
  have hVg : ∀ x, ∀ y ∈ Icc 0 π, V' (x, y) = V (x, y) * g (x, y) := fun x y hy => by
    have h := hV.frame x y hy
    have h' := hV'.frame x y hy
    rw [hg]
    simp only
    rw [← Matrix.mul_assoc, h.proj, ← h'.proj, Matrix.mul_assoc, h'.isometry, Matrix.mul_one]
  have hgu : ∀ x, ∀ y ∈ Icc 0 π, (g (x, y))ᴴ * g (x, y) = 1 := fun x y hy => by
    have h := hV'.frame x y hy
    have e : (g (x, y))ᴴ * g (x, y) = (V (x, y) * g (x, y))ᴴ * (V (x, y) * g (x, y)) := by
      conv_rhs => rw [conjTranspose_mul, Matrix.mul_assoc (g (x, y))ᴴ,
        ← Matrix.mul_assoc (V (x, y))ᴴ, (hV.frame x y hy).isometry, Matrix.one_mul]
    rw [e, ← hVg x y hy, h.isometry]
  have hgp : ∀ y, Function.Periodic (fun x => g (x, y)) (2 * π) := fun y x => by
    simp only [hg, hV.periodic, hV'.periodic]
  have h0 : (0 : ℝ) ∈ Icc 0 π := left_mem_Icc.2 Real.pi_pos.le
  have hπ : (π : ℝ) ∈ Icc 0 π := right_mem_Icc.2 Real.pi_pos.le
  have hline : ∀ y ∈ Icc 0 π, y = 0 ∨ y = π →
      sewingSign (sewing W V' y)
        = (-1) ^ loopWinding (fun x => (g (x, y)).det) * sewingSign (sewing W V y) := by
    intro y hy hl
    have e : sewing W V' y = sewingGauge (fun x => g (x, y)) (sewing W V y) := by
      funext x
      have hc : (V (x, y) * g (x, y)).map (starRingEnd ℂ)
          = (V (x, y)).map (starRingEnd ℂ) * (g (x, y)).map (starRingEnd ℂ) :=
        Matrix.map_mul ..
      rw [sewing, sewingGauge, sewing, hVg x y hy, hVg (-x) y hy, conjTranspose_mul, hc]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact sewingSign_gauge (hV.isSewing hP hy hl) (hgc.comp (by fun_prop)) (hgp y)
      fun x => hgu x y hy
  have hw : loopWinding (fun x => (g (x, 0)).det) = loopWinding fun x => (g (x, π)).det := by
    have hclamp : ∀ y : ℝ, (projIcc 0 π Real.pi_pos.le y : ℝ) ∈ Icc 0 π := fun y =>
      (projIcc 0 π Real.pi_pos.le y).2
    have h := loopWinding_eq_of_continuous
      (F := fun k : ℝ × ℝ => (g (k.1, (projIcc 0 π Real.pi_pos.le k.2 : ℝ))).det)
      (hgc.comp (continuous_fst.prodMk
        (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_snd)))).matrix_det
      (fun x y => by
        have := hgp (projIcc 0 π Real.pi_pos.le y : ℝ) x
        simp only at this ⊢
        rw [this])
      (fun k h => by
        have := congrArg det (hgu k.1 _ (hclamp k.2))
        rw [det_mul, h, mul_zero, det_one] at this
        exact zero_ne_one this) 0 π
    simpa only [projIcc_of_mem Real.pi_pos.le h0, projIcc_of_mem Real.pi_pos.le hπ] using h
  rw [z2Sign, z2Sign, hline 0 h0 (Or.inl rfl), hline π hπ (Or.inr rfl), ← hw]
  set m := loopWinding (fun x => (g (x, 0)).det)
  have hm : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by
    rw [← mul_zpow, neg_one_mul, neg_neg, _root_.one_zpow]
  linear_combination -(sewingSign (sewing W V 0) * sewingSign (sewing W V π)) * hm

/-- **The `ℤ₂` invariant is computed by every continuous basis** on the half zone. -/
theorem z2Invariant_eq (hP : IsKramersFamily W P) (hV : IsStripFrame P V 0 π) :
    z2Invariant W P = z2Sign W V := by
  have h : ∃ r : ℕ, ∃ V : ℝ × ℝ → Matrix n (Fin r × Fin 2) ℂ, IsStripFrame P V 0 π :=
    ⟨r, V, hV⟩
  rw [z2Invariant, dite_eq_left h]
  have key : ∀ (s : ℕ) (U : ℝ × ℝ → Matrix n (Fin s × Fin 2) ℂ), IsStripFrame P U 0 π →
      z2Sign W U = z2Sign W V := by
    intro s U hU
    have h0 : (0 : ℝ) ∈ Icc 0 π := left_mem_Icc.2 Real.pi_pos.le
    have : s = r := by
      have e := (hU.trace_eq h0 0).symm.trans (hV.trace_eq h0 0)
      have e' : 2 * s = 2 * r := by exact_mod_cast e
      omega
    subst this
    exact z2Sign_eq_of_isStripFrame hP hU hV
  exact key _ _ h.choose_spec.choose_spec

/-- The product of signs is `±1`. -/
theorem z2Sign_sq (hP : IsKramersFamily W P) (hV : IsStripFrame P V 0 π) :
    z2Sign W V ^ 2 = 1 := by
  rw [z2Sign, mul_pow, (hV.isSewing hP (left_mem_Icc.2 Real.pi_pos.le) (Or.inl rfl)).sewingSign_sq,
    (hV.isSewing hP (right_mem_Icc.2 Real.pi_pos.le) (Or.inr rfl)).sewingSign_sq, one_mul]

/-- **The `ℤ₂` invariant is `±1`.** -/
theorem z2Invariant_eq_one_or (hP : IsKramersFamily W P) :
    z2Invariant W P = 1 ∨ z2Invariant W P = -1 := by
  obtain ⟨r, V, hV⟩ := hP.exists_stripFrame Real.pi_pos.le
  rw [z2Invariant_eq hP hV]
  exact sq_eq_one_iff.1 (z2Sign_sq hP hV)

end PhysicsMath.CondensedMatter.QuantumSpinHall
