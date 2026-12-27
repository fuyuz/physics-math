module

public import PhysicsMath.Electromagnetism.GaugeSymmetry.Classification
public import PhysicsMath.GaugeTheory.YangMills.GaugeGroups
public import PhysicsMath.GaugeTheory.YangMills.ThetaTerm

/-!
# The `su(2)` Lagrangian density is determined by its symmetries

A Lagrangian density that depends on the field strength alone, quadratically, is a quadratic form
`Q` in the six components `(E_x, E_y, E_z, B_x, B_y, B_z)` of `F` at a point, each an element of
`su(2)`. Gauge symmetry acts on all six by conjugation with the same `g ∈ SU(2)`, and Lorentz
symmetry mixes the six components.

## Physical assumptions
The symmetry conditions are hypotheses of the theorems:
- gauge symmetry: `Q` is invariant under conjugation by `SU(2)`;
- restricted Lorentz symmetry: `Q` is invariant under rotations, boosts and their products;
- locality and the quadratic dependence on `F` alone are built into the type of `Q`.

## Main results
- `su2_quadraticForm_invariant_iff`: a quadratic form on `su(2)` that is invariant under
  conjugation by `SU(2)` is a multiple of the trace form
- `classification_su2`: the densities with both symmetries are
  `α Re tr (F_μν F^μν) + β ε^μνρσ Re tr (F_μν F_ρσ)`
- `exists_fieldLagrangian_eq_invariantDensity`: the Yang–Mills density is the case `α = c/2`,
  `β = 0`

The second term does not contribute to the field equations (`ThetaTerm.lean`). Only `su(2)` is
treated. That the density depends on `A` only through `F` is assumed, not derived from gauge
symmetry.

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §15
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.GaugeSymmetry (IsRestrictedLorentz IsLorentz fieldMatrix
  fieldComponents fieldMatrix_transpose fieldMatrix_fieldComponents scalarInvariant
  pseudoscalarInvariant scalarInvariant_fieldMatrix pseudoscalarInvariant_fieldMatrix
  scalarInvariant_lorentz pseudoscalarInvariant_lorentz exists_eq_of_invariant)
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.YangMills

/-- The real vector space `su(2)`. -/
abbrev Su2 : Type := (specialUnitaryAlgebra 2).carrier

/-! ### A basis of `su(2)` -/

/-- The basis `i σ₁`, `i σ₂`, `i σ₃` of `su(2)`, with the Pauli matrices `σ`. -/
def pauliBasis : Fin 3 → CMatrix 2 :=
  ![!![0, Complex.I; Complex.I, 0], !![0, 1; -1, 0], !![Complex.I, 0; 0, -Complex.I]]

theorem pauliBasis_mem (a : Fin 3) : pauliBasis a ∈ (specialUnitaryAlgebra 2).carrier := by
  rw [mem_specialUnitaryAlgebra]
  constructor
  · ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [pauliBasis, star_apply]
  · fin_cases a <;> simp [pauliBasis, Matrix.trace_fin_two]

/-- The element `∑ x_a i σ_a` of `su(2)`. -/
noncomputable def pauli : (Fin 3 → ℝ) →ₗ[ℝ] Su2 :=
  Fintype.linearCombination ℝ fun a => ⟨pauliBasis a, pauliBasis_mem a⟩

/-- The components of an element of `su(2)` in this basis. -/
def pauliCoords : Su2 →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun X := ![(X.1 0 1).im, (X.1 0 1).re, (X.1 0 0).im]
  map_add' X Y := by
    ext a
    fin_cases a <;> simp
  map_smul' r X := by
    ext a
    fin_cases a <;> simp

theorem coe_pauli (x : Fin 3 → ℝ) :
    (pauli x : CMatrix 2) = !![⟨0, x 2⟩, ⟨x 1, x 0⟩; ⟨-x 1, x 0⟩, ⟨0, -x 2⟩] := by
  simp only [pauli, Fintype.linearCombination_apply, Fin.sum_univ_three, Submodule.coe_add,
    Submodule.coe_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [pauliBasis]

/-- Every element of `su(2)` is a combination of the basis. -/
theorem pauli_pauliCoords (X : Su2) : pauli (pauliCoords X) = X := by
  obtain ⟨hs, ht⟩ := mem_specialUnitaryAlgebra.1 X.2
  have h : ∀ i j, star (X.1 j i) = -(X.1 i j) := fun i j => by
    have := congrFun (congrFun hs i) j
    rwa [star_apply, Matrix.neg_apply] at this
  have h00 := congrArg Complex.re (h 0 0)
  have h11 := congrArg Complex.re (h 1 1)
  have h01r := congrArg Complex.re (h 0 1)
  have h01i := congrArg Complex.im (h 0 1)
  rw [trace_fin_two] at ht
  have hti := congrArg Complex.im ht
  have htr := congrArg Complex.re ht
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
    Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im] at h00 h11 h01r h01i hti htr
  refine Subtype.ext ?_
  rw [coe_pauli]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [pauliCoords] <;> linarith

theorem pauliCoords_pauli (x : Fin 3 → ℝ) : pauliCoords (pauli x) = x := by
  ext a
  fin_cases a <;> simp [pauliCoords, coe_pauli]

/-- `Re tr (X Y) = -2 ∑ x_a y_a`. -/
theorem traceForm_pauli (x y : Fin 3 → ℝ) :
    traceForm 2 (pauli x : CMatrix 2) (pauli y : CMatrix 2) = -2 * ∑ a, x a * y a := by
  rw [traceForm_apply, coe_pauli, coe_pauli, Matrix.trace_fin_two, Fin.sum_univ_three]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re]
  ring

/-! ### Conjugation by `SU(2)` -/

/-- Conjugation `X ↦ g X g⁻¹` by an element of `SU(2)`, as a linear map of `su(2)`. -/
def su2Conj (g : specialUnitary 2) : Su2 →ₗ[ℝ] Su2 where
  toFun X := ⟨(g.1 : CMatrix 2) * X.1 * star (g.1 : CMatrix 2),
    (isCompatible_specialUnitary 2).conj_mem g.1 g.2 X.1 X.2⟩
  map_add' X Y := Subtype.ext <| by
    simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := Subtype.ext <| by
    simp only [Submodule.coe_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem su2Conj_coe (g : specialUnitary 2) (X : Su2) :
    (su2Conj g X : CMatrix 2) = (g.1 : CMatrix 2) * X.1 * star (g.1 : CMatrix 2) := rfl

/-- A unitary matrix of determinant one, as an element of `SU(2)`. -/
def su2Element (M : CMatrix 2) (h : M * star M = 1) (hd : M.det = 1) : specialUnitary 2 :=
  ⟨⟨M, mem_unitaryGroup_iff.2 h⟩, hd⟩

/-- A bilinear form on the components that is invariant under three particular conjugations is a
multiple of the Euclidean one. -/
theorem exists_eq_of_su2_invariant (B : LinearMap.BilinForm ℝ (Fin 3 → ℝ))
    (hB : ∀ g : specialUnitary 2, ∀ x y,
      B (pauliCoords (su2Conj g (pauli x))) (pauliCoords (su2Conj g (pauli y))) = B x y) :
    ∃ k : ℝ, ∀ x y, B x y = k * ∑ a, x a * y a := by
  -- the rotations by `π` about the first and third axis, and the cyclic permutation of the axes
  have act : ∀ (g : specialUnitary 2) (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      (∀ x, (g.1 : CMatrix 2) * (pauli x : CMatrix 2) * star (g.1 : CMatrix 2)
        = (pauli (f x) : CMatrix 2)) → ∀ x y, B (f x) (f y) = B x y := by
    intro g f hf x y
    have h : ∀ z, pauliCoords (su2Conj g (pauli z)) = f z := fun z => by
      have : su2Conj g (pauli z) = pauli (f z) := Subtype.ext (hf z)
      rw [this, pauliCoords_pauli]
    rw [← hB g x y, h, h]
  have r0 := act (su2Element (pauliBasis 0) (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pauliBasis, Matrix.mul_apply, Fin.sum_univ_two, star_apply])
      (by simp [pauliBasis, det_fin_two]))
    (fun x => ![x 0, -x 1, -x 2]) fun x => by
      simp only [su2Element, coe_pauli]
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [pauliBasis, Matrix.mul_apply, Fin.sum_univ_two, star_apply, Complex.mul_re,
          Complex.mul_im]
  have r2 := act (su2Element (pauliBasis 2) (by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pauliBasis, Matrix.mul_apply, Fin.sum_univ_two, star_apply])
      (by simp [pauliBasis, det_fin_two]))
    (fun x => ![-x 0, -x 1, x 2]) fun x => by
      simp only [su2Element, coe_pauli]
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [pauliBasis, Matrix.mul_apply, Fin.sum_univ_two, star_apply, Complex.mul_re,
          Complex.mul_im]
  set h : CMatrix 2 := !![⟨1/2, 1/2⟩, ⟨1/2, 1/2⟩; ⟨-1/2, 1/2⟩, ⟨1/2, -1/2⟩] with hh
  have cyc := act (su2Element h (by
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [hh, Matrix.mul_apply, Fin.sum_univ_two, star_apply, Complex.mul_re,
          Complex.mul_im] <;> norm_num)
      (by
        apply Complex.ext <;> simp [hh, det_fin_two, Complex.mul_re, Complex.mul_im] <;>
          norm_num))
    (fun x => ![x 1, x 2, x 0]) fun x => by
      simp only [su2Element, coe_pauli]
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [hh, Matrix.mul_apply, Fin.sum_univ_two, star_apply, Complex.mul_re,
          Complex.mul_im] <;> ring
  set e : Fin 3 → (Fin 3 → ℝ) := fun a => Pi.single a 1 with he
  have v0 : (![1, 0, 0] : Fin 3 → ℝ) = e 0 := by ext a; fin_cases a <;> simp [he]
  have v1 : (![0, 1, 0] : Fin 3 → ℝ) = e 1 := by ext a; fin_cases a <;> simp [he]
  have v2 : (![0, 0, 1] : Fin 3 → ℝ) = e 2 := by ext a; fin_cases a <;> simp [he]
  have r0e : ∀ a, (![e a 0, -e a 1, -e a 2] : Fin 3 → ℝ) = (![1, -1, -1] a : ℝ) • e a := by
    intro a
    ext b
    fin_cases a <;> fin_cases b <;> simp [he]
  have r2e : ∀ a, (![-e a 0, -e a 1, e a 2] : Fin 3 → ℝ) = (![-1, -1, 1] a : ℝ) • e a := by
    intro a
    ext b
    fin_cases a <;> fin_cases b <;> simp [he]
  have off0 : ∀ a b, (![1, -1, -1] a : ℝ) * ![1, -1, -1] b = -1 → B (e a) (e b) = 0 := by
    intro a b hab
    have := r0 (e a) (e b)
    rw [r0e, r0e] at this
    simp only [map_smul, LinearMap.smul_apply, smul_smul] at this
    rw [mul_comm, hab, neg_one_smul] at this
    linarith
  have off2 : ∀ a b, (![-1, -1, 1] a : ℝ) * ![-1, -1, 1] b = -1 → B (e a) (e b) = 0 := by
    intro a b hab
    have := r2 (e a) (e b)
    rw [r2e, r2e] at this
    simp only [map_smul, LinearMap.smul_apply, smul_smul] at this
    rw [mul_comm, hab, neg_one_smul] at this
    linarith
  have d1 : B (e 2) (e 2) = B (e 0) (e 0) := by
    have := cyc (e 0) (e 0)
    have c : (![e 0 1, e 0 2, e 0 0] : Fin 3 → ℝ) = e 2 := by
      rw [← v2]
      simp [he]
    rwa [c] at this
  have d2 : B (e 0) (e 0) = B (e 1) (e 1) := by
    have := cyc (e 1) (e 1)
    have c : (![e 1 1, e 1 2, e 1 0] : Fin 3 → ℝ) = e 0 := by
      rw [← v0]
      simp [he]
    rwa [c] at this
  refine ⟨B (e 0) (e 0), fun x y => ?_⟩
  have hx : ∀ z : Fin 3 → ℝ, z = z 0 • e 0 + z 1 • e 1 + z 2 • e 2 := fun z => by
    ext a
    fin_cases a <;> simp [he]
  conv_lhs => rw [hx x, hx y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [off0 0 1 (by simp), off0 0 2 (by simp), off0 1 0 (by simp), off0 2 0 (by simp),
    off2 1 2 (by simp), off2 2 1 (by simp), d1, ← d2, Fin.sum_univ_three]
  ring

/-- **Invariant quadratic forms on `su(2)`**: a quadratic form on `su(2)` is invariant under
conjugation by `SU(2)` if and only if it is a multiple of the trace form. -/
theorem su2_quadraticForm_invariant_iff (q : QuadraticForm ℝ Su2) :
    (∀ g : specialUnitary 2, ∀ X, q (su2Conj g X) = q X)
      ↔ ∃ k : ℝ, ∀ X : Su2, q X = k * traceForm 2 X.1 X.1 := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  constructor
  · intro hq
    set B := QuadraticMap.associated (R := ℝ) q with hB
    have hinv : ∀ g X Y, B (su2Conj g X) (su2Conj g Y) = B X Y := fun g X Y => by
      simp only [hB, QuadraticMap.associated_apply, ← map_add, hq]
    obtain ⟨k, hk⟩ := exists_eq_of_su2_invariant (B.compl₁₂ pauli pauli) fun g x y => by
      simp only [LinearMap.compl₁₂_apply, pauli_pauliCoords, hinv]
    refine ⟨-k / 2, fun X => ?_⟩
    have h := hk (pauliCoords X) (pauliCoords X)
    rw [LinearMap.compl₁₂_apply, pauli_pauliCoords, hB, QuadraticMap.associated_eq_self_apply]
      at h
    have ht := traceForm_pauli (pauliCoords X) (pauliCoords X)
    rw [pauli_pauliCoords] at ht
    rw [h, ht]
    ring
  · rintro ⟨k, hk⟩ g X
    rw [hk, hk, su2Conj_coe, traceForm_conj (mem_unitaryGroup_iff'.1 g.1.2)]

/-! ### Densities that are quadratic in the field strength -/

/-- The field strength `F_μν` with components `v = (E_x, E_y, E_z, B_x, B_y, B_z)`, arranged as
in `Electromagnetism/GaugeSymmetry`: `F_0i = E_i`, `F_32 = B_x`, `F_13 = B_y`, `F_21 = B_z`. -/
noncomputable def fieldArray (v : Fin 6 → Su2) (μ ν : Fin 4) : Su2 :=
  ∑ i, fieldMatrix (Pi.single i 1) μ ν • v i

/-- The components after a change of inertial frame, `F_μν → Λ^α_μ Λ^β_ν F_αβ`. -/
noncomputable def lorentzAction (Λ : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 6 → Su2) :
    Fin 6 → Su2 :=
  let F' := fun μ ν => ∑ α, ∑ β, (Λ α μ * Λ β ν) • fieldArray v α β
  ![F' 0 1, F' 0 2, F' 0 3, F' 3 2, F' 1 3, F' 2 1]

/-- The density `α Re tr (F_μν F^μν) + β ε^μνρσ Re tr (F_μν F_ρσ)` as a function of the
components of `F`. -/
noncomputable def invariantDensity (α β : ℝ) (v : Fin 6 → Su2) : ℝ :=
  α * contract (fun μ ν => (fieldArray v μ ν : CMatrix 2)) (fun μ ν => (fieldArray v μ ν).1)
    + β * pseudoscalarContract (fun μ ν => (fieldArray v μ ν : CMatrix 2))

/-- The `a`-th basis component of the six components of `F`. -/
noncomputable def component (v : Fin 6 → Su2) (a : Fin 3) : Fin 6 → ℝ :=
  fun i => pauliCoords (v i) a

theorem fieldMatrix_eq_sum (w : Fin 6 → ℝ) (μ ν : Fin 4) :
    fieldMatrix w μ ν = ∑ i, fieldMatrix (Pi.single i 1) μ ν * w i := by
  fin_cases μ <;> fin_cases ν <;> simp [fieldMatrix, Pi.single_apply]

theorem pauliCoords_fieldArray (v : Fin 6 → Su2) (μ ν : Fin 4) (a : Fin 3) :
    pauliCoords (fieldArray v μ ν) a = fieldMatrix (component v a) μ ν := by
  rw [fieldMatrix_eq_sum]
  simp only [fieldArray, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    component]

theorem traceForm_fieldArray (v : Fin 6 → Su2) (μ ν ρ σ : Fin 4) :
    traceForm 2 (fieldArray v μ ν : CMatrix 2) (fieldArray v ρ σ : CMatrix 2)
      = -2 * ∑ a, fieldMatrix (component v a) μ ν * fieldMatrix (component v a) ρ σ := by
  have h := traceForm_pauli (pauliCoords (fieldArray v μ ν)) (pauliCoords (fieldArray v ρ σ))
  simpa only [pauli_pauliCoords, pauliCoords_fieldArray] using h

/-- The density splits into one electromagnetic density for each basis component. -/
theorem invariantDensity_eq_sum (α β : ℝ) (v : Fin 6 → Su2) :
    invariantDensity α β v
      = -2 * ∑ a, (α * scalarInvariant (fieldMatrix (component v a))
        + β * pseudoscalarInvariant (fieldMatrix (component v a))) := by
  have h1 : contract (fun μ ν => (fieldArray v μ ν : CMatrix 2)) (fun μ ν => (fieldArray v μ ν).1)
      = -2 * ∑ a, scalarInvariant (fieldMatrix (component v a)) := by
    simp only [contract, scalarInvariant, traceForm_fieldArray, Fin.sum_univ_three,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  have h2 : pseudoscalarContract (fun μ ν => (fieldArray v μ ν : CMatrix 2))
      = -2 * ∑ a, pseudoscalarInvariant (fieldMatrix (component v a)) := by
    simp only [pseudoscalarContract, pseudoscalarInvariant, traceForm_fieldArray,
      Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [invariantDensity, h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem component_lorentzAction (Λ : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 6 → Su2) (a : Fin 3) :
    component (lorentzAction Λ v) a
      = fieldComponents (Λᵀ * fieldMatrix (component v a) * Λ) := by
  have h : ∀ μ ν, pauliCoords (∑ α, ∑ β, (Λ α μ * Λ β ν) • fieldArray v α β) a
      = (Λᵀ * fieldMatrix (component v a) * Λ) μ ν := by
    intro μ ν
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      pauliCoords_fieldArray, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
  ext i
  fin_cases i <;> exact h _ _

theorem component_su2Conj (g : specialUnitary 2) (v : Fin 6 → Su2) :
    (fun μ ν => (fieldArray (fun i => su2Conj g (v i)) μ ν : CMatrix 2))
      = fun μ ν => (g.1 : CMatrix 2) * (fieldArray v μ ν : CMatrix 2)
        * star (g.1 : CMatrix 2) := by
  funext μ ν
  rw [← su2Conj_coe]
  simp only [fieldArray, map_sum, map_smul]

/-- `invariantDensity` is gauge invariant. -/
theorem invariantDensity_conj (α β : ℝ) (g : specialUnitary 2) (v : Fin 6 → Su2) :
    invariantDensity α β (fun i => su2Conj g (v i)) = invariantDensity α β v := by
  have hg := mem_unitaryGroup_iff'.1 g.1.2
  unfold invariantDensity contract pseudoscalarContract
  simp only [congrFun (congrFun (component_su2Conj g v) _) _, traceForm_conj hg]

/-- `invariantDensity` has restricted Lorentz symmetry. -/
theorem invariantDensity_lorentzAction (α β : ℝ) {Λ : Matrix (Fin 4) (Fin 4) ℝ}
    (hΛ : IsRestrictedLorentz Λ) (v : Fin 6 → Su2) :
    invariantDensity α β (lorentzAction Λ v) = invariantDensity α β v := by
  have h : ∀ w : Fin 6 → ℝ, fieldMatrix (fieldComponents (Λᵀ * fieldMatrix w * Λ))
      = Λᵀ * fieldMatrix w * Λ := fun w => fieldMatrix_fieldComponents (by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, fieldMatrix_transpose,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc])
  simp only [invariantDensity_eq_sum, component_lorentzAction, h,
    scalarInvariant_lorentz hΛ.isLorentz,
    pseudoscalarInvariant_lorentz Λ (fieldMatrix_transpose _), hΛ.det_eq_one, one_mul]

/-- **Classification of the `su(2)` Lagrangian density**: a quadratic form in the field strength
is invariant under gauge transformations and restricted Lorentz transformations if and only if it
is `α Re tr (F_μν F^μν) + β ε^μνρσ Re tr (F_μν F_ρσ)` for some constants `α`, `β`. -/
theorem classification_su2 (Q : QuadraticForm ℝ (Fin 6 → Su2)) :
    ((∀ g : specialUnitary 2, ∀ v, Q (fun i => su2Conj g (v i)) = Q v)
        ∧ ∀ Λ, IsRestrictedLorentz Λ → ∀ v, Q (lorentzAction Λ v) = Q v)
      ↔ ∃ α β : ℝ, ∀ v, Q v = invariantDensity α β v := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  constructor
  swap
  · rintro ⟨α, β, h⟩
    exact ⟨fun g v => by rw [h, h, invariantDensity_conj],
      fun Λ hΛ v => by rw [h, h, invariantDensity_lorentzAction α β hΛ]⟩
  rintro ⟨hg, hl⟩
  set B := QuadraticMap.associated (R := ℝ) Q with hB
  -- the block of `B` that couples the components `i` and `j`
  let emb : Fin 6 → ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 6 → Su2)) := fun i =>
    (LinearMap.single ℝ (fun _ : Fin 6 => Su2) i) ∘ₗ pauli
  let conjAll : specialUnitary 2 → (Fin 6 → Su2) →ₗ[ℝ] (Fin 6 → Su2) := fun g =>
    LinearMap.pi fun i => su2Conj g ∘ₗ LinearMap.proj i
  have hinv : ∀ g u w, B (conjAll g u) (conjAll g w) = B u w := fun g u w => by
    have hQ : ∀ z, Q (conjAll g z) = Q z := fun z => hg g z
    simp only [hB, QuadraticMap.associated_apply, ← map_add, hQ]
  have hsingle : ∀ g i x, conjAll g (emb i x) = emb i (pauliCoords (su2Conj g (pauli x))) := by
    intro g i x
    funext j
    change su2Conj g ((Pi.single i (pauli x) : Fin 6 → Su2) j)
      = (Pi.single i (pauli (pauliCoords (su2Conj g (pauli x)))) : Fin 6 → Su2) j
    rcases eq_or_ne j i with rfl | hj
    · rw [Pi.single_eq_same, Pi.single_eq_same, pauli_pauliCoords]
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, map_zero]
  have hk : ∀ i j, ∃ k : ℝ, ∀ x y, B (emb i x) (emb j y) = k * ∑ a, x a * y a := by
    intro i j
    exact exists_eq_of_su2_invariant (B.compl₁₂ (emb i) (emb j)) fun g x y => by
      simp only [LinearMap.compl₁₂_apply, ← hsingle, hinv]
  choose k hk using hk
  have hdec : ∀ v : Fin 6 → Su2, v = ∑ i, emb i (pauliCoords (v i)) := fun v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    exact Finset.sum_congr rfl fun i _ => by
      change _ = (Pi.single i (pauli (pauliCoords (v i))) : Fin 6 → Su2)
      rw [pauli_pauliCoords]
  -- `Q` is the sum of the same quadratic form of the six numbers over the three basis components
  let T : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → Su2) :=
    LinearMap.pi fun i => (LinearMap.proj i).smulRight (pauli (Pi.single 0 1))
  have hQB : ∀ v, Q v = B v v := fun v => (QuadraticMap.associated_eq_self_apply ℝ Q v).symm
  have hsum : ∀ x : Fin 6 → (Fin 3 → ℝ),
      B (∑ i, emb i (x i)) (∑ j, emb j (x j)) = ∑ a, ∑ i, ∑ j, k i j * x i a * x j a := by
    intro x
    simp only [map_sum, LinearMap.sum_apply, hk, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  have hq : ∀ w : Fin 6 → ℝ, Q.comp T w = ∑ i, ∑ j, k i j * w i * w j := by
    intro w
    have e : T w = ∑ i, emb i (w i • Pi.single 0 1) := by
      conv_lhs => rw [hdec (T w)]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      change pauliCoords (w i • pauli (Pi.single 0 1)) = _
      rw [map_smul, pauliCoords_pauli]
    rw [QuadraticMap.comp_apply, hQB, e, hsum, Fin.sum_univ_three]
    simp
  have hQ : ∀ v, Q v = ∑ a, Q.comp T (component v a) := fun v => by
    rw [hQB]
    conv_lhs => rw [hdec v]
    rw [hsum]
    exact Finset.sum_congr rfl fun a _ => (hq _).symm
  have hcomp : ∀ v a, component (T v) a = (Pi.single 0 1 : Fin 3 → ℝ) a • v := fun v a => by
    funext i
    change pauliCoords (v i • pauli (Pi.single 0 1)) a = _
    rw [map_smul, pauliCoords_pauli, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_comm]
  obtain ⟨p, r, h⟩ := exists_eq_of_invariant (Q.comp T) fun Λ hΛ w => by
    have e : T (fieldComponents (Λᵀ * fieldMatrix w * Λ)) = lorentzAction Λ (T w) := by
      have hc : ∀ a, component (T (fieldComponents (Λᵀ * fieldMatrix w * Λ))) a
          = component (lorentzAction Λ (T w)) a := by
        intro a
        rw [component_lorentzAction, hcomp, hcomp]
        fin_cases a
        · simp
        · have z : fieldMatrix (0 : Fin 6 → ℝ) = 0 := by
            ext μ ν
            fin_cases μ <;> fin_cases ν <;> simp [fieldMatrix]
          have z' : fieldComponents (0 : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by
            ext i
            fin_cases i <;> simp [fieldComponents]
          simp [z, z']
        · have z : fieldMatrix (0 : Fin 6 → ℝ) = 0 := by
            ext μ ν
            fin_cases μ <;> fin_cases ν <;> simp [fieldMatrix]
          have z' : fieldComponents (0 : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by
            ext i
            fin_cases i <;> simp [fieldComponents]
          simp [z, z']
      funext i
      rw [← pauli_pauliCoords (T _ i), ← pauli_pauliCoords (lorentzAction Λ (T w) i)]
      exact congrArg pauli (funext fun a => congrFun (hc a) i)
    rw [QuadraticMap.comp_apply, QuadraticMap.comp_apply, e, hl Λ hΛ]
  refine ⟨p / 4, r / 16, fun v => ?_⟩
  rw [hQ, invariantDensity_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h, scalarInvariant_fieldMatrix, pseudoscalarInvariant_fieldMatrix]
  ring

/-! ### The Yang–Mills density is one of them -/

/-- An antisymmetric field strength is recovered from its six components. -/
theorem fieldArray_components (F : Fin 4 → Fin 4 → Su2) (h : ∀ μ ν, F ν μ = -F μ ν) :
    fieldArray ![F 0 1, F 0 2, F 0 3, F 3 2, F 1 3, F 2 1] = F := by
  have hd : ∀ μ, F μ μ = 0 := fun μ => by
    have h2 : (2 : ℝ) • F μ μ = 0 := by
      rw [two_smul]
      nth_rw 2 [h μ μ]
      exact add_neg_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hn : ∀ μ ν, (-1 : ℝ) • F μ ν = F ν μ := fun μ ν => by
    rw [h μ ν]
    exact neg_one_smul ℝ (F μ ν)
  funext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [fieldArray, fieldMatrix, Fin.sum_univ_six, hd] <;> exact hn _ _

/-- The free Yang–Mills density `(c/2) Re tr (F_μν F^μν)` of an `su(2)` potential is the density
with `α = c/2` and `β = 0`, evaluated on the components of its field strength. -/
theorem exists_fieldLagrangian_eq_invariantDensity (c : ℝ) {A : Potential 2}
    (hA : Differentiable ℝ A) (h : TakesValues (specialUnitaryAlgebra 2) A) (x : FourVector) :
    ∃ v : Fin 6 → Su2, (∀ μ ν, (fieldArray v μ ν : CMatrix 2) = fieldStrength A x μ ν)
      ∧ fieldLagrangian c A x = invariantDensity (c / 2) 0 v := by
  set F : Fin 4 → Fin 4 → Su2 := fun μ ν =>
    ⟨fieldStrength A x μ ν, fieldStrength_mem hA h x μ ν⟩ with hF
  have hv := fieldArray_components F fun μ ν =>
    Subtype.ext (fieldStrength_antisymm A x ν μ)
  refine ⟨_, fun μ ν => by rw [hv], ?_⟩
  rw [invariantDensity, hv, zero_mul, add_zero, fieldLagrangian]

end PhysicsMath.GaugeTheory.YangMills
