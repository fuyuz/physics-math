module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PhysicsMath.Mathematics.EigenvalueContinuity

/-!
# Spin splitting of the bands of a collinear magnet

In a collinear magnet without spin-orbit coupling the component of the spin along the direction of
the order is conserved, so the Bloch Hamiltonian consists of two blocks `H↑(k)` and `H↓(k)`. Which
of the two spins has which energies is decided by the symmetry that exchanges the two sublattices.

* **Antiferromagnet**: a translation, or an inversion, exchanges them. Both spins have the same
  levels at every `k`.
* **Altermagnet**: only a rotation (or a mirror) `R` of the crystal exchanges them, together with
  the reversal of the spins. Then `E↓(k) = E↑(R k)`: the bands are split by the spin, the sign of
  the splitting alternates in momentum space, and the two spins still hold the same number of
  electrons.
* **Ferromagnet**: nothing relates the blocks.

The levels are the eigenvalues in decreasing order, `E₀(k) ≥ E₁(k) ≥ …`, so that the statements
below need no assumption that a level is nondegenerate.

## What is settled and what is not
The class was named in 2022 (Šmejkal, Sinova, Jungwirth); the symmetry groups go back to Litvin
and Opechowski, and the momentum dependent splitting of collinear antiferromagnets was described
before (Hayami et al.). The splitting was measured by photoemission in MnTe (Krempaský et al.
2024). RuO₂, long used as the example, is **not** a safe one: muon and neutron experiments found
no magnetic order in the bulk (Hiraishi et al. 2024, Keßler et al. 2024).

## Physical assumptions
Inputs that describe the system: non-interacting electrons (a mean field for the order), a
collinear order and no spin-orbit coupling, so that there are two blocks of the Hamiltonian, and
the relations between the blocks that express the symmetries of the crystal. Momenta form any
additive group `K`; the periodicity of the zone is a hypothesis on the levels.

## Main definitions
- `level h k i`, `splitting hu hd k i = E↑ᵢ(k) - E↓ᵢ(k)`

## Main results
- `level_neg_of_conj`: with real hoppings the levels are even in `k`;
  `splitting_eq_zero_of_odd`: there is **no splitting that is odd in `k`**
- `splitting_eq_zero_of_translation`, `splitting_eq_zero_of_inversion`: antiferromagnet
- `level_down_of_rotation`: **`E↓(k) = E↑(R k)`**
- `splitting_eq_zero_of_rotation_period`: no splitting where `R k ≡ k`
- `splitting_rotation`: the splitting changes sign under `R`
- `integral_sum_level_eq`: equal occupations and densities of states, **no total moment**
- `splitting_of_shift`: for comparison, a uniform splitting

## Not covered
Noncollinear order, spin-orbit coupling, interactions beyond a mean field.

## References
- L. Šmejkal, J. Sinova, T. Jungwirth, *Beyond conventional ferromagnetism and antiferromagnetism:
  A phase with nonrelativistic spin and crystal rotation symmetry*, Phys. Rev. X **12**, 031042
  (2022)
- L. Šmejkal, J. Sinova, T. Jungwirth, *Emerging research landscape of altermagnetism*, Phys. Rev.
  X **12**, 040501 (2022)
- D. B. Litvin, W. Opechowski, *Spin groups*, Physica **76**, 538 (1974)
- S. Hayami, Y. Yanagi, H. Kusunose, *Momentum-dependent spin splitting by collinear
  antiferromagnetic ordering*, J. Phys. Soc. Jpn. **88**, 123702 (2019)
- J. Krempaský et al., *Altermagnetic lifting of Kramers spin degeneracy*, Nature **626**, 517
  (2024)
- M. Hiraishi et al., *Nonmagnetic ground state in RuO₂ revealed by muon spin rotation*, Phys. Rev.
  Lett. **132**, 166702 (2024)
- P. Keßler et al., *Absence of magnetic order in RuO₂: insights from μSR spectroscopy and neutron
  diffraction*, npj Spintronics **2**, 50 (2024)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Altermagnets

open Matrix MeasureTheory Polynomial
open PhysicsMath.Mathematics
open scoped ComplexConjugate

variable {K ι : Type*} [Fintype ι] [DecidableEq ι] {Hu Hd : K → Matrix ι ι ℂ}

/-- The `i`-th energy level, counted from above, of the block `H` at the momentum `k`. -/
noncomputable def level {H : K → Matrix ι ι ℂ} (h : ∀ k, (H k).IsHermitian) (k : K)
    (i : Fin (Fintype.card ι)) : ℝ :=
  (h k).eigenvalues₀ i

/-- The **spin splitting** `E↑ᵢ(k) - E↓ᵢ(k)` of the `i`-th level. -/
noncomputable def splitting (hu : ∀ k, (Hu k).IsHermitian) (hd : ∀ k, (Hd k).IsHermitian)
    (k : K) (i : Fin (Fintype.card ι)) : ℝ :=
  level hu k i - level hd k i

/-- Matrices with the same characteristic polynomial have the same ordered eigenvalues. -/
theorem eigenvalues₀_eq_of_charpoly_eq {A B : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h : A.charpoly = B.charpoly) : hA.eigenvalues₀ = hB.eigenvalues₀ := by
  rw [← List.ofFn_inj, ← hA.sort_roots_charpoly_eq_eigenvalues₀,
    ← hB.sort_roots_charpoly_eq_eigenvalues₀, h]

/-- A unitary transformation does not change the characteristic polynomial. -/
theorem charpoly_unitary_conj (U : unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    ((U : Matrix ι ι ℂ) * M * star (U : Matrix ι ι ℂ)).charpoly = M.charpoly := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]

variable {hu : ∀ k, (Hu k).IsHermitian} {hd : ∀ k, (Hd k).IsHermitian}

/-- Equal characteristic polynomials give equal levels, also for different momenta. -/
theorem level_eq_of_charpoly_eq {k k' : K} (h : (Hu k).charpoly = (Hd k').charpoly)
    (i : Fin (Fintype.card ι)) : level hu k i = level hd k' i :=
  congrFun (eigenvalues₀_eq_of_charpoly_eq (hu k) (hd k') h) i

/-! ### Real hoppings -/

section Reality

variable [AddGroup K] {U : K → unitaryGroup ι ℂ}

/-- The relation `H(-k) = U conj(H(k)) U†` of a Hamiltonian with real hoppings (up to a change of
basis) makes the levels even in `k`. -/
theorem level_neg_of_conj
    (h : ∀ k, Hu (-k) = U k * (Hu k).map (starRingEnd ℂ) * star (U k : Matrix ι ι ℂ))
    (k : K) (i : Fin (Fintype.card ι)) : level hu (-k) i = level hu k i := by
  refine level_eq_of_charpoly_eq ?_ i
  have ht : (Hu k).map (starRingEnd ℂ) = (Hu k)ᵀ := by
    ext a b
    exact (hu k).apply b a
  rw [h, charpoly_unitary_conj, ht, charpoly_transpose]

/-- **There is no splitting that is odd in `k`** in a collinear magnet without spin-orbit
coupling: if both blocks have real hoppings, an odd splitting vanishes. -/
theorem splitting_eq_zero_of_odd {V : K → unitaryGroup ι ℂ}
    (h1 : ∀ k, Hu (-k) = U k * (Hu k).map (starRingEnd ℂ) * star (U k : Matrix ι ι ℂ))
    (h2 : ∀ k, Hd (-k) = V k * (Hd k).map (starRingEnd ℂ) * star (V k : Matrix ι ι ℂ))
    {k : K} {i : Fin (Fintype.card ι)} (hodd : splitting hu hd (-k) i = -splitting hu hd k i) :
    splitting hu hd k i = 0 := by
  have he : splitting hu hd (-k) i = splitting hu hd k i := by
    rw [splitting, splitting, level_neg_of_conj h1, level_neg_of_conj h2]
  linarith

end Reality

/-! ### Antiferromagnet -/

variable {U : K → unitaryGroup ι ℂ}

/-- **Antiferromagnet with a translation** that exchanges the sublattices,
`H↓(k) = U H↑(k) U†`: no splitting. -/
theorem splitting_eq_zero_of_translation
    (h : ∀ k, Hd k = U k * Hu k * star (U k : Matrix ι ι ℂ)) (k : K) (i : Fin (Fintype.card ι)) :
    splitting hu hd k i = 0 := by
  rw [splitting, sub_eq_zero]
  exact level_eq_of_charpoly_eq (by rw [h, charpoly_unitary_conj]) i

/-- **Antiferromagnet with an inversion** that exchanges the sublattices,
`H↓(k) = U H↑(-k) U†`, and real hoppings: no splitting. Without the reality of the hoppings the
inversion only gives `E↓(k) = E↑(-k)`. -/
theorem splitting_eq_zero_of_inversion [AddGroup K] {V : K → unitaryGroup ι ℂ}
    (h : ∀ k, Hd k = U k * Hu (-k) * star (U k : Matrix ι ι ℂ))
    (hr : ∀ k, Hu (-k) = V k * (Hu k).map (starRingEnd ℂ) * star (V k : Matrix ι ι ℂ))
    (k : K) (i : Fin (Fintype.card ι)) : splitting hu hd k i = 0 := by
  rw [splitting, sub_eq_zero, ← level_neg_of_conj hr]
  exact (level_eq_of_charpoly_eq (by rw [h, charpoly_unitary_conj]) i).symm

/-! ### Altermagnet -/

section Rotation

variable {R : K → K} (h : ∀ k, Hd k = U k * Hu (R k) * star (U k : Matrix ι ι ℂ))
include h

/-- **Altermagnet**: if a rotation of the crystal exchanges the sublattices,
`H↓(k) = U H↑(R k) U†`, then `E↓(k) = E↑(R k)`. -/
theorem level_down_of_rotation (k : K) (i : Fin (Fintype.card ι)) :
    level hd k i = level hu (R k) i :=
  (level_eq_of_charpoly_eq (by rw [h, charpoly_unitary_conj]) i).symm

/-- The splitting vanishes at every momentum with `R k ≡ k` modulo a period `g` of the levels. -/
theorem splitting_eq_zero_of_rotation_period [Add K] {g : K}
    (hg : ∀ k, (Hu (k + g)).charpoly = (Hu k).charpoly) {k : K} (hk : R k = k + g)
    (i : Fin (Fintype.card ι)) : splitting hu hd k i = 0 := by
  rw [splitting, level_down_of_rotation (hu := hu) (hd := hd) h, hk, sub_eq_zero]
  exact (level_eq_of_charpoly_eq (hg k) i).symm

/-- **The splitting alternates**: it changes its sign under `R`, if `R²` is a symmetry of the
block (for the levels). -/
theorem splitting_rotation {k : K} (h2 : (Hu (R (R k))).charpoly = (Hu k).charpoly)
    (i : Fin (Fintype.card ι)) : splitting hu hd (R k) i = -splitting hu hd k i := by
  have e : level hu (R (R k)) i = level hu k i := level_eq_of_charpoly_eq h2 i
  rw [splitting, splitting, level_down_of_rotation (hu := hu) (hd := hd) h,
    level_down_of_rotation (hu := hu) (hd := hd) h, e, neg_sub]

/-- **The two spins have the same density of states and the same occupation**: for every function
`f` of the energy (a Fermi function, a step) and a measure of the zone that `R` preserves, the
sums over the levels have the same integral. So **the total moment vanishes** at every Fermi
energy. -/
theorem integral_sum_level_eq [MeasurableSpace K] {μ : Measure K} (e : K ≃ᵐ K) (he : ⇑e = R)
    (hμ : MeasurePreserving e μ μ) (f : ℝ → ℝ) :
    ∫ k, ∑ i, f (level hd k i) ∂μ = ∫ k, ∑ i, f (level hu k i) ∂μ := by
  simp only [level_down_of_rotation (hu := hu) h, ← he]
  exact hμ.integral_comp' (f := e) fun k => ∑ i, f (level hu k i)

/-- The integrals in `integral_sum_level_eq` exist for one spin exactly if they exist for the
other. -/
theorem integrable_sum_level_iff [MeasurableSpace K] {μ : Measure K} (e : K ≃ᵐ K) (he : ⇑e = R)
    (hμ : MeasurePreserving e μ μ) (f : ℝ → ℝ) :
    Integrable (fun k => ∑ i, f (level hd k i)) μ
      ↔ Integrable (fun k => ∑ i, f (level hu k i)) μ := by
  simp only [level_down_of_rotation (hu := hu) h, ← he]
  exact hμ.integrable_comp_emb e.measurableEmbedding
    (g := fun k => ∑ i, f (level hu k i))

end Rotation

/-- For a continuous Bloch Hamiltonian the splitting of each level is continuous. -/
theorem continuous_splitting [TopologicalSpace K] (cu : Continuous Hu) (cd : Continuous Hd)
    (i : Fin (Fintype.card ι)) : Continuous fun k => splitting hu hd k i :=
  (continuous_eigenvalues₀ hu cu i).sub (continuous_eigenvalues₀ hd cd i)

/-! ### Ferromagnet -/

/-- **Ferromagnet**, for comparison: a uniform exchange field `H↓ = H↑ + Δ` splits every level by
`-Δ` at every momentum. -/
theorem splitting_of_shift {Δ : ℝ} (h : ∀ k, Hd k = Hu k + (Δ : ℂ) • 1) (k : K)
    (i : Fin (Fintype.card ι)) : splitting hu hd k i = -Δ := by
  have q : ∀ x : EuclideanSpace ℂ ι,
      (inner ℂ x (toEuclideanLin (Hd k - Hu k) x)).re = Δ * ‖x‖ ^ 2 := by
    intro x
    rw [h, add_sub_cancel_left, map_smul, toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
      inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have h1 := eigenvalues₀_sub_le (hd k) (hu k) (c := Δ) (fun x => (q x).le) i
  have h2 := eigenvalues₀_sub_le (hu k) (hd k) (c := -Δ) (fun x => by
    rw [← neg_sub (Hd k), map_neg, LinearMap.neg_apply, inner_neg_right, Complex.neg_re, q,
      neg_mul]) i
  rw [splitting, level, level]
  linarith

end PhysicsMath.CondensedMatter.Altermagnets
