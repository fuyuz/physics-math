module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PhysicsMath.Mathematics.RestrictedResolvent

/-!
# Electrons hopping in a random potential (the Anderson model)

One electron in a crystal with a finite set `V` of sites. It hops with the amplitudes `T x y` and
feels the potential `λ ω x` at the site `x`: the Hamiltonian is `H_ω = T + λ diag(ω)`. The values
`ω x` are independent with the same distribution `ν`, which has a density at most `R`; `λ > 0` is
the strength of the disorder.

The geometry of the crystal enters only through a function `dist` on pairs of sites that changes by
at most one along a hopping bond, and through a bound `D` for the number of bonds at a site.

## Physical assumptions
No new postulate. The Hamiltonian and the distribution of the potential describe the system
(inputs): non-interacting electrons, one at a time, one orbital per site, hopping amplitudes of
modulus at most one (the unit of energy), a static random potential.

## Not covered
Interactions, correlated potentials, distributions without a bounded density (for instance two
values only), an infinite lattice.

## Main definitions
- `Hopping V D`: the hopping amplitudes and the geometry
- `Disorder`: the distribution of the potential at one site
- `hamiltonian`, `green`: `H_ω` and the Green function of `H_ω` restricted to a set of sites

## Main results
- `green_diag_mul`, `green_offDiag`: removing one site

## References
- P. W. Anderson, *Absence of diffusion in certain random lattices*, Phys. Rev. **109**, 1492
  (1958)
- M. Aizenman, S. Warzel, *Random Operators*, Graduate Studies in Mathematics 168, AMS (2015)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.AndersonLocalization

open Matrix Complex MeasureTheory
open PhysicsMath.Mathematics
open scoped ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}

/-- The hopping of an electron between the sites `V` of a crystal in which every site has at most
`D` neighbours. -/
structure Hopping (V : Type*) [Fintype V] [DecidableEq V] (D : ℕ) where
  /-- The hopping amplitudes; the diagonal entries are fixed on-site energies. -/
  T : Matrix V V ℂ
  /-- The Hamiltonian is Hermitian. -/
  isHermitian : T.IsHermitian
  /-- A distance between sites, such as the number of bonds of a shortest path. -/
  dist : V → V → ℕ
  /-- A site has distance zero from itself. -/
  dist_self : ∀ x, dist x x = 0
  /-- Along a hopping bond the distance to a third site changes by at most one. -/
  dist_le : ∀ x u y, x ≠ u → T x u ≠ 0 → dist x y ≤ dist u y + 1
  /-- The hopping amplitudes are at most one: the unit of energy. -/
  norm_le : ∀ x u, x ≠ u → ‖T x u‖ ≤ 1
  /-- Every site is connected to at most `D` other sites. -/
  card_le : ∀ x, (Finset.univ.filter fun u => u ≠ x ∧ T x u ≠ 0).card ≤ D

/-- The distribution of the random potential at one site: a probability distribution with a
bounded density. -/
structure Disorder where
  /-- The distribution of the potential at one site, in units of the strength `λ`. -/
  ν : Measure ℝ
  /-- It is a probability distribution. -/
  isProbability : IsProbabilityMeasure ν
  /-- The bound for the density. -/
  R : ℝ
  /-- The density is at most `R`. -/
  le_volume : ν ≤ ENNReal.ofReal R • volume

instance (P : Disorder) : IsProbabilityMeasure P.ν := P.isProbability

/-- The bound for the density is positive. -/
theorem Disorder.R_pos (P : Disorder) : 0 < P.R := by
  by_contra h
  have h1 := P.le_volume Set.univ
  rw [ENNReal.ofReal_of_nonpos (not_lt.1 h), zero_smul] at h1
  simp at h1

/-- The distribution of the potential on all sites: independent values with the distribution
`P.ν`. -/
noncomputable def Disorder.measure (P : Disorder) (V : Type*) [Fintype V] : Measure (V → ℝ) :=
  Measure.pi fun _ : V => P.ν

instance (P : Disorder) : IsProbabilityMeasure (P.measure V) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : V => P.ν))

/-- The Hamiltonian `T + λ diag(ω)`. -/
def hamiltonian (M : Hopping V D) (lam : ℝ) (ω : V → ℝ) : Matrix V V ℂ :=
  M.T + diagonal fun x => ((lam * ω x : ℝ) : ℂ)

variable (M : Hopping V D) (lam : ℝ)

theorem isHermitian_hamiltonian (ω : V → ℝ) : (hamiltonian M lam ω).IsHermitian :=
  M.isHermitian.add (isHermitian_diagonal_of_self_adjoint _ (funext fun _ => conj_ofReal _))

theorem continuous_hamiltonian : Continuous fun ω : V → ℝ => hamiltonian M lam ω := by
  unfold hamiltonian
  exact continuous_const.add (Continuous.matrix_diagonal (by fun_prop))

theorem hamiltonian_apply_of_ne (ω : V → ℝ) {x u : V} (h : x ≠ u) :
    hamiltonian M lam ω x u = M.T x u := by
  rw [hamiltonian, Matrix.add_apply, diagonal_apply_ne _ h, add_zero]

theorem hamiltonian_apply_self (ω : V → ℝ) (x : V) :
    hamiltonian M lam ω x x = M.T x x + ((lam * ω x : ℝ) : ℂ) := by
  rw [hamiltonian, Matrix.add_apply, diagonal_apply_eq]

/-- The **Green function** `⟨x| (H_S - z)⁻¹ |y⟩` of the Hamiltonian restricted to the sites in
`S`, and zero if `x` or `y` is not in `S`. -/
noncomputable def green (ω : V → ℝ) (S : Finset V) (z : ℂ) (x y : V) : ℂ :=
  restrictedResolvent (hamiltonian M lam ω) S z x y

/-- The Green function of a set of sites does not depend on the potential outside it. -/
theorem green_update_of_notMem (ω : V → ℝ) {S : Finset V} {x : V} (hx : x ∉ S) (v : ℝ) (z : ℂ)
    (a b : V) : green M lam (Function.update ω x v) S z a b = green M lam ω S z a b := by
  refine restrictedResolvent_congr (fun p hp q _ => ?_) a b
  have hpx : p ≠ x := fun h => hx (h ▸ hp)
  simp only [hamiltonian, Matrix.add_apply, diagonal_apply, Function.update_of_ne hpx]

/-- The contribution `∑_{u,w} T x u G_{S∖x}(u, w) T w x` of the other sites to the Green function
at `x`. -/
noncomputable def selfEnergy (ω : V → ℝ) (S : Finset V) (z : ℂ) (x : V) : ℂ :=
  ∑ u, ∑ w, M.T x u * green M lam ω (S.erase x) z u w * M.T w x

theorem selfEnergy_update (ω : V → ℝ) (S : Finset V) (z : ℂ) (x : V) (v : ℝ) :
    selfEnergy M lam (Function.update ω x v) S z x = selfEnergy M lam ω S z x := by
  simp only [selfEnergy, green_update_of_notMem M lam ω (Finset.notMem_erase x S)]

/-- **Removing a site, diagonal element**:
`G_S(x, x) (λ ω x + T x x - z - Σ) = 1`, where `Σ` does not depend on `ω x`. -/
theorem green_diag_mul (ω : V → ℝ) {S : Finset V} {z : ℂ} (hz : z.im ≠ 0) {x : V}
    (hx : x ∈ S) :
    green M lam ω S z x x
      * (((lam * ω x : ℝ) : ℂ) + M.T x x - z - selfEnergy M lam ω S z x) = 1 := by
  have hH := isHermitian_hamiltonian M lam ω
  have h := restrictedResolvent_diag_mul hx (isUnit_det_restrictedMatrix hH hz S)
    (isUnit_det_restrictedMatrix hH hz _)
  have hsum : ∑ u, ∑ w, hamiltonian M lam ω x u
        * restrictedResolvent (hamiltonian M lam ω) (S.erase x) z u w * hamiltonian M lam ω w x
      = selfEnergy M lam ω S z x := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    by_cases hu : u ∈ S.erase x
    · by_cases hw : w ∈ S.erase x
      · rw [hamiltonian_apply_of_ne M lam ω (Finset.ne_of_mem_erase hu).symm,
          hamiltonian_apply_of_ne M lam ω (Finset.ne_of_mem_erase hw), green]
      · rw [green, restrictedResolvent_eq_zero_right hw]
        ring
    · rw [green, restrictedResolvent_eq_zero_left hu]
      ring
  rw [hsum, hamiltonian_apply_self, add_comm (M.T x x)] at h
  exact h

/-- **Removing a site, the other elements**:
`G_S(x, y) = -G_S(x, x) ∑_u T x u G_{S∖x}(u, y)` for `y ≠ x`. -/
theorem green_offDiag (ω : V → ℝ) {S : Finset V} {z : ℂ} (hz : z.im ≠ 0) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    green M lam ω S z x y
      = -(green M lam ω S z x x * ∑ u, M.T x u * green M lam ω (S.erase x) z u y) := by
  have hH := isHermitian_hamiltonian M lam ω
  have h := restrictedResolvent_offDiag hx hy hxy (isUnit_det_restrictedMatrix hH hz S)
    (isUnit_det_restrictedMatrix hH hz _)
  refine h.trans (congrArg _ (congrArg _ (Finset.sum_congr rfl fun u _ => ?_)))
  by_cases hu : u ∈ S.erase x
  · rw [hamiltonian_apply_of_ne M lam ω (Finset.ne_of_mem_erase hu).symm, green]
  · rw [green, restrictedResolvent_eq_zero_left hu, mul_zero, mul_zero]

/-- The Green function at fixed energy is measurable in the potential. -/
theorem measurable_green_left (S : Finset V) (z : ℂ) (x y : V) :
    Measurable fun ω => green M lam ω S z x y :=
  measurable_restrictedResolvent (M := fun ω : V → ℝ => hamiltonian M lam ω) (w := fun _ => z)
    (continuous_hamiltonian M lam) continuous_const S x y

theorem measurable_det_restrictedMatrix_hamiltonian (S : Finset V) :
    Measurable fun p : (V → ℝ) × ℝ => (restrictedMatrix (hamiltonian M lam p.1) S p.2).det :=
  (continuous_restrictedMatrix (M := fun p : (V → ℝ) × ℝ => hamiltonian M lam p.1)
    (w := fun p => (p.2 : ℂ)) ((continuous_hamiltonian M lam).comp continuous_fst)
    (continuous_ofReal.comp continuous_snd) S).matrix_det.measurable

/-- At almost every real energy `E`, for almost every potential, `E` is not an eigenvalue of the
Hamiltonian restricted to `S`. -/
theorem ae_ae_det_restrictedMatrix_ne_zero (μ : Measure (V → ℝ)) [SFinite μ] (S : Finset V) :
    ∀ᵐ E : ℝ, ∀ᵐ ω ∂μ, (restrictedMatrix (hamiltonian M lam ω) S E).det ≠ 0 := by
  refine (Measure.ae_ae_comm (p := fun ω (E : ℝ) =>
    (restrictedMatrix (hamiltonian M lam ω) S E).det ≠ 0)
    (measurable_det_restrictedMatrix_hamiltonian M lam S
      (measurableSet_singleton 0).compl)).1 (ae_of_all _ fun ω => ?_)
  have hfin : {E : ℝ | (restrictedMatrix (hamiltonian M lam ω) S E).det = 0}.Finite :=
    (finite_setOf_det_restrictedMatrix_eq_zero (isHermitian_hamiltonian M lam ω) S).preimage
      ofReal_injective.injOn
  exact measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero volume)

end PhysicsMath.CondensedMatter.AndersonLocalization
