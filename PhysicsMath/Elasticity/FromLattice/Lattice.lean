module

public import PhysicsMath.Mathematics.LatticeSums
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Data.ZMod.Basic
public import PhysicsMath.Elasticity.FromLattice.Basic
public import PhysicsMath.Mathematics.EnergyEstimate

/-!
# A periodic lattice of springs

The sites `x / N`, `x : (ℤ/N)^d`, of a periodic cubic lattice in the unit cube with spacing
`a = 1/N` are joined by central springs along integer bond vectors. With the mass `ρ a^d` per site
and the stiffnesses `a^(d-2) κ`, Newton's law is
`ρ u_x'' = a⁻² ∑_b (κ_b / |n_b|²) n_b (n_b · (u_{x + n_b} - u_x))`.

This file has the lattice, summation by parts, and the energy norm in which the equation is that of
an oscillator. The limit of small spacing is in `Convergence.lean`.

## Physical assumptions
- None beyond the description of the lattice; the equations of motion are Newton's second law for
  this system.

## Main definitions
- `IsLatticeMotion`, `IsContinuumSolution`, `latticeEnergy`

## Main results
- `inner_latticeOperator`, `latticeEnergy_eq`: the energy is the norm of the oscillator equation

## References
- M. Born, K. Huang, *Dynamical Theory of Crystal Lattices*
-/

@[expose] public section

open Set PhysicsMath.Mathematics
open scoped ContDiff InnerProductSpace

namespace PhysicsMath.Elasticity.FromLattice

variable {d N : ℕ} {β : Type*}

/-- The sites of the periodic lattice. -/
abbrev Site (d N : ℕ) := Fin d → ZMod N

/-- The position `x / N` of a site in the unit cube. -/
noncomputable def position (x : Site d N) : Fin d → ℝ := fun j => ((x j).val : ℝ) / N

theorem position_eq_latticePoint (x : Site d N) : position x = latticePoint x := rfl

/-- The site reached from `x` by the integer vector `n`. -/
def shift (x : Site d N) (n : Fin d → ℤ) : Site d N := x + fun j => (n j : ZMod N)

/-- A field with period one in every direction. -/
def IsPeriodic {E : Type*} (f : (Fin d → ℝ) → E) : Prop :=
  ∀ x (k : Fin d → ℤ), f (x + fun j => (k j : ℝ)) = f x

/-- A periodic field takes the same value at the shifted site and at the shifted position. -/
theorem IsPeriodic.apply_position_shift [NeZero N] {E : Type*} {f : (Fin d → ℝ) → E}
    (hf : IsPeriodic f) (x : Site d N) (n : Fin d → ℤ) :
    f (position (shift x n)) = f (position x + (1 / (N : ℝ)) • fun j => (n j : ℝ)) := by
  have h : ∀ j, ∃ k : ℤ, (((shift x n) j).val : ℤ) = (x j).val + n j + N * k := by
    intro j
    have hc : (((((shift x n) j).val : ℤ) : ZMod N)) = (((x j).val + n j : ℤ) : ZMod N) := by
      push_cast
      simp [shift]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hc
    obtain ⟨k, hk⟩ := hc
    exact ⟨-k, by linear_combination -hk⟩
  choose k hk using h
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have e : position (shift x n)
      = (position x + (1 / (N : ℝ)) • fun j => (n j : ℝ)) + fun j => (k j : ℝ) := by
    funext j
    have := congrArg (fun z : ℤ => (z : ℝ)) (hk j)
    push_cast at this
    simp only [position, Pi.add_apply, Pi.smul_apply, smul_eq_mul, this]
    field_simp
  rw [e, hf]

variable (S : Springs d β) (n : β → Fin d → ℤ)

/-- The difference `r_b · (u_{x + n_b} - u_x)`: the elongation of a spring to first order, times
`|r_b|`. -/
def stretch (u : Site d N → Fin d → ℝ) (b : β) (x : Site d N) : ℝ :=
  ∑ j, S.bond b j * (u (shift x (n b)) j - u x j)

variable [Fintype β]

/-- The force per volume on the site `x`, `N² ∑_b (κ_b/|r_b|²) r_b (r_b · (u_{x+n_b} - u_x))`. -/
noncomputable def latticeForce (u : Site d N → Fin d → ℝ) (x : Site d N) (i : Fin d) : ℝ :=
  (N : ℝ) ^ 2 * ∑ b, S.coefficient b * stretch S n u b x * S.bond b i

/-- **Newton's second law** for the lattice with the density `ρ`, with displacements `u` and
velocities `v`. -/
structure IsLatticeMotion (ρ : ℝ) (u v : ℝ → Site d N → Fin d → ℝ) : Prop where
  hasDerivAt_displacement : ∀ t x i, HasDerivAt (fun s => u s x i) (v t x i) t
  hasDerivAt_velocity : ∀ t x i,
    HasDerivAt (fun s => v s x i) (latticeForce S n (u t) x i / ρ) t

/-- A periodic `C⁴` solution of the continuum equation `ρ ∂_t² U = ∑ C_ijkl ∂_j ∂_l U_k`. -/
structure IsContinuumSolution (ρ : ℝ) (U : ℝ → (Fin d → ℝ) → Fin d → ℝ) : Prop where
  contDiff : ContDiff ℝ 4 fun p : ℝ × (Fin d → ℝ) => U p.1 p.2
  periodic : ∀ t, IsPeriodic (U t)
  eq : ∀ t x i, ρ * iteratedDeriv 2 (fun s => U s x i) t = S.elasticOperator (U t) x i

/-- The energy per volume of the lattice, averaged over the sites: kinetic energy and the energy of
the springs. -/
noncomputable def latticeEnergy [NeZero N] (ρ : ℝ) (u v : Site d N → Fin d → ℝ) : ℝ :=
  (∑ x, (ρ / 2 * ∑ i, v x i ^ 2
    + (N : ℝ) ^ 2 / 4 * ∑ b, S.coefficient b * stretch S n u b x ^ 2)) / (N : ℝ) ^ d

/-- The displacements and velocities of the continuum field at the sites. -/
noncomputable def sample (U : ℝ → (Fin d → ℝ) → Fin d → ℝ) (t : ℝ) : Site d N → Fin d → ℝ :=
  fun x => U t (position x)

/-- The velocity `∂_t U` at the sites. -/
noncomputable def sampleVelocity (U : ℝ → (Fin d → ℝ) → Fin d → ℝ) (t : ℝ) :
    Site d N → Fin d → ℝ :=
  fun x i => deriv (fun s => U s (position x) i) t

/-- A constant of the springs that enters the error: `∑ κ_b / |r_b|`. -/
noncomputable def Springs.weight : ℝ := ∑ b, S.stiffness b / √(∑ i, S.bond b i ^ 2)

/-! ### Summation by parts -/

variable {S n}

omit [Fintype β] in
theorem step_reverse (hn : ∀ b j, S.bond b j = n b j) (b : β) : n (S.reverse b) = -n b := by
  funext j
  have h : (n (S.reverse b) j : ℝ) = -(n b j : ℝ) := by
    rw [← hn, ← hn, S.bond_reverse, Pi.neg_apply]
  exact_mod_cast h

theorem sum_latticeForce_mul [NeZero N] (hn : ∀ b j, S.bond b j = n b j)
    (u v : Site d N → Fin d → ℝ) :
    ∑ x, ∑ i, latticeForce S n u x i * v x i
      = -((N : ℝ) ^ 2 / 2)
        * ∑ b, S.coefficient b * ∑ x, stretch S n u b x * stretch S n v b x := by
  set A : β → ℝ := fun b => S.coefficient b
    * ∑ x, stretch S n u b x * ∑ j, S.bond b j * v x j with hA
  have h1 : ∑ x, ∑ i, latticeForce S n u x i * v x i = (N : ℝ) ^ 2 * ∑ b, A b := by
    have e : ∀ x, ∑ i, latticeForce S n u x i * v x i
        = (N : ℝ) ^ 2 * ∑ b, S.coefficient b * (stretch S n u b x * ∑ j, S.bond b j * v x j) := by
      intro x
      simp only [latticeForce, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
    simp only [e, hA, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have h2 : ∀ b, A (S.reverse b)
      = S.coefficient b
        * ∑ x, -(stretch S n u b x * ∑ j, S.bond b j * v (shift x (n b)) j) := by
    intro b
    simp only [hA, S.coefficient_reverse]
    congr 1
    refine (Equiv.sum_comp (Equiv.addRight fun j => (n b j : ZMod N))
      (fun x => stretch S n u (S.reverse b) x * ∑ j, S.bond (S.reverse b) j * v x j)).symm.trans
      (Finset.sum_congr rfl fun x _ => ?_)
    have hs : shift (shift x (n b)) (-n b) = x := by
      funext j
      simp [shift]
    have hx : Equiv.addRight (fun j => (n b j : ZMod N)) x = shift x (n b) := rfl
    have e1 : stretch S n u (S.reverse b) (shift x (n b)) = stretch S n u b x := by
      unfold stretch
      rw [step_reverse hn, hs, S.bond_reverse]
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.neg_apply]; ring
    have e2 : ∑ j, S.bond (S.reverse b) j * v (shift x (n b)) j
        = -∑ j, S.bond b j * v (shift x (n b)) j := by
      rw [S.bond_reverse, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.neg_apply]; ring
    rw [hx, e1, e2, mul_neg]
  have h3 : ∑ b, A b = (∑ b, (A b + A (S.reverse b))) / 2 := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp S.reverse A]
    ring
  have h4 : ∀ b, A b + A (S.reverse b)
      = -(S.coefficient b * ∑ x, stretch S n u b x * stretch S n v b x) := by
    intro b
    rw [h2, hA]
    rw [← mul_add, ← Finset.sum_add_distrib, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : stretch S n v b x
        = (∑ j, S.bond b j * v (shift x (n b)) j) - ∑ j, S.bond b j * v x j := by
      simp only [stretch, mul_sub, Finset.sum_sub_distrib]
    rw [e]
    ring
  rw [h1, h3]
  simp only [h4, Finset.sum_neg_distrib]
  ring

/-! ### The energy norm -/

/-- A field on the sites as a vector of a Euclidean space. -/
def toVector (u : Site d N → Fin d → ℝ) : EuclideanSpace ℝ (Site d N × Fin d) :=
  WithLp.toLp 2 fun p => u p.1 p.2

theorem inner_toVector [NeZero N] (u v : Site d N → Fin d → ℝ) :
    ⟪toVector u, toVector v⟫_ℝ = ∑ x, ∑ i, u x i * v x i := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem norm_toVector_sq [NeZero N] (u : Site d N → Fin d → ℝ) :
    ‖toVector u‖ ^ 2 = ∑ x, ∑ i, u x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toVector]
  simp only [pow_two]

omit [Fintype β] in
theorem stretch_add (u v : Site d N → Fin d → ℝ) (b : β) (x : Site d N) :
    stretch S n (u + v) b x = stretch S n u b x + stretch S n v b x := by
  simp only [stretch, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [Fintype β] in
theorem stretch_smul (c : ℝ) (u : Site d N → Fin d → ℝ) (b : β) (x : Site d N) :
    stretch S n (c • u) b x = c * stretch S n u b x := by
  simp only [stretch, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [Fintype β] in
theorem stretch_sub (u v : Site d N → Fin d → ℝ) (b : β) (x : Site d N) :
    stretch S n (u - v) b x = stretch S n u b x - stretch S n v b x := by
  simp only [stretch, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem latticeForce_add (u v : Site d N → Fin d → ℝ) :
    latticeForce S n (u + v) = latticeForce S n u + latticeForce S n v := by
  funext x i
  simp only [latticeForce, Pi.add_apply, stretch_add, mul_add, add_mul, Finset.sum_add_distrib]

theorem latticeForce_smul (c : ℝ) (u : Site d N → Fin d → ℝ) :
    latticeForce S n (c • u) = c • latticeForce S n u := by
  funext x i
  simp only [latticeForce, Pi.smul_apply, stretch_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The operator `L` of the equation `u'' + L u = 0` of the lattice. -/
noncomputable def latticeOperator (S : Springs d β) (n : β → Fin d → ℤ) (ρ : ℝ) [NeZero N] :
    EuclideanSpace ℝ (Site d N × Fin d) →L[ℝ] EuclideanSpace ℝ (Site d N × Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (-ρ⁻¹) • toVector (latticeForce S n fun x i => z (x, i))
      map_add' := fun z z' => by
        have h : (fun x i => (z + z') (x, i)) = (fun x i => z (x, i)) + fun x i => z' (x, i) := rfl
        rw [h, latticeForce_add, ← smul_add]
        rfl
      map_smul' := fun c z => by
        have h : (fun x i => (c • z) (x, i)) = c • fun x i => z (x, i) := rfl
        rw [h, latticeForce_smul, RingHom.id_apply, smul_comm c]
        rfl }

theorem latticeOperator_toVector [NeZero N] (ρ : ℝ) (u : Site d N → Fin d → ℝ) :
    latticeOperator S n ρ (toVector u) = (-ρ⁻¹) • toVector (latticeForce S n u) := rfl

theorem inner_latticeOperator [NeZero N] (hn : ∀ b j, S.bond b j = n b j) (ρ : ℝ)
    (u v : Site d N → Fin d → ℝ) :
    ⟪latticeOperator S n ρ (toVector u), toVector v⟫_ℝ
      = (N : ℝ) ^ 2 / (2 * ρ)
        * ∑ b, S.coefficient b * ∑ x, stretch S n u b x * stretch S n v b x := by
  rw [latticeOperator_toVector, real_inner_smul_left, inner_toVector, sum_latticeForce_mul hn]
  ring

theorem latticeOperator_symm [NeZero N] (hn : ∀ b j, S.bond b j = n b j) (ρ : ℝ)
    (z z' : EuclideanSpace ℝ (Site d N × Fin d)) :
    ⟪latticeOperator S n ρ z, z'⟫_ℝ = ⟪z, latticeOperator S n ρ z'⟫_ℝ := by
  have h : ∀ u v : Site d N → Fin d → ℝ,
      ⟪latticeOperator S n ρ (toVector u), toVector v⟫_ℝ
        = ⟪toVector u, latticeOperator S n ρ (toVector v)⟫_ℝ := by
    intro u v
    rw [real_inner_comm (latticeOperator S n ρ (toVector v)), inner_latticeOperator hn,
      inner_latticeOperator hn]
    simp only [mul_comm (stretch S n u _ _)]
  exact h (fun x i => z (x, i)) (fun x i => z' (x, i))

omit [Fintype β] in
theorem coefficient_nonneg (hκ : ∀ b, 0 ≤ S.stiffness b) (b : β) : 0 ≤ S.coefficient b :=
  div_nonneg (hκ b) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem latticeOperator_nonneg [NeZero N] (hn : ∀ b j, S.bond b j = n b j)
    (hκ : ∀ b, 0 ≤ S.stiffness b) {ρ : ℝ} (hρ : 0 < ρ)
    (z : EuclideanSpace ℝ (Site d N × Fin d)) :
    0 ≤ ⟪z, latticeOperator S n ρ z⟫_ℝ := by
  rw [real_inner_comm]
  have h := inner_latticeOperator hn ρ (fun x i => z (x, i)) (fun x i => z (x, i))
  change ⟪latticeOperator S n ρ z, z⟫_ℝ = _ at h
  rw [h]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ =>
    mul_nonneg (coefficient_nonneg hκ b) (Finset.sum_nonneg fun x _ => mul_self_nonneg _))

/-- The energy of the lattice is the energy norm of the oscillator equation. -/
theorem latticeEnergy_eq [NeZero N] (hn : ∀ b j, S.bond b j = n b j) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u v : Site d N → Fin d → ℝ) :
    latticeEnergy S n ρ u v = ρ / 2 / (N : ℝ) ^ d
      * (‖toVector v‖ ^ 2 + ⟪toVector u, latticeOperator S n ρ (toVector u)⟫_ℝ) := by
  have h : ∑ x : Site d N, ∑ b, S.coefficient b * stretch S n u b x ^ 2
      = ∑ b, S.coefficient b * ∑ x, stretch S n u b x * stretch S n u b x := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, pow_two]
  rw [real_inner_comm, inner_latticeOperator hn, norm_toVector_sq, latticeEnergy,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h]
  field_simp
  ring

end PhysicsMath.Elasticity.FromLattice
