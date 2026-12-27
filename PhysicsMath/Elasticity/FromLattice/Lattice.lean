module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Data.ZMod.Basic
public import PhysicsMath.Elasticity.FromLattice.Basic
public import PhysicsMath.Mathematics.EnergyEstimate

/-!
# A periodic lattice converges to the elastic continuum

The sites `x / N`, `x : (ℤ/N)^d`, of a periodic cubic lattice in the unit cube with spacing
`a = 1/N` are joined by central springs along integer bond vectors. With the mass `ρ a^d` per site
and the stiffnesses `a^(d-2) κ`, Newton's law is
`ρ u_x'' = a⁻² ∑_b (κ_b / |n_b|²) n_b (n_b · (u_{x + n_b} - u_x))`.

For a periodic `C⁴` solution `U` of the continuum equation `ρ ∂_t² U = ∑ C_ijkl ∂_j ∂_l U_k`, the
solution of the lattice with the same initial data at the sites differs from `U` by at most a
constant times `a²` in the discrete energy norm.

## Physical assumptions
- None beyond the description of the lattice; the equations of motion are Newton's second law for
  this system.

## Main definitions
- `IsLatticeMotion`, `IsContinuumSolution`, `latticeEnergy`

## Main results
- `sqrt_latticeEnergy_error_le`: the convergence theorem with an explicit constant
- `exists_bound_error`: the constant exists for every periodic `C⁴` solution
- `exists_isLatticeMotion`: the lattice problem has a solution for all initial data

## What is not covered
Nonlinear elasticity (the Cauchy–Born rule), temperature, defects, several atoms in a cell,
boundaries, and displacements that are not smooth on the scale of the whole body, such as waves with
a wavelength comparable to the spacing. Whether the continuum equation has a smooth periodic
solution for given initial data is not shown.

## References
- W. E, P. Ming, *Cauchy–Born rule and the stability of crystalline solids: dynamic problems*,
  Acta Math. Appl. Sin. **23** (2007) 529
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

/-! ### Consistency -/

/-- At the sites the force of the lattice on a periodic field is the difference quotient of the
continuum. -/
theorem latticeForce_sample [NeZero N] (hn : ∀ b j, S.bond b j = n b j)
    {f : (Fin d → ℝ) → Fin d → ℝ} (hf : IsPeriodic f) (x : Site d N) (i : Fin d) :
    latticeForce S n (fun y => f (position y)) x i
      = S.latticeForceDensity (1 / N) f (position x) i := by
  have h : ∀ b, stretch S n (fun y => f (position y)) b x
      = S.along f (position x) b (1 / N) - S.along f (position x) b 0 := by
    intro b
    have e : (fun j => (n b j : ℝ)) = S.bond b := funext fun j => (hn b j).symm
    simp only [stretch, Springs.along, hf.apply_position_shift, e, zero_smul, add_zero,
      mul_sub, Finset.sum_sub_distrib]
  simp only [latticeForce, Springs.latticeForceDensity, h]
  rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]

/-- **Consistency**: the Euclidean length of the difference between the forces per volume of the
lattice and of the continuum is at most `M a² ∑(κ/|r|) / 24`. -/
theorem norm_latticeForceDensity_sub_le (hκ : ∀ b, 0 ≤ S.stiffness b)
    {f : (Fin d → ℝ) → Fin d → ℝ} (hf : ContDiff ℝ 4 f) (x : Fin d → ℝ) {M a : ℝ} (ha : a ≠ 0)
    (hM : ∀ b s, |iteratedDeriv 4 (S.along f x b) s| ≤ M) :
    ‖WithLp.toLp 2 fun i => S.latticeForceDensity a f x i - S.elasticOperator f x i‖
      ≤ M * a ^ 2 * S.weight / 24 := by
  set D : β → ℝ := fun b => (S.along f x b a + S.along f x b (-a) - 2 * S.along f x b 0) / a ^ 2
    - iteratedDeriv 2 (S.along f x b) 0 with hD
  have hDb : ∀ b, |D b| ≤ M * a ^ 2 / 12 := by
    intro b
    have h := abs_second_difference_sub_le (S.contDiff_along hf x b) (hM b) a
    have ha2 : 0 < a ^ 2 := by positivity
    have e : D b = (S.along f x b a + S.along f x b (-a) - 2 * S.along f x b 0
        - a ^ 2 * iteratedDeriv 2 (S.along f x b) 0) / a ^ 2 := by
      simp only [hD]
      field_simp
    rw [e, abs_div, abs_of_pos ha2, div_le_iff₀ ha2]
    exact h.trans_eq (by ring)
  have hsum : (WithLp.toLp 2 fun i => S.latticeForceDensity a f x i - S.elasticOperator f x i)
      = ∑ b, (S.coefficient b / 2 * D b) • WithLp.toLp 2 (S.bond b) := by
    refine PiLp.ext fun i => ?_
    change S.latticeForceDensity a f x i - S.elasticOperator f x i = _
    rw [WithLp.ofLp_sum, Finset.sum_apply, S.latticeForceDensity_eq_symm, Springs.elasticOperator,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hD]
    ring
  rw [hsum, Springs.weight, Finset.mul_sum, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  have hc := coefficient_nonneg hκ b
  have hr : ‖WithLp.toLp 2 (S.bond b)‖ = √(∑ i, S.bond b i ^ 2) := by
    simp [EuclideanSpace.norm_eq]
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hc zero_le_two), hr]
  have hw : S.coefficient b * √(∑ i, S.bond b i ^ 2)
      = S.stiffness b / √(∑ i, S.bond b i ^ 2) := by
    have h0 : 0 ≤ ∑ i, S.bond b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Springs.coefficient]
    conv_lhs => arg 1; arg 2; rw [← Real.sq_sqrt h0]
    rcases eq_or_ne (√(∑ i, S.bond b i ^ 2)) 0 with h | h
    · simp [h]
    · field_simp
  calc S.coefficient b / 2 * |D b| * √(∑ i, S.bond b i ^ 2)
      ≤ S.coefficient b / 2 * (M * a ^ 2 / 12) * √(∑ i, S.bond b i ^ 2) := by
        gcongr
        exact hDb b
    _ = M * a ^ 2 * (S.stiffness b / √(∑ i, S.bond b i ^ 2)) / 24 := by
        rw [← hw]
        ring

/-! ### Convergence -/

variable {ρ T M : ℝ} {U : ℝ → (Fin d → ℝ) → Fin d → ℝ} {u v : ℝ → Site d N → Fin d → ℝ}

theorem IsContinuumSolution.contDiff_space (hU : IsContinuumSolution S ρ U) (t : ℝ) :
    ContDiff ℝ 4 (U t) :=
  hU.contDiff.comp (contDiff_const.prodMk contDiff_id)

theorem IsContinuumSolution.contDiff_time (hU : IsContinuumSolution S ρ U) (x : Fin d → ℝ)
    (i : Fin d) : ContDiff ℝ 4 fun s => U s x i :=
  contDiff_pi.1 (hU.contDiff.comp (contDiff_id.prodMk contDiff_const)) i

omit [Fintype β] in
/-- A bound for the fourth derivative of `U` along a bond bounds it along the whole line. -/
theorem abs_iteratedDeriv_along_le {f : (Fin d → ℝ) → Fin d → ℝ} {k : ℕ} {M : ℝ} (b : β)
    (hM : ∀ x, |iteratedDeriv k (S.along f x b) 0| ≤ M) (x : Fin d → ℝ) (s : ℝ) :
    |iteratedDeriv k (S.along f x b) s| ≤ M := by
  have e : S.along f (x + s • S.bond b) b = fun τ => S.along f x b (s + τ) := by
    funext τ
    simp only [Springs.along, add_smul, add_assoc]
  have h := hM (x + s • S.bond b)
  rw [e, iteratedDeriv_comp_const_add] at h
  simpa using h

/-- The error of the lattice solution, in the norm of the oscillator equation. -/
theorem sqrt_energy_error_le [NeZero N] (hn : ∀ b j, S.bond b j = n b j)
    (hκ : ∀ b, 0 ≤ S.stiffness b) (hρ : 0 < ρ) (hU : IsContinuumSolution S ρ U)
    (hu : IsLatticeMotion S n ρ u v) (h0 : u 0 = sample U 0) (h0' : v 0 = sampleVelocity U 0)
    (hM : ∀ b, ∀ t ∈ Icc 0 T, ∀ x, |iteratedDeriv 4 (S.along (U t) x b) 0| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    √(‖toVector (v t - sampleVelocity U t)‖ ^ 2
        + ⟪toVector (u t - sample U t),
          latticeOperator S n ρ (toVector (u t - sample U t))⟫_ℝ)
      ≤ √((N : ℝ) ^ d) * (M * (1 / N) ^ 2 * S.weight / 24 / ρ) * t ∧
    ‖toVector (u t - sample U t)‖
      ≤ √((N : ℝ) ^ d) * (M * (1 / N) ^ 2 * S.weight / 24 / ρ) * t ^ 2 / 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  set δ : ℝ := M * (1 / N) ^ 2 * S.weight / 24 / ρ with hδ
  set e : ℝ → EuclideanSpace ℝ (Site d N × Fin d) := fun s => toVector (u s - sample U s) with he
  set e' : ℝ → EuclideanSpace ℝ (Site d N × Fin d) :=
    fun s => toVector (v s - sampleVelocity U s) with he'
  set a : ℝ → Site d N → Fin d → ℝ := fun s x i =>
    latticeForce S n (u s) x i / ρ - iteratedDeriv 2 (fun r => U r (position x) i) s with ha
  have hvec : ∀ (f f' : ℝ → Site d N → Fin d → ℝ),
      (∀ s x i, HasDerivAt (fun r => f r x i) (f' s x i) s) →
      ∀ s, HasDerivAt (fun r => toVector (f r)) (toVector (f' s)) s := by
    intro f f' h s
    have hp : HasDerivAt (fun r => fun p : Site d N × Fin d => f r p.1 p.2)
        (fun p => f' s p.1 p.2) s := hasDerivAt_pi.2 fun p => h s p.1 p.2
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Site d N × Fin d =>
      ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hp
  have d1 : ∀ s, HasDerivAt e (e' s) s := by
    refine hvec (fun r => u r - sample U r) (fun r => v r - sampleVelocity U r) fun s x i => ?_
    exact (hu.hasDerivAt_displacement s x i).sub
      ((hU.contDiff_time (position x) i).differentiable (by norm_num) s).hasDerivAt
  have d2 : ∀ s, HasDerivAt e' (toVector (a s)) s := by
    refine hvec (fun r => v r - sampleVelocity U r) a fun s x i => ?_
    refine (hu.hasDerivAt_velocity s x i).sub ?_
    have h := (hU.contDiff_time (position x) i).differentiable_iteratedDeriv 1 (by norm_num) s
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [iteratedDeriv_one] at h
    exact h.hasDerivAt
  have hτ : ∀ s ∈ Icc 0 T, ‖toVector (a s) + latticeOperator S n ρ (e s)‖
      ≤ √((N : ℝ) ^ d) * δ := by
    intro s hs
    set τ : Site d N → Fin d → ℝ := fun x i =>
      (S.latticeForceDensity (1 / N) (U s) (position x) i
        - S.elasticOperator (U s) (position x) i) / ρ with hτdef
    have hsum : toVector (a s) + latticeOperator S n ρ (e s) = toVector τ := by
      have hlin : latticeForce S n (u s - sample U s)
          = latticeForce S n (u s) - latticeForce S n (sample U s) := by
        rw [sub_eq_add_neg, ← neg_one_smul ℝ (sample U s : Site d N → Fin d → ℝ),
          latticeForce_add, latticeForce_smul, neg_one_smul, ← sub_eq_add_neg]
      refine PiLp.ext fun p => ?_
      rw [he]
      simp only [latticeOperator_toVector, hlin]
      have hs' : latticeForce S n (sample U s) p.1 p.2
          = S.latticeForceDensity (1 / N) (U s) (position p.1) p.2 :=
        latticeForce_sample hn (hU.periodic s) p.1 p.2
      have heq := hU.eq s (position p.1) p.2
      simp only [toVector, PiLp.add_apply, PiLp.smul_apply, Pi.sub_apply, smul_eq_mul, ha, hτdef,
        hs', ← heq]
      field_simp
      ring
    have hsite : ∀ x, ∑ i, τ x i ^ 2 ≤ δ ^ 2 := by
      intro x
      have h := norm_latticeForceDensity_sub_le hκ (hU.contDiff_space s) (position x) (M := M)
        (a := 1 / N) (one_div_ne_zero hN)
        fun b r => abs_iteratedDeriv_along_le b (hM b s hs) (position x) r
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [EuclideanSpace.real_norm_sq_eq] at h2
      have e2 : ∑ i, τ x i ^ 2 = (∑ i, (S.latticeForceDensity (1 / N) (U s) (position x) i
          - S.elasticOperator (U s) (position x) i) ^ 2) / ρ ^ 2 := by
        simp only [hτdef, div_pow, Finset.sum_div]
      rw [e2, hδ, div_pow _ ρ]
      exact div_le_div_of_nonneg_right h2 (sq_nonneg ρ)
    rw [hsum, ← Real.sqrt_sq (norm_nonneg (toVector τ)), norm_toVector_sq]
    have hδ0 : 0 ≤ δ := by
      have hb : 0 ≤ M * (1 / (N : ℝ)) ^ 2 * S.weight / 24 := by
        have h := norm_latticeForceDensity_sub_le hκ (hU.contDiff_space s) (position (0 : Site d N))
          (M := M) (a := 1 / N) (one_div_ne_zero hN)
          fun b r => abs_iteratedDeriv_along_le b (hM b s hs) _ r
        exact (norm_nonneg _).trans h
      exact div_nonneg hb hρ.le
    rw [← Real.sqrt_sq hδ0, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun x _ => hsite x).trans_eq ?_)
    simp [ZMod.card]
  have e0 : e 0 = 0 := by
    simp only [he, h0, sub_self]
    rfl
  have e0' : e' 0 = 0 := by
    simp only [he', h0', sub_self]
    rfl
  have hsym := latticeOperator_symm (N := N) hn ρ
  have hpos := latticeOperator_nonneg (N := N) hn hκ hρ
  exact ⟨sqrt_energy_le hsym hpos d1 d2 hτ e0 e0' ht,
    norm_le_of_energy_estimate hsym hpos d1 d2 hτ e0 e0' ht⟩

/-- **The lattice converges to the elastic continuum**: the difference between the solution of the
lattice and the continuum solution with the same initial data, in the discrete energy norm, is at
most `M t ∑(κ/|r|) a² / (24 √(2ρ))` for `0 ≤ t ≤ T`, where `M` bounds the fourth derivatives of
`r_b · U` along the bonds and `a = 1/N`. -/
theorem sqrt_latticeEnergy_error_le [NeZero N] (hn : ∀ b j, S.bond b j = n b j)
    (hκ : ∀ b, 0 ≤ S.stiffness b) (hρ : 0 < ρ) (hU : IsContinuumSolution S ρ U)
    (hu : IsLatticeMotion S n ρ u v) (h0 : u 0 = sample U 0) (h0' : v 0 = sampleVelocity U 0)
    (hM : ∀ b, ∀ t ∈ Icc 0 T, ∀ x, |iteratedDeriv 4 (S.along (U t) x b) 0| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    √(latticeEnergy S n ρ (u t - sample U t) (v t - sampleVelocity U t))
      ≤ M * t * S.weight / (24 * √(2 * ρ)) * (1 / N) ^ 2 := by
  have h := (sqrt_energy_error_le hn hκ hρ hU hu h0 h0' hM ht).1
  have hNd : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) d
  have hc : √(ρ / 2 / (N : ℝ) ^ d) * √((N : ℝ) ^ d) = ρ / √(2 * ρ) := by
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hNd.ne',
      eq_div_iff (Real.sqrt_pos.2 (by positivity)).ne', ← Real.sqrt_mul (by positivity),
      show ρ / 2 * (2 * ρ) = ρ ^ 2 by ring, Real.sqrt_sq hρ.le]
  rw [latticeEnergy_eq hn hρ.ne', Real.sqrt_mul (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_assoc (√((N : ℝ) ^ d)), ← mul_assoc, hc]
  have : √(2 * ρ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

/-- The mean square of the error of the displacements. -/
theorem sqrt_mean_sq_error_le [NeZero N] (hn : ∀ b j, S.bond b j = n b j)
    (hκ : ∀ b, 0 ≤ S.stiffness b) (hρ : 0 < ρ) (hU : IsContinuumSolution S ρ U)
    (hu : IsLatticeMotion S n ρ u v) (h0 : u 0 = sample U 0) (h0' : v 0 = sampleVelocity U 0)
    (hM : ∀ b, ∀ t ∈ Icc 0 T, ∀ x, |iteratedDeriv 4 (S.along (U t) x b) 0| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    √((∑ x, ∑ i, (u t x i - sample U t x i) ^ 2) / (N : ℝ) ^ d)
      ≤ M * t ^ 2 * S.weight / (48 * ρ) * (1 / N) ^ 2 := by
  have h := (sqrt_energy_error_le hn hκ hρ hU hu h0 h0' hM ht).2
  have hNd : (0 : ℝ) < √((N : ℝ) ^ d) :=
    Real.sqrt_pos.2 (pow_pos (Nat.cast_pos.2 (NeZero.pos N)) d)
  have e : √((∑ x, ∑ i, (u t x i - sample U t x i) ^ 2) / (N : ℝ) ^ d)
      = ‖toVector (u t - sample U t)‖ / √((N : ℝ) ^ d) := by
    rw [Real.sqrt_div' _ (by positivity), ← Real.sqrt_sq (norm_nonneg (toVector _)),
      norm_toVector_sq]
    rfl
  rw [e, div_le_iff₀ hNd]
  exact h.trans_eq (by ring)

/-- For a periodic `C⁴` solution the fourth derivatives along the bonds are bounded on every time
interval. -/
theorem exists_fourth_derivative_bound (hU : IsContinuumSolution S ρ U) (T : ℝ) :
    ∃ M, ∀ b, ∀ t ∈ Icc 0 T, ∀ x, |iteratedDeriv 4 (S.along (U t) x b) 0| ≤ M := by
  have hb : ∀ b, ∃ M, ∀ t ∈ Icc 0 T, ∀ x, |iteratedDeriv 4 (S.along (U t) x b) 0| ≤ M := by
    intro b
    set g : ℝ × (Fin d → ℝ) → ℝ := fun p => ∑ j, S.bond b j * U p.1 p.2 j with hg
    have hgc : ContDiff ℝ 4 g := ContDiff.sum fun j _ =>
      contDiff_const.mul (contDiff_pi.1 hU.contDiff j)
    set L : ℝ →L[ℝ] ℝ × (Fin d → ℝ) :=
      (0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).smulRight (S.bond b)) with hL
    have e : ∀ (t : ℝ) (x : Fin d → ℝ), iteratedDeriv 4 (S.along (U t) x b) 0
        = iteratedFDeriv ℝ 4 g (t, x) fun _ => (0, S.bond b) := by
      intro t x
      have h1 : S.along (U t) x b = (fun q => g ((t, x) + q)) ∘ L := by
        funext s
        simp [Springs.along, hg, hL]
      have h2 : ContDiff ℝ 4 fun q => g ((t, x) + q) := hgc.comp (contDiff_const.add contDiff_id)
      rw [iteratedDeriv_eq_iteratedFDeriv, h1, L.iteratedFDeriv_comp_right h2 0 le_rfl,
        ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left,
        map_zero, add_zero]
      congr 1
      funext i
      simp [hL]
    have hcont : Continuous fun p => iteratedFDeriv ℝ 4 g p fun _ => (0, S.bond b) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 => ℝ × (Fin d → ℝ)) ℝ
        fun _ => (0, S.bond b)).continuous.comp (hgc.continuous_iteratedFDeriv le_rfl)
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1))
      |>.exists_bound_of_continuousOn (s := Icc 0 T ×ˢ Icc (0 : Fin d → ℝ) 1) hcont.continuousOn)
    refine ⟨M, fun t ht x => ?_⟩
    -- reduce the position to the unit cube by periodicity
    set y : Fin d → ℝ := fun j => Int.fract (x j) with hy
    have hper : S.along (U t) x b = S.along (U t) y b := by
      funext s
      have e' : x + s • S.bond b = (y + s • S.bond b) + fun j => (⌊x j⌋ : ℝ) := by
        funext j
        simp only [hy, Pi.add_apply, Int.fract]
        ring
      have hp : U t ((y + s • S.bond b) + fun j => (⌊x j⌋ : ℝ)) = U t (y + s • S.bond b) :=
        hU.periodic t _ fun j => ⌊x j⌋
      simp only [Springs.along, e', hp]
    have hy1 : y ∈ Icc (0 : Fin d → ℝ) 1 :=
      ⟨fun j => Int.fract_nonneg _, fun j => (Int.fract_lt_one _).le⟩
    rw [hper, e t y, ← Real.norm_eq_abs]
    exact hM (t, y) ⟨ht, hy1⟩
  choose M hM using hb
  exact ⟨∑ b, |M b|, fun b t ht x => (hM b t ht x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun b => |M b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)))⟩

/-- **Convergence of second order**: for every periodic `C⁴` solution of the continuum equation and
every time `T` there is a constant `C` such that, for every `N`, the lattice solutions with the same
initial data differ from it by at most `C a²` on `[0, T]` in the discrete energy norm. -/
theorem exists_bound_error (hn : ∀ b j, S.bond b j = n b j) (hκ : ∀ b, 0 ≤ S.stiffness b)
    (hρ : 0 < ρ) (hU : IsContinuumSolution S ρ U) (T : ℝ) :
    ∃ C, ∀ (N : ℕ) [NeZero N] (u v : ℝ → Site d N → Fin d → ℝ), IsLatticeMotion S n ρ u v →
      u 0 = sample U 0 → v 0 = sampleVelocity U 0 → ∀ t ∈ Icc 0 T,
        √(latticeEnergy S n ρ (u t - sample U t) (v t - sampleVelocity U t))
          ≤ C * (1 / N) ^ 2 := by
  obtain ⟨M, hM⟩ := exists_fourth_derivative_bound hU T
  refine ⟨|M| * T * |S.weight| / (24 * √(2 * ρ)), fun N _ u v hu h0 h0' t ht => ?_⟩
  refine (sqrt_latticeEnergy_error_le hn hκ hρ hU hu h0 h0' (M := |M|)
    (fun b s hs x => (hM b s hs x).trans (le_abs_self M)) ht).trans ?_
  have hw : 0 ≤ S.weight :=
    Finset.sum_nonneg fun b _ => div_nonneg (hκ b) (Real.sqrt_nonneg _)
  have hT : 0 ≤ T := ht.1.trans ht.2
  rw [abs_of_nonneg hw]
  gcongr
  exact ht.2

/-- The equations of motion of the lattice have a solution for all initial data. -/
theorem exists_isLatticeMotion [NeZero N] (ρ : ℝ) (u₀ v₀ : Site d N → Fin d → ℝ) :
    ∃ u v, IsLatticeMotion S n ρ u v ∧ u 0 = u₀ ∧ v 0 = v₀ := by
  obtain ⟨e, e', h1, h2, h3, h4⟩ :=
    exists_oscillator_solution (latticeOperator S n ρ) (toVector u₀) (toVector v₀)
  have proj : ∀ (p : Site d N × Fin d) (f : ℝ → EuclideanSpace ℝ (Site d N × Fin d))
      (f' : EuclideanSpace ℝ (Site d N × Fin d)) (t : ℝ), HasDerivAt f f' t →
      HasDerivAt (fun s => f s p) (f' p) t := fun p f f' t h =>
    (PiLp.proj 2 (fun _ : Site d N × Fin d => ℝ) p).hasFDerivAt.comp_hasDerivAt t h
  refine ⟨fun t x i => e t (x, i), fun t x i => e' t (x, i), ⟨fun t x i => ?_, fun t x i => ?_⟩,
    ?_, ?_⟩
  · exact proj (x, i) e _ t (h1 t)
  · have h := proj (x, i) e' _ t (h2 t)
    have eq : (-latticeOperator S n ρ (e t)) (x, i)
        = latticeForce S n (fun x i => e t (x, i)) x i / ρ := by
      have : latticeOperator S n ρ (e t)
          = (-ρ⁻¹) • toVector (latticeForce S n fun x i => e t (x, i)) := rfl
      rw [this]
      simp [toVector, div_eq_inv_mul]
    rwa [eq] at h
  · funext x i
    change e 0 (x, i) = _
    rw [h3]
    rfl
  · funext x i
    change e' 0 (x, i) = _
    rw [h4]
    rfl

end PhysicsMath.Elasticity.FromLattice
