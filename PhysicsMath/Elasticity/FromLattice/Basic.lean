module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import PhysicsMath.Mathematics.PartialDeriv
public import PhysicsMath.Mathematics.ProductRule
public import PhysicsMath.Mathematics.SecondDifference
public import PhysicsMath.Mathematics.SegmentAverage

/-!
# Central springs on a lattice and their elastic constants

A lattice in which every site is a centre of symmetry, with linear springs between sites. The
springs have their natural lengths when all displacements vanish, so there is no initial stress, and
the force is taken to first order in the displacements. A spring from a site to the site displaced
by `a r` (with the lattice spacing `a`) and with the stiffness `a κ` exerts the force
`a κ n (n · (u(x + a r) - u(x)))`, where `n = r / |r|`. The force per volume is this sum divided by
the volume `a^d` of a cell of unit volume (in units of `a`).

As `a → 0` with `κ` fixed, the force per volume tends to `∑ C_ijkl ∂_j ∂_l u_k` with the elastic
constants `C_ijkl = ∑ (κ / (2 |r|²)) r_i r_j r_k r_l`. These are symmetric in all four indices
(**Cauchy's relations**), so linear central springs cannot give all elastic solids.

## Physical assumptions
- None: the springs are the description of a particular system.

## Main definitions
- `Springs d β`: a finite family of bonds, symmetric under reversal
- `latticeForceDensity`, `elasticOperator`, `elasticTensor`

## Main results
- `tendsto_latticeForceDensity`: the continuum limit of the force per volume
- `elasticOperator_eq_sum_elasticTensor`
- `elasticTensor_swap₁₂`, `elasticTensor_swap₂₃`, `elasticTensor_swap₃₄`: Cauchy's relations
- `eq_of_elasticOperator_eq_isotropic`: an isotropic solid from central springs has `lam = mu`

## What is not covered
Nonlinear elasticity (the Cauchy–Born rule), temperature, defects, several atoms in a cell (then the
atoms in a cell move relative to each other and Cauchy's relations can fail), forces between three
or more atoms, and initial stress.

## References
- M. Born, K. Huang, *Dynamical Theory of Crystal Lattices*, Ch. III (the Cauchy relations)
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §10
-/

@[expose] public section

open Filter PhysicsMath.Mathematics
open scoped ContDiff Topology

namespace PhysicsMath.Elasticity.FromLattice

/-- A finite family of springs that join a site to its neighbours. Every site is a centre of
symmetry: with a bond `r` there is the bond `-r` of the same stiffness. -/
structure Springs (d : ℕ) (β : Type*) where
  /-- The vector from a site to the neighbour, in units of the lattice spacing. -/
  bond : β → Fin d → ℝ
  /-- The stiffness `κ` of the spring, divided by the lattice spacing. -/
  stiffness : β → ℝ
  /-- The bond in the opposite direction. -/
  reverse : β ≃ β
  bond_reverse : ∀ b, bond (reverse b) = -bond b
  stiffness_reverse : ∀ b, stiffness (reverse b) = stiffness b

variable {d : ℕ} {β : Type*} (S : Springs d β)

namespace Springs

/-- `κ / |r|²`, so that the force of one spring is `coefficient · r (r · Δu)`. -/
noncomputable def coefficient (b : β) : ℝ := S.stiffness b / ∑ i, S.bond b i ^ 2

/-- The component `r · u` of the field along the bond `r`, at the point `x + s r`. -/
def along (f : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (b : β) (s : ℝ) : ℝ :=
  ∑ j, S.bond b j * f (x + s • S.bond b) j

variable [Fintype β]

/-- The force per volume on the site at `x` of a lattice with spacing `a` whose sites are displaced
by `f`. -/
noncomputable def latticeForceDensity (a : ℝ) (f : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ)
    (i : Fin d) : ℝ :=
  (∑ b, S.coefficient b * (S.along f x b a - S.along f x b 0) * S.bond b i) / a ^ 2

/-- The force per volume of the continuum limit, `∑ (κ / (2|r|²)) r (r·∇)² (r·u)`. -/
noncomputable def elasticOperator (f : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑ b, S.coefficient b / 2 * S.bond b i * iteratedDeriv 2 (S.along f x b) 0

/-- The **elastic constants** `C_ijkl = ∑ (κ / (2|r|²)) r_i r_j r_k r_l`. -/
noncomputable def elasticTensor (i j k l : Fin d) : ℝ :=
  ∑ b, S.coefficient b / 2 * (S.bond b i * S.bond b j * S.bond b k * S.bond b l)

/-! ### The continuum limit -/

omit [Fintype β] in
theorem coefficient_reverse (b : β) : S.coefficient (S.reverse b) = S.coefficient b := by
  simp [coefficient, S.bond_reverse, S.stiffness_reverse]

omit [Fintype β] in
theorem along_reverse (f : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) (b : β) (s : ℝ) :
    S.along f x (S.reverse b) s = -S.along f x b (-s) := by
  simp [along, S.bond_reverse]

/-- Because every site is a centre of symmetry, only symmetric second differences enter the
force. -/
theorem latticeForceDensity_eq_symm (a : ℝ) (f : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ)
    (i : Fin d) :
    S.latticeForceDensity a f x i
      = ∑ b, S.coefficient b / 2 * S.bond b i
          * ((S.along f x b a + S.along f x b (-a) - 2 * S.along f x b 0) / a ^ 2) := by
  set F : β → ℝ := fun b =>
    S.coefficient b * (S.along f x b a - S.along f x b 0) * S.bond b i with hF
  have h : ∑ b, F b = ∑ b, F (S.reverse b) := (Equiv.sum_comp S.reverse F).symm
  have h2 : ∑ b, F b = (∑ b, (F b + F (S.reverse b))) / 2 := by
    rw [Finset.sum_add_distrib, ← h]
    ring
  change (∑ b, F b) / a ^ 2 = _
  rw [h2, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [hF, S.coefficient_reverse, S.along_reverse, S.bond_reverse, Pi.neg_apply, neg_zero]
  ring

omit [Fintype β] in
theorem contDiff_along {n : ℕ∞ω} {f : (Fin d → ℝ) → Fin d → ℝ} (hf : ContDiff ℝ n f)
    (x : Fin d → ℝ) (b : β) : ContDiff ℝ n (S.along f x b) :=
  ContDiff.sum fun j _ => contDiff_const.mul
    ((contDiff_pi.1 hf j).comp (contDiff_const.add (contDiff_id.smul contDiff_const)))

/-- **Continuum limit**: for a twice continuously differentiable displacement the force per volume
of the lattice tends to that of the elastic continuum. -/
theorem tendsto_latticeForceDensity {f : (Fin d → ℝ) → Fin d → ℝ} (hf : ContDiff ℝ 2 f)
    (x : Fin d → ℝ) (i : Fin d) :
    Tendsto (fun a => S.latticeForceDensity a f x i) (𝓝[≠] 0) (𝓝 (S.elasticOperator f x i)) := by
  simp only [S.latticeForceDensity_eq_symm]
  exact tendsto_finsetSum _ fun b _ =>
    (tendsto_second_difference (S.contDiff_along hf x b)).const_mul _

/-! ### The elastic constants -/

/-- The second derivative of a function along a line. -/
theorem iteratedDeriv_two_line {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (x r : Fin d → ℝ) :
    iteratedDeriv 2 (fun s : ℝ => g (x + s • r)) 0
      = ∑ j, ∑ l, r j * r l * partialDeriv j (partialDeriv l g) x := by
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • r) r s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const r).const_add x
  have d1 : ∀ (h : (Fin d → ℝ) → ℝ), Differentiable ℝ h → ∀ s : ℝ,
      HasDerivAt (fun s : ℝ => h (x + s • r)) (∑ l, r l * partialDeriv l h (x + s • r)) s := by
    intro h hh s
    simp only [← smul_eq_mul]
    rw [← fderiv_apply_eq_sum]
    exact (hh _).hasFDerivAt.comp_hasDerivAt s (hline s)
  have hp : ∀ l, Differentiable ℝ (partialDeriv l g) := fun l =>
    (contDiff_partialDeriv (n := 1) hg).differentiable one_ne_zero
  have h1 : deriv (fun s : ℝ => g (x + s • r))
      = fun s => ∑ l, r l * partialDeriv l g (x + s • r) :=
    funext fun s => (d1 g (hg.differentiable two_ne_zero) s).deriv
  have h2 : HasDerivAt (fun s : ℝ => ∑ l, r l * partialDeriv l g (x + s • r))
      (∑ l, r l * ∑ j, r j * partialDeriv j (partialDeriv l g) (x + (0 : ℝ) • r)) 0 :=
    HasDerivAt.fun_sum fun l _ => (d1 _ (hp l) 0).const_mul (r l)
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2.deriv, zero_smul, add_zero]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

/-- The force per volume of the continuum is `∑ C_ijkl ∂_j ∂_l u_k`. -/
theorem elasticOperator_eq_sum_elasticTensor {f : (Fin d → ℝ) → Fin d → ℝ} (hf : ContDiff ℝ 2 f)
    (x : Fin d → ℝ) (i : Fin d) :
    S.elasticOperator f x i
      = ∑ j, ∑ k, ∑ l, S.elasticTensor i j k l
          * partialDeriv j (partialDeriv l fun y => f y k) x := by
  have hfk : ∀ k, ContDiff ℝ 2 fun y => f y k := contDiff_pi.1 hf
  have h : ∀ b, iteratedDeriv 2 (S.along f x b) 0
      = ∑ k, ∑ j, ∑ l, S.bond b k * (S.bond b j * S.bond b l
          * partialDeriv j (partialDeriv l fun y => f y k) x) := by
    intro b
    have hg : ∀ k ∈ Finset.univ, ContDiffAt ℝ 2
        (fun s : ℝ => S.bond b k * f (x + s • S.bond b) k) 0 := fun k _ =>
      (contDiff_const.mul ((hfk k).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const)))).contDiffAt
    unfold along
    rw [iteratedDeriv_fun_sum hg]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_two_line (hfk k)]
    simp only [Finset.mul_sum]
  have reorder : ∀ F : β → Fin d → Fin d → Fin d → ℝ,
      ∑ j, ∑ k, ∑ l, ∑ b, F b j k l = ∑ b, ∑ k, ∑ j, ∑ l, F b j k l := fun F => by
    calc _ = ∑ k, ∑ j, ∑ l, ∑ b, F b j k l := Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ b, ∑ l, F b j k l :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ b, ∑ j, ∑ l, F b j k l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  simp only [elasticOperator, elasticTensor, h, Finset.mul_sum, Finset.sum_mul]
  rw [reorder]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem elasticTensor_swap₁₂ (i j k l : Fin d) :
    S.elasticTensor i j k l = S.elasticTensor j i k l :=
  Finset.sum_congr rfl fun b _ => by ring

/-- **Cauchy's relation**: the second and third index can be exchanged. For an elastic solid this is
not implied by the symmetry of the stress and the existence of an energy; in Voigt's notation it
gives for example `C₁₂ = C₆₆`. -/
theorem elasticTensor_swap₂₃ (i j k l : Fin d) :
    S.elasticTensor i j k l = S.elasticTensor i k j l :=
  Finset.sum_congr rfl fun b _ => by ring

theorem elasticTensor_swap₃₄ (i j k l : Fin d) :
    S.elasticTensor i j k l = S.elasticTensor i j l k :=
  Finset.sum_congr rfl fun b _ => by ring

/-! ### Isotropic solids -/

/-- The force per volume for the quadratic displacement `(q·x)² a / 2`, a test field. -/
theorem elasticOperator_quadratic (q a x : Fin d → ℝ) (i : Fin d) :
    S.elasticOperator (fun y k => (∑ j, q j * y j) ^ 2 / 2 * a k) x i
      = ∑ b, S.coefficient b / 2 * S.bond b i
        * ((∑ k, S.bond b k * a k) * (∑ j, q j * S.bond b j) ^ 2) := by
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  set c : ℝ := ∑ j, q j * x j with hc
  set e : ℝ := ∑ j, q j * S.bond b j with he
  set A : ℝ := ∑ k, S.bond b k * a k with hA
  have h : S.along (fun y k => (∑ j, q j * y j) ^ 2 / 2 * a k) x b
      = fun s => A / 2 * (c + s * e) ^ 2 := by
    funext s
    have hq : ∑ j, q j * (x + s • S.bond b) j = c + s * e := by
      rw [hc, he, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [along, hq]
    rw [hA, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have d1 : ∀ s : ℝ, HasDerivAt (fun s => A / 2 * (c + s * e) ^ 2) (A * e * (c + s * e)) s := by
    intro s
    have h := ((((hasDerivAt_id s).mul_const e).const_add c).fun_pow 2).const_mul (A / 2)
    simp only [id_eq] at h
    refine h.congr_deriv ?_
    push_cast
    ring
  have d2 : HasDerivAt (fun s => A * e * (c + s * e)) (A * e * e) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const e).const_add c).const_mul (A * e)
  rw [h, iteratedDeriv_succ, iteratedDeriv_one, funext fun s => (d1 s).deriv, d2.deriv]
  ring

end Springs

/-- **The limitation of central springs**: if the continuum limit of a three-dimensional lattice of
central springs obeys the equation of an isotropic solid with the Lamé coefficients `lam` and `mu`,
then `lam = mu`. So solids with `lam ≠ mu` cannot be obtained in this way. -/
theorem eq_of_elasticOperator_eq_isotropic {β : Type*} [Fintype β] (S : Springs 3 β)
    {lam mu : ℝ}
    (h : ∀ f : (Fin 3 → ℝ) → Fin 3 → ℝ, ContDiff ℝ 2 f → ∀ x i,
      S.elasticOperator f x i
        = (lam + mu) * partialDeriv i (fun y => ∑ k, partialDeriv k (fun z => f z k) y) x
          + mu * ∑ j, partialDeriv j (partialDeriv j fun y => f y i) x) :
    lam = mu := by
  have hC : ∀ (f : (Fin 3 → ℝ) → Fin 3 → ℝ), ContDiff ℝ 2 f → ∀ x i,
      ∑ j, ∑ k, ∑ l, S.elasticTensor i j k l * partialDeriv j (partialDeriv l fun y => f y k) x
        = (lam + mu) * ∑ k, partialDeriv i (partialDeriv k fun z => f z k) x
          + mu * ∑ j, partialDeriv j (partialDeriv j fun y => f y i) x := by
    intro f hf x i
    rw [← S.elasticOperator_eq_sum_elasticTensor hf, h f hf]
    congr 2
    exact partialDeriv_sum fun k _ =>
      (contDiff_partialDeriv (n := 1) (contDiff_pi.1 hf k)).differentiable one_ne_zero x
  -- the test field `x_p x_q e_r`
  have test : ∀ p q r i : Fin 3,
      S.elasticTensor i p r q + S.elasticTensor i q r p
        = (lam + mu) * ((if i = p then (if r = q then 1 else 0) else 0)
            + (if i = q then (if r = p then 1 else 0) else 0))
          + mu * (2 * (if p = q then 1 else 0) * (if i = r then 1 else 0)) := by
    intro p q r i
    set f : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y k => if k = r then y p * y q else 0 with hf
    have hfc : ContDiff ℝ 2 f := by
      refine contDiff_pi.2 fun k => ?_
      simp only [hf]
      split
      · exact (contDiff_pi.1 contDiff_id p).mul (contDiff_pi.1 contDiff_id q)
      · exact contDiff_const
    have coord : ∀ (n m : Fin 3) (y : Fin 3 → ℝ),
        partialDeriv n (fun z : Fin 3 → ℝ => z m) y = if m = n then 1 else 0 := by
      intro n m y
      rw [partialDeriv, (hasFDerivAt_apply m y).fderiv]
      simp [Pi.single_apply]
    have dc : ∀ (m : Fin 3) (y : Fin 3 → ℝ), DifferentiableAt ℝ (fun z : Fin 3 → ℝ => z m) y :=
      fun m y => differentiableAt_apply m y
    have second : ∀ (n l k : Fin 3) (x : Fin 3 → ℝ),
        partialDeriv n (partialDeriv l fun y => f y k) x
          = if k = r then (if p = l then 1 else 0) * (if q = n then 1 else 0)
              + (if p = n then 1 else 0) * (if q = l then 1 else 0) else 0 := by
      intro n l k x
      by_cases hk : k = r
      · have h1 : partialDeriv l (fun y => f y k)
            = fun y => (if p = l then 1 else 0) * y q + y p * (if q = l then 1 else 0) := by
          funext y
          have hfk : (fun z => f z k) = fun z => z p * z q := by
            funext z
            simp [hf, hk]
          rw [hfk]
          rw [partialDeriv_mul (dc p y) (dc q y), coord, coord]
        rw [ite_eq_left hk, h1, partialDeriv_add (((dc q x).const_mul _)) ((dc p x).mul_const _),
          partialDeriv_const_mul _ (dc q x)]
        have h2 : partialDeriv n (fun y : Fin 3 → ℝ => y p * (if q = l then 1 else 0)) x
            = (if p = n then 1 else 0) * (if q = l then 1 else 0) := by
          have e : (fun y : Fin 3 → ℝ => y p * (if q = l then (1 : ℝ) else 0))
              = fun y => (if q = l then 1 else 0) * y p := by
            funext y
            ring
          rw [e, partialDeriv_const_mul _ (dc p x), coord, mul_comm]
        rw [h2, coord]
      · have h1 : (fun y => f y k) = fun _ => 0 := by
          funext y
          simp [hf, hk]
        have h2 : partialDeriv l (fun _ : Fin 3 → ℝ => (0 : ℝ)) = fun _ => 0 :=
          funext fun y => partialDeriv_const l 0 y
        rw [ite_eq_right hk, h1, h2, partialDeriv_const]
    have key := hC f hfc 0 i
    simp only [second] at key
    fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases i <;>
      simp [Fin.sum_univ_three] at key ⊢ <;> linarith
  have h1 := test 1 1 0 0
  have h2 := test 0 1 1 0
  simp only [Fin.reduceEq, ite_true, ite_false] at h1 h2
  have c1 : S.elasticTensor 0 1 0 1 = S.elasticTensor 0 0 1 1 := S.elasticTensor_swap₂₃ 0 1 0 1
  have c2 : S.elasticTensor 0 1 1 0 = S.elasticTensor 0 0 1 1 := by
    rw [S.elasticTensor_swap₃₄, c1]
  linarith

end PhysicsMath.Elasticity.FromLattice
