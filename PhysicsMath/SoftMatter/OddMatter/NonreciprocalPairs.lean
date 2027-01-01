module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PhysicsMath.Mathematics.AntisymmetricSum
public import PhysicsMath.Mathematics.AntisymmetricSumPoint
public import PhysicsMath.Mathematics.GaussianMoment

/-!
# Forces without reaction

Particles whose interactions violate Newton's third law: the force of `j` on `i` is not the
opposite of that of `i` on `j`. A finite set `κ` numbers the degrees of freedom (particle and
direction).

**Ivlev et al.'s hidden conservation law.** If there are weights `w` such that the forces divided
by `w` come from a potential `U`, as if the third law held, then the *pseudo-momentum*
`∑ m/w v` and the *pseudo-energy* `∑ m v²/(2w) + U` are conserved, and `e^{-β H}` of the
pseudo-energy `H` is a stationary phase-space density. Its velocity distribution gives the degree
of freedom `k` the kinetic temperature `w_k/β`: species with different weights keep **different
temperatures** for ever, without any bath.

Two species, `A` and `B`, with pair potentials and the forces between the species scaled by
`1 - Δ` on `A` and `1 + Δ` on `B`, are of this form with `w = 1 ∓ Δ`, so
`T_A / T_B = (1 - Δ)/(1 + Δ)`.

The overdamped chasing pair is in `ChasingPair.lean`.

## Physical assumptions
Newton's second law for the particles, with the forces as inputs (effective forces mediated by a
medium that is not described).

## Main results
- `ForcedMotion.hasDerivAt_momentum`, `ForcedMotion.hasDerivAt_centre`: the total momentum changes
  by the sum of all forces
- `ForcedMotion.pseudoMomentum_eq`, `ForcedMotion.pseudoEnergy_eq`: the conservation laws
- `isStationaryDensity_boltzmann`: **the Boltzmann density of the pseudo-energy is stationary**
- `velocity_temperature`: the kinetic temperature `w/β`
- `isPseudoPotential_twoSpecies`, `sum_speciesForce_div_weight`: the two species satisfy the
  hypotheses
- `species_temperature_ratio`: `T_A/T_B = (1 - Δ)/(1 + Δ)`

## Not covered
That the stationary state is reached, or the only one; integrability of the Boltzmann density in the
positions (for an isolated system it is not normalizable); noise and friction.

## References
- A. V. Ivlev, J. Bartnick, M. Heinen, C.-R. Du, V. Nosenko, H. Löwen, *Statistical mechanics where
  Newton's third law is broken*, Phys. Rev. X **5**, 011035 (2015)
-/

@[expose] public section

open Real MeasureTheory Function

namespace PhysicsMath.SoftMatter.OddMatter

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A motion with the masses `m` and the forces `F`, which depend on all positions: Newton's second
law `m_k x_k'' = F_k(x)`. -/
structure ForcedMotion (m : κ → ℝ) (F : (κ → ℝ) → κ → ℝ) (x v : ℝ → κ → ℝ) : Prop where
  hasDerivAt_position : ∀ t k, HasDerivAt (fun s => x s k) (v t k) t
  hasDerivAt_velocity : ∀ t k, HasDerivAt (fun s => v s k) (F (x t) k / m k) t

variable {m w : κ → ℝ} {F : (κ → ℝ) → κ → ℝ} {x v : ℝ → κ → ℝ} {U : (κ → ℝ) → ℝ}

/-! ### Momentum -/

omit [Fintype κ] [DecidableEq κ] in
/-- **The momentum changes by the sum of the forces**, whatever these are. -/
theorem ForcedMotion.hasDerivAt_momentum (h : ForcedMotion m F x v) (s : Finset κ)
    (hm : ∀ k ∈ s, m k ≠ 0) (t : ℝ) :
    HasDerivAt (fun r => ∑ k ∈ s, m k * v r k) (∑ k ∈ s, F (x t) k) t := by
  refine HasDerivAt.fun_sum fun k hk => ?_
  exact ((h.hasDerivAt_velocity t k).const_mul (m k)).congr_deriv (mul_div_cancel₀ _ (hm k hk))

omit [Fintype κ] [DecidableEq κ] in
/-- **The centre of mass is accelerated by the total force**: the coordinates `k ∈ s` belong to one
direction of space. If the forces do not add to zero, an isolated system accelerates. -/
theorem ForcedMotion.hasDerivAt_centre (h : ForcedMotion m F x v) (s : Finset κ)
    (hm : ∀ k ∈ s, m k ≠ 0) (t : ℝ) :
    HasDerivAt (fun r => (∑ k ∈ s, m k * x r k) / ∑ k ∈ s, m k)
        ((∑ k ∈ s, m k * v t k) / ∑ k ∈ s, m k) t
      ∧ HasDerivAt (fun r => (∑ k ∈ s, m k * v r k) / ∑ k ∈ s, m k)
        ((∑ k ∈ s, F (x t) k) / ∑ k ∈ s, m k) t :=
  ⟨(HasDerivAt.fun_sum fun k _ => (h.hasDerivAt_position t k).const_mul (m k)).div_const _,
    (h.hasDerivAt_momentum s hm t).div_const _⟩

/-! ### The hidden conservation laws -/

omit [Fintype κ] [DecidableEq κ] in
/-- **Conservation of the pseudo-momentum** `∑ m/w v`, if the forces divided by the weights add to
zero (the third law for `F/w`). -/
theorem ForcedMotion.pseudoMomentum_eq (h : ForcedMotion m F x v) (s : Finset κ)
    (hm : ∀ k ∈ s, m k ≠ 0) (h3 : ∀ y, ∑ k ∈ s, F y k / w k = 0) (t₁ t₂ : ℝ) :
    ∑ k ∈ s, m k / w k * v t₁ k = ∑ k ∈ s, m k / w k * v t₂ k := by
  have hd : ∀ t, HasDerivAt (fun r => ∑ k ∈ s, m k / w k * v r k) 0 t := by
    intro t
    rw [← h3 (x t)]
    refine HasDerivAt.fun_sum fun k hk => ?_
    refine ((h.hasDerivAt_velocity t k).const_mul (m k / w k)).congr_deriv ?_
    have := hm k hk
    field_simp
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t₁ t₂

/-- The forces divided by the weights are `-∇U`. -/
structure IsPseudoPotential (F : (κ → ℝ) → κ → ℝ) (w : κ → ℝ) (U : (κ → ℝ) → ℝ) : Prop where
  differentiable : Differentiable ℝ U
  eq : ∀ y k, fderiv ℝ U y (Pi.single k 1) = -(F y k / w k)

/-- The pseudo-energy `∑ m v²/(2w) + U`. -/
noncomputable def pseudoEnergy (m w : κ → ℝ) (U : (κ → ℝ) → ℝ) (y u : κ → ℝ) : ℝ :=
  ∑ k, m k * u k ^ 2 / (2 * w k) + U y

/-- **Conservation of the pseudo-energy**. -/
theorem ForcedMotion.pseudoEnergy_eq (h : ForcedMotion m F x v) (hU : IsPseudoPotential F w U)
    (hm : ∀ k, m k ≠ 0) (t₁ t₂ : ℝ) :
    pseudoEnergy m w U (x t₁) (v t₁) = pseudoEnergy m w U (x t₂) (v t₂) := by
  have hd : ∀ t, HasDerivAt (fun r => pseudoEnergy m w U (x r) (v r)) 0 t := by
    intro t
    have hx : HasDerivAt x (v t) t := hasDerivAt_pi.2 (h.hasDerivAt_position t)
    have hpot : HasDerivAt (fun r => U (x r)) (-∑ k, v t k * (F (x t) k / w k)) t := by
      refine ((hU.differentiable (x t)).hasFDerivAt.comp_hasDerivAt t hx).congr_deriv ?_
      have hv : v t = ∑ k, v t k • Pi.single k (1 : ℝ) := by
        conv_lhs => rw [← Finset.univ_sum_single (v t)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, hU.eq, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
    have hkin : HasDerivAt (fun r => ∑ k, m k * v r k ^ 2 / (2 * w k))
        (∑ k, v t k * (F (x t) k / w k)) t := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      refine ((((h.hasDerivAt_velocity t k).fun_pow 2).const_mul (m k)).div_const
        (2 * w k)).congr_deriv ?_
      have := hm k
      push_cast
      field_simp
    exact (hkin.fun_add hpot).congr_deriv (add_neg_cancel _)
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t₁ t₂

/-! ### The stationary state -/

/-- A differentiable phase-space density `ρ` that is stationary under `x' = v`, `v' = F/m`: the
divergence of the current `(ρ v, ρ F/m)` vanishes (Liouville's equation). -/
def IsStationaryDensity (m : κ → ℝ) (F : (κ → ℝ) → κ → ℝ) (ρ : (κ → ℝ) → (κ → ℝ) → ℝ) : Prop :=
  ∀ y u, ∃ a b : κ → ℝ,
    (∀ k, HasDerivAt (fun s => ρ (update y k s) u * u k) (a k) (y k))
      ∧ (∀ k, HasDerivAt (fun s => ρ y (update u k s) * (F y k / m k)) (b k) (u k))
      ∧ ∑ k, (a k + b k) = 0

/-- **The Boltzmann density of the pseudo-energy is stationary**, for every `β`. -/
theorem isStationaryDensity_boltzmann (hU : IsPseudoPotential F w U) (hm : ∀ k, m k ≠ 0)
    (β : ℝ) : IsStationaryDensity m F fun y u => exp (-β * pseudoEnergy m w U y u) := by
  intro y u
  set ρ := exp (-β * pseudoEnergy m w U y u) with hρ
  refine ⟨fun k => β * (F y k / w k) * ρ * u k, fun k => -(β * (F y k / w k) * ρ * u k),
    fun k => ?_, fun k => ?_, ?_⟩
  · have hUk : HasDerivAt (fun s => U (update y k s)) (-(F y k / w k)) (y k) := by
      have hu := hasDerivAt_update y k (y k)
      have hf : HasFDerivAt U (fderiv ℝ U y) (update y k (y k)) := by
        rw [update_eq_self]
        exact (hU.differentiable y).hasFDerivAt
      exact (hf.comp_hasDerivAt (y k) hu).congr_deriv (hU.eq y k)
    have h := (((hUk.const_add (∑ j, m j * u j ^ 2 / (2 * w j))).const_mul (-β)).exp).mul_const
      (u k)
    refine h.congr_deriv ?_
    rw [update_eq_self, hρ, pseudoEnergy]
    ring
  · have hkin : HasDerivAt (fun s => ∑ j, m j * update u k s j ^ 2 / (2 * w j))
        (m k * u k / w k) (u k) := by
      have hj : ∀ j, HasDerivAt (fun s => m j * update u k s j ^ 2 / (2 * w j))
          (if j = k then m k * u k / w k else 0) (u k) := by
        intro j
        split_ifs with hjk
        · subst hjk
          simp only [update_self]
          refine (((hasDerivAt_pow 2 (u j)).const_mul (m j)).div_const (2 * w j)).congr_deriv ?_
          push_cast
          ring
        · simp only [update_of_ne hjk]
          exact hasDerivAt_const _ _
      refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hj j).congr_deriv ?_
      rw [Finset.sum_ite_eq' Finset.univ k]
      simp
    have h := (((hkin.add_const (U y)).const_mul (-β)).exp).mul_const (F y k / m k)
    refine h.congr_deriv ?_
    rw [update_eq_self, hρ, pseudoEnergy]
    have := hm k
    field_simp
  · exact Finset.sum_eq_zero fun k _ => add_neg_cancel _

omit [DecidableEq κ] in
/-- The Boltzmann density of the pseudo-energy is a function of the positions times one Gaussian
factor for each velocity. -/
theorem exp_pseudoEnergy_eq (β : ℝ) (y u : κ → ℝ) :
    exp (-β * pseudoEnergy m w U y u)
      = exp (-β * U y) * ∏ k, exp (-β * (m k * u k ^ 2 / (2 * w k))) := by
  rw [pseudoEnergy, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum, mul_comm]

/-- **The kinetic temperature** of a degree of freedom with the Boltzmann factor
`e^{-β m v²/(2w)}` of the pseudo-energy: `m ⟨v²⟩ = w/β`. -/
theorem velocity_temperature {m w β : ℝ} (hm : 0 < m) (hw : 0 < w) (hβ : 0 < β) :
    m * (∫ u : ℝ, u ^ 2 * exp (-β * (m * u ^ 2 / (2 * w))))
        / (∫ u : ℝ, exp (-β * (m * u ^ 2 / (2 * w)))) = w / β := by
  set b := β * m / (2 * w) with hb
  have hb0 : 0 < b := by positivity
  have he : ∀ u : ℝ, -β * (m * u ^ 2 / (2 * w)) = -b * u ^ 2 := by
    intro u
    rw [hb]
    ring
  simp only [he]
  have h2 := Mathematics.integral_sq_mul_exp_neg_mul_sq hb0
  have h0 := integral_gaussian b
  rw [h2, h0, hb]
  have hsq : 0 < √(π / b) := Real.sqrt_pos.2 (div_pos pi_pos hb0)
  rw [← hb]
  field_simp
  rw [hb]
  field_simp

/-! ### Two species -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The weight of a particle of species `A` (`true`) is `1 - Δ`, of species `B` is `1 + Δ`. -/
def speciesWeight (Δ : ℝ) (a : Bool) : ℝ := if a then 1 - Δ else 1 + Δ

/-- The relative position `x_i - x_j` of the particles `i` and `j`. -/
def relativePosition (y : ι × Fin d → ℝ) (i j : ι) : Fin d → ℝ := fun a => y (i, a) - y (j, a)

/-- The factor of the force of `j` on `i`: `1` within a species, the weight of `i` between the
species. -/
def speciesCoupling (Δ : ℝ) (s : ι → Bool) (i j : ι) : ℝ :=
  if s i = s j then 1 else speciesWeight Δ (s i)

/-- The forces of two species with pair potentials `φ`: within a species `-∇φ`, between the species
`-(1 - Δ) ∇φ` on `A` and `-(1 + Δ) ∇φ` on `B`. -/
noncomputable def speciesForce (Δ : ℝ) (s : ι → Bool) (φ : ι → ι → (Fin d → ℝ) → ℝ)
    (y : ι × Fin d → ℝ) (k : ι × Fin d) : ℝ :=
  -∑ j, speciesCoupling Δ s k.1 j
    * fderiv ℝ (φ k.1 j) (relativePosition y k.1 j) (Pi.single k.2 1)

/-- The pseudo-potential: the pair potentials within a species divided by its weight. -/
noncomputable def speciesPotential (Δ : ℝ) (s : ι → Bool) (φ : ι → ι → (Fin d → ℝ) → ℝ)
    (y : ι × Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, (1 / 2) * (speciesCoupling Δ s i j / speciesWeight Δ (s i))
    * φ i j (relativePosition y i j)

omit [Fintype ι] [DecidableEq ι] in
private theorem coupling_div_comm {Δ : ℝ} (hA : 1 - Δ ≠ 0) (hB : 1 + Δ ≠ 0) (s : ι → Bool)
    (i j : ι) : speciesCoupling Δ s i j / speciesWeight Δ (s i)
      = speciesCoupling Δ s j i / speciesWeight Δ (s j) := by
  have hw : ∀ a, speciesWeight Δ a ≠ 0 := fun a => by
    cases a <;> simp [speciesWeight, hA, hB]
  unfold speciesCoupling
  by_cases h : s i = s j
  · simp only [h, ite_true]
  · simp only [h, Ne.symm h, ite_false, div_self (hw _)]

omit [Fintype ι] [DecidableEq ι] in
/-- For a pair potential with `φ_ji(r) = φ_ij(-r)` the gradient changes sign with the order of the
particles: action and reaction of the potential forces. -/
theorem fderiv_pairPotential_swap {φ : ι → ι → (Fin d → ℝ) → ℝ}
    (hs : ∀ i j r, φ j i r = φ i j (-r)) (y : ι × Fin d → ℝ) (i j : ι) :
    fderiv ℝ (φ j i) (relativePosition y j i) = -fderiv ℝ (φ i j) (relativePosition y i j) := by
  have hfun : φ j i = φ i j ∘ ContinuousLinearEquiv.neg ℝ := funext (hs i j)
  have hneg : relativePosition y j i = -relativePosition y i j := by
    funext a
    simp [relativePosition]
  rw [hfun, hneg, ContinuousLinearEquiv.comp_right_fderiv]
  ext v
  simp

omit [Fintype ι] in
/-- The derivative of a pair potential in a coordinate of the particle `k`: `±` the derivative of
`φ_ij`, or zero. -/
private theorem hasFDerivAt_pairPotential [Finite ι] {φ : ι → ι → (Fin d → ℝ) → ℝ}
    (hφ : ∀ i j, Differentiable ℝ (φ i j)) (y : ι × Fin d → ℝ) (i j : ι) :
    ∃ D : (ι × Fin d → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun z => φ i j (relativePosition z i j)) D y ∧ ∀ (k : ι) (a : Fin d),
        D (Pi.single (k, a) 1)
          = ((if i = k then (1 : ℝ) else 0) - (if j = k then 1 else 0))
            * fderiv ℝ (φ i j) (relativePosition y i j) (Pi.single a 1) := by
  have := Fintype.ofFinite ι
  set L : (ι × Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × Fin d => ℝ) (i, a)
      - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × Fin d => ℝ) (j, a) with hL
  have hrel : ∀ z : ι × Fin d → ℝ, relativePosition z i j = L z := by
    intro z
    funext a
    simp [relativePosition, hL]
  refine ⟨(fderiv ℝ (φ i j) (relativePosition y i j)).comp L, ?_, fun k a => ?_⟩
  · have h := (hφ i j (L y)).hasFDerivAt.comp y L.hasFDerivAt
    rw [← hrel] at h
    exact h.congr_of_eventuallyEq (.of_forall fun z => by simp only [Function.comp_apply, hrel])
  · have hLs : L (Pi.single (k, a) 1)
        = ((if i = k then (1 : ℝ) else 0) - (if j = k then 1 else 0)) • Pi.single a 1 := by
      funext b
      simp only [hL, ContinuousLinearMap.coe_pi', _root_.sub_apply, ContinuousLinearMap.proj_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
      by_cases hb : b = a <;> simp [hb]
    rw [ContinuousLinearMap.comp_apply, hLs, map_smul, smul_eq_mul]

/-- The forces divided by the weights of the species come from a potential: **the two species obey
the third law in disguise**. -/
theorem isPseudoPotential_twoSpecies {Δ : ℝ} (hA : 1 - Δ ≠ 0) (hB : 1 + Δ ≠ 0) (s : ι → Bool)
    {φ : ι → ι → (Fin d → ℝ) → ℝ} (hφ : ∀ i j, Differentiable ℝ (φ i j))
    (hs : ∀ i j r, φ j i r = φ i j (-r)) :
    IsPseudoPotential (speciesForce Δ s φ) (fun k => speciesWeight Δ (s k.1))
      (speciesPotential Δ s φ) := by
  have hder : ∀ y : ι × Fin d → ℝ, ∃ D : (ι × Fin d → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (speciesPotential Δ s φ) D y ∧ ∀ (k : ι) (a : Fin d),
        D (Pi.single (k, a) 1) = ∑ j, speciesCoupling Δ s k j / speciesWeight Δ (s k)
          * fderiv ℝ (φ k j) (relativePosition y k j) (Pi.single a 1) := by
    intro y
    choose D hD hDs using hasFDerivAt_pairPotential hφ y
    refine ⟨∑ i, ∑ j, ((1 / 2) * (speciesCoupling Δ s i j / speciesWeight Δ (s i))) • D i j,
      HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => (hD i j).const_mul _,
      fun k a => ?_⟩
    set T : ι → ι → ℝ := fun i j => speciesCoupling Δ s i j / speciesWeight Δ (s i)
      * fderiv ℝ (φ i j) (relativePosition y i j) (Pi.single a 1) with hT
    have hanti : ∀ i j, T j i = -T i j := by
      intro i j
      simp only [hT, fderiv_pairPotential_swap hs y i j, coupling_div_comm hA hB s j i,
        _root_.neg_apply, mul_neg]
    have h : ∀ i j, ((1 / 2) * (speciesCoupling Δ s i j / speciesWeight Δ (s i)))
          * D i j (Pi.single (k, a) 1)
        = (1 / 2) * (((if i = k then (1 : ℝ) else 0) - (if j = k then 1 else 0)) * T i j) := by
      intro i j
      rw [hDs, hT]
      ring
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, h, ← Finset.mul_sum]
    rw [Mathematics.sum_sum_indicator_sub_mul_antisymm T hanti]
    ring
  refine ⟨fun y => ?_, fun y ⟨k, a⟩ => ?_⟩
  · obtain ⟨D, hD, -⟩ := hder y
    exact hD.differentiableAt
  · obtain ⟨D, hD, hDs⟩ := hder y
    rw [hD.fderiv, hDs, speciesForce, neg_div, neg_neg, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => (div_mul_eq_mul_div _ _ _).trans rfl

omit [DecidableEq ι] in
/-- In every direction `a` the forces divided by the weights add to zero, so the pseudo-momentum
`∑ m/w v` of that direction is conserved (`ForcedMotion.pseudoMomentum_eq`). -/
theorem sum_speciesForce_div_weight {Δ : ℝ} (hA : 1 - Δ ≠ 0) (hB : 1 + Δ ≠ 0) (s : ι → Bool)
    {φ : ι → ι → (Fin d → ℝ) → ℝ}
    (hs : ∀ i j r, φ j i r = φ i j (-r)) (y : ι × Fin d → ℝ) (a : Fin d) :
    ∑ i, speciesForce Δ s φ y (i, a) / speciesWeight Δ (s i) = 0 := by
  set T : ι → ι → ℝ := fun i j => speciesCoupling Δ s i j / speciesWeight Δ (s i)
    * fderiv ℝ (φ i j) (relativePosition y i j) (Pi.single a 1) with hT
  have hanti : ∀ i j, T j i = -T i j := by
    intro i j
    simp only [hT, fderiv_pairPotential_swap hs y i j, coupling_div_comm hA hB s j i,
      _root_.neg_apply, mul_neg]
  have h0 : ∑ i, ∑ j, T i j = 0 := Mathematics.sum_sum_antisymm T hanti
  have h1 : ∀ i, speciesForce Δ s φ y (i, a) / speciesWeight Δ (s i) = -∑ j, T i j := by
    intro i
    rw [speciesForce, neg_div, Finset.sum_div]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ => (div_mul_eq_mul_div _ _ _).symm)
  simp only [h1, Finset.sum_neg_distrib, h0, neg_zero]

/-- **The two species have different temperatures**: in the stationary state of the pseudo-energy,
`T_A / T_B = (1 - Δ)/(1 + Δ)` for particles of any masses. -/
theorem species_temperature_ratio {Δ β mA mB : ℝ} (hΔ : |Δ| < 1) (hβ : 0 < β) (hmA : 0 < mA)
    (hmB : 0 < mB) :
    (mA * (∫ u : ℝ, u ^ 2 * exp (-β * (mA * u ^ 2 / (2 * speciesWeight Δ true))))
        / ∫ u : ℝ, exp (-β * (mA * u ^ 2 / (2 * speciesWeight Δ true))))
      / (mB * (∫ u : ℝ, u ^ 2 * exp (-β * (mB * u ^ 2 / (2 * speciesWeight Δ false))))
        / ∫ u : ℝ, exp (-β * (mB * u ^ 2 / (2 * speciesWeight Δ false))))
      = (1 - Δ) / (1 + Δ) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hΔ
  have hA : 0 < speciesWeight Δ true := by
    simp only [speciesWeight, ite_true]
    linarith
  have hB : 0 < speciesWeight Δ false := by
    simp only [speciesWeight, Bool.false_eq_true, ite_false]
    linarith
  rw [velocity_temperature hmA hA hβ, velocity_temperature hmB hB hβ,
    div_div_div_cancel_right₀ hβ.ne']
  simp [speciesWeight]

end PhysicsMath.SoftMatter.OddMatter
