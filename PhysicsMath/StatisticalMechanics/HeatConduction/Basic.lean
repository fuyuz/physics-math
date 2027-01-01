module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PhysicsMath.Mathematics.LinearDiffusionCutoff

/-!
# Conduction of heat in a chain of oscillators: the model and its second moments

`N` particles of mass `1` on a line, with displacements `q₁ … q_N` and velocities `pᵢ`, are joined
to each other and to two walls (`q₀ = q_{N+1} = 0`) by springs of stiffness `k`. Site `i` may be in
contact with a Langevin bath with friction `γᵢ` and temperature `θᵢ` (Boltzmann's constant is `1`),
and the velocity of each particle is reversed at random at the rate `λ`. The evolution is the
Markov process with the generator

`𝓛f = ∑ pᵢ ∂f/∂qᵢ + ∑ Fᵢ ∂f/∂pᵢ + ∑ γᵢ (θᵢ ∂²f/∂pᵢ² - pᵢ ∂f/∂pᵢ) + λ ∑ᵢ (f(flipᵢ z) - f(z))`.

A **stationary state** is a probability measure with finite second moments and `∫ 𝓛φ dμ = 0` for
every `φ` of class `C²` with compact support. Its second moments `C` solve the closed linear
equation `A C + C Aᵀ + D(C) = 0` (`IsStationaryMoments`), which is what all further results are
about.

## Physical assumptions
The chain, the baths and the reversals are inputs that describe the system; there is no postulate.
The process itself is not constructed: a stationary state is defined by `∫ 𝓛φ dμ = 0`.

Not covered: existence and uniqueness of the process, convergence to a stationary state, and for
the reversals the existence and uniqueness of a stationary measure (only of its second moments);
fluctuations of the current; disordered chains; and any chain with nonlinear forces in the bulk.
Fourier's law is not proved for any chain that obeys Newton's equations with nonlinear forces in
the bulk: this is an open problem, and for such chains only results with extra assumptions or in
limits of weak coupling are known.

## Main definitions
- `Chain`, `Chain.generator`, `Chain.IsStationaryMeasure`, `Chain.IsStationaryMoments`

## Main results
- `Chain.generator_eq`: the generator in coordinates
- `Chain.IsStationaryMeasure.isStationaryMoments`
- `Chain.IsStationaryMoments.posVel_antisymm`, `.velVel_add`, `.force_balance`: the equations for
  the single correlations

## References
- Z. Rieder, J. L. Lebowitz, E. Lieb, *Properties of a harmonic crystal in a stationary
  nonequilibrium state*, J. Math. Phys. **8**, 1073 (1967)
- A. Dhar, *Heat transport in low-dimensional systems*, Adv. Phys. **57**, 457 (2008)
- S. Lepri, R. Livi, A. Politi, *Thermal conduction in classical low-dimensional lattices*,
  Phys. Rep. **377**, 1 (2003)
-/

@[expose] public section

open MeasureTheory Matrix Finset PhysicsMath.Mathematics
open scoped ContDiff

namespace PhysicsMath.StatisticalMechanics.HeatConduction

variable {N : ℕ}

section Walls

variable {α : Type*}

/-- The values at the sites `1 … N` of a quantity on the chain, and `0` at the walls `0` and `N+1`
(and beyond). -/
def wall [Zero α] (v : Fin N → α) (m : ℕ) : α :=
  if h : 1 ≤ m ∧ m ≤ N then v ⟨m - 1, by omega⟩ else 0

@[simp] theorem wall_zero [Zero α] (v : Fin N → α) : wall v 0 = 0 := by simp [wall]

theorem wall_of_lt [Zero α] (v : Fin N → α) {m : ℕ} (h : N < m) : wall v m = 0 := by
  rw [wall, dite_eq_right (by omega)]

theorem wall_apply [Zero α] (v : Fin N → α) (i : Fin N) : wall v (i + 1) = v i := by
  rw [wall, dite_eq_left (by omega)]
  exact congrArg v (Fin.ext (by simp))

/-- The sum of `v j` over the sites `j + 1 = m` is the value at the site `m`. -/
theorem sum_ite_eq_wall [AddCommMonoid α] (v : Fin N → α) (m : ℕ) :
    ∑ j : Fin N, (if j.val + 1 = m then v j else 0) = wall v m := by
  by_cases h : 1 ≤ m ∧ m ≤ N
  · rw [sum_eq_single (⟨m - 1, by omega⟩ : Fin N)]
    · rw [ite_eq_left (show m - 1 + 1 = m by omega), wall, dite_eq_left h]
    · intro j _ hj
      exact ite_eq_right fun hjm => hj (Fin.ext (show j.val = m - 1 by omega))
    · exact fun h => absurd (mem_univ _) h
  · rw [wall, dite_eq_right h]
    exact sum_eq_zero fun j _ => ite_eq_right (by omega)

end Walls

section Springs

variable {R : Type*} [CommRing R]

/-- The matrix `K` of the springs: the force on the particles is `-K q`. -/
def springMatrix (N : ℕ) (k : R) : Matrix (Fin N) (Fin N) R :=
  of fun i j => (if j.val + 1 = i.val + 1 then 2 * k else 0)
    - (if j.val + 1 = i.val then k else 0) - (if j.val + 1 = i.val + 2 then k else 0)

theorem springMatrix_mulVec (k : R) (v : Fin N → R) (i : Fin N) :
    (springMatrix N k *ᵥ v) i
      = k * (2 * wall v (i + 1) - wall v i - wall v (i + 2)) := by
  simp only [mulVec, dotProduct, springMatrix, of_apply, sub_mul, ite_mul, zero_mul,
    sum_sub_distrib, sum_ite_eq_wall (fun j => _ * v j)]
  have h : ∀ (c : R) (m : ℕ), wall (fun j => c * v j) m = c * wall v m := fun c m => by
    unfold wall
    split_ifs <;> simp
  simp only [h]
  ring

theorem springMatrix_transpose (k : R) : (springMatrix N k)ᵀ = springMatrix N k := by
  ext i j
  simp only [transpose_apply, springMatrix, of_apply]
  rw [show (if i.val + 1 = j.val + 1 then 2 * k else 0)
      = if j.val + 1 = i.val + 1 then 2 * k else 0 from if_congr eq_comm rfl rfl,
    show (if i.val + 1 = j.val then k else 0) = if j.val + 1 = i.val + 2 then k else 0 from
      if_congr (by omega) rfl rfl,
    show (if i.val + 1 = j.val + 2 then k else 0) = if j.val + 1 = i.val then k else 0 from
      if_congr (by omega) rfl rfl]
  ring

end Springs

/-- The state of the chain: the displacements `q` (left summand) and the velocities `p` (right
summand). -/
abbrev PhaseSpace (N : ℕ) : Type := Fin N ⊕ Fin N → ℝ

/-- **A harmonic chain with baths and random reversals** of the velocities. -/
structure Chain (N : ℕ) where
  /-- The stiffness `k` of the springs. -/
  stiffness : ℝ
  /-- The friction `γᵢ` of the Langevin bath at site `i`; `0` if there is none. -/
  friction : Fin N → ℝ
  /-- The temperature `θᵢ` of the bath at site `i`. -/
  temperature : Fin N → ℝ
  /-- The rate `λ` at which each velocity is reversed. -/
  rate : ℝ
  stiffness_pos : 0 < stiffness
  friction_nonneg : ∀ i, 0 ≤ friction i
  rate_nonneg : 0 ≤ rate

namespace Chain

variable (S : Chain N)

/-- The first particle is in contact with a bath. -/
def HasFirstBath : Prop := ∀ i : Fin N, i.val = 0 → 0 < S.friction i

/-- The force `Fᵢ = k (q_{i+1} - 2qᵢ + q_{i-1})` on particle `i`. -/
def force (q : Fin N → ℝ) (i : Fin N) : ℝ :=
  S.stiffness * (wall q (i + 2) - 2 * q i + wall q i)

theorem force_eq_neg_mulVec (q : Fin N → ℝ) (i : Fin N) :
    S.force q i = -(springMatrix N S.stiffness *ᵥ q) i := by
  rw [force, springMatrix_mulVec, wall_apply]
  ring

/-- The energy `H = ∑ pᵢ²/2 + (k/2) ∑ₓ (q_{x+1} - qₓ)²`. -/
noncomputable def energy (z : PhaseSpace N) : ℝ :=
  ∑ i, z (.inr i) ^ 2 / 2
    + S.stiffness / 2 * ∑ x ∈ range (N + 1),
      (wall (z ∘ .inl) (x + 1) - wall (z ∘ .inl) x) ^ 2

/-- The matrix of the drift: `q' = p`, `p' = -K q - γ p`. -/
noncomputable def driftMatrix : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  fromBlocks 0 1 (-springMatrix N S.stiffness) (-diagonal S.friction)

/-- The reversal of the velocity of particle `i`. -/
def flipMatrix (i : Fin N) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  diagonal (Function.update (1 : PhaseSpace N) (.inr i) (-1))

theorem flipMatrix_mulVec (i : Fin N) (z : PhaseSpace N) :
    flipMatrix i *ᵥ z = Function.update z (.inr i) (-z (.inr i)) := by
  funext a
  rw [flipMatrix, mulVec_diagonal]
  rcases eq_or_ne a (.inr i) with rfl | h <;> simp [*]

/-- A matrix as a continuous linear map. -/
noncomputable def matrixCLM (M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :
    PhaseSpace N →L[ℝ] PhaseSpace N :=
  (Matrix.mulVecLin M).toContinuousLinearMap

@[simp] theorem matrixCLM_apply (M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (z : PhaseSpace N) : matrixCLM M z = M *ᵥ z :=
  rfl

/-- **The generator** `𝓛` of the evolution, on functions of class `C²`. -/
noncomputable def generator (f : PhaseSpace N → ℝ) (z : PhaseSpace N) : ℝ :=
  linearDiffusionGenerator (matrixCLM S.driftMatrix) (fun i : Fin N => Pi.single (.inr i) 1)
    (fun i => S.friction i * S.temperature i) (fun i => matrixCLM (flipMatrix i))
    (fun _ => S.rate) f z

/-- The drift: `q' = p` and `p' = F - γ p`. -/
theorem driftMatrix_mulVec (z : PhaseSpace N) :
    S.driftMatrix *ᵥ z = Sum.elim (z ∘ .inr)
      (fun i => S.force (z ∘ .inl) i - S.friction i * z (.inr i)) := by
  conv_lhs => rw [driftMatrix, ← Sum.elim_comp_inl_inr z, fromBlocks_mulVec]
  congr 1
  · simp
  · funext i
    rw [force_eq_neg_mulVec]
    simp only [Pi.add_apply, neg_mulVec, Pi.neg_apply, mulVec_diagonal, Function.comp_apply,
      Sum.elim_comp_inl_inr]
    ring

/-- The generator in coordinates. -/
theorem generator_eq (f : PhaseSpace N → ℝ) (z : PhaseSpace N) :
    S.generator f z
      = (∑ i, z (.inr i) * fderiv ℝ f z (Pi.single (.inl i) 1))
        + (∑ i, S.force (z ∘ .inl) i * fderiv ℝ f z (Pi.single (.inr i) 1))
        + (∑ i, S.friction i
          * (S.temperature i
              * fderiv ℝ (fderiv ℝ f) z (Pi.single (.inr i) 1) (Pi.single (.inr i) 1)
            - z (.inr i) * fderiv ℝ f z (Pi.single (.inr i) 1)))
        + S.rate * ∑ i, (f (Function.update z (.inr i) (-z (.inr i))) - f z) := by
  have h : ∀ w : PhaseSpace N, fderiv ℝ f z w = ∑ a, w a * fderiv ℝ f z (Pi.single a 1) := by
    intro w
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp [map_sum]
  rw [generator, linearDiffusionGenerator, matrixCLM_apply, h, Fintype.sum_sum_type,
    driftMatrix_mulVec]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, matrixCLM_apply,
    flipMatrix_mulVec, mul_sum, mul_sub, sub_mul, sum_sub_distrib, mul_assoc]
  ring

/-- **A stationary state**: a probability measure with finite second moments and `∫ 𝓛φ dμ = 0`
for every `φ` of class `C²` with compact support. -/
structure IsStationaryMeasure (μ : Measure (PhaseSpace N)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- The second moments are finite. -/
  integrable_norm_sq : Integrable (fun z => ‖z‖ ^ 2) μ
  /-- The mean of `𝓛φ` vanishes. -/
  integral_generator : ∀ φ : PhaseSpace N → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    ∫ z, S.generator φ z ∂μ = 0

/-- The matrix `A` of the equation of the second moments: the drift, where the reversals act like
an additional friction `2λ`. -/
noncomputable def momentMatrix : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  fromBlocks 0 1 (-springMatrix N S.stiffness) (-diagonal (fun i => S.friction i + 2 * S.rate))

/-- The source `D` of the equation of the second moments: `2γᵢθᵢ + 4λ⟨pᵢ²⟩` at the velocity of
particle `i`. -/
noncomputable def momentSource (C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  diagonal (Sum.elim 0 fun i =>
    2 * S.friction i * S.temperature i + 4 * S.rate * C (.inr i) (.inr i))

/-- **The second moments of a stationary state**: a symmetric matrix `C` of second moments of
`(q, p)` with `A C + C Aᵀ + D(C) = 0`. -/
structure IsStationaryMoments (C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) : Prop where
  isSymm : C.IsSymm
  /-- The second moments do not change in time. -/
  balance : S.momentMatrix * C + C * S.momentMatrixᵀ + S.momentSource C = 0

/-- The second moments `⟨z_a z_b⟩` of a measure. -/
noncomputable def secondMoments (μ : Measure (PhaseSpace N)) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  of fun a b => ∫ z, z a * z b ∂μ

theorem integrable_mul_of_integrable_norm_sq {μ : Measure (PhaseSpace N)}
    (h : Integrable (fun z => ‖z‖ ^ 2) μ) (a b : Fin N ⊕ Fin N) :
    Integrable (fun z => z a * z b) μ := by
  refine h.mono' (by fun_prop : Continuous fun z : PhaseSpace N => z a * z b).aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [norm_mul, sq]
  exact mul_le_mul (norm_le_pi_norm z a) (norm_le_pi_norm z b) (norm_nonneg _) (norm_nonneg _)

variable {S}

/-- The stationarity identity holds for the products of two coordinates. -/
theorem IsStationaryMeasure.integral_generator_mul {μ : Measure (PhaseSpace N)}
    (h : S.IsStationaryMeasure μ) (a b : Fin N ⊕ Fin N) :
    ∫ z, S.generator (fun z => z a * z b) z ∂μ = 0 := by
  have := h.isProbabilityMeasure
  set P : Fin N ⊕ Fin N → PhaseSpace N →L[ℝ] ℝ := ContinuousLinearMap.proj with hP
  set B : PhaseSpace N →L[ℝ] PhaseSpace N →L[ℝ] ℝ :=
    (P a).smulRight (P b) + (P b).smulRight (P a) with hB
  have hf : ContDiff ℝ 2 fun z : PhaseSpace N => z a * z b :=
    (P a).contDiff.mul (P b).contDiff
  have h1 : fderiv ℝ (fun z : PhaseSpace N => z a * z b) = B := by
    funext z
    refine (((P a).hasFDerivAt (x := z)).mul (P b).hasFDerivAt).fderiv.trans ?_
    ext w
    simp [hB, hP]
  have hbound : ∀ (z : PhaseSpace N) c, |z c| ≤ ‖z‖ := fun z c => norm_le_pi_norm z c
  refine integral_linearDiffusionGenerator_eq_zero h.integrable_norm_sq _ _ _ _ _
    h.integral_generator hf (c := ‖B‖ + 1) (fun z => ?_) (fun z => ?_) fun z => ?_
  · have h2 : |z a * z b| ≤ ‖z‖ ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (hbound z a) (hbound z b) (abs_nonneg _) (norm_nonneg _)
    refine h2.trans ?_
    have := mul_nonneg (norm_nonneg B) (add_nonneg zero_le_one (sq_nonneg ‖z‖))
    nlinarith
  · rw [h1]
    refine (B.le_opNorm z).trans ?_
    have := mul_nonneg (norm_nonneg B) zero_le_one
    nlinarith [norm_nonneg z]
  · rw [h1, ContinuousLinearMap.fderiv]
    exact le_add_of_nonneg_right zero_le_one

variable (S) in
/-- `𝓛(z_a z_b)`. -/
theorem generator_mul (a b : Fin N ⊕ Fin N) (z : PhaseSpace N) :
    S.generator (fun z => z a * z b) z
      = (S.driftMatrix *ᵥ z) a * z b + z a * (S.driftMatrix *ᵥ z) b
        + ∑ i, S.friction i * S.temperature i * (2 * ((Pi.single (.inr i) 1 : PhaseSpace N) a
          * (Pi.single (.inr i) 1 : PhaseSpace N) b))
        + ∑ i, S.rate * ((flipMatrix i *ᵥ z) a * (flipMatrix i *ᵥ z) b - z a * z b) := by
  set P : Fin N ⊕ Fin N → PhaseSpace N →L[ℝ] ℝ := ContinuousLinearMap.proj with hP
  have h1 : fderiv ℝ (fun z : PhaseSpace N => z a * z b)
      = ⇑((P a).smulRight (P b) + (P b).smulRight (P a)) := by
    funext z
    refine (((P a).hasFDerivAt (x := z)).mul (P b).hasFDerivAt).fderiv.trans ?_
    ext w
    simp [hP]
  simp only [generator, linearDiffusionGenerator, h1, ContinuousLinearMap.fderiv,
    matrixCLM_apply]
  simp only [hP, add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    smul_apply, smul_eq_mul]
  congr 1
  congr 1
  · ring
  · exact sum_congr rfl fun i _ => by ring

/-- **The second moments of a stationary state solve the moment equations.** -/
theorem IsStationaryMeasure.isStationaryMoments {μ : Measure (PhaseSpace N)}
    (h : S.IsStationaryMeasure μ) : S.IsStationaryMoments (secondMoments μ) := by
  have := h.isProbabilityMeasure
  have hint := integrable_mul_of_integrable_norm_sq h.integrable_norm_sq
  refine ⟨IsSymm.ext fun a b => integral_congr_ae (.of_forall fun z => mul_comm _ _), ?_⟩
  ext a b
  have h0 := h.integral_generator_mul a b
  simp only [generator_mul] at h0
  have hlin : ∀ (M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) (a b),
      Integrable (fun z => (M *ᵥ z) a * z b) μ
        ∧ ∫ z, (M *ᵥ z) a * z b ∂μ = (M * secondMoments μ) a b := by
    intro M a b
    have e : (fun z : PhaseSpace N => (M *ᵥ z) a * z b) = fun z => ∑ c, M a c * (z c * z b) := by
      funext z
      simp only [mulVec, dotProduct, sum_mul, mul_assoc]
    refine ⟨e ▸ integrable_finsetSum _ fun c _ => (hint c b).const_mul _, ?_⟩
    rw [e, integral_finsetSum _ fun c _ => (hint c b).const_mul _, Matrix.mul_apply]
    exact sum_congr rfl fun c _ => integral_const_mul _ _
  have hflip : ∀ i, Integrable (fun z => (flipMatrix i *ᵥ z) a * (flipMatrix i *ᵥ z) b) μ
      ∧ ∫ z, (flipMatrix i *ᵥ z) a * (flipMatrix i *ᵥ z) b ∂μ
        = Function.update (1 : PhaseSpace N) (.inr i) (-1) a * Function.update (1 : PhaseSpace N) (.inr i) (-1) b
          * secondMoments μ a b := by
    intro i
    have e : (fun z : PhaseSpace N => (flipMatrix i *ᵥ z) a * (flipMatrix i *ᵥ z) b)
        = fun z => (Function.update (1 : PhaseSpace N) (.inr i) (-1) a * Function.update (1 : PhaseSpace N) (.inr i) (-1) b)
          * (z a * z b) := by
      funext z
      simp only [flipMatrix, mulVec_diagonal]
      ring
    exact ⟨e ▸ (hint a b).const_mul _, by rw [e, integral_const_mul]; rfl⟩
  have hswap : (fun z => z a * (S.driftMatrix *ᵥ z) b) = fun z => (S.driftMatrix *ᵥ z) b * z a :=
    funext fun z => mul_comm _ _
  have hi1 := (hlin S.driftMatrix a b).1
  have hi2 : Integrable (fun z => z a * (S.driftMatrix *ᵥ z) b) μ := hswap ▸ (hlin _ b a).1
  have hi3 : ∀ i ∈ univ, Integrable (fun z => S.rate
      * ((flipMatrix i *ᵥ z) a * (flipMatrix i *ᵥ z) b - z a * z b)) μ := fun i _ =>
    ((hflip i).1.sub (hint a b)).const_mul _
  have hi12 : Integrable (fun z => (S.driftMatrix *ᵥ z) a * z b
      + z a * (S.driftMatrix *ᵥ z) b) μ := hi1.add hi2
  have hi123 : Integrable (fun z => (S.driftMatrix *ᵥ z) a * z b
      + z a * (S.driftMatrix *ᵥ z) b + ∑ i : Fin N, S.friction i * S.temperature i
        * (2 * ((Pi.single (.inr i) 1 : PhaseSpace N) a
          * (Pi.single (.inr i) 1 : PhaseSpace N) b))) μ := hi12.add (integrable_const _)
  rw [integral_add hi123 (integrable_finsetSum _ hi3), integral_add hi12 (integrable_const _),
    integral_add hi1 hi2, integral_finsetSum _ hi3, integral_const, probReal_univ, one_smul,
    (hlin _ a b).2, hswap, (hlin _ b a).2] at h0
  have h4 : ∀ i, ∫ z, S.rate * ((flipMatrix i *ᵥ z) a * (flipMatrix i *ᵥ z) b - z a * z b) ∂μ
      = S.rate * (Function.update (1 : PhaseSpace N) (.inr i) (-1) a * Function.update (1 : PhaseSpace N) (.inr i) (-1) b - 1)
        * secondMoments μ a b := by
    intro i
    rw [integral_const_mul, integral_sub (hflip i).1 (hint a b), (hflip i).2,
      show ∫ z, z a * z b ∂μ = secondMoments μ a b from rfl]
    ring
  simp only [h4] at h0
  have hsymm : ∀ a b, secondMoments μ a b = secondMoments μ b a := fun a b =>
    integral_congr_ae (.of_forall fun z => mul_comm _ _)
  have hT : (secondMoments μ * S.momentMatrixᵀ) a b = (S.momentMatrix * secondMoments μ) b a := by
    simp only [Matrix.mul_apply, transpose_apply, hsymm a]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have hA : S.momentMatrix
      = S.driftMatrix - diagonal (Sum.elim 0 fun _ => 2 * S.rate) := by
    ext (i | i) (j | j) <;> simp [momentMatrix, driftMatrix, diagonal_apply]
    split_ifs <;> ring
  rw [Matrix.add_apply, Matrix.add_apply, hT, hA]
  simp only [Matrix.sub_mul, Matrix.sub_apply, diagonal_mul, Matrix.zero_apply, momentSource]
  rw [hsymm b a]
  -- the reversals: `∑ᵢ (σᵢ(a) σᵢ(b) - 1)` and the terms on the diagonal
  rcases a with a | a <;> rcases b with b | b
  all_goals
    simp only [diagonal_apply, Sum.elim_inl, Sum.elim_inr, Function.update_apply, Pi.one_apply,
      Pi.single_apply, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, ite_false,
      Pi.zero_apply, mul_zero, zero_mul, sum_const_zero, add_zero, sub_zero, sub_self,
      mul_one, one_mul, ite_self] at h0 ⊢
  · linear_combination h0
  · have e : ∑ i : Fin N, S.rate * ((if b = i then (-1 : ℝ) else 1) - 1)
        * secondMoments μ (.inl a) (.inr b) = -(2 * S.rate * secondMoments μ (.inl a) (.inr b)) := by
      rw [sum_eq_single b (fun i _ hi => by rw [ite_eq_right hi.symm]; ring)
        (fun h => absurd (mem_univ _) h), ite_eq_left rfl]
      ring
    rw [e] at h0
    linear_combination h0
  · have e : ∑ i : Fin N, S.rate * ((if a = i then (-1 : ℝ) else 1) - 1)
        * secondMoments μ (.inr a) (.inl b) = -(2 * S.rate * secondMoments μ (.inr a) (.inl b)) := by
      rw [sum_eq_single a (fun i _ hi => by rw [ite_eq_right hi.symm]; ring)
        (fun h => absurd (mem_univ _) h), ite_eq_left rfl]
      ring
    rw [e, hsymm (.inr a) (.inl b)] at h0
    rw [hsymm (.inr a) (.inl b)]
    linear_combination h0
  · rcases eq_or_ne a b with rfl | hab
    · have e : ∀ i : Fin N, (if a = i then (-1 : ℝ) else 1) * (if a = i then (-1 : ℝ) else 1) - 1
          = 0 := fun i => by split_ifs <;> norm_num
      have e' : ∑ i : Fin N, S.friction i * S.temperature i
            * (2 * ((if a = i then (1 : ℝ) else 0) * (if a = i then (1 : ℝ) else 0)))
          = 2 * S.friction a * S.temperature a := by
        rw [sum_eq_single a (fun i _ hi => by rw [ite_eq_right hi.symm]; ring)
          (fun h => absurd (mem_univ _) h), ite_eq_left rfl]
        ring
      simp only [e, e', mul_zero, zero_mul, sum_const_zero, add_zero] at h0
      rw [ite_eq_left rfl]
      linear_combination h0
    · have e' : ∑ i : Fin N, S.friction i * S.temperature i
            * (2 * ((if a = i then (1 : ℝ) else 0) * (if b = i then (1 : ℝ) else 0))) = 0 := by
        refine sum_eq_zero fun i _ => ?_
        split_ifs with h1 h2 <;> first | exact absurd (h1.trans h2.symm) hab | ring
      have e : ∑ i : Fin N, S.rate * ((if a = i then (-1 : ℝ) else 1)
            * (if b = i then (-1 : ℝ) else 1) - 1) * secondMoments μ (.inr a) (.inr b)
          = -(4 * S.rate * secondMoments μ (.inr a) (.inr b)) := by
        have hsplit : ∀ i : Fin N, S.rate * ((if a = i then (-1 : ℝ) else 1)
              * (if b = i then (-1 : ℝ) else 1) - 1) * secondMoments μ (.inr a) (.inr b)
            = (if i = a then -(2 * S.rate * secondMoments μ (.inr a) (.inr b)) else 0)
              + (if i = b then -(2 * S.rate * secondMoments μ (.inr a) (.inr b)) else 0) := by
          intro i
          rcases eq_or_ne i a with rfl | ha
          · rw [ite_eq_left rfl, ite_eq_right hab.symm, ite_eq_left rfl, ite_eq_right hab]
            ring
          rcases eq_or_ne i b with rfl | hb
          · rw [ite_eq_right hab, ite_eq_left rfl, ite_eq_right ha, ite_eq_left rfl]
            ring
          rw [ite_eq_right ha.symm, ite_eq_right hb.symm, ite_eq_right ha, ite_eq_right hb]
          ring
        rw [sum_congr rfl fun i _ => hsplit i, sum_add_distrib, sum_ite_eq', sum_ite_eq',
          ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]
        ring
      rw [e, e'] at h0
      rw [ite_eq_right hab]
      linear_combination h0

end Chain

end PhysicsMath.StatisticalMechanics.HeatConduction
