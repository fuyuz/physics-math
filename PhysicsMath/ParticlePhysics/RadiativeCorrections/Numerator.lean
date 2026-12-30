module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Contractions
public import PhysicsMath.ParticlePhysics.RadiativeCorrections.LoopIntegral

/-!
# The numerator of the vertex

The numerator of the one-loop vertex in Feynman's gauge is `γ^ν (k̸' + m) γ^μ (k̸ + m) γ_ν` with
`k' = k + q`. This file reduces it with the contraction identities, proves Gordon's decomposition
of the current, and evaluates the numerator at the momentum `k = z p - y q` that the shift of the
integration variable leaves over. Pure Dirac algebra; nothing is assumed about nature.

## Main definitions
- `vertexMatrix γ m q k μ = γ^ν (k̸ + q̸ + m) γ^μ (k̸ + m) γ_ν`
- `oneLoopAmplitude γ m u' u q μ k = ū' γ^ν (k̸ + q̸ + m) γ^μ (k̸ + m) γ_ν u`
- `sigmaTensor γ μ ν = σ^μν = (i/2) [γ^μ, γ^ν]`
- `pauliMatrixOf γ q μ = i σ^μν q_ν`

## Main results
- `vertexMatrix_eq`: `-2 [k̸ γ^μ k̸' + m² γ^μ - 2m (k + k')^μ]`
- `two_mul_diracBar_gamma`: **Gordon's identity**
  `2m ū' γ^μ u = ū' [(p + p')^μ + i σ^μν q_ν] u`
- `oneLoopAmplitude_loopShift`: the numerator at `k = z p - y q`
- `oneLoopAmplitude_eq_quadraticNumerator`, `sum_metricSign_mul_vertexQuadratic`: the amplitude as
  a polynomial in `k`, and the trace of its quadratic part

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §6.2, §6.3
- R. P. Feynman, *Space-Time Approach to Quantum Electrodynamics*, Phys. Rev. 76, 769 (1949)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.RadiativeCorrections

open Matrix Complex PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-! ### The matrices -/

/-- `γ^ν (k̸' + m) γ^μ (k̸ + m) γ_ν` with `k' = k + q`. -/
def vertexMatrix (γ : Fin 4 → Matrix n n ℂ) (m : ℝ) (q k : FourVector) (μ : Fin 4) :
    Matrix n n ℂ :=
  gammaContract γ
    ((slash γ (k + q) + (m : ℂ) • 1) * γ μ * (slash γ k + (m : ℂ) • 1))

/-- `σ^μν = (i/2) (γ^μ γ^ν - γ^ν γ^μ)`. -/
noncomputable def sigmaTensor (γ : Fin 4 → Matrix n n ℂ) (μ ν : Fin 4) : Matrix n n ℂ :=
  (I / 2) • (γ μ * γ ν - γ ν * γ μ)

/-- `i σ^μν q_ν`. -/
noncomputable def pauliMatrixOf (γ : Fin 4 → Matrix n n ℂ) (q : FourVector) (μ : Fin 4) :
    Matrix n n ℂ :=
  ∑ ν, ((metricSign ν * q ν : ℝ) : ℂ) • (I • sigmaTensor γ μ ν)

omit [DecidableEq n] in
/-- `i σ^μν q_ν = -(γ^μ q̸ - q̸ γ^μ)/2`. -/
theorem pauliMatrixOf_eq (q : FourVector) (μ : Fin 4) :
    pauliMatrixOf γ q μ = -(2 : ℂ)⁻¹ • (γ μ * slash γ q - slash γ q * γ μ) := by
  simp only [pauliMatrixOf, sigmaTensor, slash, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_sub_distrib, ← smul_sub, Finset.smul_sum,
    smul_smul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  congr 1
  linear_combination (((metricSign ν * q ν : ℝ) : ℂ) / 2) * I_mul_I

/-- `γ^μ a̸ + a̸ γ^μ = 2 a^μ`. -/
theorem gamma_mul_slash_add (h : IsClifford γ) (a : FourVector) (μ : Fin 4) :
    γ μ * slash γ a + slash γ a * γ μ = ((2 * a μ : ℝ) : ℂ) • 1 := by
  have h1 := h.slash_mul_slash_add (Pi.single μ 1) a
  rw [minkowski_comm, minkowski_single_right] at h1
  rw [gamma_eq_smul_slash (γ := γ) μ, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, h1, smul_smul,
    ← ofReal_mul]
  congr 2
  linear_combination (2 * a μ) * metricSign_mul_self μ

omit [DecidableEq n] in
private theorem gammaContract_neg (X : Matrix n n ℂ) :
    gammaContract γ (-X) = -gammaContract γ X := by
  rw [← neg_one_smul ℂ X, gammaContract_smul, neg_one_smul]

/-- `γ^ν γ^μ γ_ν = -2 γ^μ`. -/
theorem gammaContract_gamma (h : IsClifford γ) (μ : Fin 4) :
    gammaContract γ (γ μ) = (-2 : ℂ) • γ μ := by
  rw [gamma_eq_smul_slash (γ := γ) μ, gammaContract_smul, gammaContract_slash h, smul_comm]

/-- **The numerator of the vertex**:
`γ^ν (k̸' + m) γ^μ (k̸ + m) γ_ν = -2 [k̸ γ^μ k̸' + m² γ^μ - 2m (k + k')^μ]`. -/
theorem vertexMatrix_eq (h : IsClifford γ) (m : ℝ) (q k : FourVector) (μ : Fin 4) :
    vertexMatrix γ m q k μ
      = (-2 : ℂ) • (slash γ k * γ μ * slash γ (k + q) + (m : ℂ) ^ 2 • γ μ
        - ((2 * m * (k μ + (k + q) μ) : ℝ) : ℂ) • 1) := by
  set e : FourVector := Pi.single μ 1 with he
  have hγ : γ μ = (metricSign μ : ℂ) • slash γ e := gamma_eq_smul_slash μ
  have hm : ∀ a : FourVector, (metricSign μ : ℂ) * ((4 * minkowski a e : ℝ) : ℂ)
      = ((4 * a μ : ℝ) : ℂ) := by
    intro a
    rw [he, minkowski_single_right, ← ofReal_mul]
    congr 1
    linear_combination (4 * a μ) * metricSign_mul_self μ
  have expand : (slash γ (k + q) + (m : ℂ) • 1) * γ μ * (slash γ k + (m : ℂ) • 1)
      = (metricSign μ : ℂ) • (slash γ (k + q) * slash γ e * slash γ k)
        + ((m : ℂ) * metricSign μ) • (slash γ (k + q) * slash γ e)
        + ((m : ℂ) * metricSign μ) • (slash γ e * slash γ k)
        + (m : ℂ) ^ 2 • γ μ := by
    rw [hγ]
    simp only [add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_one, smul_smul]
    module
  have h3 : (metricSign μ : ℂ) • gammaContract γ (slash γ (k + q) * slash γ e * slash γ k)
      = (-2 : ℂ) • (slash γ k * γ μ * slash γ (k + q)) := by
    rw [gammaContract_three_slash h, smul_comm, hγ, Matrix.mul_smul, Matrix.smul_mul]
  have h2 : ∀ a b : FourVector, ((m : ℂ) * metricSign μ)
        • gammaContract γ (slash γ a * slash γ b)
      = ((m : ℂ) * ((metricSign μ : ℂ) * ((4 * minkowski a b : ℝ) : ℂ))) • 1 := by
    intro a b
    rw [gammaContract_two_slash h, smul_smul, mul_assoc]
  have hea : ((4 * minkowski e k : ℝ) : ℂ) = ((4 * minkowski k e : ℝ) : ℂ) := by
    rw [minkowski_comm]
  rw [vertexMatrix, expand]
  simp only [gammaContract_add, gammaContract_smul]
  rw [h3, h2, h2, hea, hm, hm, gammaContract_gamma h]
  push_cast
  module

/-! ### Spinors -/

variable {m : ℝ} {p p' : FourVector} {u u' : n → ℂ}

omit [DecidableEq n] in
theorem diracBar_add (X Y : Matrix n n ℂ) :
    diracBar γ u' (X + Y) u = diracBar γ u' X u + diracBar γ u' Y u := by
  rw [diracBar, diracBar, diracBar, Matrix.mul_add, add_mulVec, dotProduct_add]

omit [DecidableEq n] in
theorem diracBar_smul (c : ℂ) (X : Matrix n n ℂ) :
    diracBar γ u' (c • X) u = c * diracBar γ u' X u := by
  rw [diracBar, diracBar, Matrix.mul_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]

omit [DecidableEq n] in
theorem diracBar_sub (X Y : Matrix n n ℂ) :
    diracBar γ u' (X - Y) u = diracBar γ u' X u - diracBar γ u' Y u := by
  rw [diracBar, diracBar, diracBar, Matrix.mul_sub, sub_mulVec, dotProduct_sub]

omit [DecidableEq n] in
/-- `ū' X p̸ = m ū' X` for a solution `u` of `(p̸ - m) u = 0`. -/
private theorem diracBar_mul_slash (hu : slash γ p *ᵥ u = (m : ℂ) • u) (X : Matrix n n ℂ) :
    diracBar γ u' (X * slash γ p) u = m * diracBar γ u' X u := by
  rw [diracBar, diracBar, ← Matrix.mul_assoc, ← mulVec_mulVec, hu, mulVec_smul,
    dotProduct_smul, smul_eq_mul]

/-- **Gordon's identity**: between solutions of the Dirac equation with the momenta `p` and `p'`,
`2m ū' γ^μ u = ū' [(p + p')^μ + i σ^μν q_ν] u` with `q = p' - p`. -/
theorem two_mul_diracBar_gamma (h : IsGammaFamily γ) (hu : slash γ p *ᵥ u = (m : ℂ) • u)
    (hu' : slash γ p' *ᵥ u' = (m : ℂ) • u') (μ : Fin 4) :
    2 * m * diracBar γ u' (γ μ) u
      = ((p μ + p' μ : ℝ) : ℂ) * diracBar γ u' 1 u
        + diracBar γ u' (pauliMatrixOf γ (p' - p) μ) u := by
  have hsub : slash γ (p' - p) = slash γ p' - slash γ p := map_sub (slashLinear γ) p' p
  have h1 : diracBar γ u' (γ μ * slash γ p') u
      = ((2 * p' μ : ℝ) : ℂ) * diracBar γ u' 1 u - m * diracBar γ u' (γ μ) u := by
    rw [eq_sub_of_add_eq (gamma_mul_slash_add h.toIsClifford p' μ), diracBar_sub, diracBar_smul,
      diracBar_slash_mul h hu']
  have h2 : diracBar γ u' (slash γ p * γ μ) u
      = ((2 * p μ : ℝ) : ℂ) * diracBar γ u' 1 u - m * diracBar γ u' (γ μ) u := by
    rw [eq_sub_of_add_eq' (gamma_mul_slash_add h.toIsClifford p μ), diracBar_sub,
      diracBar_smul, diracBar_mul_slash hu]
  rw [pauliMatrixOf_eq, hsub]
  simp only [Matrix.mul_sub, Matrix.sub_mul, diracBar_smul, diracBar_sub, h1, h2,
    diracBar_mul_slash hu, diracBar_slash_mul h hu']
  push_cast
  ring

/-! ### The amplitude -/

/-- **The numerator of the vertex between two spinors**,
`N^μ(k) = ū' γ^ν (k̸ + q̸ + m) γ^μ (k̸ + m) γ_ν u`. -/
def oneLoopAmplitude (γ : Fin 4 → Matrix n n ℂ) (m : ℝ) (u' u : n → ℂ) (q : FourVector)
    (μ : Fin 4) (k : FourVector) : ℂ :=
  diracBar γ u' (vertexMatrix γ m q k μ) u

/-- The quadratic part `-2 ū' x̸ γ^μ y̸ u` of the numerator, as a bilinear form. -/
private def quadraticForm (γ : Fin 4 → Matrix n n ℂ) (u' u : n → ℂ) (μ : Fin 4)
    (x y : FourVector) : ℂ :=
  -2 * diracBar γ u' (slash γ x * γ μ * slash γ y) u

/-- The constant coefficient of the numerator. -/
def vertexConstant (γ : Fin 4 → Matrix n n ℂ) (m : ℝ) (u' u : n → ℂ) (q : FourVector)
    (μ : Fin 4) : ℂ :=
  oneLoopAmplitude γ m u' u q μ 0

/-- The linear coefficients of the numerator. -/
def vertexLinear (γ : Fin 4 → Matrix n n ℂ) (m : ℝ) (u' u : n → ℂ) (q : FourVector)
    (μ α : Fin 4) : ℂ :=
  -2 * diracBar γ u' (slash γ (Pi.single α 1) * γ μ * slash γ q) u
    + ((8 * m * (Pi.single α 1 : FourVector) μ : ℝ) : ℂ) * diracBar γ u' 1 u

/-- The quadratic coefficients of the numerator. -/
def vertexQuadratic (γ : Fin 4 → Matrix n n ℂ) (u' u : n → ℂ) (μ α β : Fin 4) : ℂ :=
  -2 * diracBar γ u' (slash γ (Pi.single α 1) * γ μ * slash γ (Pi.single β 1)) u

/-- **The numerator is a polynomial of degree two** in the momentum of the loop. -/
theorem oneLoopAmplitude_eq_quadraticNumerator (h : IsClifford γ) (m : ℝ) (u' u : n → ℂ)
    (q : FourVector) (μ : Fin 4) :
    oneLoopAmplitude γ m u' u q μ
      = quadraticNumerator (vertexConstant γ m u' u q μ) (vertexLinear γ m u' u q μ)
        (vertexQuadratic γ u' u μ) := by
  funext k
  have hk : ∀ k : FourVector, oneLoopAmplitude γ m u' u q μ k
      = quadraticForm γ u' u μ k k
        + (-2 * diracBar γ u' (slash γ k * γ μ * slash γ q) u
          + ((8 * m * k μ : ℝ) : ℂ) * diracBar γ u' 1 u)
        + (-2 * (m : ℂ) ^ 2 * diracBar γ u' (γ μ) u
          + ((4 * m * q μ : ℝ) : ℂ) * diracBar γ u' 1 u) := by
    intro k
    rw [oneLoopAmplitude, vertexMatrix_eq h, slash_add, Matrix.mul_add, quadraticForm,
      diracBar_smul, diracBar_sub, diracBar_add, diracBar_add, diracBar_smul, diracBar_smul,
      Pi.add_apply]
    push_cast
    ring
  have h0 : slash γ (0 : FourVector) = 0 := map_zero (slashLinear γ)
  have hc : vertexConstant γ m u' u q μ
      = -2 * (m : ℂ) ^ 2 * diracBar γ u' (γ μ) u
        + ((4 * m * q μ : ℝ) : ℂ) * diracBar γ u' 1 u := by
    have hz : diracBar γ u' 0 u = 0 := by
      simp [diracBar]
    rw [vertexConstant, hk, quadraticForm, h0, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.zero_mul, hz]
    simp
  have expand : ∀ X : Matrix n n ℂ, diracBar γ u' (slash γ k * X) u
      = ∑ α, (k α : ℂ) * diracBar γ u' (slash γ (Pi.single α 1) * X) u := by
    intro X
    rw [slash_eq_sum_unitFour k]
    simp only [unitFour, Fin.sum_univ_four, add_mul, Matrix.smul_mul, diracBar_add, diracBar_smul]
  have expand' : ∀ X : Matrix n n ℂ, diracBar γ u' (X * slash γ k) u
      = ∑ β, (k β : ℂ) * diracBar γ u' (X * slash γ (Pi.single β 1)) u := by
    intro X
    rw [slash_eq_sum_unitFour k]
    simp only [unitFour, Fin.sum_univ_four, mul_add, Matrix.mul_smul, diracBar_add, diracBar_smul]
  have hquad : quadraticForm γ u' u μ k k
      = ∑ α, ∑ β, vertexQuadratic γ u' u μ α β * k α * k β := by
    rw [quadraticForm, Matrix.mul_assoc, expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Matrix.mul_assoc, expand', Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [vertexQuadratic]
    ring
  have hlin : -2 * diracBar γ u' (slash γ k * γ μ * slash γ q) u
        + ((8 * m * k μ : ℝ) : ℂ) * diracBar γ u' 1 u
      = ∑ α, vertexLinear γ m u' u q μ α * k α := by
    have hkμ : (k μ : ℂ) = ∑ α, (k α : ℂ) * (((Pi.single α 1 : FourVector) μ : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single μ (fun α _ hα => by
        rw [Pi.single_eq_of_ne hα.symm, ofReal_zero, mul_zero]) (by simp), Pi.single_eq_same,
        ofReal_one, mul_one]
    rw [Matrix.mul_assoc, expand]
    simp only [vertexLinear, ← Matrix.mul_assoc, ofReal_mul, hkμ, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    ring
  rw [hk, hc, hquad, hlin, quadraticNumerator]
  ring

/-- **The trace of the quadratic part**: `η_αβ a^αβ = 4 ū' γ^μ u`. -/
theorem sum_metricSign_mul_vertexQuadratic (h : IsClifford γ) (u' u : n → ℂ) (μ : Fin 4) :
    ∑ α, (metricSign α : ℂ) * vertexQuadratic γ u' u μ α α
      = 4 * diracBar γ u' (γ μ) u := by
  have h1 : ∑ α, (metricSign α : ℂ) * vertexQuadratic γ u' u μ α α
      = -2 * diracBar γ u' (gammaContract γ (γ μ)) u := by
    simp only [gammaContract, unitFour, Fin.sum_univ_four, diracBar_add, diracBar_smul,
      vertexQuadratic]
    ring
  rw [h1, gammaContract_gamma h, diracBar_smul]
  ring

/-- **The numerator at `k = z p - y q`**, between solutions of the Dirac equation, with
`x = 1 - y - z`:
`ū' N^μ u = -2 ū' {γ^μ [(1-x)(1-y) q² + (1 - 2z - z²) m²] + (p+p')^μ m z (z-1)
  + q^μ m (z-2)(x-y)} u`. -/
theorem oneLoopAmplitude_loopShift (h : IsGammaFamily γ) (hu : slash γ p *ᵥ u = (m : ℂ) • u)
    (hu' : slash γ p' *ᵥ u' = (m : ℂ) • u') (y z : ℝ) (μ : Fin 4) :
    oneLoopAmplitude γ m u' u (p' - p) μ (loopShift p p' y z)
      = -2 * ((((y + z) * (1 - y) * minkowski (p' - p) (p' - p)
              + (1 - 2 * z - z ^ 2) * m ^ 2 : ℝ) : ℂ) * diracBar γ u' (γ μ) u
          + ((m * z * (z - 1) * (p μ + p' μ)
              + m * (z - 2) * (1 - 2 * y - z) * (p' μ - p μ) : ℝ) : ℂ)
            * diracBar γ u' 1 u) := by
  set q : FourVector := p' - p with hq
  set c := h.toIsClifford with hc
  set V := diracBar γ u' (γ μ) u with hV
  set S := diracBar γ u' 1 u with hS
  have hsq : slash γ q = slash γ p' - slash γ p := map_sub (slashLinear γ) p' p
  have hk : slash γ (loopShift p p' y z) = (z : ℂ) • slash γ p - (y : ℂ) • slash γ q := by
    rw [loopShift, ← hq]
    rw [sub_eq_add_neg, slash_add, ← neg_one_smul ℝ (y • q), slash_smul, slash_smul, slash_smul]
    push_cast
    module
  -- the three matrix elements with `q̸`
  have h1 : diracBar γ u' (γ μ * slash γ p') u = ((2 * p' μ : ℝ) : ℂ) * S - m * V := by
    rw [eq_sub_of_add_eq (gamma_mul_slash_add c p' μ), diracBar_sub, diracBar_smul,
      diracBar_slash_mul h hu']
  have h2 : diracBar γ u' (slash γ p * γ μ) u = ((2 * p μ : ℝ) : ℂ) * S - m * V := by
    rw [eq_sub_of_add_eq' (gamma_mul_slash_add c p μ), diracBar_sub,
      diracBar_smul, diracBar_mul_slash hu]
  have A : diracBar γ u' (γ μ * slash γ q) u = ((2 * p' μ : ℝ) : ℂ) * S - 2 * m * V := by
    rw [hsq, Matrix.mul_sub, diracBar_sub, h1, diracBar_mul_slash hu]
    ring
  have B : diracBar γ u' (slash γ q * γ μ) u = 2 * m * V - ((2 * p μ : ℝ) : ℂ) * S := by
    rw [hsq, Matrix.sub_mul, diracBar_sub, diracBar_slash_mul h hu', h2]
    ring
  have C : diracBar γ u' (slash γ q * γ μ * slash γ q) u = -(minkowski q q : ℂ) * V := by
    have e : slash γ q * γ μ * slash γ q
        = ((2 * q μ : ℝ) : ℂ) • slash γ q - (minkowski q q : ℂ) • γ μ := by
      have e1 : slash γ q * γ μ = ((2 * q μ : ℝ) : ℂ) • 1 - γ μ * slash γ q :=
        eq_sub_of_add_eq' (gamma_mul_slash_add c q μ)
      rw [e1, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
        c.slash_mul_self, Matrix.mul_smul, Matrix.mul_one]
    have hq0 : diracBar γ u' (slash γ q) u = 0 := by
      have a := diracBar_slash_mul h hu' 1 u
      have b := diracBar_mul_slash (γ := γ) (u' := u') hu 1
      rw [Matrix.mul_one] at a
      rw [Matrix.one_mul] at b
      rw [hsq, diracBar_sub, a, b, sub_self]
    rw [e, diracBar_sub, diracBar_smul, diracBar_smul, hq0]
    ring
  have key : diracBar γ u' (slash γ (loopShift p p' y z) * γ μ
        * slash γ (loopShift p p' y z + q)) u
      = (z : ℂ) ^ 2 * m ^ 2 * V + z * m * (1 - y) * diracBar γ u' (γ μ * slash γ q) u
        - (y + z) * (z * m) * diracBar γ u' (slash γ q * γ μ) u
        - (y + z) * (1 - y) * diracBar γ u' (slash γ q * γ μ * slash γ q) u := by
    have hp's : slash γ p' = slash γ p + slash γ q := by
      rw [hsq]
      abel
    -- `ū' k̸ = ū' (zm - (y+z) q̸)` and `k̸' u = (zm + (1-y) q̸) u`
    have right : ∀ X : Matrix n n ℂ,
        diracBar γ u' (X * slash γ (loopShift p p' y z + q)) u
          = z * m * diracBar γ u' X u + (1 - y) * diracBar γ u' (X * slash γ q) u := by
      intro X
      rw [slash_add, hk, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
        diracBar_add, diracBar_sub, diracBar_smul, diracBar_smul, diracBar_mul_slash hu]
      ring
    have left : ∀ X : Matrix n n ℂ,
        diracBar γ u' (slash γ (loopShift p p' y z) * X) u
          = z * m * diracBar γ u' X u - (y + z) * diracBar γ u' (slash γ q * X) u := by
      intro X
      have e : slash γ (loopShift p p' y z)
          = (z : ℂ) • slash γ p' - ((y + z : ℝ) : ℂ) • slash γ q := by
        rw [hk, hp's]
        push_cast
        module
      rw [e, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, diracBar_sub, diracBar_smul,
        diracBar_smul, diracBar_slash_mul h hu']
      push_cast
      ring
    rw [right, Matrix.mul_assoc (slash γ (loopShift p p' y z)) (γ μ) (slash γ q), left, left,
      ← Matrix.mul_assoc (slash γ q), ← hV]
    ring
  have hmom : loopShift p p' y z μ + (loopShift p p' y z + q) μ
      = 2 * (z * p μ) + (1 - 2 * y) * (p' μ - p μ) := by
    simp only [loopShift, hq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [oneLoopAmplitude, vertexMatrix_eq c, diracBar_smul, diracBar_sub, diracBar_add,
    diracBar_smul, diracBar_smul, ← hS, ← hV, key, A, B, C, hmom]
  push_cast
  ring

end PhysicsMath.ParticlePhysics.RadiativeCorrections
