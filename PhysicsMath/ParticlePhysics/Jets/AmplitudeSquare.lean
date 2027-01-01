module

public import PhysicsMath.ParticlePhysics.Jets.Amplitude

/-!
# The square of the amplitude of `γ* → q q̄ g`

The sums over the spins, the colours and the polarizations, with `-η_μν` for both polarizations,
by traces of gamma matrices, as functions of the momenta of the partons.

## Physical assumptions
Those of `Amplitude.lean`.

## Main results
- `threePartonSquare_eq`, `scalarGluonSquare_eq`: the squares with the gluon
- `quarkPairSquare_eq`: the square without gluon

## References
- J. Ellis, M. K. Gaillard, G. G. Ross, *Search for gluons in e⁺e⁻ annihilation*,
  Nucl. Phys. B **111**, 253 (1976)
- R. K. Ellis, W. J. Stirling, B. R. Webber, *QCD and Collider Physics* (1996)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Jets

open Matrix Complex Real PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.Partons
open scoped ComplexConjugate RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

variable {p₁ p₂ : FourVector}

/-! ### Traces -/

private theorem sum_contract_direct (h : IsClifford γ) (hcard : Fintype.card n = 4)
    (P a b : FourVector) :
    ∑ α, ∑ β, ((metricSign α * metricSign β : ℝ) : ℂ)
      * (slash γ (unitFour β) * slash γ P * slash γ (unitFour α) * slash γ b
        * (slash γ (unitFour α) * slash γ P * slash γ (unitFour β)) * slash γ a).trace
      = ((16 * (2 * minkowski P b * minkowski P a - minkowski P P * minkowski a b) : ℝ) : ℂ) := by
  have h1 : ∑ α, ∑ β, ((metricSign α * metricSign β : ℝ) : ℂ)
      * (slash γ (unitFour β) * slash γ P * slash γ (unitFour α) * slash γ b
        * (slash γ (unitFour α) * slash γ P * slash γ (unitFour β)) * slash γ a).trace
      = (gammaContract γ (slash γ P * gammaContract γ (slash γ b) * slash γ P)
          * slash γ a).trace := by
    rw [Finset.sum_comm]
    simp only [gammaContract, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum, trace_sum, trace_smul, smul_eq_mul, Matrix.mul_assoc]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
    push_cast
    ring
  rw [h1, gammaContract_slash h, Matrix.mul_smul, Matrix.smul_mul, gammaContract_smul,
    gammaContract_three_slash h, smul_smul, Matrix.smul_mul, trace_smul,
    trace_four_slash h hcard, smul_eq_mul, minkowski_comm b P, minkowski_comm b a]
  push_cast
  ring

private theorem sum_contract_cross (h : IsClifford γ) (hcard : Fintype.card n = 4)
    (P Q a b : FourVector) :
    ∑ μ, ∑ ν, ((metricSign μ * metricSign ν : ℝ) : ℂ)
      * (slash γ (unitFour μ) * slash γ P * slash γ (unitFour ν) * slash γ b
        * (slash γ (unitFour μ) * slash γ Q * slash γ (unitFour ν)) * slash γ a).trace
      = ((-32 * minkowski P Q * minkowski a b : ℝ) : ℂ) := by
  have h1 : ∑ μ, ∑ ν, ((metricSign μ * metricSign ν : ℝ) : ℂ)
      * (slash γ (unitFour μ) * slash γ P * slash γ (unitFour ν) * slash γ b
        * (slash γ (unitFour μ) * slash γ Q * slash γ (unitFour ν)) * slash γ a).trace
      = ∑ ν, (metricSign ν : ℂ)
        * (gammaContract γ (slash γ P * slash γ (unitFour ν) * slash γ b)
          * slash γ Q * slash γ (unitFour ν) * slash γ a).trace := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [gammaContract, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul,
      Matrix.mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    push_cast
    ring
  have h2 : ∑ ν, (metricSign ν : ℂ)
      * (gammaContract γ (slash γ P * slash γ (unitFour ν) * slash γ b)
        * slash γ Q * slash γ (unitFour ν) * slash γ a).trace
      = (-2 : ℂ) * (slash γ b * gammaContract γ (slash γ P * slash γ Q) * slash γ a).trace := by
    conv_lhs => simp only [gammaContract_three_slash h]
    conv_rhs => rw [gammaContract]
    simp only [Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.mul_assoc]
    refine Finset.sum_congr rfl fun ν _ => ?_
    ring
  rw [h1, h2, gammaContract_two_slash h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    trace_smul, trace_slash_mul_slash h hcard, smul_eq_mul, minkowski_comm b a]
  push_cast
  ring

private theorem sum_contract_scalar (h : IsClifford γ) (hcard : Fintype.card n = 4)
    (P a b : FourVector) :
    ∑ α, (metricSign α : ℂ) * (slash γ P * slash γ (unitFour α) * slash γ b
        * (slash γ (unitFour α) * slash γ P) * slash γ a).trace
      = ((-8 * (2 * minkowski P b * minkowski P a - minkowski P P * minkowski a b) : ℝ) : ℂ) := by
  have h1 : ∑ α, (metricSign α : ℂ) * (slash γ P * slash γ (unitFour α) * slash γ b
        * (slash γ (unitFour α) * slash γ P) * slash γ a).trace
      = (slash γ P * gammaContract γ (slash γ b) * slash γ P * slash γ a).trace := by
    simp only [gammaContract, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      trace_sum, trace_smul, smul_eq_mul, Matrix.mul_assoc]
  rw [h1, gammaContract_slash h, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
    trace_four_slash h hcard, smul_eq_mul, minkowski_comm b P, minkowski_comm b a]
  push_cast
  ring

private theorem sum_contract_scalar_cross (h : IsClifford γ) (hcard : Fintype.card n = 4)
    (P Q a b : FourVector) :
    ∑ α, (metricSign α : ℂ) * (slash γ P * slash γ (unitFour α) * slash γ b
        * (slash γ Q * slash γ (unitFour α)) * slash γ a).trace
      = ((16 * minkowski b Q * minkowski P a : ℝ) : ℂ) := by
  have h1 : ∑ α, (metricSign α : ℂ) * (slash γ P * slash γ (unitFour α) * slash γ b
        * (slash γ Q * slash γ (unitFour α)) * slash γ a).trace
      = (slash γ P * gammaContract γ (slash γ b * slash γ Q) * slash γ a).trace := by
    simp only [gammaContract, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      trace_sum, trace_smul, smul_eq_mul, Matrix.mul_assoc]
  rw [h1, gammaContract_two_slash h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, trace_smul,
    trace_slash_mul_slash h hcard, smul_eq_mul]
  push_cast
  ring

private theorem sum_contract_scalar_cross' (h : IsClifford γ) (hcard : Fintype.card n = 4)
    (P Q a b : FourVector) :
    ∑ α, (metricSign α : ℂ) * (slash γ (unitFour α) * slash γ Q * slash γ b
        * (slash γ (unitFour α) * slash γ P) * slash γ a).trace
      = ((16 * minkowski Q b * minkowski P a : ℝ) : ℂ) := by
  have h1 : ∑ α, (metricSign α : ℂ) * (slash γ (unitFour α) * slash γ Q * slash γ b
        * (slash γ (unitFour α) * slash γ P) * slash γ a).trace
      = (gammaContract γ (slash γ Q * slash γ b) * slash γ P * slash γ a).trace := by
    simp only [gammaContract, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul,
      smul_eq_mul, Matrix.mul_assoc]
  rw [h1, gammaContract_two_slash h, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, trace_smul,
    trace_slash_mul_slash h hcard, smul_eq_mul]
  push_cast
  ring

/-! ### The squares -/

/-- `∑_{a,i,j} |T^a_{ji}|² = N C_F = 4`. -/
private theorem sum_normSq_colour :
    ∑ a, ∑ i, ∑ j, normSq (colourGenerator a j i) = 4 := by
  have h := colourSum_eq_colourFactor
  rw [colourFactor] at h
  linarith

private theorem sum_comm_last {A B C D E F : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] [Fintype E] [Fintype F] (f : A → B → C → D → E → F → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ x, f a b c d e x
      = ∑ x, ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e x := by
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]

omit [Fintype n] [DecidableEq n] in
private theorem sum_colour_mul (F : Fin 2 → Fin 2 → ℂ) :
    ∑ a, ∑ i, ∑ j, ∑ s, ∑ t, normSq (colourGenerator a j i * F s t)
      = 4 * ∑ s, ∑ t, normSq (F s t) := by
  simp only [normSq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_normSq_colour]

/-- The spin sum of the square of `c ū O v`, for massless quarks. -/
private theorem sum_spins_normSq (h : IsGammaFamily γ) {u v : Fin 2 → n → ℂ}
    (hu : spinSum γ u = slash γ p₁) (hv : spinSum γ v = slash γ p₂) (c : ℝ) (O : Matrix n n ℂ) :
    ∑ s, ∑ t, ((normSq (c * diracBar γ (u s) O (v t)) : ℝ) : ℂ)
      = ((c ^ 2 : ℝ) : ℂ) * (O * slash γ p₂ * diracAdjoint γ O * slash γ p₁).trace := by
  have h1 : ∀ s t, ((normSq (c * diracBar γ (u s) O (v t)) : ℝ) : ℂ)
      = ((c ^ 2 : ℝ) : ℂ) * (diracBar γ (u s) O (v t) * conj (diracBar γ (u s) O (v t))) := by
    intro s t
    rw [← mul_conj, map_mul, conj_ofReal]
    push_cast
    ring
  simp only [h1, ← Finset.mul_sum]
  rw [sum_diracBar_mul_star h, hu, hv]

omit [DecidableEq n] in
private theorem trace_swap_pairs (A B C D : Matrix n n ℂ) :
    (A * B * C * D).trace = (C * D * A * B).trace := by
  rw [Matrix.mul_assoc (A * B), trace_mul_comm, ← Matrix.mul_assoc]

omit [DecidableEq n] in
/-- The trace of the square of a sum of two real multiples. -/
private theorem trace_square (a b : ℝ) (X Y X' Y' U V : Matrix n n ℂ) :
    (((a : ℂ) • X + (b : ℂ) • Y) * U * ((a : ℂ) • X' + (b : ℂ) • Y') * V).trace
      = ((a ^ 2 : ℝ) : ℂ) * (X * U * X' * V).trace + ((b ^ 2 : ℝ) : ℂ) * (Y * U * Y' * V).trace
        + ((a * b : ℝ) : ℂ) * ((X * U * Y' * V).trace + (Y * U * X' * V).trace) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
    trace_add, trace_smul, smul_eq_mul]
  push_cast
  ring

omit [DecidableEq n] in
/-- The sum over the colours as a factor `4` in front of the sum over spins and polarizations. -/
private theorem threePartonSquare_eq_sum (c : ℝ) (p₁ p₂ k : FourVector)
    (u v : Fin 2 → n → ℂ) :
    threePartonSquare γ c p₁ p₂ k u v = 4 * ∑ α, ∑ β, metricSign α * metricSign β * ∑ s, ∑ t,
      normSq (c * diracBar γ (u s) (gluonOperator γ (unitFour α) (unitFour β) p₁ p₂ k) (v t)) := by
  have hswap : ∀ f : Fin 8 → Fin 3 → Fin 3 → Fin 2 → Fin 2 → Fin 4 → Fin 4 → ℝ,
      ∑ a, ∑ i, ∑ j, ∑ s, ∑ t, ∑ α, ∑ β, f a i j s t α β
        = ∑ α, ∑ β, ∑ a, ∑ i, ∑ j, ∑ s, ∑ t, f a i j s t α β := fun f => by
    rw [sum_comm_last fun a i j s t α => ∑ β, f a i j s t α β]
    exact Finset.sum_congr rfl fun α _ => sum_comm_last fun a i j s t β => f a i j s t α β
  rw [threePartonSquare, hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [← Finset.mul_sum, gluonAmplitude]
  rw [sum_colour_mul]
  ring

omit [DecidableEq n] in
private theorem scalarGluonSquare_eq_sum (c : ℝ) (p₁ p₂ k : FourVector)
    (u v : Fin 2 → n → ℂ) :
    scalarGluonSquare γ c p₁ p₂ k u v = -(4 * ∑ α, metricSign α * ∑ s, ∑ t,
      normSq (c * diracBar γ (u s) (scalarOperator γ (unitFour α) p₁ p₂ k) (v t))) := by
  have hswap : ∀ f : Fin 8 → Fin 3 → Fin 3 → Fin 2 → Fin 2 → Fin 4 → ℝ,
      ∑ a, ∑ i, ∑ j, ∑ s, ∑ t, ∑ α, f a i j s t α
        = ∑ α, ∑ a, ∑ i, ∑ j, ∑ s, ∑ t, f a i j s t α := sum_comm_last
  rw [scalarGluonSquare, hswap, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun α _ => ?_)
  simp only [← Finset.mul_sum]
  rw [sum_colour_mul]
  ring

/-- The two polarization sums may be named in either order. -/
private theorem sum_polarizations_swap (f : Fin 4 → Fin 4 → ℂ) :
    ∑ α, ∑ β, ((metricSign α * metricSign β : ℝ) : ℂ) * f α β
      = ∑ α, ∑ β, ((metricSign α * metricSign β : ℝ) : ℂ) * f β α := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [mul_comm (metricSign b)]

/-- **The square of the amplitude as a function of the momenta**, for massless quarks and a gluon
of any mass. -/
theorem threePartonSquare_eq (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (c : ℝ)
    {u v : Fin 2 → n → ℂ} (hu : spinSum γ u = slash γ p₁) (hv : spinSum γ v = slash γ p₂)
    (k : FourVector) :
    threePartonSquare γ c p₁ p₂ k u v = 4 * c ^ 2
      * (16 * (2 * minkowski (p₁ + k) p₂ * minkowski (p₁ + k) p₁
            - minkowski (p₁ + k) (p₁ + k) * minkowski p₁ p₂)
          * ((minkowski (p₁ + k) (p₁ + k))⁻¹) ^ 2
        + 16 * (2 * minkowski (p₂ + k) p₁ * minkowski (p₂ + k) p₂
            - minkowski (p₂ + k) (p₂ + k) * minkowski p₁ p₂)
          * ((minkowski (p₂ + k) (p₂ + k))⁻¹) ^ 2
        + 64 * minkowski (p₁ + k) (p₂ + k) * minkowski p₁ p₂
          * (minkowski (p₁ + k) (p₁ + k))⁻¹ * (minkowski (p₂ + k) (p₂ + k))⁻¹) := by
  set P := p₁ + k with hP
  set Q := p₂ + k with hQ
  set A : ℝ := (minkowski P P)⁻¹ with hA
  set B : ℝ := -(minkowski Q Q)⁻¹ with hB
  set S : ℝ := ∑ α, ∑ β, metricSign α * metricSign β * ∑ s, ∑ t,
    normSq (c * diracBar γ (u s) (gluonOperator γ (unitFour α) (unitFour β) p₁ p₂ k) (v t))
    with hS
  have h1 : threePartonSquare γ c p₁ p₂ k u v = 4 * S := threePartonSquare_eq_sum c p₁ p₂ k u v
  have hadj : ∀ a q b : FourVector,
      diracAdjoint γ (slash γ a * slash γ q * slash γ b)
        = slash γ b * slash γ q * slash γ a := fun a q b => by
    rw [diracAdjoint_mul h.toIsClifford, diracAdjoint_mul h.toIsClifford, diracAdjoint_slash h,
      diracAdjoint_slash h, diracAdjoint_slash h, Matrix.mul_assoc]
  have h2 : (S : ℂ) = ((c ^ 2 : ℝ) : ℂ)
      * (((A ^ 2 : ℝ) : ℂ) * ((16 * (2 * minkowski P p₂ * minkowski P p₁
            - minkowski P P * minkowski p₁ p₂) : ℝ) : ℂ)
        + ((B ^ 2 : ℝ) : ℂ) * ((16 * (2 * minkowski Q p₂ * minkowski Q p₁
            - minkowski Q Q * minkowski p₁ p₂) : ℝ) : ℂ)
        + ((A * B : ℝ) : ℂ) * (((-32 * minkowski P Q * minkowski p₁ p₂ : ℝ) : ℂ)
          + ((-32 * minkowski Q P * minkowski p₁ p₂ : ℝ) : ℂ))) := by
    have e1 := sum_contract_direct h.toIsClifford hcard P p₁ p₂
    have e2 := sum_contract_direct h.toIsClifford hcard Q p₁ p₂
    have e3 := sum_contract_cross h.toIsClifford hcard P Q p₁ p₂
    have e4 := sum_contract_cross h.toIsClifford hcard Q P p₁ p₂
    rw [sum_polarizations_swap] at e2 e3
    rw [← e1, ← e2, ← e3, ← e4]
    simp only [hS, ofReal_sum, ofReal_mul (_ * _), sum_spins_normSq h hu hv]
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [gluonOperator, ← hP, ← hQ, ← hA, ← hB, diracAdjoint_add, diracAdjoint_smul,
      diracAdjoint_smul, hadj, hadj, trace_square]
    ring
  have h3 : S = c ^ 2 * (A ^ 2 * (16 * (2 * minkowski P p₂ * minkowski P p₁
        - minkowski P P * minkowski p₁ p₂))
      + B ^ 2 * (16 * (2 * minkowski Q p₂ * minkowski Q p₁ - minkowski Q Q * minkowski p₁ p₂))
      + A * B * (-32 * minkowski P Q * minkowski p₁ p₂
        + -32 * minkowski Q P * minkowski p₁ p₂)) := by
    exact_mod_cast h2
  rw [h1, h3, minkowski_comm Q P, hB, hA]
  ring

/-- The square for the gluon of spin zero as a function of the momenta, for a massless gluon. -/
theorem scalarGluonSquare_eq (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (c : ℝ)
    {u v : Fin 2 → n → ℂ} (hu : spinSum γ u = slash γ p₁) (hv : spinSum γ v = slash γ p₂)
    (k : FourVector) :
    scalarGluonSquare γ c p₁ p₂ k u v = 4 * c ^ 2
      * (8 * (2 * minkowski (p₁ + k) p₂ * minkowski (p₁ + k) p₁
            - minkowski (p₁ + k) (p₁ + k) * minkowski p₁ p₂)
          * ((minkowski (p₁ + k) (p₁ + k))⁻¹) ^ 2
        + 8 * (2 * minkowski (p₂ + k) p₁ * minkowski (p₂ + k) p₂
            - minkowski (p₂ + k) (p₂ + k) * minkowski p₁ p₂)
          * ((minkowski (p₂ + k) (p₂ + k))⁻¹) ^ 2
        + 16 * (minkowski p₂ (p₂ + k) * minkowski (p₁ + k) p₁
            + minkowski (p₂ + k) p₂ * minkowski (p₁ + k) p₁)
          * (minkowski (p₁ + k) (p₁ + k))⁻¹ * (minkowski (p₂ + k) (p₂ + k))⁻¹) := by
  set P := p₁ + k with hP
  set Q := p₂ + k with hQ
  set A : ℝ := (minkowski P P)⁻¹ with hA
  set B : ℝ := -(minkowski Q Q)⁻¹ with hB
  set S : ℝ := ∑ α, metricSign α * ∑ s, ∑ t,
    normSq (c * diracBar γ (u s) (scalarOperator γ (unitFour α) p₁ p₂ k) (v t)) with hS
  have h1 : scalarGluonSquare γ c p₁ p₂ k u v = -(4 * S) :=
    scalarGluonSquare_eq_sum c p₁ p₂ k u v
  have hadj : ∀ a b : FourVector,
      diracAdjoint γ (slash γ a * slash γ b) = slash γ b * slash γ a := fun a b => by
    rw [diracAdjoint_mul h.toIsClifford, diracAdjoint_slash h, diracAdjoint_slash h]
  have h2 : (S : ℂ) = ((c ^ 2 : ℝ) : ℂ)
      * (((A ^ 2 : ℝ) : ℂ) * ((-8 * (2 * minkowski P p₂ * minkowski P p₁
            - minkowski P P * minkowski p₁ p₂) : ℝ) : ℂ)
        + ((B ^ 2 : ℝ) : ℂ) * ((-8 * (2 * minkowski Q p₁ * minkowski Q p₂
            - minkowski Q Q * minkowski p₂ p₁) : ℝ) : ℂ)
        + ((A * B : ℝ) : ℂ) * (((16 * minkowski p₂ Q * minkowski P p₁ : ℝ) : ℂ)
          + ((16 * minkowski Q p₂ * minkowski P p₁ : ℝ) : ℂ))) := by
    have e1 := sum_contract_scalar h.toIsClifford hcard P p₁ p₂
    -- the second diagram is the first one read backwards
    have e2 : ∑ α, (metricSign α : ℂ) * (slash γ (unitFour α) * slash γ Q * slash γ p₂
          * (slash γ Q * slash γ (unitFour α)) * slash γ p₁).trace
        = ((-8 * (2 * minkowski Q p₁ * minkowski Q p₂
            - minkowski Q Q * minkowski p₂ p₁) : ℝ) : ℂ) := by
      rw [← sum_contract_scalar h.toIsClifford hcard Q p₂ p₁]
      exact Finset.sum_congr rfl fun α _ => by rw [trace_swap_pairs]
    have e3 := sum_contract_scalar_cross h.toIsClifford hcard P Q p₁ p₂
    have e4 := sum_contract_scalar_cross' h.toIsClifford hcard P Q p₁ p₂
    rw [← e1, ← e2, ← e3, ← e4]
    simp only [hS, ofReal_sum, ofReal_mul (metricSign _), sum_spins_normSq h hu hv]
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [scalarOperator, ← hP, ← hQ, ← hA, ← hB, diracAdjoint_add, diracAdjoint_smul,
      diracAdjoint_smul, hadj, hadj, trace_square]
    ring
  have h3 : S = c ^ 2 * (A ^ 2 * (-8 * (2 * minkowski P p₂ * minkowski P p₁
        - minkowski P P * minkowski p₁ p₂))
      + B ^ 2 * (-8 * (2 * minkowski Q p₁ * minkowski Q p₂ - minkowski Q Q * minkowski p₂ p₁))
      + A * B * (16 * minkowski p₂ Q * minkowski P p₁ + 16 * minkowski Q p₂ * minkowski P p₁)) := by
    exact_mod_cast h2
  rw [h1, h3, minkowski_comm p₂ p₁, hB, hA]
  ring

/-- The square without gluon: `24 (eQ)² p₁·p₂`, with three colours. -/
theorem quarkPairSquare_eq (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (e : ℝ)
    {u v : Fin 2 → n → ℂ} (hu : spinSum γ u = slash γ p₁) (hv : spinSum γ v = slash γ p₂) :
    quarkPairSquare γ e u v = 24 * e ^ 2 * minkowski p₁ p₂ := by
  set S : ℝ := ∑ α, metricSign α * ∑ s, ∑ t,
    normSq (e * diracBar γ (u s) (slash γ (unitFour α)) (v t)) with hS
  have h1 : quarkPairSquare γ e u v = -(3 * S) := by
    have hsw : ∀ f : Fin 2 → Fin 2 → Fin 4 → ℝ,
        ∑ s, ∑ t, ∑ α, f s t α = ∑ α, ∑ s, ∑ t, f s t α := fun f => by
      simp only [Finset.sum_comm (t := (Finset.univ : Finset (Fin 4)))]
    have h0 : ∀ i j : Fin 3, ∑ s, ∑ t, ∑ α, metricSign α
        * normSq ((if i = j then 1 else 0) * (e * diracBar γ (u s) (slash γ (unitFour α)) (v t)))
        = if i = j then S else 0 := by
      intro i j
      split_ifs
      · simp only [one_mul, hsw, hS, Finset.mul_sum]
      · simp
    simp only [quarkPairSquare, h0, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have h2 : (S : ℂ) = ((e ^ 2 : ℝ) : ℂ) * ((-8 * minkowski p₁ p₂ : ℝ) : ℂ) := by
    have e1 : ∑ α, (metricSign α : ℂ) * (slash γ (unitFour α) * slash γ p₂
        * slash γ (unitFour α) * slash γ p₁).trace = ((-8 * minkowski p₁ p₂ : ℝ) : ℂ) := by
      have e0 : ∑ α, (metricSign α : ℂ) * (slash γ (unitFour α) * slash γ p₂
          * slash γ (unitFour α) * slash γ p₁).trace
          = (gammaContract γ (slash γ p₂) * slash γ p₁).trace := by
        simp only [gammaContract, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul,
          smul_eq_mul]
      rw [e0, gammaContract_slash h.toIsClifford, Matrix.smul_mul, trace_smul,
        trace_slash_mul_slash h.toIsClifford hcard, smul_eq_mul, minkowski_comm]
      push_cast
      ring
    rw [← e1]
    rw [hS, ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ofReal_mul (metricSign α)]
    simp only [ofReal_sum, sum_spins_normSq h hu hv, diracAdjoint_slash h]
    ring
  have h3 : S = e ^ 2 * (-8 * minkowski p₁ p₂) := by exact_mod_cast h2
  rw [h1, h3]
  ring

end PhysicsMath.ParticlePhysics.Jets
