module

public import PhysicsMath.Mathematics.RegulatedTwoPole
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Contractions
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Kinematics
public import PhysicsMath.ParticlePhysics.Partons.ColourFactor

/-!
# The amplitude of `γ* → q q̄ g` and its square

A virtual photon turns into a quark, an antiquark and a gluon. The amplitude of lowest order is
the sum of the diagrams with the gluon radiated by the quark and by the antiquark,

`eQ g T^a ū(p₁) [ε̸_g (p̸₁+k̸) ε̸/(p₁+k)² - ε̸ (p̸₂+k̸) ε̸_g/(p₂+k)²] v(p₂)`.

It vanishes if the polarization of the gluon or of the photon is replaced by its momentum. Summed
over all spins, colours and polarizations, with `-η_μν` for both polarizations, and with
`xᵢ = 2Eᵢ/√s` in the rest frame of the photon, its square is

`32 (eQg)² (x₁² + x₂²)/((1-x₁)(1-x₂))`, where `32 = 8 N C_F`, `N = 3`, `C_F = 4/3`.

The same is done for a gluon with a mass `μ`, a device that regulates the infrared divergences,
and for a gluon of spin zero (unit matrix in the place of `γ^μ`), whose shape is
`x₃²/((1-x₁)(1-x₂))`.

## Physical assumptions
The free Dirac equation for the massless quarks. Inputs: the two diagrams with their propagators,
the coupling of the gluon to the colour through `T^a = λ^a/2` (`Partons/ColourFactor.lean`), the
three colours, and for comparison the coupling of a scalar gluon.

The virtual photon is treated as a particle at rest and summed over its polarizations with
`-η_μν`. By the conservation of the current the time component of the quark current vanishes in
this frame, so that the sum is over its three space components; that the average over the
directions of the electron beam gives the same ratio to the rate without gluon is an input
(rotational invariance), not proved here.

## Main definitions
- `gluonOperator`, `gluonAmplitude`, `scalarOperator`
- `threePartonSquare`, `scalarPartonSquare`, `quarkPairSquare`
- `energyFractions`

## Main results
- `diracBar_gluonOperator_gluon_ward`, `diracBar_gluonOperator_photon_ward`,
  `diracBar_scalarOperator_ward`
- `threePartonSquare_momenta`: **the square of the amplitude**
- `scalarPartonSquare_momenta`
- `quarkPairSquare_momenta`: the square without gluon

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

/-! ### The amplitudes -/

/-- The matrix between `ū(p₁)` and `v(p₂)`: the gluon of momentum `k` and polarization `εg` is
radiated by the quark (first term) or by the antiquark (second term); `ε` is the polarization of
the photon. -/
noncomputable def gluonOperator (γ : Fin 4 → Matrix n n ℂ) (ε εg p₁ p₂ k : FourVector) :
    Matrix n n ℂ :=
  (((minkowski (p₁ + k) (p₁ + k))⁻¹ : ℝ) : ℂ) • (slash γ εg * slash γ (p₁ + k) * slash γ ε)
    + ((-(minkowski (p₂ + k) (p₂ + k))⁻¹ : ℝ) : ℂ) • (slash γ ε * slash γ (p₂ + k) * slash γ εg)

/-- The amplitude of `γ* → q q̄ g` without the colour matrix; `c = eQg` is the product of the two
couplings. -/
noncomputable def gluonAmplitude (γ : Fin 4 → Matrix n n ℂ) (c : ℝ) (ε εg p₁ p₂ k : FourVector)
    (u v : n → ℂ) : ℂ :=
  c * diracBar γ u (gluonOperator γ ε εg p₁ p₂ k) v

/-- The same for a gluon of spin zero, which couples through the unit matrix. -/
noncomputable def scalarOperator (γ : Fin 4 → Matrix n n ℂ) (ε p₁ p₂ k : FourVector) :
    Matrix n n ℂ :=
  (((minkowski (p₁ + k) (p₁ + k))⁻¹ : ℝ) : ℂ) • (slash γ (p₁ + k) * slash γ ε)
    + ((-(minkowski (p₂ + k) (p₂ + k))⁻¹ : ℝ) : ℂ) • (slash γ ε * slash γ (p₂ + k))

/-! ### The Ward identities -/

variable {p₁ p₂ k : FourVector} {u v : n → ℂ}

private theorem inv_smul_sq (h : IsClifford γ) {P : FourVector} (hP : minkowski P P ≠ 0) :
    (((minkowski P P)⁻¹ : ℝ) : ℂ) • (slash γ P * slash γ P) = 1 := by
  rw [h.slash_mul_self, smul_smul, ← ofReal_mul, inv_mul_cancel₀ hP, ofReal_one, one_smul]

/-- `ū k̸ (p̸₁+k̸)/(p₁+k)² X v = ū X v`. -/
private theorem diracBar_quark_side (h : IsGammaFamily γ) (hu : slash γ p₁ *ᵥ u = 0)
    (hP : minkowski (p₁ + k) (p₁ + k) ≠ 0) (X : Matrix n n ℂ) :
    (((minkowski (p₁ + k) (p₁ + k))⁻¹ : ℝ) : ℂ)
      * diracBar γ u (slash γ k * slash γ (p₁ + k) * X) v = diracBar γ u X v := by
  have hk : slash γ k = slash γ (p₁ + k) - slash γ p₁ := by rw [slash_add, add_sub_cancel_left]
  have h0 : ∀ Y, diracBar γ u (slash γ p₁ * Y) v = 0 := fun Y => by
    rw [diracBar_slash_mul h (M := 0) (by rw [hu, ofReal_zero, zero_smul]), ofReal_zero, zero_mul]
  rw [hk, Matrix.sub_mul, Matrix.sub_mul, diracBar_sub, Matrix.mul_assoc (slash γ p₁), h0,
    sub_zero, ← diracBar_smul, ← Matrix.smul_mul, inv_smul_sq h.toIsClifford hP, Matrix.one_mul]

/-- `ū X (p̸₂+k̸) k̸ v/(p₂+k)² = ū X v`. -/
private theorem diracBar_antiquark_side (h : IsClifford γ) (hv : slash γ p₂ *ᵥ v = 0)
    (hQ : minkowski (p₂ + k) (p₂ + k) ≠ 0) (X : Matrix n n ℂ) :
    (((minkowski (p₂ + k) (p₂ + k))⁻¹ : ℝ) : ℂ)
      * diracBar γ u (X * slash γ (p₂ + k) * slash γ k) v = diracBar γ u X v := by
  have hk : slash γ k = slash γ (p₂ + k) - slash γ p₂ := by rw [slash_add, add_sub_cancel_left]
  have h0 : ∀ Y, diracBar γ u (Y * slash γ p₂) v = 0 := fun Y => by
    rw [diracBar_mul_slash (M := 0) (by rw [hv, ofReal_zero, zero_smul]), ofReal_zero, zero_mul]
  rw [hk, Matrix.mul_sub, diracBar_sub, h0, sub_zero, ← diracBar_smul, Matrix.mul_assoc,
    ← Matrix.mul_smul, inv_smul_sq h hQ, Matrix.mul_one]

/-- **Ward identity of the gluon**: the amplitude vanishes if the polarization of the gluon is
replaced by its momentum, also for a massive gluon. -/
theorem diracBar_gluonOperator_gluon_ward (h : IsGammaFamily γ) (ε : FourVector)
    (hu : slash γ p₁ *ᵥ u = 0) (hv : slash γ p₂ *ᵥ v = 0)
    (hP : minkowski (p₁ + k) (p₁ + k) ≠ 0) (hQ : minkowski (p₂ + k) (p₂ + k) ≠ 0) :
    diracBar γ u (gluonOperator γ ε k p₁ p₂ k) v = 0 := by
  rw [gluonOperator, diracBar_add, diracBar_smul, diracBar_smul,
    diracBar_quark_side h hu hP, ofReal_neg, neg_mul,
    diracBar_antiquark_side h.toIsClifford hv hQ, add_neg_cancel]

/-- **Ward identity of the photon**: the amplitude vanishes if the polarization of the photon is
replaced by its momentum `p₁ + p₂ + k`. -/
theorem diracBar_gluonOperator_photon_ward (h : IsGammaFamily γ) (εg : FourVector)
    (hu : slash γ p₁ *ᵥ u = 0) (hv : slash γ p₂ *ᵥ v = 0)
    (hP : minkowski (p₁ + k) (p₁ + k) ≠ 0) (hQ : minkowski (p₂ + k) (p₂ + k) ≠ 0) :
    diracBar γ u (gluonOperator γ (p₁ + p₂ + k) εg p₁ p₂ k) v = 0 := by
  have e1 : slash γ (p₁ + p₂ + k) = slash γ (p₁ + k) + slash γ p₂ := by
    rw [← slash_add, add_right_comm]
  have e2 : slash γ (p₁ + p₂ + k) = slash γ p₁ + slash γ (p₂ + k) := by
    rw [← slash_add, add_assoc]
  have h1 : (((minkowski (p₁ + k) (p₁ + k))⁻¹ : ℝ) : ℂ)
      * diracBar γ u (slash γ εg * slash γ (p₁ + k) * slash γ (p₁ + p₂ + k)) v
      = diracBar γ u (slash γ εg) v := by
    have h0 := diracBar_mul_slash (γ := γ) (p := p₂) (M := 0) (v := v)
      (by rw [hv, ofReal_zero, zero_smul]) u (slash γ εg * slash γ (p₁ + k))
    rw [e1, Matrix.mul_add, diracBar_add, h0, ofReal_zero, zero_mul,
      add_zero, ← diracBar_smul, Matrix.mul_assoc, ← Matrix.mul_smul,
      inv_smul_sq h.toIsClifford hP, Matrix.mul_one]
  have h2 : (((minkowski (p₂ + k) (p₂ + k))⁻¹ : ℝ) : ℂ)
      * diracBar γ u (slash γ (p₁ + p₂ + k) * slash γ (p₂ + k) * slash γ εg) v
      = diracBar γ u (slash γ εg) v := by
    have h0 := diracBar_slash_mul (p := p₁) h (M := 0) (u := u)
      (by rw [hu, ofReal_zero, zero_smul]) (slash γ (p₂ + k) * slash γ εg) v
    rw [e2, Matrix.add_mul, Matrix.add_mul, diracBar_add, Matrix.mul_assoc (slash γ p₁), h0,
      ofReal_zero, zero_mul, zero_add, ← diracBar_smul, ← Matrix.smul_mul, inv_smul_sq h.toIsClifford hQ,
      Matrix.one_mul]
  rw [gluonOperator, diracBar_add, diracBar_smul, diracBar_smul, h1, ofReal_neg, neg_mul, h2,
    add_neg_cancel]

/-- The Ward identity of the photon for the gluon of spin zero. -/
theorem diracBar_scalarOperator_ward (h : IsGammaFamily γ) (hu : slash γ p₁ *ᵥ u = 0)
    (hv : slash γ p₂ *ᵥ v = 0) (hP : minkowski (p₁ + k) (p₁ + k) ≠ 0)
    (hQ : minkowski (p₂ + k) (p₂ + k) ≠ 0) :
    diracBar γ u (scalarOperator γ (p₁ + p₂ + k) p₁ p₂ k) v = 0 := by
  have e1 : slash γ (p₁ + p₂ + k) = slash γ (p₁ + k) + slash γ p₂ := by
    rw [← slash_add, add_right_comm]
  have e2 : slash γ (p₁ + p₂ + k) = slash γ p₁ + slash γ (p₂ + k) := by
    rw [← slash_add, add_assoc]
  have h1 : (((minkowski (p₁ + k) (p₁ + k))⁻¹ : ℝ) : ℂ)
      * diracBar γ u (slash γ (p₁ + k) * slash γ (p₁ + p₂ + k)) v = diracBar γ u 1 v := by
    have h0 := diracBar_mul_slash (γ := γ) (M := 0) (v := v)
      (by rw [hv, ofReal_zero, zero_smul]) u (slash γ (p₁ + k))
    rw [e1, Matrix.mul_add, diracBar_add, h0, ofReal_zero, zero_mul, add_zero, ← diracBar_smul,
      inv_smul_sq h.toIsClifford hP]
  have h2 : (((minkowski (p₂ + k) (p₂ + k))⁻¹ : ℝ) : ℂ)
      * diracBar γ u (slash γ (p₁ + p₂ + k) * slash γ (p₂ + k)) v = diracBar γ u 1 v := by
    rw [e2, Matrix.add_mul, diracBar_add,
      diracBar_slash_mul h (M := 0) (by rw [hu, ofReal_zero, zero_smul]), ofReal_zero, zero_mul,
      zero_add, ← diracBar_smul, inv_smul_sq h.toIsClifford hQ]
  rw [scalarOperator, diracBar_add, diracBar_smul, diracBar_smul, h1, ofReal_neg, neg_mul, h2,
    add_neg_cancel]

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

/-- The square of the amplitude, summed over the colours of the gluon (`a`) and of the quarks
(`i`, `j`), over the spins and, with `-η_μν` for each, over the polarizations. -/
noncomputable def threePartonSquare (γ : Fin 4 → Matrix n n ℂ) (c : ℝ) (p₁ p₂ k : FourVector)
    (u v : Fin 2 → n → ℂ) : ℝ :=
  ∑ a, ∑ i, ∑ j, ∑ s, ∑ t, ∑ α, ∑ β, metricSign α * metricSign β
    * normSq (colourGenerator a j i
      * gluonAmplitude γ c (unitFour α) (unitFour β) p₁ p₂ k (u s) (v t))

/-- The same for the gluon of spin zero; there is one polarization sum, that of the photon. -/
noncomputable def scalarPartonSquare (γ : Fin 4 → Matrix n n ℂ) (c : ℝ) (p₁ p₂ k : FourVector)
    (u v : Fin 2 → n → ℂ) : ℝ :=
  -∑ a, ∑ i, ∑ j, ∑ s, ∑ t, ∑ α, metricSign α
    * normSq (colourGenerator a j i
      * (c * diracBar γ (u s) (scalarOperator γ (unitFour α) p₁ p₂ k) (v t)))

/-- The square of the amplitude without gluon, `eQ ū γ^μ v` with the unit matrix in colour. -/
noncomputable def quarkPairSquare (γ : Fin 4 → Matrix n n ℂ) (e : ℝ) (u v : Fin 2 → n → ℂ) : ℝ :=
  -∑ i : Fin 3, ∑ j : Fin 3, ∑ s, ∑ t, ∑ α, metricSign α
    * normSq ((if i = j then 1 else 0) * (e * diracBar γ (u s) (slash γ (unitFour α)) (v t)))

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
  have h1 : threePartonSquare γ c p₁ p₂ k u v = 4 * S := by
    have hswap : ∀ f : Fin 8 → Fin 3 → Fin 3 → Fin 2 → Fin 2 → Fin 4 → Fin 4 → ℝ,
        ∑ a, ∑ i, ∑ j, ∑ s, ∑ t, ∑ α, ∑ β, f a i j s t α β
          = ∑ α, ∑ β, ∑ a, ∑ i, ∑ j, ∑ s, ∑ t, f a i j s t α β := fun f => by
      rw [sum_comm_last fun a i j s t α => ∑ β, f a i j s t α β]
      exact Finset.sum_congr rfl fun α _ => sum_comm_last fun a i j s t β => f a i j s t α β
    rw [threePartonSquare, hswap, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [← Finset.mul_sum, gluonAmplitude]
    rw [sum_colour_mul]
    ring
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
    have e2' : ∑ α, ∑ β, ((metricSign α * metricSign β : ℝ) : ℂ)
        * (slash γ (unitFour α) * slash γ Q * slash γ (unitFour β) * slash γ p₂
          * (slash γ (unitFour β) * slash γ Q * slash γ (unitFour α)) * slash γ p₁).trace
        = ((16 * (2 * minkowski Q p₂ * minkowski Q p₁
            - minkowski Q Q * minkowski p₁ p₂) : ℝ) : ℂ) := by
      rw [← e2, Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [mul_comm (metricSign b)]
    have e3' : ∑ α, ∑ β, ((metricSign α * metricSign β : ℝ) : ℂ)
        * (slash γ (unitFour β) * slash γ P * slash γ (unitFour α) * slash γ p₂
          * (slash γ (unitFour β) * slash γ Q * slash γ (unitFour α)) * slash γ p₁).trace
        = ((-32 * minkowski P Q * minkowski p₁ p₂ : ℝ) : ℂ) := by
      rw [← e3, Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [mul_comm (metricSign b)]
    rw [← e1, ← e2', ← e3', ← e4]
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
theorem scalarPartonSquare_eq (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (c : ℝ)
    {u v : Fin 2 → n → ℂ} (hu : spinSum γ u = slash γ p₁) (hv : spinSum γ v = slash γ p₂)
    (k : FourVector) :
    scalarPartonSquare γ c p₁ p₂ k u v = 4 * c ^ 2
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
  have h1 : scalarPartonSquare γ c p₁ p₂ k u v = -(4 * S) := by
    have hswap : ∀ f : Fin 8 → Fin 3 → Fin 3 → Fin 2 → Fin 2 → Fin 4 → ℝ,
        ∑ a, ∑ i, ∑ j, ∑ s, ∑ t, ∑ α, f a i j s t α
          = ∑ α, ∑ a, ∑ i, ∑ j, ∑ s, ∑ t, f a i j s t α := sum_comm_last
    rw [scalarPartonSquare, hswap, hS, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun α _ => ?_)
    simp only [← Finset.mul_sum]
    rw [sum_colour_mul]
    ring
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

/-! ### In the rest frame of the photon -/

/-- The total energy of a massless quark of momentum `p`, an antiquark of momentum `q` and a
gluon of mass `μ` and momentum `-p - q`. -/
noncomputable def totalEnergy (μ : ℝ) (p q : Momentum) : ℝ :=
  particleEnergy 0 p + particleEnergy 0 q + particleEnergy μ (-p - q)

/-- The fractions `xᵢ = 2Eᵢ/E` of the energy `E` for the quark and the antiquark. -/
noncomputable def energyFractions (μ : ℝ) (p q : Momentum) : ℝ × ℝ :=
  (2 * ‖p‖ / totalEnergy μ p q, 2 * ‖q‖ / totalEnergy μ p q)

/-- The invariants of the momenta by the fractions of the energy. -/
private theorem invariants {μ : ℝ} {p q : Momentum} (hE : 0 < totalEnergy μ p q) :
    let k := fourMomentum μ (-p - q)
    let p₁ := fourMomentum 0 p
    let p₂ := fourMomentum 0 q
    let E := totalEnergy μ p q
    let a := 1 - (energyFractions μ p q).1
    let b := 1 - (energyFractions μ p q).2
    let β := μ ^ 2 / E ^ 2
    minkowski p₁ p₂ = E ^ 2 * (1 - a - b + β) / 2 ∧ minkowski p₁ k = E ^ 2 * (b - β) / 2 ∧
      minkowski p₂ k = E ^ 2 * (a - β) / 2 ∧ minkowski k k = E ^ 2 * β ∧
      minkowski p₁ p₁ = 0 ∧ minkowski p₂ p₂ = 0 := by
  intro k p₁ p₂ E a b β
  have hE0 : E ≠ 0 := hE.ne'
  have hk : ‖-p - q‖ = ‖p + q‖ := by rw [← norm_neg, neg_sub, sub_neg_eq_add, add_comm]
  have h3 : particleEnergy μ (-p - q) = E - ‖p‖ - ‖q‖ := by
    simp only [E, totalEnergy, particleEnergy_massless]
    ring
  have hip : ⟪p, q⟫ = ((E - ‖p‖ - ‖q‖) ^ 2 - μ ^ 2 - ‖p‖ ^ 2 - ‖q‖ ^ 2) / 2 := by
    rw [← h3, particleEnergy_sq, hk, norm_add_sq_real]
    ring
  have h1 : ⟪p, -p - q⟫ = -‖p‖ ^ 2 - ⟪p, q⟫ := by
    rw [inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq]
  have h2 : ⟪q, -p - q⟫ = -‖q‖ ^ 2 - ⟪p, q⟫ := by
    rw [inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq, real_inner_comm q p]
    ring
  have ha : a = 1 - 2 * ‖p‖ / E := rfl
  have hb : b = 1 - 2 * ‖q‖ / E := rfl
  have hβ : β = μ ^ 2 / E ^ 2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [minkowski_massless, hip, ha, hb, hβ]
    field_simp
    ring
  · rw [minkowski_fourMomentum, particleEnergy_massless, h3, h1, hip, hb, hβ]
    field_simp
    ring
  · rw [minkowski_fourMomentum, particleEnergy_massless, h3, h2, hip, ha, hβ]
    field_simp
    ring
  · rw [minkowski_fourMomentum_self, hβ]
    field_simp
  all_goals rw [minkowski_fourMomentum_self, zero_pow two_ne_zero]

variable {μ : ℝ} {p q : Momentum}

/-- **The square of the amplitude** in the rest frame of the photon, for a gluon of mass `μ`:
`32 c² [((x₁+β)² + (x₂+β)²)/((1-x₁)(1-x₂)) - β (1/(1-x₁)² + 1/(1-x₂)²)]`, `β = μ²/E²`. -/
theorem threePartonSquare_momenta (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (c : ℝ)
    {u v : Fin 2 → n → ℂ} (hu : spinSum γ u = slash γ (fourMomentum 0 p))
    (hv : spinSum γ v = slash γ (fourMomentum 0 q)) (hE : 0 < totalEnergy μ p q)
    (h1 : (energyFractions μ p q).1 ≠ 1) (h2 : (energyFractions μ p q).2 ≠ 1) :
    threePartonSquare γ c (fourMomentum 0 p) (fourMomentum 0 q) (fourMomentum μ (-p - q)) u v
      = 32 * c ^ 2 * regulatedPoles (μ ^ 2 / totalEnergy μ p q ^ 2) (energyFractions μ p q) := by
  obtain ⟨d12, d1k, d2k, dkk, d11, d22⟩ := invariants (μ := μ) hE
  rw [threePartonSquare_eq h hcard c hu hv]
  have ha : 1 - (energyFractions μ p q).1 ≠ 0 := sub_ne_zero.2 h1.symm
  have hb : 1 - (energyFractions μ p q).2 ≠ 0 := sub_ne_zero.2 h2.symm
  have hE0 := hE.ne'
  simp only [map_add, LinearMap.add_apply, minkowski_comm (fourMomentum μ (-p - q)),
    minkowski_comm (fourMomentum 0 q) (fourMomentum 0 p), d12, d1k, d2k, dkk, d11, d22,
    regulatedPoles]
  set x₁ := (energyFractions μ p q).1
  set x₂ := (energyFractions μ p q).2
  set E := totalEnergy μ p q
  have e1 : 0 + E ^ 2 * (1 - x₂ - μ ^ 2 / E ^ 2) / 2
      + (E ^ 2 * (1 - x₂ - μ ^ 2 / E ^ 2) / 2 + E ^ 2 * (μ ^ 2 / E ^ 2))
      = E ^ 2 * (1 - x₂) := by ring
  have e2 : 0 + E ^ 2 * (1 - x₁ - μ ^ 2 / E ^ 2) / 2
      + (E ^ 2 * (1 - x₁ - μ ^ 2 / E ^ 2) / 2 + E ^ 2 * (μ ^ 2 / E ^ 2))
      = E ^ 2 * (1 - x₁) := by ring
  rw [e1, e2]
  field_simp
  ring

/-- **The square for the gluon of spin zero**: `16 c² x₃²/((1-x₁)(1-x₂))`. -/
theorem scalarPartonSquare_momenta (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (c : ℝ)
    {u v : Fin 2 → n → ℂ} (hu : spinSum γ u = slash γ (fourMomentum 0 p))
    (hv : spinSum γ v = slash γ (fourMomentum 0 q)) (hE : 0 < totalEnergy 0 p q)
    (h1 : (energyFractions 0 p q).1 ≠ 1) (h2 : (energyFractions 0 p q).2 ≠ 1) :
    scalarPartonSquare γ c (fourMomentum 0 p) (fourMomentum 0 q) (fourMomentum 0 (-p - q)) u v
      = 16 * c ^ 2 * scalarPoles (energyFractions 0 p q) := by
  obtain ⟨d12, d1k, d2k, dkk, d11, d22⟩ := invariants (μ := 0) hE
  rw [scalarPartonSquare_eq h hcard c hu hv]
  have ha : 1 - (energyFractions 0 p q).1 ≠ 0 := sub_ne_zero.2 h1.symm
  have hb : 1 - (energyFractions 0 p q).2 ≠ 0 := sub_ne_zero.2 h2.symm
  have hE0 := hE.ne'
  simp only [map_add, LinearMap.add_apply, minkowski_comm (fourMomentum 0 (-p - q)),
    minkowski_comm (fourMomentum 0 q) (fourMomentum 0 p), d12, d1k, d2k, dkk, d11, d22,
    scalarPoles]
  set x₁ := (energyFractions 0 p q).1
  set x₂ := (energyFractions 0 p q).2
  set E := totalEnergy 0 p q
  simp only [zero_pow two_ne_zero, zero_div, mul_zero, sub_zero, add_zero, zero_add]
  field_simp
  ring

/-- **The square without gluon** for a quark and an antiquark with opposite momenta:
`48 (eQ)² |p|²`. -/
theorem quarkPairSquare_momenta (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (e : ℝ)
    {u v : Fin 2 → n → ℂ} (hu : spinSum γ u = slash γ (fourMomentum 0 p))
    (hv : spinSum γ v = slash γ (fourMomentum 0 (-p))) :
    quarkPairSquare γ e u v = 48 * e ^ 2 * ‖p‖ ^ 2 := by
  rw [quarkPairSquare_eq h hcard e hu hv, minkowski_massless, norm_neg, inner_neg_right,
    real_inner_self_eq_norm_sq]
  ring

end PhysicsMath.ParticlePhysics.Jets
