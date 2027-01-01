module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Contractions
public import PhysicsMath.ParticlePhysics.Partons.ColourFactor

/-!
# The amplitude of `γ* → q q̄ g`

A virtual photon turns into a quark, an antiquark and a gluon. The amplitude of lowest order is
the sum of the diagrams with the gluon radiated by the quark and by the antiquark,

`eQ g T^a ū(p₁) [ε̸_g (p̸₁+k̸) ε̸/(p₁+k)² - ε̸ (p̸₂+k̸) ε̸_g/(p₂+k)²] v(p₂)`.

It vanishes if the polarization of the gluon or of the photon is replaced by its momentum. For
comparison the same is done for a gluon of spin zero (unit matrix in the place of `γ^μ`).

## Physical assumptions
The free Dirac equation for the massless quarks. Inputs: the two diagrams with their propagators,
the coupling of the gluon to the colour through `T^a = λ^a/2` (`Partons/ColourFactor.lean`), the
three colours, and the coupling of a scalar gluon.

## Main definitions
- `gluonOperator`, `gluonAmplitude`, `scalarOperator`
- `threePartonSquare`, `scalarPartonSquare`, `quarkPairSquare`

## Main results
- `diracBar_gluonOperator_gluon_ward`, `diracBar_gluonOperator_photon_ward`,
  `diracBar_scalarOperator_ward`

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

/-! ### The squared amplitudes -/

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

end PhysicsMath.ParticlePhysics.Jets
