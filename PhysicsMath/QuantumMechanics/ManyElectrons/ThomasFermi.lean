module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhysicsMath.CondensedMatter.InteractingElectrons.ExchangeEnergy

/-!
# The atom of Thomas and Fermi: the functional, scaling and the virial relations

The atom is described by the electron density `ρ ≥ 0` alone, with the energy

`ℰ(ρ) = c ∫ρ^{5/3} - Z ∫ρ/|x| + ½ ∬ρ(x)ρ(y)/|x - y|`

in atomic units. The kinetic term is the kinetic energy of an electron gas of the local density,
with `c = (3/10)(3π²)^{2/3}`. Replacing `ρ` by `Z² ρ(Z^{1/3}x)` multiplies `ℰ` for the nucleus of
charge `1` by `Z^{7/3}` to give `ℰ` for the charge `Z`: **the energy of atoms grows as `Z^{7/3}`
and their size shrinks as `Z^{-1/3}`**. At a minimum over all charges, the neutral atom, the
kinetic energy, the attraction and the repulsion are as `3 : 7 : 1`, and the energy is minus the
kinetic energy.

## Physical assumptions
- **The approximation of Thomas and Fermi**: the energy of the atom is `ℰ(ρ)`. The kinetic term is
  that of a homogeneous gas used locally, the repulsion is the electrostatic energy of the density,
  without exchange and correlation. This is not the exact functional of Levy and Lieb
  (`DensityFunctionals.lean`). The ground state is the minimum of `ℰ`.
- The nucleus is a fixed point charge.

## Main definitions
- `thomasFermiCoefficient`, `thomasFermiEnergy c Z ρ`, `IsAdmissibleDensity ρ`
- `IsThomasFermiMinimizer c Z ρ`: the minimum over all admissible densities

## Main results
- `thomasFermiCoefficient_eq_gas`: the coefficient is that of the free electron gas
- `thomasFermiEnergy_scale`, `integral_scaleCharge`, `IsThomasFermiMinimizer.scale`
- `virial`, `IsThomasFermiMinimizer.virial`

## Not covered
Existence of a minimizer, molecules (Teller's theorem), corrections of Weizsäcker and Dirac.

## References
- L. H. Thomas, *The calculation of atomic fields*, Proc. Camb. Philos. Soc. 23, 542 (1927)
- E. Fermi, *Eine statistische Methode zur Bestimmung einiger Eigenschaften des Atoms und ihre
  Anwendung auf die Theorie des periodischen Systems der Elemente*, Z. Phys. 48, 73 (1928)
- E. H. Lieb, B. Simon, *The Thomas-Fermi theory of atoms, molecules and solids*,
  Adv. Math. 23, 22 (1977)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyElectrons

open MeasureTheory Module PhysicsMath.CondensedMatter.InteractingElectrons
open scoped Real Topology

/-- Space. -/
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- The **coefficient** `(3/10)(3π²)^{2/3}` of the kinetic energy of Thomas and Fermi. -/
noncomputable def thomasFermiCoefficient : ℝ := 3 / 10 * (3 * π ^ 2) ^ (2 / 3 : ℝ)

theorem thomasFermiCoefficient_pos : 0 < thomasFermiCoefficient := by
  unfold thomasFermiCoefficient
  positivity

/-- **The coefficient is that of the electron gas** with both spin states: its kinetic energy per
volume is `c n^{5/3}` with the density `n`, in atomic units. -/
theorem thomasFermiCoefficient_eq_gas {kF : ℝ} (hkF : 0 < kF) :
    2 * kineticDensity 1 1 kF
      = thomasFermiCoefficient * (2 * spinDensity kF) ^ (5 / 3 : ℝ) := by
  have π0 := Real.pi_pos
  have n : 2 * spinDensity kF = kF ^ 3 / (3 * π ^ 2) := by
    rw [spinDensity_eq hkF.le]
    ring
  have a : (3 * π ^ 2 : ℝ) ^ (2 / 3 : ℝ) / (3 * π ^ 2) ^ (5 / 3 : ℝ) = (3 * π ^ 2)⁻¹ := by
    rw [← Real.rpow_sub (by positivity), ← Real.rpow_neg_one]
    norm_num
  have b : (kF ^ 3) ^ (5 / 3 : ℝ) = kF ^ 5 := by
    rw [← Real.rpow_natCast_mul hkF.le, show ((3 : ℕ) : ℝ) * (5 / 3) = (5 : ℕ) by norm_num,
      Real.rpow_natCast]
  have e : thomasFermiCoefficient * (2 * spinDensity kF) ^ (5 / 3 : ℝ)
      = 3 / 10 * (3 * π ^ 2)⁻¹ * kF ^ 5 := by
    rw [n, thomasFermiCoefficient, Real.div_rpow (by positivity) (by positivity), b, ← a]
    ring
  rw [e, kineticDensity_eq (ħ := 1) (m := 1) hkF.le]
  field_simp
  ring

/-! ### The functional -/

/-- `∫ρ^{5/3}`. -/
noncomputable def kineticIntegral (ρ : E₃ → ℝ) : ℝ := ∫ x, ρ x ^ (5 / 3 : ℝ)

/-- `∫ρ/|x|`, the attraction by a unit charge. -/
noncomputable def attractionIntegral (ρ : E₃ → ℝ) : ℝ := ∫ x, ρ x / ‖x‖

/-- `½ ∬ρ(x)ρ(y)/|x - y|`, the electrostatic energy of the density. -/
noncomputable def repulsionIntegral (ρ : E₃ → ℝ) : ℝ :=
  (∫ p : E₃ × E₃, ρ p.1 * ρ p.2 / ‖p.1 - p.2‖) / 2

/-- The **energy of Thomas and Fermi** `c ∫ρ^{5/3} - Z ∫ρ/|x| + ½ ∬ρρ/|x - y|`. -/
noncomputable def thomasFermiEnergy (c Z : ℝ) (ρ : E₃ → ℝ) : ℝ :=
  c * kineticIntegral ρ - Z * attractionIntegral ρ + repulsionIntegral ρ

/-- A density for which the three terms of the energy and the number of electrons are defined. -/
structure IsAdmissibleDensity (ρ : E₃ → ℝ) : Prop where
  /-- The density is not negative. -/
  nonneg : ∀ x, 0 ≤ ρ x
  /-- The number of electrons is finite. -/
  integrable : Integrable ρ
  /-- The kinetic energy is finite. -/
  integrable_rpow : Integrable fun x => ρ x ^ (5 / 3 : ℝ)
  /-- The attraction is finite. -/
  integrable_div : Integrable fun x => ρ x / ‖x‖
  /-- The repulsion is finite. -/
  integrable_pair : Integrable fun p : E₃ × E₃ => ρ p.1 * ρ p.2 / ‖p.1 - p.2‖

/-- The **minimum over all densities**, of every number of electrons: the neutral atom (that the
number of electrons is `Z` is not proven here). -/
structure IsThomasFermiMinimizer (c Z : ℝ) (ρ : E₃ → ℝ) : Prop
    extends IsAdmissibleDensity ρ where
  /-- No admissible density has a lower energy. -/
  le : ∀ σ, IsAdmissibleDensity σ → thomasFermiEnergy c Z ρ ≤ thomasFermiEnergy c Z σ

/-! ### Dilations -/

/-- The density `a ρ(l x)`. -/
def dilate (a l : ℝ) (ρ : E₃ → ℝ) (x : E₃) : ℝ := a * ρ (l • x)

private theorem integral_comp_smul_space (f : E₃ → ℝ) {l : ℝ} (hl : 0 < l) :
    ∫ x, f (l • x) = (l ^ 3)⁻¹ * ∫ x, f x := by
  rw [Measure.integral_comp_smul_of_nonneg volume f l (hR := hl.le), finrank_euclideanSpace_fin,
    smul_eq_mul]

private theorem integral_comp_smul_pair (f : E₃ × E₃ → ℝ) {l : ℝ} (hl : 0 < l) :
    ∫ p, f (l • p) = (l ^ 6)⁻¹ * ∫ p, f p := by
  have : (volume : Measure (E₃ × E₃)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  rw [Measure.integral_comp_smul_of_nonneg volume f l (hR := hl.le), finrank_prod,
    finrank_euclideanSpace_fin, smul_eq_mul]

private theorem integrable_comp_smul_pair {f : E₃ × E₃ → ℝ} (hf : Integrable f) {l : ℝ}
    (hl : l ≠ 0) : Integrable fun p => f (l • p) := by
  have : (volume : Measure (E₃ × E₃)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact hf.comp_smul hl

private theorem dilate_div_eq {a l : ℝ} (hl : 0 < l) (ρ : E₃ → ℝ) (x : E₃) :
    dilate a l ρ x / ‖x‖ = a * l * (ρ (l • x) / ‖l • x‖) := by
  rw [dilate, norm_smul, Real.norm_of_nonneg hl.le]
  have := hl.ne'
  field_simp

private theorem dilate_pair_eq {a l : ℝ} (hl : 0 < l) (ρ : E₃ → ℝ) (p : E₃ × E₃) :
    dilate a l ρ p.1 * dilate a l ρ p.2 / ‖p.1 - p.2‖
      = a ^ 2 * l * (ρ (l • p).1 * ρ (l • p).2 / ‖(l • p).1 - (l • p).2‖) := by
  rw [dilate, dilate, Prod.smul_fst, Prod.smul_snd, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hl.le]
  have := hl.ne'
  field_simp

private theorem dilate_rpow_eq {a l : ℝ} (ha : 0 ≤ a) {ρ : E₃ → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (x : E₃) :
    dilate a l ρ x ^ (5 / 3 : ℝ) = a ^ (5 / 3 : ℝ) * ρ (l • x) ^ (5 / 3 : ℝ) := by
  rw [dilate, Real.mul_rpow ha (hρ _)]

theorem IsAdmissibleDensity.dilate {ρ : E₃ → ℝ} (h : IsAdmissibleDensity ρ) {a l : ℝ}
    (ha : 0 ≤ a) (hl : 0 < l) : IsAdmissibleDensity (dilate a l ρ) where
  nonneg _ := mul_nonneg ha (h.nonneg _)
  integrable := (h.integrable.comp_smul hl.ne').const_mul a
  integrable_rpow := by
    simp only [dilate_rpow_eq ha h.nonneg]
    exact (h.integrable_rpow.comp_smul hl.ne').const_mul _
  integrable_div := by
    simp only [dilate_div_eq hl]
    exact (h.integrable_div.comp_smul hl.ne').const_mul _
  integrable_pair := by
    simp only [dilate_pair_eq hl]
    exact (integrable_comp_smul_pair h.integrable_pair hl.ne').const_mul _

theorem integral_dilate (a : ℝ) {l : ℝ} (hl : 0 < l) (ρ : E₃ → ℝ) :
    ∫ x, dilate a l ρ x = a / l ^ 3 * ∫ x, ρ x := by
  simp only [dilate]
  rw [integral_const_mul, integral_comp_smul_space ρ hl]
  ring

theorem kineticIntegral_dilate {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l) {ρ : E₃ → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) :
    kineticIntegral (dilate a l ρ) = a ^ (5 / 3 : ℝ) / l ^ 3 * kineticIntegral ρ := by
  simp only [kineticIntegral, dilate_rpow_eq ha hρ]
  rw [integral_const_mul, integral_comp_smul_space (fun x => ρ x ^ (5 / 3 : ℝ)) hl]
  ring

theorem attractionIntegral_dilate (a : ℝ) {l : ℝ} (hl : 0 < l) (ρ : E₃ → ℝ) :
    attractionIntegral (dilate a l ρ) = a / l ^ 2 * attractionIntegral ρ := by
  simp only [attractionIntegral, dilate_div_eq hl]
  rw [integral_const_mul, integral_comp_smul_space (fun x => ρ x / ‖x‖) hl]
  have := hl.ne'
  field_simp

theorem repulsionIntegral_dilate (a : ℝ) {l : ℝ} (hl : 0 < l) (ρ : E₃ → ℝ) :
    repulsionIntegral (dilate a l ρ) = a ^ 2 / l ^ 5 * repulsionIntegral ρ := by
  simp only [repulsionIntegral, dilate_pair_eq hl]
  rw [integral_const_mul,
    integral_comp_smul_pair (fun p => ρ p.1 * ρ p.2 / ‖p.1 - p.2‖) hl]
  have := hl.ne'
  field_simp

/-! ### Scaling with the charge of the nucleus -/

/-- The density `Z² ρ(Z^{1/3} x)`. -/
noncomputable def scaleCharge (Z : ℝ) (ρ : E₃ → ℝ) : E₃ → ℝ := dilate (Z ^ 2) (Z ^ (1 / 3 : ℝ)) ρ

private theorem rpow_third_pow {Z : ℝ} (hZ : 0 < Z) (n : ℕ) :
    (Z ^ (1 / 3 : ℝ)) ^ n = Z ^ ((n : ℝ) / 3) := by
  rw [← Real.rpow_mul_natCast hZ.le]
  ring_nf

/-- The number of electrons is multiplied by `Z`. -/
theorem integral_scaleCharge {Z : ℝ} (hZ : 0 < Z) (ρ : E₃ → ℝ) :
    ∫ x, scaleCharge Z ρ x = Z * ∫ x, ρ x := by
  rw [scaleCharge, integral_dilate _ (Real.rpow_pos_of_pos hZ _), rpow_third_pow hZ,
    show ((3 : ℕ) : ℝ) / 3 = 1 by norm_num, Real.rpow_one]
  have := hZ.ne'
  field_simp

/-- **The energy of atoms grows as `Z^{7/3}`**: `ℰ_Z(ρ_Z) = Z^{7/3} ℰ_1(ρ)`. -/
theorem thomasFermiEnergy_scale (c : ℝ) {Z : ℝ} (hZ : 0 < Z) {ρ : E₃ → ℝ} (hρ : ∀ x, 0 ≤ ρ x) :
    thomasFermiEnergy c Z (scaleCharge Z ρ) = Z ^ (7 / 3 : ℝ) * thomasFermiEnergy c 1 ρ := by
  have l0 : 0 < Z ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hZ _
  have k : (Z ^ 2) ^ (5 / 3 : ℝ) / (Z ^ (1 / 3 : ℝ)) ^ 3 = Z ^ (7 / 3 : ℝ) := by
    rw [rpow_third_pow hZ, ← Real.rpow_natCast_mul hZ.le, ← Real.rpow_sub hZ]
    norm_num
  have a : Z * (Z ^ 2 / (Z ^ (1 / 3 : ℝ)) ^ 2) = Z ^ (7 / 3 : ℝ) := by
    rw [rpow_third_pow hZ, ← Real.rpow_natCast Z 2, ← Real.rpow_sub hZ]
    nth_rewrite 1 [← Real.rpow_one Z]
    rw [← Real.rpow_add hZ]
    norm_num
  have r : (Z ^ 2) ^ 2 / (Z ^ (1 / 3 : ℝ)) ^ 5 = Z ^ (7 / 3 : ℝ) := by
    rw [rpow_third_pow hZ, ← pow_mul, ← Real.rpow_natCast Z (2 * 2), ← Real.rpow_sub hZ]
    norm_num
  rw [thomasFermiEnergy, thomasFermiEnergy, scaleCharge,
    kineticIntegral_dilate (sq_nonneg Z) l0 hρ, attractionIntegral_dilate _ l0,
    repulsionIntegral_dilate _ l0, k, r, ← a]
  ring

/-- **The size of atoms shrinks as `Z^{-1/3}`**: the neutral atom of charge `Z` is the rescaled
atom of charge `1`. -/
theorem IsThomasFermiMinimizer.scale {c Z : ℝ} (hZ : 0 < Z) {ρ : E₃ → ℝ}
    (h : IsThomasFermiMinimizer c 1 ρ) : IsThomasFermiMinimizer c Z (scaleCharge Z ρ) := by
  have l0 : 0 < Z ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hZ _
  refine ⟨h.toIsAdmissibleDensity.dilate (sq_nonneg Z) l0, fun σ hσ => ?_⟩
  set τ := ManyElectrons.dilate (Z ^ 2)⁻¹ (Z ^ (1 / 3 : ℝ))⁻¹ σ with hτ
  have ad : IsAdmissibleDensity τ := hσ.dilate (inv_nonneg.2 (sq_nonneg Z)) (inv_pos.2 l0)
  have back : scaleCharge Z τ = σ := by
    funext x
    simp only [scaleCharge, ManyElectrons.dilate, hτ, inv_smul_smul₀ l0.ne']
    have := hZ.ne'
    field_simp
  have e := thomasFermiEnergy_scale c hZ ad.nonneg
  rw [back] at e
  rw [e, thomasFermiEnergy_scale c hZ h.nonneg]
  exact mul_le_mul_of_nonneg_left (h.le τ ad) (Real.rpow_nonneg hZ.le _)

/-! ### The virial relations -/

private theorem energy_dilate_length (c Z : ℝ) {ρ : E₃ → ℝ} (hρ : ∀ x, 0 ≤ ρ x) {l : ℝ}
    (hl : 0 < l) :
    thomasFermiEnergy c Z (dilate (l ^ 3) l ρ) = c * kineticIntegral ρ * l ^ 2
      + (repulsionIntegral ρ - Z * attractionIntegral ρ) * l := by
  have k : (l ^ 3) ^ (5 / 3 : ℝ) = l ^ 5 := by
    rw [← Real.rpow_natCast_mul hl.le, show ((3 : ℕ) : ℝ) * (5 / 3) = (5 : ℕ) by norm_num,
      Real.rpow_natCast]
  rw [thomasFermiEnergy, kineticIntegral_dilate (pow_nonneg hl.le 3) hl hρ,
    attractionIntegral_dilate _ hl, repulsionIntegral_dilate _ hl, k]
  have := hl.ne'
  field_simp
  ring

private theorem energy_dilate_height (c Z : ℝ) {ρ : E₃ → ℝ} (hρ : ∀ x, 0 ≤ ρ x) {a : ℝ}
    (ha : 0 ≤ a) :
    thomasFermiEnergy c Z (dilate a 1 ρ) = c * kineticIntegral ρ * a ^ (5 / 3 : ℝ)
      - Z * attractionIntegral ρ * a + repulsionIntegral ρ * a ^ 2 := by
  rw [thomasFermiEnergy, kineticIntegral_dilate ha one_pos hρ,
    attractionIntegral_dilate _ one_pos, repulsionIntegral_dilate _ one_pos]
  simp only [one_pow, div_one]
  ring

private theorem hasDerivAt_length (K B : ℝ) :
    HasDerivAt (fun l : ℝ => K * l ^ 2 + B * l) (2 * K + B) 1 := by
  refine (((hasDerivAt_pow 2 (1 : ℝ)).const_mul K).add
    ((hasDerivAt_id (1 : ℝ)).const_mul B)).congr_deriv ?_
  push_cast
  ring

private theorem hasDerivAt_height (K A R : ℝ) :
    HasDerivAt (fun a : ℝ => K * a ^ (5 / 3 : ℝ) - A * a + R * a ^ 2)
      (5 / 3 * K - A + 2 * R) 1 := by
  refine ((((Real.hasDerivAt_rpow_const (p := 5 / 3) (Or.inl one_ne_zero)).const_mul K).sub
    ((hasDerivAt_id (1 : ℝ)).const_mul A)).add
      ((hasDerivAt_pow 2 (1 : ℝ)).const_mul R)).congr_deriv ?_
  rw [Real.one_rpow]
  push_cast
  ring

/-- **The virial relations**: if the energy is stationary under `ρ ↦ l³ρ(lx)` and under
`ρ ↦ aρ`, then kinetic energy, attraction and repulsion are as `3 : 7 : 1`, and the energy is
minus the kinetic energy. -/
theorem virial {c Z : ℝ} {ρ : E₃ → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (hl : HasDerivAt (fun l => thomasFermiEnergy c Z (dilate (l ^ 3) l ρ)) 0 1)
    (ha : HasDerivAt (fun a => thomasFermiEnergy c Z (dilate a 1 ρ)) 0 1) :
    3 * (Z * attractionIntegral ρ) = 7 * (c * kineticIntegral ρ)
      ∧ 3 * repulsionIntegral ρ = c * kineticIntegral ρ
      ∧ thomasFermiEnergy c Z ρ = -(c * kineticIntegral ρ) := by
  have e1 : (fun l => thomasFermiEnergy c Z (dilate (l ^ 3) l ρ)) =ᶠ[𝓝 1]
      fun l => c * kineticIntegral ρ * l ^ 2
        + (repulsionIntegral ρ - Z * attractionIntegral ρ) * l := by
    filter_upwards [eventually_gt_nhds one_pos] with l l0
    exact energy_dilate_length c Z hρ l0
  have e2 : (fun a => thomasFermiEnergy c Z (dilate a 1 ρ)) =ᶠ[𝓝 1]
      fun a => c * kineticIntegral ρ * a ^ (5 / 3 : ℝ)
        - Z * attractionIntegral ρ * a + repulsionIntegral ρ * a ^ 2 := by
    filter_upwards [eventually_gt_nhds one_pos] with a a0
    exact energy_dilate_height c Z hρ a0.le
  have d1 := (hl.congr_of_eventuallyEq e1.symm).unique (hasDerivAt_length _ _)
  have d2 := (ha.congr_of_eventuallyEq e2.symm).unique (hasDerivAt_height _ _ _)
  refine ⟨by linarith, by linarith, ?_⟩
  rw [thomasFermiEnergy]
  linarith

/-- **The virial relations of the neutral atom.** -/
theorem IsThomasFermiMinimizer.virial {c Z : ℝ} {ρ : E₃ → ℝ} (h : IsThomasFermiMinimizer c Z ρ) :
    3 * (Z * attractionIntegral ρ) = 7 * (c * kineticIntegral ρ)
      ∧ 3 * repulsionIntegral ρ = c * kineticIntegral ρ
      ∧ thomasFermiEnergy c Z ρ = -(c * kineticIntegral ρ) := by
  have id : ManyElectrons.dilate (1 ^ 3) 1 ρ = ρ := by
    funext x
    simp [ManyElectrons.dilate]
  have id' : ManyElectrons.dilate 1 1 ρ = ρ := by
    funext x
    simp [ManyElectrons.dilate]
  have m1 : IsLocalMin (fun l => thomasFermiEnergy c Z (ManyElectrons.dilate (l ^ 3) l ρ)) 1 := by
    filter_upwards [eventually_gt_nhds one_pos] with l l0
    rw [id]
    exact h.le _ (h.toIsAdmissibleDensity.dilate (pow_nonneg l0.le 3) l0)
  have m2 : IsLocalMin (fun a => thomasFermiEnergy c Z (ManyElectrons.dilate a 1 ρ)) 1 := by
    filter_upwards [eventually_gt_nhds one_pos] with a a0
    rw [id']
    exact h.le _ (h.toIsAdmissibleDensity.dilate a0.le one_pos)
  have d1 : HasDerivAt
      (fun l => thomasFermiEnergy c Z (ManyElectrons.dilate (l ^ 3) l ρ))
      (2 * (c * kineticIntegral ρ) + (repulsionIntegral ρ - Z * attractionIntegral ρ)) 1 := by
    refine (hasDerivAt_length _ _).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds one_pos] with l l0
    exact energy_dilate_length c Z h.nonneg l0
  have d2 : HasDerivAt (fun a => thomasFermiEnergy c Z (ManyElectrons.dilate a 1 ρ))
      (5 / 3 * (c * kineticIntegral ρ) - Z * attractionIntegral ρ
        + 2 * repulsionIntegral ρ) 1 := by
    refine (hasDerivAt_height _ _ _).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds one_pos] with a a0
    exact energy_dilate_height c Z h.nonneg a0.le
  refine ManyElectrons.virial h.nonneg ?_ ?_
  · rwa [m1.hasDerivAt_eq_zero d1] at d1
  · rwa [m2.hasDerivAt_eq_zero d2] at d2

end PhysicsMath.QuantumMechanics.ManyElectrons
