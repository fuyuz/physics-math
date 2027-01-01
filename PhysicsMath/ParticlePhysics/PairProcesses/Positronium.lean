module

public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.Mathematics.YukawaFourier
public import PhysicsMath.ParticlePhysics.DiracEquation.Representations
public import PhysicsMath.ParticlePhysics.PairProcesses.AnnihilationCrossSection
public import PhysicsMath.QuantumMechanics.Hydrogen.ExcitedStates

/-!
# Positronium: its levels, and the annihilation of the singlet into two photons

An electron and a positron bound by their attraction move like the electron of a hydrogen atom
with half the mass, so the levels are `-mα²/4n²` (`6.80 eV` for the lowest). The pair annihilates
where the two particles meet. At rest the amplitude for two photons with the momenta
`(m, ±m n)` and transverse polarizations `ε₁`, `ε₂` is

`-i (e²/m) ((ε₁ × ε₂)·n) v̄ γ⁵ u`,

and `v̄ γ⁵ u` vanishes for the three states of the triplet (total spin one) and not for the singlet.
So only the singlet (parapositronium) decays into two photons, and these have perpendicular
polarizations. (That no particle of spin one decays into two photons follows from the symmetries
alone: `LightByLight/LandauYang.lean`.) Its rate is `4 |ψ(0)|² lim (2β σ) = mα⁵/2`: a life of
`1.24·10⁻¹⁰ s`.

## Physical assumptions
The free Dirac equation; the amplitude `annihilationAmplitude`, an input. For the levels and for
`|ψ(0)|²`, the nonrelativistic Schrödinger equation with the Coulomb attraction (an input,
without the annihilation channel and without spin forces). For the rate, the approximation that
the bound pair annihilates like a pair of free particles at rest with the density `|ψ(0)|²`: the
rate is `4 |ψ(0)|²` times the limit of the cross section times the relative speed `2β`, where the
factor `4` undoes the average over the four spin states, of which only one annihilates.

## Main definitions
- `spatialFour`, `restElectron`, `restPositron`, `annihilationOfState`, `spinTotal`
- `positroniumAtom`, `positroniumDensityAtOrigin`

## Main results
- `annihilationAmplitude_atRest`: **the amplitude at rest is proportional to `v̄ γ⁵ u`**
- `spinSquare_eq`: `S² χ = χ + χᵀ`, so the triplet states are the symmetric `χ`
- `annihilationOfState_eq_zero_iff`: **the triplet does not annihilate into two photons**
- `energyLevel_positroniumAtom`, `positronium_binding_energy`
- `integral_exp_sq_positronium`: the normalization of the ground state
- `tendsto_positronium_rate`: **`Γ = mα⁵/2`**, `positronium_lifetime`

## References
- J. A. Wheeler, *Polyelectrons*, Ann. N. Y. Acad. Sci. **48**, 219 (1946)
- C. N. Yang, *Selection Rules for the Dematerialization of a Particle into Two Photons*,
  Phys. Rev. **77**, 242 (1950)
- M. Deutsch, *Evidence for the Formation of Positronium in Gases*, Phys. Rev. **82**, 455 (1951)
- E. Tiesinga, P. J. Mohr, D. B. Newell, B. N. Taylor, *CODATA recommended values of the
  fundamental physical constants: 2018*, Rev. Mod. Phys. **93**, 025010 (2021): the numbers
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.PairProcesses

open Matrix Complex MeasureTheory Set Filter Real PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions PhysicsMath.QuantumMechanics.Hydrogen
open scoped Topology

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-! ### The amplitude at rest -/

/-- The four-vector `(0, e)` of a polarization in space. -/
def spatialFour (e : Fin 3 → ℝ) : FourVector := Fin.cons 0 e

/-- `∑ᵢ xᵢ γⁱ`. -/
private def spaceSlash (γ : Fin 4 → Matrix n n ℂ) (x : Fin 3 → ℝ) : Matrix n n ℂ :=
  ∑ i : Fin 3, (x i : ℂ) • γ i.succ

omit [Fintype n] [DecidableEq n] in
private theorem slash_cons (t : ℝ) (x : Fin 3 → ℝ) :
    slash γ (Fin.cons t x) = (t : ℂ) • γ 0 - spaceSlash γ x := by
  have h : ∀ i : Fin 3, metricSign i.succ = -1 := fun i => by
    fin_cases i <;> simp [metricSign]
  have h0 : metricSign 0 = 1 := by simp [metricSign]
  rw [slash, Fin.sum_univ_succ, spaceSlash, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [Fin.cons_zero, Fin.cons_succ, h, h0, one_mul, neg_one_mul, ofReal_neg, neg_smul]

private theorem gamma_zero_mul_spaceSlash (h : IsClifford γ) (x : Fin 3 → ℝ) :
    γ 0 * spaceSlash γ x = -(spaceSlash γ x * γ 0) := by
  rw [spaceSlash, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, h.mul_eq_neg (Fin.succ_ne_zero i).symm, smul_neg]

private theorem spaceSlash_mul_add (h : IsClifford γ) (x y : Fin 3 → ℝ) :
    spaceSlash γ x * spaceSlash γ y + spaceSlash γ y * spaceSlash γ x
      = ((-2 * (x ⬝ᵥ y) : ℝ) : ℂ) • 1 := by
  have h1 := h.slash_mul_slash_add (spatialFour x) (spatialFour y)
  rw [spatialFour, spatialFour, slash_cons, slash_cons] at h1
  simp only [ofReal_zero, zero_smul, zero_sub, neg_mul_neg] at h1
  rw [h1, minkowski_apply]
  simp only [Fin.cons_zero, Fin.cons_succ, dotProduct, Fin.sum_univ_three,
    show (1 : Fin 4) = Fin.succ 0 from rfl, show (2 : Fin 4) = Fin.succ 1 from rfl,
    show (3 : Fin 4) = Fin.succ 2 from rfl]
  push_cast
  congr 1
  ring

/-- `x̸ y̸ z̸` for three vectors in space: the scalar products and the determinant times
`γ¹γ²γ³`. -/
private theorem spaceSlash_three (h : IsClifford γ) (x y z : Fin 3 → ℝ) :
    spaceSlash γ x * spaceSlash γ y * spaceSlash γ z
      = -((x ⬝ᵥ y : ℝ) : ℂ) • spaceSlash γ z - ((y ⬝ᵥ z : ℝ) : ℂ) • spaceSlash γ x
        + ((x ⬝ᵥ z : ℝ) : ℂ) • spaceSlash γ y
        + ((crossProduct x y ⬝ᵥ z : ℝ) : ℂ) • (γ 1 * γ 2 * γ 3) := by
  have sq : ∀ i : Fin 4, i ≠ 0 → ∀ X, γ i * (γ i * X) = -X := by
    intro i hi X
    rw [← Matrix.mul_assoc, h.mul_self]
    have : metricSign i = -1 := by
      fin_cases i
      · exact absurd rfl hi
      all_goals simp [metricSign]
    rw [this]
    simp
  have sq' : ∀ i : Fin 4, i ≠ 0 → γ i * γ i = -1 := fun i hi => by
    simpa using sq i hi 1
  have sw : ∀ i j : Fin 4, i ≠ j → ∀ X, γ i * (γ j * X) = -(γ j * (γ i * X)) := by
    intro i j hij X
    rw [← Matrix.mul_assoc, h.mul_eq_neg hij, Matrix.neg_mul, Matrix.mul_assoc]
  have e : ∀ w : Fin 3 → ℝ, spaceSlash γ w
      = (w 0 : ℂ) • γ 1 + (w 1 : ℂ) • γ 2 + (w 2 : ℂ) • γ 3 := fun w => by
    rw [spaceSlash, Fin.sum_univ_three]
    rfl
  have s21 := h.mul_eq_neg (μ := 2) (ν := 1) (by decide)
  have s31 := h.mul_eq_neg (μ := 3) (ν := 1) (by decide)
  have s32 := h.mul_eq_neg (μ := 3) (ν := 2) (by decide)
  simp only [e, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_assoc, smul_add]
  simp only [sq 1 (by decide), sq 2 (by decide), sq' 1 (by decide),
    sq' 2 (by decide), sq' 3 (by decide), sw 2 1 (by decide), sw 3 1 (by decide),
    sw 3 2 (by decide), s21, s31, s32, Matrix.mul_neg, Matrix.mul_one, neg_neg]
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  module

/-- `γ¹γ²γ³ = -i γ⁰ γ⁵`. -/
private theorem gamma_one_two_three (h : IsClifford γ) :
    γ 1 * γ 2 * γ 3 = (-I) • (γ 0 * gamma5 γ) := by
  rw [gamma5, Matrix.mul_smul, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
  simp only [← Matrix.mul_assoc]
  rw [h.gamma_zero_mul_self, Matrix.one_mul]

/-- **The matrices of the two diagrams** for transverse polarizations add up to a multiple of `γ⁰`
and one of `γ¹γ²γ³`. -/
private theorem spaceSlash_two_diagrams (hc : IsClifford γ) (m : ℝ) {N e₁ e₂ : Fin 3 → ℝ}
    (h₁ : e₁ ⬝ᵥ N = 0) (h₂ : e₂ ⬝ᵥ N = 0) :
    spaceSlash γ e₂ * ((m : ℂ) • spaceSlash γ N - (m : ℂ) • γ 0) * spaceSlash γ e₁
      + spaceSlash γ e₁ * (((-m : ℝ) : ℂ) • spaceSlash γ N - (m : ℂ) • γ 0) * spaceSlash γ e₂
        = ((-2 * m * (e₁ ⬝ᵥ e₂) : ℝ) : ℂ) • γ 0
          + ((2 * m * (crossProduct e₂ N ⬝ᵥ e₁) : ℝ) : ℂ) • (γ 1 * γ 2 * γ 3) := by
  have h3 : ∀ x y : Fin 3 → ℝ, spaceSlash γ x * γ 0 * spaceSlash γ y
      = -(γ 0 * (spaceSlash γ x * spaceSlash γ y)) := fun x y => by
    rw [eq_neg_iff_add_eq_zero, ← Matrix.mul_assoc (γ 0), gamma_zero_mul_spaceSlash hc,
      Matrix.neg_mul, add_neg_cancel]
  have h4 := spaceSlash_mul_add hc e₁ e₂
  have hdet : crossProduct e₁ N ⬝ᵥ e₂ = -(crossProduct e₂ N ⬝ᵥ e₁) := by
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hN₁ : N ⬝ᵥ e₁ = 0 := by rw [dotProduct_comm, h₁]
  have hN₂ : N ⬝ᵥ e₂ = 0 := by rw [dotProduct_comm, h₂]
  have h5 : γ 0 * (spaceSlash γ e₂ * spaceSlash γ e₁)
      + γ 0 * (spaceSlash γ e₁ * spaceSlash γ e₂) = ((-2 * (e₁ ⬝ᵥ e₂) : ℝ) : ℂ) • γ 0 := by
    rw [← Matrix.mul_add, add_comm, h4, Matrix.mul_smul, Matrix.mul_one]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, h3,
    spaceSlash_three hc e₂ N e₁, spaceSlash_three hc e₁ N e₂, h₁, h₂, hN₁, hN₂, hdet,
    dotProduct_comm e₂ e₁]
  rw [eq_neg_of_add_eq_zero_left (show γ 0 * (spaceSlash γ e₂ * spaceSlash γ e₁)
      + (γ 0 * (spaceSlash γ e₁ * spaceSlash γ e₂)
        - ((-2 * (e₁ ⬝ᵥ e₂) : ℝ) : ℂ) • γ 0) = 0 by rw [← add_sub_assoc, h5, sub_self])]
  push_cast
  module

/-- For an electron and a positron at rest, `v̄γ⁰u = 0` and `v̄γ¹γ²γ³u = i v̄γ⁵u`. -/
private theorem diracBar_atRest (h : IsGammaFamily γ) {u v : n → ℂ} (hu0 : γ 0 *ᵥ u = u)
    (hv0 : γ 0 *ᵥ v = -v) :
    diracBar γ v (γ 0) u = 0 ∧
      diracBar γ v (γ 1 * γ 2 * γ 3) u = I * diracBar γ v (gamma5 γ) u := by
  have hc := h.toIsClifford
  have h00 := hc.gamma_zero_mul_self
  -- `v̄ X = -v† X` for the positron at rest
  have hbar : star v ᵥ* γ 0 = -star v := by
    have h1 := congrArg star hv0
    rwa [star_mulVec, h.conjTranspose_gamma_zero, star_neg] at h1
  have hb : ∀ X : Matrix n n ℂ, diracBar γ v X u = -(star v ⬝ᵥ X *ᵥ u) := fun X => by
    rw [diracBar, ← mulVec_mulVec, dotProduct_mulVec, hbar, neg_dotProduct]
  constructor
  · have h1 : diracBar γ v (γ 0) u = star v ⬝ᵥ u := by
      rw [diracBar, h00, one_mulVec]
    have h2 := hb (γ 0)
    rw [h1, hu0] at h2
    rw [h1]
    exact self_eq_neg.1 h2
  · have h1 : diracBar γ v (γ 0 * gamma5 γ) u = -diracBar γ v (gamma5 γ) u := by
      rw [diracBar, ← Matrix.mul_assoc, h00, Matrix.one_mul, hb, neg_neg]
    rw [gamma_one_two_three hc, diracBar_smul, h1, neg_mul_neg]

/-- **The amplitude of the annihilation at rest**: for photons with the momenta `(m, ±m N)`,
`|N| = 1`, and polarizations `e₁`, `e₂` perpendicular to `N` it is
`-i (e²/m) ((e₁ × e₂)·N) v̄ γ⁵ u`. -/
theorem annihilationAmplitude_atRest (h : IsGammaFamily γ) (e : ℝ) {m : ℝ} (hm : m ≠ 0)
    {N e₁ e₂ : Fin 3 → ℝ} (h₁ : e₁ ⬝ᵥ N = 0) (h₂ : e₂ ⬝ᵥ N = 0) {u v : n → ℂ}
    (hu : slash γ (Fin.cons m 0) *ᵥ u = (m : ℂ) • u)
    (hv : slash γ (Fin.cons m 0) *ᵥ v = -(m : ℂ) • v) :
    annihilationAmplitude γ e m (Fin.cons m 0) (Fin.cons m (m • N)) (Fin.cons m (-(m • N)))
        (spatialFour e₁) (spatialFour e₂) v u
      = -I * ((e ^ 2 / m * (crossProduct e₁ e₂ ⬝ᵥ N) : ℝ) : ℂ) * diracBar γ v (gamma5 γ) u := by
  have hc := h.toIsClifford
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
  have hrest : slash γ (Fin.cons m 0) = (m : ℂ) • γ 0 := by
    rw [slash_cons]
    simp [spaceSlash]
  have hu0 : γ 0 *ᵥ u = u := by
    rw [hrest, smul_mulVec] at hu
    exact smul_right_injective _ hm' hu
  have hv0 : γ 0 *ᵥ v = -v := by
    rw [hrest, smul_mulVec, neg_smul, ← smul_neg] at hv
    exact smul_right_injective _ hm' hv
  obtain ⟨hγ0, hG⟩ := diracBar_atRest h hu0 hv0
  -- the first diagram, with `(a̸ + m) e̸ u = 0`
  have hdiag : ∀ (x y : Fin 3 → ℝ) (s : ℝ), slash γ (Fin.cons m 0 - Fin.cons m (s • N)) = 
      (m : ℂ) • γ 0 - (m : ℂ) • γ 0 + (s : ℂ) • spaceSlash γ N →
      diracBar γ v (slash γ (spatialFour x) * (slash γ (Fin.cons m 0 - Fin.cons m (s • N))
          + (m : ℂ) • 1) * slash γ (spatialFour y)) u
        = diracBar γ v (spaceSlash γ x
          * ((s : ℂ) • spaceSlash γ N - (m : ℂ) • γ 0) * spaceSlash γ y) u := by
    intro x y s hs
    have h1 : ((m : ℂ) • γ 0 + (m : ℂ) • 1) *ᵥ (spaceSlash γ y *ᵥ u) = 0 := by
      have h2 : γ 0 *ᵥ (spaceSlash γ y *ᵥ u) = -(spaceSlash γ y *ᵥ u) := by
        rw [mulVec_mulVec, gamma_zero_mul_spaceSlash hc, neg_mulVec, ← mulVec_mulVec, hu0]
      rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, h2, smul_neg, neg_add_cancel]
    have hk : slash γ (Fin.cons m 0 - Fin.cons m (s • N)) + (m : ℂ) • 1
        = ((m : ℂ) • γ 0 + (m : ℂ) • 1) + ((s : ℂ) • spaceSlash γ N - (m : ℂ) • γ 0) := by
      rw [hs]
      module
    have hsx : ∀ w, slash γ (spatialFour w) = -spaceSlash γ w := fun w => by
      rw [spatialFour, slash_cons, ofReal_zero, zero_smul, zero_sub]
    have h3 : (spaceSlash γ x * ((m : ℂ) • γ 0 + (m : ℂ) • 1) * spaceSlash γ y) *ᵥ u = 0 := by
      rw [← mulVec_mulVec u, ← mulVec_mulVec _ (spaceSlash γ x), h1, mulVec_zero]
    rw [hk, hsx, hsx, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_add,
      Matrix.add_mul, diracBar_add, add_eq_right, diracBar, ← mulVec_mulVec u, h3, mulVec_zero,
      dotProduct_zero]
  have hsl : ∀ s : ℝ, slash γ (Fin.cons m 0 - Fin.cons m (s • N))
      = (m : ℂ) • γ 0 - (m : ℂ) • γ 0 + (s : ℂ) • spaceSlash γ N := by
    intro s
    have h1 : (Fin.cons m 0 - Fin.cons m (s • N) : FourVector) = Fin.cons 0 (-(s • N)) := by
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ j => simp
    have h2 : spaceSlash γ (-(s • N)) = -((s : ℂ) • spaceSlash γ N) := by
      simp only [spaceSlash, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ofReal_neg, ofReal_mul,
        neg_smul, mul_smul, Finset.sum_neg_distrib, ← Finset.smul_sum]
    rw [h1, slash_cons, h2, ofReal_zero, zero_smul, zero_sub, neg_neg, sub_self, zero_add]
  have hx : ∀ s : ℝ, minkowski (Fin.cons m 0) (Fin.cons m (s • N)) = m ^ 2 := fun s => by
    rw [minkowski_apply]
    simp only [Fin.cons_zero, show (1 : Fin 4) = Fin.succ 0 from rfl,
      show (2 : Fin 4) = Fin.succ 1 from rfl, show (3 : Fin 4) = Fin.succ 2 from rfl,
      Fin.cons_succ, Pi.zero_apply]
    ring
  have hneg : -(m • N) = (-m) • N := by rw [neg_smul]
  rw [annihilationAmplitude, hneg, hx, hx, hdiag _ _ m (hsl m), hdiag _ _ (-m) (hsl (-m)),
    ← mul_add, ← diracBar_add]
  have hdet : crossProduct e₂ N ⬝ᵥ e₁ = crossProduct e₁ e₂ ⬝ᵥ N := by
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [spaceSlash_two_diagrams hc m h₁ h₂, diracBar_add, diracBar_smul, diracBar_smul,
    hγ0, hG, hdet, mul_zero, zero_add]
  push_cast
  field_simp

/-! ### The spin states -/

/-- The spinor of an electron at rest with spin up (`s = 0`) or down (`s = 1`), standard
representation. -/
noncomputable def restElectron (m : ℝ) (s : Fin 2) : SpinorIndex → ℂ :=
  (√(2 * m) : ℂ) • Pi.single (Sum.inl s) 1

/-- The spinor of a positron at rest with spin up (`t = 0`) or down (`t = 1`): the charge
conjugate `i γ² u*` of that of the electron. -/
noncomputable def restPositron (m : ℝ) (t : Fin 2) : SpinorIndex → ℂ :=
  I • (diracGamma 2 *ᵥ star (restElectron m t))

private theorem restPositron_eq (m : ℝ) :
    restPositron m 0 = (√(2 * m) : ℂ) • Pi.single (Sum.inr 1) 1
      ∧ restPositron m 1 = -((√(2 * m) : ℂ) • Pi.single (Sum.inr 0) 1) := by
  have h2 : diracGamma 2 = spatialGamma 1 := diracGamma_succ 1
  have hs : ∀ t, star (restElectron m t) = restElectron m t := fun t => by
    funext a
    simp [restElectron, Pi.single_apply, apply_ite (star : ℂ → ℂ)]
  constructor <;>
    · simp only [restPositron, hs, h2]
      rw [restElectron, mulVec_smul, mulVec_single_one]
      funext a
      rcases a with a | a <;> fin_cases a <;>
        simp [spatialGamma, pauliSigma, mul_comm I, mul_assoc]

/-- The two spinors of the electron at rest and the two of the positron are spin states in the
sense of the rule for rates. -/
theorem isSpinorPair_rest {m : ℝ} (hm : 0 ≤ m) :
    IsSpinorPair diracGamma m (Fin.cons m 0) (restElectron m)
      ∧ IsSpinorPair diracGamma (-m) (Fin.cons m 0) (restPositron m) := by
  have hsl : slash diracGamma (Fin.cons m 0) = (m : ℂ) • diracGamma 0 := by
    rw [slash_cons]
    simp [spaceSlash]
  have hsq : (√(2 * m) : ℂ) * (√(2 * m) : ℂ) = 2 * m := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity), ofReal_mul, ofReal_ofNat]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (√(2 * m) : ℂ) := ⟨_, rfl⟩
  have hstar : star c = c := by rw [hc, Complex.star_def, conj_ofReal]
  rw [← hc] at hsq
  obtain ⟨p0, p1⟩ := restPositron_eq m
  rw [← hc] at p0 p1
  have q : restElectron m = fun s => c • Pi.single (Sum.inl s) 1 := by
    funext s
    rw [restElectron, hc]
  constructor
  · refine ⟨fun s => ?_, fun s t => ?_⟩
    · rw [hsl, smul_mulVec, q, mulVec_smul, mulVec_single_one, diracGamma_zero]
      congr 2
      funext a
      rcases a with a | a <;> simp [Matrix.one_apply, Pi.single_apply]
    · fin_cases s <;> fin_cases t <;>
        simp [q, dotProduct, Pi.single_apply, hstar, hsq]
  · refine ⟨fun s => ?_, fun s t => ?_⟩
    · rw [hsl, smul_mulVec, ofReal_neg, neg_smul, ← smul_neg]
      congr 1
      fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, p0, p1, diracGamma_zero, mulVec_neg,
          mulVec_smul, mulVec_single_one, neg_neg] <;>
        funext a <;> rcases a with a | a <;> fin_cases a <;>
        simp
    · fin_cases s <;> fin_cases t <;>
        simp [p0, p1, dotProduct, Pi.single_apply, hstar, hsq]

/-- The `i`-th component of the total spin of the pair, acting on the state `χ`, whose entry
`χ s t` belongs to the electron in the state `s` and the positron in the state `t`. -/
noncomputable def spinTotal (i : Fin 3) (χ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (pauliSigma i * χ + χ * (pauliSigma i)ᵀ)

/-- **The square of the total spin** is `S² χ = χ + χᵀ`: symmetric states have `S² = 2`, the
triplet, and antisymmetric states `S² = 0`, the singlet. -/
theorem spinSquare_eq (χ : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i, spinTotal i (spinTotal i χ) = χ + χᵀ := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [spinTotal, pauliSigma, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [I_sq] <;> ring

/-- The amplitude `∑ χ_st v̄_t γ⁵ u_s` for the spin state `χ` of the pair at rest. -/
noncomputable def annihilationOfState (m : ℝ) (χ : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑ s, ∑ t, χ s t
    * diracBar diracGamma (restPositron m t) (gamma5 diracGamma) (restElectron m s)

private theorem gamma5_diracGamma : gamma5 diracGamma = fromBlocks 0 1 1 0 := by
  have h1 : diracGamma 1 = spatialGamma 0 := diracGamma_succ 0
  have h2 : diracGamma 2 = spatialGamma 1 := diracGamma_succ 1
  have h3 : diracGamma 3 = spatialGamma 2 := diracGamma_succ 2
  have hp : pauliSigma 0 * pauliSigma 1 * pauliSigma 2 = I • 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliSigma, Matrix.mul_apply, Fin.sum_univ_two]
  rw [gamma5, h1, h2, h3, diracGamma_zero]
  simp only [spatialGamma, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, neg_zero, hp,
    fromBlocks_smul, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, smul_zero]

/-- **The amplitude of a spin state at rest** is `2m (χ₀₁ - χ₁₀)`. -/
theorem annihilationOfState_eq {m : ℝ} (hm : 0 ≤ m) (χ : Matrix (Fin 2) (Fin 2) ℂ) :
    annihilationOfState m χ = 2 * m * (χ 0 1 - χ 1 0) := by
  have hsq : (√(2 * m) : ℂ) * (√(2 * m) : ℂ) = 2 * m := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity), ofReal_mul, ofReal_ofNat]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (√(2 * m) : ℂ) := ⟨_, rfl⟩
  have hstar : star c = c := by rw [hc, Complex.star_def, conj_ofReal]
  obtain ⟨p0, p1⟩ := restPositron_eq m
  rw [← hc] at hsq p0 p1
  have h : ∀ s t : Fin 2,
      diracBar diracGamma (restPositron m t) (gamma5 diracGamma) (restElectron m s)
        = if s = t then 0 else if s = 0 then 2 * (m : ℂ) else -(2 * m) := by
    intro s t
    rw [diracBar, gamma5_diracGamma, diracGamma_zero, restElectron, ← hc, mulVec_smul,
      mulVec_single_one]
    fin_cases s <;> fin_cases t <;>
      simp [p0, p1, fromBlocks_multiply, dotProduct, Pi.single_apply, hstar, hsq]
  rw [annihilationOfState]
  simp only [h, Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, mul_zero, zero_add, add_zero, one_ne_zero, zero_ne_one]
  ring

/-- **The states of the triplet do not annihilate into two photons**: the amplitude of a state
vanishes exactly if the state is symmetric, `S² χ = 2χ`. -/
theorem annihilationOfState_eq_zero_iff {m : ℝ} (hm : 0 < m)
    (χ : Matrix (Fin 2) (Fin 2) ℂ) :
    annihilationOfState m χ = 0 ↔ ∑ i, spinTotal i (spinTotal i χ) = (2 : ℂ) • χ := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm.ne'
  rw [annihilationOfState_eq hm.le, mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero hm'),
    sub_eq_zero, spinSquare_eq, two_smul, add_right_inj]
  constructor
  · intro h
    ext a b
    fin_cases a <;> fin_cases b <;> simp [h]
  · intro h
    exact (congrFun₂ h 0 1).symm.trans rfl

/-! ### The levels and the lifetime -/

/-- Positronium in the units `ħ = c = 1`: the relative motion, with the reduced mass `m/2` and the
attraction `α/r`. -/
noncomputable def positroniumAtom (m α : ℝ) (hm : 0 < m) : HydrogenAtom where
  hbar := 1
  mass := m / 2
  coupling := α
  hbar_pos := one_pos
  mass_pos := half_pos hm

/-- **The levels of positronium** are `-mα²/(4n²)`; they are eigenvalues of the Hamiltonian
(`HydrogenAtom.isEigenvalue_energyLevel`). -/
theorem energyLevel_positroniumAtom {m α : ℝ} (hm : 0 < m) (k : ℕ) :
    (positroniumAtom m α hm).energyLevel k = -(m * α ^ 2) / (4 * k ^ 2) := by
  rw [HydrogenAtom.energyLevel, HydrogenAtom.groundStateEnergy, positroniumAtom]
  ring

/-- The binding energy of positronium is `6.80 eV`, for `m c² = 510998.95 eV` and
`α = 1/137.035999`. -/
theorem positronium_binding_energy :
    -(positroniumAtom 510998.95 (1 / 137.035999) (by norm_num)).energyLevel 1
      ∈ Ioo (6.80 : ℝ) 6.81 := by
  rw [energyLevel_positroniumAtom]
  constructor <;> norm_num

/-- The density `|ψ(0)|² = 1/(π a³)` at the origin of the ground state `ψ = e^{-r/a}/√(π a³)`,
with `a` the Bohr radius of positronium. -/
noncomputable def positroniumDensityAtOrigin (m α : ℝ) (hm : 0 < m) : ℝ :=
  (π * (positroniumAtom m α hm).bohrRadius ^ 3)⁻¹

/-- The ground state is normalized: `∫ |ψ|² d³x = 1`, with `ψ(0)² = 1/(π a³)`. -/
theorem integral_exp_sq_positronium {m α : ℝ} (hm : 0 < m) (hα : 0 < α) :
    ∫ x : EuclideanSpace ℝ (Fin 3), positroniumDensityAtOrigin m α hm
        * Real.exp (-‖x‖ / (positroniumAtom m α hm).bohrRadius) ^ 2 = 1 := by
  have ha : 0 < (positroniumAtom m α hm).bohrRadius :=
    (positroniumAtom m α hm).bohrRadius_pos hα
  set a := (positroniumAtom m α hm).bohrRadius with haa
  have h := integral_norm_pow_mul_exp_neg_norm (μ := 2 / a) (div_pos two_pos ha) 0
  simp only [pow_zero, one_mul, zero_add, Nat.factorial_two, Nat.cast_ofNat] at h
  have e : ∀ x : EuclideanSpace ℝ (Fin 3),
      Real.exp (-‖x‖ / a) ^ 2 = Real.exp (-(2 / a * ‖x‖)) := fun x => by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  simp only [e]
  rw [integral_const_mul, h, positroniumDensityAtOrigin, ← haa]
  have := pi_ne_zero
  have := ha.ne'
  field_simp
  ring

/-- **The rate of the decay of the singlet of positronium into two photons** is `mα⁵/2`: if `σ β`
is the cross section of the annihilation at the speed `β` of each particle, then
`4 |ψ(0)|² (2β σ) → mα⁵/2` for `β → 0`, `α = e²/(4π)`. -/
theorem tendsto_positronium_rate (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    {m e : ℝ} (hm : 0 < m) (he : e ≠ 0) {σ : ℝ → ℝ}
    (hσ : ∀ β ∈ Ioo (0 : ℝ) 1, ∃ (k : Momentum) (u v : Fin 2 → n → ℂ),
      ‖k‖ = m * β / √(1 - β ^ 2) ∧ IsSpinorPair γ m (fourMomentum m k) u
        ∧ IsSpinorPair γ (-m) (fourMomentum m (-k)) v
        ∧ IsCrossSectionCM (4 * m ^ 2 / (1 - β ^ 2)) m m 0 0
          (annihilationSquareOn m e (m / 2) γ k u v) (σ β)) :
    Tendsto (fun β => 4 * positroniumDensityAtOrigin m (e ^ 2 / (4 * π)) hm * (2 * β * σ β))
      (𝓝[>] 0) (𝓝 (m * (e ^ 2 / (4 * π)) ^ 5 / 2)) := by
  set α := e ^ 2 / (4 * π) with hα
  have hα0 : 0 < α := div_pos (pow_two_pos_of_ne_zero he) (mul_pos four_pos pi_pos)
  have h1 := (tendsto_two_mul_annihilationCrossSection α m).const_mul
    (4 * positroniumDensityAtOrigin m α hm)
  have e1 : 4 * positroniumDensityAtOrigin m α hm * (π * α ^ 2 / m ^ 2) = m * α ^ 5 / 2 := by
    rw [positroniumDensityAtOrigin, HydrogenAtom.bohrRadius, positroniumAtom]
    have := pi_ne_zero
    have := hm.ne'
    have := hα0.ne'
    field_simp
    ring
  rw [e1] at h1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with β hβ
  obtain ⟨k, u, v, hk, hu, hv, hs⟩ := hσ β hβ
  have hμ : 0 < √(1 - β ^ 2) := by
    have := pow_lt_one₀ hβ.1.le hβ.2 two_ne_zero
    exact sqrt_pos.2 (by linarith)
  have hμ1 : √(1 - β ^ 2) ≤ 1 := by
    rw [sqrt_le_one]
    have := sq_nonneg β
    linarith
  have hc : m / 2 < m / √(1 - β ^ 2) :=
    (half_lt_self hm).trans_le (le_div_self hm.le hμ hμ1)
  rw [(isCrossSection_annihilation_iff h hcard e hm hβ.1 hβ.2 (half_pos hm) hc hk hu hv).1 hs]

/-- **The lifetime of the singlet of positronium** `ħ/Γ`, with `Γ = m c² α⁵/2`, is between `1.24`
and `1.25·10⁻¹⁰ s`, for `m c² = 510998.95 eV`, `α = 1/137.035999` and
`ħ = 6.582119569·10⁻¹⁶ eV s`. -/
theorem positronium_lifetime :
    6.582119569e-16 / (510998.95 * (1 / 137.035999) ^ 5 / 2)
      ∈ Ioo (1.24e-10 : ℝ) 1.25e-10 := by
  constructor <;> norm_num

end PhysicsMath.ParticlePhysics.PairProcesses
