module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import PhysicsMath.Electromagnetism.NonlinearVacuum.BornInfeld
public import PhysicsMath.Mathematics.CircularVectors
public import PhysicsMath.Mathematics.CollinearSum

/-!
# The amplitude of four photons from a Lagrangian of fourth order

Weak slowly varying fields have the Lagrangian `S + L₄` with `L₄ = c₁ S² + c₂ P²`,
`S = (E² - B²)/2`, `P = E·B`. For the loop of the electron `c₁ = 4κ`, `c₂ = 7κ` with
`κ = 2α²/45m⁴` (`Weights.lean`); for Born and Infeld `c₁ = c₂ = 1/(2b²)`.

For four complex fields `Fᵢ = (Eᵢ, Bᵢ)` the coefficient of `x₁x₂x₃x₄` in `L₄(∑ xᵢ Fᵢ)` is

`M = 8c₁ (S₁₂S₃₄ + S₁₃S₂₄ + S₁₄S₂₃) + 8c₂ (P₁₂P₃₄ + P₁₃P₂₄ + P₁₄P₂₃)`.

It contains the fields only, so it is invariant under gauge transformations. All photons are
counted as incoming: an emitted photon is an absorbed one with energy and momentum reversed and
the complex conjugate polarization. Parallel photons do not scatter, and a photon cannot split in
the vacuum.

## Physical assumptions
Inputs, not derived: the Lagrangian of fourth order; the amplitude of first order that belongs to
it, which is `M` evaluated on the fields `E = iωε`, `B = ik×ε` of the photons that are absorbed
(the complex conjugates for the emitted ones), with the normalization of the states of
`DecaysAndCollisions`. Heaviside–Lorentz units with `ħ = c = 1`.

## Main definitions
- `FieldPair`, `pairingS`, `pairingP`, `quarticLagrangian`, `fourPhotonAmplitude`
- `photonField`, `covariantPhotonField`

## Main results
- `quarticLagrangian_inclusion_exclusion`: **`M` is the coefficient of `x₁x₂x₃x₄`**
- `covariantPhotonField_gauge`: gauge invariance
- `fourPhotonAmplitude_parallel`: **parallel photons do not scatter**
- `pairing_eq_zero_of_splitting`, `splitting_polynomial_eq_zero`: **a photon cannot split**
- `tendsto_bornInfeld_quartic`: the theory of Born and Infeld has `c₁ = c₂ = 1/(2b²)`

## Not covered
The derivation of the Lagrangian and of Feynman's rules from quantum electrodynamics; the
amplitude of one loop at energies comparable to `m` or above, which is needed for the
measurements at the Large Hadron Collider (the scattering was observed by ATLAS and CMS); the
splitting of photons in a magnetic field.

## References
- H. Euler, B. Kockel, *Über die Streuung von Licht an Licht nach der Diracschen Theorie*,
  Naturwissenschaften **23**, 246 (1935)
- W. Heisenberg, H. Euler, *Folgerungen aus der Diracschen Theorie des Positrons*, Z. Phys.
  **98**, 714 (1936)
- S. L. Adler, *Photon splitting and photon dispersion in a strong magnetic field*, Ann. Phys.
  **67**, 599 (1971)
- ATLAS Collaboration, *Evidence for light-by-light scattering in heavy-ion collisions with the
  ATLAS detector at the LHC*, Nat. Phys. **13**, 852 (2017)
- ATLAS Collaboration, *Observation of light-by-light scattering in ultraperipheral Pb+Pb
  collisions with the ATLAS detector*, Phys. Rev. Lett. **123**, 052001 (2019)
- CMS Collaboration, *Measurement of light-by-light scattering and the Breit–Wheeler process, and
  search for axion-like particles in ultraperipheral PbPb collisions at √s_NN = 5.02 TeV*, JHEP
  **08**, 006 (2025)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.LightByLight

open Matrix Complex Filter PhysicsMath.Mathematics PhysicsMath.Electromagnetism.NonlinearVacuum
  PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology

/-- The complex amplitudes `(E, B)` of an electromagnetic field. -/
abbrev FieldPair := (Fin 3 → ℂ) × (Fin 3 → ℂ)

/-- The bilinear form `(E·E' - B·B')/2` of the invariant `S`, without complex conjugation. -/
noncomputable def pairingS (F G : FieldPair) : ℂ := (F.1 ⬝ᵥ G.1 - F.2 ⬝ᵥ G.2) / 2

/-- The bilinear form `(E·B' + B·E')/2` of the invariant `P`, without complex conjugation. -/
noncomputable def pairingP (F G : FieldPair) : ℂ := (F.1 ⬝ᵥ G.2 + F.2 ⬝ᵥ G.1) / 2

/-- **The Lagrangian of fourth order** `c₁ S² + c₂ P²`. -/
noncomputable def quarticLagrangian (c₁ c₂ : ℝ) (F : FieldPair) : ℂ :=
  c₁ * pairingS F F ^ 2 + c₂ * pairingP F F ^ 2

/-- **The amplitude of four photons**. -/
noncomputable def fourPhotonAmplitude (c₁ c₂ : ℝ) (F₁ F₂ F₃ F₄ : FieldPair) : ℂ :=
  8 * c₁ * (pairingS F₁ F₂ * pairingS F₃ F₄ + pairingS F₁ F₃ * pairingS F₂ F₄
      + pairingS F₁ F₄ * pairingS F₂ F₃)
    + 8 * c₂ * (pairingP F₁ F₂ * pairingP F₃ F₄ + pairingP F₁ F₃ * pairingP F₂ F₄
      + pairingP F₁ F₄ * pairingP F₂ F₃)

variable {c₁ c₂ : ℝ} {F G H F₁ F₂ F₃ F₄ : FieldPair}

theorem pairingS_comm (F G : FieldPair) : pairingS F G = pairingS G F := by
  rw [pairingS, pairingS, dotProduct_comm F.1, dotProduct_comm F.2]

theorem pairingP_comm (F G : FieldPair) : pairingP F G = pairingP G F := by
  rw [pairingP, pairingP, dotProduct_comm F.1, dotProduct_comm F.2, add_comm]

theorem pairingS_add_left : pairingS (F + G) H = pairingS F H + pairingS G H := by
  simp only [pairingS, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

theorem pairingS_add_right : pairingS H (F + G) = pairingS H F + pairingS H G := by
  rw [pairingS_comm, pairingS_add_left, pairingS_comm F, pairingS_comm G]

theorem pairingS_smul_left (x : ℂ) : pairingS (x • F) G = x * pairingS F G := by
  simp only [pairingS, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]
  ring

theorem pairingS_smul_right (x : ℂ) : pairingS F (x • G) = x * pairingS F G := by
  rw [pairingS_comm, pairingS_smul_left, pairingS_comm]

theorem pairingP_add_left : pairingP (F + G) H = pairingP F H + pairingP G H := by
  simp only [pairingP, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

theorem pairingP_add_right : pairingP H (F + G) = pairingP H F + pairingP H G := by
  rw [pairingP_comm, pairingP_add_left, pairingP_comm F, pairingP_comm G]

theorem pairingP_smul_left (x : ℂ) : pairingP (x • F) G = x * pairingP F G := by
  simp only [pairingP, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]
  ring

theorem pairingP_smul_right (x : ℂ) : pairingP F (x • G) = x * pairingP F G := by
  rw [pairingP_comm, pairingP_smul_left, pairingP_comm]

/-- On real fields `quarticLagrangian` is `c₁ S² + c₂ P²` with the invariants `S`, `P` of the
equations of the nonlinear vacuum. -/
theorem quarticLagrangian_ofReal (c₁ c₂ : ℝ) (E B : Space) :
    quarticLagrangian c₁ c₂ (ofRealVec E, ofRealVec B)
      = (c₁ * fieldInvariantS E B ^ 2 + c₂ * fieldInvariantP E B ^ 2 : ℝ) := by
  have h : ∀ x y : Space, ofRealVec x ⬝ᵥ ofRealVec y = ((x ⬝ᵥ y : ℝ) : ℂ) := fun x y => by
    simp [dotProduct, ofRealVec]
  simp only [quarticLagrangian, pairingS, pairingP, h, fieldInvariantS, fieldInvariantP,
    dotProduct_comm B E]
  push_cast
  ring

/-- **`M` is the coefficient of `x₁x₂x₃x₄` in `L₄(∑ xᵢ Fᵢ)`**: the alternating sum over the
subsets of the four fields, which picks out this coefficient of a form of degree four. -/
theorem quarticLagrangian_inclusion_exclusion (c₁ c₂ : ℝ) (F₁ F₂ F₃ F₄ : FieldPair)
    (x₁ x₂ x₃ x₄ : ℂ) :
    let L := quarticLagrangian c₁ c₂
    let a := x₁ • F₁
    let b := x₂ • F₂
    let c := x₃ • F₃
    let d := x₄ • F₄
    L (a + b + c + d) - L (a + b + c) - L (a + b + d) - L (a + c + d) - L (b + c + d)
        + L (a + b) + L (a + c) + L (a + d) + L (b + c) + L (b + d) + L (c + d)
        - L a - L b - L c - L d
      = x₁ * x₂ * x₃ * x₄ * fourPhotonAmplitude c₁ c₂ F₁ F₂ F₃ F₄ := by
  intro L a b c d
  have h : x₁ * x₂ * x₃ * x₄ * fourPhotonAmplitude c₁ c₂ F₁ F₂ F₃ F₄
      = fourPhotonAmplitude c₁ c₂ a b c d := by
    simp only [a, b, c, d, fourPhotonAmplitude, pairingS_smul_left, pairingS_smul_right,
      pairingP_smul_left, pairingP_smul_right]
    ring
  rw [h]
  simp only [L, quarticLagrangian, fourPhotonAmplitude, pairingS_add_left, pairingS_add_right,
    pairingP_add_left, pairingP_add_right, pairingS_comm b a, pairingS_comm c a,
    pairingS_comm d a, pairingS_comm c b, pairingS_comm d b, pairingS_comm d c,
    pairingP_comm b a, pairingP_comm c a, pairingP_comm d a, pairingP_comm c b,
    pairingP_comm d b, pairingP_comm d c]
  ring

/-- `M` is symmetric in the first two photons. -/
theorem fourPhotonAmplitude_swap₁₂ :
    fourPhotonAmplitude c₁ c₂ F₂ F₁ F₃ F₄ = fourPhotonAmplitude c₁ c₂ F₁ F₂ F₃ F₄ := by
  rw [fourPhotonAmplitude, fourPhotonAmplitude, pairingS_comm F₂ F₁, pairingP_comm F₂ F₁]
  ring

/-- `M` is symmetric in the second and third photon. -/
theorem fourPhotonAmplitude_swap₂₃ :
    fourPhotonAmplitude c₁ c₂ F₁ F₃ F₂ F₄ = fourPhotonAmplitude c₁ c₂ F₁ F₂ F₃ F₄ := by
  rw [fourPhotonAmplitude, fourPhotonAmplitude, pairingS_comm F₃ F₂, pairingP_comm F₃ F₂]
  ring

/-- `M` is symmetric in the last two photons; with the two other exchanges, in all four. -/
theorem fourPhotonAmplitude_swap₃₄ :
    fourPhotonAmplitude c₁ c₂ F₁ F₂ F₄ F₃ = fourPhotonAmplitude c₁ c₂ F₁ F₂ F₃ F₄ := by
  rw [fourPhotonAmplitude, fourPhotonAmplitude, pairingS_comm F₄ F₃, pairingP_comm F₄ F₃]
  ring

/-! ### The fields of a photon -/

/-- **The fields of a photon** of energy `ω`, momentum `k` and polarization `ε` that is absorbed:
`E = iωε`, `B = ik×ε`. -/
noncomputable def photonField (ω : ℝ) (k : Space) (ε : Fin 3 → ℂ) : FieldPair :=
  ((I * ω) • ε, I • (ofRealVec k ⨯₃ ε))

/-- The fields of the potential with the four components `(ε₀, ε)`: `E = i(ωε - ε₀k)`,
`B = ik×ε`. -/
noncomputable def covariantPhotonField (ω : ℝ) (k : Space) (ε₀ : ℂ) (ε : Fin 3 → ℂ) : FieldPair :=
  ((I * ω) • ε - (I * ε₀) • ofRealVec k, I • (ofRealVec k ⨯₃ ε))

theorem covariantPhotonField_zero (ω : ℝ) (k : Space) (ε : Fin 3 → ℂ) :
    covariantPhotonField ω k 0 ε = photonField ω k ε := by
  rw [covariantPhotonField, photonField, mul_zero, zero_smul, sub_zero]

/-- **Gauge invariance**: the fields, and with them the amplitude, do not change if the
polarization four-vector `(ε₀, ε)` is replaced by `(ε₀ + aω, ε + ak)`. -/
theorem covariantPhotonField_gauge (ω : ℝ) (k : Space) (ε₀ a : ℂ) (ε : Fin 3 → ℂ) :
    covariantPhotonField ω k (ε₀ + a * ω) (ε + a • ofRealVec k)
      = covariantPhotonField ω k ε₀ ε := by
  rw [covariantPhotonField, covariantPhotonField, map_add, map_smul, cross_self, smul_zero,
    add_zero]
  congr 1
  module

/-- **An emitted photon** is an absorbed one with energy and momentum reversed and the conjugate
polarization: its fields are the complex conjugates. -/
theorem photonField_neg_star (ω : ℝ) (k : Space) (ε : Fin 3 → ℂ) :
    photonField (-ω) (-k) (star ε)
      = (star (photonField ω k ε).1, star (photonField ω k ε).2) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [photonField]
  · fin_cases i <;> simp [photonField, cross_apply, ofRealVec] <;> ring

/-! ### Parallel photons -/

/-- Two photons that move along the same line have vanishing invariants. -/
theorem pairing_parallel {n : Space} (hn : n ⬝ᵥ n = 1) (a b : ℝ) {ε ε' : Fin 3 → ℂ}
    (hε : ofRealVec n ⬝ᵥ ε = 0) (hε' : ofRealVec n ⬝ᵥ ε' = 0) :
    pairingS (photonField a (a • n) ε) (photonField b (b • n) ε') = 0
      ∧ pairingP (photonField a (a • n) ε) (photonField b (b • n) ε') = 0 := by
  have hk : ∀ c : ℝ, ofRealVec (c • n) = (c : ℂ) • ofRealVec n := fun c => by
    funext i
    simp [ofRealVec]
  have hnn : ofRealVec n ⬝ᵥ ofRealVec n = 1 := by
    have h : ofRealVec n ⬝ᵥ ofRealVec n = ((n ⬝ᵥ n : ℝ) : ℂ) := by simp [dotProduct, ofRealVec]
    rw [h, hn, ofReal_one]
  have hcc : (ofRealVec n ⨯₃ ε) ⬝ᵥ (ofRealVec n ⨯₃ ε') = ε ⬝ᵥ ε' := by
    rw [cross_dot_cross, hnn, hε', dotProduct_comm ε (ofRealVec n), hε, one_mul, mul_zero,
      sub_zero]
  have htr : ε ⬝ᵥ (ofRealVec n ⨯₃ ε') + (ofRealVec n ⨯₃ ε) ⬝ᵥ ε' = 0 := by
    rw [dotProduct_comm (ofRealVec n ⨯₃ ε) ε', triple_product_permutation ε,
      triple_product_permutation ε', ← cross_anticomm ε, dotProduct_neg, neg_add_eq_zero,
      triple_product_permutation (ofRealVec n)]
  simp only [pairingS, pairingP, photonField, hk, map_smul, LinearMap.smul_apply,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  constructor
  · rw [hcc]
    ring
  · linear_combination (I * I * (a : ℂ) * b / 2) * htr

/-- **Parallel photons do not scatter**, in accordance with the exact plane wave of
`NonlinearVacuum/Equations.lean`. -/
theorem fourPhotonAmplitude_parallel (c₁ c₂ : ℝ) {n : Space} (hn : n ⬝ᵥ n = 1) (a : Fin 4 → ℝ)
    {ε : Fin 4 → Fin 3 → ℂ} (hε : ∀ i, ofRealVec n ⬝ᵥ ε i = 0) :
    fourPhotonAmplitude c₁ c₂ (photonField (a 0) (a 0 • n) (ε 0))
      (photonField (a 1) (a 1 • n) (ε 1)) (photonField (a 2) (a 2 • n) (ε 2))
      (photonField (a 3) (a 3 • n) (ε 3)) = 0 := by
  have h := fun i j => pairing_parallel hn (a i) (a j) (hε i) (hε j)
  simp only [fourPhotonAmplitude, (h _ _).1, (h _ _).2, mul_zero, add_zero]

/-! ### A photon cannot split -/

variable {ι : Type*} [Fintype ι]

/-- The energies of all photons of a decay `γ → n γ`, counted as incoming: the decaying photon
(`none`) and the products with reversed energy. -/
noncomputable def splittingEnergy (ω : ι → ℝ) : Option ι → ℝ :=
  fun o => o.elim (∑ i, ω i) fun i => -ω i

/-- The momenta of all photons of a decay, counted as incoming. -/
noncomputable def splittingMomentum (k : ι → Space) : Option ι → Space :=
  fun o => o.elim (∑ i, k i) fun i => -k i

/-- **Energy and momentum allow a splitting only into parallel photons**, and then every
invariant `S_ij`, `P_ij` vanishes: for photons of energies `ωᵢ = |kᵢ| > 0` with
`|∑ kᵢ| = ∑ ωᵢ`, and for all transverse polarizations. -/
theorem pairing_eq_zero_of_splitting {ω : ι → ℝ} {k : ι → Space}
    (hω : ∀ i, 0 < ω i) (hk : ∀ i, k i ⬝ᵥ k i = ω i ^ 2)
    (hsum : (∑ i, k i) ⬝ᵥ (∑ i, k i) = (∑ i, ω i) ^ 2) {ε : Option ι → Fin 3 → ℂ}
    (hε : ∀ o, ofRealVec (splittingMomentum k o) ⬝ᵥ ε o = 0) (o o' : Option ι) :
    pairingS (photonField (splittingEnergy ω o) (splittingMomentum k o) (ε o))
        (photonField (splittingEnergy ω o') (splittingMomentum k o') (ε o')) = 0
      ∧ pairingP (photonField (splittingEnergy ω o) (splittingMomentum k o) (ε o))
        (photonField (splittingEnergy ω o') (splittingMomentum k o') (ε o')) = 0 := by
  rcases isEmpty_or_nonempty ι with _ | _
  · have h0 : ∀ o : Option ι,
        photonField (splittingEnergy ω o) (splittingMomentum k o) (ε o) = 0 := by
      rintro (_ | i)
      · have e : ofRealVec 0 = 0 := funext fun _ => ofReal_zero
        simp [photonField, splittingEnergy, splittingMomentum, e]
      · exact isEmptyElim i
    rw [h0, h0]
    simp [pairingS, pairingP]
  obtain ⟨n, hn, h⟩ := exists_unit_eq_smul_of_sum Finset.univ_nonempty (fun i _ => hω i)
    (fun i _ => hk i) hsum
  have hpar : ∀ o, splittingMomentum k o = splittingEnergy ω o • n := by
    rintro (_ | i)
    · simp only [splittingMomentum, splittingEnergy, Option.elim_none, Finset.sum_smul]
      exact Finset.sum_congr rfl h
    · simp only [splittingMomentum, splittingEnergy, Option.elim_some, neg_smul]
      rw [h i (Finset.mem_univ _)]
  have htr : ∀ o, ofRealVec n ⬝ᵥ ε o = 0 := fun o => by
    have hne : splittingEnergy ω o ≠ 0 := by
      cases o with
      | none => exact (Finset.sum_pos (fun i _ => hω i) Finset.univ_nonempty).ne'
      | some i => exact neg_ne_zero.2 (hω i).ne'
    have h1 := hε o
    have e : ofRealVec (splittingEnergy ω o • n) = (splittingEnergy ω o : ℂ) • ofRealVec n := by
      funext j
      simp [ofRealVec]
    rw [hpar, e, smul_dotProduct, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (ofReal_ne_zero.2 hne)
  rw [hpar o, hpar o']
  exact pairing_parallel hn _ _ (htr o) (htr o')

/-- **A photon cannot split in the vacuum**: every amplitude that is a polynomial without
constant term in the invariants `S_ij` (`false`) and `P_ij` (`true`) of its photons vanishes. -/
theorem splitting_polynomial_eq_zero {ω : ι → ℝ} {k : ι → Space}
    (hω : ∀ i, 0 < ω i) (hk : ∀ i, k i ⬝ᵥ k i = ω i ^ 2)
    (hsum : (∑ i, k i) ⬝ᵥ (∑ i, k i) = (∑ i, ω i) ^ 2) {ε : Option ι → Fin 3 → ℂ}
    (hε : ∀ o, ofRealVec (splittingMomentum k o) ⬝ᵥ ε o = 0)
    (A : MvPolynomial (Option ι × Option ι × Bool) ℂ) (hA : A.constantCoeff = 0) :
    MvPolynomial.eval (fun x =>
      let F := fun o => photonField (splittingEnergy ω o) (splittingMomentum k o) (ε o)
      bif x.2.2 then pairingP (F x.1) (F x.2.1) else pairingS (F x.1) (F x.2.1)) A = 0 := by
  have h := pairing_eq_zero_of_splitting hω hk hsum hε
  have e : (fun x : Option ι × Option ι × Bool =>
      let F := fun o => photonField (splittingEnergy ω o) (splittingMomentum k o) (ε o)
      bif x.2.2 then pairingP (F x.1) (F x.2.1) else pairingS (F x.1) (F x.2.1)) = 0 := by
    funext x
    simp only [(h _ _).1, (h _ _).2, Bool.cond_self, Pi.zero_apply]
  rw [e, MvPolynomial.eval_zero, hA]

/-! ### The theory of Born and Infeld -/

/-- **The theory of Born and Infeld has `c₁ = c₂ = 1/(2b²)`**: for fields scaled by `√y`,
`(L - y S)/y² → (S² + P²)/(2b²)`. -/
theorem tendsto_bornInfeld_quartic {b : ℝ} (hb : b ≠ 0) (S P : ℝ) :
    Tendsto (fun y => (bornInfeld b (y * S) (y * P) - y * S) / y ^ 2) (𝓝[≠] 0)
      (𝓝 ((S ^ 2 + P ^ 2) / (2 * b ^ 2))) := by
  set R : ℝ → ℝ := fun y => 1 - 2 * (y * S) / b ^ 2 - (y * P) ^ 2 / b ^ 4 with hR
  set r : ℝ → ℝ := fun y => √(R y) with hr
  have hRc : Continuous R := by fun_prop
  have hR0 : R 0 = 1 := by simp [hR]
  have hrc : Continuous r := hRc.sqrt
  have hr0 : r 0 = 1 := by simp [hr, hR0]
  have hlim : Tendsto (fun y => (S * ((2 * S / b ^ 2 + y * P ^ 2 / b ^ 4) / (1 + r y))
      + P ^ 2 / b ^ 2) / (1 + r y)) (𝓝[≠] 0) (𝓝 ((S ^ 2 + P ^ 2) / (2 * b ^ 2))) := by
    have hden : (1 : ℝ) + r 0 ≠ 0 := by rw [hr0]; norm_num
    have h1 : ContinuousAt (fun y => (S * ((2 * S / b ^ 2 + y * P ^ 2 / b ^ 4) / (1 + r y))
        + P ^ 2 / b ^ 2) / (1 + r y)) 0 := by
      have hd : ContinuousAt (fun y => 1 + r y) 0 := (continuous_const.add hrc).continuousAt
      have hu : ContinuousAt (fun y : ℝ => 2 * S / b ^ 2 + y * P ^ 2 / b ^ 4) 0 := by fun_prop
      exact (((hu.div hd hden).const_mul S).add continuousAt_const).div hd hden
    have e : (S * ((2 * S / b ^ 2 + 0 * P ^ 2 / b ^ 4) / (1 + r 0)) + P ^ 2 / b ^ 2) / (1 + r 0)
        = (S ^ 2 + P ^ 2) / (2 * b ^ 2) := by
      rw [hr0]
      field_simp
      ring
    rw [← e]
    exact h1.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hpos : ∀ᶠ y in 𝓝[≠] (0 : ℝ), 0 < R y :=
    nhdsWithin_le_nhds (hRc.continuousAt.eventually_const_lt (by rw [hR0]; exact one_pos))
  filter_upwards [hpos, self_mem_nhdsWithin] with y hy (hy0 : y ≠ 0)
  have hsq : r y ^ 2 = R y := Real.sq_sqrt hy.le
  have hden : 1 + r y ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)).ne'
  have hRy : R y = 1 - 2 * (y * S) / b ^ 2 - (y * P) ^ 2 / b ^ 4 := rfl
  have h1 : 1 - r y = y * (2 * S / b ^ 2 + y * P ^ 2 / b ^ 4) / (1 + r y) := by
    rw [eq_div_iff hden]
    linear_combination -hsq - hRy
  have hB : bornInfeld b (y * S) (y * P) = b ^ 2 * (1 - r y) := rfl
  have h2 : S * (1 + r y) = 2 * S - S * (1 - r y) := by ring
  rw [hB, h1]
  field_simp
  rw [hRy] at hsq
  field_simp at hsq
  linear_combination S * hsq

end PhysicsMath.ParticlePhysics.LightByLight
