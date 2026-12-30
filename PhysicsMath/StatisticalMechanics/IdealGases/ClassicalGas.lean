module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Pi
public import PhysicsMath.Mathematics.GaussianMoment
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Gibbs

/-!
# The classical ideal gas

`N` particles of mass `M` without interaction, in a region `Λ` of three-dimensional space of finite
positive volume `V`, at inverse temperature `β = 1/T > 0`. A microstate is a point `(q, p)` of
phase space: `q i a` and `p i a` are the position and the momentum of particle `i` in direction `a`.
The energy is `H = ∑ |p i|²/(2M)`.

## The reference measure

Microstates are counted with the measure `dq dp/(N! h^{3N})`, with all positions in `Λ`. The factor
is an **input**, part of the description of the system. `h` is a constant of the dimension of an
action: it says which volume of phase space counts as one microstate, and quantum mechanics
identifies it with Planck's constant. The factor `1/N!` says that states that differ only by a
permutation of the identical particles are one state (without it the entropy is not extensive). The
formula is the limit of the quantum gases when the occupations are small; this limit is not derived
here. `h` and `N!` change the entropy by constants and do not change the energy or the pressure.

## Physical assumptions
- The principle of maximum entropy (`GrandCanonical/Postulates.lean`).
- The Hamiltonian and the reference measure, as above.

## Main results
- `isEquilibrium_classicalGas`: the canonical density maximizes the entropy
- `classicalPartitionFunction_eq`: `Z = V^N/(N! λ^{3N})` with `λ = h/√(2πMT)`
- `meanEnergy_classicalGas`: `U = (3/2) N T`
- `equipartition_classicalGas`: each momentum component carries `T/2`
- `maxwellBoltzmann`: the distribution of one velocity component is
  `√(M/(2πT)) exp (-M v²/(2T))`
- `entropy_classicalGas`: `S = 3N/2 + log (V^N/(N! λ^{3N}))`

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §29, §31, §42
-/

@[expose] public section

open Real MeasureTheory PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.GrandCanonical

namespace PhysicsMath.StatisticalMechanics.IdealGases

/-- The coordinates of `N` particles in three dimensions: positions or momenta. -/
abbrev Coordinates (N : ℕ) : Type :=
  Fin N → Fin 3 → ℝ

variable {N : ℕ} {M h β : ℝ} {Λ : Set (Fin 3 → ℝ)}

/-- The kinetic energy `∑ |p i|²/(2M)` of the microstate `(q, p)`. -/
noncomputable def gasEnergy (M : ℝ) (x : Coordinates N × Coordinates N) : ℝ :=
  ∑ i, ∑ a, x.2 i a ^ 2 / (2 * M)

/-- The reference measure `dq dp/(N! h^{3N})` on the phase space of `N` particles in the region
`Λ`. -/
noncomputable def gasMeasure (N : ℕ) (h : ℝ) (Λ : Set (Fin 3 → ℝ)) :
    Measure (Coordinates N × Coordinates N) :=
  ENNReal.ofReal ((N.factorial * h ^ (3 * N) : ℝ))⁻¹ •
    ((volume.restrict (Set.univ.pi fun _ : Fin N => Λ)).prod volume)

/-- The **thermal wavelength** `λ = h/√(2πMT)` at `T = 1/β`. -/
noncomputable def thermalWavelength (M h β : ℝ) : ℝ :=
  h / √(2 * π * M / β)

/-- The canonical density of the gas with respect to the reference measure. -/
noncomputable def gasDensity (N : ℕ) (M h β : ℝ) (Λ : Set (Fin 3 → ℝ)) :
    Coordinates N × Coordinates N → ℝ :=
  gibbsDensity (gasMeasure N h Λ) (gasEnergy M) β

/-- The partition function `Z = (1/(N! h^{3N})) ∫ exp (-β H) dq dp`. -/
noncomputable def classicalPartitionFunction (N : ℕ) (M h β : ℝ) (Λ : Set (Fin 3 → ℝ)) : ℝ :=
  statePartitionFunction (gasMeasure N h Λ) (gasEnergy M) β

theorem thermalWavelength_pos (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) :
    0 < thermalWavelength M h β :=
  div_pos hh (sqrt_pos.mpr (div_pos (by positivity) hβ))

/-! ### Integrals over phase space -/

/-- Fubini's theorem for a product over all particles and directions. -/
private theorem integral_prod_coordinates (φ : Fin N → Fin 3 → ℝ → ℝ) :
    ∫ p : Coordinates N, ∏ i, ∏ a, φ i a (p i a) = ∏ i, ∏ a, ∫ y, φ i a y := by
  rw [integral_fintype_prod_volume_eq_prod (ι := Fin N)
    (f := fun i (v : Fin 3 → ℝ) => ∏ a, φ i a (v a))]
  exact Finset.prod_congr rfl fun i _ => integral_fintype_prod_volume_eq_prod _

private theorem integrable_prod_coordinates {φ : Fin N → Fin 3 → ℝ → ℝ}
    (hφ : ∀ i a, Integrable (φ i a)) :
    Integrable (fun p : Coordinates N => ∏ i, ∏ a, φ i a (p i a)) :=
  Integrable.fintype_prod_dep (f := fun i (v : Fin 3 → ℝ) => ∏ a, φ i a (v a))
    fun i => Integrable.fintype_prod_dep (hφ i)

/-- The Boltzmann factor factorizes over the momentum components. -/
theorem exp_gasEnergy (M β : ℝ) (x : Coordinates N × Coordinates N) :
    exp (-β * gasEnergy M x) = ∏ i, ∏ a, exp (-(β / (2 * M)) * x.2 i a ^ 2) := by
  simp only [← exp_sum, gasEnergy, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring)

private theorem real_volume_region (Λ : Set (Fin 3 → ℝ)) :
    (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)).real Set.univ = volume.real Λ ^ N := by
  rw [measureReal_restrict_apply_univ, Measure.real, volume_pi_pi]
  simp [Measure.real]

private theorem isFiniteMeasure_region (hΛ : volume Λ ≠ ⊤) :
    IsFiniteMeasure (volume.restrict (Set.univ.pi fun _ : Fin N => Λ)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, volume_pi_pi]
  exact ENNReal.prod_lt_top fun _ _ => hΛ.lt_top

/-- The integral over phase space of a function of the positions times a function of the
momenta. -/
theorem integral_gasMeasure_prod (hh : 0 < h) (F G : Coordinates N → ℝ) :
    ∫ x, F x.1 * G x.2 ∂gasMeasure N h Λ
      = (∫ q in Set.univ.pi fun _ : Fin N => Λ, F q) * (∫ p, G p)
        / (N.factorial * h ^ (3 * N)) := by
  have hc : (0 : ℝ) ≤ ((N.factorial : ℝ) * h ^ (3 * N))⁻¹ := by positivity
  rw [gasMeasure, integral_smul_measure, ENNReal.toReal_ofReal hc, integral_prod_mul,
    smul_eq_mul, inv_mul_eq_div]

/-- An integral over phase space of a function of the momenta. -/
private theorem integral_gasMeasure_snd (hh : 0 < h) (hΛ : volume Λ ≠ ⊤)
    (g : Coordinates N → ℝ) :
    ∫ x, g x.2 ∂gasMeasure N h Λ
      = volume.real Λ ^ N / (N.factorial * h ^ (3 * N)) * ∫ p, g p := by
  have := isFiniteMeasure_region (N := N) hΛ
  have hc : (0 : ℝ) ≤ ((N.factorial : ℝ) * h ^ (3 * N))⁻¹ := by positivity
  rw [gasMeasure, integral_smul_measure, ENNReal.toReal_ofReal hc, integral_fun_snd,
    real_volume_region, smul_eq_mul, smul_eq_mul]
  ring

private theorem integrable_gasMeasure_snd (hΛ : volume Λ ≠ ⊤) {g : Coordinates N → ℝ}
    (hg : Integrable g) : Integrable (fun x => g x.2) (gasMeasure N h Λ) := by
  have := isFiniteMeasure_region (N := N) hΛ
  exact (hg.comp_snd _).smul_measure ENNReal.ofReal_ne_top

/-! ### The partition function -/

/-- The integral of the momentum part of the Boltzmann factor. -/
theorem integral_momentum_weight (M β : ℝ) :
    ∫ p : Coordinates N, ∏ i, ∏ a, exp (-(β / (2 * M)) * p i a ^ 2)
      = √(2 * π * M / β) ^ (3 * N) := by
  have hb : π / (β / (2 * M)) = 2 * π * M / β := by
    rw [div_div_eq_mul_div]
    ring
  rw [integral_prod_coordinates fun _ _ y => exp (-(β / (2 * M)) * y ^ 2)]
  simp only [integral_gaussian, hb, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul]

/-- **The partition function of the classical ideal gas** is `Z = V^N/(N! λ^{3N})`. -/
theorem classicalPartitionFunction_eq (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β)
    (hΛ : volume Λ ≠ ⊤) :
    classicalPartitionFunction N M h β Λ
      = volume.real Λ ^ N / (N.factorial * thermalWavelength M h β ^ (3 * N)) := by
  have hs : √(2 * π * M / β) ≠ 0 := (sqrt_pos.mpr (div_pos (by positivity) hβ)).ne'
  simp only [classicalPartitionFunction, statePartitionFunction, exp_gasEnergy]
  rw [integral_gasMeasure_snd hh hΛ fun p => ∏ i, ∏ a, exp (-(β / (2 * M)) * p i a ^ 2),
    integral_momentum_weight, thermalWavelength, div_pow]
  field_simp

/-- The measure of the gas does not vanish if the volume does not. -/
theorem neZero_gasMeasure (hh : 0 < h) (hV : volume Λ ≠ 0) :
    NeZero (gasMeasure N h Λ) := by
  have hc : (0 : ℝ) < ((N.factorial : ℝ) * h ^ (3 * N))⁻¹ := by positivity
  refine ⟨Measure.measure_univ_ne_zero.mp ?_⟩
  rw [gasMeasure, smul_apply, smul_eq_mul, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.restrict_apply_univ, volume_pi_pi]
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne' (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun _ _ => hV)
    (Measure.measure_univ_ne_zero.mpr (NeZero.ne _)))

/-- The canonical density of the gas in terms of the momenta. -/
private theorem gasDensity_eq (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hΛ : volume Λ ≠ ⊤)
    (x : Coordinates N × Coordinates N) :
    gasDensity N M h β Λ x = (∏ i, ∏ a, exp (-(β / (2 * M)) * x.2 i a ^ 2))
      / (volume.real Λ ^ N / (N.factorial * thermalWavelength M h β ^ (3 * N))) := by
  rw [gasDensity, gibbsDensity, ← classicalPartitionFunction, exp_gasEnergy,
    classicalPartitionFunction_eq hM hh hβ hΛ]

/-! ### The distribution of one momentum component -/

private theorem integral_density_mul_component (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β)
    (hV : volume Λ ≠ 0) (hΛ : volume Λ ≠ ⊤) (i : Fin N) (a : Fin 3) (f : ℝ → ℝ) :
    ∫ x, gasDensity N M h β Λ x * f (x.2 i a) ∂gasMeasure N h Λ
      = ∫ y, f y * (√(β / (2 * π * M)) * exp (-(β / (2 * M)) * y ^ 2)) := by
  classical
  set b := β / (2 * M) with hb
  set φ : Fin N → Fin 3 → ℝ → ℝ := fun j c y =>
    exp (-b * y ^ 2) * if j = i ∧ c = a then f y else 1 with hφ
  have hfac : ∀ p : Coordinates N,
      (∏ j, ∏ c, exp (-b * p j c ^ 2)) * f (p i a) = ∏ j, ∏ c, φ j c (p j c) := by
    intro p
    have h1 : ∏ j, ∏ c, (if j = i ∧ c = a then f (p j c) else 1) = f (p i a) := by
      simp only [ite_and]
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp [Finset.prod_ite_eq']
    simp only [hφ, Finset.prod_mul_distrib, h1]
  have hg : √(π / b) ≠ 0 := (sqrt_pos.mpr (div_pos pi_pos (by positivity))).ne'
  have hint : ∫ p : Coordinates N, ∏ j, ∏ c, φ j c (p j c)
      = √(π / b) ^ (3 * N) * ((∫ y, exp (-b * y ^ 2) * f y) / √(π / b)) := by
    have h1 : ∀ j c, ∫ y, φ j c y
        = √(π / b) * if j = i ∧ c = a then (∫ y, exp (-b * y ^ 2) * f y) / √(π / b) else 1 := by
      intro j c
      by_cases h : j = i ∧ c = a
      · simp only [hφ, h, and_self, ite_true]
        rw [mul_div_cancel₀ _ hg]
      · simp only [hφ, h, ite_false, mul_one, integral_gaussian]
    have h2 : ∀ r : ℝ, ∏ j : Fin N, ∏ c : Fin 3, (if j = i ∧ c = a then r else 1) = r := by
      intro r
      simp only [ite_and]
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp [Finset.prod_ite_eq']
    rw [integral_prod_coordinates]
    simp only [h1, Finset.prod_mul_distrib, h2, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul]
  have hZ : √(π / b) = h / thermalWavelength M h β := by
    rw [thermalWavelength, div_div_cancel₀ hh.ne']
    congr 1
    rw [hb]; field_simp
  have hnorm : (√(π / b))⁻¹ = √(β / (2 * π * M)) := by
    rw [← sqrt_inv, inv_div, hb, div_div]
    congr 1
    ring
  have hV' : volume.real Λ ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hV, hΛ⟩
  have hl := (thermalWavelength_pos hM hh hβ).ne'
  have hd : (fun x : Coordinates N × Coordinates N => gasDensity N M h β Λ x * f (x.2 i a))
      = fun x => (∏ j, ∏ c, φ j c (x.2 j c))
          / (volume.real Λ ^ N / (N.factorial * thermalWavelength M h β ^ (3 * N))) := by
    funext x
    rw [gasDensity_eq hM hh hβ hΛ, ← hb, div_mul_eq_mul_div, hfac]
  have hrhs : ∫ y, f y * (√(β / (2 * π * M)) * exp (-b * y ^ 2))
      = (∫ y, exp (-b * y ^ 2) * f y) / √(π / b) := by
    rw [div_eq_mul_inv (∫ y, exp (-b * y ^ 2) * f y), hnorm, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [hd, hrhs, integral_gasMeasure_snd hh hΛ fun p => (∏ j, ∏ c, φ j c (p j c))
    / (volume.real Λ ^ N / (N.factorial * thermalWavelength M h β ^ (3 * N))),
    integral_div, hint]
  generalize (∫ y, exp (-b * y ^ 2) * f y) / √(π / b) = r
  rw [hZ, div_pow]
  have := hh.ne'
  field_simp

/-- **The Maxwell–Boltzmann distribution**: in the canonical state the velocity `v = p/M` of any
particle in any direction has the probability density `√(M/(2πT)) exp (-M v²/(2T))`. That is, the
mean value of every function `f` of this velocity is its integral against this density. -/
theorem maxwellBoltzmann (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hV : volume Λ ≠ 0)
    (hΛ : volume Λ ≠ ⊤) (i : Fin N) (a : Fin 3) (f : ℝ → ℝ) :
    expectation (gasMeasure N h Λ) (gasDensity N M h β Λ) (fun x => f (x.2 i a / M))
      = ∫ v, f v * (√(M * β / (2 * π)) * exp (-β * (M * v ^ 2 / 2))) := by
  rw [expectation, integral_density_mul_component hM hh hβ hV hΛ i a fun y => f (y / M)]
  have key := Measure.integral_comp_mul_left
    (fun y => f (y / M) * (√(β / (2 * π * M)) * exp (-(β / (2 * M)) * y ^ 2))) M
  have hM' := hM.ne'
  have hs : √(M * β / (2 * π)) = M * √(β / (2 * π * M)) := by
    have h1 : M * β / (2 * π) = M ^ 2 * (β / (2 * π * M)) := by field_simp
    rw [h1, sqrt_mul (sq_nonneg _), sqrt_sq hM.le]
  have h2 : ∀ v : ℝ, f v * (√(M * β / (2 * π)) * exp (-β * (M * v ^ 2 / 2)))
      = M * (f (M * v / M) * (√(β / (2 * π * M)) * exp (-(β / (2 * M)) * (M * v) ^ 2))) := by
    intro v
    have h3 : -(β / (2 * M)) * (M * v) ^ 2 = -β * (M * v ^ 2 / 2) := by field_simp
    rw [mul_div_cancel_left₀ _ hM', h3, hs]
    ring
  simp only [h2]
  rw [integral_const_mul, key, abs_inv, abs_of_pos hM, smul_eq_mul, mul_inv_cancel_left₀ hM']

/-- **Equipartition**: each momentum component of each particle carries the mean energy `T/2`. -/
theorem equipartition_classicalGas (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hV : volume Λ ≠ 0)
    (hΛ : volume Λ ≠ ⊤) (i : Fin N) (a : Fin 3) :
    expectation (gasMeasure N h Λ) (gasDensity N M h β Λ) (fun x => x.2 i a ^ 2 / (2 * M))
      = β⁻¹ / 2 := by
  rw [expectation, integral_density_mul_component hM hh hβ hV hΛ i a fun y => y ^ 2 / (2 * M)]
  set b := β / (2 * M) with hb
  have hb0 : 0 < b := by positivity
  have h1 : ∀ y : ℝ, y ^ 2 / (2 * M) * (√(β / (2 * π * M)) * exp (-b * y ^ 2))
      = √(β / (2 * π * M)) / (2 * M) * (y ^ 2 * exp (-b * y ^ 2)) := fun y => by ring
  have h2 : √(β / (2 * π * M)) * √(π / b) = 1 := by
    rw [← sqrt_mul (by positivity), hb]
    rw [show β / (2 * π * M) * (π / (β / (2 * M))) = 1 by field_simp, sqrt_one]
  simp only [h1]
  rw [integral_const_mul, integral_sq_mul_exp_neg_mul_sq hb0]
  have h3 : √(β / (2 * π * M)) / (2 * M) * (√(π / b) / (2 * b))
      = (√(β / (2 * π * M)) * √(π / b)) / (4 * M * b) := by ring
  rw [h3, h2, hb]
  have := hM.ne'
  have := hβ.ne'
  field_simp
  ring

/-- The density times a squared momentum component is integrable. -/
private theorem integrable_density_mul_sq (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β)
    (hV : volume Λ ≠ 0) (hΛ : volume Λ ≠ ⊤) (i : Fin N) (a : Fin 3) :
    Integrable (fun x => gasDensity N M h β Λ x * (x.2 i a ^ 2 / (2 * M)))
      (gasMeasure N h Λ) := by
  by_contra hc
  have h1 := equipartition_classicalGas (N := N) hM hh hβ hV hΛ i a
  rw [expectation, integral_undef hc] at h1
  exact (div_pos (inv_pos.mpr hβ) two_pos).ne h1

/-! ### Energy, entropy and equilibrium -/

/-- The gas has a canonical state at every `β > 0`. -/
theorem isGibbsIntegrable_classicalGas (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β)
    (hV : volume Λ ≠ 0) (hΛ : volume Λ ≠ ⊤) :
    IsGibbsIntegrable (gasMeasure N h Λ) (gasEnergy M) β := by
  have hexp : Integrable (fun x : Coordinates N × Coordinates N => exp (-β * gasEnergy M x))
      (gasMeasure N h Λ) := by
    simp only [exp_gasEnergy]
    exact integrable_gasMeasure_snd hΛ (integrable_prod_coordinates
      (φ := fun _ _ y => exp (-(β / (2 * M)) * y ^ 2))
      fun _ _ => integrable_exp_neg_mul_sq (by positivity))
  have := neZero_gasMeasure (N := N) hh hV
  have hZ : 0 < classicalPartitionFunction N M h β Λ := integral_exp_pos hexp
  refine ⟨hexp, ?_⟩
  have hsum := (integrable_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    integrable_finsetSum Finset.univ fun a (_ : a ∈ Finset.univ) =>
      integrable_density_mul_sq (N := N) hM hh hβ hV hΛ i a).const_mul
    (classicalPartitionFunction N M h β Λ)
  refine hsum.congr (ae_of_all _ fun x => ?_)
  simp only [← Finset.mul_sum, ← gasEnergy.eq_1, gasDensity, gibbsDensity,
    ← classicalPartitionFunction.eq_1]
  field_simp

/-- **The canonical density of the gas is an equilibrium state**: it has the largest entropy among
all states with the same mean energy. -/
theorem isEquilibrium_classicalGas (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hV : volume Λ ≠ 0)
    (hΛ : volume Λ ≠ ⊤) :
    IsEquilibrium (gasMeasure N h Λ) (gasEnergy M)
      (expectation (gasMeasure N h Λ) (gasDensity N M h β Λ) (gasEnergy M))
      (gasDensity N M h β Λ) := by
  have := neZero_gasMeasure (N := N) hh hV
  exact isEquilibrium_gibbsDensity (isGibbsIntegrable_classicalGas hM hh hβ hV hΛ)

/-- **The energy of the classical ideal gas** is `U = (3/2) N T`. -/
theorem meanEnergy_classicalGas (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hV : volume Λ ≠ 0)
    (hΛ : volume Λ ≠ ⊤) :
    expectation (gasMeasure N h Λ) (gasDensity N M h β Λ) (gasEnergy M) = 3 / 2 * N * β⁻¹ := by
  have h1 : ∀ x : Coordinates N × Coordinates N, gasDensity N M h β Λ x * gasEnergy M x
      = ∑ i, ∑ a, gasDensity N M h β Λ x * (x.2 i a ^ 2 / (2 * M)) := fun x => by
    simp only [gasEnergy, Finset.mul_sum]
  have h2 : ∀ (i : Fin N) (a : Fin 3),
      ∫ x, gasDensity N M h β Λ x * (x.2 i a ^ 2 / (2 * M)) ∂gasMeasure N h Λ = β⁻¹ / 2 :=
    fun i a => equipartition_classicalGas hM hh hβ hV hΛ i a
  simp only [expectation, h1]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ =>
    integrable_density_mul_sq hM hh hβ hV hΛ i a]
  simp only [integral_finsetSum _ fun a (_ : a ∈ Finset.univ) =>
    integrable_density_mul_sq hM hh hβ hV hΛ _ a, h2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **The entropy of the classical ideal gas** is `S = 3N/2 + log (V^N/(N! λ^{3N}))`. -/
theorem entropy_classicalGas (hM : 0 < M) (hh : 0 < h) (hβ : 0 < β) (hV : volume Λ ≠ 0)
    (hΛ : volume Λ ≠ ⊤) :
    stateEntropy (gasMeasure N h Λ) (gasDensity N M h β Λ)
      = 3 / 2 * N
        + log (volume.real Λ ^ N / (N.factorial * thermalWavelength M h β ^ (3 * N))) := by
  have := neZero_gasMeasure (N := N) hh hV
  rw [gasDensity, stateEntropy_gibbsDensity (isGibbsIntegrable_classicalGas hM hh hβ hV hΛ),
    ← gasDensity, meanEnergy_classicalGas hM hh hβ hV hΛ, ← classicalPartitionFunction,
    classicalPartitionFunction_eq hM hh hβ hΛ]
  have := hβ.ne'
  field_simp

end PhysicsMath.StatisticalMechanics.IdealGases
