module

public import PhysicsMath.Electromagnetism.GuidedWaves.Tube
public import PhysicsMath.Mathematics.SecondOrderRegular
public import PhysicsMath.QuantumMechanics.OneDimension.FiniteWell

/-!
# Light guided by a dielectric slab

A slab `|x| ≤ d/2` of refractive index `n₁` lies between media of index `n₂ < n₁`. For a wave
`e^{i(kz - ωt)}` with `E = ψ(x) e_y` Maxwell's equations are `ψ'' = (k² - n(x)²ω²) ψ`, and the
surface conditions are the continuity of `ψ` and `ψ'`. This is the Schrödinger equation of a square
well of finite depth, so the guided modes are its bound states: they have `n₂ω < k < n₁ω`, there
are `⌈(ωd/π) √(n₁² - n₂²)⌉` of them, always at least one, and they decay exponentially outside
the slab.

## Physical assumptions
The macroscopic Maxwell equations of `Optics/Interfaces/`, a linear dielectric without loss and
with `μ = 1`, and its continuity conditions at the two surfaces.

## Main definitions
- `slabIndex`, `slabMedium`, `slabE`, `slabB`
- `IsGuidedTE`, `IsGuidedWavenumber`

## Main results
- `maxwellAt_slab_iff`: the field equation
- `isGuidedTE_iff`: the guided modes are the bound states of a square well
- `isGuidedWavenumber_range`, `ncard_isGuidedWavenumber`, `existsUnique_isGuidedWavenumber_iff`
- `IsGuidedTE.decay_right`, `IsGuidedTE.decay_left`

Not covered: modes with `H` parallel to the slab, different media on the two sides, fibres of
circular cross section.

## References
- J. D. Jackson, *Classical Electrodynamics*, §8.10, §8.11
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §22
- K. C. Kao, G. A. Hockham, *Dielectric-fibre surface waveguides for optical frequencies*, Proc.
  IEE **113** (1966) 1151
-/

@[expose] public section

open Set Filter Topology Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Optics.Interfaces PhysicsMath.QuantumMechanics.OneDimension
open scoped Real

namespace PhysicsMath.Electromagnetism.GuidedWaves

/-- The refractive index of the slab of thickness `d` at the distance `x` from its midplane. -/
noncomputable def slabIndex (d n₁ n₂ x : ℝ) : ℝ := if x ∈ Icc (-(d / 2)) (d / 2) then n₁ else n₂

theorem slabIndex_pos {d n₁ n₂ : ℝ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) (x : ℝ) :
    0 < slabIndex d n₁ n₂ x := by
  unfold slabIndex
  split_ifs <;> assumption

/-- The medium at the distance `x` from the midplane: `ε = n²`, `μ = 1`. -/
noncomputable def slabMedium (d : ℝ) {n₁ n₂ : ℝ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) (x : ℝ) : Medium :=
  ⟨slabIndex d n₁ n₂ x ^ 2, 1, pow_pos (slabIndex_pos h₁ h₂ x) 2, one_pos⟩

/-- The amplitude of `E = ψ(x) e_y`. -/
noncomputable def slabAmplitudeE (ψ : ℝ → ℂ) : Cross → Fin 3 → ℂ := fun q => ![0, ψ (q 0), 0]

/-- The amplitude of `B = -(k/ω) ψ e_x - (i/ω) ψ' e_z`. -/
noncomputable def slabAmplitudeB (k ω : ℝ) (ψ φ : ℝ → ℂ) : Cross → Fin 3 → ℂ :=
  fun q => ![-(k / ω) * ψ (q 0), 0, -(I / ω) * φ (q 0)]

/-- The electric field of the mode with profile `ψ`. -/
noncomputable def slabE (k ω : ℝ) (ψ : ℝ → ℂ) : VectorField ℂ :=
  guideWave k ω (slabAmplitudeE ψ)

/-- The magnetic field of the mode with profile `ψ` and its derivative `φ`. -/
noncomputable def slabB (k ω : ℝ) (ψ φ : ℝ → ℂ) : VectorField ℂ :=
  guideWave k ω (slabAmplitudeB k ω ψ φ)

/-- **The surface conditions**: with `ψ` and `ψ'` continuous both fields are continuous, in
particular `E_y`, `E_z`, `H_y` and `H_z` at the two surfaces. -/
theorem continuous_slab_fields {k ω : ℝ} {ψ φ : ℝ → ℂ} (hψ : Continuous ψ) (hφ : Continuous φ) :
    Continuous (slabE k ω ψ) ∧ Continuous (slabB k ω ψ φ) := by
  have h : Continuous fun x : FourVector => crossSection x 0 :=
    (continuous_apply 0).comp crossSection.continuous
  have hp : Continuous fun x : FourVector => phase ![0, 0, (k : ℂ)] ω x :=
    (phaseExponent _ ω).continuous.cexp
  constructor <;> refine continuous_pi fun i => Continuous.mul ?_ hp <;> fin_cases i <;>
    simp only [slabAmplitudeE, slabAmplitudeB, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> fun_prop

private theorem hasFDerivAt_profile {f : ℝ → ℂ} {f' : ℂ} {p : Cross} (h : HasDerivAt f f' (p 0)) :
    HasFDerivAt (fun q : Cross => f (q 0))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight f') p := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p
  refine (h.hasFDerivAt.comp p h0).congr_fderiv ?_
  ext v
  simp

private theorem partialDeriv_profile {f : ℝ → ℂ} {f' : ℂ} {p : Cross} (h : HasDerivAt f f' (p 0))
    (c : ℂ) (i : Fin 2) :
    partialDeriv i (fun q : Cross => c * f (q 0)) p = if i = 0 then c * f' else 0 := by
  rw [partialDeriv, ((hasFDerivAt_profile h).const_mul c).fderiv]
  fin_cases i <;> simp

/-- **The field equation**: at an event where `ψ'' = χ`, the fields of the profile `ψ` solve
Maxwell's equations of a medium with `μ = 1` exactly if `χ = (k² - εω²) ψ`. -/
theorem maxwellAt_slab_iff {k ω : ℝ} (hω : ω ≠ 0) {ψ φ : ℝ → ℂ} {χ : ℂ}
    (hψ : ∀ x, HasDerivAt ψ (φ x) x) (M : Medium) (hμ : M.μ = 1) (x : FourVector)
    (hφ : HasDerivAt φ χ (x 1)) :
    MaxwellAt M (slabE k ω ψ) (slabB k ω ψ φ) x
      ↔ χ = ((k ^ 2 - M.ε * ω ^ 2 : ℝ) : ℂ) * ψ (x 1) := by
  have hw : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  set p := crossSection x with hp
  have h0 : p 0 = x 1 := rfl
  have hψ' : HasDerivAt ψ (φ (x 1)) (p 0) := hψ _
  have hφ' : HasDerivAt φ χ (p 0) := hφ
  have dψ : ∀ c : ℂ, DifferentiableAt ℝ (fun q : Cross => c * ψ (q 0)) p := fun c =>
    ((hasFDerivAt_profile hψ').differentiableAt).const_mul c
  have dφ : ∀ c : ℂ, DifferentiableAt ℝ (fun q : Cross => c * φ (q 0)) p := fun c =>
    ((hasFDerivAt_profile hφ').differentiableAt).const_mul c
  have d0 : DifferentiableAt ℝ (fun _ : Cross => (0 : ℂ)) p := differentiableAt_const 0
  have e0 : (fun q => slabAmplitudeE ψ q 0) = fun _ => 0 := rfl
  have e1 : (fun q => slabAmplitudeE ψ q 1) = fun q => 1 * ψ (q 0) := by
    funext q
    simp [slabAmplitudeE]
  have e2 : (fun q => slabAmplitudeE ψ q 2) = fun _ => 0 := rfl
  have b0 : (fun q => slabAmplitudeB k ω ψ φ q 0) = fun q => -(k / ω) * ψ (q 0) := rfl
  have b1 : (fun q => slabAmplitudeB k ω ψ φ q 1) = fun _ => 0 := rfl
  have b2 : (fun q => slabAmplitudeB k ω ψ φ q 2) = fun q => -(I / ω) * φ (q 0) := rfl
  have he : ∀ i, DifferentiableAt ℝ (fun q => slabAmplitudeE ψ q i) p := fun i => by
    fin_cases i
    exacts [d0, e1 ▸ dψ 1, d0]
  have hb : ∀ i, DifferentiableAt ℝ (fun q => slabAmplitudeB k ω ψ φ q i) p := fun i => by
    fin_cases i
    exacts [dψ _, d0, dφ _]
  have z : ∀ i : Fin 2, partialDeriv i (fun _ : Cross => (0 : ℂ)) p = 0 := fun i => by
    rw [partialDeriv, fderiv_fun_const]
    simp
  have hdiv : ∀ (a : Cross → Fin 3 → ℂ), (∀ i, DifferentiableAt ℝ (fun q => a q i) p) →
      spatialDiv (guideWave k ω a) x
        = (partialDeriv 0 (fun q => a q 0) p + partialDeriv 1 (fun q => a q 1) p
          + I * k * a p 2) * phase ![0, 0, (k : ℂ)] ω x := fun a ha => by
    rw [spatialDiv, Fin.sum_univ_three,
      show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl,
      show (2 : Fin 3).succ = 3 from rfl, partialDeriv_one_guideWave (ha 0),
      partialDeriv_two_guideWave (ha 1), partialDeriv_three_guideWave (ha 2)]
    ring
  have hcurl : ∀ (a : Cross → Fin 3 → ℂ), (∀ i, DifferentiableAt ℝ (fun q => a q i) p) →
      spatialCurl (guideWave k ω a) x
        = ![(partialDeriv 1 (fun q => a q 2) p - I * k * a p 1) * phase ![0, 0, (k : ℂ)] ω x,
          (I * k * a p 0 - partialDeriv 0 (fun q => a q 2) p) * phase ![0, 0, (k : ℂ)] ω x,
          (partialDeriv 0 (fun q => a q 1) p - partialDeriv 1 (fun q => a q 0) p)
            * phase ![0, 0, (k : ℂ)] ω x] := fun a ha => by
    funext i
    fin_cases i <;>
      simp [spatialCurl, partialDeriv_one_guideWave (ha _), partialDeriv_two_guideWave (ha _),
        partialDeriv_three_guideWave (ha _), ← hp] <;> ring
  have hP : phase ![0, 0, (k : ℂ)] ω x ≠ 0 := phase_ne_zero _ _ _
  have gE : spatialDiv (slabE k ω ψ) x = 0 := by
    rw [slabE, hdiv _ he, e0, e1, z, partialDeriv_profile hψ']
    simp [slabAmplitudeE]
  have gB : spatialDiv (slabB k ω ψ φ) x = 0 := by
    rw [slabB, hdiv _ hb, b0, b1, z, partialDeriv_profile hψ']
    simp only [↓reduceIte, add_zero, slabAmplitudeB, Matrix.cons_val, h0]
    rw [mul_eq_zero]
    left
    field_simp
    linear_combination (-(k : ℂ) * φ (x 1)) * I_sq
  have far : ∀ i, spatialCurl (slabE k ω ψ) x i
      = -partialDeriv 0 (fun y => slabB k ω ψ φ y i) x := fun i => by
    rw [slabE, hcurl _ he, slabB, partialDeriv_zero_guideWave (hb i), e0, e1, e2]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, z, slabAmplitudeE, slabAmplitudeB,
        Matrix.cons_val_one, ← hp]
      field_simp
      ring
    · simp [z, slabAmplitudeE, slabAmplitudeB]
    · simp only [Fin.reduceFinMk, Matrix.cons_val, partialDeriv_profile hψ', z, ↓reduceIte,
        slabAmplitudeB, ← hp, h0, sub_zero]
      field_simp
      linear_combination (φ (x 1)) * I_sq
  have amp : ∀ i : Fin 3, i ≠ 1 → M.μ⁻¹ • spatialCurl (slabB k ω ψ φ) x i
      = M.ε • partialDeriv 0 (fun y => slabE k ω ψ y i) x := fun i hi => by
    rw [slabB, hcurl _ hb, slabE, partialDeriv_zero_guideWave (he i), b0, b1, b2]
    have y : ∀ {f : ℝ → ℂ} {f' : ℂ}, HasDerivAt f f' (p 0) → ∀ c : ℂ,
        partialDeriv 1 (fun q : Cross => c * f (q 0)) p = 0 := fun h c =>
      (partialDeriv_profile h c 1).trans (ite_eq_right one_ne_zero)
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, y hφ', z]
      simp [slabAmplitudeE, slabAmplitudeB]
    · exact absurd rfl hi
    · simp only [Fin.reduceFinMk, Matrix.cons_val, y hψ', z]
      simp [slabAmplitudeE]
  have amp1 : (M.μ⁻¹ • spatialCurl (slabB k ω ψ φ) x 1
        = M.ε • partialDeriv 0 (fun y => slabE k ω ψ y 1) x)
      ↔ χ = ((k ^ 2 - M.ε * ω ^ 2 : ℝ) : ℂ) * ψ (x 1) := by
    rw [slabB, hcurl _ hb, slabE, partialDeriv_zero_guideWave (he 1), hμ, inv_one, one_smul,
      Complex.real_smul, b2]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, partialDeriv_profile hφ', ↓reduceIte,
      slabAmplitudeE, slabAmplitudeB, ← hp, h0]
    rw [show (M.ε : ℂ) * (-(I * ω) * ψ (x 1) * phase ![0, 0, (k : ℂ)] ω x)
        = (M.ε * (-(I * ω) * ψ (x 1))) * phase ![0, 0, (k : ℂ)] ω x by ring,
      mul_left_inj' hP]
    have e : I * k * (-(k / ω) * ψ (x 1)) - -(I / ω) * χ - M.ε * (-(I * ω) * ψ (x 1))
        = I / ω * (χ - ((k ^ 2 - M.ε * ω ^ 2 : ℝ) : ℂ) * ψ (x 1)) := by
      push_cast
      field_simp
      ring
    rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right (div_ne_zero I_ne_zero hw), sub_eq_zero]
  constructor
  · exact fun h => amp1.1 (h.ampere 1)
  · intro h
    refine ⟨by rw [gE, smul_zero], fun i => ?_, gB, far⟩
    rcases eq_or_ne i 1 with rfl | hi
    · exact amp1.2 h
    · exact amp i hi

/-- **A guided mode** with `E` parallel to the slab: a profile `ψ ≠ 0` with continuous derivative
`φ` (the surface conditions), whose fields solve Maxwell's equations away from the two surfaces,
and which vanishes far from the slab. -/
structure IsGuidedTE (d : ℝ) {n₁ n₂ : ℝ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) (ω k : ℝ)
    (ψ φ : ℝ → ℂ) : Prop where
  /-- `φ` is the derivative of `ψ`. -/
  hasDerivAt : ∀ x, HasDerivAt ψ (φ x) x
  /-- The derivative is continuous, also at the surfaces. -/
  continuous_deriv : Continuous φ
  /-- The second derivative exists away from the surfaces. -/
  differentiable : ∀ x, |x| ≠ d / 2 → DifferentiableAt ℝ φ x
  /-- Maxwell's equations hold in the slab and outside. -/
  maxwell : ∀ x : FourVector, |x 1| ≠ d / 2 →
    MaxwellAt (slabMedium d h₁ h₂ (x 1)) (slabE k ω ψ) (slabB k ω ψ φ) x
  /-- The mode is not zero. -/
  ne_zero : ψ ≠ 0
  /-- No field far on one side. -/
  tendsto_atTop : Tendsto ψ atTop (𝓝 0)
  /-- No field far on the other side. -/
  tendsto_atBot : Tendsto ψ atBot (𝓝 0)

/-- The wave number `k` belongs to a guided mode. -/
def IsGuidedWavenumber (d : ℝ) {n₁ n₂ : ℝ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) (ω k : ℝ) : Prop :=
  ∃ ψ φ, IsGuidedTE d h₁ h₂ ω k ψ φ

section

variable {d n₁ n₂ ω k : ℝ} (hd : 0 < d) (h₁ : 0 < n₁) (h₂ : 0 < n₂)

/-- The square well that corresponds to the slab: `ħ = 1`, mass `1/2`, depth `(n₁² - n₂²) ω²` and
width `d`. -/
noncomputable abbrev slabWell (n₁ n₂ ω : ℝ) : Scatterer :=
  finiteWell (1 / 2) one_half_pos ((n₁ ^ 2 - n₂ ^ 2) * ω ^ 2) (d / 2) (half_pos hd)

private theorem coefficient_slab (x : ℝ) :
    waveCoefficient (slabWell hd n₁ n₂ ω).mass 1 (slabWell hd n₁ n₂ ω).potential
      (n₂ ^ 2 * ω ^ 2 - k ^ 2) x = k ^ 2 - slabIndex d n₁ n₂ x ^ 2 * ω ^ 2 := by
  simp only [slabWell, finiteWell, waveCoefficient, Scatterer.potential, indicator_apply,
    slabIndex]
  split_ifs <;> ring

private theorem eventually_slabIndex {x : ℝ} (hx : |x| ≠ d / 2) :
    ∀ᶠ y in 𝓝 x, slabIndex d n₁ n₂ y = slabIndex d n₁ n₂ x := by
  rcases hx.lt_or_gt with hx | hx
  · filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    rw [slabIndex, slabIndex, ite_eq_left (mem_Icc.2 (abs_le.1 (le_of_lt hy))),
      ite_eq_left (mem_Icc.2 (abs_le.1 hx.le))]
  · filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    have h : ∀ u : ℝ, d / 2 < |u| → u ∉ Icc (-(d / 2)) (d / 2) := fun u hu m =>
      not_le.2 hu (abs_le.2 m)
    rw [slabIndex, slabIndex, ite_eq_right (h y hy), ite_eq_right (h x hx)]

/-- **The guided modes are the bound states of a square well** of depth `(n₁² - n₂²) ω²`, with the
energy `n₂²ω² - k²`. -/
theorem isGuidedTE_iff (hω : ω ≠ 0) (ψ φ : ℝ → ℂ) :
    IsGuidedTE d h₁ h₂ ω k ψ φ ↔
      (slabWell hd n₁ n₂ ω).IsState 1 (n₂ ^ 2 * ω ^ 2 - k ^ 2) ψ φ ∧ ψ ≠ 0
        ∧ Tendsto ψ atTop (𝓝 0) ∧ Tendsto ψ atBot (𝓝 0) := by
  have countable : ({d / 2, -(d / 2)} : Set ℝ).Countable := (Set.toFinite _).countable
  have off : ∀ x : ℝ, x ∉ ({d / 2, -(d / 2)} : Set ℝ) → |x| ≠ d / 2 := fun x hx h => by
    rcases (abs_eq (half_pos hd).le).1 h with h | h <;> exact hx (by simp [h])
  have event : ∀ (x : ℝ), ∃ y : FourVector, y 1 = x := fun x => ⟨fun _ => x, rfl⟩
  have medium : ∀ x : ℝ, (slabMedium d h₁ h₂ x).ε = slabIndex d n₁ n₂ x ^ 2 := fun _ => rfl
  constructor
  · intro h
    refine ⟨⟨h.hasDerivAt, h.continuous_deriv, _, countable, fun x hx => ?_⟩, h.ne_zero,
      h.tendsto_atTop, h.tendsto_atBot⟩
    obtain ⟨y, rfl⟩ := event x
    have hφ := (h.differentiable _ (off _ hx)).hasDerivAt
    have e := (maxwellAt_slab_iff hω h.hasDerivAt (slabMedium d h₁ h₂ (y 1)) rfl y hφ).1
      (h.maxwell y (off _ hx))
    rw [coefficient_slab, Complex.real_smul, ← medium, ← e]
    exact hφ
  · rintro ⟨h, hne, ht, hb⟩
    have second : ∀ x : ℝ, |x| ≠ d / 2 →
        HasDerivAt φ (((k ^ 2 - slabIndex d n₁ n₂ x ^ 2 * ω ^ 2 : ℝ) : ℂ) * ψ x) x :=
      fun x hx => by
      rw [← Complex.real_smul]
      refine IsSecondOrderSolution.hasDerivAt_deriv_of_eventually_eq h ?_
      filter_upwards [eventually_slabIndex hx] with y hy
      rw [coefficient_slab, hy]
    refine ⟨h.hasDerivAt, h.continuous_deriv, fun x hx => (second x hx).differentiableAt,
      fun x hx => ?_, hne, ht, hb⟩
    exact (maxwellAt_slab_iff hω h.hasDerivAt (slabMedium d h₁ h₂ (x 1)) rfl x
      (second _ hx)).2 rfl

theorem isGuidedWavenumber_iff (hω : ω ≠ 0) :
    IsGuidedWavenumber d h₁ h₂ ω k ↔
      (slabWell hd n₁ n₂ ω).IsBoundEnergy 1 (n₂ ^ 2 * ω ^ 2 - k ^ 2) :=
  exists₂_congr fun ψ φ => isGuidedTE_iff hd h₁ h₂ hω ψ φ

/-- A bound state of the well of the slab has `-(n₁² - n₂²)ω² < E < 0`. -/
private theorem energy_range {E : ℝ} (h : (slabWell hd n₁ n₂ ω).IsBoundEnergy 1 E) :
    E < 0 ∧ -((n₁ ^ 2 - n₂ ^ 2) * ω ^ 2) < E := by
  obtain ⟨ψ, φ, hs, hne, ht, hb⟩ := h
  have hE : E < 0 := Scatterer.energy_neg_of_tendsto hs one_pos hne ht
  refine ⟨hE, ?_⟩
  obtain ⟨q, hq, hsum, -⟩ := (isBoundEnergy_finiteWell_iff_exists_q one_half_pos (half_pos hd)
    one_pos hE).1 ⟨ψ, φ, hs, hne, ht, hb⟩
  have hκ : (slabWell hd n₁ n₂ ω).decayConstant 1 E ^ 2 = -E := by
    simp only [Scatterer.decayConstant, slabWell, finiteWell, div_one]
    rw [Real.sq_sqrt (by linarith)]
    ring
  rw [hκ] at hsum
  have := pow_pos hq 2
  linarith

include hd in
/-- **The wave numbers of the guided modes** lie between those of the two media. -/
theorem isGuidedWavenumber_range (hω : 0 < ω) (hk : 0 < k)
    (h : IsGuidedWavenumber d h₁ h₂ ω k) : n₂ * ω < k ∧ k < n₁ * ω := by
  have e := energy_range hd ((isGuidedWavenumber_iff hd h₁ h₂ hω.ne').1 h)
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 hk.le ?_
    rw [mul_pow]
    linarith [e.1]
  · refine lt_of_pow_lt_pow_left₀ 2 (mul_pos h₁ hω).le ?_
    rw [mul_pow]
    linarith [e.2]

include hd

/-- **The number of guided modes** is `⌈(ωd/π) √(n₁² - n₂²)⌉`. -/
theorem ncard_isGuidedWavenumber (hω : 0 < ω) (h : n₂ < n₁) :
    {k | 0 < k ∧ IsGuidedWavenumber d h₁ h₂ ω k}.ncard
      = ⌈ω * d / π * √(n₁ ^ 2 - n₂ ^ 2)⌉₊ := by
  have hn : 0 < n₁ ^ 2 - n₂ ^ 2 := sub_pos.2 (pow_lt_pow_left₀ h h₂.le two_ne_zero)
  have hV : 0 < (n₁ ^ 2 - n₂ ^ 2) * ω ^ 2 := mul_pos hn (pow_pos hω 2)
  have image : {E | (slabWell hd n₁ n₂ ω).IsBoundEnergy 1 E}
      = (fun k => n₂ ^ 2 * ω ^ 2 - k ^ 2) '' {k | 0 < k ∧ IsGuidedWavenumber d h₁ h₂ ω k} := by
    ext E
    constructor
    · intro hE
      have pos : 0 < n₂ ^ 2 * ω ^ 2 - E := by
        have := mul_pos (pow_pos h₂ 2) (pow_pos hω 2)
        linarith [(energy_range hd hE).1]
      have e : n₂ ^ 2 * ω ^ 2 - √(n₂ ^ 2 * ω ^ 2 - E) ^ 2 = E := by
        rw [Real.sq_sqrt pos.le, sub_sub_cancel]
      refine ⟨√(n₂ ^ 2 * ω ^ 2 - E), ⟨Real.sqrt_pos.2 pos, ?_⟩, e⟩
      rw [isGuidedWavenumber_iff hd h₁ h₂ hω.ne', e]
      exact hE
    · rintro ⟨k, ⟨-, hk⟩, rfl⟩
      exact (isGuidedWavenumber_iff hd h₁ h₂ hω.ne').1 hk
  have inj : InjOn (fun k => n₂ ^ 2 * ω ^ 2 - k ^ 2)
      {k | 0 < k ∧ IsGuidedWavenumber d h₁ h₂ ω k} := fun a ha b hb e =>
    (pow_left_inj₀ ha.1.le hb.1.le two_ne_zero).1 (sub_right_injective e)
  rw [← inj.ncard_image, ← image,
    ncard_isBoundEnergy_finiteWell one_half_pos (half_pos hd) hV one_pos]
  congr 1
  rw [show 2 * (1 / 2 : ℝ) * ((n₁ ^ 2 - n₂ ^ 2) * ω ^ 2) = (n₁ ^ 2 - n₂ ^ 2) * ω ^ 2 by ring,
    Real.sqrt_mul hn.le, Real.sqrt_sq hω.le]
  ring

/-- **There is always a guided mode.** -/
theorem exists_isGuidedWavenumber (hω : 0 < ω) (h : n₂ < n₁) :
    ∃ k, 0 < k ∧ IsGuidedWavenumber d h₁ h₂ ω k := by
  have hn : 0 < n₁ ^ 2 - n₂ ^ 2 := sub_pos.2 (pow_lt_pow_left₀ h h₂.le two_ne_zero)
  refine nonempty_of_ncard_ne_zero (s := {k | 0 < k ∧ IsGuidedWavenumber d h₁ h₂ ω k}) ?_
  rw [ncard_isGuidedWavenumber hd h₁ h₂ hω h]
  have := Real.sqrt_pos.2 hn
  exact (Nat.ceil_pos.2 (by positivity)).ne'

/-- **The single-mode condition**: there is exactly one guided wave number iff
`ωd √(n₁² - n₂²) ≤ π`. -/
theorem existsUnique_isGuidedWavenumber_iff (hω : 0 < ω) (h : n₂ < n₁) :
    (∃! k, 0 < k ∧ IsGuidedWavenumber d h₁ h₂ ω k) ↔ ω * d * √(n₁ ^ 2 - n₂ ^ 2) ≤ π := by
  have e : (∃! k, 0 < k ∧ IsGuidedWavenumber d h₁ h₂ ω k)
      ↔ {k | 0 < k ∧ IsGuidedWavenumber d h₁ h₂ ω k}.ncard = 1 := by
    rw [ncard_eq_one]
    constructor
    · rintro ⟨k, hk, u⟩
      exact ⟨k, eq_singleton_iff_unique_mem.2 ⟨hk, u⟩⟩
    · rintro ⟨k, hk⟩
      obtain ⟨m, u⟩ := eq_singleton_iff_unique_mem.1 hk
      exact ⟨k, m, u⟩
  have hn : 0 < n₁ ^ 2 - n₂ ^ 2 := sub_pos.2 (pow_lt_pow_left₀ h h₂.le two_ne_zero)
  have := Real.sqrt_pos.2 hn
  have pos : 0 < ⌈ω * d / π * √(n₁ ^ 2 - n₂ ^ 2)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have one : ⌈ω * d / π * √(n₁ ^ 2 - n₂ ^ 2)⌉₊ = 1 ↔ ⌈ω * d / π * √(n₁ ^ 2 - n₂ ^ 2)⌉₊ ≤ 1 := by
    lia
  rw [e, ncard_isGuidedWavenumber hd h₁ h₂ hω h, one, Nat.ceil_le, Nat.cast_one,
    div_mul_eq_mul_div, div_le_one Real.pi_pos]

/-- **Outside the slab the mode decays** as `e^{-κ(x - d/2)}` with `κ = √(k² - n₂²ω²)`. -/
theorem IsGuidedTE.decay_right (hω : ω ≠ 0) {ψ φ : ℝ → ℂ}
    (h : IsGuidedTE d h₁ h₂ ω k ψ φ) :
    0 < √(k ^ 2 - n₂ ^ 2 * ω ^ 2) ∧ ∀ x, d / 2 ≤ x →
      ψ x = ψ (d / 2) * (Real.exp (-(√(k ^ 2 - n₂ ^ 2 * ω ^ 2) * (x - d / 2))) : ℂ) := by
  obtain ⟨hs, hne, ht, -⟩ := (isGuidedTE_iff hd h₁ h₂ hω ψ φ).1 h
  set S := slabWell hd n₁ n₂ ω with hS
  set E := n₂ ^ 2 * ω ^ 2 - k ^ 2 with hE
  have hE0 : E < 0 := Scatterer.energy_neg_of_tendsto hs one_pos hne ht
  have hκ : S.decayConstant 1 E = √(k ^ 2 - n₂ ^ 2 * ω ^ 2) := by
    simp only [Scatterer.decayConstant, hS, slabWell, finiteWell, div_one, hE]
    ring_nf
  have r : S.right = d / 2 := by simp only [hS, slabWell, finiteWell]
  have hbc := (Scatterer.tendsto_atTop_iff hs one_pos hE0).1 ht
  have pos := Scatterer.decayConstant_pos (S := S) one_pos hE0
  rw [hκ] at pos
  rw [r, hκ] at hbc
  set κ := √(k ^ 2 - n₂ ^ 2 * ω ^ 2) with hκd
  refine ⟨pos, fun x hx => ?_⟩
  set η : ℝ → ℂ := fun x => ψ (d / 2) * (Real.exp (-(κ * (x - d / 2))) : ℂ) with hη
  have d1 : ∀ x, HasDerivAt η (-(κ : ℂ) * η x) x := fun x => by
    have h0 : HasDerivAt (fun x => -(κ * (x - d / 2))) (-κ) x := by
      have h1 := ((hasDerivAt_id x).sub_const (d / 2)).const_mul (-κ)
      simp only [id, neg_mul, mul_one] at h1
      exact h1
    refine (h0.exp.ofReal_comp.const_mul (ψ (d / 2))).congr_deriv ?_
    simp only [hη]
    push_cast
    ring
  have sol : IsSecondOrderSolution (fun _ => κ ^ 2) η (fun x => -(κ : ℂ) * η x) := by
    refine ⟨d1, ?_, ∅, countable_empty, fun x _ => ?_⟩
    · exact continuous_const.mul (continuous_iff_continuousAt.2 fun x => (d1 x).continuousAt)
    · refine ((d1 x).const_mul (-(κ : ℂ))).congr_deriv ?_
      rw [Complex.real_smul]
      push_cast
      ring
  have e0 : η (d / 2) = ψ (d / 2) := by simp [hη]
  refine (IsSecondOrderSolution.eqOn_Ici hs sol (S.isRegularCoefficient_coefficient 1 E)
    (b := d / 2) (fun y hy => ?_) e0.symm (by rw [hbc, e0])).1 hx
  rw [Scatterer.coefficient_outside_neg hE0.le (fun m => not_le.2 hy (r ▸ m.2)), hκ]

/-- The decay on the other side. -/
theorem IsGuidedTE.decay_left (hω : ω ≠ 0) {ψ φ : ℝ → ℂ}
    (h : IsGuidedTE d h₁ h₂ ω k ψ φ) :
    ∀ x, x ≤ -(d / 2) →
      ψ x = ψ (-(d / 2)) * (Real.exp (√(k ^ 2 - n₂ ^ 2 * ω ^ 2) * (x + d / 2)) : ℂ) := by
  obtain ⟨hs, hne, ht, hb⟩ := (isGuidedTE_iff hd h₁ h₂ hω ψ φ).1 h
  have hm : IsGuidedTE d h₁ h₂ ω k (fun x => ψ (-x)) fun x => -φ (-x) := by
    refine (isGuidedTE_iff hd h₁ h₂ hω _ _).2 ⟨?_, fun e => hne (funext fun x => ?_),
      hb.comp tendsto_neg_atTop_atBot, ht.comp tendsto_neg_atBot_atTop⟩
    · refine IsSecondOrderSolution.congr (IsSecondOrderSolution.comp_neg hs) countable_empty
        fun x _ => ?_
      have e : slabIndex d n₁ n₂ (-x) = slabIndex d n₁ n₂ x := by
        simp only [slabIndex, mem_Icc, neg_le_neg_iff, neg_le (a := x), and_comm]
      rw [coefficient_slab, coefficient_slab, e]
    · simpa using congrFun e (-x)
  intro x hx
  have := (hm.decay_right hd h₁ h₂ hω).2 (-x) (le_neg.2 hx)
  simp only [neg_neg] at this
  rw [this]
  congr 3
  ring

end

end PhysicsMath.Electromagnetism.GuidedWaves
