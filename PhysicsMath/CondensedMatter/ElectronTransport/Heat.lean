module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import PhysicsMath.CondensedMatter.ElectronTransport.Boltzmann
public import PhysicsMath.Mathematics.FermiMoments

/-!
# The currents of charge and heat

In a conductor with a chemical potential `μ(x)`, a temperature `T(x)` and a field `E` along `x`,
the Boltzmann equation is linearized about the **local equilibrium** `f(x, k) = f_F((ε(k) -
μ(x))/T(x))`: `v ∂ₓf - (eE/ħ) ∂_{kₓ}f = -g/τ(ε)` for the deviation `g`. Its solution carries the
charge current `j = -2e ∫ v g` and the heat current `j_q = 2 ∫ (ε - μ) v g`, and with
`ℰ = E + ∂ₓμ/e`

`j = e² K₀ ℰ + (e K₁/T) ∂ₓT`, `j_q = -e K₁ ℰ - (K₂/T) ∂ₓT`,

where `Kₙ = ∫ (ε - μ)ⁿ (-f_F') Σ(ε) dε` and the **transport function** `Σ` is the distribution of
`2 v² τ` over the energies. Without charge current, `ℰ = S ∂ₓT` with the thermopower
`S = -K₁/(eTK₀)`, and `j_q = -κ ∂ₓT` with `κ = (K₂ - K₁²/K₀)/T`.

## Physical assumptions
Inputs that describe the model: the Boltzmann equation with a relaxation time `τ(ε)`, linearized
about **local equilibrium** (the response to a gradient of temperature), the semiclassical
equation `ħk̇ = -eE`, and a band without interaction between the electrons. There is no magnetic
field, and gradients and field point in one direction of a cubic or isotropic conductor.

## Main definitions
- `SolvesLinearizedBoltzmann`, `IsTransportFunction`, `transportIntegral`
- `electricConductivity`, `thermopower`, `heatConductivity`

## Main results
- `solvesLinearizedBoltzmann_iff`
- `charge_current_eq`, `heat_current_eq`
- `zero_current_iff`, `heat_current_zero_current`
- `heatConductivity_nonneg`

## References
- A. Sommerfeld, *Zur Elektronentheorie der Metalle auf Grund der Fermischen Statistik*,
  Z. Phys. **47**, 1 (1928)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 13
-/

@[expose] public section

open MeasureTheory Set Filter Real
open PhysicsMath.Mathematics
open scoped Topology ENNReal

namespace PhysicsMath.CondensedMatter.ElectronTransport

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  {m : Measure X} {ex : X} {ε v g : X → ℝ} {τ Sig μ T : ℝ → ℝ} {e ħ E μ' T' : ℝ}

/-- `g` solves the Boltzmann equation linearized about local equilibrium at `x = 0`:
`v ∂ₓf - (eE/ħ) ∂_{kₓ}f = -g/τ(ε)`, with `f(x, k)` the Fermi function of
`(ε(k) - μ(x))/T(x)` and `ex` the unit vector of `kₓ`. -/
def SolvesLinearizedBoltzmann {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e ħ : ℝ) (ex : X) (ε v : X → ℝ) (τ μ T : ℝ → ℝ) (E : ℝ) (g : X → ℝ) : Prop :=
  ∀ k, ∃ dx dk : ℝ, HasDerivAt (fun x => fermi ((ε k - μ x) / T x)) dx 0 ∧
    HasDerivAt (fun s : ℝ => fermi ((ε (k + s • ex) - μ 0) / T 0)) dk 0 ∧
    v k * dx + -(e * E / ħ) * dk = -g k / τ (ε k)

omit [MeasurableSpace X] in
/-- **The deviation from local equilibrium**:
`g = -τ (-f_F') v (eE + ∂ₓμ + (ε - μ) ∂ₓT/T)`. -/
theorem solvesLinearizedBoltzmann_iff (hħ : ħ ≠ 0) (hτ : ∀ E, τ E ≠ 0)
    (hμ : HasDerivAt μ μ' 0) (hT : HasDerivAt T T' 0) (hT0 : 0 < T 0)
    (hε : ∀ k, HasLineDerivAt ℝ ε (ħ * v k) k ex) :
    SolvesLinearizedBoltzmann e ħ ex ε v τ μ T E g ↔
      g = fun k => -τ (ε k) * (fermiWeight ((ε k - μ 0) / T 0) / T 0) * v k
        * (e * E + μ' + (ε k - μ 0) * T' / T 0) := by
  have dx : ∀ k, HasDerivAt (fun x => fermi ((ε k - μ x) / T x))
      (fermiWeight ((ε k - μ 0) / T 0) / T 0 * (μ' + (ε k - μ 0) * T' / T 0)) 0 := by
    intro k
    refine ((hasDerivAt_fermi _).comp 0 ((hμ.const_sub (ε k)).div hT hT0.ne')).congr_deriv ?_
    have := hT0.ne'
    simp only [Pi.div_apply]
    field_simp
    ring
  have dk : ∀ k, HasDerivAt (fun s : ℝ => fermi ((ε (k + s • ex) - μ 0) / T 0))
      (-(fermiWeight ((ε k - μ 0) / T 0) / T 0) * (ħ * v k)) 0 := by
    intro k
    have h : HasDerivAt (fun s : ℝ => (ε (k + s • ex) - μ 0) / T 0) (ħ * v k / T 0) 0 :=
      ((hε k).sub_const (μ 0)).div_const (T 0)
    have at0 : (ε (k + (0 : ℝ) • ex) - μ 0) / T 0 = (ε k - μ 0) / T 0 := by
      rw [zero_smul, add_zero]
    refine ((hasDerivAt_fermi _).comp 0 h).congr_deriv ?_
    rw [at0]
    ring
  -- the equation at one `k` is linear in `g k`
  have solve : ∀ k, v k * (fermiWeight ((ε k - μ 0) / T 0) / T 0
          * (μ' + (ε k - μ 0) * T' / T 0))
        + -(e * E / ħ) * (-(fermiWeight ((ε k - μ 0) / T 0) / T 0) * (ħ * v k))
        = -g k / τ (ε k)
      ↔ g k = -τ (ε k) * (fermiWeight ((ε k - μ 0) / T 0) / T 0) * v k
        * (e * E + μ' + (ε k - μ 0) * T' / T 0) := by
    intro k
    have left : v k * (fermiWeight ((ε k - μ 0) / T 0) / T 0 * (μ' + (ε k - μ 0) * T' / T 0))
        + -(e * E / ħ) * (-(fermiWeight ((ε k - μ 0) / T 0) / T 0) * (ħ * v k))
        = fermiWeight ((ε k - μ 0) / T 0) / T 0 * v k
          * (e * E + μ' + (ε k - μ 0) * T' / T 0) := by
      field_simp
      ring
    rw [left, eq_div_iff (hτ (ε k))]
    constructor <;> intro h <;> linear_combination h
  rw [funext_iff]
  constructor
  · intro h k
    obtain ⟨a, b, ha, hb, eq⟩ := h k
    rw [ha.unique (dx k), hb.unique (dk k)] at eq
    exact (solve k).1 eq
  · intro h k
    exact ⟨_, _, dx k, dk k, (solve k).2 (h k)⟩

/-! ### The transport function -/

/-- `Σ` is the **transport function** of the band `ε` with velocity `v` along `x` and relaxation
time `τ`: the distribution over the energies of the states, weighted with `2 v² τ` (two spins), has
the density `Σ`. That is, `∫ φ(E) Σ(E) dE = ∫ 2 v² τ φ(ε) dm` for every `φ`. -/
structure IsTransportFunction {X : Type*} [MeasurableSpace X] (m : Measure X) (ε v : X → ℝ)
    (τ Sig : ℝ → ℝ) : Prop where
  /-- The band is measurable. -/
  measurable_band : Measurable ε
  /-- The velocity is measurable. -/
  measurable_velocity : Measurable v
  /-- The relaxation time is measurable. -/
  measurable_time : Measurable τ
  /-- The relaxation time is not negative. -/
  time_nonneg : ∀ E, 0 ≤ τ E
  /-- `Σ` is measurable. -/
  measurable : Measurable Sig
  /-- `Σ` is not negative. -/
  nonneg : ∀ E, 0 ≤ Sig E
  /-- The distribution of the weighted states over the energies. -/
  map_eq : (m.withDensity fun k => ENNReal.ofReal (2 * v k ^ 2 * τ (ε k))).map ε
    = volume.withDensity fun E => ENNReal.ofReal (Sig E)

/-- The **kinetic integrals** `Kₙ = ∫ (E - μ)ⁿ (-f_F') Σ(E) dE` at the chemical potential `μ` and
temperature `T`, written as thermal moments. -/
noncomputable def transportIntegral (Sig : ℝ → ℝ) (μ T : ℝ) (n : ℕ) : ℝ :=
  T ^ n * thermalMoment Sig n μ T

theorem transportIntegral_eq (Sig : ℝ → ℝ) (μ : ℝ) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    transportIntegral Sig μ T n
      = ∫ E, (E - μ) ^ n * (fermiWeight ((E - μ) / T) / T) * Sig E := by
  rw [transportIntegral, thermalMoment_eq Sig n μ hT, ← integral_const_mul (T⁻¹),
    ← integral_const_mul (T ^ n)]
  refine integral_congr_ae (ae_of_all _ fun E => ?_)
  have hTn : T ^ n ≠ 0 := pow_ne_zero _ hT.ne'
  simp only [div_pow]
  field_simp

/-- The integrand of a kinetic integral is integrable for `Σ` of polynomial growth. -/
theorem integrable_transportIntegrand (hm : Measurable Sig)
    (hg : ∃ (C : ℝ) (p : ℕ), ∀ x, |Sig x| ≤ C * (1 + |x|) ^ p) (μ : ℝ) {T : ℝ} (hT : 0 < T)
    (n : ℕ) : Integrable fun E => (E - μ) ^ n * (fermiWeight ((E - μ) / T) / T) * Sig E := by
  have h := (((integrable_thermalMoment hm hg n μ T).comp_div hT.ne').comp_sub_right μ).const_mul
    (T ^ n / T)
  refine h.congr (ae_of_all _ fun E => ?_)
  have e : μ + T * ((E - μ) / T) = E := by
    rw [mul_div_cancel₀ _ hT.ne', add_sub_cancel]
  have hTn : T ^ n ≠ 0 := pow_ne_zero _ hT.ne'
  simp only [e, div_pow]
  field_simp

/-- Integrals over the states are integrals over the energies with the transport function. -/
theorem IsTransportFunction.integral_eq {X : Type*} [MeasurableSpace X] {m : Measure X}
    {ε v : X → ℝ} (h : IsTransportFunction m ε v τ Sig) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hi : Integrable fun E => φ E * Sig E) :
    Integrable (fun k => φ (ε k) * (2 * v k ^ 2 * τ (ε k))) m ∧
      ∫ k, φ (ε k) * (2 * v k ^ 2 * τ (ε k)) ∂m = ∫ E, φ E * Sig E := by
  have mw : Measurable fun k => ENNReal.ofReal (2 * v k ^ 2 * τ (ε k)) :=
    (((h.measurable_velocity.pow_const 2).const_mul 2).mul
      (h.measurable_time.comp h.measurable_band)).ennreal_ofReal
  have mS : Measurable fun E => ENNReal.ofReal (Sig E) := h.measurable.ennreal_ofReal
  have wt : ∀ k, (ENNReal.ofReal (2 * v k ^ 2 * τ (ε k))).toReal = 2 * v k ^ 2 * τ (ε k) :=
    fun k => ENNReal.toReal_ofReal (mul_nonneg (by positivity) (h.time_nonneg _))
  have st : ∀ E, (ENNReal.ofReal (Sig E)).toReal = Sig E := fun E =>
    ENNReal.toReal_ofReal (h.nonneg E)
  have i1 : Integrable φ (volume.withDensity fun E => ENNReal.ofReal (Sig E)) := by
    rw [integrable_withDensity_iff mS (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simpa only [st] using hi
  rw [← h.map_eq] at i1
  have i2 := (integrable_map_measure hφ.aestronglyMeasurable
    h.measurable_band.aemeasurable).1 i1
  rw [integrable_withDensity_iff mw (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at i2
  refine ⟨by simpa only [Function.comp_apply, wt] using i2, ?_⟩
  have e := integral_map (μ := m.withDensity fun k => ENNReal.ofReal (2 * v k ^ 2 * τ (ε k)))
    h.measurable_band.aemeasurable (f := φ) hφ.aestronglyMeasurable
  rw [h.map_eq, integral_withDensity_eq_integral_toReal_smul mS
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul mw
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at e
  simp only [st, wt, smul_eq_mul] at e
  simp only [mul_comm (φ _)]
  exact e.symm

/-! ### The currents -/

/-- The conductivity `σ = e² K₀`. -/
noncomputable def electricConductivity (e : ℝ) (Sig : ℝ → ℝ) (μ T : ℝ) : ℝ :=
  e ^ 2 * transportIntegral Sig μ T 0

/-- The **thermopower** `S = -K₁/(eTK₀)`. -/
noncomputable def thermopower (e : ℝ) (Sig : ℝ → ℝ) (μ T : ℝ) : ℝ :=
  -transportIntegral Sig μ T 1 / (e * T * transportIntegral Sig μ T 0)

/-- The **heat conductivity** without charge current, `κ = (K₂ - K₁²/K₀)/T`. -/
noncomputable def heatConductivity (Sig : ℝ → ℝ) (μ T : ℝ) : ℝ :=
  (transportIntegral Sig μ T 2
    - transportIntegral Sig μ T 1 ^ 2 / transportIntegral Sig μ T 0) / T

/-- The heat current `2 ∫ (ε - μ) v g` of the deviation `g`. -/
noncomputable def heatCurrent (m : Measure X) (ε v : X → ℝ) (μ : ℝ) (g : X → ℝ) : ℝ :=
  2 * ∫ k, (ε k - μ) * (v k * g k) ∂m

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- The `n`-th moment of the deviation. -/
private theorem moment_deviation (h : IsTransportFunction m ε v τ Sig)
    (hg : ∃ (C : ℝ) (p : ℕ), ∀ x, |Sig x| ≤ C * (1 + |x|) ^ p) {μ₀ T₀ : ℝ} (hT0 : 0 < T₀)
    (a b : ℝ) (n : ℕ) :
    Integrable (fun k => (ε k - μ₀) ^ n * (v k * (-τ (ε k)
        * (fermiWeight ((ε k - μ₀) / T₀) / T₀) * v k * (a + (ε k - μ₀) * b)))) m ∧
      2 * ∫ k, (ε k - μ₀) ^ n * (v k * (-τ (ε k)
        * (fermiWeight ((ε k - μ₀) / T₀) / T₀) * v k * (a + (ε k - μ₀) * b))) ∂m
      = -(a * transportIntegral Sig μ₀ T₀ n + b * transportIntegral Sig μ₀ T₀ (n + 1)) := by
  have mφ : ∀ j : ℕ, Measurable fun E => (E - μ₀) ^ j * (fermiWeight ((E - μ₀) / T₀) / T₀) := by
    intro j
    have := continuous_fermiWeight.measurable
    fun_prop
  have h0 := h.integral_eq (mφ n) (integrable_transportIntegrand h.measurable hg μ₀ hT0 n)
  have h1 := h.integral_eq (mφ (n + 1))
    (integrable_transportIntegrand h.measurable hg μ₀ hT0 (n + 1))
  have e : (fun k => (ε k - μ₀) ^ n * (v k * (-τ (ε k)
        * (fermiWeight ((ε k - μ₀) / T₀) / T₀) * v k * (a + (ε k - μ₀) * b))))
      = fun k => -(a / 2) * ((ε k - μ₀) ^ n * (fermiWeight ((ε k - μ₀) / T₀) / T₀)
          * (2 * v k ^ 2 * τ (ε k)))
        + -(b / 2) * ((ε k - μ₀) ^ (n + 1) * (fermiWeight ((ε k - μ₀) / T₀) / T₀)
          * (2 * v k ^ 2 * τ (ε k))) := by
    funext k
    ring
  rw [e]
  refine ⟨(h0.1.const_mul _).add (h1.1.const_mul _), ?_⟩
  rw [integral_add (h0.1.const_mul _) (h1.1.const_mul _), integral_const_mul, integral_const_mul,
    h0.2, h1.2, ← transportIntegral_eq Sig μ₀ hT0, ← transportIntegral_eq Sig μ₀ hT0]
  ring

/-- **The charge current** `j = e² K₀ ℰ + (e K₁/T) ∂ₓT` with `ℰ = E + ∂ₓμ/e`. -/
theorem charge_current_eq (hħ : ħ ≠ 0) (he : e ≠ 0) (hτ : ∀ E, 0 < τ E)
    (hμ : HasDerivAt μ μ' 0) (hT : HasDerivAt T T' 0) (hT0 : 0 < T 0)
    (hε : ∀ k, HasLineDerivAt ℝ ε (ħ * v k) k ex) (h : IsTransportFunction m ε v τ Sig)
    (hgr : ∃ (C : ℝ) (p : ℕ), ∀ x, |Sig x| ≤ C * (1 + |x|) ^ p)
    (hg : SolvesLinearizedBoltzmann e ħ ex ε v τ μ T E g) :
    currentDensity (-e) m v g
      = electricConductivity e Sig (μ 0) (T 0) * (E + μ' / e)
        + e * transportIntegral Sig (μ 0) (T 0) 1 / T 0 * T' := by
  have sol := (solvesLinearizedBoltzmann_iff hħ (fun E => (hτ E).ne') hμ hT hT0 hε).1 hg
  have mo := (moment_deviation h hgr (μ₀ := μ 0) hT0 (e * E + μ') (T' / T 0) 0).2
  simp only [pow_zero, one_mul, zero_add] at mo
  have e1 : (fun k => g k • v k) = fun k => v k * (-τ (ε k)
      * (fermiWeight ((ε k - μ 0) / T 0) / T 0) * v k
      * (e * E + μ' + (ε k - μ 0) * (T' / T 0))) := by
    funext k
    rw [sol, smul_eq_mul]
    ring
  rw [currentDensity, e1, smul_eq_mul, electricConductivity,
    show 2 * -e = -e * 2 by ring, mul_assoc, mo]
  field_simp

/-- **The heat current** `j_q = -e K₁ ℰ - (K₂/T) ∂ₓT`. -/
theorem heat_current_eq (hħ : ħ ≠ 0) (he : e ≠ 0) (hτ : ∀ E, 0 < τ E)
    (hμ : HasDerivAt μ μ' 0) (hT : HasDerivAt T T' 0) (hT0 : 0 < T 0)
    (hε : ∀ k, HasLineDerivAt ℝ ε (ħ * v k) k ex) (h : IsTransportFunction m ε v τ Sig)
    (hgr : ∃ (C : ℝ) (p : ℕ), ∀ x, |Sig x| ≤ C * (1 + |x|) ^ p)
    (hg : SolvesLinearizedBoltzmann e ħ ex ε v τ μ T E g) :
    heatCurrent m ε v (μ 0) g
      = -(e * transportIntegral Sig (μ 0) (T 0) 1) * (E + μ' / e)
        - transportIntegral Sig (μ 0) (T 0) 2 / T 0 * T' := by
  have sol := (solvesLinearizedBoltzmann_iff hħ (fun E => (hτ E).ne') hμ hT hT0 hε).1 hg
  have mo := (moment_deviation h hgr (μ₀ := μ 0) hT0 (e * E + μ') (T' / T 0) 1).2
  simp only [pow_one, Nat.reduceAdd] at mo
  have e1 : (fun k => (ε k - μ 0) * (v k * g k)) = fun k => (ε k - μ 0) * (v k * (-τ (ε k)
      * (fermiWeight ((ε k - μ 0) / T 0) / T 0) * v k
      * (e * E + μ' + (ε k - μ 0) * (T' / T 0)))) := by
    funext k
    rw [sol]
    ring
  rw [heatCurrent, e1, mo]
  field_simp
  ring

/-- **The thermopower**: there is no charge current exactly if `ℰ = S ∂ₓT`. -/
theorem zero_current_iff {μ₀ T₀ ℰ : ℝ} (he : e ≠ 0) (hT0 : T₀ ≠ 0)
    (hK : transportIntegral Sig μ₀ T₀ 0 ≠ 0) :
    electricConductivity e Sig μ₀ T₀ * ℰ + e * transportIntegral Sig μ₀ T₀ 1 / T₀ * T' = 0
      ↔ ℰ = thermopower e Sig μ₀ T₀ * T' := by
  have eq : electricConductivity e Sig μ₀ T₀ * ℰ + e * transportIntegral Sig μ₀ T₀ 1 / T₀ * T'
      = electricConductivity e Sig μ₀ T₀ * (ℰ - thermopower e Sig μ₀ T₀ * T') := by
    rw [electricConductivity, thermopower]
    field_simp
    ring
  have ne : electricConductivity e Sig μ₀ T₀ ≠ 0 := mul_ne_zero (pow_ne_zero 2 he) hK
  rw [eq, mul_eq_zero, or_iff_right ne, sub_eq_zero]

/-- **The heat conductivity**: without charge current the heat current is `-κ ∂ₓT`. -/
theorem heat_current_zero_current {μ₀ T₀ : ℝ} (he : e ≠ 0) (hT0 : T₀ ≠ 0)
    (hK : transportIntegral Sig μ₀ T₀ 0 ≠ 0) :
    -(e * transportIntegral Sig μ₀ T₀ 1) * (thermopower e Sig μ₀ T₀ * T')
        - transportIntegral Sig μ₀ T₀ 2 / T₀ * T'
      = -heatConductivity Sig μ₀ T₀ * T' := by
  rw [thermopower, heatConductivity]
  field_simp
  ring

/-- **The heat conductivity is not negative**, by the inequality of Cauchy and Schwarz. -/
theorem heatConductivity_nonneg (hm : Measurable Sig) (h0 : ∀ E, 0 ≤ Sig E)
    (hg : ∃ (C : ℝ) (p : ℕ), ∀ x, |Sig x| ≤ C * (1 + |x|) ^ p) (μ₀ : ℝ) {T₀ : ℝ}
    (hT : 0 < T₀) : 0 ≤ heatConductivity Sig μ₀ T₀ := by
  set K := transportIntegral Sig μ₀ T₀ with hK
  have int : ∀ n : ℕ, Integrable fun E =>
      (E - μ₀) ^ n * (fermiWeight ((E - μ₀) / T₀) / T₀) * Sig E :=
    integrable_transportIntegrand hm hg μ₀ hT
  have square : ∀ c : ℝ, 0 ≤ K 2 - 2 * c * K 1 + c ^ 2 * K 0 := by
    intro c
    have e : K 2 - 2 * c * K 1 + c ^ 2 * K 0
        = ∫ E, (E - μ₀ - c) ^ 2 * (fermiWeight ((E - μ₀) / T₀) / T₀) * Sig E := by
      have expand : ∀ E, (E - μ₀ - c) ^ 2 * (fermiWeight ((E - μ₀) / T₀) / T₀) * Sig E
          = (E - μ₀) ^ 2 * (fermiWeight ((E - μ₀) / T₀) / T₀) * Sig E
            - 2 * c * ((E - μ₀) ^ 1 * (fermiWeight ((E - μ₀) / T₀) / T₀) * Sig E)
            + c ^ 2 * ((E - μ₀) ^ 0 * (fermiWeight ((E - μ₀) / T₀) / T₀) * Sig E) := by
        intro E
        ring
      simp only [expand]
      rw [integral_add, integral_sub, integral_const_mul, integral_const_mul,
        ← transportIntegral_eq Sig μ₀ hT, ← transportIntegral_eq Sig μ₀ hT,
        ← transportIntegral_eq Sig μ₀ hT, ← hK]
      · exact int 2
      · exact (int 1).const_mul _
      · exact (int 2).sub ((int 1).const_mul _)
      · exact (int 0).const_mul _
    rw [e]
    exact integral_nonneg fun E => mul_nonneg
      (mul_nonneg (sq_nonneg _) (div_nonneg (fermiWeight_pos _).le hT.le)) (h0 E)
  refine div_nonneg ?_ hT.le
  rw [← hK]
  rcases eq_or_ne (K 0) 0 with h | h
  · have := square 0
    rw [h, div_zero]
    simpa using this
  · have s := square (K 1 / K 0)
    have e : K 2 - 2 * (K 1 / K 0) * K 1 + (K 1 / K 0) ^ 2 * K 0 = K 2 - K 1 ^ 2 / K 0 := by
      field_simp
      ring
    rwa [e] at s

end PhysicsMath.CondensedMatter.ElectronTransport
