module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PhysicsMath.CondensedMatter.ElectronTransport.Heat
public import PhysicsMath.Mathematics.Sommerfeld

/-!
# The law of Wiedemann and Franz

For a degenerate gas of electrons the ratio of the heat conductivity to the electric conductivity
is, whatever the transport function `Σ` of the metal is,

`κ/(σT) → π²/(3e²)` for `T → 0` (**Lorenz's number**),

and the thermopower is given by **Mott's formula** `S/T → -(π²/3e) Σ'(μ)/Σ(μ)`. For a dilute
classical gas of electrons with `Σ ∝ ε^{r + 3/2}` (relaxation time `∝ ε^r`) the ratio is
`(r + 5/2)/e²` instead: it depends on the mechanism of scattering.

## Physical assumptions
Those of `Heat.lean`. For the classical gas, `-f'` is replaced by its limit for a dilute gas,
`e^{-(ε-μ)/T}/T`.

## Main results
- `tendsto_wiedemann_franz`
- `tendsto_thermopower_div`
- `classical_lorenz_ratio`

## References
- R. Franz, G. Wiedemann, *Ueber die Wärme-Leitungsfähigkeit der Metalle*, Ann. Phys. **165**,
  497 (1853)
- A. Sommerfeld, *Zur Elektronentheorie der Metalle auf Grund der Fermischen Statistik*, Z. Phys.
  **47**, 1 (1928)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 2 and 13
-/

@[expose] public section

open MeasureTheory Set Filter Real
open PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.ElectronTransport

variable {Sig : ℝ → ℝ} {μ e : ℝ}

/-- **The law of Wiedemann and Franz**: `κ/(σT) → π²/(3e²)` for `T → 0`, for every transport
function that is continuous and positive at the chemical potential. -/
theorem tendsto_wiedemann_franz (he : e ≠ 0) (hm : Measurable Sig)
    (hg : ∃ (C : ℝ) (p : ℕ), ∀ x, |Sig x| ≤ C * (1 + |x|) ^ p) (hc : ContinuousAt Sig μ)
    (hpos : 0 < Sig μ) :
    Tendsto (fun T => heatConductivity Sig μ T / (electricConductivity e Sig μ T * T))
      (𝓝[>] 0) (𝓝 (π ^ 2 / (3 * e ^ 2))) := by
  have moment : ∀ (j : ℕ) {c : ℝ}, ∫ x, x ^ j * fermiWeight x = c →
      Tendsto (fun T => thermalMoment Sig j μ T) (𝓝[>] 0) (𝓝 (Sig μ * c)) := fun j c h =>
    h ▸ tendsto_thermalMoment (μ := fun _ => μ) (T := id) hm hg tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hc j
  have M0 := moment 0 (c := 1) (by simpa using integral_fermiWeight)
  have M1 := moment 1 (c := 0) (by simpa using integral_id_mul_fermiWeight)
  have M2 := moment 2 integral_sq_mul_fermiWeight
  rw [mul_one] at M0
  rw [mul_zero] at M1
  have lim := (M2.sub ((M1.pow 2).div M0 hpos.ne')).div (M0.const_mul (e ^ 2))
    (mul_ne_zero (pow_ne_zero 2 he) hpos.ne')
  have value : (Sig μ * (π ^ 2 / 3) - 0 ^ 2 / Sig μ) / (e ^ 2 * Sig μ)
      = π ^ 2 / (3 * e ^ 2) := by
    have := hpos.ne'
    rw [zero_pow two_ne_zero, zero_div, sub_zero]
    field_simp
  rw [value] at lim
  refine lim.congr' (eventually_mem_nhdsWithin.mono fun T (hT : 0 < T) => ?_)
  have h2 : transportIntegral Sig μ T 2 - transportIntegral Sig μ T 1 ^ 2
        / transportIntegral Sig μ T 0
      = T ^ 2 * (thermalMoment Sig 2 μ T
        - thermalMoment Sig 1 μ T ^ 2 / thermalMoment Sig 0 μ T) := by
    simp only [transportIntegral, pow_zero, one_mul, pow_one]
    ring
  have h0 : transportIntegral Sig μ T 0 = thermalMoment Sig 0 μ T := by
    simp [transportIntegral]
  simp only [Pi.div_apply]
  rw [heatConductivity, electricConductivity, h2, h0]
  have := hT.ne'
  field_simp

/-- **Mott's formula**: `S/T → -(π²/3e) Σ'(μ)/Σ(μ)` for `T → 0`. -/
theorem tendsto_thermopower_div (hg : IsCutoffGrowth Sig) {Sig' : ℝ} (hd : HasDerivAt Sig Sig' μ)
    (hpos : 0 < Sig μ) (e : ℝ) :
    Tendsto (fun T => thermopower e Sig μ T / T) (𝓝[>] 0)
      (𝓝 (-(π ^ 2 / (3 * e)) * (Sig' / Sig μ))) := by
  have num := tendsto_thermalMoment_one_div hg hd
  have den : Tendsto (fun T => thermalMoment Sig 0 μ T) (𝓝[>] 0) (𝓝 (Sig μ)) := by
    have h := tendsto_thermalMoment (l := 𝓝[>] (0 : ℝ)) (μ := fun _ => μ) (T := id)
      hg.measurable hg.growth tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hd.continuousAt 0
    simpa [integral_fermiWeight] using h
  have h := (num.div den hpos.ne').const_mul (-e⁻¹)
  have value : -e⁻¹ * (π ^ 2 / 3 * Sig' / Sig μ) = -(π ^ 2 / (3 * e)) * (Sig' / Sig μ) := by
    ring
  rw [value] at h
  refine h.congr' (eventually_mem_nhdsWithin.mono fun T (hT : 0 < T) => ?_)
  have := hT.ne'
  simp only [Pi.div_apply]
  rw [thermopower, transportIntegral, transportIntegral, pow_one, pow_zero, one_mul]
  ring_nf
  field_simp

/-! ### The classical gas -/

/-- The kinetic integrals of a dilute classical gas, `∫ (E - μ)ⁿ (e^{-(E-μ)/T}/T) Σ(E) dE`. -/
noncomputable def classicalTransportIntegral (Sig : ℝ → ℝ) (μ T : ℝ) (n : ℕ) : ℝ :=
  ∫ E, (E - μ) ^ n * (exp (-((E - μ) / T)) / T) * Sig E

private theorem integral_rpow_mul_exp_div {s T : ℝ} (hs : 0 < s + 1) (hT : 0 < T) :
    IntegrableOn (fun E => E ^ s * exp (-(E / T))) (Ioi 0) ∧
      ∫ E in Ioi (0 : ℝ), E ^ s * exp (-(E / T)) = T ^ (s + 1) * Gamma (s + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi hs (inv_pos.2 hT)
  simp only [add_sub_cancel_right, inv_mul_eq_div, one_div, inv_inv] at h
  refine ⟨?_, h⟩
  by_contra hc
  rw [integral_undef hc] at h
  exact (mul_pos (rpow_pos_of_pos hT _) (Gamma_pos_of_pos hs)).ne h

/-- **The classical ratio**: for `Σ = c E^{r + 3/2}` (a relaxation time `∝ E^r`) the ratio
`κ/(σT)` of a dilute classical gas is `(r + 5/2)/e²` at every temperature. -/
theorem classical_lorenz_ratio {c r T : ℝ} (hc : 0 < c) (hr : -5 / 2 < r) (he : e ≠ 0)
    (hT : 0 < T) (μ : ℝ) :
    let K := classicalTransportIntegral
      ((Ioi 0).indicator fun E => c * E ^ (r + 3 / 2)) μ T
    (K 2 - K 1 ^ 2 / K 0) / T / (e ^ 2 * K 0 * T) = (r + 5 / 2) / e ^ 2 := by
  intro K
  set s := r + 3 / 2 with hs
  clear_value s
  have s1 : 0 < s + 1 := by
    rw [hs]
    linarith
  set A := exp (μ / T) * c / T with hA
  -- the integrals `∫ E^{s+j} e^{-E/T}`
  set M : ℕ → ℝ := fun j => T ^ (s + j + 1) * Gamma (s + j + 1) with hM
  have mom : ∀ j : ℕ, IntegrableOn (fun E => E ^ (s + j) * exp (-(E / T))) (Ioi 0) ∧
      ∫ E in Ioi (0 : ℝ), E ^ (s + j) * exp (-(E / T)) = M j := fun j =>
    integral_rpow_mul_exp_div
      (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) hT
  have Krep : ∀ n, K n = A * ∫ E in Ioi (0 : ℝ), (E - μ) ^ n * (E ^ s * exp (-(E / T))) := by
    intro n
    have e1 : (fun E => (E - μ) ^ n * (exp (-((E - μ) / T)) / T)
          * (Ioi 0).indicator (fun E => c * E ^ s) E)
        = (Ioi 0).indicator fun E => A * ((E - μ) ^ n * (E ^ s * exp (-(E / T)))) := by
      funext E
      by_cases h : E ∈ Ioi (0 : ℝ)
      · have ex : exp (-((E - μ) / T)) = exp (μ / T) * exp (-(E / T)) := by
          rw [← exp_add]
          congr 1
          ring
        rw [indicator_of_mem h, indicator_of_mem h, ex, hA]
        ring
      · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
    simp only [K, classicalTransportIntegral, ← hs]
    rw [e1, integral_indicator measurableSet_Ioi, integral_const_mul]
  have power : ∀ (j : ℕ) (E : ℝ), 0 < E → E ^ j * E ^ s = E ^ (s + j) := fun j E hE => by
    rw [rpow_add hE, rpow_natCast, mul_comm]
  have K0 : K 0 = A * M 0 := by
    rw [Krep, ← (mom 0).2]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun E _ => by simp
  have K1 : K 1 = A * (M 1 - μ * M 0) := by
    rw [Krep, ← (mom 1).2, ← (mom 0).2, ← integral_const_mul μ,
      ← integral_sub (mom 1).1 ((mom 0).1.const_mul μ)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun E (hE : 0 < E) => ?_
    rw [← power 1 E hE, ← power 0 E hE]
    ring
  have K2 : K 2 = A * (M 2 - 2 * μ * M 1 + μ ^ 2 * M 0) := by
    have i1 := (mom 1).1.const_mul (2 * μ)
    have i0 := (mom 0).1.const_mul (μ ^ 2)
    have i2 : IntegrableOn (fun E => E ^ (s + (2 : ℕ)) * exp (-(E / T))
        - 2 * μ * (E ^ (s + (1 : ℕ)) * exp (-(E / T)))) (Ioi 0) := (mom 2).1.sub i1
    rw [Krep, ← (mom 2).2, ← (mom 1).2, ← (mom 0).2, ← integral_const_mul (2 * μ),
      ← integral_const_mul (μ ^ 2), ← integral_sub (mom 2).1 i1, ← integral_add i2 i0]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun E (hE : 0 < E) => ?_
    rw [← power 2 E hE, ← power 1 E hE, ← power 0 E hE]
    ring
  -- the recursion of the Gamma function
  have M1 : M 1 = T * (s + 1) * M 0 := by
    simp only [hM, Nat.cast_one, Nat.cast_zero, add_zero]
    rw [Gamma_add_one s1.ne', rpow_add_one hT.ne' (s + 1)]
    ring
  have M2 : M 2 = T * (s + 2) * M 1 := by
    have s2 : s + 1 + 1 ≠ 0 := by linarith
    simp only [hM, Nat.cast_one, Nat.cast_ofNat]
    rw [show s + 2 + 1 = s + 1 + 1 + 1 by ring, Gamma_add_one s2,
      rpow_add_one hT.ne' (s + 1 + 1)]
    ring
  have M0 : M 0 ≠ 0 := by
    simp only [hM, Nat.cast_zero, add_zero]
    exact (mul_pos (rpow_pos_of_pos hT _) (Gamma_pos_of_pos s1)).ne'
  have A0 : A ≠ 0 := (div_pos (mul_pos (exp_pos _) hc) hT).ne'
  have value : K 2 - K 1 ^ 2 / K 0 = A * M 0 * ((s + 1) * T ^ 2) := by
    rw [K0, K1, K2, M2, M1]
    field_simp
    ring
  have rs : r + 5 / 2 = s + 1 := by
    rw [hs]
    ring
  have := hT.ne'
  rw [value, K0, rs]
  field_simp

end PhysicsMath.CondensedMatter.ElectronTransport
