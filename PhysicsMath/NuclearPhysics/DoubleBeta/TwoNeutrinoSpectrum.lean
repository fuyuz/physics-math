module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The spectrum of the two electrons in double beta decay with two neutrinos

Two neutrons of a nucleus decay at once, with two electrons and two antineutrinos. Let `T₁`, `T₂`
be the kinetic energies of the electrons and `Q` the released energy, in units of the electron mass.
In the approximation of Primakoff and Rosen the phase space of an electron, with its Coulomb factor,
is `(T + 1)² dT`, that of a neutrino of energy `w` is `w² dw`. **The sum `K = T₁ + T₂` then has the
spectrum**

`K (K⁴ + 10K³ + 40K² + 60K + 30) (Q - K)⁵ / 900`

up to a constant factor. It vanishes like `(Q - K)⁵` at the end. Without neutrinos the electrons
carry all the energy, `K = Q`: this is how the two decays are told apart.

## Physical assumptions
- Fermi's golden rule with a matrix element that does not depend on the energies of the leptons:
  the rate is the integral of the densities of states of the four leptons, with the total energy
  fixed. Input.
- **Input, an approximation**: `p E F(E) ≈ E²` for each electron, with `E = T + 1` and the Coulomb
  factor `F` (Primakoff and Rosen).
- Massless neutrinos and an infinitely heavy nucleus.

## Main definitions
- `doubleBetaRate Q S`: the rate with `T₁ + T₂ ∈ S`
- `twoNeutrinoSpectrum Q K`

## Main results
- `doubleBetaRate_eq`: the spectrum
- `tendsto_twoNeutrinoSpectrum_div`: the behaviour at the end

## Not covered
The exact Coulomb function, the nuclear matrix elements and their energy denominators, the angle
between the electrons, the spectrum of a single electron.

## References
- H. Primakoff, S. P. Rosen, *Double beta decay*, Rep. Prog. Phys. **22**, 121 (1959),
  doi 10.1088/0034-4885/22/1/305
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace PhysicsMath.NuclearPhysics

variable {Q K : ℝ}

/-- The **rate with `T₁ + T₂ ∈ S`**: the integral over the energies of the electrons and of one
neutrino; the other neutrino takes the rest `Q - T₁ - T₂ - w`. -/
noncomputable def doubleBetaRate (Q : ℝ) (S : Set ℝ) : ℝ :=
  ∫ T₁ in Ioi 0, ∫ T₂ in Ioi 0, (S ∩ Iio Q).indicator
    (fun _ => (T₁ + 1) ^ 2 * (T₂ + 1) ^ 2
      * ∫ w in (0 : ℝ)..(Q - (T₁ + T₂)), w ^ 2 * (Q - (T₁ + T₂) - w) ^ 2) (T₁ + T₂)

/-- The spectrum of the sum `K` of the kinetic energies of the electrons. -/
noncomputable def twoNeutrinoSpectrum (Q K : ℝ) : ℝ :=
  K * (K ^ 4 + 10 * K ^ 3 + 40 * K ^ 2 + 60 * K + 30) * (Q - K) ^ 5 / 900

/-- The integral over the energies of the neutrinos. -/
private theorem integral_neutrinos (L : ℝ) : ∫ w in (0 : ℝ)..L, w ^ 2 * (L - w) ^ 2
    = L ^ 5 / 30 := by
  have h : ∀ w : ℝ, HasDerivAt (fun w => L ^ 2 * w ^ 3 / 3 - L * w ^ 4 / 2 + w ^ 5 / 5)
      (w ^ 2 * (L - w) ^ 2) w := by
    intro w
    refine (((((hasDerivAt_pow 3 w).const_mul (L ^ 2)).div_const 3).sub
      (((hasDerivAt_pow 4 w).const_mul L).div_const 2)).add
        ((hasDerivAt_pow 5 w).div_const 5)).congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => h w)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The integral over the division of the energy `K` between the electrons. -/
private theorem integral_electrons (K : ℝ) :
    ∫ t in (0 : ℝ)..K, (t + 1) ^ 2 * (K - t + 1) ^ 2
      = K * (K ^ 4 + 10 * K ^ 3 + 40 * K ^ 2 + 60 * K + 30) / 30 := by
  have h : ∀ t : ℝ, HasDerivAt (fun t => (K + 2) ^ 2 * (t + 1) ^ 3 / 3
      - (K + 2) * (t + 1) ^ 4 / 2 + (t + 1) ^ 5 / 5) ((t + 1) ^ 2 * (K - t + 1) ^ 2) t := by
    intro t
    have hu : ∀ n : ℕ, HasDerivAt (fun t : ℝ => (t + 1) ^ n) (n * (t + 1) ^ (n - 1)) t :=
      fun n => (((hasDerivAt_id t).add_const 1).fun_pow n).congr_deriv (by simp)
    refine (((((hu 3).const_mul ((K + 2) ^ 2)).div_const 3).sub
      (((hu 4).const_mul (K + 2)).div_const 2)).add ((hu 5).div_const 5)).congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The integrand over the triangle `0 < s < K < Q` is integrable. -/
private theorem integrable_triangle {a h : ℝ → ℝ} {C : ℝ} (ha : Continuous a)
    (hm : Measurable h) (hC : ∀ K, 0 ≤ K → ‖h K‖ ≤ C) (hQ : ∀ K, Q ≤ K → h K = 0) :
    Integrable (Function.uncurry fun s K => (Ioi s).indicator (fun K => a s * a (K - s) * h K) K)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  set F : ℝ → ℝ → ℝ := fun s K => (Ioi s).indicator (fun K => a s * a (K - s) * h K) K with hF
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Q)).exists_bound_of_continuousOn
    ha.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 le_rfl)
  have hmeas : Measurable (Function.uncurry F) := by
    have e : Function.uncurry F = {p : ℝ × ℝ | p.1 < p.2}.indicator
        (fun p => a p.1 * a (p.2 - p.1) * h p.2) := by
      funext p
      rfl
    rw [e]
    refine Measurable.indicator ?_ (measurableSet_lt measurable_fst measurable_snd)
    exact ((ha.measurable.comp measurable_fst).mul
      (ha.measurable.comp (measurable_snd.sub measurable_fst))).mul (hm.comp measurable_snd)
  rw [Measure.prod_restrict]
  refine IntegrableOn.of_forall_sdiff_eq_zero (s := Ioo 0 Q ×ˢ Ioo 0 Q) ?_
    (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp => ?_
  · refine Measure.integrableOn_of_bounded (M := M * M * C) ?_ hmeas.aestronglyMeasurable ?_
    · rw [Measure.prod_prod, Real.volume_Ioo]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).2
        (ae_of_all _ fun p hp => ?_)
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, (h1.trans h2).le⟩)
      simp only [Function.uncurry, hF]
      rw [norm_indicator_eq_indicator_norm]
      refine indicator_apply_le' (fun hlt => ?_) (fun _ => by positivity)
      have hlt' : p.1 < p.2 := hlt
      rw [norm_mul, norm_mul]
      gcongr
      exacts [hM _ ⟨h1.le, h2.le⟩, hM _ ⟨(sub_pos.2 hlt').le, by linarith⟩, hC _ h3.le]
  · obtain ⟨⟨h1, h2⟩, hn⟩ := hp
    simp only [Function.uncurry, hF]
    refine indicator_apply_eq_zero.2 fun hlt => ?_
    have hlt' : p.1 < p.2 := hlt
    have : Q ≤ p.2 := by
      by_contra hc
      push Not at hc
      exact hn ⟨⟨h1, hlt'.trans hc⟩, ⟨h2, hc⟩⟩
    rw [hQ _ this, mul_zero]

/-- **The integral over two energies by their sum**: for a continuous density `a` and a weight
`h` of the sum that is bounded and vanishes above `Q`. -/
private theorem integral_integral_add {a h : ℝ → ℝ} {C : ℝ} (ha : Continuous a)
    (hm : Measurable h) (hC : ∀ K, 0 ≤ K → ‖h K‖ ≤ C) (hQ : ∀ K, Q ≤ K → h K = 0) :
    ∫ s in Ioi 0, ∫ t in Ioi 0, a s * a t * h (s + t)
      = ∫ K in Ioi 0, h K * ∫ s in (0 : ℝ)..K, a s * a (K - s) := by
  set F : ℝ → ℝ → ℝ := fun s K => (Ioi s).indicator (fun K => a s * a (K - s) * h K) K with hF
  have hinner : ∀ s ∈ Ioi (0 : ℝ), ∫ t in Ioi 0, a s * a t * h (s + t)
      = ∫ K in Ioi 0, F s K := by
    intro s hs
    rw [hF]
    simp only
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right (le_of_lt hs)]
    have e := (measurePreserving_add_left volume s).setIntegral_preimage_emb
      (Homeomorph.addLeft s).measurableEmbedding (fun K => a s * a (K - s) * h K) (Ioi s)
    rw [preimage_const_add_Ioi, sub_self] at e
    rw [← e]
    simp only [add_sub_cancel_left]
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    integrable_triangle ha hm hC hQ
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun K hK => ?_
  have e : (fun s => F s K) = (Iio K).indicator (fun s => a s * a (K - s) * h K) := by
    funext s
    rfl
  simp only [e]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_of_lt hK),
    intervalIntegral.integral_mul_const, mul_comm]

/-- **The spectrum of the sum of the energies of the electrons** (Primakoff and Rosen). -/
theorem doubleBetaRate_eq (Q : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    doubleBetaRate Q S = ∫ K in S ∩ Ioo 0 Q, twoNeutrinoSpectrum Q K := by
  set h : ℝ → ℝ := (S ∩ Iio Q).indicator (fun K => (Q - K) ^ 5 / 30) with hh
  have e : ∀ s t : ℝ, (S ∩ Iio Q).indicator
      (fun _ => (s + 1) ^ 2 * (t + 1) ^ 2
        * ∫ w in (0 : ℝ)..(Q - (s + t)), w ^ 2 * (Q - (s + t) - w) ^ 2) (s + t)
      = (s + 1) ^ 2 * (t + 1) ^ 2 * h (s + t) := by
    intro s t
    rw [integral_neutrinos, hh]
    by_cases hm : s + t ∈ S ∩ Iio Q
    · rw [indicator_of_mem hm, indicator_of_mem hm]
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, mul_zero]
  have hm : Measurable h :=
    (by fun_prop : Measurable fun K : ℝ => (Q - K) ^ 5 / 30).indicator (hS.inter measurableSet_Iio)
  have hC : ∀ K, 0 ≤ K → ‖h K‖ ≤ |Q| ^ 5 / 30 := by
    intro K hK
    rw [hh, norm_indicator_eq_indicator_norm]
    refine indicator_apply_le' (fun hm => ?_) (fun _ => by positivity)
    have h1 : 0 ≤ Q - K := (sub_pos.2 hm.2).le
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact (sub_le_self _ hK).trans (le_abs_self Q)
  have hQ : ∀ K, Q ≤ K → h K = 0 := fun K hK =>
    indicator_of_notMem (show K ∉ S ∩ Iio Q from fun hm => hm.2.not_ge hK) _
  rw [doubleBetaRate]
  simp only [e]
  rw [integral_integral_add (a := fun s => (s + 1) ^ 2) (by fun_prop) hm hC hQ]
  have e2 : ∀ K, h K * ∫ s in (0 : ℝ)..K, (s + 1) ^ 2 * (K - s + 1) ^ 2
      = (S ∩ Iio Q).indicator (twoNeutrinoSpectrum Q) K := by
    intro K
    rw [integral_electrons, hh]
    by_cases hm : K ∈ S ∩ Iio Q
    · rw [indicator_of_mem hm, indicator_of_mem hm, twoNeutrinoSpectrum]
      ring
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, zero_mul]
  simp only [e2]
  rw [setIntegral_indicator (hS.inter measurableSet_Iio)]
  congr 2
  ext K
  simp only [mem_inter_iff, mem_Ioi, mem_Iio, mem_Ioo]
  tauto

/-- **At the end of the spectrum** it vanishes like `(Q - K)⁵`. -/
theorem tendsto_twoNeutrinoSpectrum_div (Q : ℝ) :
    Tendsto (fun K => twoNeutrinoSpectrum Q K / (Q - K) ^ 5) (𝓝[<] Q)
      (𝓝 (Q * (Q ^ 4 + 10 * Q ^ 3 + 40 * Q ^ 2 + 60 * Q + 30) / 900)) := by
  have h : Tendsto (fun K : ℝ => K * (K ^ 4 + 10 * K ^ 3 + 40 * K ^ 2 + 60 * K + 30) / 900)
      (𝓝[<] Q) (𝓝 (Q * (Q ^ 4 + 10 * Q ^ 3 + 40 * Q ^ 2 + 60 * Q + 30) / 900)) :=
    (by fun_prop : Continuous fun K : ℝ =>
      K * (K ^ 4 + 10 * K ^ 3 + 40 * K ^ 2 + 60 * K + 30) / 900).continuousWithinAt
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with K hK
  have : Q - K ≠ 0 := (sub_pos.2 hK).ne'
  rw [twoNeutrinoSpectrum]
  field_simp

end PhysicsMath.NuclearPhysics
