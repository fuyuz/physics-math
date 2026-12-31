module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.FermiDifferences

/-!
# Tunnelling between two conductors

Two conductors separated by a thin insulator, with the voltage `V` between them. With a matrix
element that does not depend on the energy, the golden rule for the two directions gives the current

`I = g ∫ N(E) (f((E - eV)/T) - f(E/T)) dE`,

where `N` is the product of the densities of states, in units of its value that is absorbed in `g`;
`k_B = 1`. For constant densities of states, `N = 1`, this is `g eV` at every temperature: **Ohm's
law**. If the density of states of one side depends on the energy, then at `T = 0`

`I = g ∫₀^{eV} N(E) dE`, `dI/dV = g e N(eV)`:

the conductance at the voltage `V` measures the density of states at the energy `eV`, the principle
of tunnelling spectroscopy with a microscope.

## Physical assumptions
- **Tunnelling at the rate of the golden rule** between two conductors in equilibrium with chemical
  potentials that differ by `eV`; the matrix element does not depend on the energy or on the
  voltage; independent electrons: inputs. The constant `g` contains the charge and the matrix
  element.

## Main definitions
- `tunnelCurrent`, `tunnelCurrentZero`

## Main results
- `tunnelCurrent_const`: Ohm's law, also with two different temperatures
- `tendsto_tunnelCurrent`: the limit `T → 0`
- `hasDerivAt_tunnelCurrentZero`: **`dI/dV = g e N(eV)`**

## Not covered
The energy dependence of the barrier's transmission, the voltage dependence of `N`, inelastic
tunnelling, superconductors.

## References
- J. Bardeen, *Tunnelling from a Many-Particle Point of View*, Phys. Rev. Lett. **6**, 57 (1961),
  doi 10.1103/PhysRevLett.6.57
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.TunnelJunctions

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology

/-- **The tunnelling current** `g ∫ N(E) (f((E - eV)/T_L) - f(E/T_R)) dE`, with the temperatures
`T_L`, `T_R` of the two sides. It is meant for `N` for which the integral exists. -/
noncomputable def tunnelCurrent (g e : ℝ) (N : ℝ → ℝ) (TL TR V : ℝ) : ℝ :=
  g * ∫ E, N E * (fermi ((E - e * V) / TL) - fermi (E / TR))

/-- The current at zero temperature, `g ∫₀^{eV} N(E) dE`. -/
noncomputable def tunnelCurrentZero (g e : ℝ) (N : ℝ → ℝ) (V : ℝ) : ℝ :=
  g * ∫ E in (0 : ℝ)..e * V, N E

variable {g e V M TL TR T : ℝ} {N : ℝ → ℝ}

/-- **Ohm's law**: constant densities of states give the current `g eV` at every temperature. -/
theorem tunnelCurrent_const (g e V : ℝ) (hL : 0 < TL) (hR : 0 < TR) :
    tunnelCurrent g e 1 TL TR V = g * (e * V) := by
  have h := integral_fermi_sub (e * V) 0 hL hR
  simp only [sub_zero] at h
  simp only [tunnelCurrent, Pi.one_apply, one_mul, h]

/-- The difference of the two occupations at `T = 0`, integrated against `N`. -/
private theorem integral_mul_step (hN : ∀ a b, IntervalIntegrable N volume a b) (b : ℝ) :
    Integrable (fun E => N E * ((if E - b ≤ 0 then 1 else 0) - if E ≤ 0 then 1 else 0)) ∧
      ∫ E, N E * ((if E - b ≤ 0 then 1 else 0) - if E ≤ 0 then 1 else 0)
        = ∫ E in (0 : ℝ)..b, N E := by
  have e : (fun E => N E * ((if E - b ≤ 0 then 1 else 0) - if E ≤ 0 then 1 else 0))
      = fun E => (Ioc 0 b).indicator N E - (Ioc b 0).indicator N E := by
    funext E
    simp only [indicator_apply, mem_Ioc, sub_nonpos]
    by_cases h0 : E ≤ 0 <;> by_cases hb : E ≤ b <;> simp [h0, hb, not_lt.2, lt_of_not_ge]
  have i1 := (hN 0 b).1.integrable_indicator measurableSet_Ioc
  have i2 := (hN 0 b).2.integrable_indicator measurableSet_Ioc
  rw [e]
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioc]
  rfl

/-- **The limit of low temperature**: for a bounded density of states the current tends to
`g ∫₀^{eV} N`. -/
theorem tendsto_tunnelCurrent (g e V : ℝ) (hm : Measurable N) (hM : ∀ E, |N E| ≤ M) :
    Tendsto (fun T => tunnelCurrent g e N T T V) (𝓝[>] 0) (𝓝 (tunnelCurrentZero g e N V)) := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have interval : ∀ a b, IntervalIntegrable N volume a b := fun a b =>
    (intervalIntegrable_const (c := M)).mono_fun' hm.aestronglyMeasurable
      (ae_of_all _ fun E => (norm_eq_abs _).trans_le (hM E))
  set C := ∫ x : ℝ, exp (-|x|) with hC
  have expint : Integrable fun x : ℝ => exp (-|x|) := by
    simpa using integrable_one_add_abs_pow_mul_exp 0
  have bound : ∀ T, 0 < T →
      ‖tunnelCurrent g e N T T V - tunnelCurrentZero g e N V‖ ≤ |g| * (M * (2 * (T * C))) := by
    intro T hT
    obtain ⟨step, value⟩ := integral_mul_step interval (e * V)
    have scaled : ∀ c : ℝ, Integrable (fun E => exp (-|(E - c) / T|)) ∧
        ∫ E, exp (-|(E - c) / T|) = T * C := by
      intro c
      have h1 := (expint.comp_div hT.ne').comp_sub_right c
      refine ⟨h1, ?_⟩
      rw [integral_sub_right_eq_self (fun E => exp (-|E / T|)) c,
        Measure.integral_comp_div (fun x => exp (-|x|)) T, abs_of_pos hT, smul_eq_mul]
    have full : Integrable fun E => N E * (fermi ((E - e * V) / T) - fermi (E / T)) := by
      have h := integrable_fermi_sub (e * V) 0 hT hT
      simp only [sub_zero] at h
      exact h.bdd_mul hm.aestronglyMeasurable (ae_of_all _ fun E => (norm_eq_abs _).trans_le
        (hM E))
    have split : ∀ E, N E * (fermi ((E - e * V) / T) - fermi (E / T))
        - N E * ((if E - e * V ≤ 0 then 1 else 0) - if E ≤ 0 then 1 else 0)
          = N E * (fermiStepDefect ((E - e * V) / T) - fermiStepDefect ((E - 0) / T)) := by
      intro E
      have s : ∀ x : ℝ, x / T ≤ 0 ↔ x ≤ 0 := fun x => by
        rw [div_le_iff₀ hT, zero_mul]
      simp only [fermiStepDefect, sub_zero, s]
      ring
    have le : ‖∫ E, N E * (fermiStepDefect ((E - e * V) / T) - fermiStepDefect ((E - 0) / T))‖
        ≤ ∫ E, M * (exp (-|(E - e * V) / T|) + exp (-|(E - 0) / T|)) := by
      refine norm_integral_le_of_norm_le (((scaled _).1.add (scaled _).1).const_mul M)
        (ae_of_all _ fun E => ?_)
      rw [norm_mul, norm_eq_abs, norm_eq_abs]
      exact mul_le_mul (hM E) ((abs_sub _ _).trans
        (add_le_add (abs_fermiStepDefect_le _) (abs_fermiStepDefect_le _))) (abs_nonneg _) M0
    rw [integral_const_mul, integral_add (scaled _).1 (scaled _).1, (scaled _).2,
      (scaled _).2, ← two_mul] at le
    rw [tunnelCurrent, tunnelCurrentZero, ← value, ← mul_sub, ← integral_sub full step,
      norm_mul, norm_eq_abs g]
    simp only [split]
    exact mul_le_mul_of_nonneg_left le (abs_nonneg g)
  have zero : Tendsto (fun T : ℝ => |g| * (M * (2 * (T * C)))) (𝓝[>] 0) (𝓝 0) := by
    have := ((((continuous_mul_const C).const_mul 2).const_mul M).const_mul |g|).tendsto 0
    simp only [zero_mul, mul_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) (eventually_mem_nhdsWithin.mono bound) zero)

/-- **Tunnelling spectroscopy**: at `T = 0` the conductance is `dI/dV = g e N(eV)`. -/
theorem hasDerivAt_tunnelCurrentZero (g e : ℝ) (hN : ∀ a b, IntervalIntegrable N volume a b)
    (hc : ContinuousAt N (e * V)) :
    HasDerivAt (tunnelCurrentZero g e N) (g * e * N (e * V)) V := by
  have hm : StronglyMeasurableAtFilter N (𝓝 (e * V)) :=
    ⟨Ioc (e * V - 1) (e * V + 1), Ioc_mem_nhds (by linarith) (by linarith),
      (hN _ _).1.aestronglyMeasurable⟩
  have h := (intervalIntegral.integral_hasDerivAt_right (hN 0 (e * V)) hm hc).comp V
    ((hasDerivAt_id V).const_mul e)
  exact (h.const_mul g).congr_deriv (by ring)

end PhysicsMath.CondensedMatter.TunnelJunctions
