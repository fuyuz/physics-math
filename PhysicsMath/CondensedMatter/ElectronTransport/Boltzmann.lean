module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Boltzmann equation with a relaxation time

The distribution `f(k)` of the electrons of a homogeneous conductor in constant fields obeys
`∂f/∂t + k̇ · ∇_k f = -(f - f₀)/τ`. A stationary distribution is one whose derivative along the
characteristics, the solutions `Φ_s k` of the equation of motion for `k`, is `-(f - f₀)/τ`. There
is exactly one bounded stationary distribution, **Chambers' formula**

`f(k) = ∫₀^∞ (ds/τ) e^{-s/τ} f₀(Φ_{-s} k)`:

an electron that is now at `k` had its last collision the time `s` ago.

## Physical assumptions
Inputs that describe the model: the semiclassical equation of motion (which gives the flow `Φ`)
and the Boltzmann equation with one **relaxation time** `τ`, which drives `f` to a given
distribution `f₀`. Electrons do not interact otherwise. `v` is the velocity of the state `k`, and
there are two spin states.

## Main definitions
- `SolvesBoltzmann τ Φ f₀ f`, `chambers τ Φ f₀`, `driftFlow a`
- `stateMeasure d`: `dᵈk/(2π)ᵈ`; `carrierDensity`, `currentDensity`

## Main results
- `solvesBoltzmann_chambers`, `SolvesBoltzmann.eq_chambers`, `existsUnique_solvesBoltzmann`
- `solvesBoltzmann_iff_fderiv`: for differentiable `f` the usual form of the equation
- `chambers_mem_Icc`: `0 ≤ f₀ ≤ 1` implies `0 ≤ f ≤ 1`
- `integral_chambers_smul`: the current from the motion of the distribution `f₀`

## Not covered
Fields that depend on time or place, a collision integral instead of the relaxation time.

## References
- R. G. Chambers, *The Kinetic Formulation of Conduction Problems*, Proc. Phys. Soc. A **65**,
  458 (1952)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology

namespace PhysicsMath.CondensedMatter.ElectronTransport

variable {X : Type*} [TopologicalSpace X] {τ : ℝ} {Φ : Flow ℝ X} {f₀ f g : X → ℝ}

/-- `f` is a **stationary solution of the Boltzmann equation** with the relaxation time `τ`: along
every characteristic `s ↦ Φ_s k` its derivative is `-(f - f₀)/τ`. -/
def SolvesBoltzmann (τ : ℝ) (Φ : Flow ℝ X) (f₀ f : X → ℝ) : Prop :=
  ∀ k s, HasDerivAt (fun u => f (Φ u k)) (-(f (Φ s k) - f₀ (Φ s k)) / τ) s

/-- **Chambers' formula** `∫₀^∞ (ds/τ) e^{-s/τ} f₀(Φ_{-s} k)`. -/
noncomputable def chambers (τ : ℝ) (Φ : Flow ℝ X) (f₀ : X → ℝ) (k : X) : ℝ :=
  ∫ s in Ioi (0 : ℝ), exp (-s / τ) / τ * f₀ (Φ (-s) k)

/-- The weight `e^{-s/τ}/τ` of the time since the last collision. -/
theorem integrableOn_exp_div (hτ : 0 < τ) :
    IntegrableOn (fun s => exp (-s / τ) / τ) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 (inv_pos.2 hτ)) 0).div_const τ).congr
    (ae_of_all _ fun s => ?_)
  simp only [neg_mul, inv_mul_eq_div, neg_div]

/-- The time since the last collision has total probability one. -/
theorem integral_exp_div (hτ : 0 < τ) : ∫ s in Ioi (0 : ℝ), exp (-s / τ) / τ = 1 := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.2 (inv_pos.2 hτ)) 0
  rw [mul_zero, exp_zero] at h
  have e : (fun s => exp (-s / τ) / τ) = fun s => exp (-τ⁻¹ * s) / τ := by
    funext s
    rw [neg_mul, inv_mul_eq_div, neg_div]
  rw [e, integral_div, h, neg_div_neg_eq, one_div, inv_inv, div_self hτ.ne']

theorem integrableOn_mul_exp_div (hτ : 0 < τ) :
    IntegrableOn (fun s => s * (exp (-s / τ) / τ)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) one_pos
    (inv_pos.2 hτ)
  refine (h.div_const τ).congr (ae_of_all _ fun s => ?_)
  simp only [rpow_one, neg_mul, inv_mul_eq_div, neg_div]
  ring

/-- The mean time since the last collision is `τ`. -/
theorem integral_mul_exp_div (hτ : 0 < τ) :
    ∫ s in Ioi (0 : ℝ), s * (exp (-s / τ) / τ) = τ := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := τ⁻¹) two_pos (inv_pos.2 hτ)
  have two : (2 : ℝ) - 1 = 1 := by norm_num
  have g2 : Gamma 2 = 1 := by
    rw [← one_add_one_eq_two, Gamma_add_one one_ne_zero, Gamma_one, mul_one]
  rw [two, one_div, inv_inv, g2, mul_one, rpow_two] at h
  have e : (fun s => s * (exp (-s / τ) / τ))
      = fun s => (s ^ (1 : ℝ) * exp (-(τ⁻¹ * s))) / τ := by
    funext s
    rw [rpow_one]
    simp only [neg_div, inv_mul_eq_div]
    ring
  rw [e, integral_div, h]
  field_simp

theorem integrableOn_chambers (hτ : 0 < τ) {h : ℝ → ℝ} (hm : AEStronglyMeasurable h) {M : ℝ}
    (hM : ∀ s, |h s| ≤ M) : IntegrableOn (fun s => exp (-s / τ) / τ * h s) (Ioi 0) :=
  Integrable.mul_bdd (c := M) (integrableOn_exp_div hτ) hm.restrict (ae_of_all _ hM)

/-- If `a ≤ f₀ ≤ b` then `a ≤ f ≤ b`; in particular occupations stay between `0` and `1`. -/
theorem chambers_mem_Icc (hτ : 0 < τ) {a b : ℝ} (hf : ∀ k, f₀ k ∈ Icc a b) (k : X)
    (hm : AEStronglyMeasurable fun s => f₀ (Φ (-s) k)) : chambers τ Φ f₀ k ∈ Icc a b := by
  have hi : IntegrableOn (fun s => exp (-s / τ) / τ * f₀ (Φ (-s) k)) (Ioi 0) :=
    integrableOn_chambers hτ hm (M := max |a| |b|)
      fun s => abs_le_max_abs_abs (hf _).1 (hf _).2
  have hc : ∀ c : ℝ, ∫ s in Ioi (0 : ℝ), exp (-s / τ) / τ * c = c := fun c => by
    rw [integral_mul_const, integral_exp_div hτ, one_mul]
  have hw : ∀ s : ℝ, 0 ≤ exp (-s / τ) / τ := fun s => div_nonneg (exp_pos _).le hτ.le
  constructor
  · refine (hc a).symm.le.trans (integral_mono ((integrableOn_exp_div hτ).mul_const a) hi
      fun s => mul_le_mul_of_nonneg_left (hf _).1 (hw s))
  · refine (integral_mono hi ((integrableOn_exp_div hτ).mul_const b)
      fun s => mul_le_mul_of_nonneg_left (hf _).2 (hw s)).trans (hc b).le

/-- A constant distribution is not changed by the motion. -/
theorem chambers_const (hτ : 0 < τ) (c : ℝ) (k : X) : chambers τ Φ (fun _ => c) k = c := by
  rw [chambers, integral_mul_const, integral_exp_div hτ, one_mul]

/-- **Chambers' formula solves the Boltzmann equation**, for a bounded continuous `f₀`. -/
theorem solvesBoltzmann_chambers (hτ : 0 < τ) (hf : Continuous f₀) {M : ℝ}
    (hM : ∀ k, |f₀ k| ≤ M) : SolvesBoltzmann τ Φ f₀ (chambers τ Φ f₀) := by
  intro k s
  have hg : Continuous fun v => f₀ (Φ v k) :=
    hf.comp (Φ.continuous continuous_id continuous_const)
  set h := fun v => exp (v / τ) / τ * f₀ (Φ v k) with hh
  have hc : Continuous h := by
    have : Continuous fun v : ℝ => exp (v / τ) / τ := by fun_prop
    exact this.mul hg
  have hint : ∀ u, IntegrableOn h (Iic u) := by
    intro u
    have e : IntegrableOn (fun v => exp (v / τ) / τ) (Iic u) := by
      refine ((integrableOn_exp_mul_Iic (inv_pos.2 hτ) u).div_const τ).congr
        (ae_of_all _ fun v => ?_)
      simp only [inv_mul_eq_div]
    exact Integrable.mul_bdd (c := M) e hg.aestronglyMeasurable.restrict
      (ae_of_all _ fun v => hM _)
  have rep : ∀ u, chambers τ Φ f₀ (Φ u k) = exp (-u / τ) * ∫ v in Iic u, h v := by
    intro u
    have shift : ∫ v in Iic u, h v = ∫ s in Ioi (0 : ℝ), h (u - s) := by
      have e1 := (measurePreserving_add_left volume u).setIntegral_preimage_emb
        (measurableEmbedding_addLeft u) h (Iic u)
      rw [preimage_const_add_Iic, sub_self] at e1
      have e2 := integral_comp_neg_Iic (0 : ℝ) fun s => h (u - s)
      rw [neg_zero] at e2
      rw [← e1, ← e2]
      simp only [sub_neg_eq_add]
    rw [shift, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    have hflow : Φ (-s) (Φ u k) = Φ (u - s) k := by
      rw [← Φ.map_add, neg_add_eq_sub]
    have hexp : exp (-u / τ) * exp ((u - s) / τ) = exp (-s / τ) := by
      rw [← exp_add]
      congr 1
      ring
    simp only [hflow, hh]
    rw [← hexp]
    ring
  have split : ∀ u, ∫ v in Iic u, h v = (∫ v in Iic s, h v) + ∫ v in s..u, h v := by
    intro u
    rw [← intervalIntegral.integral_Iic_sub_Iic (hint s) (hint u), add_sub_cancel]
  have dI : HasDerivAt (fun u => ∫ v in Iic u, h v) (h s) s := by
    have d := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s s)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add
        (∫ v in Iic s, h v)
    exact d.congr_of_eventuallyEq (Eventually.of_forall split)
  have dE : HasDerivAt (fun u => exp (-u / τ)) (exp (-s / τ) * (-1 / τ)) s :=
    ((hasDerivAt_id s).neg.div_const τ).exp
  have d := (dE.mul dI).congr_of_eventuallyEq (f₁ := fun u => chambers τ Φ f₀ (Φ u k))
    (Eventually.of_forall rep)
  refine d.congr_deriv ?_
  have hexp : exp (-s / τ) * exp (s / τ) = 1 := by
    rw [← exp_add, neg_div, neg_add_cancel, exp_zero]
  rw [rep s, hh]
  linear_combination f₀ (Φ s k) / τ * hexp

/-- **Uniqueness**: two bounded stationary solutions are equal. -/
theorem SolvesBoltzmann.eq_of_bounded (hτ : 0 < τ) (hf : SolvesBoltzmann τ Φ f₀ f)
    (hg : SolvesBoltzmann τ Φ f₀ g) {M N : ℝ} (hM : ∀ k, |f k| ≤ M) (hN : ∀ k, |g k| ≤ N) :
    f = g := by
  funext k
  have d : ∀ s, HasDerivAt (fun u => exp (u / τ) * (f (Φ u k) - g (Φ u k))) 0 s := by
    intro s
    refine (((hasDerivAt_id s).div_const τ).exp.mul ((hf k s).sub (hg k s))).congr_deriv ?_
    simp only [id_eq, Pi.sub_apply]
    ring
  have const : ∀ s, f k - g k = exp (s / τ) * (f (Φ s k) - g (Φ s k)) := by
    intro s
    have h := is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt) (fun u => (d u).deriv)
      0 s
    rwa [zero_div, exp_zero, one_mul, Φ.map_zero_apply] at h
  have lim : Tendsto (fun s => exp (s / τ) * (M + N)) atBot (𝓝 (0 * (M + N))) :=
    (tendsto_exp_atBot.comp (tendsto_id.atBot_div_const hτ)).mul_const _
  rw [zero_mul] at lim
  have bound : |f k - g k| ≤ 0 := by
    refine ge_of_tendsto' lim fun s => ?_
    rw [const s, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hM _) (hN _)))
      (exp_pos _).le
  exact sub_eq_zero.1 (abs_nonpos_iff.1 bound)

theorem abs_chambers_le (hτ : 0 < τ) {M : ℝ} (hM : ∀ k, |f₀ k| ≤ M) (k : X)
    (hm : AEStronglyMeasurable fun s => f₀ (Φ (-s) k)) : |chambers τ Φ f₀ k| ≤ M :=
  abs_le.2 (chambers_mem_Icc hτ (fun q => abs_le.1 (hM q)) k hm)

/-- Every bounded stationary solution is given by Chambers' formula. -/
theorem SolvesBoltzmann.eq_chambers (hτ : 0 < τ) (hf₀ : Continuous f₀) {M N : ℝ}
    (hM : ∀ k, |f₀ k| ≤ M) (hf : SolvesBoltzmann τ Φ f₀ f) (hN : ∀ k, |f k| ≤ N) :
    f = chambers τ Φ f₀ :=
  hf.eq_of_bounded hτ (solvesBoltzmann_chambers hτ hf₀ hM) hN fun k =>
    abs_chambers_le hτ hM k
      (hf₀.comp (Φ.continuous continuous_neg continuous_const)).aestronglyMeasurable

/-- **There is exactly one bounded stationary distribution.** -/
theorem existsUnique_solvesBoltzmann (hτ : 0 < τ) (hf₀ : Continuous f₀) {M : ℝ}
    (hM : ∀ k, |f₀ k| ≤ M) :
    ∃! f : X → ℝ, SolvesBoltzmann τ Φ f₀ f ∧ ∃ N, ∀ k, |f k| ≤ N := by
  refine ⟨chambers τ Φ f₀, ⟨solvesBoltzmann_chambers hτ hf₀ hM, M, fun k => ?_⟩,
    fun f ⟨hf, N, hN⟩ => hf.eq_chambers hτ hf₀ hM hN⟩
  exact abs_chambers_le hτ hM k
    (hf₀.comp (Φ.continuous continuous_neg continuous_const)).aestronglyMeasurable

/-- For a differentiable `f` the equation along the characteristics of `k̇ = F(k)` is the usual
equation `F(k) · ∇f = -(f - f₀)/τ`. -/
theorem solvesBoltzmann_iff_fderiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Φ : Flow ℝ X} {F : X → X} (hΦ : ∀ k s, HasDerivAt (fun u => Φ u k) (F (Φ s k)) s)
    {f₀ f : X → ℝ} (hf : Differentiable ℝ f) :
    SolvesBoltzmann τ Φ f₀ f ↔ ∀ k, fderiv ℝ f k (F k) = -(f k - f₀ k) / τ := by
  have chain : ∀ k s, HasDerivAt (fun u => f (Φ u k)) (fderiv ℝ f (Φ s k) (F (Φ s k))) s :=
    fun k s => (hf _).hasFDerivAt.comp_hasDerivAt s (hΦ k s)
  constructor
  · intro h k
    have := (chain k 0).unique (h k 0)
    rwa [Φ.map_zero_apply] at this
  · intro h k s
    exact (chain k s).congr_deriv (h _)

/-- The flow `k ↦ k + s a` of a constant rate of change `a` of the wave vector, as for
`ħk̇ = -eE`. -/
def driftFlow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (a : X) : Flow ℝ X where
  toFun s k := k + s • a
  cont' := by fun_prop
  map_add' s t k := by
    rw [add_smul, add_comm (s • a), add_assoc]
  map_zero' k := by rw [zero_smul, add_zero]

/-! ### The current -/

/-- The measure `dᵈk/(2π)ᵈ` of the wave vectors: the number of states of one spin per volume. -/
noncomputable def stateMeasure (X : Type*) [MeasureSpace X] (d : ℕ) : Measure X :=
  ENNReal.ofReal (((2 * π) ^ d)⁻¹) • volume

/-- The number of carriers per volume, `2 ∫ f`, for two spin states. -/
noncomputable def carrierDensity {X : Type*} [MeasurableSpace X] (m : Measure X) (f : X → ℝ) : ℝ :=
  2 * ∫ k, f k ∂m

/-- The **current density** `2q ∫ v f` of carriers of charge `q` with two spin states. -/
noncomputable def currentDensity {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (q : ℝ) (m : Measure X) (v : X → V) (f : X → ℝ) : V :=
  (2 * q) • ∫ k, f k • v k ∂m

/-- **The mean of the velocity in Chambers' distribution**: if the flow preserves the measure of
the wave vectors (Liouville's theorem), then
`∫ v f = ∫₀^∞ (ds/τ) e^{-s/τ} ∫ v(Φ_s k) f₀(k)`: every electron starts in the distribution `f₀`
and moves for the time `s`. -/
theorem integral_chambers_smul {X V : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {m : Measure X} [SFinite m] {Φ : Flow ℝ X}
    (hΦ : ∀ s, MeasurePreserving (Φ s) m m) {f₀ : X → ℝ} {v : X → V}
    (hint : Integrable (fun p : ℝ × X => (exp (-p.1 / τ) / τ * f₀ p.2) • v (Φ p.1 p.2))
      ((volume.restrict (Ioi 0)).prod m)) :
    ∫ k, chambers τ Φ f₀ k • v k ∂m
      = ∫ s in Ioi (0 : ℝ), (exp (-s / τ) / τ) • ∫ k, f₀ k • v (Φ s k) ∂m := by
  have cont : Continuous fun p : ℝ × X => Φ (-p.1) p.2 :=
    Φ.continuous continuous_fst.neg continuous_snd
  have skew : MeasurePreserving (fun p : ℝ × X => (p.1, Φ (-p.1) p.2))
      ((volume.restrict (Ioi 0)).prod m) ((volume.restrict (Ioi 0)).prod m) :=
    (MeasurePreserving.id _).skew_product (g := fun s k => Φ (-s) k) cont.measurable
      (ae_of_all _ fun s => (hΦ (-s)).map_eq)
  have cancel : ∀ (s : ℝ) (k : X), Φ s (Φ (-s) k) = k := fun s k => by
    rw [← Φ.map_add, add_neg_cancel, Φ.map_zero_apply]
  let e : ℝ × X ≃ᵐ ℝ × X :=
    { toFun := fun p => (p.1, Φ (-p.1) p.2)
      invFun := fun p => (p.1, Φ p.1 p.2)
      left_inv := fun p => Prod.ext rfl (cancel _ _)
      right_inv := fun p => Prod.ext rfl (by
        have h := Φ.map_add (-p.1) p.1 p.2
        rw [neg_add_cancel, Φ.map_zero_apply] at h
        exact h.symm)
      measurable_toFun := skew.measurable
      measurable_invFun := measurable_fst.prodMk
        (Φ.continuous continuous_fst continuous_snd).measurable }
  have other : Integrable (fun p : ℝ × X => (exp (-p.1 / τ) / τ * f₀ (Φ (-p.1) p.2)) • v p.2)
      ((volume.restrict (Ioi 0)).prod m) := by
    have h := (skew.integrable_comp_emb e.measurableEmbedding).2 hint
    refine h.congr (ae_of_all _ fun p => ?_)
    simp only [Function.comp_apply, cancel]
  have inner : ∀ s : ℝ, (exp (-s / τ) / τ) • ∫ k, f₀ k • v (Φ s k) ∂m
      = ∫ k, (exp (-s / τ) / τ * f₀ (Φ (-s) k)) • v k ∂m := by
    intro s
    let es : X ≃ᵐ X :=
      { toFun := Φ (-s)
        invFun := Φ s
        left_inv := fun k => cancel s k
        right_inv := fun k => by
          have h := Φ.map_add (-s) s k
          rw [neg_add_cancel, Φ.map_zero_apply] at h
          exact h.symm
        measurable_toFun := (hΦ (-s)).measurable
        measurable_invFun := (hΦ s).measurable }
    have h := (hΦ (-s)).integral_comp es.measurableEmbedding
      fun k => (exp (-s / τ) / τ * f₀ k) • v (Φ s k)
    simp only [cancel] at h
    rw [← integral_smul, h]
    simp only [mul_smul]
  simp only [inner]
  rw [integral_integral_swap (f := fun s k => (exp (-s / τ) / τ * f₀ (Φ (-s) k)) • v k) other]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  dsimp only
  rw [chambers, integral_smul_const]

end PhysicsMath.CondensedMatter.ElectronTransport
