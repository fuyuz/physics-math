module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.MpembaEffect.Distance

/-!
# The slowest mode decides which of two systems relaxes first

Rates in detailed balance with the positive distribution `π`, which do not depend on time, and a
function `f` of the microstate with `L f = -l f`, where `L` is the generator. The overlap
`c = ∑ i, f i p i` of a solution of the master equation decays exactly as `e^{-l t}`. If `f` is the
**slowest mode**, and it is simple, then at late times the distance of `p` to `π` is given by this
overlap alone: `e^{2lt} ∑ (p i - π i)²/π i → c²/∑ π f²`. So of two systems the one with the
smaller `|c|` at the start is closer to equilibrium from some time on, however far away it was at
the start.

That `f` is the slowest mode and simple is expressed by a Poincaré inequality with a constant
`μ > l` for all functions orthogonal in `ℓ²(π)` to the constants and to `f` (`IsSlowestMode`).

## Physical assumptions
The master equation of a Markov jump process (`StochasticThermodynamics/Postulates.lean`). Detailed
balance is a hypothesis on the rates.

## Main definitions
- `IsSlowestMode`

## Main results
- `sum_mode_mul_eq`: `∑ f p(t) = e^{-lt} ∑ f p(0)`
- `tendsto_exp_mul_sqDistance`, `tendsto_exp_mul_sum_abs_sub`
- `eventually_sqDistance_lt`, `eventually_sum_abs_sub_lt`

## Not covered
A slowest mode that is degenerate, and rates without detailed balance.

## References
- Z. Lu, O. Raz, *Nonequilibrium thermodynamics of the Markovian Mpemba effect and its inverse*,
  Proc. Natl. Acad. Sci. USA **114**, 5083 (2017)
- I. Klich, O. Raz, O. Hirschberg, M. Vucelja, *Mpemba index and anomalous relaxation*,
  Phys. Rev. X **9**, 021060 (2019)
-/

@[expose] public section

open Set Filter
open Real (exp exp_pos exp_zero exp_add exp_neg tendsto_exp_neg_atTop_nhds_zero sqrt
  le_sqrt_of_sq_le sqrt_le_sqrt sqrt_mul' sqrt_sq)
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ι → ℝ} {π f : ι → ℝ} {l : ℝ}
  {p q : ℝ → ι → ℝ}

/-- `f` is a simple slowest mode of the rates `r` with the weights `π`, of decay rate `l`: an
eigenfunction `L f = -l f` that is not constant (`l ≠ 0`), such that every function orthogonal to
the constants and to `f` relaxes faster, with a rate of at least some `μ > l`. -/
structure IsSlowestMode (r : ι → ι → ℝ) (π f : ι → ℝ) (l : ℝ) : Prop where
  /-- The mode does not vanish. -/
  ne_zero : f ≠ 0
  /-- `f` is an eigenfunction of the generator. -/
  eigen : ∀ i, chainGenerator r f i = -(l * f i)
  /-- It is not the stationary mode. -/
  rate_ne_zero : l ≠ 0
  /-- All other modes are faster. -/
  gap : ∃ μ, l < μ ∧ ∀ g : ι → ℝ, ∑ i, π i * g i = 0 → ∑ i, π i * f i * g i = 0 →
    μ * ∑ i, π i * g i ^ 2 ≤ chainDirichletForm r π g

/-- **The overlap with an eigenfunction decays exponentially**, for every solution. -/
theorem sum_mode_mul_eq (hf : ∀ i, chainGenerator r f i = -(l * f i))
    (hp : SolvesMasterEquation (fun _ => r) p (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, f i * p t i = exp (-(l * t)) * ∑ i, f i * p 0 i := by
  set y : ℝ → ℝ := fun s => (∑ i, f i * p s i) * exp (l * s) with hy
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y 0 (Ici 0) s := fun s hs => by
    have h1 : HasDerivWithinAt (fun u => ∑ i, f i * p u i)
        (∑ i, f i * masterRHS r (p s) i) (Ici 0) s :=
      HasDerivWithinAt.fun_sum fun i _ => (hp s hs i).const_mul (f i)
    have h2 : ∑ i, f i * masterRHS r (p s) i = -(l * ∑ i, f i * p s i) := by
      simp only [mul_comm (f _) (masterRHS _ _ _), sum_masterRHS_mul_eq]
      have e : ∀ i, ∑ j, flux r (p s) i j * (f j - f i) = p s i * chainGenerator r f i :=
        fun i => by
          rw [chainGenerator, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold flux
          split_ifs with h
          · simp [h]
          · ring
      simp only [e, hf, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have he : HasDerivWithinAt (fun u => exp (l * u)) (exp (l * s) * l) (Ici 0) s := by
      simpa using ((hasDerivAt_id s).const_mul l).exp.hasDerivWithinAt
    refine (h1.mul he).congr_deriv ?_
    rw [h2]
    ring
  have hc : y t = y 0 :=
    constant_of_has_deriv_right_zero (a := 0) (b := t)
      (fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.2 hs.1)) t ⟨ht, le_rfl⟩
  simp only [hy, mul_zero, exp_zero, mul_one] at hc
  rw [← hc, mul_comm (exp (-(l * t))), mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

private theorem tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => exp (-(a * t))) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)

variable (hπ : ∀ i, 0 < π i) (hsum : ∑ i, π i = 1) (hrev : ∀ i j, π i * r i j = π j * r j i)
include hπ hsum hrev

/-- The part of `p/π - 1` that is orthogonal to the slowest mode decays faster than the mode. -/
private theorem exists_orthogonal_part (h : IsSlowestMode r π f l)
    (hp : SolvesMasterEquation (fun _ => r) p (Ici 0)) (h1 : ∑ i, p 0 i = 1) :
    ∃ g : ℝ → ι → ℝ, ∃ C μ : ℝ, l < μ ∧
      (∀ t, 0 ≤ t → ∀ i, p t i - π i = π i * (g t i
        + exp (-(l * t)) * (∑ i, f i * p 0 i) / (∑ i, π i * f i ^ 2) * f i)) ∧
      (∀ t, 0 ≤ t → sqDistance π (p t)
        = (exp (-(l * t)) * ∑ i, f i * p 0 i) ^ 2 / (∑ i, π i * f i ^ 2)
          + ∑ i, π i * g t i ^ 2) ∧
      ∀ t, 0 ≤ t → ∑ i, π i * g t i ^ 2 ≤ C * exp (-(2 * μ * t)) := by
  set N : ℝ := ∑ i, π i * f i ^ 2 with hN
  set c : ℝ := ∑ i, f i * p 0 i with hc
  have hN0 : N ≠ 0 := fun h0 => h.ne_zero <| funext fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg
      fun i _ => mul_nonneg (hπ i).le (sq_nonneg _)).mp h0 i (Finset.mem_univ i)
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_left (hπ i).ne')
  have hf0 : ∑ i, π i * f i = 0 := by
    have h0 := sum_mul_chainGenerator_one hrev f
    simp only [h.eigen, mul_neg, Finset.sum_neg_distrib, mul_left_comm (π _),
      ← Finset.mul_sum, neg_eq_zero, mul_eq_zero] at h0
    exact h0.resolve_left h.rate_ne_zero
  set a : ℝ → ℝ := fun t => exp (-(l * t)) * c / N with ha
  set g : ℝ → ι → ℝ := fun t i => p t i / π i - 1 - a t * f i with hg
  have hp1 : ∀ t, 0 ≤ t → ∑ i, p t i = 1 := fun t ht =>
    (sum_eq_of_solves (r := fun _ => r) (τ := t)
      (fun s hs i => (hp s hs.1 i).mono Icc_subset_Ici_self) t ⟨ht, le_rfl⟩).trans h1
  have hmean : ∀ t, 0 ≤ t → ∑ i, π i * g t i = 0 := fun t ht => by
    have e : ∀ i, π i * g t i = p t i - π i - a t * (π i * f i) := fun i => by
      have := (hπ i).ne'
      simp only [hg]
      field_simp
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1 t ht, hsum, hf0, mul_zero,
      sub_self]
  have horth : ∀ t, 0 ≤ t → ∑ i, π i * f i * g t i = 0 := fun t ht => by
    have e : ∀ i, π i * f i * g t i = f i * p t i - π i * f i - a t * (π i * f i ^ 2) :=
      fun i => by
        have := (hπ i).ne'
        simp only [hg]
        field_simp
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hf0, sum_mode_mul_eq h.eigen hp ht,
      ← hN, ← hc, sub_zero, ha]
    rw [div_mul_cancel₀ _ hN0, sub_self]
  have hdecomp : ∀ t i, p t i / π i - 1 = g t i + a t * f i := fun t i => by
    simp only [hg]
    ring
  have hsq : ∀ t, 0 ≤ t → sqDistance π (p t)
      = (exp (-(l * t)) * c) ^ 2 / N + ∑ i, π i * g t i ^ 2 := fun t ht => by
    have e : ∀ i, (p t i - π i) ^ 2 / π i
        = π i * g t i ^ 2 + 2 * a t * (π i * f i * g t i) + a t ^ 2 * (π i * f i ^ 2) :=
      fun i => by
        have := (hπ i).ne'
        have e : p t i - π i = π i * (g t i + a t * f i) := by
          rw [← hdecomp]
          field_simp
        rw [e]
        field_simp
        ring
    simp only [sqDistance, e, Finset.sum_add_distrib, ← Finset.mul_sum, horth t ht, ← hN,
      mul_zero, add_zero]
    simp only [ha]
    field_simp
    ring
  obtain ⟨μ, hμ, hgap⟩ := h.gap
  set W : ℝ → ℝ := fun t => sqDistance π (p t) - (exp (-(l * t)) * c) ^ 2 / N with hW
  have hWg : ∀ t, 0 ≤ t → W t = ∑ i, π i * g t i ^ 2 := fun t ht => by
    simp only [hW, hsq t ht, add_sub_cancel_left]
  have hWd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt W (-2 * chainDirichletForm r π (g t)) (Ici 0) t := fun t ht => by
    have hV := hasDerivWithinAt_sqDistance (fun i => (hπ i).ne') hrev (p := p) (s := Ici 0)
      (t := t) (hp t ht)
    have he : HasDerivWithinAt (fun u => (exp (-(l * u)) * c) ^ 2 / N)
        (2 * (exp (-(l * t)) * c) * (exp (-(l * t)) * -l * c) / N) (Ici 0) t := by
      have h0 : HasDerivAt (fun u => exp (-(l * u)) * c) (exp (-(l * t)) * -l * c) t := by
        simpa using (((hasDerivAt_id t).const_mul l).neg.exp.mul_const c)
      refine (((h0.fun_pow 2).div_const N).congr_deriv ?_).hasDerivWithinAt
      norm_num
    refine (hV.sub he).congr_deriv ?_
    -- The Dirichlet form splits into the parts of `g` and of the mode.
    have hLf : ∀ i, chainGenerator r (fun j => g t j + a t * f j) i
        = chainGenerator r (g t) i - a t * (l * f i) := fun i => by
      rw [show a t * (l * f i) = -(a t * chainGenerator r f i) by rw [h.eigen]; ring,
        sub_neg_eq_add, chainGenerator, chainGenerator, chainGenerator, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hD : chainDirichletForm r π (fun j => g t j + a t * f j)
        = chainDirichletForm r π (g t) + a t ^ 2 * (l * N) := by
      have hcross : ∑ i, π i * f i * chainGenerator r (g t) i = 0 := by
        rw [sum_mul_chainGenerator_comm hrev]
        have e : ∀ i, π i * g t i * chainGenerator r f i = -l * (π i * f i * g t i) :=
          fun i => by rw [h.eigen]; ring
        simp only [e, ← Finset.mul_sum, horth t ht, mul_zero]
      have e : ∀ i, π i * (g t i + a t * f i) * chainGenerator r (fun j => g t j + a t * f j) i
          = π i * g t i * chainGenerator r (g t) i
            + a t * (π i * f i * chainGenerator r (g t) i)
            - a t * l * (π i * f i * g t i) - a t ^ 2 * l * (π i * f i ^ 2) := fun i => by
        rw [hLf]
        ring
      have h2 := sum_mul_chainGenerator_self hrev (fun j => g t j + a t * f j)
      rw [Finset.sum_congr rfl fun i _ => e i] at h2
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcross,
        horth t ht, ← hN, mul_zero, add_zero, sub_zero,
        sum_mul_chainGenerator_self hrev (g t)] at h2
      linear_combination h2
    rw [funext (hdecomp t), hD]
    simp only [ha]
    field_simp
    ring
  have hanti : AntitoneOn (fun t => W t * exp (2 * μ * t)) (Ici 0) := by
    have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t => W t * exp (2 * μ * t))
        (-2 * (chainDirichletForm r π (g t) - μ * W t) * exp (2 * μ * t)) (Ici 0) t :=
      fun t ht => by
        have he : HasDerivWithinAt (fun u => exp (2 * μ * u)) (exp (2 * μ * t) * (2 * μ))
            (Ici 0) t := by
          simpa using ((hasDerivAt_id t).const_mul (2 * μ)).exp.hasDerivWithinAt
        refine ((hWd t ht).mul he).congr_deriv ?_
        ring
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset) fun t ht => ?_
    have ht0 : 0 ≤ t := interior_subset ht
    have h2 := hgap (g t) (hmean t ht0) (horth t ht0)
    rw [← hWg t ht0] at h2
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (exp_pos _).le
  refine ⟨g, W 0, μ, hμ, fun t _ i => ?_, hsq, fun t ht => ?_⟩
  · have e := hdecomp t i
    have := (hπ i).ne'
    rw [show exp (-(l * t)) * c / N = a t from rfl, ← e]
    field_simp
  · have h2 := hanti (mem_Ici.mpr le_rfl) ht ht
    simp only [mul_zero, exp_zero, mul_one] at h2
    rw [← hWg t ht, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
    exact h2

/-- **At late times the distance is given by the slowest mode**:
`e^{2lt} ∑ (p i - π i)²/π i → (∑ f p(0))² / ∑ π f²`. -/
theorem tendsto_exp_mul_sqDistance (h : IsSlowestMode r π f l)
    (hp : SolvesMasterEquation (fun _ => r) p (Ici 0)) (h1 : ∑ i, p 0 i = 1) :
    Tendsto (fun t => exp (2 * l * t) * sqDistance π (p t)) atTop
      (𝓝 ((∑ i, f i * p 0 i) ^ 2 / ∑ i, π i * f i ^ 2)) := by
  obtain ⟨g, C, μ, hμ, -, hsq, hg⟩ := exists_orthogonal_part hπ hsum hrev h hp h1
  have hrest : Tendsto (fun t => exp (2 * l * t) * ∑ i, π i * g t i ^ 2) atTop (𝓝 0) := by
    have hlim := (tendsto_exp_neg_mul_atTop
      (show 0 < 2 * (μ - l) by linarith)).const_mul C
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun t => mul_nonneg (exp_pos _).le
      (Finset.sum_nonneg fun i _ => mul_nonneg (hπ i).le (sq_nonneg _))) ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with t ht
    refine (mul_le_mul_of_nonneg_left (hg t ht) (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← exp_add]
    ring_nf
  have := hrest.const_add ((∑ i, f i * p 0 i) ^ 2 / ∑ i, π i * f i ^ 2)
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have e : exp (2 * l * t) * exp (-(l * t)) ^ 2 = 1 := by
    rw [sq, ← exp_add, ← exp_add, ← exp_zero]
    ring_nf
  rw [hsq t ht, mul_add, mul_pow, mul_div_assoc', ← mul_assoc, e, one_mul]

/-- The same for the distance `∑ |p i - π i|`:
`e^{lt} ∑ |p i - π i| → |∑ f p(0)| ∑ π |f| / ∑ π f²`. -/
theorem tendsto_exp_mul_sum_abs_sub (h : IsSlowestMode r π f l)
    (hp : SolvesMasterEquation (fun _ => r) p (Ici 0)) (h1 : ∑ i, p 0 i = 1) :
    Tendsto (fun t => exp (l * t) * ∑ i, |p t i - π i|) atTop
      (𝓝 (|∑ i, f i * p 0 i| * (∑ i, π i * |f i|) / ∑ i, π i * f i ^ 2)) := by
  obtain ⟨g, C, μ, hμ, hdec, -, hg⟩ := exists_orthogonal_part hπ hsum hrev h hp h1
  set N : ℝ := ∑ i, π i * f i ^ 2 with hN
  set c : ℝ := ∑ i, f i * p 0 i with hc
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => mul_nonneg (hπ i).le (sq_nonneg _)
  have hCS : ∀ t, ∑ i, π i * |g t i| ≤ sqrt (∑ i, π i * g t i ^ 2) := fun t => by
    refine le_sqrt_of_sq_le ?_
    have h2 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun i => π i * |g t i|) (f := π) (g := fun i => π i * g t i ^ 2)
      (fun i _ => (hπ i).le) (fun i _ => mul_nonneg (hπ i).le (sq_nonneg _))
      (fun i _ => by rw [mul_pow, sq_abs, sq (π i), mul_assoc])
    rwa [hsum, one_mul] at h2
  have hrest : Tendsto (fun t => exp (l * t) * ∑ i, π i * |g t i|) atTop (𝓝 0) := by
    have hlim := (tendsto_exp_neg_mul_atTop
      (show 0 < μ - l by linarith)).const_mul (sqrt C)
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun t => mul_nonneg (exp_pos _).le
      (Finset.sum_nonneg fun i _ => mul_nonneg (hπ i).le (abs_nonneg _))) ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with t ht
    have h2 : sqrt (∑ i, π i * g t i ^ 2) ≤ sqrt C * exp (-(μ * t)) := by
      have e : exp (-(2 * μ * t)) = exp (-(μ * t)) ^ 2 := by
        rw [sq, ← exp_add]
        ring_nf
      refine (sqrt_le_sqrt (hg t ht)).trans_eq ?_
      rw [e, sqrt_mul' _ (sq_nonneg _), sqrt_sq (exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left ((hCS t).trans h2) (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← exp_add]
    ring_nf
  set L : ℝ := |c| * (∑ i, π i * |f i|) / N with hL
  have hclose : ∀ t, 0 ≤ t →
      ‖exp (l * t) * ∑ i, |p t i - π i| - L‖ ≤ exp (l * t) * ∑ i, π i * |g t i| := fun t ht => by
    set a : ℝ := exp (-(l * t)) * c / N with ha
    have hLa : L = exp (l * t) * ∑ i, π i * |a * f i| := by
      have e : ∀ i, π i * |a * f i| = |a| * (π i * |f i|) := fun i => by rw [abs_mul]; ring
      have e' : exp (l * t) * |a| = |c| / N := by
        rw [ha, abs_div, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg hN0, ← mul_div_assoc,
          ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
      rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum, ← mul_assoc, e', hL]
      ring
    rw [hLa, ← mul_sub, norm_mul, Real.norm_of_nonneg (exp_pos _).le, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)) (exp_pos _).le
    rw [hdec t ht i, ← ha, abs_mul, abs_of_pos (hπ i), ← mul_sub, norm_mul,
      Real.norm_of_nonneg (hπ i).le, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (hπ i).le
    simpa using abs_abs_sub_abs_le_abs_sub (g t i + a * f i) (a * f i)
  have h0 : Tendsto (fun t => exp (l * t) * ∑ i, |p t i - π i| - L) atTop (𝓝 0) :=
    squeeze_zero_norm' (by
      filter_upwards [eventually_ge_atTop 0] with t ht using hclose t ht) hrest
  simpa using h0.add_const L

/-- **The Mpemba criterion**: if the overlap of `p(0)` with the slowest mode is smaller in modulus
than that of `q(0)`, then from some time on `p(t)` is closer to equilibrium than `q(t)`. -/
theorem eventually_sqDistance_lt (h : IsSlowestMode r π f l)
    (hp : SolvesMasterEquation (fun _ => r) p (Ici 0))
    (hq : SolvesMasterEquation (fun _ => r) q (Ici 0))
    (hp1 : ∑ i, p 0 i = 1) (hq1 : ∑ i, q 0 i = 1)
    (hlt : |∑ i, f i * p 0 i| < |∑ i, f i * q 0 i|) :
    ∀ᶠ t in atTop, sqDistance π (p t) < sqDistance π (q t) := by
  have hN : 0 < ∑ i, π i * f i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h.ne_zero
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hπ i).le (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (hπ i) (pow_two_pos_of_ne_zero hi)⟩
  filter_upwards [(tendsto_exp_mul_sqDistance hπ hsum hrev h hp hp1).eventually_lt
    (tendsto_exp_mul_sqDistance hπ hsum hrev h hq hq1)
    (div_lt_div_of_pos_right (sq_lt_sq.2 hlt) hN)] with t ht
  exact lt_of_mul_lt_mul_left ht (exp_pos _).le

/-- The Mpemba criterion for the distance `∑ |p i - π i|`. -/
theorem eventually_sum_abs_sub_lt (h : IsSlowestMode r π f l)
    (hp : SolvesMasterEquation (fun _ => r) p (Ici 0))
    (hq : SolvesMasterEquation (fun _ => r) q (Ici 0))
    (hp1 : ∑ i, p 0 i = 1) (hq1 : ∑ i, q 0 i = 1)
    (hlt : |∑ i, f i * p 0 i| < |∑ i, f i * q 0 i|) :
    ∀ᶠ t in atTop, ∑ i, |p t i - π i| < ∑ i, |q t i - π i| := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h.ne_zero
  have hN : 0 < ∑ i, π i * f i ^ 2 :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hπ i).le (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (hπ i) (pow_two_pos_of_ne_zero hi)⟩
  have hA : 0 < ∑ i, π i * |f i| :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hπ i).le (abs_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (hπ i) (abs_pos.2 hi)⟩
  filter_upwards [(tendsto_exp_mul_sum_abs_sub hπ hsum hrev h hp hp1).eventually_lt
    (tendsto_exp_mul_sum_abs_sub hπ hsum hrev h hq hq1)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hA) hN)] with t ht
  exact lt_of_mul_lt_mul_left ht (exp_pos _).le

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
