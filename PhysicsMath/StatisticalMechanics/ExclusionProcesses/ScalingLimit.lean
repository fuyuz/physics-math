module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PhysicsMath.Mathematics.PeriodicHeat
public import PhysicsMath.Mathematics.RiemannSum
public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.Hydrodynamics
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.MasterEquation

/-!
# The diffusion equation from the motion of many particles

The symmetric exclusion process on the ring of `L` sites, observed at the positions `x/L` and at the
times `t L²`. If it starts with densities close to `u(0, x/L)` and without positive correlations,
then for large `L` the empirical density `(1/L) ∑ φ(x/L) η_x` is close, with probability near `1`,
to `∫ φ(y) u(t, y) dy`, where `u` solves the **heat equation** `∂ₜu = ∂²u`: Fick's law and the
diffusion equation derived from particles with hard-core interaction.

## Physical assumptions
Those of `StochasticThermodynamics.Postulates`: a Markov jump process, here given by its master
equation. The exclusion process is a description of a system, not a further assumption.

## Main results
- `abs_density_sub_le`: `|ρ_x(t L²) - u(t, x/L)| ≤ ε + M t / (12 L²)`
- `tendsto_sq_empiricalDensity`: convergence in mean square
- `tendsto_probability_empiricalDensity`: convergence in probability
- `hydrodynamic_limit`: the same for independent initial occupations with a smooth profile

## Not covered
Fluctuations around the limit, large deviations of density profiles, more dimensions and the
asymmetric process.

## References
- C. Kipnis, C. Landim, *Scaling Limits of Interacting Particle Systems* (1999), Ch. 4
-/

@[expose] public section

open Finset Filter MeasureTheory Function
open scoped Topology
open PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.ExclusionProcesses

variable {L : ℕ} [NeZero L] {u u₂ : ℝ → ℝ → ℝ} {M : ℝ}

/-- A function with period `1` at the position of the site `k mod L`. -/
private theorem apply_val_div {g : ℝ → ℝ} (hg : Periodic g 1) (k : ℕ) :
    g ((k : ZMod L).val / L) = g (k / L) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have h : (k : ℝ) / L = (k : ZMod L).val / L + (k / L : ℕ) * 1 := by
    have hdiv := congrArg (fun m : ℕ => (m : ℝ)) (Nat.mod_add_div k L)
    push_cast at hdiv
    rw [ZMod.val_natCast, mul_one]
    conv_lhs => rw [← hdiv]
    field_simp
  rw [h, hg.nat_mul (k / L)]

/-- Neighbouring sites sit at the distance `1/L`, for a periodic function. -/
private theorem apply_neighbours {g : ℝ → ℝ} (hg : Periodic g 1) (x : ZMod L) :
    g ((x + 1).val / L) = g (x.val / L + 1 / L) ∧
      g ((x - 1).val / L) = g (x.val / L - 1 / L) := by
  have right : ∀ (g : ℝ → ℝ), Periodic g 1 → ∀ x : ZMod L,
      g ((x + 1).val / L) = g (x.val / L + 1 / L) := by
    intro g hg x
    have h : x + 1 = ((x.val + 1 : ℕ) : ZMod L) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [h, apply_val_div hg, Nat.cast_add, Nat.cast_one, add_div]
  refine ⟨right g hg x, ?_⟩
  have h := right (fun z => g (z - 1 / L)) (hg.sub_const _) (x - 1)
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- **The maximum principle for the discrete diffusion equation** with a bounded error. -/
private theorem abs_le_of_discrete_diffusion {e err : ℝ → ZMod L → ℝ} {C ε T : ℝ} (hT : 0 ≤ T)
    (hcont : ∀ x, ContinuousOn (fun s => err s x) (Set.Icc 0 T))
    (herr : ∀ s, 0 ≤ s → ∀ x, |err s x| ≤ C)
    (hde : ∀ s ∈ Set.Icc 0 T, ∀ x, HasDerivWithinAt (fun r => e r x)
      (e s (x + 1) + e s (x - 1) - 2 * e s x + err s x) (Set.Icc 0 T) s)
    (h0 : ∀ x, |e 0 x| ≤ ε) (x : ZMod L) : |e T x| ≤ ε + C * T := by
  have key : ∀ σ : ℝ, |σ| ≤ 1 → 0 ≤ ε + C * T - σ * e T x := by
    intro σ hσ
    set K : ZMod L → ZMod L → ℝ := fun a b =>
      (if a + 1 = b then 1 else 0) + (if a - 1 = b then 1 else 0) - 2 * if a = b then 1 else 0
      with hK
    have hKq : ∀ (a : ZMod L) (q : ZMod L → ℝ),
        ∑ b, K a b * q b = q (a + 1) + q (a - 1) - 2 * q a := by
      intro a q
      simp only [hK, sub_mul, add_mul, mul_assoc, ite_mul, one_mul, zero_mul, sum_sub_distrib,
        sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true]
    have hsig : ∀ s ∈ Set.Icc 0 T, ∀ a, σ * err s a ≤ C := fun s hs a => by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hσ).trans (herr s hs.1 a)
    refine nonneg_of_cooperative_source (K := K) (s := fun s a => C - σ * err s a)
      (q := fun s a => ε + C * s - σ * e s a) (τ := T) (fun a b hab => ?_)
      (fun a => continuousOn_const.sub (continuousOn_const.mul (hcont a)))
      (fun s hs a => sub_nonneg.2 (hsig s hs a)) (fun s hs a => ?_) (fun a => ?_)
      T ⟨hT, le_rfl⟩ x
    · simp only [hK, ite_eq_right hab, mul_zero, sub_zero]
      split_ifs <;> norm_num
    · have h1 := ((hasDerivWithinAt_id s (Set.Icc 0 T)).const_mul C).const_add ε
      refine (h1.sub ((hde s hs a).const_mul σ)).congr_deriv ?_
      rw [hKq a fun a => ε + C * s - σ * e s a]
      ring
    · have h1 : σ * e 0 a ≤ ε := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine (mul_le_of_le_one_left (abs_nonneg _) hσ).trans ?_
        exact h0 a
      simpa only [mul_zero, add_zero, sub_nonneg] using h1
  have h1 := key 1 (by rw [abs_one])
  have h2 := key (-1) (by rw [abs_neg, abs_one])
  rw [abs_le]
  constructor <;> linarith

/-- **The densities are close to the solution of the heat equation**: under diffusive scaling the
initial error `ε` grows at most by `M t / (12 L²)`. -/
theorem abs_density_sub_le (hu : IsPeriodicHeatSolution u u₂ M)
    {p : ℝ → (ZMod L → Bool) → ℝ}
    (h : SolvesMasterEquation (fun _ => stirringRates L) p (Set.Ici 0)) {ε : ℝ}
    (h0 : ∀ x : ZMod L, |density (p 0) x - u 0 (x.val / L)| ≤ ε) {t : ℝ} (ht : 0 ≤ t)
    (x : ZMod L) : |density (p (t * L ^ 2)) x - u t (x.val / L)| ≤ ε + M * t / (12 * L ^ 2) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := pow_two_pos_of_ne_zero hL
  set T := t * (L : ℝ) ^ 2 with hT
  have hT0 : 0 ≤ T := mul_nonneg ht hL2.le
  set C := M / (12 * (L : ℝ) ^ 4) with hC
  set y : ZMod L → ℝ := fun x => x.val / L with hy
  have hscale : ∀ s, 0 ≤ s → 0 ≤ s / (L : ℝ) ^ 2 := fun s hs => div_nonneg hs hL2.le
  -- the discrete Laplacian of `u` differs little from its time derivative
  set err : ℝ → ZMod L → ℝ := fun s x =>
    u (s / L ^ 2) (y (x + 1)) + u (s / L ^ 2) (y (x - 1)) - 2 * u (s / L ^ 2) (y x)
      - u₂ (s / L ^ 2) (y x) / L ^ 2 with herr
  have herr_le : ∀ s, 0 ≤ s → ∀ x, |err s x| ≤ C := by
    intro s hs x
    have hn := apply_neighbours (hu.periodic _ (hscale s hs)) x
    have hsd := hu.abs_secondDifference_le (hscale s hs) (y x) (h := 1 / L)
      (by positivity)
    have e1 : err s x = u (s / L ^ 2) (y x + 1 / L) + u (s / L ^ 2) (y x - 1 / L)
        - 2 * u (s / L ^ 2) (y x) - (1 / L) ^ 2 * u₂ (s / L ^ 2) (y x) := by
      simp only [herr, hy, hn.1, hn.2]
      ring
    have e2 : M * (1 / (L : ℝ)) ^ 4 / 12 = C := by
      rw [hC]
      field_simp
    rwa [e1, ← e2]
  have hcont : ∀ x : ZMod L, ContinuousOn (fun s => err s x) (Set.Icc 0 T) := by
    have hmaps : Set.MapsTo (fun s => s / (L : ℝ) ^ 2) (Set.Icc 0 T) (Set.Ici 0) :=
      fun s hs => hscale s hs.1
    have hu_cont : ∀ z, ContinuousOn (fun s => u (s / (L : ℝ) ^ 2) z) (Set.Icc 0 T) := fun z =>
      (show ContinuousOn (fun s => u s z) (Set.Ici 0) from fun s hs =>
        (hu.heat z s hs).continuousWithinAt).comp (by fun_prop) hmaps
    intro x
    exact (((hu_cont _).add (hu_cont _)).sub (continuousOn_const.mul (hu_cont _))).sub
      (((hu.continuous_time _).comp (by fun_prop) hmaps).div_const _)
  set e : ℝ → ZMod L → ℝ := fun s x => density (p s) x - u (s / L ^ 2) (y x) with he
  have hde : ∀ s ∈ Set.Icc 0 T, ∀ x, HasDerivWithinAt (fun r => e r x)
      (e s (x + 1) + e s (x - 1) - 2 * e s x + err s x) (Set.Icc 0 T) s := by
    intro s hs x
    have h1 := (hasDerivWithinAt_density h hs.1 x).mono
      (Set.Icc_subset_Ici_self : Set.Icc 0 T ⊆ Set.Ici 0)
    have hmaps : Set.MapsTo (fun r => r / (L : ℝ) ^ 2) (Set.Icc 0 T) (Set.Ici 0) :=
      fun r hr => hscale r hr.1
    have hdiv : HasDerivWithinAt (fun r => r / (L : ℝ) ^ 2) (1 / (L : ℝ) ^ 2) (Set.Icc 0 T) s :=
      (hasDerivWithinAt_id s (Set.Icc 0 T)).div_const _
    have h2 : HasDerivWithinAt (fun r => u (r / L ^ 2) (y x))
        (u₂ (s / L ^ 2) (y x) * (1 / L ^ 2)) (Set.Icc 0 T) s :=
      HasDerivWithinAt.comp (h₂ := fun r => u r (y x)) s (hu.heat (y x) _ (hscale s hs.1)) hdiv
        hmaps
    refine (h1.sub h2).congr_deriv ?_
    simp only [he, herr]
    ring
  have key : |e T x| ≤ ε + C * T :=
    abs_le_of_discrete_diffusion hT0 hcont herr_le hde (fun a => by
      simpa only [he, zero_div] using h0 a) x
  have hTt : T / (L : ℝ) ^ 2 = t := mul_div_cancel_right₀ _ hL2.ne'
  have hCT : C * T = M * t / (12 * L ^ 2) := by
    rw [hC, hT]
    field_simp
  have heT : e T x = density (p T) x - u t (x.val / L) := by simp only [he, hy, hTt]
  rwa [hCT, heT] at key

/-! ### The limit of many sites -/

/-- The solution of the master equation stays a probability distribution. -/
private theorem isDistribution_stirring {p : ℝ → (ZMod L → Bool) → ℝ}
    (h : SolvesMasterEquation (fun _ => stirringRates L) p (Set.Ici 0))
    (hp : IsDistribution (p 0)) {T : ℝ} (hT : 0 ≤ T) : IsDistribution (p T) :=
  isDistribution_of_solves (r := fun _ => stirringRates L) (τ := T)
    (fun _ _ => continuousOn_const) (fun _ _ => isRateMatrix_stirringRates)
    (fun s hs i => (h s hs.1 i).mono (Set.Icc_subset_Ici_self : Set.Icc 0 T ⊆ Set.Ici 0)) hp
    T ⟨hT, le_rfl⟩

/-- Riemann sums over the sites of the ring. -/
private theorem tendsto_sum_sites {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n : ℕ => (∑ x : ZMod (n + 1), f (x.val / (n + 1 : ℕ))) / (n + 1 : ℕ)) atTop
      (𝓝 (∫ y in (0 : ℝ)..1, f y)) := by
  have h := (tendsto_cubeRiemannSum (d := 1) (f := fun y => f (y 0))
    (hf.comp (continuous_apply 0))).comp (tendsto_add_atTop_nat 1)
  have hint : ∫ y in Set.Icc (0 : Fin 1 → ℝ) 1, f (y 0) = ∫ y in (0 : ℝ)..1, f y := by
    have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc 0 1
        = Set.Icc (0 : Fin 1 → ℝ) 1 := by
      ext y
      simp [Pi.le_def, Fin.forall_fin_one]
    have h1 := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding f (Set.Icc 0 1)
    rw [hpre] at h1
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, ← h1]
    exact setIntegral_congr_fun measurableSet_Icc fun y _ => by
      rw [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
  rw [hint] at h
  refine h.congr fun n => ?_
  have hsum : ∑ x : Fin 1 → Fin (n + 1), f ((x 0 : ℝ) / (n + 1 : ℕ))
      = ∑ x : ZMod (n + 1), f (x.val / (n + 1 : ℕ)) :=
    Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin (n + 1)))
      fun k : Fin (n + 1) => f ((k : ℕ) / (n + 1 : ℕ))
  rw [comp_apply, pow_one, hsum]

/-- The empirical density of the particles weighted with `φ`. -/
noncomputable def empiricalDensity (φ : ℝ → ℝ) (η : ZMod L → Bool) : ℝ :=
  (∑ x, φ (x.val / L) * occupation η x) / L

variable {p : (n : ℕ) → ℝ → (ZMod (n + 1) → Bool) → ℝ} {ε : ℕ → ℝ} {t : ℝ}

private theorem val_div_mem {n : ℕ} (x : ZMod (n + 1)) :
    (x.val : ℝ) / (n + 1 : ℕ) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
  exact_mod_cast (ZMod.val_lt x).le

/-- The mean of the empirical density tends to the integral of the solution. -/
private theorem tendsto_mean_empirical (hu : IsPeriodicHeatSolution u u₂ M) (ht : 0 ≤ t)
    (h : ∀ n, SolvesMasterEquation (fun _ => stirringRates (n + 1)) (p n) (Set.Ici 0))
    (h0 : ∀ n, ∀ x : ZMod (n + 1),
      |density (p n 0) x - u 0 (x.val / (n + 1 : ℕ))| ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun n : ℕ => (∑ x : ZMod (n + 1),
        φ (x.val / (n + 1 : ℕ)) * density (p n (t * (n + 1 : ℕ) ^ 2)) x) / (n + 1 : ℕ))
      atTop (𝓝 (∫ y in (0 : ℝ)..1, φ y * u t y)) := by
  set I := ∫ y in (0 : ℝ)..1, φ y * u t y with hI
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hφ.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hut : Continuous (u t) := by
    obtain ⟨u₁, _, _, h₁, -⟩ := hu.derivatives t ht
    exact continuous_iff_continuousAt.2 fun x => (h₁ x).continuousAt
  set m : ℕ → ℝ := fun n => (∑ x : ZMod (n + 1),
    φ (x.val / (n + 1 : ℕ)) * density (p n (t * (n + 1 : ℕ) ^ 2)) x) / (n + 1 : ℕ) with hm
  have hmean : Tendsto m atTop (𝓝 I) := by
    set R : ℕ → ℝ := fun n => (∑ x : ZMod (n + 1),
      φ (x.val / (n + 1 : ℕ)) * u t (x.val / (n + 1 : ℕ))) / (n + 1 : ℕ) with hR
    have hR' : Tendsto R atTop (𝓝 I) := tendsto_sum_sites (hφ.mul hut)
    have hsmall : Tendsto (fun n : ℕ => B * (ε n + M * t / (12 * (n + 1 : ℕ) ^ 2))) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => M * t / (12 * ((n + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (((tendsto_pow_atTop two_ne_zero).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul_atTop
            (by norm_num))
      simpa using (hε.add h1).const_mul B
    have hdiff : Tendsto (fun n => m n - R n) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) hsmall
      have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      rw [hm, hR, ← sub_div, ← sum_sub_distrib, Real.norm_eq_abs, abs_div, abs_of_pos hn,
        div_le_iff₀ hn]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => ?_).trans_eq
        (b := ∑ _x : ZMod (n + 1), B * (ε n + M * t / (12 * (n + 1 : ℕ) ^ 2))) ?_)
      · rw [← mul_sub, abs_mul]
        exact mul_le_mul (hB _ (val_div_mem x)) (abs_density_sub_le hu (h n) (h0 n) ht x)
          (abs_nonneg _) hB0
      · rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_comm]
    simpa using hdiff.add hR'
  exact hmean

/-- The mean square of the empirical density is the fluctuation plus the square of the error of
the mean. -/
private theorem meanOf_sq_empirical_le {n : ℕ} {q : (ZMod (n + 1) → Bool) → ℝ}
    (hdist : IsDistribution q) (hcorr : ∀ x y, x ≠ y → correlation q x y ≤ 0) {φ : ℝ → ℝ}
    {B : ℝ} (hB : ∀ y ∈ Set.Icc (0 : ℝ) 1, ‖φ y‖ ≤ B) (I : ℝ) :
    0 ≤ meanOf q (fun η => (empiricalDensity φ η - I) ^ 2) ∧
      meanOf q (fun η => (empiricalDensity φ η - I) ^ 2) ≤ B ^ 2 / 2 / (n + 1 : ℕ)
        + ((∑ x : ZMod (n + 1), φ (x.val / (n + 1 : ℕ)) * density q x) / (n + 1 : ℕ) - I) ^ 2 := by
  set m := (∑ x : ZMod (n + 1), φ (x.val / (n + 1 : ℕ)) * density q x) / (n + 1 : ℕ) with hm
  refine ⟨sum_nonneg fun η _ => mul_nonneg (hdist.nonneg η) (sq_nonneg _), ?_⟩
  have hvar := variance_le hdist hcorr (φ := fun x => φ (x.val / (n + 1 : ℕ))) (B := B)
    fun x => hB _ (val_div_mem x)
  rw [ZMod.card] at hvar
  set X : (ZMod (n + 1) → Bool) → ℝ := fun η => ∑ x, φ (x.val / (n + 1 : ℕ))
    * (occupation η x - density (q) x) with hX
  have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsplit : ∀ η, empiricalDensity φ η - I = X η / (n + 1 : ℕ) + (m - I) := by
    intro η
    simp only [empiricalDensity, hX, hm, mul_sub, sum_sub_distrib]
    ring
  have hX0 : ∑ η, q η * X η = 0 := by
    simp only [hX, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    have h1 : ∀ η, q η * (φ (x.val / (n + 1 : ℕ)) * (occupation η x - density (q) x))
        = φ (x.val / (n + 1 : ℕ)) * (q η * occupation η x)
          - φ (x.val / (n + 1 : ℕ)) * density (q) x * q η := fun η => by ring
    rw [sum_congr rfl fun η _ => h1 η, sum_sub_distrib, ← mul_sum, ← mul_sum,
      hdist.sum_eq_one, mul_one, density, meanOf, sub_self]
  have hexp : meanOf (q) (fun η => (empiricalDensity φ η - I) ^ 2)
      = meanOf (q) (fun η => X η ^ 2) / (n + 1 : ℕ) ^ 2 + (m - I) ^ 2 := by
    have h1 : ∀ η, q η * (empiricalDensity φ η - I) ^ 2
        = q η * X η ^ 2 / (n + 1 : ℕ) ^ 2
          + 2 * (m - I) / (n + 1 : ℕ) * (q η * X η) + (m - I) ^ 2 * q η :=
      fun η => by
        rw [hsplit]
        ring
    rw [meanOf, meanOf, sum_congr rfl fun η _ => h1 η, sum_add_distrib, sum_add_distrib,
      ← sum_div, ← mul_sum, ← mul_sum, hX0, hdist.sum_eq_one, mul_zero, add_zero, mul_one]
  rw [hexp]
  refine add_le_add ((div_le_iff₀ (by positivity)).2 (hvar.trans_eq ?_)) le_rfl
  field_simp

/-- **The empirical density converges in mean square** to the solution of the heat equation. -/
theorem tendsto_sq_empiricalDensity (hu : IsPeriodicHeatSolution u u₂ M) (ht : 0 ≤ t)
    (h : ∀ n, SolvesMasterEquation (fun _ => stirringRates (n + 1)) (p n) (Set.Ici 0))
    (hp : ∀ n, IsDistribution (p n 0))
    (h0 : ∀ n, ∀ x : ZMod (n + 1),
      |density (p n 0) x - u 0 (x.val / (n + 1 : ℕ))| ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ n x y, x ≠ y → correlation (p n 0) x y ≤ 0) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun n : ℕ => meanOf (p n (t * (n + 1 : ℕ) ^ 2))
        (fun η => (empiricalDensity φ η - ∫ y in (0 : ℝ)..1, φ y * u t y) ^ 2))
      atTop (𝓝 0) := by
  set I := ∫ y in (0 : ℝ)..1, φ y * u t y with hI
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hφ.continuousOn
  have hut : Continuous (u t) := by
    obtain ⟨u₁, _, _, h₁, -⟩ := hu.derivatives t ht
    exact continuous_iff_continuousAt.2 fun x => (h₁ x).continuousAt
  set m : ℕ → ℝ := fun n => (∑ x : ZMod (n + 1),
    φ (x.val / (n + 1 : ℕ)) * density (p n (t * (n + 1 : ℕ) ^ 2)) x) / (n + 1 : ℕ) with hm
  have hmean : Tendsto m atTop (𝓝 I) := tendsto_mean_empirical hu ht h h0 hε hφ
  have hbound : ∀ n : ℕ, 0 ≤ meanOf (p n (t * (n + 1 : ℕ) ^ 2))
        (fun η => (empiricalDensity φ η - I) ^ 2) ∧
      meanOf (p n (t * (n + 1 : ℕ) ^ 2)) (fun η => (empiricalDensity φ η - I) ^ 2)
        ≤ B ^ 2 / 2 / (n + 1 : ℕ) + (m n - I) ^ 2 := by
    intro n
    have hT0 : (0 : ℝ) ≤ t * (n + 1 : ℕ) ^ 2 := mul_nonneg ht (sq_nonneg _)
    have hsol : SolvesMasterEquation (fun _ => stirringRates (n + 1)) (p n)
        (Set.Icc 0 (t * (n + 1 : ℕ) ^ 2)) := fun s hs i =>
      (h n s hs.1 i).mono
        (Set.Icc_subset_Ici_self : Set.Icc 0 (t * (n + 1 : ℕ) ^ 2) ⊆ Set.Ici 0)
    exact meanOf_sq_empirical_le (isDistribution_stirring (h n) (hp n) hT0)
      (fun x y hxy => correlation_nonpos hsol (hc n) ⟨hT0, le_rfl⟩ hxy) hB I
  have hlim : Tendsto (fun n : ℕ => B ^ 2 / 2 / (n + 1 : ℕ) + (m n - I) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => B ^ 2 / 2 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using h1.add ((hmean.sub_const I).pow 2)
  exact squeeze_zero (fun n => (hbound n).1) (fun n => (hbound n).2) hlim

/-- **The empirical density converges in probability** to the solution of the heat equation. -/
theorem tendsto_probability_empiricalDensity (hu : IsPeriodicHeatSolution u u₂ M) (ht : 0 ≤ t)
    (h : ∀ n, SolvesMasterEquation (fun _ => stirringRates (n + 1)) (p n) (Set.Ici 0))
    (hp : ∀ n, IsDistribution (p n 0))
    (h0 : ∀ n, ∀ x : ZMod (n + 1),
      |density (p n 0) x - u 0 (x.val / (n + 1 : ℕ))| ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ n x y, x ≠ y → correlation (p n 0) x y ≤ 0) {φ : ℝ → ℝ} (hφ : Continuous φ)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => meanOf (p n (t * (n + 1 : ℕ) ^ 2))
        (fun η => if δ ≤ |empiricalDensity φ η - ∫ y in (0 : ℝ)..1, φ y * u t y| then 1 else 0))
      atTop (𝓝 0) := by
  have hsq := (tendsto_sq_empiricalDensity hu ht h hp h0 hε hc hφ).div_const (δ ^ 2)
  rw [zero_div] at hsq
  set I := ∫ y in (0 : ℝ)..1, φ y * u t y
  have hdist : ∀ n : ℕ, IsDistribution (p n (t * (n + 1 : ℕ) ^ 2)) := fun n =>
    isDistribution_stirring (h n) (hp n) (mul_nonneg ht (sq_nonneg _))
  refine squeeze_zero (fun n => sum_nonneg fun η _ => mul_nonneg ((hdist n).nonneg η) ?_)
    (fun n => ?_) hsq
  · dsimp only
    split_ifs <;> norm_num
  -- Chebyshev's inequality
  rw [le_div_iff₀ (pow_pos hδ 2), meanOf, meanOf, sum_mul]
  refine sum_le_sum fun η _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ((hdist n).nonneg η)
  split_ifs with hη
  · rw [one_mul, ← sq_abs (empiricalDensity φ η - I)]
    exact pow_le_pow_left₀ hδ.le hη 2
  · rw [zero_mul]
    exact sq_nonneg _

/-- **The hydrodynamic limit**: let the sites be occupied independently with the probabilities
`u₀(x/L)` for a smooth profile `0 ≤ u₀ ≤ 1` of period `1`. Then there are a solution `u` of the
heat equation with `u(0) = u₀` and solutions of the master equations, and at the time `t L²` the
empirical density converges in probability to `∫ φ(y) u(t, y) dy`. -/
theorem hydrodynamic_limit {u₀ : ℝ → ℝ} (hsmooth : ContDiff ℝ 4 u₀) (hper : Periodic u₀ 1)
    (h0 : ∀ x, 0 ≤ u₀ x) (h1 : ∀ x, u₀ x ≤ 1) :
    ∃ u u₂ : ℝ → ℝ → ℝ, ∃ M : ℝ, IsPeriodicHeatSolution u u₂ M ∧ u 0 = u₀ ∧
      ∃ p : (n : ℕ) → ℝ → (ZMod (n + 1) → Bool) → ℝ,
        (∀ n, p n 0 = productState (fun x : ZMod (n + 1) => u₀ (x.val / (n + 1 : ℕ)))) ∧
        (∀ n, SolvesMasterEquation (fun _ => stirringRates (n + 1)) (p n) (Set.Ici 0)) ∧
        ∀ t, 0 ≤ t → ∀ φ : ℝ → ℝ, Continuous φ → ∀ δ, 0 < δ →
          Tendsto (fun n : ℕ => meanOf (p n (t * (n + 1 : ℕ) ^ 2)) (fun η =>
              if δ ≤ |empiricalDensity φ η - ∫ y in (0 : ℝ)..1, φ y * u t y| then 1 else 0))
            atTop (𝓝 0) := by
  obtain ⟨u₂, M, hu, hzero, -⟩ := exists_isPeriodicHeatSolution hsmooth hper
  have hex : ∀ n : ℕ, ∃ q : ℝ → (ZMod (n + 1) → Bool) → ℝ,
      q 0 = productState (fun x : ZMod (n + 1) => u₀ (x.val / (n + 1 : ℕ))) ∧
        SolvesMasterEquation (fun _ => stirringRates (n + 1)) q Set.univ := fun n =>
    exists_solution (r := fun _ => stirringRates (n + 1)) (fun _ _ => continuous_const) _
  choose p hp0 hp using hex
  have hsol : ∀ n, SolvesMasterEquation (fun _ => stirringRates (n + 1)) (p n) (Set.Ici 0) :=
    fun n s _ i => (hp n s (Set.mem_univ _) i).mono (Set.subset_univ _)
  refine ⟨periodicHeat u₀, u₂, M, hu, hzero, p, hp0, hsol, fun t ht φ hφ δ hδ => ?_⟩
  refine tendsto_probability_empiricalDensity (ε := fun _ => 0) hu ht hsol (fun n => ?_)
    (fun n x => ?_) tendsto_const_nhds (fun n x y hxy => ?_) hφ hδ
  · rw [hp0]
    exact isDistribution_productState (fun _ => h0 _) fun _ => h1 _
  · rw [hp0, density_productState, hzero, sub_self, abs_zero]
  · rw [hp0, correlation_productState _ hxy]

end PhysicsMath.StatisticalMechanics.ExclusionProcesses
