module

public import PhysicsMath.Mathematics.ExponentialDecay
public import PhysicsMath.ParticlePhysics.Partons.QuarksGluons
public import PhysicsMath.ParticlePhysics.Unification.BetaCoefficients

/-!
# Moments of the densities of quarks and gluons

The moments `Σ_n = ∫ x^{n-2} dS` and `G_n = ∫ x^{n-2} dG` of the momentum distributions obey

`Σ_n' = -γ_n Σ_n + n_f ∫ (z² + (1-z)²) z^{n-1} dz · G_n`,
`G_n' = ∫ P(z) (1-z)^{n-1} dz · Σ_n - A_n G_n`,

with `A_n = ∫ [½P_gg(z) (1 - z^{n-1} - (1-z)^{n-1}) + n_f T_F (z² + (1-z)²)] dz`, where

`A_n = 2 C_A (H_n - 1/(n(n-1)) - 1/((n+1)(n+2))) + b/2`

and `b = -(11 C_A - 4 n_f T_F)/3` is the coefficient of the running of the coupling constant: the
loss of the gluons contains the same number as the beta function. For `n = 2` the momenta obey
`Σ₂' = -(16/9) Σ₂ + (n_f/3) G₂`, `G₂' = -Σ₂'`, so that at large scales the gluons carry the share
`16/(16 + 3 n_f)` of the momentum, `4/7` for four flavours, whatever they carried at the start.

For the difference of quarks and antiquarks of one flavour the gluons drop out, and the number of
quarks minus antiquarks is conserved.

## Physical assumptions
Those of `QuarksGluons.lean`.

## Main results
- `integral_gluonLoss`: **the loss of the gluons and the beta function**
- `IsPairEvolution.hasDerivWithinAt_moments`: the equations of the moments
- `IsPairEvolution.gluonMomentum_eq`, `IsPairEvolution.tendsto_gluonShare`: **the share of the
  gluons tends to `16/(16 + 3 n_f)`**
- `IsPartonEvolution.netNumber`: **quarks minus antiquarks of each flavour are conserved**

## References
- D. J. Gross, F. Wilczek, *Asymptotically free gauge theories. II*, Phys. Rev. D 9, 980 (1974)
- G. Altarelli, G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126, 298 (1977)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Partons

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
  PhysicsMath.ParticlePhysics.Unification
open scoped Topology

/-- `A_n`, the loss of the `n`-th moment of the gluons for `n_f` flavours. -/
noncomputable def gluonLoss (nf n : ℕ) : ℝ :=
  2 * gluonColour * ((harmonic n : ℝ) - 1 / (n * (n - 1)) - 1 / ((n + 1) * (n + 2)))
    + runningCoefficient gluonColour nf 0 / 2

/-- The integrals of `g → q q̄` in the moments. -/
theorem integral_quarkPair_pow (m : ℕ) :
    ∫ z in (0 : ℝ)..1, (z ^ 2 + (1 - z) ^ 2) = 2 / 3 ∧
      ∫ z in (0 : ℝ)..1, quarkPairRate z * (z ^ (m + 1) + (1 - z) ^ (m + 1))
        = ∫ z in (0 : ℝ)..1, (z ^ 2 + (1 - z) ^ 2) * z ^ (m + 1) := by
  have hi : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable g volume 0 1 :=
    fun g hg => hg.intervalIntegrable _ _
  constructor
  · have e : ∀ z : ℝ, z ^ 2 + (1 - z) ^ 2 = 2 * z ^ 2 - 2 * z ^ 1 + 1 := fun z => by ring
    simp only [e]
    rw [intervalIntegral.integral_add (hi _ (by fun_prop)) intervalIntegrable_const,
      intervalIntegral.integral_sub (hi _ (by fun_prop)) (hi _ (by fun_prop))]
    simp only [intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const]
    norm_num
  · have hs : ∫ z in (0 : ℝ)..1, (z ^ 2 + (1 - z) ^ 2) * (1 - z) ^ (m + 1)
        = ∫ z in (0 : ℝ)..1, (z ^ 2 + (1 - z) ^ 2) * z ^ (m + 1) := by
      have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
        (fun w : ℝ => ((1 - w) ^ 2 + w ^ 2) * w ^ (m + 1)) 1
      simp only [sub_sub_cancel, sub_self, sub_zero] at h
      rw [h]
      exact intervalIntegral.integral_congr fun w _ => by ring
    have e : ∀ z : ℝ, quarkPairRate z * (z ^ (m + 1) + (1 - z) ^ (m + 1))
        = 2⁻¹ * ((z ^ 2 + (1 - z) ^ 2) * z ^ (m + 1))
          + 2⁻¹ * ((z ^ 2 + (1 - z) ^ 2) * (1 - z) ^ (m + 1)) := fun z => by
      unfold quarkPairRate quarkIndex
      ring
    simp only [e]
    rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hs]
    ring

/-- The part of one pole of `g → g g`. -/
private theorem integral_gluonPair_pole (m : ℕ) :
    IntervalIntegrable (fun z : ℝ => z * (1 - z ^ (m + 1)) / (1 - z) - z * (1 - z) ^ m)
      volume 0 1 ∧
    ∫ z in (0 : ℝ)..1, (z * (1 - z ^ (m + 1)) / (1 - z) - z * (1 - z) ^ m)
      = (harmonic (m + 2) : ℝ) - 1 - 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
  set a : ℝ → ℝ := fun z => z * (1 - z ^ (m + 1)) / (1 - z) - z * (1 - z) ^ m with ha
  have hai : IntervalIntegrable a volume 0 1 := by
    have : EqOn (fun z : ℝ => z * ∑ j ∈ Finset.range (m + 1), z ^ j - z * (1 - z) ^ m) a
        ({1}ᶜ) := fun z hz => by
      simp only [ha, mul_div_assoc, one_sub_pow_div_one_sub hz]
    refine (Continuous.intervalIntegrable (u := fun z : ℝ =>
      z * ∑ j ∈ Finset.range (m + 1), z ^ j - z * (1 - z) ^ m) (by fun_prop) 0 1).congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with z hz
    exact this hz
  have hA : ∫ z in (0 : ℝ)..1, a z
      = (harmonic (m + 2) : ℝ) - 1 - 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
    have h1 : IntervalIntegrable (fun z : ℝ => z * (1 - z) ^ m) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h2 : IntervalIntegrable (fun z : ℝ => z * (1 - z ^ (m + 1)) / (1 - z)) volume 0 1 := by
      refine (hai.add h1).congr fun z _ => ?_
      simp only [ha, sub_add_cancel]
    simp only [ha]
    rw [intervalIntegral.integral_sub h2 h1, integral_mul_one_sub_pow_div,
      integral_mul_one_sub_pow]
  exact ⟨hai, hA⟩

/-- The regular part of `g → g g`. -/
private theorem integral_gluonPair_regular (m : ℕ) :
    ∫ z in (0 : ℝ)..1, z * (1 - z) * (1 - z ^ (m + 1) - (1 - z) ^ (m + 1))
      = 1 / 6 - 2 / (((m : ℝ) + 3) * ((m : ℝ) + 4)) := by
  have h1 : ∫ z in (0 : ℝ)..1, z * (1 - z) = 1 / 6 := by
    have := integral_mul_one_sub_pow 1
    simp only [pow_one, Nat.cast_one] at this
    rw [this]
    norm_num
  have h2 : ∫ z in (0 : ℝ)..1, z ^ (m + 2) * (1 - z) = 1 / (((m : ℝ) + 3) * ((m : ℝ) + 4)) := by
    have e : ∀ z : ℝ, z ^ (m + 2) * (1 - z) = z ^ (m + 2) - z ^ (m + 3) := fun z => by ring
    simp only [e]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow, integral_pow]
    have e1 : (m : ℝ) + 3 ≠ 0 := by positivity
    have e2 : (m : ℝ) + 4 ≠ 0 := by positivity
    have e3 : ((m + 2 : ℕ) : ℝ) + 1 = m + 3 := by push_cast; ring
    have e4 : ((m + 3 : ℕ) : ℝ) + 1 = m + 4 := by push_cast; ring
    rw [e3, e4]
    simp only [one_pow]
    field_simp
    ring
  have h3 : ∫ z in (0 : ℝ)..1, z * (1 - z) ^ (m + 2)
      = ∫ z in (0 : ℝ)..1, z ^ (m + 2) * (1 - z) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun w : ℝ => w ^ (m + 2) * (1 - w)) 1
    simp only [sub_sub_cancel, sub_self, sub_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun w _ => by ring
  have e : ∀ z : ℝ, z * (1 - z) * (1 - z ^ (m + 1) - (1 - z) ^ (m + 1))
      = z * (1 - z) - z ^ (m + 2) * (1 - z) - z * (1 - z) ^ (m + 2) := fun z => by ring
  simp only [e]
  have i : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable g volume 0 1 :=
    fun g hg => hg.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub ((i _ (by fun_prop)).sub (i _ (by fun_prop)))
    (i _ (by fun_prop)), intervalIntegral.integral_sub (i _ (by fun_prop)) (i _ (by fun_prop)),
    h1, h3, h2]
  ring

/-- The part of `g → g g` in the loss. -/
theorem integral_gluonPair_loss (m : ℕ) :
    IntegrableOn (fun z => gluonPairRate z * (1 - z ^ (m + 1) - (1 - z) ^ (m + 1)))
      (Ioo (0 : ℝ) 1) ∧
    ∫ z in Ioo (0 : ℝ) 1, gluonPairRate z * (1 - z ^ (m + 1) - (1 - z) ^ (m + 1))
      = 2 * gluonColour * ((harmonic (m + 2) : ℝ) - 1 - 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2))
          - 1 / (((m : ℝ) + 3) * ((m : ℝ) + 4)) + 1 / 12) := by
  set d : ℝ → ℝ := fun z => 1 - z ^ (m + 1) - (1 - z) ^ (m + 1) with hd
  -- the two poles
  set a : ℝ → ℝ := fun z => z * (1 - z ^ (m + 1)) / (1 - z) - z * (1 - z) ^ m with ha
  have hai : IntervalIntegrable a volume 0 1 := (integral_gluonPair_pole m).1
  have hA : ∫ z in (0 : ℝ)..1, a z
      = (harmonic (m + 2) : ℝ) - 1 - 1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) :=
    (integral_gluonPair_pole m).2
  have hb : ∫ z in (0 : ℝ)..1, a (1 - z) = ∫ z in (0 : ℝ)..1, a z := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  have hbi : IntervalIntegrable (fun z => a (1 - z)) volume 0 1 := by
    have := (hai.comp_sub_left 1).symm
    rwa [sub_self, sub_zero] at this
  -- the regular part
  set c : ℝ → ℝ := fun z => z * (1 - z) * d z with hc
  have hC : ∫ z in (0 : ℝ)..1, c z = 1 / 6 - 2 / (((m : ℝ) + 3) * ((m : ℝ) + 4)) :=
    integral_gluonPair_regular m
  have hci : IntervalIntegrable c volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ _ _
    simp only [hc, hd]
    fun_prop
  have hpt : EqOn (fun z => gluonPairRate z * d z)
      (fun z => gluonColour * (a z + a (1 - z) + c z)) (Ioo (0 : ℝ) 1) := by
    intro z hz
    have h0 : z ≠ 0 := hz.1.ne'
    have h1 : 1 - z ≠ 0 := (sub_pos.2 hz.2).ne'
    have e1 : a z + a (1 - z) = (z / (1 - z) + (1 - z) / z) * d z := by
      have e : d z = 1 - z ^ (m + 1) - (1 - z) * (1 - z) ^ m := by
        simp only [hd, pow_succ' (1 - z)]
      have e' : d z = 1 - z * z ^ m - (1 - z) ^ (m + 1) := by
        simp only [hd, pow_succ' z]
      have p : a z = z / (1 - z) * d z := by
        rw [e]
        simp only [ha]
        field_simp
      have q : a (1 - z) = (1 - z) / z * d z := by
        rw [e']
        simp only [ha, sub_sub_cancel]
        field_simp
        ring
      rw [p, q, add_mul]
    simp only [gluonPairRate, e1, hc]
    ring
  have hsum : IntervalIntegrable (fun z => gluonColour * (a z + a (1 - z) + c z)) volume 0 1 :=
    ((hai.add hbi).add hci).const_mul _
  refine ⟨?_, ?_⟩
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hsum).congr_fun
      hpt.symm measurableSet_Ioo
  rw [setIntegral_congr_fun measurableSet_Ioo hpt, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hai.add hbi) hci, intervalIntegral.integral_add hai hbi,
    hb, hA, hC]
  ring

/-- **The loss of the gluons and the beta function**: for `n ≥ 2` the integral of the loss is
`2 C_A (H_n - 1/(n(n-1)) - 1/((n+1)(n+2))) + b/2`, `b = runningCoefficient 3 n_f 0`. -/
theorem integral_gluonLoss (nf : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    ∫ z in Ioo (0 : ℝ) 1, (gluonPairRate z * (1 - z ^ (n - 1) - (1 - z) ^ (n - 1))
      + nf * quarkPairRate z) = gluonLoss nf n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by lia⟩
  rw [show m + 2 - 1 = m + 1 by lia]
  have h2 : IntegrableOn (fun z => (nf : ℝ) * quarkPairRate z) (Ioo (0 : ℝ) 1) := by
    refine (Continuous.continuousOn ?_).integrableOn_compact (μ := volume)
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) |>.mono_set Ioo_subset_Icc_self
    unfold quarkPairRate
    fun_prop
  have h3 : ∫ z in Ioo (0 : ℝ) 1, (nf : ℝ) * quarkPairRate z = nf / 3 := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp only [quarkPairRate, intervalIntegral.integral_const_mul,
      (integral_quarkPair_pow 0).1, quarkIndex]
    ring
  rw [integral_add (integral_gluonPair_loss m).1 h2, (integral_gluonPair_loss m).2, h3,
    gluonLoss, runningCoefficient]
  unfold gluonColour
  have e1 : ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) = ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
    push_cast
    ring
  have e2 : (((m + 2 : ℕ) : ℝ) + 1) * (((m + 2 : ℕ) : ℝ) + 2) = ((m : ℝ) + 3) * ((m : ℝ) + 4) := by
    push_cast
    ring
  rw [e1, e2]
  ring

private theorem quarkBranching_pow (m : ℕ) :
    quarkBranching (fun x => x ^ m) (fun _ => 0)
      = fun y => -anomalousDimension (m + 2) * y ^ m := by
  funext y
  have e : ∀ z : ℝ, splittingKernel z * (z * (z * y) ^ m + (1 - z) * 0 - y ^ m)
      = y ^ m * (splittingKernel z * (z ^ (m + 1) * 1 - 1)) := fun z => by
    rw [mul_pow, pow_succ']
    ring
  have e3 : ∫ z in Ioo (0 : ℝ) 1, splittingKernel z * (z ^ (m + 1) * 1 - 1)
      = splittingOperator (fun x => x ^ (m + 1)) 1 := by
    simp only [splittingOperator, mul_one, one_pow]
  simp only [quarkBranching, e, integral_const_mul, e3]
  rw [splittingOperator_pow, one_pow]
  ring

/-! ### The equations of the moments -/

variable {nf : ℕ} {S G : ℝ → Measure ℝ} {τ : ℝ}

/-- **The equations of the moments** `Σ_n = ∫ x^{n-2} dS`, `G_n = ∫ x^{n-2} dG`, `n = m + 2`. -/
theorem IsPairEvolution.hasDerivWithinAt_moments (h : IsPairEvolution nf S G) (m : ℕ)
    (hτ : 0 ≤ τ) :
    HasDerivWithinAt (fun τ => ∫ x, x ^ m ∂S τ)
      (-anomalousDimension (m + 2) * (∫ x, x ^ m ∂S τ)
        + nf * (∫ z in (0 : ℝ)..1, (z ^ 2 + (1 - z) ^ 2) * z ^ (m + 1)) * ∫ x, x ^ m ∂G τ)
      (Ici 0) τ ∧
    HasDerivWithinAt (fun τ => ∫ x, x ^ m ∂G τ)
      ((∫ z in Ioo (0 : ℝ) 1, splittingKernel z * (1 - z) ^ (m + 1)) * (∫ x, x ^ m ∂S τ)
        - gluonLoss nf (m + 2) * ∫ x, x ^ m ∂G τ) (Ici 0) τ := by
  have hp : ContDiffOn ℝ 1 (fun x : ℝ => x ^ m) (Icc 0 1) := (contDiff_id.pow m).contDiffOn
  have h0 : ContDiffOn ℝ 1 (fun _ : ℝ => (0 : ℝ)) (Icc 0 1) := contDiffOn_const
  have hqp : ∀ i : ℝ → ℝ, Continuous i → IntegrableOn i (Ioo (0 : ℝ) 1) := fun i hi =>
    hi.continuousOn.integrableOn_compact (μ := volume)
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) |>.mono_set Ioo_subset_Icc_self
  constructor
  · have hq := quarkBranching_pow m
    have hg : gluonBranching (fun (_ : Fin nf) (_ : Bool) (x : ℝ) => x ^ m) (fun _ => 0)
        = fun y => (nf : ℝ) * (∫ z in (0 : ℝ)..1, (z ^ 2 + (1 - z) ^ 2) * z ^ (m + 1)) * y ^ m := by
      funext y
      have e : ∀ z : ℝ, gluonPairRate z * (z * 0 + (1 - z) * 0 - 0)
          + ∑ _i : Fin nf, quarkPairRate z
            * (z * (z * y) ^ m + (1 - z) * ((1 - z) * y) ^ m - 0)
          = (nf * y ^ m) * (quarkPairRate z * (z ^ (m + 1) + (1 - z) ^ (m + 1))) := fun z => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
          pow_succ' z, pow_succ' (1 - z)]
        ring
      simp only [gluonBranching, e, integral_const_mul]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        (integral_quarkPair_pow m).2]
      ring
    have := h.evolves _ _ hp h0 τ hτ
    simpa only [hq, hg, integral_zero, add_zero, integral_const_mul] using this
  · have hq : quarkBranching (fun _ => 0) (fun x => x ^ m)
        = fun y => (∫ z in Ioo (0 : ℝ) 1, splittingKernel z * (1 - z) ^ (m + 1)) * y ^ m := by
      funext y
      have e : ∀ z : ℝ, splittingKernel z * (z * 0 + (1 - z) * ((1 - z) * y) ^ m - 0)
          = (splittingKernel z * (1 - z) ^ (m + 1)) * y ^ m := fun z => by
        rw [mul_pow, pow_succ' (1 - z)]
        ring
      simp only [quarkBranching, e, integral_mul_const]
    have hg : gluonBranching (fun (_ : Fin nf) (_ : Bool) _ => (0 : ℝ)) (fun x => x ^ m)
        = fun y => -gluonLoss nf (m + 2) * y ^ m := by
      funext y
      have e : ∀ z : ℝ, gluonPairRate z * (z * (z * y) ^ m + (1 - z) * ((1 - z) * y) ^ m - y ^ m)
          + ∑ _i : Fin nf, quarkPairRate z * (z * 0 + (1 - z) * 0 - y ^ m)
          = (-y ^ m) * (gluonPairRate z * (1 - z ^ (m + 2 - 1) - (1 - z) ^ (m + 2 - 1))
            + nf * quarkPairRate z) := fun z => by
        rw [show m + 2 - 1 = m + 1 by lia, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_pow, mul_pow, pow_succ' z, pow_succ' (1 - z)]
        ring
      simp only [gluonBranching, e, integral_const_mul,
        integral_gluonLoss nf (Nat.le_add_left 2 m)]
      ring
    have := h.evolves _ _ h0 hp τ hτ
    simp only [hq, hg, integral_zero, zero_add, integral_const_mul] at this
    exact this.congr_deriv (by ring)

/-! ### The momentum of the gluons -/

/-- The momentum of the gluons: it approaches `16 M/(16 + 3 n_f)`, `M` the total momentum, with
the rate `16/9 + n_f/3`. -/
theorem IsPairEvolution.gluonMomentum_eq (h : IsPairEvolution nf S G) (hτ : 0 ≤ τ) :
    (G τ).real univ
      = 16 * ((S 0).real univ + (G 0).real univ) / (16 + 3 * nf)
        + ((G 0).real univ - 16 * ((S 0).real univ + (G 0).real univ) / (16 + 3 * nf))
          * exp (-(16 / 9 + nf / 3) * τ) := by
  set M := (S 0).real univ + (G 0).real univ with hM
  set g := fun t => (G t).real univ - 16 * M / (16 + 3 * nf) with hg
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g (-(16 / 9 + nf / 3) * g t) (Ici 0) t := by
    intro t ht
    have h1 := (h.hasDerivWithinAt_moments 0 ht).2
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one] at h1
    have e1 : ∫ z in Ioo (0 : ℝ) 1, splittingKernel z * (1 - z) ^ (0 + 1) = 16 / 9 := by
      have e : EqOn (fun z => splittingKernel z * (1 - z) ^ (0 + 1))
          (fun z => colourFactor * (1 + z ^ 2)) (Ioo (0 : ℝ) 1) := fun z hz => by
        have := (sub_pos.2 hz.2).ne'
        simp only [splittingKernel, zero_add, pow_one]
        field_simp
      rw [setIntegral_congr_fun measurableSet_Ioo e, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow]
      norm_num [colourFactor]
    have e2 : gluonLoss nf (0 + 2) = nf / 3 := by
      have h2 : harmonic 2 = 3 / 2 := by norm_num [harmonic, Finset.sum_range_succ]
      simp only [gluonLoss, zero_add, h2, runningCoefficient, gluonColour]
      push_cast
      ring
    have e3 : (S t).real univ = M - (G t).real univ := eq_sub_of_add_eq (h.momentum_eq ht)
    rw [e1, e2, e3] at h1
    refine (h1.sub_const (16 * M / (16 + 3 * nf))).congr_deriv ?_
    have : (16 : ℝ) + 3 * nf ≠ 0 := by positivity
    simp only [hg]
    field_simp
    ring
  have := eq_mul_exp_neg_of_hasDerivWithinAt hd hτ
  simp only [hg] at this
  linear_combination this

/-- **The share of the gluons in the momentum tends to `16/(16 + 3 n_f)`**, whatever it was at the
start. -/
theorem IsPairEvolution.tendsto_gluonShare (h : IsPairEvolution nf S G)
    (hM : (S 0).real univ + (G 0).real univ ≠ 0) :
    Tendsto (fun τ => (G τ).real univ / ((S τ).real univ + (G τ).real univ)) atTop
      (𝓝 (16 / (16 + 3 * nf))) := by
  set M := (S 0).real univ + (G 0).real univ with hM'
  have h1 : Tendsto (fun τ : ℝ => exp (-(16 / 9 + nf / 3) * τ)) atTop (𝓝 0) := by
    have : (0 : ℝ) < 16 / 9 + nf / 3 := by positivity
    refine tendsto_exp_atBot.comp ?_
    exact Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos this) tendsto_id
  have h2 := ((h1.const_mul ((G 0).real univ - 16 * M / (16 + 3 * nf))).const_add
    (16 * M / (16 + 3 * nf))).div_const M
  have e : (16 * M / (16 + 3 * nf)
      + ((G 0).real univ - 16 * M / (16 + 3 * nf)) * 0) / M = 16 / (16 + 3 * nf) := by
    have : (16 : ℝ) + 3 * nf ≠ 0 := by positivity
    field_simp
    ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  rw [h.momentum_eq hτ, h.gluonMomentum_eq hτ]

/-! ### Quarks minus antiquarks -/

/-- The gluons make no difference between a quark and an antiquark: test functions that are
opposite on them are not produced. -/
private theorem gluonBranching_opposite (i : Fin nf) (m : ℕ) :
    gluonBranching (fun j b x => if j = i then (if b then -x ^ m else x ^ m) else 0)
      (fun _ => 0) = fun _ => 0 := by
  set f : Fin nf → Bool → ℝ → ℝ := fun j b x =>
    if j = i then (if b then -x ^ m else x ^ m) else 0 with hf
  funext y
  set w : ℝ → ℝ := fun z => quarkPairRate z * (z * (z * y) ^ m) with hw
  have e : ∀ z : ℝ, gluonPairRate z * (z * 0 + (1 - z) * 0 - 0)
      + ∑ j, quarkPairRate z * (z * f j false (z * y) + (1 - z) * f j true ((1 - z) * y) - 0)
      = w z - w (1 - z) := by
    intro z
    rw [Fintype.sum_eq_single i fun j hj => by simp [hf, hj]]
    simp only [hf, hw, ite_true, Bool.false_eq_true, ite_false, quarkPairRate, sub_sub_cancel]
    ring
  have hwc : Continuous w := by
    simp only [hw, quarkPairRate]
    fun_prop
  have hwc' : Continuous fun z => w (1 - z) := hwc.comp (by fun_prop)
  simp only [gluonBranching, e]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (hwc.intervalIntegrable _ _)
      (hwc'.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero, sub_self]

/-- **Quarks minus antiquarks**: let the momentum distributions of a flavour `i` differ at the
start by `x (ρ₊ - ρ₋)`, `ρ₊`, `ρ₋` finite distributions of the number of quarks. Then at all
scales they differ by `x (μ - ν)`, where `(μ, ν)` obeys the equation of the number densities, in
which there are no gluons, and the number `μ - ν` stays the same. -/
theorem IsPartonEvolution.netNumber {Q : Fin nf → Bool → ℝ → Measure ℝ}
    (h : IsPartonEvolution nf Q G) (i : Fin nf) {ρp ρm : Measure ℝ} [IsFiniteMeasure ρp]
    [IsFiniteMeasure ρm] (hp : ∀ᵐ x ∂ρp, x ∈ Icc (0 : ℝ) 1) (hm : ∀ᵐ x ∂ρm, x ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ m : ℕ, (∫ x, x ^ m ∂Q i false 0) - ∫ x, x ^ m ∂Q i true 0
      = (∫ x, x ^ (m + 1) ∂ρp) - ∫ x, x ^ (m + 1) ∂ρm) :
    ∃ μ ν : ℝ → Measure ℝ, IsQuarkEvolution μ ν ∧ μ 0 = ρp ∧ ν 0 = ρm ∧ ∀ τ : ℝ, 0 ≤ τ →
      (∀ m : ℕ, (∫ x, x ^ m ∂Q i false τ) - ∫ x, x ^ m ∂Q i true τ = quarkMoment μ ν (m + 2) τ)
        ∧ (μ τ).real univ - (ν τ).real univ = ρp.real univ - ρm.real univ := by
  obtain ⟨μ, hμ, hμ0⟩ := exists_isQuarkEvolution ρp hp
  obtain ⟨ν, hν, hν0⟩ := exists_isQuarkEvolution ρm hm
  have hs := hμ.sub hν
  refine ⟨μ, ν, hs, hμ0, hν0, fun τ hτ => ⟨fun m => ?_, ?_⟩⟩
  swap
  · have := hs.number_eq hτ
    simpa [quarkMoment, hμ0, hν0] using this
  set D := fun t => (∫ x, x ^ m ∂Q i false t) - ∫ x, x ^ m ∂Q i true t with hD
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt D (-anomalousDimension (m + 2) * D t)
      (Ici 0) t := by
    intro t ht
    set f : Fin nf → Bool → ℝ → ℝ := fun j b x =>
      if j = i then (if b then -x ^ m else x ^ m) else 0 with hf
    have hfc : ∀ j b, ContDiffOn ℝ 1 (f j b) (Icc 0 1) := by
      intro j b
      have hp : ContDiffOn ℝ 1 (fun x : ℝ => x ^ m) (Icc 0 1) := (contDiff_id.pow m).contDiffOn
      simp only [hf]
      split_ifs
      exacts [hp.neg, hp, contDiffOn_const]
    have h1 := h.evolves f (fun _ => 0) hfc contDiffOn_const t ht
    have hsum : ∀ F : Fin nf → Bool → ℝ, (∀ j b, j ≠ i → F j b = 0) →
        ∑ j, ∑ b, F j b = F i false + F i true := fun F hF => by
      rw [Fintype.sum_eq_single i fun j hj => by simp [hF j _ hj], Fintype.sum_bool, add_comm]
    have hq : ∀ (j : Fin nf) (b : Bool), quarkBranching (f j b) (fun _ => 0)
        = fun y => -anomalousDimension (m + 2) * f j b y := by
      intro j b
      have key := quarkBranching_pow m
      have kneg : quarkBranching (fun x => -x ^ m) (fun _ => 0)
          = fun y => -anomalousDimension (m + 2) * -y ^ m := by
        funext y
        have : quarkBranching (fun x => -x ^ m) (fun _ => 0) y
            = -quarkBranching (fun x => x ^ m) (fun _ => 0) y := by
          simp only [quarkBranching, ← integral_neg]
          congr 1
          funext z
          ring
        rw [this, key]
        ring
      simp only [hf]
      split_ifs
      · exact kneg
      · exact key
      · funext y
        simp [quarkBranching]
    have hg : gluonBranching f (fun _ => 0) = fun _ => 0 := gluonBranching_opposite i m
    have hL : ∀ t, ∑ j, ∑ b, ∫ x, f j b x ∂Q j b t = D t := fun t => by
      rw [hsum _ fun j b hj => by simp [hf, hj]]
      simp [hf, hD, integral_neg, sub_eq_add_neg]
    have hR : ∑ j, ∑ b, ∫ x, quarkBranching (f j b) (fun _ => 0) x ∂Q j b t
        = -anomalousDimension (m + 2) * D t := by
      simp only [hq, integral_const_mul, ← Finset.mul_sum, hL]
    simp only [hL, hR, hg, integral_zero, add_zero] at h1
    exact h1
  have h1 := eq_mul_exp_neg_of_hasDerivWithinAt hd hτ
  have h2 := hs.moment_eq (n := m + 2) (by lia) hτ
  have h3 : D 0 = quarkMoment μ ν (m + 2) 0 := by
    simp only [hD, quarkMoment, hμ0, hν0, show m + 2 - 1 = m + 1 by lia, h0]
  simp only [hD] at h1 h3
  rw [h1, h2, h3]

end PhysicsMath.ParticlePhysics.Partons
