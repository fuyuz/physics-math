module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.Mathematics.GlobalFlow

/-!
# Commensurate or not: a density wave on a periodic substrate

The static energy of a phase `φ` on `[0, L]` is `∫ (φ'²/2 + V (1 - cos φ) - δ φ')`: a chain of
Frenkel and Kontorova, or a charge density wave on the crystal lattice, that would rather have the
mean slope `δ` than follow the substrate. For `|δ| ≤ δ_c = 4√V/π` the energy is bounded below
independently of the length: the structure stays locked. For `δ > δ_c` the lowest energy per length
is `-h < 0`, where `h > 0` is the solution of `∫₀^{2π} √(2V(1 - cos y) + 2h) dy = 2πδ`: it is
reached by the solutions of `φ'²/2 = V (1 - cos φ) + h`, an array of solitons. As `δ → δ_c`, `h` and
the mean slope tend to `0`: the transition is continuous.

## Physical assumptions
The energy is an **input** that describes the model (Frank and van der Merwe): one phase field in
the continuum, at zero temperature, with a single harmonic of the substrate potential.

## Main definitions
- `substrateEnergy V δ φ L`
- `solitonSpeed V h y = √(2V(1 - cos y) + 2h)`, `periodLength V h`, `actionIntegral V h`
- `criticalMisfit V = 4√V/π`

## Main results
- `neg_le_substrateEnergy`: below the critical misfit the energy is bounded
- `neg_le_substrateEnergy_of_bounded`: a locked state does not profit from any misfit
- `existsUnique_actionIntegral_eq`: the condition for `h`
- `exists_neg_sub_le_substrateEnergy`, `exists_soliton_lattice`: the lowest energy per length is
  `-h`
- `exists_misfit_bound`: the transition is continuous

## Not covered
Higher commensurability, the discreteness of the lattice (devil's staircase), and the dynamics.

## References
- F. C. Frank, J. H. van der Merwe, *One-dimensional dislocations. II. Misfitting monolayers and
  oriented overgrowth*, Proc. R. Soc. Lond. A **198**, 216 (1949), doi 10.1098/rspa.1949.0096
-/

@[expose] public section

open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology NNReal

namespace PhysicsMath.CondensedMatter.ChargeDensityWaves

/-- The energy `∫₀^L (φ'²/2 + V(1 - cos φ) - δ φ')` of a phase `φ` on `[0, L]`. -/
noncomputable def substrateEnergy (V δ : ℝ) (φ : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (deriv φ x ^ 2 / 2 + V * (1 - cos (φ x)) - δ * deriv φ x)

/-- The slope `√(2V(1 - cos y) + 2h)` of a solution of `φ'²/2 = V (1 - cos φ) + h` where `φ = y`. -/
noncomputable def solitonSpeed (V h y : ℝ) : ℝ := √(2 * V * (1 - cos y) + 2 * h)

/-- The length `∫₀^{2π} dy/φ'` in which the phase of such a solution advances by `2π`. -/
noncomputable def periodLength (V h : ℝ) : ℝ := ∫ y in (0 : ℝ)..2 * π, (solitonSpeed V h y)⁻¹

/-- `∫₀^{2π} √(2V(1 - cos y) + 2h) dy`. -/
noncomputable def actionIntegral (V h : ℝ) : ℝ := ∫ y in (0 : ℝ)..2 * π, solitonSpeed V h y

/-- The critical misfit `δ_c = 4√V/π`. -/
noncomputable def criticalMisfit (V : ℝ) : ℝ := 4 * √V / π

variable {V δ h h' y L : ℝ} {φ : ℝ → ℝ}

theorem continuous_solitonSpeed (V h : ℝ) : Continuous (solitonSpeed V h) := by
  unfold solitonSpeed
  fun_prop

private theorem periodic_solitonSpeed (V h : ℝ) : Function.Periodic (solitonSpeed V h) (2 * π) :=
  fun y => by rw [solitonSpeed, solitonSpeed, cos_add_two_pi]

private theorem radicand_nonneg (hV : 0 ≤ V) (hh : 0 ≤ h) (y : ℝ) :
    0 ≤ 2 * V * (1 - cos y) + 2 * h := by
  have := mul_nonneg hV (sub_nonneg.mpr (cos_le_one y))
  linarith

private theorem sq_solitonSpeed (hV : 0 ≤ V) (hh : 0 ≤ h) (y : ℝ) :
    solitonSpeed V h y ^ 2 = 2 * V * (1 - cos y) + 2 * h :=
  sq_sqrt (radicand_nonneg hV hh y)

private theorem solitonSpeed_pos (hV : 0 ≤ V) (hh : 0 < h) (y : ℝ) : 0 < solitonSpeed V h y := by
  refine sqrt_pos.mpr ?_
  have := mul_nonneg hV (sub_nonneg.mpr (cos_le_one y))
  linarith

private theorem continuous_inv_solitonSpeed (hV : 0 ≤ V) (hh : 0 < h) :
    Continuous fun y => (solitonSpeed V h y)⁻¹ :=
  (continuous_solitonSpeed V h).inv₀ fun y => (solitonSpeed_pos hV hh y).ne'

theorem periodLength_pos (hV : 0 ≤ V) (hh : 0 < h) : 0 < periodLength V h :=
  intervalIntegral_pos_of_pos
    ((continuous_inv_solitonSpeed hV hh).intervalIntegrable _ _)
    (fun y => inv_pos.mpr (solitonSpeed_pos hV hh y)) two_pi_pos

/-- At `h = 0` the action is `8√V = 2π δ_c`. -/
theorem actionIntegral_zero (hV : 0 ≤ V) : actionIntegral V 0 = 2 * π * criticalMisfit V := by
  have e : EqOn (solitonSpeed V 0) (fun y => 2 * √V * sin (y / 2)) (uIcc 0 (2 * π)) := by
    intro y hy
    rw [uIcc_of_le two_pi_pos.le] at hy
    have hs : 0 ≤ sin (y / 2) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [hy.1]) (by linarith [hy.2])
    have h1 : 2 * V * (1 - cos y) + 2 * 0 = (2 * √V * sin (y / 2)) ^ 2 := by
      have h2 := cos_two_mul' (y / 2)
      rw [mul_div_cancel₀ y two_ne_zero] at h2
      have h3 := sin_sq_add_cos_sq (y / 2)
      rw [mul_pow, mul_pow, sq_sqrt hV, h2]
      linear_combination (-2 * V) * h3
    show √(2 * V * (1 - cos y) + 2 * 0) = _
    rw [h1, sqrt_sq (mul_nonneg (by positivity) hs)]
  rw [actionIntegral, integral_congr e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun y => sin y) two_ne_zero, integral_sin, zero_div,
    mul_div_cancel_left₀ π two_ne_zero, cos_zero, cos_pi, criticalMisfit, smul_eq_mul]
  field_simp
  ring

private theorem solitonSpeed_mono (hhh : h ≤ h') (y : ℝ) :
    solitonSpeed V h y ≤ solitonSpeed V h' y :=
  sqrt_le_sqrt (by linarith)

theorem strictMonoOn_actionIntegral (hV : 0 ≤ V) : StrictMonoOn (actionIntegral V) (Ici 0) := by
  intro a (ha : 0 ≤ a) b _ hab
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt two_pi_pos
    (continuous_solitonSpeed V a).continuousOn (continuous_solitonSpeed V b).continuousOn
    (fun y _ => solitonSpeed_mono hab.le y) ⟨0, left_mem_Icc.mpr two_pi_pos.le, ?_⟩
  refine sqrt_lt_sqrt (radicand_nonneg hV ha 0) (by linarith)

theorem continuous_actionIntegral (V : ℝ) : Continuous (actionIntegral V) := by
  refine continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  unfold Function.uncurry solitonSpeed
  fun_prop

/-- **The condition for the best `h`** has exactly one solution above the critical misfit:
`∫₀^{2π} √(2V(1 - cos y) + 2h) dy = 2π δ` with `h > 0`. -/
theorem existsUnique_actionIntegral_eq (hV : 0 ≤ V) (hδ : criticalMisfit V < δ) :
    ∃! h, 0 < h ∧ actionIntegral V h = 2 * π * δ := by
  have hδ0 : 0 < δ := lt_of_le_of_lt (by unfold criticalMisfit; positivity) hδ
  have h0 : actionIntegral V 0 < 2 * π * δ := by
    rw [actionIntegral_zero hV]
    exact mul_lt_mul_of_pos_left hδ two_pi_pos
  have h1 : 2 * π * δ ≤ actionIntegral V (δ ^ 2 / 2) := by
    have e : (∫ _ in (0 : ℝ)..2 * π, δ) = 2 * π * δ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [← e]
    refine integral_mono_on two_pi_pos.le intervalIntegrable_const
      ((continuous_solitonSpeed V _).intervalIntegrable _ _) fun y _ => ?_
    refine le_sqrt_of_sq_le ?_
    have := mul_nonneg hV (sub_nonneg.mpr (cos_le_one y))
    linarith
  obtain ⟨h, ⟨ha, -⟩, he⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ δ ^ 2 / 2)
    (continuous_actionIntegral V).continuousOn ⟨h0.le, h1⟩
  have hpos : 0 < h := lt_of_le_of_ne ha fun e => h0.ne (e ▸ he)
  refine ⟨h, ⟨hpos, he⟩, fun k hk => ?_⟩
  exact (strictMonoOn_actionIntegral hV).injOn hk.1.le hpos.le (hk.2.trans he.symm)

/-- The energy, written with the phase as a new variable: if `f ≥ 0` with
`f² = 2V(1 - cos y) + 2h`, then `E = ∫ (φ' - f(φ))²/2 + ∫_{φ(0)}^{φ(L)} (f - δ) - h L`. -/
private theorem substrateEnergy_eq (hV : 0 ≤ V) (hh : 0 ≤ h) (hφ : ContDiff ℝ 1 φ) (δ L : ℝ) :
    substrateEnergy V δ φ L
      = (∫ x in (0 : ℝ)..L, (deriv φ x - solitonSpeed V h (φ x)) ^ 2 / 2)
        + (∫ y in φ 0..φ L, (solitonSpeed V h y - δ)) - h * L := by
  have hc : Continuous φ := hφ.continuous
  have hc' : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hs := continuous_solitonSpeed V h
  have h1 : IntervalIntegrable (fun x => (deriv φ x - solitonSpeed V h (φ x)) ^ 2 / 2)
      volume 0 L := (by fun_prop : Continuous _).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x => (solitonSpeed V h (φ x) - δ) * deriv φ x) volume 0 L :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h3 : (∫ y in φ 0..φ L, (solitonSpeed V h y - δ))
      = ∫ x in (0 : ℝ)..L, (solitonSpeed V h (φ x) - δ) * deriv φ x :=
    (integral_comp_mul_deriv (g := fun y => solitonSpeed V h y - δ)
      (fun x _ => (hφ.differentiable one_ne_zero x).hasDerivAt) hc'.continuousOn
      (by fun_prop)).symm
  have h4 : (∫ _ in (0 : ℝ)..L, h) = h * L := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rw [h3, ← h4, ← integral_add h1 h2, ← integral_sub (h1.add h2) intervalIntegrable_const]
  refine integral_congr fun x _ => ?_
  have h5 := sq_solitonSpeed hV hh (φ x)
  linear_combination (-(1 : ℝ) / 2) * h5

private theorem integral_le_substrateEnergy (hV : 0 ≤ V) (hh : 0 ≤ h) (hφ : ContDiff ℝ 1 φ)
    (δ : ℝ) (hL : 0 ≤ L) :
    (∫ y in φ 0..φ L, (solitonSpeed V h y - δ)) - h * L ≤ substrateEnergy V δ φ L := by
  rw [substrateEnergy_eq hV hh hφ]
  have h0 : 0 ≤ ∫ x in (0 : ℝ)..L, (deriv φ x - solitonSpeed V h (φ x)) ^ 2 / 2 :=
    integral_nonneg hL fun x _ => by positivity
  linarith

/-- The action over an interval of length `b - a ≥ 0` is at least `δ_c (b - a) - 8√V`. -/
private theorem le_integral_solitonSpeed_zero (hV : 0 ≤ V) {a b : ℝ} (hab : a ≤ b) :
    criticalMisfit V * (b - a) - 2 * π * criticalMisfit V
      ≤ ∫ y in a..b, solitonSpeed V 0 y := by
  have hs := continuous_solitonSpeed V 0
  have hδc : 0 ≤ criticalMisfit V := by
    unfold criticalMisfit
    positivity
  have hper := periodic_solitonSpeed V 0
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊(b - a) / (2 * π)⌋₊ := ⟨_, rfl⟩
  have hnb : (n : ℝ) * (2 * π) ≤ b - a := by
    rw [← le_div_iff₀ two_pi_pos, hn]
    exact Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) two_pi_pos.le)
  have hbn : b - a < (n + 1 : ℝ) * (2 * π) := by
    rw [← div_lt_iff₀ two_pi_pos, hn]
    exact Nat.lt_floor_add_one _
  have h1 : (∫ y in a..a + n * (2 * π), solitonSpeed V 0 y) = n * actionIntegral V 0 := by
    have h := hper.intervalIntegral_add_zsmul_eq n a (hs.intervalIntegrable)
    rw [natCast_zsmul, nsmul_eq_mul, natCast_zsmul, nsmul_eq_mul] at h
    rw [h, hper.intervalIntegral_add_eq a 0, zero_add, actionIntegral]
  have h2 : 0 ≤ ∫ y in a + n * (2 * π)..b, solitonSpeed V 0 y :=
    integral_nonneg (by linarith) fun y _ => sqrt_nonneg _
  have h3 := integral_add_adjacent_intervals (a := a) (b := a + n * (2 * π)) (c := b)
    (hs.intervalIntegrable (μ := volume) _ _) (hs.intervalIntegrable _ _)
  rw [← h3, h1, actionIntegral_zero hV]
  have h4 := mul_le_mul_of_nonneg_left hbn.le hδc
  have h5 : criticalMisfit V * ((n + 1 : ℝ) * (2 * π))
      = n * (2 * π * criticalMisfit V) + 2 * π * criticalMisfit V := by ring
  linarith

/-- **Locked below the critical misfit**: for `|δ| ≤ δ_c` the energy is bounded below by a constant
that depends neither on the length nor on the state. -/
theorem neg_le_substrateEnergy (hV : 0 ≤ V) (hδ : |δ| ≤ criticalMisfit V) (hφ : ContDiff ℝ 1 φ)
    (hL : 0 ≤ L) : -(2 * π * criticalMisfit V) ≤ substrateEnergy V δ φ L := by
  obtain ⟨hδ1, hδ2⟩ := abs_le.mp hδ
  have hs := continuous_solitonSpeed V 0
  have hc' : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hc : Continuous φ := hφ.continuous
  -- both signs of the square
  have key : ∀ σ : ℝ, σ ^ 2 = 1 →
      σ * (∫ y in φ 0..φ L, solitonSpeed V 0 y) - δ * (φ L - φ 0) ≤ substrateEnergy V δ φ L := by
    intro σ hσ
    have h1 : (∫ y in φ 0..φ L, solitonSpeed V 0 y)
        = ∫ x in (0 : ℝ)..L, solitonSpeed V 0 (φ x) * deriv φ x :=
      (integral_comp_mul_deriv (g := solitonSpeed V 0)
        (fun x _ => (hφ.differentiable one_ne_zero x).hasDerivAt) hc'.continuousOn hs).symm
    have h2 : (∫ x in (0 : ℝ)..L, deriv φ x) = φ L - φ 0 :=
      integral_deriv_eq_sub (fun x _ => hφ.differentiable one_ne_zero x)
        (hc'.intervalIntegrable _ _)
    have i1 : IntervalIntegrable (fun x => σ * (solitonSpeed V 0 (φ x) * deriv φ x)) volume 0 L :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x => δ * deriv φ x) volume 0 L :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [h1, ← h2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← integral_sub i1 i2, substrateEnergy]
    refine integral_mono_on hL (i1.sub i2) ((by fun_prop : Continuous _).intervalIntegrable _ _)
      fun x _ => ?_
    have h5 := sq_solitonSpeed hV le_rfl (φ x)
    have h6 := sq_nonneg (deriv φ x - σ * solitonSpeed V 0 (φ x))
    have h7 : (deriv φ x - σ * solitonSpeed V 0 (φ x)) ^ 2
        = deriv φ x ^ 2 - 2 * (σ * (solitonSpeed V 0 (φ x) * deriv φ x))
          + σ ^ 2 * solitonSpeed V 0 (φ x) ^ 2 := by ring
    rw [hσ, one_mul] at h7
    linarith
  rcases le_total (φ 0) (φ L) with hab | hab
  · have h1 := key 1 (one_pow 2)
    have h2 := le_integral_solitonSpeed_zero hV hab
    have h3 := mul_le_mul_of_nonneg_right hδ2 (sub_nonneg.mpr hab)
    linarith
  · have h1 := key (-1) neg_one_sq
    have h2 := le_integral_solitonSpeed_zero hV hab
    have h3 := mul_le_mul_of_nonneg_right (neg_le.mp hδ1) (sub_nonneg.mpr hab)
    rw [integral_symm (φ L)] at h1
    linarith

/-- **A locked state does not profit from a misfit**: if the phase at the ends differs by at most
`M`, the energy is at least `-|δ| M` for every length. -/
theorem neg_le_substrateEnergy_of_bounded (hV : 0 ≤ V) (hφ : ContDiff ℝ 1 φ) (hL : 0 ≤ L) {M : ℝ}
    (hM : |φ L - φ 0| ≤ M) (δ : ℝ) : -(|δ| * M) ≤ substrateEnergy V δ φ L := by
  have hc' : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hc : Continuous φ := hφ.continuous
  have h2 : (∫ x in (0 : ℝ)..L, deriv φ x) = φ L - φ 0 :=
    integral_deriv_eq_sub (fun x _ => hφ.differentiable one_ne_zero x)
      (hc'.intervalIntegrable _ _)
  have h1 : -(δ * (φ L - φ 0)) ≤ substrateEnergy V δ φ L := by
    rw [← h2, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg,
      substrateEnergy]
    refine integral_mono_on hL ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun x _ => ?_
    have h3 := mul_nonneg hV (sub_nonneg.mpr (cos_le_one (φ x)))
    have h4 := sq_nonneg (deriv φ x)
    linarith
  have h3 : δ * (φ L - φ 0) ≤ |δ| * M :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hM (abs_nonneg _))
  linarith

/-- **The lowest energy, from below**: with the `h` of the condition, `E ≥ -h L - C` for all states
of all lengths. -/
theorem exists_neg_sub_le_substrateEnergy (hV : 0 ≤ V) (hh : 0 < h)
    (he : actionIntegral V h = 2 * π * δ) :
    ∃ C, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → ∀ L, 0 ≤ L → -h * L - C ≤ substrateEnergy V δ φ L := by
  have hs := continuous_solitonSpeed V h
  have hsd : Continuous fun y => solitonSpeed V h y - δ := hs.sub continuous_const
  set P : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..z, (solitonSpeed V h y - δ) with hP
  have hper : Function.Periodic (fun y => solitonSpeed V h y - δ) (2 * π) := fun y => by
    simp only [periodic_solitonSpeed V h y]
  have h0 : (∫ y in (0 : ℝ)..2 * π, (solitonSpeed V h y - δ)) = 0 := by
    rw [integral_sub (hs.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← actionIntegral, he, sub_self]
  have hPper : Function.Periodic P (2 * π) := fun z => by
    simp only [hP]
    rw [← integral_add_adjacent_intervals (hsd.intervalIntegrable 0 z)
      (hsd.intervalIntegrable z (z + 2 * π)), hper.intervalIntegral_add_eq z 0, zero_add, h0,
      add_zero]
  have hPc : Continuous P := continuous_primitive (fun _ _ => hsd.intervalIntegrable _ _) 0
  obtain ⟨C, hC⟩ := (hPper.compact_of_continuous two_pi_pos.ne' hPc).isBounded.exists_norm_le
  refine ⟨2 * C, fun φ hφ L hL => ?_⟩
  have h1 := integral_le_substrateEnergy hV hh.le hφ δ hL
  have h2 : (∫ y in φ 0..φ L, (solitonSpeed V h y - δ)) = P (φ L) - P (φ 0) :=
    (integral_interval_sub_left (hsd.intervalIntegrable _ _) (hsd.intervalIntegrable _ _)).symm
  have h3 := abs_le.mp (hC _ (mem_range_self (φ L)))
  have h4 := abs_le.mp (hC _ (mem_range_self (φ 0)))
  linarith [h3.1, h4.2]

/-- **The soliton lattice**: the solution of `φ' = √(2V(1 - cos φ) + 2h)` from `0` advances by
`2πn` over the length `n · periodLength V h`, and with the `h` of the condition its energy is
exactly `-h` times that length. -/
theorem exists_soliton_lattice (hV : 0 ≤ V) (hh : 0 < h) (he : actionIntegral V h = 2 * π * δ) :
    ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ ContDiff ℝ 1 φ ∧
      (∀ x, HasDerivAt φ (solitonSpeed V h (φ x)) x) ∧
      ∀ n : ℕ, φ (n * periodLength V h) = 2 * π * n ∧
        substrateEnergy V δ φ (n * periodLength V h) = -h * (n * periodLength V h) := by
  have hs := continuous_solitonSpeed V h
  have hpos := solitonSpeed_pos hV hh
  have hd : ∀ y, HasDerivAt (solitonSpeed V h)
      (2 * V * sin y / (2 * solitonSpeed V h y)) y := fun y => by
    have h1 : HasDerivAt (fun y => 2 * V * (1 - cos y) + 2 * h) (2 * V * sin y) y := by
      simpa using (((hasDerivAt_cos y).const_sub 1).const_mul (2 * V)).add_const (2 * h)
    exact h1.sqrt (sqrt_pos.mp (hpos y)).ne'
  have hlip : LipschitzWith (V / √(2 * h)).toNNReal (solitonSpeed V h) := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun y => (hd y).differentiableAt) fun y => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, (hd y).deriv, Real.norm_eq_abs,
      Real.coe_toNNReal _ (div_nonneg hV (sqrt_nonneg _)), abs_div, abs_mul, abs_of_nonneg
      (by linarith : (0 : ℝ) ≤ 2 * V), abs_of_pos (mul_pos two_pos (hpos y)),
      mul_assoc, mul_div_mul_left _ _ two_ne_zero]
    refine div_le_div₀ hV ?_ (sqrt_pos.mpr (by linarith)) ?_
    · exact mul_le_of_le_one_right hV (abs_sin_le_one y)
    · refine sqrt_le_sqrt ?_
      have := mul_nonneg hV (sub_nonneg.mpr (cos_le_one y))
      linarith
  obtain ⟨φ, h0, hφ⟩ := Mathematics.exists_hasDerivAt_of_lipschitzWith hlip 0
  have hdiff : Differentiable ℝ φ := fun x => (hφ x).differentiableAt
  have hderiv : deriv φ = fun x => solitonSpeed V h (φ x) := funext fun x => (hφ x).deriv
  have hcd : ContDiff ℝ 1 φ := contDiff_one_iff_deriv.mpr
    ⟨hdiff, hderiv ▸ hs.comp hdiff.continuous⟩
  refine ⟨φ, h0, hcd, hφ, fun n => ?_⟩
  -- the length that belongs to a value of the phase
  set X : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..z, (solitonSpeed V h y)⁻¹ with hX
  have hi := continuous_inv_solitonSpeed hV hh
  have hXd : ∀ z, HasDerivAt X (solitonSpeed V h z)⁻¹ z := fun z =>
    (hi.integral_hasStrictDerivAt 0 z).hasDerivAt
  have hXφ : ∀ x, X (φ x) = x := by
    have h1 : ∀ x, HasDerivAt (fun x => X (φ x) - x) 0 x := fun x => by
      refine (((hXd (φ x)).comp x (hφ x)).sub (hasDerivAt_id x)).congr_deriv ?_
      rw [inv_mul_cancel₀ (hpos _).ne', sub_self]
    intro x
    have h2 := is_const_of_deriv_eq_zero (fun x => (h1 x).differentiableAt)
      (fun x => (h1 x).deriv) x 0
    have h3 : X (φ 0) = 0 := by rw [h0, hX]; exact integral_same
    rwa [h3, sub_zero, sub_eq_zero] at h2
  have hXmono : StrictMono X := strictMono_of_deriv_pos fun z => by
    rw [(hXd z).deriv]
    exact inv_pos.mpr (hpos z)
  have hper : Function.Periodic (fun y => (solitonSpeed V h y)⁻¹) (2 * π) := fun y => by
    simp only [periodic_solitonSpeed V h y]
  have hmult : ∀ {g : ℝ → ℝ}, Function.Periodic g (2 * π) → Continuous g →
      (∫ y in (0 : ℝ)..n * (2 * π), g y) = n * ∫ y in (0 : ℝ)..2 * π, g y := by
    intro g hg hgc
    have h := hg.intervalIntegral_add_zsmul_eq n 0 (hgc.intervalIntegrable)
    rw [natCast_zsmul, nsmul_eq_mul, natCast_zsmul, nsmul_eq_mul] at h
    simpa only [zero_add] using h
  have hXn : X (n * (2 * π)) = n * periodLength V h := hmult hper hi
  have hn : φ (n * periodLength V h) = n * (2 * π) :=
    hXmono.injective (by rw [hXφ, hXn])
  refine ⟨by rw [hn]; ring, ?_⟩
  have hz : (∫ x in (0 : ℝ)..n * periodLength V h,
      (deriv φ x - solitonSpeed V h (φ x)) ^ 2 / 2) = 0 := by
    rw [hderiv]
    simp
  have hsp : Function.Periodic (fun y => solitonSpeed V h y - δ) (2 * π) := fun y => by
    simp only [periodic_solitonSpeed V h y]
  have h0' : (∫ y in (0 : ℝ)..2 * π, (solitonSpeed V h y - δ)) = 0 := by
    rw [integral_sub (hs.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← actionIntegral, he, sub_self]
  have h1 : (∫ y in φ 0..φ (n * periodLength V h), (solitonSpeed V h y - δ)) = 0 := by
    rw [h0, hn, hmult hsp (hs.sub continuous_const), h0', mul_zero]
  rw [substrateEnergy_eq hV hh.le hcd, hz, h1]
  ring

/-- The period length diverges as `h → 0`. -/
theorem tendsto_periodLength (hV : 0 < V) :
    Tendsto (periodLength V) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun M => ?_
  -- `ε` with `log (1/ε) / √(2V) = M`
  set ε := exp (-(|M| * √(2 * V))) with hε
  have hε0 : 0 < ε := exp_pos _
  have hε1 : ε ≤ 1 := by
    rw [hε, exp_le_one_iff, neg_nonpos]
    positivity
  have hsm : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < V * ε ^ 2 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [hsm, self_mem_nhdsWithin] with h hh (hpos : 0 < h)
  have h2V : 0 < √(2 * V) := sqrt_pos.mpr (by linarith)
  have hle : ∀ y ∈ Icc ε 1, (√(2 * V))⁻¹ * y⁻¹ ≤ (solitonSpeed V h y)⁻¹ := by
    intro y hy
    have hy0 : 0 < y := hε0.trans_le hy.1
    rw [← mul_inv]
    refine inv_anti₀ (solitonSpeed_pos hV.le hpos y) ?_
    have e : √(2 * V) * y = √(2 * V * y ^ 2) := by
      rw [sqrt_mul (show (0 : ℝ) ≤ 2 * V by linarith), sqrt_sq hy0.le]
    rw [e]
    refine sqrt_le_sqrt ?_
    have h1 := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x := y))
      (by linarith : (0 : ℝ) ≤ 2 * V)
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε0.le hy.1 2) hV.le
    linarith
  have hi := continuous_inv_solitonSpeed hV.le hpos
  have h1 : (∫ y in ε..1, (√(2 * V))⁻¹ * y⁻¹) = (√(2 * V))⁻¹ * (|M| * √(2 * V)) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hε0 one_pos, one_div, log_inv,
      hε, log_exp, neg_neg]
  have h2 : (∫ y in ε..1, (√(2 * V))⁻¹ * y⁻¹) ≤ ∫ y in ε..1, (solitonSpeed V h y)⁻¹ := by
    refine integral_mono_on hε1 (ContinuousOn.intervalIntegrable ?_)
      (hi.intervalIntegrable _ _) hle
    rw [uIcc_of_le hε1]
    exact continuousOn_const.mul
      (continuousOn_inv₀.mono fun y hy => (hε0.trans_le hy.1).ne')
  have h3 : (∫ y in ε..1, (solitonSpeed V h y)⁻¹) ≤ periodLength V h := by
    refine integral_mono_interval hε0.le hε1 (by linarith [two_le_pi])
      (Eventually.of_forall fun y => (inv_pos.mpr (solitonSpeed_pos hV.le hpos y)).le)
      (hi.intervalIntegrable _ _)
  rw [inv_mul_eq_div, mul_div_cancel_right₀ _ h2V.ne'] at h1
  exact (le_abs_self M).trans (h1 ▸ h2.trans h3)

/-- **A continuous transition**: as the misfit comes down to `δ_c`, the energy gain `h` per length
and the mean slope `2π/periodLength` of the soliton lattice tend to `0`. -/
theorem exists_misfit_bound (hV : 0 < V) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₁, criticalMisfit V < δ₁ ∧ ∀ δ < δ₁, ∀ h, 0 < h → actionIntegral V h = 2 * π * δ →
      h < ε ∧ 2 * π / periodLength V h < ε := by
  have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < ε ∧ 2 * π / periodLength V h < ε := by
    refine Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds hε)) ?_
    exact ((tendsto_const_nhds (x := 2 * π)).div_atTop (tendsto_periodLength hV)).eventually
      (Iio_mem_nhds hε)
  obtain ⟨u, hu0 : 0 < u, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h1
  have hlt : actionIntegral V 0 < actionIntegral V (u / 2) :=
    strictMonoOn_actionIntegral hV.le self_mem_Ici (half_pos hu0).le (half_pos hu0)
  rw [actionIntegral_zero hV.le] at hlt
  refine ⟨actionIntegral V (u / 2) / (2 * π), (lt_div_iff₀' two_pi_pos).mpr hlt,
    fun δ hδ h hh he => hu ⟨hh, ?_⟩⟩
  rw [lt_div_iff₀' two_pi_pos, ← he] at hδ
  have h2 := (strictMonoOn_actionIntegral hV.le).lt_iff_lt hh.le (half_pos hu0).le |>.mp hδ
  linarith

end PhysicsMath.CondensedMatter.ChargeDensityWaves
