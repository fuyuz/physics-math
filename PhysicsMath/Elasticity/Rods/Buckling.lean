module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.LinearOscillator
public import PhysicsMath.Mathematics.WirtingerOneEnd

/-!
# The buckling of a rod (Euler)

A thin rod of length `L` and bending stiffness `B` stands clamped at `s = 0` and carries the weight
`P` at its free end `s = L`. With `θ(s)` the angle of the rod to the vertical, the energy is
`E[θ] = ∫_0^L (½ B θ'² - P (1 - cos θ)) ds`, `θ(0) = 0`: the cost of bending minus the height that
the weight loses. The straight rod has the lowest energy exactly up to the load
`P_c = π² B / (4 L²)`.

## Physical assumptions
- **The energy of the elastica** (an input that describes the system): a thin rod that does not
  stretch, with an energy `½ B κ²` per length for the curvature `κ`, bent in one plane.

## Main definitions
- `rodEnergy B P L θ`
- `IsRodShape θ`: continuously differentiable angles with `θ 0 = 0`
- `eulerLoad B L = π² B / (4 L²)`

## Main results
- `straight_isMinimal_iff`: the straight rod has the lowest energy iff `P ≤ P_c`
- `exists_rodEnergy_neg`: above `P_c` there are bent shapes of lower energy arbitrarily close to it
- `eq_zero_of_solves_elastica`: for `P ≤ P_c` the equation `B θ'' + P sin θ = 0` with
  `θ(0) = 0`, `θ'(L) = 0` has only the solution zero
- `exists_hinged_solution_iff`: for a rod with hinged ends the linearized equation
  `B y'''' + P y'' = 0` has a solution that is not zero iff `P = n² π² B / L²`

## Not covered
Stretching and shearing of the rod, bending in two planes and twist, and the dynamics.
`Elastica.lean` constructs the bent equilibrium above `P_c`.

## References
- L. Euler, *Methodus inveniendi lineas curvas*, Additamentum I, De curvis elasticis (1744)
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §19, §21
-/

@[expose] public section

open Real Set MeasureTheory PhysicsMath.Mathematics
open scoped ContDiff

namespace PhysicsMath.Elasticity.Rods

variable {B P L : ℝ} {θ : ℝ → ℝ}

/-- The energy `∫_0^L (½ B θ'² - P (1 - cos θ)) ds` of a rod under an end load. -/
noncomputable def rodEnergy (B P L : ℝ) (θ : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L, (B / 2 * deriv θ s ^ 2 - P * (1 - cos (θ s)))

/-- A shape of the clamped rod: the angle is continuously differentiable and vanishes at the
clamp. -/
structure IsRodShape (θ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 θ
  clamp : θ 0 = 0

/-- **Euler's load** `π² B / (4 L²)` of a rod that is clamped at one end and free at the other. -/
noncomputable def eulerLoad (B L : ℝ) : ℝ := π ^ 2 * B / (4 * L ^ 2)

theorem rodEnergy_zero (B P L : ℝ) : rodEnergy B P L (fun _ => 0) = 0 := by
  simp [rodEnergy]

private theorem eulerLoad_eq (B L : ℝ) : eulerLoad B L = B * (π / (2 * L)) ^ 2 := by
  unfold eulerLoad
  ring

private theorem eulerLoad_mul_le (hB : 0 ≤ B) (hL : 0 < L) (hθ : IsRodShape θ) :
    eulerLoad B L * ∫ s in (0 : ℝ)..L, θ s ^ 2 ≤ B * ∫ s in (0 : ℝ)..L, deriv θ s ^ 2 := by
  rw [eulerLoad_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (wirtinger_left hθ.contDiff hL hθ.clamp) hB

/-- Below Euler's load no shape has a negative energy. -/
theorem rodEnergy_nonneg (hB : 0 ≤ B) (hL : 0 < L) (hP : P ≤ eulerLoad B L) (hθ : IsRodShape θ) :
    0 ≤ rodEnergy B P L θ := by
  have hc : Continuous θ := hθ.contDiff.continuous
  have hc' : Continuous (deriv θ) := hθ.contDiff.continuous_deriv le_rfl
  have hw := eulerLoad_mul_le hB hL hθ
  have hE : 0 ≤ eulerLoad B L := by unfold eulerLoad; positivity
  have h : ∫ s in (0 : ℝ)..L, (B / 2 * deriv θ s ^ 2 - eulerLoad B L / 2 * θ s ^ 2)
      ≤ rodEnergy B P L θ := by
    refine intervalIntegral.integral_mono_on hL.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s _ => ?_
    have h1 : P * (1 - cos (θ s)) ≤ eulerLoad B L * (θ s ^ 2 / 2) := by
      refine (mul_le_mul_of_nonneg_right hP (sub_nonneg.2 (cos_le_one _))).trans
        (mul_le_mul_of_nonneg_left ?_ hE)
      linarith [one_sub_sq_div_two_le_cos (x := θ s)]
    linarith
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  · linarith
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- **Above Euler's load** there are bent shapes of lower energy than the straight rod,
arbitrarily close to it. -/
theorem exists_rodEnergy_neg (hB : 0 < B) (hL : 0 < L) (hP : eulerLoad B L < P) {δ : ℝ}
    (hδ : 0 < δ) : ∃ θ, IsRodShape θ ∧ (∀ s, |θ s| ≤ δ) ∧ rodEnergy B P L θ < 0 := by
  have hP0 : 0 < P := lt_trans (by unfold eulerLoad; positivity) hP
  set l := π / (2 * L) with hl
  have hl0 : l ≠ 0 := by rw [hl]; positivity
  have hlL : l * L = π / 2 := by rw [hl]; field_simp
  have hgap : 0 < P - B * l ^ 2 := sub_pos.2 (eulerLoad_eq B L ▸ hP)
  -- a small multiple of the first mode
  obtain ⟨ε, hε, hε1, hεδ, hεP⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ δ ∧ ε ^ 2 * P ≤ P - B * l ^ 2 := by
    refine ⟨min (min 1 δ) ((P - B * l ^ 2) / P), lt_min (lt_min one_pos hδ) (div_pos hgap hP0),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    set ε := min (min 1 δ) ((P - B * l ^ 2) / P) with hε
    have h0 : 0 < ε := lt_min (lt_min one_pos hδ) (div_pos hgap hP0)
    have h1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : ε * P ≤ P - B * l ^ 2 := (le_div_iff₀ hP0).1 (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h0.le hP0.le)]
  have habs : ∀ s, |ε * sin (l * s)| ≤ ε := fun s => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le (abs_sin_le_one _)
  refine ⟨fun s => ε * sin (l * s), ⟨by fun_prop, by simp⟩, fun s => (habs s).trans hεδ, ?_⟩
  have hder : ∀ s, deriv (fun y => ε * sin (l * y)) s = ε * (cos (l * s) * l) := fun s =>
    ((((hasDerivAt_id s).const_mul l).sin).const_mul ε).deriv.trans (by simp)
  have hcos : ∫ s in (0 : ℝ)..L, cos (l * s) ^ 2 = L / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun y => cos y ^ 2) hl0, mul_zero, hlL,
      integral_cos_sq]
    simp only [cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero, mul_zero, zero_mul, sub_zero,
      zero_add, smul_eq_mul]
    rw [← hlL]
    field_simp
  have hsin : ∫ s in (0 : ℝ)..L, sin (l * s) ^ 2 = L / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun y => sin y ^ 2) hl0, mul_zero, hlL,
      integral_sin_sq]
    simp only [cos_pi_div_two, sin_pi_div_two, cos_zero, sin_zero, mul_zero, zero_mul, sub_zero,
      zero_add, smul_eq_mul]
    rw [← hlL]
    field_simp
  set a := B / 2 * ε ^ 2 * l ^ 2 with ha
  set b := P * ε ^ 2 / 2 with hb
  set c := P * ε ^ 4 * (5 / 96) with hc
  have hle : rodEnergy B P L (fun s => ε * sin (l * s))
      ≤ ∫ s in (0 : ℝ)..L, (a * cos (l * s) ^ 2 - b * sin (l * s) ^ 2 + c) := by
    unfold rodEnergy
    simp only [hder]
    refine intervalIntegral.integral_mono_on hL.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s _ => ?_
    have h1 := (abs_le.1 (cos_bound ((habs s).trans hε1))).2
    have h2 : |ε * sin (l * s)| ^ 4 ≤ ε ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (habs s) 4
    have h3 : (ε * sin (l * s)) ^ 2 / 2 - ε ^ 4 * (5 / 96) ≤ 1 - cos (ε * sin (l * s)) := by
      linarith [mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 5 / 96)]
    have h4 := mul_le_mul_of_nonneg_left h3 hP0.le
    have h5 : B / 2 * (ε * (cos (l * s) * l)) ^ 2 = a * cos (l * s) ^ 2 := by rw [ha]; ring
    have h6 : P * ((ε * sin (l * s)) ^ 2 / 2 - ε ^ 4 * (5 / 96)) = b * sin (l * s) ^ 2 - c := by
      rw [hb, hc]; ring
    linarith
  have hval : ∫ s in (0 : ℝ)..L, (a * cos (l * s) ^ 2 - b * sin (l * s) ^ 2 + c)
      = a * (L / 2) - b * (L / 2) + c * L := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcos, hsin,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm L]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hneg : a * (L / 2) - b * (L / 2) + c * L < 0 := by
    have h1 : a * (L / 2) - b * (L / 2) + c * L
        = ε ^ 2 * L / 4 * (5 / 24 * (ε ^ 2 * P) - (P - B * l ^ 2)) := by
      rw [ha, hb, hc]; ring
    rw [h1]
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

/-- **Euler's criterion**: the straight rod has the lowest energy of all shapes iff the load is at
most `π² B / (4 L²)`. -/
theorem straight_isMinimal_iff (hB : 0 < B) (hL : 0 < L) :
    (∀ θ, IsRodShape θ → rodEnergy B P L (fun _ => 0) ≤ rodEnergy B P L θ)
      ↔ P ≤ eulerLoad B L := by
  simp only [rodEnergy_zero]
  constructor
  · intro h
    by_contra hP
    obtain ⟨θ, hθ, -, hneg⟩ := exists_rodEnergy_neg hB hL (not_le.1 hP) one_pos
    exact absurd hneg (not_lt.2 (h θ hθ))
  · exact fun hP θ hθ => rodEnergy_nonneg hB.le hL hP hθ

/-- A rod that is pulled, `P < 0`, has no bent equilibrium: by the first integral
`B θ'²/2 - P cos θ` the slope vanishes at the clamped end. -/
private theorem eq_zero_of_solves_elastica_of_neg (hB : 0 < B) (hL : 0 < L) (hP : P < 0)
    (hθ : ContDiff ℝ 2 θ) (h0 : θ 0 = 0) (h1 : deriv θ L = 0)
    (heq : ∀ s ∈ Icc 0 L, B * deriv (deriv θ) s + P * sin (θ s) = 0) : EqOn θ 0 (Icc 0 L) := by
  have hθ1 : ∀ s, HasDerivAt θ (deriv θ s) s := fun s =>
    (hθ.differentiable two_ne_zero s).hasDerivAt
  have hθ2 : ∀ s, HasDerivAt (deriv θ) (deriv (deriv θ) s) s := fun s =>
    ((hθ.deriv' (n := 1)).differentiable one_ne_zero s).hasDerivAt
  set E : ℝ → ℝ := fun s => B / 2 * deriv θ s ^ 2 - P * cos (θ s) with hE
  have hEd : ∀ s, HasDerivAt E
      (deriv θ s * (B * deriv (deriv θ) s + P * sin (θ s))) s := fun s =>
    ((((hθ2 s).pow 2).const_mul (B / 2)).sub ((hθ1 s).cos.const_mul P)).congr_deriv (by
      push_cast
      ring)
  have hconst : E L = E 0 := constant_of_has_deriv_right_zero
    (fun s _ => (hEd s).continuousAt.continuousWithinAt)
    (fun s hs => by
      have h := (hEd s).hasDerivWithinAt (s := Ici s)
      rwa [heq s (Ico_subset_Icc_self hs), mul_zero] at h) L (right_mem_Icc.2 hL.le)
  have hv0 : deriv θ 0 = 0 := by
    simp only [hE, h0, h1, cos_zero] at hconst
    have h2 : B / 2 * deriv θ 0 ^ 2 ≤ 0 := by
      have := mul_le_mul_of_nonpos_left (cos_le_one (θ L)) hP.le
      linarith
    exact pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (nonpos_of_mul_nonpos_right h2 (half_pos hB)) (sq_nonneg _))
  -- the equation as a system of first order, with a Lipschitz right-hand side
  set F : ℝ × ℝ → ℝ × ℝ := fun y => (y.2, -(P / B) * sin y.1) with hF
  have hlip : LipschitzWith (max 1 (‖-(P / B)‖₊ * 1)) F :=
    LipschitzWith.prod_snd.prodMk ((lipschitzWith_smul (-(P / B))).comp
      (lipschitzWith_sin.comp LipschitzWith.prod_fst) |>.weaken (by simp))
  have hsol : ∀ s ∈ Ico 0 L, HasDerivWithinAt (fun s => (θ s, deriv θ s))
      (F (θ s, deriv θ s)) (Ici s) s := fun s hs => by
    refine (hθ1 s).hasDerivWithinAt.prodMk ((hθ2 s).congr_deriv ?_).hasDerivWithinAt
    have h := heq s (Ico_subset_Icc_self hs)
    simp only [hF]
    rw [neg_mul, div_mul_eq_mul_div, ← neg_div, eq_div_iff hB.ne']
    linear_combination h
  have huniq := ODE_solution_unique (v := fun _ => F) (fun _ => hlip)
    (hθ.continuous.prodMk (hθ.continuous_deriv one_le_two)).continuousOn hsol
    (continuousOn_const (c := (0 : ℝ × ℝ))) (fun s _ => by
      have e : F 0 = 0 := by simp [hF, Prod.ext_iff]
      simpa only [e] using hasDerivWithinAt_const s (Ici s) (0 : ℝ × ℝ))
    (by rw [h0, hv0]; rfl)
  exact fun s hs => congrArg Prod.fst (huniq hs)

/-- **No bent equilibrium up to Euler's load**: for `P ≤ P_c` every solution of
`B θ'' + P sin θ = 0` with `θ(0) = 0` and `θ'(L) = 0` vanishes on the whole rod. -/
theorem eq_zero_of_solves_elastica (hB : 0 < B) (hL : 0 < L)
    (hP : P ≤ eulerLoad B L) (hθ : ContDiff ℝ 2 θ) (h0 : θ 0 = 0) (h1 : deriv θ L = 0)
    (heq : ∀ s ∈ Icc 0 L, B * deriv (deriv θ) s + P * sin (θ s) = 0) : EqOn θ 0 (Icc 0 L) := by
  rcases lt_or_ge P 0 with hPneg | hP0
  · exact eq_zero_of_solves_elastica_of_neg hB hL hPneg hθ h0 h1 heq
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le one_le_two
  have hc : Continuous θ := hθ.continuous
  have hc' : Continuous (deriv θ) := hθ1.continuous_deriv le_rfl
  have hd' : ContDiff ℝ 1 (deriv θ) := hθ.deriv' (n := 1)
  have hc'' : Continuous (deriv (deriv θ)) := hd'.continuous_deriv le_rfl
  -- multiply the equation by `θ` and integrate by parts
  have hI : B * ∫ s in (0 : ℝ)..L, deriv θ s ^ 2 = ∫ s in (0 : ℝ)..L, P * (θ s * sin (θ s)) := by
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := L)
      (u := θ) (v := deriv θ) (u' := deriv θ) (v' := deriv (deriv θ))
      (fun s _ => (hθ1.differentiable one_ne_zero s).hasDerivAt)
      (fun s _ => (hd'.differentiable one_ne_zero s).hasDerivAt)
      (hc'.intervalIntegrable _ _) (hc''.intervalIntegrable _ _)
    rw [h0, h1, mul_zero, zero_mul, sub_zero, zero_sub] at hparts
    have h2 : ∫ s in (0 : ℝ)..L, P * (θ s * sin (θ s))
        = ∫ s in (0 : ℝ)..L, -B * (θ s * deriv (deriv θ) s) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hL.le] at hs
      linear_combination θ s * heq s hs
    have h3 : ∫ s in (0 : ℝ)..L, deriv θ s * deriv θ s = ∫ s in (0 : ℝ)..L, deriv θ s ^ 2 := by
      simp only [sq]
    rw [h2, intervalIntegral.integral_const_mul, hparts, h3, neg_mul_neg]
  have hw := eulerLoad_mul_le hB.le hL ⟨hθ1, h0⟩
  have hsin : ∀ t : ℝ, t ≠ 0 → t * sin t < t ^ 2 := by
    intro t ht
    have h2 := abs_sin_lt_abs ht
    have h3 := mul_lt_mul_of_pos_left h2 (abs_pos.2 ht)
    rw [← abs_mul, ← abs_mul, abs_mul_self] at h3
    rw [sq]
    exact (le_abs_self _).trans_lt h3
  have hle : ∀ t : ℝ, t * sin t ≤ t ^ 2 := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · exact (hsin t ht).le
  have hvanish : ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 ≤ f x) → ∫ x in (0 : ℝ)..L, f x ≤ 0 →
      ∀ x ∈ Icc 0 L, f x = 0 := by
    intro f hf hf0 hfi x hx
    by_contra hne
    exact (intervalIntegral.integral_pos hL hf.continuousOn (fun y _ => hf0 y)
      ⟨x, hx, (hf0 x).lt_of_ne' hne⟩).not_ge hfi
  have hi1 : IntervalIntegrable (fun s => θ s ^ 2) volume 0 L := (hc.pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun s => θ s * sin (θ s)) volume 0 L :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hkey : (eulerLoad B L - P) * (∫ s in (0 : ℝ)..L, θ s ^ 2)
      + P * (∫ s in (0 : ℝ)..L, (θ s ^ 2 - θ s * sin (θ s))) ≤ 0 := by
    rw [intervalIntegral.integral_sub hi1 hi2]
    rw [intervalIntegral.integral_const_mul] at hI
    linarith
  have hA : 0 ≤ ∫ s in (0 : ℝ)..L, θ s ^ 2 :=
    intervalIntegral.integral_nonneg hL.le fun _ _ => sq_nonneg _
  have hD : 0 ≤ ∫ s in (0 : ℝ)..L, (θ s ^ 2 - θ s * sin (θ s)) :=
    intervalIntegral.integral_nonneg hL.le fun s _ => sub_nonneg.2 (hle _)
  have hA' := mul_nonneg (sub_nonneg.2 hP) hA
  have hD' := mul_nonneg hP0 hD
  intro s hs
  rcases hP0.eq_or_lt with h | hPpos
  · have hEl : 0 < eulerLoad B L := by unfold eulerLoad; positivity
    have h4 : eulerLoad B L * ∫ s in (0 : ℝ)..L, θ s ^ 2 ≤ 0 := by
      rw [← h] at hkey
      simpa using hkey
    exact pow_eq_zero_iff two_ne_zero |>.1 (hvanish _ (hc.pow 2) (fun _ => sq_nonneg _)
      (nonpos_of_mul_nonpos_right h4 hEl) s hs)
  · have h4 : P * ∫ s in (0 : ℝ)..L, (θ s ^ 2 - θ s * sin (θ s)) ≤ 0 := by linarith
    have h5 := hvanish _ (by fun_prop : Continuous fun s => θ s ^ 2 - θ s * sin (θ s))
      (fun _ => sub_nonneg.2 (hle _)) (nonpos_of_mul_nonpos_right h4 hPpos) s hs
    by_contra hne
    exact (hsin _ hne).ne (sub_eq_zero.1 h5).symm

/-- A function with `y'' = 0` that vanishes at two points is zero. -/
private theorem eq_zero_of_iteratedDeriv_two_eq_zero {y : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hy : ContDiff ℝ 2 y) (h2 : ∀ t, iteratedDeriv 2 y t = 0) (hy0 : y 0 = 0) (hyL : y L = 0) :
    y = 0 := by
  have hM00 : ∀ t, deriv (deriv y) t = 0 := fun t => by
    rw [← h2 t, iteratedDeriv_succ, iteratedDeriv_one]
  have hy1 : ContDiff ℝ 1 (deriv y) := hy.deriv' (n := 1)
  have hlin : ∀ t, deriv y t = deriv y 0 := fun t =>
    is_const_of_deriv_eq_zero (hy1.differentiable one_ne_zero) hM00 t 0
  have hyt : ∀ t, y t = deriv y 0 * t := by
    intro t
    have hd : ∀ s, HasDerivAt (fun s => y s - deriv y 0 * s) 0 s := fun s => by
      have h7 := ((hy.differentiable two_ne_zero) s).hasDerivAt.sub
        ((hasDerivAt_id s).const_mul (deriv y 0))
      exact h7.congr_deriv (by rw [hlin s, mul_one, sub_self])
    have h8 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    rw [hy0, mul_zero, sub_zero, sub_eq_zero] at h8
    exact h8
  have h9 : deriv y 0 = 0 := by
    have := hyt L
    rw [hyL] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hL
  funext t
  rw [hyt, h9, zero_mul]
  rfl

private theorem load_of_hinged_solution (hB : 0 < B) (hL : 0 < L) (hP : 0 ≤ P) {y : ℝ → ℝ}
    (hy : ContDiff ℝ 4 y) (heq : ∀ s, B * iteratedDeriv 4 y s + P * iteratedDeriv 2 y s = 0)
    (hy0 : y 0 = 0) (hM0 : iteratedDeriv 2 y 0 = 0) (hyL : y L = 0)
    (hML : iteratedDeriv 2 y L = 0) (hne : y ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ P = n ^ 2 * π ^ 2 * B / L ^ 2 := by
  set M := iteratedDeriv 2 y with hM
  have hM2 : M = deriv (deriv y) := by rw [hM, iteratedDeriv_succ, iteratedDeriv_one]
  have h4 : iteratedDeriv 4 y = deriv (deriv M) := by
    rw [hM, iteratedDeriv_succ, iteratedDeriv_succ]
  have hy1 : ContDiff ℝ 3 (deriv y) := hy.deriv' (n := 3)
  have hMc : ContDiff ℝ 2 M := hM2 ▸ hy1.deriv' (n := 2)
  set μ := P / B with hμ
  have hsol : ∀ t, M t = deriv M 0 * sinMode μ t := by
    intro t
    have h := eq_cosMode_add_sinMode (μ := μ) (y := M) (v := deriv M)
      (fun s => (hMc.differentiable two_ne_zero s).hasDerivAt) (fun s => by
        have h5 := ((hMc.deriv' (n := 1)).differentiable one_ne_zero s).hasDerivAt
        refine h5.congr_deriv ?_
        have h6 := heq s
        rw [h4] at h6
        rw [hμ]
        field_simp
        linear_combination h6) t
    rwa [hM0, zero_mul, zero_add] at h
  have hv : deriv M 0 ≠ 0 := by
    intro h
    apply hne
    exact eq_zero_of_iteratedDeriv_two_eq_zero hL.ne' (hy.of_le (by norm_num)) (fun t => by
      rw [← hM, hsol, h, zero_mul]) hy0 hyL
  have hsin : sinMode μ L = 0 := by
    have := hsol L
    rw [hML] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hv
  have hμ0 : 0 < μ := by
    have hμn : 0 ≤ μ := div_nonneg hP hB.le
    rcases hμn.eq_or_lt with h | h
    · rw [← h, sinMode_zero_param] at hsin
      exact absurd hsin hL.ne'
    · exact h
  rw [sinMode_of_pos hμ0, div_eq_zero_iff, or_iff_left (sqrt_pos.2 hμ0).ne',
    sin_eq_zero_iff] at hsin
  obtain ⟨m, hm⟩ := hsin
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m * π := hm ▸ mul_pos (sqrt_pos.2 hμ0) hL
    exact_mod_cast pos_of_mul_pos_left this pi_pos.le
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0.le
  refine ⟨n, by exact_mod_cast hm0, ?_⟩
  have h1 : ((n : ℝ) * π) ^ 2 = μ * L ^ 2 := by
    rw [show (n : ℝ) * π = √μ * L by exact_mod_cast hm, mul_pow, sq_sqrt hμ0.le]
  rw [mul_pow] at h1
  rw [h1, hμ]
  field_simp

private theorem hinged_solution_of_load (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (hPn : P = n ^ 2 * π ^ 2 * B / L ^ 2) :
    ∃ y : ℝ → ℝ, ContDiff ℝ 4 y ∧ (∀ s, B * iteratedDeriv 4 y s + P * iteratedDeriv 2 y s = 0)
      ∧ y 0 = 0 ∧ iteratedDeriv 2 y 0 = 0 ∧ y L = 0 ∧ iteratedDeriv 2 y L = 0 ∧ y ≠ 0 := by
  set k := n * π / L with hk
  have hk0 : 0 < k := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hkL : k * L = n * π := by rw [hk]; field_simp
  have h1 : ∀ s, HasDerivAt (fun s => sin (k * s)) (k * cos (k * s)) s := fun s => by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul k).sin
  have h2 : ∀ s, HasDerivAt (fun s => k * cos (k * s)) (-(k ^ 2) * sin (k * s)) s := fun s => by
    refine (((hasDerivAt_id s).const_mul k).cos.const_mul k).congr_deriv ?_
    simp only [id]
    ring
  have hd2 : iteratedDeriv 2 (fun s => sin (k * s)) = fun s => -(k ^ 2) * sin (k * s) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun s => sin (k * s)) = fun s => k * cos (k * s) from
        funext fun s => (h1 s).deriv]
    exact funext fun s => (h2 s).deriv
  have hd4 : iteratedDeriv 4 (fun s => sin (k * s)) = fun s => k ^ 4 * sin (k * s) := by
    have h3 : ∀ s, HasDerivAt (fun s => -(k ^ 2) * sin (k * s))
        (-(k ^ 2) * (k * cos (k * s))) s := fun s => (h1 s).const_mul _
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hd2,
      show deriv (fun s => -(k ^ 2) * sin (k * s)) = fun s => -(k ^ 2) * (k * cos (k * s)) from
        funext fun s => (h3 s).deriv]
    refine funext fun s => (((h2 s).const_mul (-(k ^ 2))).deriv).trans ?_
    ring
  have hPk : P = B * k ^ 2 := by
    rw [hPn, hk]
    ring
  have hsinL : sin (k * L) = 0 := by rw [hkL, sin_nat_mul_pi]
  refine ⟨fun s => sin (k * s), by fun_prop, fun s => ?_, by simp, by rw [hd2]; simp, hsinL,
    by rw [hd2]; simp [hsinL], fun h => ?_⟩
  · rw [hd4, hd2, hPk]
    ring
  · have h3 := congrFun h (π / 2 / k)
    simp only [mul_div_cancel₀ _ hk0.ne', sin_pi_div_two, Pi.zero_apply] at h3
    exact one_ne_zero h3

/-- **A rod with hinged ends**, linearized: `B y'''' + P y'' = 0` with `y = y'' = 0` at both ends
has a solution that is not zero iff the load is `n² π² B / L²` for a positive integer `n`. -/
theorem exists_hinged_solution_iff (hB : 0 < B) (hL : 0 < L) (hP : 0 ≤ P) :
    (∃ y : ℝ → ℝ, ContDiff ℝ 4 y ∧ (∀ s, B * iteratedDeriv 4 y s + P * iteratedDeriv 2 y s = 0)
        ∧ y 0 = 0 ∧ iteratedDeriv 2 y 0 = 0 ∧ y L = 0 ∧ iteratedDeriv 2 y L = 0 ∧ y ≠ 0)
      ↔ ∃ n : ℕ, 0 < n ∧ P = n ^ 2 * π ^ 2 * B / L ^ 2 := by
  constructor
  · rintro ⟨y, hy, heq, hy0, hM0, hyL, hML, hne⟩
    exact load_of_hinged_solution hB hL hP hy heq hy0 hM0 hyL hML hne
  · rintro ⟨n, hn, hPn⟩
    exact hinged_solution_of_load hL hn hPn

end PhysicsMath.Elasticity.Rods
