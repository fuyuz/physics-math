module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Uncertainty

/-!
# The stationary distribution and its dependence on the rates

Rates on finitely many microstates have a stationary distribution. For irreducible rates it is
unique and positive, and it depends differentiably on parameters of the rates. So do the solutions
of the Poisson equation of a counted current.

## Physical assumptions
Those of `Postulates`: a Markov jump process with rates that do not depend on time.

## Main definitions
- `stationaryDistribution r`: a stationary distribution of `r`, and `0` if there is none

## Main results
- `exists_stationaryDistribution`: existence for every rate matrix
- `eq_zero_of_masterRHS_eq_zero`, `eq_stationaryDistribution`: uniqueness for irreducible rates
- `differentiableAt_stationaryDistribution`: differentiability in parameters
- `exists_differentiableAt_isPoissonSolution`: the same for the solution of the Poisson equation

## References
- J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation
  systems*, Rev. Mod. Phys. **48**, 571 (1976)
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics

open Canonical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ι → ℝ}

/-! ### Existence and uniqueness -/

/-- With a stationary signed measure, its absolute value is stationary too. -/
private theorem masterRHS_abs_eq_zero (hr : IsRateMatrix r) {v : ι → ℝ}
    (hv : ∀ i, masterRHS r v i = 0) (i : ι) : masterRHS r (fun j => |v j|) i = 0 := by
  have habs : ∀ a b, flux r (fun j => |v j|) a b = |flux r v a b| := fun a b => by
    unfold flux
    split_ifs with h
    · rw [abs_zero]
    · rw [abs_mul, abs_of_nonneg (hr a b h)]
  have hout : ∀ a, ∑ b, flux r (fun j => |v j|) a b = |∑ b, flux r v a b| := fun a => by
    have h : ∀ w : ι → ℝ, ∑ b, flux r w a b = w a * ∑ b, if a = b then 0 else r a b := fun w => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by unfold flux; split_ifs <;> ring
    rw [h, h, abs_mul, abs_of_nonneg (a := ∑ b, if a = b then 0 else r a b)]
    refine Finset.sum_nonneg fun b _ => ?_
    split_ifs with hab
    exacts [le_rfl, hr a b hab]
  have hnn : ∀ a ∈ Finset.univ, 0 ≤ masterRHS r (fun j => |v j|) a := fun a _ => by
    have h := hv a
    rw [masterRHS, Finset.sum_sub_distrib, sub_eq_zero] at h
    rw [masterRHS, Finset.sum_sub_distrib, sub_nonneg, hout, ← h]
    simp only [habs]
    exact Finset.abs_sum_le_sum_abs _ _
  exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (sum_masterRHS r _) i (Finset.mem_univ i)

omit [DecidableEq ι] in
/-- A stationary signed measure that does not vanish gives a stationary distribution. -/
private theorem isDistribution_abs_div {v : ι → ℝ} (hv : v ≠ 0) :
    IsDistribution fun i => |v i| / ∑ j, |v j| := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have h : 0 < ∑ j, |v j| := Finset.sum_pos' (fun _ _ => abs_nonneg _)
    ⟨i, Finset.mem_univ i, abs_pos.mpr hi⟩
  exact ⟨fun _ => div_nonneg (abs_nonneg _) h.le, by rw [← Finset.sum_div, div_self h.ne']⟩

private theorem masterRHS_div (r : ι → ι → ℝ) (p : ι → ℝ) (c : ℝ) (i : ι) :
    masterRHS r (fun j => p j / c) i = masterRHS r p i / c := by
  simp only [masterRHS, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by unfold flux; split_ifs <;> ring

/-- **Every rate matrix has a stationary distribution.** -/
theorem exists_stationaryDistribution [Nonempty ι] (hr : IsRateMatrix r) :
    ∃ p, IsDistribution p ∧ IsStationaryDistribution r p := by
  set R : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := (masterOperator r).toLinearMap with hR
  have hR' : ∀ v, R v = masterRHS r v := fun v => masterOperator_apply r v
  have hker : R.ker ≠ ⊥ := fun h => by
    have hsurj := LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.mp h)
    obtain ⟨v, hv⟩ := hsurj fun _ => 1
    have h1 := sum_masterRHS r v
    rw [← hR', hv] at h1
    simp at h1
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hstat : ∀ i, masterRHS r v i = 0 := fun i => by
    rw [← hR', LinearMap.mem_ker.mp hv, Pi.zero_apply]
  refine ⟨_, isDistribution_abs_div hv0, fun i => ?_⟩
  rw [masterRHS_div, masterRHS_abs_eq_zero hr hstat, zero_div]

/-- **For irreducible rates a stationary signed measure of total mass `0` vanishes.** -/
theorem eq_zero_of_masterRHS_eq_zero (hr : IsRateMatrix r) (hirr : IsIrreducible r) {w : ι → ℝ}
    (hw : ∀ i, masterRHS r w i = 0) (hsum : ∑ i, w i = 0) : w = 0 := by
  set u : ι → ℝ := fun i => |w i| + w i with hu
  have hunn : ∀ i, 0 ≤ u i := fun i => by
    have := neg_abs_le (w i)
    simp only [hu]
    linarith
  have hu0 : u = 0 := by
    by_contra h
    have hstat : IsStationaryDistribution r fun i => |u i| / ∑ j, |u j| := fun i => by
      rw [masterRHS_div]
      have e : (fun j => |u j|) = fun j => |w j| - -w j := funext fun j => by
        rw [abs_of_nonneg (hunn j), sub_neg_eq_add]
      have hneg : masterRHS r (fun j => -w j) i = -masterRHS r w i := by
        simp only [masterRHS, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by unfold flux; split_ifs <;> ring
      rw [e, masterRHS_sub, masterRHS_abs_eq_zero hr hw, hneg, hw, neg_zero, sub_zero, zero_div]
    have hpos := pos_of_stationary hr hirr (isDistribution_abs_div h) hstat
    have hwpos : ∀ i, 0 < w i := fun i => by
      have h1 : u i ≠ 0 := fun h0 => by simpa [h0] using hpos i
      by_contra h2
      rw [hu] at h1
      simp only [abs_of_nonpos (not_lt.mp h2), neg_add_cancel, ne_eq, not_true] at h1
    obtain ⟨i, -⟩ := Function.ne_iff.mp h
    exact (Finset.sum_pos (fun j _ => hwpos j) ⟨i, Finset.mem_univ i⟩).ne' hsum
  have hle : ∀ i ∈ Finset.univ, w i ≤ 0 := fun i _ => by
    have h := congrFun hu0 i
    simp only [hu, Pi.zero_apply] at h
    have := abs_nonneg (w i)
    linarith
  exact funext fun i => (Finset.sum_eq_zero_iff_of_nonpos hle).mp hsum i (Finset.mem_univ i)

open scoped Classical in
/-- A stationary distribution of the rates `r`, and `0` if there is none. For an irreducible rate
matrix it is the only one (`eq_stationaryDistribution`). -/
noncomputable def stationaryDistribution (r : ι → ι → ℝ) : ι → ℝ :=
  if h : ∃ p, IsDistribution p ∧ IsStationaryDistribution r p then h.choose else 0

theorem isDistribution_stationaryDistribution [Nonempty ι] (hr : IsRateMatrix r) :
    IsDistribution (stationaryDistribution r) := by
  rw [stationaryDistribution, dite_eq_left (exists_stationaryDistribution hr)]
  exact (exists_stationaryDistribution hr).choose_spec.1

theorem isStationaryDistribution_stationaryDistribution [Nonempty ι] (hr : IsRateMatrix r) :
    IsStationaryDistribution r (stationaryDistribution r) := by
  rw [stationaryDistribution, dite_eq_left (exists_stationaryDistribution hr)]
  exact (exists_stationaryDistribution hr).choose_spec.2

/-- **The stationary distribution of irreducible rates is unique.** -/
theorem eq_stationaryDistribution (hr : IsRateMatrix r) (hirr : IsIrreducible r) {p : ι → ℝ}
    (hd : IsDistribution p) (hp : IsStationaryDistribution r p) : p = stationaryDistribution r := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hd.sum_eq_one
  have h := eq_zero_of_masterRHS_eq_zero hr hirr (w := fun i => p i - stationaryDistribution r i)
    (fun i => by
      rw [masterRHS_sub, hp i, isStationaryDistribution_stationaryDistribution hr i, sub_self])
    (by rw [Finset.sum_sub_distrib, hd.sum_eq_one,
      (isDistribution_stationaryDistribution hr).sum_eq_one, sub_self])
  exact funext fun i => sub_eq_zero.mp (congrFun h i)

/-! ### Dependence on parameters -/

section Parameters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : E → ι → ι → ℝ} {x : E}

omit [DecidableEq ι] in
/-- A matrix that depends on parameters, seen as an operator, is differentiable if its entries
are. -/
private theorem differentiableAt_sum_smul {c : E → ι → ι → ℝ}
    (hc : ∀ i j, DifferentiableAt ℝ (fun y => c y i j) x)
    (T : ι → ι → (ι → ℝ) →L[ℝ] (ι → ℝ)) :
    DifferentiableAt ℝ (fun y => ∑ i, ∑ j, c y i j • T i j) x :=
  DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    (hc i j).smul_const (T i j)

omit [DecidableEq ι] in
/-- The solution of `A y · v y = b y` with invertible differentiable operators is
differentiable. -/
private theorem differentiableAt_of_apply_eq {A : E → (ι → ℝ) →L[ℝ] (ι → ℝ)}
    {v b : E → ι → ℝ} (hA : DifferentiableAt ℝ A x) (hb : DifferentiableAt ℝ b x)
    (hinj : ∀ᶠ y in 𝓝 x, Function.Injective (A y)) (h : ∀ᶠ y in 𝓝 x, A y (v y) = b y) :
    DifferentiableAt ℝ v x := by
  have hunit : ∀ᶠ y in 𝓝 x, IsUnit (A y) := hinj.mono fun y hy =>
    ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨hy, LinearMap.surjective_of_injective (f := (A y).toLinearMap) hy⟩
  have hd := ((differentiableAt_inverse (𝕜 := ℝ) hunit.self_of_nhds).comp x hA).clm_apply hb
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hunit, h] with y hy hy'
  have e : Ring.inverse (A y) (A y (v y)) = v y := by
    rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hy, one_apply_eq_self]
  rw [Function.comp_apply, ← hy', e]

omit [Fintype ι] [DecidableEq ι] [NormedSpace ℝ E] in
/-- A positive rate stays positive near by, so irreducible rates stay irreducible. -/
theorem eventually_isIrreducible [Finite ι]
    (hc : ∀ i j, i ≠ j → ContinuousAt (fun y => s y i j) x) (hirr : IsIrreducible (s x)) :
    ∀ᶠ y in 𝓝 x, IsIrreducible (s y) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → 0 < s x i j → 0 < s y i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i ≠ j ∧ 0 < s x i j
    · exact ((hc i j hij.1).eventually_const_lt hij.2).mono fun y hy _ _ => hy
    · exact Eventually.of_forall fun y h1 h2 => absurd ⟨h1, h2⟩ hij
  refine h.mono fun y hy i j => ?_
  induction hirr i j with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.tail ⟨hab.1, hy _ _ hab.1 hab.2⟩

omit [Fintype ι] in
/-- Off the diagonal, the rates with the diagonal replaced by `0`. -/
private theorem differentiableAt_offDiagonal
    (hd : ∀ i j, i ≠ j → DifferentiableAt ℝ (fun y => s y i j) x) (i j : ι) :
    DifferentiableAt ℝ (fun y => if i = j then 0 else s y i j) x := by
  by_cases h : i = j
  · simp only [h, ite_true, differentiableAt_const]
  · simpa only [h, ite_false] using hd i j h

/-- The master operator is a sum over the possible jumps. -/
private theorem masterOperator_eq_sum (r : ι → ι → ℝ) :
    masterOperator r = ∑ i, ∑ j, (if i = j then 0 else r i j)
      • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight
          (Pi.single j 1 - Pi.single i 1 : ι → ℝ) := by
  refine ContinuousLinearMap.ext fun v => funext fun k => ?_
  simp only [masterOperator_apply, _root_.sum_apply, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply,
    Pi.sub_apply, Pi.single_apply, smul_eq_mul]
  have h : ∀ i j, (if i = j then 0 else r i j)
        * (v i * ((if k = j then 1 else 0) - if k = i then 1 else 0))
      = (if k = j then flux r v i j else 0) - if k = i then flux r v i j else 0 := fun i j => by
    unfold flux
    split_ifs <;> ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, masterRHS]

/-- **The stationary distribution depends differentiably on parameters of the rates**, if the rates
are differentiable and irreducible. -/
theorem differentiableAt_stationaryDistribution [Nonempty ι]
    (hd : ∀ i j, i ≠ j → DifferentiableAt ℝ (fun y => s y i j) x)
    (hr : ∀ᶠ y in 𝓝 x, IsRateMatrix (s y)) (hirr : IsIrreducible (s x)) :
    DifferentiableAt ℝ (fun y => stationaryDistribution (s y)) x := by
  set q := stationaryDistribution (s x) with hq
  have hqd : IsDistribution q := isDistribution_stationaryDistribution hr.self_of_nhds
  have hev : ∀ᶠ y in 𝓝 x, IsRateMatrix (s y) ∧ IsIrreducible (s y) :=
    hr.and (eventually_isIrreducible (fun i j h => (hd i j h).continuousAt) hirr)
  set S : (ι → ℝ) →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i with hS
  have hSv : ∀ v, S v = ∑ i, v i := fun v => by simp [hS]
  set A : E → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun y => masterOperator (s y) + S.smulRight q with hA
  have hAv : ∀ y v i, A y v i = masterRHS (s y) v i + (∑ j, v j) * q i := fun y v i => by
    simp [hA, hSv]
  refine differentiableAt_of_apply_eq (A := A) (b := fun _ => q) ?_ (differentiableAt_const _)
    (hev.mono fun y hy => ?_) (hev.mono fun y hy => ?_)
  · simp only [hA, masterOperator_eq_sum]
    exact (differentiableAt_sum_smul (differentiableAt_offDiagonal hd) _).add_const _
  · refine (injective_iff_map_eq_zero (A y)).mpr fun v hv => ?_
    have h : ∀ i, masterRHS (s y) v i + (∑ j, v j) * q i = 0 := fun i => by
      rw [← hAv, hv, Pi.zero_apply]
    have hsum : ∑ j, v j = 0 := by
      have := Finset.sum_eq_zero (s := Finset.univ) fun i _ => h i
      rwa [Finset.sum_add_distrib, sum_masterRHS, zero_add, ← Finset.mul_sum, hqd.sum_eq_one,
        mul_one] at this
    exact eq_zero_of_masterRHS_eq_zero hy.1 hy.2
      (fun i => by simpa [hsum] using h i) hsum
  · funext i
    rw [hAv, isStationaryDistribution_stationaryDistribution hy.1 i,
      (isDistribution_stationaryDistribution hy.1).sum_eq_one, zero_add, one_mul]

/-- **The Poisson equation of a counted current has a solution that depends differentiably on
parameters of the rates.** -/
theorem exists_differentiableAt_isPoissonSolution [Nonempty ι]
    (hd : ∀ i j, i ≠ j → DifferentiableAt ℝ (fun y => s y i j) x)
    (hr : ∀ᶠ y in 𝓝 x, IsRateMatrix (s y)) (hirr : IsIrreducible (s x)) {d : ι → ι → ℝ}
    (hanti : ∀ i j, d j i = -d i j) :
    ∃ f : E → ι → ℝ, DifferentiableAt ℝ f x ∧
      ∀ᶠ y in 𝓝 x, IsPoissonSolution (s y) d (stationaryDistribution (s y)) (f y) := by
  set q : E → ι → ℝ := fun y => stationaryDistribution (s y) with hq
  have hqd := differentiableAt_stationaryDistribution hd hr hirr
  have hqc : ∀ i, DifferentiableAt ℝ (fun y => q y i) x := differentiableAt_pi.mp hqd
  have hev : ∀ᶠ y in 𝓝 x, IsRateMatrix (s y) ∧ IsIrreducible (s y) :=
    hr.and (eventually_isIrreducible (fun i j h => (hd i j h).continuousAt) hirr)
  set c : E → ι → ι → ℝ := fun y i j => if i = j then 0 else s y i j with hc
  have hcd : ∀ i j, DifferentiableAt ℝ (fun y => c y i j) x := differentiableAt_offDiagonal hd
  set T : ι → ι → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun i j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j
      - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight
        (Pi.single i 1 : ι → ℝ) with hT
  set P : ι → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight (fun _ => (1 : ℝ)) with hP
  set B : E → (ι → ℝ) →L[ℝ] (ι → ℝ) := fun y =>
    (∑ i, ∑ j, c y i j • T i j) + ∑ i, q y i • P i with hB
  have hBv : ∀ y v k, B y v k = (∑ j, c y k j * (v j - v k)) + ∑ i, q y i * v i := by
    intro y v k
    simp only [hB, hT, hP, add_apply, _root_.sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, sub_apply, ContinuousLinearMap.proj_apply,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_one,
      mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  set b : E → ι → ℝ := fun y k => (∑ i, ∑ j, q y i * c y i j * d i j) - ∑ j, c y k j * d k j
    with hb
  have hbd : DifferentiableAt ℝ b x := by
    refine differentiableAt_pi.mpr fun k => DifferentiableAt.fun_sub ?_ ?_
    · exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
        ((hqc i).mul (hcd i j)).mul_const _
    · exact DifferentiableAt.fun_sum fun j _ => (hcd k j).mul_const _
  have hBd : DifferentiableAt ℝ B x :=
    (differentiableAt_sum_smul hcd T).add
      (DifferentiableAt.fun_sum fun i _ => (hqc i).smul_const (P i))
  -- the properties of `B` for irreducible rates
  have key : ∀ y, IsRateMatrix (s y) → IsIrreducible (s y) → ∀ v,
      ∑ k, q y k * B y v k = ∑ i, q y i * v i := by
    intro y hy hyi v
    have hqy := isDistribution_stationaryDistribution hy
    have h0 : ∑ k, q y k * ∑ j, c y k j * (v j - v k) = 0 := by
      have h : ∑ k, q y k * ∑ j, c y k j * (v j - v k)
          = ∑ k, masterRHS (s y) (q y) k * v k := by
        have h1 : ∀ k j, q y k * (c y k j * (v j - v k))
            = flux (s y) (q y) k j * v j - flux (s y) (q y) k j * v k := fun k j => by
          simp only [hc, flux]
          split_ifs <;> ring
        simp only [Finset.mul_sum, h1, masterRHS, Finset.sum_mul, sub_mul,
          Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_comm
      rw [h]
      exact Finset.sum_eq_zero fun k _ => by
        rw [isStationaryDistribution_stationaryDistribution hy k, zero_mul]
    simp only [hBv, mul_add, Finset.sum_add_distrib, h0, zero_add, ← Finset.sum_mul]
    rw [show ∑ k, q y k = 1 from hqy.sum_eq_one, one_mul]
  have hinj : ∀ᶠ y in 𝓝 x, Function.Injective (B y) := hev.mono fun y hy => by
    refine (injective_iff_map_eq_zero (B y)).mpr fun v hv => ?_
    have hmean : ∑ i, q y i * v i = 0 := by
      rw [← key y hy.1 hy.2, hv]
      simp
    have hgen : ∀ k, ∑ j, c y k j * (v j - v k) = 0 := fun k => by
      have := hBv y v k
      rwa [hv, Pi.zero_apply, hmean, add_zero, eq_comm] at this
    have hconst : ∀ i j, v i = v j := eq_of_generator_eq_zero hy.1 hy.2 v hgen
    funext k
    have h : ∑ i, q y i * v i = v k := by
      simp only [fun i => hconst i k, ← Finset.sum_mul, hq,
        (isDistribution_stationaryDistribution hy.1).sum_eq_one, one_mul]
    rw [Pi.zero_apply, ← h, hmean]
  set f : E → ι → ℝ := fun y => Ring.inverse (B y) (b y) with hf
  have hBf : ∀ᶠ y in 𝓝 x, B y (f y) = b y := hinj.mono fun y hy => by
    have hunit : IsUnit (B y) := ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨hy, LinearMap.surjective_of_injective (f := (B y).toLinearMap) hy⟩
    rw [hf, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hunit, one_apply_eq_self]
  refine ⟨f, differentiableAt_of_apply_eq hBd hbd hinj hBf, ?_⟩
  filter_upwards [hev, hBf] with y hy hfy
  have hqy := isDistribution_stationaryDistribution hy.1
  have hmean : ∑ i, q y i * f y i = 0 := by
    rw [← key y hy.1 hy.2, hfy]
    have h1 : ∑ k, q y k * ∑ j, c y k j * d k j = ∑ i, ∑ j, q y i * c y i j * d i j := by
      simp only [Finset.mul_sum, mul_assoc]
    simp only [hb, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1]
    rw [show ∑ k, q y k = 1 from hqy.sum_eq_one, one_mul, sub_self]
  intro i
  have hi := congrFun hfy i
  rw [hBv, hmean, add_zero] at hi
  have hmc : meanCurrent (s y) (stationaryDistribution (s y)) d
      = ∑ i, ∑ j, q y i * c y i j * d i j := by
    rw [meanCurrent_eq hanti]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [hq, hc, flux]
      split_ifs <;> ring
  have e : ∑ j, (if i = j then 0 else s y i j) * (d i j + f y j - f y i)
      = (∑ j, c y i j * (f y j - f y i)) + ∑ j, c y i j * d i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [hc]; ring
  rw [e, hi, hmc]
  simp only [hb, sub_add_cancel]

end Parameters

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics
