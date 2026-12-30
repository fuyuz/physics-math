module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Topology.Order.IntermediateValue
public import PhysicsMath.StatisticalMechanics.Nucleation.ClusterStationary

/-!
# The closed system of Becker and Döring: free energy and equilibrium

The cluster equations for the sizes `1, …, N + 1` in a closed vessel.

## Physical assumptions
The rate equations of `ClusterStationary`, now for all concentrations including that of the
monomers, with no reaction beyond the size `N + 1` (the truncation is part of the model). Within
this model the results are exact. `F = ∑ c_l (log(c_l/Q_l) − 1)` is the free energy per
temperature of an ideal mixture of clusters.

## Main definitions
- `clusterRate`, `IsClusterSolution`, `clusterMass`, `clusterFreeEnergy`

## Main results
- `IsClusterSolution.mass_eq`: the number of molecules is conserved
- `IsClusterSolution.hasDerivAt_freeEnergy`, `freeEnergyProduction_nonpos`,
  `freeEnergyProduction_eq_zero_iff`: the free energy does not increase, and rests exactly in
  equilibrium `c_l = Q_l c_1^l`
- `existsUnique_equilibrium`, `clusterFreeEnergy_equilibrium_le`: for every mass there is exactly
  one equilibrium, and it minimizes the free energy at this mass

## Not covered
Existence of solutions of the equations, and their behaviour for large times.

## References
- R. Becker, W. Döring, *Kinetische Behandlung der Keimbildung in übersättigten Dämpfen*,
  Ann. Phys. 416, 719 (1935)
- J. M. Ball, J. Carr, O. Penrose, *The Becker–Döring cluster equations: basic properties and
  asymptotic behaviour of solutions*, Commun. Math. Phys. 104, 657 (1986)
-/

@[expose] public section

open Finset Real Set

namespace PhysicsMath.StatisticalMechanics.Nucleation

/-- The rate of change of the concentration of the clusters of size `l`: the flux from `l − 1`
minus the flux to `l + 1`, and for the monomers minus all fluxes once more. -/
def clusterRate (a b : ℕ → ℝ) (N : ℕ) (c : ℕ → ℝ) (l : ℕ) : ℝ :=
  (if l ∈ Finset.Icc 2 (N + 1) then clusterFlux a b c (l - 1) else 0)
    - (if l ∈ Finset.Icc 1 N then clusterFlux a b c l else 0)
    - (if l = 1 then ∑ m ∈ Finset.Icc 1 N, clusterFlux a b c m else 0)

/-- A solution of the closed cluster equations on the set `s` of times. -/
def IsClusterSolution (a b : ℕ → ℝ) (N : ℕ) (c : ℕ → ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ l ∈ Finset.Icc 1 (N + 1),
    HasDerivWithinAt (c l) (clusterRate a b N (fun k => c k t) l) s t

/-- The number of molecules `∑ l c_l`. -/
def clusterMass (N : ℕ) (c : ℕ → ℝ) : ℝ := ∑ l ∈ Finset.Icc 1 (N + 1), l * c l

/-- The free energy `∑ c_l (log(c_l/Q_l) − 1)`. -/
noncomputable def clusterFreeEnergy (a b : ℕ → ℝ) (N : ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 (N + 1), c l * (log (c l / clusterWeight a b l) - 1)

/-- The rate of change `−∑ J_l log(a_l c_1 c_l/(b_{l+1} c_{l+1}))` of the free energy. -/
noncomputable def freeEnergyProduction (a b : ℕ → ℝ) (N : ℕ) (c : ℕ → ℝ) : ℝ :=
  -∑ l ∈ Finset.Icc 1 N, clusterFlux a b c l * log (a l * c 1 * c l / (b (l + 1) * c (l + 1)))

variable {a b : ℕ → ℝ} {N : ℕ}

/-- The weak form of the equations: each flux changes `∑ g_l c_l` by `g_{l+1} − g_l − g_1`. -/
theorem sum_clusterRate_mul (c g : ℕ → ℝ) :
    ∑ l ∈ Finset.Icc 1 (N + 1), clusterRate a b N c l * g l
      = ∑ m ∈ Finset.Icc 1 N, clusterFlux a b c m * (g (m + 1) - g m - g 1) := by
  have h1 : ∑ l ∈ Finset.Icc 1 (N + 1),
      (if l ∈ Finset.Icc 2 (N + 1) then clusterFlux a b c (l - 1) else 0) * g l
        = ∑ m ∈ Finset.Icc 1 N, clusterFlux a b c m * g (m + 1) := by
    simp_rw [ite_mul, zero_mul]
    rw [sum_ite_mem, Finset.inter_eq_right.2 (Finset.Icc_subset_Icc_left (by omega)),
      ← map_add_right_Icc 1 N 1, sum_map]
    simp
  have h2 : ∑ l ∈ Finset.Icc 1 (N + 1),
      (if l ∈ Finset.Icc 1 N then clusterFlux a b c l else 0) * g l
        = ∑ m ∈ Finset.Icc 1 N, clusterFlux a b c m * g m := by
    simp_rw [ite_mul, zero_mul]
    rw [sum_ite_mem, Finset.inter_eq_right.2 (Finset.Icc_subset_Icc_right (by omega))]
  have h3 : ∑ l ∈ Finset.Icc 1 (N + 1),
      (if l = 1 then ∑ m ∈ Finset.Icc 1 N, clusterFlux a b c m else 0) * g l
        = ∑ m ∈ Finset.Icc 1 N, clusterFlux a b c m * g 1 := by
    simp_rw [ite_mul, zero_mul]
    rw [sum_ite_eq' (Finset.Icc 1 (N + 1)) 1, ite_eq_left (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩),
      sum_mul]
  simp only [clusterRate, sub_mul, sum_sub_distrib, mul_sub]
  rw [h1, h2, h3]

/-- **Conservation of the number of molecules**. -/
theorem IsClusterSolution.mass_eq {c : ℕ → ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (h : IsClusterSolution a b N c s) {t₁ t₂ : ℝ} (h₁ : t₁ ∈ s) (h₂ : t₂ ∈ s) :
    clusterMass N (fun l => c l t₁) = clusterMass N (fun l => c l t₂) := by
  have hd : ∀ t ∈ s, HasDerivWithinAt (fun t => clusterMass N (fun l => c l t)) 0 s t := by
    intro t ht
    have h' := HasDerivWithinAt.fun_sum (u := Finset.Icc 1 (N + 1))
      fun l hl => (h t ht l hl).const_mul (l : ℝ)
    refine h'.congr_deriv ?_
    have hw := sum_clusterRate_mul (a := a) (b := b) (N := N) (fun k => c k t) (fun l => (l : ℝ))
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, sub_self, mul_zero,
      sum_const_zero] at hw
    rw [← hw]
    exact sum_congr rfl fun l _ => mul_comm _ _
  have := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (fun _ _ => by simp) h₂ h₁
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at this

section Positive

variable (ha : ∀ l, 0 < a l) (hb : ∀ l, 0 < b l)

include ha hb

/-- **The free energy of a solution** with positive concentrations changes at the rate
`freeEnergyProduction`. -/
theorem IsClusterSolution.hasDerivAt_freeEnergy {c : ℕ → ℝ → ℝ} {s : Set ℝ}
    (h : IsClusterSolution a b N c s) {t : ℝ} (ht : t ∈ s)
    (hc : ∀ l ∈ Finset.Icc 1 (N + 1), 0 < c l t) :
    HasDerivWithinAt (fun t => clusterFreeEnergy a b N (fun l => c l t))
      (freeEnergyProduction a b N (fun l => c l t)) s t := by
  have hQ : ∀ l, clusterWeight a b l ≠ 0 := fun l => (clusterWeight_pos ha hb l).ne'
  have hterm : ∀ l ∈ Finset.Icc 1 (N + 1),
      HasDerivWithinAt (fun t => c l t * (log (c l t / clusterWeight a b l) - 1))
        (clusterRate a b N (fun k => c k t) l * log (c l t / clusterWeight a b l)) s t := by
    intro l hl
    have h1 := h t ht l hl
    have h2 := ((h1.div_const (clusterWeight a b l)).log
      (div_ne_zero (hc l hl).ne' (hQ l))).sub_const 1
    refine (h1.mul h2).congr_deriv ?_
    have := (hc l hl).ne'
    have := hQ l
    field_simp
    ring
  refine (HasDerivWithinAt.fun_sum hterm).congr_deriv ?_
  rw [sum_clusterRate_mul (g := fun l => log (c l t / clusterWeight a b l)),
    freeEnergyProduction, ← sum_neg_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  have hm0 := (hc m (Finset.mem_Icc.2 ⟨hm.1, by omega⟩)).ne'
  have hm1 := (hc (m + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).ne'
  have h1 := (hc 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)).ne'
  have ha' := (ha m).ne'
  have hb' := (hb (m + 1)).ne'
  have hbal := detailedBalance_clusterWeight (a := a) (hb _).ne' hm.1
  have hQs : clusterWeight a b (m + 1) = a m * clusterWeight a b m / b (m + 1) := by
    rw [hbal, mul_div_cancel_left₀ _ hb']
  rw [← mul_neg]
  refine congrArg (clusterFlux a b (fun k => c k t) m * ·) ?_
  rw [clusterWeight_one, div_one, hQs, log_div (mul_ne_zero (mul_ne_zero ha' h1) hm0)
      (mul_ne_zero hb' hm1), log_div hm1 (div_ne_zero (mul_ne_zero ha' (hQ m)) hb'),
    log_div hm0 (hQ m), log_div (mul_ne_zero ha' (hQ m)) hb', log_mul (mul_ne_zero ha' h1) hm0,
    log_mul hb' hm1, log_mul ha' h1, log_mul ha' (hQ m)]
  ring

omit ha hb in
private theorem flux_mul_log_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (x - y) * log (x / y) ∧ ((x - y) * log (x / y) = 0 ↔ x = y) := by
  have key : x ≠ y → 0 < (x - y) * log (x / y) := by
    intro h
    rcases h.lt_or_gt with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.2 h)
        (log_neg (div_pos hx hy) ((div_lt_one hy).2 h))
    · exact mul_pos (sub_pos.2 h) (log_pos ((one_lt_div hy).2 h))
  by_cases h : x = y
  · simp [h]
  · exact ⟨(key h).le, iff_of_false (key h).ne' h⟩

private theorem summand_nonneg {c : ℕ → ℝ} (hc : ∀ l ∈ Finset.Icc 1 (N + 1), 0 < c l) {m : ℕ}
    (hm : m ∈ Finset.Icc 1 N) :
    0 ≤ clusterFlux a b c m * log (a m * c 1 * c m / (b (m + 1) * c (m + 1))) ∧
      (clusterFlux a b c m * log (a m * c 1 * c m / (b (m + 1) * c (m + 1))) = 0 ↔
        clusterFlux a b c m = 0) := by
  rw [Finset.mem_Icc] at hm
  have h := flux_mul_log_nonneg
    (mul_pos (mul_pos (ha m) (hc 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)))
      (hc m (Finset.mem_Icc.2 ⟨hm.1, by omega⟩)))
    (mul_pos (hb (m + 1)) (hc (m + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)))
  rw [clusterFlux, sub_eq_zero]
  exact h

/-- **The second law**: the free energy does not increase. -/
theorem freeEnergyProduction_nonpos {c : ℕ → ℝ} (hc : ∀ l ∈ Finset.Icc 1 (N + 1), 0 < c l) :
    freeEnergyProduction a b N c ≤ 0 :=
  neg_nonpos.2 (sum_nonneg fun _ hm => (summand_nonneg ha hb hc hm).1)

/-- The free energy rests exactly in equilibrium `c_l = Q_l c_1^l`. -/
theorem freeEnergyProduction_eq_zero_iff {c : ℕ → ℝ}
    (hc : ∀ l ∈ Finset.Icc 1 (N + 1), 0 < c l) :
    freeEnergyProduction a b N c = 0 ↔
      ∀ l ∈ Finset.Icc 1 (N + 1), c l = clusterWeight a b l * c 1 ^ l := by
  rw [freeEnergyProduction, neg_eq_zero,
    sum_eq_zero_iff_of_nonneg fun _ hm => (summand_nonneg ha hb hc hm).1]
  have hbal : ∀ m ∈ Finset.Icc 1 N, c m = clusterWeight a b m * c 1 ^ m →
      (clusterFlux a b c m = 0 ↔ c (m + 1) = clusterWeight a b (m + 1) * c 1 ^ (m + 1)) := by
    intro m hm h
    have e := detailedBalance_clusterWeight (a := a) (hb _).ne' (Finset.mem_Icc.1 hm).1
    have : clusterFlux a b c m
        = b (m + 1) * (clusterWeight a b (m + 1) * c 1 ^ (m + 1) - c (m + 1)) := by
      rw [clusterFlux, h]
      linear_combination c 1 ^ (m + 1) * e
    rw [this, mul_eq_zero, or_iff_right (hb (m + 1)).ne', sub_eq_zero, eq_comm]
  constructor
  · intro h l hl
    rw [Finset.mem_Icc] at hl
    obtain ⟨hl1, hlN⟩ := hl
    induction l, hl1 using Nat.le_induction with
    | base => rw [clusterWeight_one, one_mul, pow_one]
    | succ m hm ih =>
      have hmN : m ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨hm, by omega⟩
      exact (hbal m hmN (ih (by omega))).1 ((summand_nonneg ha hb hc hmN).2.1 (h m hmN))
  · intro h m hm
    refine (summand_nonneg ha hb hc hm).2.2 ?_
    have hm' := Finset.mem_Icc.1 hm
    exact (hbal m hm (h m (Finset.mem_Icc.2 ⟨hm'.1, by omega⟩))).2
      (h (m + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))

/-- **For every mass there is exactly one equilibrium** `c_l = Q_l z^l` with `z > 0`. -/
theorem existsUnique_equilibrium {ρ : ℝ} (hρ : 0 < ρ) :
    ∃! z : ℝ, 0 < z ∧ clusterMass N (fun l => clusterWeight a b l * z ^ l) = ρ := by
  set f : ℝ → ℝ := fun z => clusterMass N (fun l => clusterWeight a b l * z ^ l) with hf
  have hmono : StrictMonoOn f (Ici 0) := by
    intro x hx y _ hxy
    refine sum_lt_sum (fun l _ => ?_) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, ?_⟩
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx hxy.le l) (clusterWeight_pos ha hb l).le) (Nat.cast_nonneg l)
    · simpa [clusterWeight_one] using hxy
  have hcont : Continuous f := by
    unfold f clusterMass
    fun_prop
  have h0 : f 0 = 0 := by
    refine sum_eq_zero fun l hl => ?_
    have : l ≠ 0 := by have := (Finset.mem_Icc.1 hl).1; omega
    simp [zero_pow this]
  have hρf : ρ ≤ f ρ := by
    have := single_le_sum (s := Finset.Icc 1 (N + 1))
      (f := fun l : ℕ => (l : ℝ) * (clusterWeight a b l * ρ ^ l))
      (fun l _ => mul_nonneg (Nat.cast_nonneg l)
        (mul_nonneg (clusterWeight_pos ha hb l).le (pow_nonneg hρ.le l)))
      (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩ : 1 ∈ Finset.Icc 1 (N + 1))
    simpa [clusterWeight_one, hf, clusterMass] using this
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hρ.le hcont.continuousOn
    (show ρ ∈ Icc (f 0) (f ρ) from ⟨h0.symm ▸ hρ.le, hρf⟩)
  have hz0 : 0 < z := by
    rcases hz.1.lt_or_eq with h | h
    · exact h
    · rw [← h, h0] at hfz
      exact absurd hfz hρ.ne
  exact ⟨z, ⟨hz0, hfz⟩, fun y hy => hmono.injOn hy.1.le hz0.le (hy.2.trans hfz.symm)⟩

/-- **The equilibrium minimizes the free energy** among all states of the same mass, and it is the
only minimizer. -/
theorem clusterFreeEnergy_equilibrium_le {z : ℝ} (hz : 0 < z) {c : ℕ → ℝ}
    (hc : ∀ l ∈ Finset.Icc 1 (N + 1), 0 ≤ c l)
    (hmass : clusterMass N c = clusterMass N (fun l => clusterWeight a b l * z ^ l)) :
    clusterFreeEnergy a b N (fun l => clusterWeight a b l * z ^ l) ≤ clusterFreeEnergy a b N c ∧
      (clusterFreeEnergy a b N c
          = clusterFreeEnergy a b N (fun l => clusterWeight a b l * z ^ l) →
        ∀ l ∈ Finset.Icc 1 (N + 1), c l = clusterWeight a b l * z ^ l) := by
  set e : ℕ → ℝ := fun l => clusterWeight a b l * z ^ l with he
  have he0 : ∀ l, 0 < e l := fun l => mul_pos (clusterWeight_pos ha hb l) (pow_pos hz l)
  set d : ℕ → ℝ := fun l => e l * InformationTheory.klFun (c l / e l) with hd
  have hsplit : ∀ l ∈ Finset.Icc 1 (N + 1), c l * (log (c l / clusterWeight a b l) - 1)
      = e l * (log (e l / clusterWeight a b l) - 1) + d l + (l * c l - l * e l) * log z := by
    intro l _
    have hQ := (clusterWeight_pos ha hb l).ne'
    have hel : log (e l / clusterWeight a b l) = l * log z := by
      rw [he]
      simp only
      rw [mul_div_cancel_left₀ _ hQ, log_pow]
    rw [hel, hd]
    simp only [InformationTheory.klFun]
    rcases eq_or_ne (c l) 0 with h | h
    · rw [h]
      simp only [zero_div, zero_mul]
      ring
    · have : log (c l / clusterWeight a b l) = log (c l / e l) + l * log z := by
        rw [← hel, ← log_mul (div_ne_zero h (he0 l).ne') (div_ne_zero (he0 l).ne' hQ),
          div_mul_div_cancel₀ (he0 l).ne']
      rw [this]
      have := (he0 l).ne'
      field_simp
      ring
  have hF : clusterFreeEnergy a b N c
      = clusterFreeEnergy a b N e + ∑ l ∈ Finset.Icc 1 (N + 1), d l := by
    rw [clusterFreeEnergy, clusterFreeEnergy, sum_congr rfl hsplit, sum_add_distrib,
      sum_add_distrib, ← sum_mul, sum_sub_distrib]
    unfold clusterMass at hmass
    rw [hmass, sub_self, zero_mul, add_zero]
  have hd0 : ∀ l ∈ Finset.Icc 1 (N + 1), 0 ≤ d l := fun l hl =>
    mul_nonneg (he0 l).le (InformationTheory.klFun_nonneg (div_nonneg (hc l hl) (he0 l).le))
  refine ⟨hF ▸ le_add_of_nonneg_right (sum_nonneg hd0), fun h l hl => ?_⟩
  rw [hF, add_eq_left, sum_eq_zero_iff_of_nonneg hd0] at h
  have := (mul_eq_zero.1 (h l hl)).resolve_left (he0 l).ne'
  rw [InformationTheory.klFun_eq_zero_iff (div_nonneg (hc l hl) (he0 l).le),
    div_eq_one_iff_eq (he0 l).ne'] at this
  exact this

end Positive

end PhysicsMath.StatisticalMechanics.Nucleation
