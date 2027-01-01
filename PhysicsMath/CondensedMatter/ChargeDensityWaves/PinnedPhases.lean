module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.GlobalFlow
public import PhysicsMath.Mathematics.AutonomousUniqueness
public import PhysicsMath.Mathematics.QuasimonotoneComparison

/-!
# Coupled phases that are pinned by impurities

A charge density wave, or another periodic structure, described by the phases `x i` at finitely
many sites. They are pulled towards their neighbours by springs of the stiffness `K i j`, driven
by a uniform force `F` (the electric field) and by a force `f i (x i)` of period `2π` at each site
(the impurities or the substrate). The motion is overdamped, `x i' = ∑ j, K i j (x j - x i) + F +
f i (x i)`.

This file gives existence and uniqueness for all times and the theorem of Middleton that the
motion preserves the order of configurations ("no passing").

## Physical assumptions
The equation of motion is an input that describes the system (a model, not derived here). It is an
approximation: the amplitude of the charge density wave is taken as fixed, so that only the phase
moves; there is friction and no inertia; thermal noise is neglected.

## Main definitions
- `PinnedPhases ι`, `PinnedPhases.IsConnected`, `PinnedPhases.force`, `PinnedPhases.IsMotion`
- `PinnedPhases.sinePinned`: the example of sinusoidal pinning

## Main results
- `PinnedPhases.exists_isMotion`, `PinnedPhases.IsMotion.eq_of_eq_zero`
- `PinnedPhases.IsMotion.le_of_le`: **no passing**

## Not covered
The continuum model, the dynamics of the amplitude, and the critical behaviour near the threshold.

## References
- D. S. Fisher, *Sliding charge-density waves as a dynamic critical phenomenon*,
  Phys. Rev. B **31**, 1396 (1985), doi 10.1103/PhysRevB.31.1396
- A. A. Middleton, *Asymptotic uniqueness of the sliding state for charge-density waves*,
  Phys. Rev. Lett. **68**, 670 (1992), doi 10.1103/PhysRevLett.68.670
-/

@[expose] public section

open Real Set Finset
open scoped NNReal

namespace PhysicsMath.CondensedMatter.ChargeDensityWaves

open Mathematics

/-- **Coupled pinned phases** on a finite set of sites. -/
structure PinnedPhases (ι : Type*) where
  /-- The stiffness of the spring between two sites. -/
  coupling : ι → ι → ℝ
  /-- Action equals reaction. -/
  coupling_symm : ∀ i j, coupling i j = coupling j i
  /-- The springs pull towards each other. -/
  coupling_nonneg : ∀ i j, 0 ≤ coupling i j
  /-- The force of the impurity at a site as a function of the phase there. -/
  pin : ι → ℝ → ℝ
  /-- A common Lipschitz constant of the pinning forces. -/
  lip : ℝ≥0
  /-- The pinning forces are Lipschitz. -/
  lipschitz_pin : ∀ i, LipschitzWith lip (pin i)
  /-- The pinning forces have the period `2π` of the structure. -/
  periodic_pin : ∀ i, Function.Periodic (pin i) (2 * π)

namespace PinnedPhases

variable {ι : Type*} (S : PinnedPhases ι)

/-- All sites are joined by a chain of springs. -/
def IsConnected : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => 0 < S.coupling a b) i j

/-- Impurities that pin the phase at site `i` to the phase `β i` with the strength `V`, all sites
coupled by the springs `K`. -/
noncomputable def sinePinned (K : ι → ι → ℝ) (hsymm : ∀ i j, K i j = K j i)
    (hK : ∀ i j, 0 ≤ K i j) (V : ℝ) (β : ι → ℝ) : PinnedPhases ι where
  coupling := K
  coupling_symm := hsymm
  coupling_nonneg := hK
  pin i x := -V * sin (x - β i)
  lip := ‖V‖₊
  lipschitz_pin i := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [coe_nnNorm, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_neg, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h := lipschitzWith_sin.dist_le_mul (x - β i) (y - β i)
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right] at h
  periodic_pin i x := by
    simp only [add_sub_right_comm, sin_add_two_pi]

variable [Fintype ι]

/-- The force of the springs on the site `i`. -/
def pull (y : ι → ℝ) (i : ι) : ℝ := ∑ j, S.coupling i j * (y j - y i)

/-- The total force on the site `i` in the configuration `y` with the drive `F`. -/
def force (F : ℝ) (y : ι → ℝ) (i : ι) : ℝ := S.pull y i + F + S.pin i (y i)

/-- `x` is a **motion** with the drive `F`: each phase moves with the force on it. -/
def IsMotion (F : ℝ) (x : ℝ → ι → ℝ) : Prop := ∀ t, HasDerivAt x (S.force F (x t)) t

/-- The force of the springs does work equal to the decrease of their energy. -/
theorem sum_coupling_mul_sub (y v : ι → ℝ) :
    ∑ i, ∑ j, S.coupling i j * ((y i - y j) * (v i - v j)) = -(2 * ∑ i, S.pull y i * v i) := by
  have h1 : ∑ i, ∑ j, S.coupling i j * ((y i - y j) * v i) = -∑ i, S.pull y i * v i := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [pull, sum_mul, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, S.coupling i j * ((y i - y j) * v j)
      = -∑ i, ∑ j, S.coupling i j * ((y i - y j) * v i) := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [S.coupling_symm]; ring
  simp only [mul_sub, sum_sub_distrib] at h2 h1 ⊢
  linarith

variable {S} {F G : ℝ} {x y : ℝ → ι → ℝ}

theorem IsMotion.hasDerivAt_apply (hx : S.IsMotion F x) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => x s i) (S.force F (x t) i) t :=
  hasDerivAt_pi.mp (hx t) i

theorem IsMotion.continuous (hx : S.IsMotion F x) : Continuous x :=
  continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt

/-- The pinning forces are bounded, being continuous and periodic. -/
theorem exists_pin_bound (S : PinnedPhases ι) : ∃ B, 0 ≤ B ∧ ∀ i x, |S.pin i x| ≤ B := by
  have h : ∀ i, ∃ C, ∀ x, |S.pin i x| ≤ C := fun i => by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
      ((S.periodic_pin i).isBounded_of_continuous two_pi_pos.ne'
        (S.lipschitz_pin i).continuous)
    exact ⟨C, fun x => hC _ (mem_range_self x)⟩
  choose C hC using h
  refine ⟨∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _, fun i x => ?_⟩
  exact ((hC i x).trans (le_abs_self _)).trans
    (single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

/-- The force depends on the configuration in a Lipschitz way. -/
theorem exists_lipschitzWith_force (S : PinnedPhases ι) :
    ∃ Λ : ℝ≥0, ∀ F, LipschitzWith Λ (S.force F) := by
  set C : ℝ := 2 * ∑ i, ∑ j, S.coupling i j with hC
  have hC0 : 0 ≤ C := mul_nonneg zero_le_two
    (sum_nonneg fun i _ => sum_nonneg fun j _ => S.coupling_nonneg i j)
  refine ⟨⟨C, hC0⟩ + S.lip, fun F => LipschitzWith.of_dist_le_mul fun u v => ?_⟩
  change dist (S.force F u) (S.force F v) ≤ (C + S.lip) * dist u v
  have hd : 0 ≤ dist u v := dist_nonneg
  refine (dist_pi_le_iff (mul_nonneg (add_nonneg hC0 S.lip.2) hd)).mpr fun i => ?_
  have hco : ∀ j, |u j - v j| ≤ dist u v := fun j => by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist u v j
  have h1 : |S.pull u i - S.pull v i| ≤ C * dist u v := by
    rw [pull, pull, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∀ j, |S.coupling i j * (u j - u i) - S.coupling i j * (v j - v i)|
        ≤ S.coupling i j * (2 * dist u v) := fun j => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (S.coupling_nonneg i j), sub_sub_sub_comm]
      refine mul_le_mul_of_nonneg_left ?_ (S.coupling_nonneg i j)
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (hco j) (hco i))
    refine (sum_le_sum fun j _ => h2 j).trans ?_
    rw [← sum_mul, ← mul_assoc, mul_comm _ (2 : ℝ)]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) hd
    exact single_le_sum (f := fun i => ∑ j, S.coupling i j)
      (fun i _ => sum_nonneg fun j _ => S.coupling_nonneg i j) (Finset.mem_univ i)
  have h3 : |S.pin i (u i) - S.pin i (v i)| ≤ S.lip * dist u v := by
    rw [← Real.dist_eq]
    refine ((S.lipschitz_pin i).dist_le_mul _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (dist_le_pi_dist u v i) S.lip.2
  rw [Real.dist_eq, force, force, add_mul]
  have e : S.pull u i + F + S.pin i (u i) - (S.pull v i + F + S.pin i (v i))
      = S.pull u i - S.pull v i + (S.pin i (u i) - S.pin i (v i)) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h1 h3)

/-- **A motion exists for all times** from every initial configuration. -/
theorem exists_isMotion (S : PinnedPhases ι) (F : ℝ) (y₀ : ι → ℝ) :
    ∃ x, x 0 = y₀ ∧ S.IsMotion F x := by
  obtain ⟨Λ, hΛ⟩ := S.exists_lipschitzWith_force
  exact exists_hasDerivAt_of_lipschitzWith (hΛ F) y₀

/-- A motion is determined by its initial configuration. -/
theorem IsMotion.eq_of_eq_zero (hx : S.IsMotion F x) (hy : S.IsMotion F y) (h : x 0 = y 0) :
    x = y := by
  obtain ⟨Λ, hΛ⟩ := S.exists_lipschitzWith_force
  exact ODE_solution_unique_univ (v := fun _ => S.force F) (s := fun _ => univ) (K := Λ)
    (t₀ := 0) (fun _ => (hΛ F).lipschitzOnWith) (fun t => ⟨hx t, mem_univ _⟩)
    (fun t => ⟨hy t, mem_univ _⟩) h

/-- A motion, started later, is a motion. -/
theorem IsMotion.comp_add (hx : S.IsMotion F x) (s : ℝ) : S.IsMotion F fun t => x (s + t) :=
  fun t => (hx (s + t)).comp_const_add s t

/-- A motion shifted by a whole number of periods at all sites is a motion. -/
theorem IsMotion.add_period (hx : S.IsMotion F x) (k : ℤ) :
    S.IsMotion F fun t i => x t i + k * (2 * π) := by
  intro t
  have h : S.force F (fun i => x t i + k * (2 * π)) = S.force F (x t) := by
    funext i
    have h1 : S.pull (fun i => x t i + k * (2 * π)) i = S.pull (x t) i := by
      simp only [pull, add_sub_add_right_eq_sub]
    rw [force, force, h1, (S.periodic_pin i).int_mul k]
  rw [h]
  exact (hx t).add_const fun _ => (k : ℝ) * (2 * π)

/-- **No passing** (Middleton): configurations that are ordered at `t = 0` stay ordered, also if
the upper one is driven with a larger force. -/
theorem IsMotion.le_of_le (hx : S.IsMotion F x) (hy : S.IsMotion G y) (hFG : F ≤ G)
    (h0 : ∀ i, x 0 i ≤ y 0 i) {t : ℝ} (ht : 0 ≤ t) (i : ι) : x t i ≤ y t i := by
  have key := nonneg_of_deriv_ge_at_min (q := fun t i => y t i - x t i)
    (q' := fun t i => S.force G (y t) i - S.force F (x t) i) (L := S.lip)
    (fun t _ i => (hy.hasDerivAt_apply t i).sub (hx.hasDerivAt_apply t i))
    (fun t _ i δ hδ hi hmin => ?_) (fun i => sub_nonneg.mpr (h0 i)) t ht i
  · exact sub_nonneg.mp key
  have h1 : S.pull (x t) i ≤ S.pull (y t) i := by
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (S.coupling_nonneg i j)
    have := hmin j
    linarith
  have h2 : |S.pin i (y t i) - S.pin i (x t i)| ≤ S.lip * δ := by
    rw [← Real.dist_eq]
    refine ((S.lipschitz_pin i).dist_le_mul _ _).trans_eq ?_
    rw [Real.dist_eq, hi, abs_neg, abs_of_pos hδ]
  have h3 := (abs_le.mp h2).1
  simp only [force]
  linarith

/-- A motion that starts above `a` at all sites stays above `a + (F - B) t`, where `B` bounds the
pinning forces, and correspondingly from above. -/
theorem IsMotion.add_mul_le (hx : S.IsMotion F x) {B : ℝ} (hB : ∀ i z, |S.pin i z| ≤ B) {a : ℝ}
    (h0 : ∀ i, a ≤ x 0 i) {t : ℝ} (ht : 0 ≤ t) (i : ι) : a + (F - B) * t ≤ x t i := by
  have key := nonneg_of_deriv_ge_at_min (q := fun t i => x t i - (a + (F - B) * t))
    (q' := fun t i => S.force F (x t) i - (F - B) * 1) (L := 0)
    (fun t _ i => (hx.hasDerivAt_apply t i).sub
      (((hasDerivAt_id t).const_mul (F - B)).const_add a))
    (fun t _ i δ _ hi hmin => ?_) (fun i => by simpa using h0 i) t ht i
  · exact sub_nonneg.mp key
  have h1 : 0 ≤ S.pull (x t) i := by
    refine sum_nonneg fun j _ => mul_nonneg (S.coupling_nonneg i j) ?_
    have := hmin j
    linarith
  have h2 := (abs_le.mp (hB i (x t i))).1
  simp only [force]
  linarith

/-- The upper bound that goes with `IsMotion.add_mul_le`. -/
theorem IsMotion.le_add_mul (hx : S.IsMotion F x) {B : ℝ} (hB : ∀ i z, |S.pin i z| ≤ B) {a : ℝ}
    (h0 : ∀ i, x 0 i ≤ a) {t : ℝ} (ht : 0 ≤ t) (i : ι) : x t i ≤ a + (F + B) * t := by
  have key := nonneg_of_deriv_ge_at_min (q := fun t i => a + (F + B) * t - x t i)
    (q' := fun t i => (F + B) * 1 - S.force F (x t) i) (L := 0)
    (fun t _ i => (((hasDerivAt_id t).const_mul (F + B)).const_add a).sub
      (hx.hasDerivAt_apply t i))
    (fun t _ i δ _ hi hmin => ?_) (fun i => by simpa using h0 i) t ht i
  · exact sub_nonneg.mp key
  have h1 : S.pull (x t) i ≤ 0 := by
    refine sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (S.coupling_nonneg i j) ?_
    have := hmin j
    linarith
  have h2 := (abs_le.mp (hB i (x t i))).2
  simp only [force]
  linarith

end PinnedPhases

end PhysicsMath.CondensedMatter.ChargeDensityWaves
