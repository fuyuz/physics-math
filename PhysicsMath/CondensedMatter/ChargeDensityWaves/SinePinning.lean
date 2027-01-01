module

public import Mathlib.Analysis.Complex.Trigonometric
public import PhysicsMath.CondensedMatter.ChargeDensityWaves.Threshold

/-!
# The threshold field of sinusoidal pinning

Impurities that pin the phase at the site `i` to the value `β i` with the force
`-V sin(x i - β i)`. With connected springs the threshold never exceeds `V`; it equals `V` if all impurities prefer the
same phase; and a stiff structure among impurities with different phases is pinned weakly: its
threshold is at most `V |N⁻¹ ∑ e^{i β}|` plus a term of the order of `V² / stiffness`.

## Physical assumptions
Those of `PinnedPhases`, and the sinusoidal form of the pinning force, an input.

## Main results
- `PinnedPhases.thresholdUp_sinePinned_le`: `F₊ ≤ V`
- `PinnedPhases.thresholdUp_sinePinned_const`: `F₊ = V` for equal phases
- `PinnedPhases.thresholdUp_sinePinned_le_of_stiff`
- `PinnedPhases.exists_stiffness`: connected springs have a positive stiffness

## Not covered
The scaling of the threshold with the size for random `β` (Fukuyama-Lee-Rice), which needs
probability.

## References
- D. S. Fisher, *Sliding charge-density waves as a dynamic critical phenomenon*,
  Phys. Rev. B **31**, 1396 (1985), doi 10.1103/PhysRevB.31.1396
-/

@[expose] public section

open Real Set Finset

namespace PhysicsMath.CondensedMatter.ChargeDensityWaves

open Mathematics

namespace PinnedPhases

variable {ι : Type*} [Fintype ι] {K : ι → ι → ℝ} {hsymm : ∀ i j, K i j = K j i}
  {hK : ∀ i j, 0 ≤ K i j} {V F : ℝ} {β y : ι → ℝ}

/-- The forces of the springs cancel in the sum over all sites. -/
theorem sum_pull (S : PinnedPhases ι) (y : ι → ℝ) : ∑ i, S.pull y i = 0 := by
  have h : ∑ i, S.pull y i = -∑ i, S.pull y i := by
    conv_lhs => simp only [pull]; rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [pull, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [S.coupling_symm]; ring
  linarith

/-- At rest the total drive balances the total pinning force. -/
theorem IsRest.card_mul_eq (hy : (sinePinned K hsymm hK V β).IsRest F y) :
    Fintype.card ι * F = V * ∑ i, sin (y i - β i) := by
  have h := sum_eq_zero fun i (_ : i ∈ Finset.univ) => hy i
  simp only [force, sum_add_distrib, sum_pull, zero_add] at h
  simp only [sinePinned, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  linarith

variable [Nonempty ι]

private theorem card_pos' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos

/-- No state at rest exists for a drive larger than the pinning force. -/
theorem IsRest.abs_le (hy : (sinePinned K hsymm hK V β).IsRest F y) : |F| ≤ |V| := by
  have h1 : |∑ i, sin (y i - β i)| ≤ Fintype.card ι := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun i _ => abs_sin_le_one _).trans_eq ?_
    simp
  have h := congrArg abs hy.card_mul_eq
  rw [abs_mul, abs_mul, Nat.abs_cast] at h
  refine le_of_mul_le_mul_left ?_ (card_pos' (ι := ι))
  rw [h, mul_comm _ |V|]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- **The threshold does not exceed the pinning force.** -/
theorem thresholdUp_sinePinned_le (hS : (sinePinned K hsymm hK V β).IsConnected) (hV : 0 ≤ V) :
    (sinePinned K hsymm hK V β).thresholdUp ≤ V := by
  set S := sinePinned K hsymm hK V β
  have h := S.setOf_exists_isRest_eq_Icc hS
  have hmem : S.thresholdUp ∈ {F | ∃ y, S.IsRest F y} :=
    h ▸ right_mem_Icc.mpr (S.thresholdDown_le_thresholdUp hS)
  obtain ⟨y, hy⟩ := hmem
  exact (le_abs_self _).trans (hy.abs_le.trans_eq (abs_of_nonneg hV))

/-- **Impurities that all prefer the same phase pin with their full force.** -/
theorem thresholdUp_sinePinned_const {b : ℝ}
    (hS : (sinePinned K hsymm hK V fun _ => b).IsConnected) (hV : 0 ≤ V) :
    (sinePinned K hsymm hK V fun _ => b).thresholdUp = V := by
  refine le_antisymm (thresholdUp_sinePinned_le hS hV) ?_
  set S := sinePinned K hsymm hK V fun _ => b with hSdef
  have hrest : S.IsRest V fun _ => b - π / 2 + π := fun i => by
    have e : b - π / 2 + π - b = π / 2 := by ring
    simp [force, pull, hSdef, sinePinned, e]
  have h : V ∈ {F | ∃ y, S.IsRest F y} := ⟨_, hrest⟩
  rw [S.setOf_exists_isRest_eq_Icc hS] at h
  exact h.2

omit [Nonempty ι] in
/-- Connected springs have a positive stiffness: the energy of a deformation with mean zero is at
least a multiple of its square. -/
theorem exists_stiffness (hK : ∀ i j, 0 ≤ K i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => 0 < K a b) i j) :
    ∃ lam > 0, ∀ z : ι → ℝ, ∑ i, z i = 0 →
      lam * ∑ i, z i ^ 2 ≤ (∑ i, ∑ j, K i j * (z i - z j) ^ 2) / 2 := by
  obtain ⟨lam, hlam, h⟩ := exists_pos_mul_sum_sq_le_dirichlet hK hconn
  refine ⟨lam / 2, half_pos hlam, fun z hz => ?_⟩
  have := h z hz
  linarith

omit [Nonempty ι] in
/-- The sum of the sines is at most the length of the sum of the unit vectors `e^{i β}`. -/
private theorem sum_sin_sub_le (β : ι → ℝ) (a : ℝ) :
    ∑ i, sin (a - β i) ≤ ‖∑ i, Complex.exp (β i * Complex.I)‖ := by
  set Z := ∑ i, Complex.exp (β i * Complex.I) with hZ
  have h : ∑ i, sin (a - β i)
      = (Complex.exp (a * Complex.I) * (starRingEnd ℂ) Z).im := by
    rw [hZ, map_sum, mul_sum, Complex.im_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    have e : (a : ℂ) * Complex.I + β i * -Complex.I = ((a - β i : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_ofReal_mul_I_im]
  rw [h]
  refine (Complex.im_le_norm _).trans_eq ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, RCLike.norm_conj]

/-- **A stiff structure is pinned weakly by impurities with different phases.** -/
theorem thresholdUp_sinePinned_le_of_stiff (hS : (sinePinned K hsymm hK V β).IsConnected)
    (hV : 0 ≤ V) {lam : ℝ} (hlam : 0 < lam)
    (hstiff : ∀ z : ι → ℝ, ∑ i, z i = 0 →
      lam * ∑ i, z i ^ 2 ≤ (∑ i, ∑ j, K i j * (z i - z j) ^ 2) / 2) :
    (sinePinned K hsymm hK V β).thresholdUp
      ≤ V * (‖∑ i, Complex.exp (β i * Complex.I)‖ / Fintype.card ι) + V ^ 2 / lam := by
  set S := sinePinned K hsymm hK V β with hSdef
  have hmem : S.thresholdUp ∈ {F | ∃ y, S.IsRest F y} := by
    rw [S.setOf_exists_isRest_eq_Icc hS]
    exact right_mem_Icc.mpr (S.thresholdDown_le_thresholdUp hS)
  obtain ⟨y, hy⟩ := hmem
  set F := S.thresholdUp
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 < N := card_pos'
  set m := (∑ i, y i) / N with hm
  set z : ι → ℝ := fun i => y i - m with hz
  have hz0 : ∑ i, z i = 0 := by
    simp only [hz, hm, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← hN]
    rw [mul_div_cancel₀ _ hN0.ne', sub_self]
  -- the balance of forces, projected on the deformation
  have hdir : ∑ i, ∑ j, K i j * (z i - z j) ^ 2 = -(2 * ∑ i, z i * S.pull y i) := by
    have h1 : ∑ i, z i * S.pull y i = ∑ i, ∑ j, K i j * (z i * (z j - z i)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [pull, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [hz, hSdef, sinePinned]
      ring
    have h2 : ∑ i, z i * S.pull y i = ∑ i, ∑ j, K i j * (z j * (z i - z j)) := by
      rw [h1, sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hsymm]
    rw [two_mul]
    nth_rewrite 1 [h1]
    rw [h2, ← sum_add_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hforce : ∑ i, z i * S.pull y i = V * ∑ i, z i * sin (y i - β i) := by
    have h : ∀ i, S.pull y i = V * sin (y i - β i) - F := fun i => by
      have h := hy i
      simp only [force, hSdef, sinePinned] at h ⊢
      linarith
    simp only [h, mul_sub, sum_sub_distrib, ← sum_mul, hz0, zero_mul, sub_zero, mul_sum,
      mul_left_comm]
  have hzsin : -∑ i, z i * sin (y i - β i) ≤ ∑ i, |z i| := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun i _ => (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have hsum : ∑ i, |z i| ≤ N * V / lam := by
    set A := ∑ i, |z i| with hA
    have hA0 : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
    have hcs : A ^ 2 ≤ N * ∑ i, z i ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |z i|)
      simpa only [sq_abs, card_univ, ← hN] using h
    have h1 : lam * ∑ i, z i ^ 2 ≤ V * A := by
      refine (hstiff z hz0).trans ?_
      rw [hdir, hforce]
      have := mul_le_mul_of_nonneg_left hzsin hV
      linarith
    have h2 : lam * A * A ≤ N * V * A := by
      have h3 := mul_le_mul_of_nonneg_left hcs hlam.le
      have h4 := mul_le_mul_of_nonneg_left h1 hN0.le
      linarith
    rw [le_div_iff₀ hlam, mul_comm]
    rcases hA0.eq_or_lt with h | h
    · rw [← h, mul_zero]
      positivity
    · exact le_of_mul_le_mul_right h2 h
  -- each sine differs from the one at the mean phase by at most the deformation
  have hsin : ∑ i, sin (y i - β i) ≤ ∑ i, sin (m - β i) + ∑ i, |z i| := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h := lipschitzWith_sin.dist_le_mul (y i - β i) (m - β i)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right] at h
    have h1 := (le_abs_self _).trans h
    simp only [hz]
    linarith
  have hbal := hy.card_mul_eq
  rw [← hN] at hbal
  have hW := sum_sin_sub_le β m
  generalize ‖∑ i, Complex.exp (β i * Complex.I)‖ = W at hW ⊢
  refine le_of_mul_le_mul_left ?_ hN0
  have e : N * (V * (W / N) + V ^ 2 / lam) = V * (W + N * V / lam) := by
    field_simp
  rw [hbal, e]
  refine mul_le_mul_of_nonneg_left ?_ hV
  linarith

end PinnedPhases

end PhysicsMath.CondensedMatter.ChargeDensityWaves
