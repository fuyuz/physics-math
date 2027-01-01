module

public import PhysicsMath.StatisticalMechanics.IsingModel.Sharpness.SimonLieb
public import PhysicsMath.StatisticalMechanics.IsingModel.HighTemperature
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Exponential decay of correlations

If `φ_β(S) < 1` for some finite set `S` that contains the origin, then by the inequality of Simon
and Lieb every step of the size of `S` costs a factor `φ_β(S)`: the correlations decay
exponentially, uniformly in the volume, the susceptibility is finite and there is no spontaneous
magnetization.

## Physical assumptions
- The nearest-neighbour ferromagnetic Ising model.

## Main definitions
- `infiniteTwoPoint`: the two-point function `⟨σ_0 σ_x⟩` of the infinite lattice, as the limit of
  the free states of growing boxes

## Main results
- `twoPoint_le_exp_of_phi_lt_one`: exponential decay, uniformly in the volume
- `sum_twoPoint_le_of_phi_lt_one`: the susceptibility in every volume is at most
  `|S| / (1 - φ_β(S))`
- `summable_infiniteTwoPoint`: finite susceptibility of the infinite lattice
- `spontaneousMagnetization_eq_zero_of_phi_lt_one`: no spontaneous magnetization

## References
- B. Simon, *Correlation inequalities and the decay of correlations in ferromagnets*, Commun. Math.
  Phys. **77**, 111 (1980); E. H. Lieb, *A refinement of Simon's correlation inequality*, Commun.
  Math. Phys. **77**, 127 (1980)
- H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Commun. Math. Phys. **343**, 725 (2016), arXiv:1502.03050
-/

@[expose] public section

open Real Finset Filter Topology PhysicsMath.Mathematics
open scoped NNReal

namespace PhysicsMath.StatisticalMechanics.IsingModel

variable {d : ℕ} {Λ S : Finset (Site d)} {β : ℝ}

/-! ### Translates of `S` -/

/-- The sum of the coefficients of the inequality around the site `w` is `φ_β(S)`. -/
theorem sum_boundaryBonds_translate (S : Finset (Site d)) (β : ℝ) (w : Site d) :
    ∑ b ∈ boundaryBonds (S.map (addRightEmbedding w)),
        tanh β * twoPoint (S.map (addRightEmbedding w)) β w
          (insideEnd (S.map (addRightEmbedding w)) b)
      = phi β S := by
  set T := S.map (addRightEmbedding w) with hT
  have hmem : ∀ z, z + w ∈ T ↔ z ∈ S := fun z => by
    rw [hT]; exact mem_map' (addRightEmbedding w)
  have hhead : ∀ b : Bond d, Bond.head (b.1 + w, b.2) = b.head + w := fun b => by
    simp only [Bond.head]; exact add_right_comm _ _ _
  symm
  refine sum_nbij (fun b => (b.1 + w, b.2)) (fun b hb => ?_) (fun a _ b _ h => ?_)
    (fun b hb => ?_) fun b _ => ?_
  · rw [mem_boundaryBonds] at hb ⊢
    rw [hhead, hmem, hmem]
    exact hb
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (add_right_cancel h.1) h.2
  · have hb' : ((b.1 - w, b.2) : Bond d) ∈ boundaryBonds S := by
      rw [mem_coe, mem_boundaryBonds] at hb
      rw [mem_boundaryBonds, ← hmem, ← hmem, ← hhead]
      simpa using hb
    exact ⟨_, hb', by simp⟩
  · have hin : insideEnd T (b.1 + w, b.2) = insideEnd S b + w := by
      unfold insideEnd
      rw [hhead]
      simp only [hmem]
      split <;> rfl
    have h := twoPoint_translate S β 0 (insideEnd S b) w
    rw [zero_add] at h
    rw [hin, h]

/-- A site next to a translate `S + w` is within distance `R + 1` of `w` if `S` lies in the box of
size `R`. -/
private theorem norm_outsideEnd_sub_le {R : ℕ} (hR : S ⊆ box d R) (w : Site d) {b : Bond d}
    (hb : b ∈ boundaryBonds (S.map (addRightEmbedding w))) :
    ‖outsideEnd (S.map (addRightEmbedding w)) b - w‖ ≤ R + 1 := by
  set T := S.map (addRightEmbedding w) with hT
  have hin := insideEnd_mem hb
  have hbox : ‖insideEnd T b - w‖ ≤ R := by
    obtain ⟨u, hu, h⟩ := mem_map.mp hin
    rw [← h, addRightEmbedding_apply, add_sub_cancel_right,
      pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)]
    intro i
    rw [Int.norm_eq_abs]
    exact_mod_cast mem_box.mp (hR hu) i
  have hunit : ‖unitVec b.2‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [unitVec, Pi.single_apply]
    split <;> simp
  have hstep : ‖outsideEnd T b - insideEnd T b‖ ≤ 1 := by
    unfold outsideEnd insideEnd
    split
    · rwa [Bond.head, add_sub_cancel_left]
    · rwa [Bond.head, sub_add_cancel_left, norm_neg]
  have h := norm_sub_le_norm_sub_add_norm_sub (outsideEnd T b) (insideEnd T b) w
  linarith

/-! ### One step -/

/-- **One step of the decay** with free boundary conditions, for a region that need not contain
`S + w`. -/
theorem twoPoint_le_sum_translate (hβ : 0 ≤ β) (h0 : (0 : Site d) ∈ S) (Λ : Finset (Site d))
    {w z : Site d} (hz : z ∉ S.map (addRightEmbedding w)) :
    twoPoint Λ β w z
      ≤ ∑ b ∈ boundaryBonds (S.map (addRightEmbedding w)),
          tanh β * twoPoint (S.map (addRightEmbedding w)) β w
              (insideEnd (S.map (addRightEmbedding w)) b)
            * twoPoint Λ β (outsideEnd (S.map (addRightEmbedding w)) b) z := by
  set T := S.map (addRightEmbedding w) with hT
  have hnn : ∀ (U : Finset (Site d)) (b : Bond d), 0 ≤ tanh β * twoPoint U β w (insideEnd U b)
      * twoPoint Λ β (outsideEnd U b) z := fun U b =>
    mul_nonneg (mul_nonneg (tanh_nonneg_of_nonneg hβ) (twoPoint_nonneg hβ _ _ _))
      (twoPoint_nonneg hβ _ _ _)
  by_cases hw : w ∈ Λ
  swap
  · rw [twoPoint_of_notMem_left hw]
    exact sum_nonneg fun b _ => hnn T b
  have hwT : w ∈ T := mem_map.mpr ⟨0, h0, zero_add w⟩
  set U := T ∩ Λ with hU
  have hUΛ : U ⊆ Λ := inter_subset_right
  have hUT : U ⊆ T := inter_subset_left
  have h := simon_lieb_twoPoint (z := z) hUΛ hβ (mem_inter.mpr ⟨hwT, hw⟩) (mt (@hUT z) hz)
  refine h.trans ?_
  -- A bond that leaves `T ∩ Λ` and does not leave `T` ends outside `Λ`.
  have hzero : ∀ b ∈ boundaryBonds U, b ∉ boundaryBonds T →
      tanh β * twoPoint U β w (insideEnd U b) * twoPoint Λ β (outsideEnd U b) z = 0 := by
    intro b hb hbT
    have hout : outsideEnd U b ∉ Λ := by
      intro hΛ
      have hin := insideEnd_mem hb
      have hnot := outsideEnd_notMem hb
      have hoT : outsideEnd U b ∉ T := fun h => hnot (mem_inter.mpr ⟨h, hΛ⟩)
      have hiT : insideEnd U b ∈ T := hUT hin
      refine hbT (mem_boundaryBonds.mpr fun hiff => ?_)
      unfold insideEnd at hiT
      unfold outsideEnd at hoT
      split_ifs at hiT hoT
      exacts [hoT (hiff.mp hiT), hoT (hiff.mpr hiT)]
    rw [twoPoint_of_notMem_left hout, mul_zero]
  have hle : ∀ b ∈ boundaryBonds U, b ∈ boundaryBonds T →
      tanh β * twoPoint U β w (insideEnd U b) * twoPoint Λ β (outsideEnd U b) z
        ≤ tanh β * twoPoint T β w (insideEnd T b) * twoPoint Λ β (outsideEnd T b) z := by
    intro b hb hbT
    have hiU := insideEnd_mem hb
    have hoU := outsideEnd_notMem hb
    have hoT := outsideEnd_notMem hbT
    have hsame : insideEnd U b = insideEnd T b ∧ outsideEnd U b = outsideEnd T b := by
      have h1 := mem_boundaryBonds.mp hbT
      unfold insideEnd at hiU ⊢
      unfold outsideEnd
      by_cases hbU : b.1 ∈ U
      · simp only [ite_eq_left hbU, ite_eq_left (hUT hbU), and_self]
      · rw [ite_eq_right hbU] at hiU
        have : b.1 ∉ T := fun h => h1 (iff_of_true h (hUT hiU))
        simp only [ite_eq_right hbU, ite_eq_right this, and_self]
    rw [hsame.1, hsame.2]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (tanh_nonneg_of_nonneg hβ)) (twoPoint_nonneg hβ _ _ _)
    exact twoPoint_mono_region hUT hβ _ _
  rw [← sum_filter_add_sum_filter_not (boundaryBonds U) (· ∈ boundaryBonds T),
    sum_eq_zero (s := (boundaryBonds U).filter (· ∉ boundaryBonds T)) fun b hb =>
      hzero b (mem_filter.mp hb).1 (mem_filter.mp hb).2, add_zero]
  refine (sum_le_sum fun b hb => hle b (mem_filter.mp hb).1 (mem_filter.mp hb).2).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (fun b hb => (mem_filter.mp hb).2) fun b _ _ => hnn T b

/-! ### Decay -/

/-- Every `k (R + 1)` of distance costs a factor `φ_β(S)^k`. -/
theorem twoPoint_le_phi_pow (hβ : 0 ≤ β) (h0 : (0 : Site d) ∈ S) {R : ℕ} (hR : S ⊆ box d R)
    (Λ : Finset (Site d)) (k : ℕ) (w z : Site d) (h : (k : ℝ) * (R + 1) ≤ ‖z - w‖) :
    twoPoint Λ β w z ≤ phi β S ^ k := by
  induction k generalizing w with
  | zero => simpa using twoPoint_le_one hβ Λ w z
  | succ k ih =>
    push_cast at h
    have hz : z ∉ S.map (addRightEmbedding w) := by
      rintro hz
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hz
      have hu' : ‖u‖ ≤ R := by
        rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)]
        intro i
        rw [Int.norm_eq_abs]
        exact_mod_cast mem_box.mp (hR hu) i
      rw [addRightEmbedding_apply, add_sub_cancel_right] at h
      have : (0 : ℝ) ≤ k * (R + 1) := by positivity
      linarith
    refine (twoPoint_le_sum_translate hβ h0 Λ hz).trans ?_
    rw [pow_succ']
    nth_rewrite 1 [← sum_boundaryBonds_translate S β w]
    rw [sum_mul]
    refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (ih _ ?_)
      (mul_nonneg (tanh_nonneg_of_nonneg hβ) (twoPoint_nonneg hβ _ _ _))
    have h1 := norm_outsideEnd_sub_le hR w hb
    have h2 := norm_sub_le_norm_sub_add_norm_sub z
      (outsideEnd (S.map (addRightEmbedding w)) b) w
    linarith

/-- **Exponential decay of correlations**: if `φ_β(S) < 1` then `⟨σ_x σ_y⟩ ≤ C e^{-c ‖y - x‖}`
with `c > 0`, in every finite region. The norm is the largest of the coordinates. -/
theorem twoPoint_le_exp_of_phi_lt_one (hβ : 0 ≤ β) (h0 : (0 : Site d) ∈ S) (hφ : phi β S < 1) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (Λ : Finset (Site d)) (x y : Site d),
      twoPoint Λ β x y ≤ C * exp (-c * ‖y - x‖) := by
  obtain ⟨R, hR⟩ := exists_subset_box S
  set q := max (phi β S) (1 / 2) with hq
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq1 : q < 1 := max_lt hφ (by norm_num)
  have hR0 : (0 : ℝ) < R + 1 := by positivity
  refine ⟨q⁻¹, -log q / (R + 1), div_pos (neg_pos.mpr (log_neg hq0 hq1)) hR0, fun Λ x y => ?_⟩
  set k := ⌊‖y - x‖ / (R + 1)⌋₊ with hk
  have hk1 : (k : ℝ) ≤ ‖y - x‖ / (R + 1) := Nat.floor_le (by positivity)
  have hk2 : ‖y - x‖ / (R + 1) < k + 1 := Nat.lt_floor_add_one _
  have h := (twoPoint_le_phi_pow hβ h0 hR Λ k x y ((le_div_iff₀ hR0).mp hk1)).trans
    (pow_le_pow_left₀ (phi_nonneg hβ S) (le_max_left _ (1 / 2)) k)
  refine h.trans ?_
  have hexp : q⁻¹ * exp (-(-log q / (R + 1)) * ‖y - x‖) = q ^ (‖y - x‖ / (R + 1) - 1) := by
    rw [rpow_sub hq0, rpow_one, rpow_def_of_pos hq0, inv_mul_eq_div]
    congr 2
    ring
  rw [hexp, ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_ge hq0 hq1.le (by linarith)

/-! ### The susceptibility -/

/-- **Finite susceptibility in every volume**: `∑_z ⟨σ_w σ_z⟩_Λ ≤ |S| / (1 - φ_β(S))`. -/
theorem sum_twoPoint_le_of_phi_lt_one (hβ : 0 ≤ β) (h0 : (0 : Site d) ∈ S) (hφ : phi β S < 1)
    (Λ : Finset (Site d)) (w : Site d) :
    ∑ z ∈ Λ, twoPoint Λ β w z ≤ S.card / (1 - phi β S) := by
  have h1φ : 0 < 1 - phi β S := by linarith
  -- The largest susceptibility in `Λ`.
  obtain ⟨M, hM0, hM, hmax⟩ : ∃ M : ℝ, 0 ≤ M ∧ (∀ u, ∑ z ∈ Λ, twoPoint Λ β u z ≤ M)
      ∧ (M ≤ 0 ∨ ∃ u, M = ∑ z ∈ Λ, twoPoint Λ β u z) := by
    have hnn : ∀ u, 0 ≤ ∑ z ∈ Λ, twoPoint Λ β u z := fun u =>
      sum_nonneg fun z _ => twoPoint_nonneg hβ _ _ _
    have hout : ∀ u ∉ Λ, ∑ z ∈ Λ, twoPoint Λ β u z = 0 := fun u hu =>
      sum_eq_zero fun z _ => twoPoint_of_notMem_left hu _ _
    rcases Λ.eq_empty_or_nonempty with h | h
    · exact ⟨0, le_rfl, fun u => by simp [h], .inl le_rfl⟩
    obtain ⟨u, -, hu⟩ := exists_max_image Λ (fun u => ∑ z ∈ Λ, twoPoint Λ β u z) h
    refine ⟨_, hnn u, fun v => ?_, .inr ⟨u, rfl⟩⟩
    by_cases hv : v ∈ Λ
    · exact hu v hv
    · rw [hout v hv]; exact hnn u
  have hstep : ∀ u, ∑ z ∈ Λ, twoPoint Λ β u z ≤ S.card + phi β S * M := by
    intro u
    set T := S.map (addRightEmbedding u) with hT
    rw [← sum_filter_add_sum_filter_not Λ (· ∈ T)]
    refine add_le_add ?_ ?_
    · refine (sum_le_card_nsmul _ _ 1 fun z _ => twoPoint_le_one hβ _ _ _).trans ?_
      rw [nsmul_eq_mul, mul_one, Nat.cast_le]
      exact (card_le_card fun z hz => (mem_filter.mp hz).2).trans (card_map _).le
    refine (sum_le_sum fun z hz =>
      twoPoint_le_sum_translate hβ h0 Λ (mem_filter.mp hz).2).trans ?_
    rw [sum_comm, ← sum_boundaryBonds_translate S β u, sum_mul]
    refine sum_le_sum fun b _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun z _ _ => twoPoint_nonneg hβ _ _ _).trans (hM _))
      (mul_nonneg (tanh_nonneg_of_nonneg hβ) (twoPoint_nonneg hβ _ _ _))
  refine (hM w).trans ?_
  rw [le_div_iff₀ h1φ]
  rcases hmax with h | ⟨u, hu⟩
  · rw [le_antisymm h hM0, zero_mul]; positivity
  have := hstep u
  rw [← hu] at this
  linarith

/-- The two-point function `⟨σ_0 σ_x⟩` of the infinite lattice with free boundary conditions: the
limit, and supremum, over the boxes. -/
noncomputable def infiniteTwoPoint (β : ℝ) (x : Site d) : ℝ := ⨆ L, twoPoint (box d L) β 0 x

private theorem bddAbove_twoPoint (hβ : 0 ≤ β) (x : Site d) :
    BddAbove (Set.range fun L => twoPoint (box d L) β 0 x) :=
  ⟨1, Set.forall_mem_range.mpr fun _ => twoPoint_le_one hβ _ _ _⟩

/-- The two-point functions of growing boxes converge to that of the infinite lattice. -/
theorem tendsto_infiniteTwoPoint (hβ : 0 ≤ β) (x : Site d) :
    Tendsto (fun L => twoPoint (box d L) β 0 x) atTop (𝓝 (infiniteTwoPoint β x)) :=
  tendsto_atTop_ciSup (fun _ _ h => twoPoint_mono_region (box_mono h) hβ _ _)
    (bddAbove_twoPoint hβ x)

theorem twoPoint_le_infiniteTwoPoint (hβ : 0 ≤ β) (Λ : Finset (Site d)) (x : Site d) :
    twoPoint Λ β 0 x ≤ infiniteTwoPoint β x := by
  obtain ⟨L, hL⟩ := exists_subset_box Λ
  exact (twoPoint_mono_region hL hβ _ _).trans (le_ciSup (bddAbove_twoPoint hβ x) L)

theorem infiniteTwoPoint_nonneg (hβ : 0 ≤ β) (x : Site d) : 0 ≤ infiniteTwoPoint β x :=
  (twoPoint_nonneg hβ ∅ 0 x).trans (twoPoint_le_infiniteTwoPoint hβ _ _)

private theorem sum_infiniteTwoPoint_le (hβ : 0 ≤ β) (h0 : (0 : Site d) ∈ S) (hφ : phi β S < 1)
    (F : Finset (Site d)) : ∑ x ∈ F, infiniteTwoPoint β x ≤ S.card / (1 - phi β S) := by
  refine le_of_tendsto (tendsto_finsetSum F fun x _ => tendsto_infiniteTwoPoint hβ x) ?_
  obtain ⟨L₀, hL₀⟩ := exists_subset_box F
  filter_upwards [eventually_ge_atTop L₀] with L hL
  refine (sum_le_sum_of_subset_of_nonneg (hL₀.trans (box_mono hL))
    fun _ _ _ => twoPoint_nonneg hβ _ _ _).trans ?_
  exact sum_twoPoint_le_of_phi_lt_one hβ h0 hφ _ 0

/-- **Finite susceptibility** of the infinite lattice if `φ_β(S) < 1`. -/
theorem summable_infiniteTwoPoint (hβ : 0 ≤ β) (h0 : (0 : Site d) ∈ S) (hφ : phi β S < 1) :
    Summable (infiniteTwoPoint (d := d) β) :=
  summable_of_sum_le (fun x => infiniteTwoPoint_nonneg hβ x) (sum_infiniteTwoPoint_le hβ h0 hφ)

theorem tsum_infiniteTwoPoint_le (hβ : 0 ≤ β) (h0 : (0 : Site d) ∈ S) (hφ : phi β S < 1) :
    ∑' x : Site d, infiniteTwoPoint β x ≤ S.card / (1 - phi β S) :=
  (summable_infiniteTwoPoint hβ h0 hφ).tsum_le_of_sum_le (sum_infiniteTwoPoint_le hβ h0 hφ)

/-! ### Plus boundary conditions -/

/-- **One step** with plus boundary conditions: a site outside `Λ` has mean spin one. -/
theorem magnetizationAt_le_phi_mul (hβ : 0 ≤ β) (h0 : (0 : Site d) ∈ S) {w : Site d}
    (hw : S.map (addRightEmbedding w) ⊆ Λ) {M : ℝ} (hM : ∀ b ∈
      boundaryBonds (S.map (addRightEmbedding w)),
      magnetizationAt Λ 1 (fun _ => β) (outsideEnd (S.map (addRightEmbedding w)) b) ≤ M) :
    magnetizationAt Λ 1 (fun _ => β) w ≤ phi β S * M := by
  set T := S.map (addRightEmbedding w) with hT
  have hwT : w ∈ T := mem_map.mpr ⟨0, h0, zero_add w⟩
  have hmag : ∀ x, latticeCorr Λ (fun _ => β.toNNReal) 0 (latticeVertex Λ x) none
      = magnetizationAt Λ 1 (fun _ => β) x := fun x => by
    rw [latticeCorr_ghost_eq, Real.coe_toNNReal β hβ]
  have h := simon_lieb_lattice hw hβ (fun _ => β.toNNReal) (fun _ _ _ => rfl) hwT none
    fun x hx => by rw [latticeVertex_of_mem (hw hx)]; exact (Option.some_ne_none _).symm
  simp only [hmag, Real.coe_toNNReal β hβ] at h
  refine h.trans ?_
  rw [← sum_boundaryBonds_translate S β w, sum_mul]
  exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hM b hb)
    (mul_nonneg (tanh_nonneg_of_nonneg hβ) (twoPoint_nonneg hβ _ _ _))

/-- With plus boundary conditions the magnetization at `w` is at most `φ_β(S)^k` if the box of size
`L` contains the sites within distance `k (R + 1) - 1` of `w`. -/
theorem magnetizationAt_box_le_phi_pow (hβ : 0 ≤ β) (h0 : (0 : Site d) ∈ S) {R : ℕ}
    (hR : S ⊆ box d R) (L k : ℕ) (w : Site d) (h : ∀ i, |w i| + k * (R + 1) ≤ L + 1) :
    magnetizationAt (box d L) 1 (fun _ => β) w ≤ phi β S ^ k := by
  induction k generalizing w with
  | zero => simpa using magnetizationAt_le_one le_rfl w
  | succ k ih =>
    have hsub : S.map (addRightEmbedding w) ⊆ box d L := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hz
      refine mem_box.mpr fun i => ?_
      have h1 := mem_box.mp (hR hu) i
      have h2 := h i
      have h3 := abs_add_le (u i) (w i)
      rw [addRightEmbedding_apply, Pi.add_apply]
      have : ((k + 1 : ℕ) : ℤ) * (R + 1) = k * (R + 1) + R + 1 := by push_cast; ring
      have : (0 : ℤ) ≤ k * (R + 1) := by positivity
      lia
    rw [pow_succ']
    refine magnetizationAt_le_phi_mul hβ h0 hsub fun b hb => ih _ fun i => ?_
    have h1 := (norm_le_pi_norm _ i).trans (norm_outsideEnd_sub_le hR w hb)
    rw [Int.norm_eq_abs, Pi.sub_apply] at h1
    have h1' : |outsideEnd (S.map (addRightEmbedding w)) b i - w i| ≤ (R : ℤ) + 1 := by
      exact_mod_cast h1
    have h2 := h i
    have h3 := abs_sub_abs_le_abs_sub (outsideEnd (S.map (addRightEmbedding w)) b i) (w i)
    have : ((k + 1 : ℕ) : ℤ) * (R + 1) = k * (R + 1) + R + 1 := by push_cast; ring
    lia

/-- **No spontaneous magnetization if `φ_β(S) < 1`.** -/
theorem spontaneousMagnetization_eq_zero_of_phi_lt_one (hβ : 0 ≤ β) (h0 : (0 : Site d) ∈ S)
    (hφ : phi β S < 1) : spontaneousMagnetization d β = 0 := by
  obtain ⟨R, hR⟩ := exists_subset_box S
  have hlim : Tendsto (fun k => phi β S ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (phi_nonneg hβ S) hφ
  refine le_antisymm (ge_of_tendsto' hlim fun k => ?_) (spontaneousMagnetization_nonneg hβ)
  refine (spontaneousMagnetization_le hβ (box d (k * (R + 1)))).trans
    (magnetizationAt_box_le_phi_pow hβ h0 hR _ k 0 fun i => ?_)
  push_cast
  simp

end PhysicsMath.StatisticalMechanics.IsingModel
