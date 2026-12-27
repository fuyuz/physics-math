module

public import PhysicsMath.StatisticalMechanics.IsingModel.Sharpness.Decay
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The lower bound for the magnetization

If `φ_{β₀}(S) ≥ 1` for every finite set `S ∋ 0`, then for every `β ≥ β₀` the mean spin at the
origin with plus boundary conditions, in every finite region, is at least
`(β² - β₀²) / (β² + β₀²)`. The proof is the differential inequality of Duminil-Copin and Tassion,
`d⟨σ_0⟩/dβ ≥ (1 - ⟨σ_0⟩²) / β`, which follows from the switching lemma.

Duminil-Copin and Tassion obtain the stronger bound `√(1 - β₀²/β²)` with free boundary
conditions, a magnetic field and the inequality of Griffiths, Hurst and Sherman. With plus boundary
conditions, used here, the mean spin near the boundary is larger than at the origin, and only the
linear bound above follows. It has the critical exponent one instead of the mean field value one
half.

## Physical assumptions
- The nearest-neighbour ferromagnetic Ising model with plus boundary conditions.

## Main results
- `one_sub_sq_le_mul_deriv`: the differential inequality
- `le_magnetization_of_one_le_phi`: the lower bound in every finite region

## References
- H. Duminil-Copin, V. Tassion, Commun. Math. Phys. **343**, 725 (2016), arXiv:1502.03050
- M. Aizenman, D. J. Barsky, R. Fernández, J. Stat. Phys. **47**, 343 (1987)
-/

@[expose] public section

open Real Finset PhysicsMath.Mathematics
open scoped NNReal symmDiff

namespace PhysicsMath.StatisticalMechanics.IsingModel

variable {d : ℕ} {Λ : Finset (Site d)} {β : ℝ}

/-- `tanh x ≤ x` for `x ≥ 0`. -/
theorem tanh_le_self {x : ℝ} (hx : 0 ≤ x) : tanh x ≤ x := by
  have hmono : MonotoneOn (fun x => x * cosh x - sinh x) (Set.Ici 0) := by
    have hd : ∀ x : ℝ, HasDerivAt (fun x => x * cosh x - sinh x) (x * sinh x) x := fun x => by
      refine (((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)).congr_deriv ?_
      simp
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
      fun x hx => ?_
    rw [interior_Ici] at hx
    exact mul_nonneg hx.le (sinh_nonneg_iff.mpr hx.le)
  have h := hmono Set.self_mem_Ici hx hx
  simp only [zero_mul, sinh_zero, sub_self] at h
  rw [tanh_eq_sinh_div_cosh, div_le_iff₀ (cosh_pos _)]
  linarith

/-- `φ_β(S)` increases with `β`. -/
theorem phi_mono {β' : ℝ} (hβ : 0 ≤ β) (h : β ≤ β') (S : Finset (Site d)) :
    phi β S ≤ phi β' S := by
  refine sum_le_sum fun b _ => mul_le_mul ?_ (twoPoint_mono_beta hβ h _ _ _)
    (twoPoint_nonneg hβ _ _ _) (tanh_nonneg_of_nonneg (hβ.trans h))
  have hmono : ∀ x y : ℝ, x ≤ y → tanh x ≤ tanh y := fun x y hxy => by
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh,
      div_le_div_iff₀ (cosh_pos _) (cosh_pos _)]
    have h := sinh_nonneg_iff.mpr (sub_nonneg.mpr hxy)
    rw [sinh_sub] at h
    linarith
  exact hmono _ _ h

/-- The mean spin at the origin, as a correlation of the graph of `Λ`. -/
private theorem magnetization_eq_latticeCorr (hβ : 0 ≤ β) :
    magnetization Λ 1 β = latticeCorr Λ (fun _ => β.toNNReal) 0 (latticeVertex Λ 0) none := by
  rw [latticeCorr_ghost_eq, magnetization, Real.coe_toNNReal β hβ]

/-- The differential inequality for the finite graph: the sum over the clusters of the ghost is at
least `(1 - ⟨σ_0⟩²) / β` if `φ_β(S) ≥ 1` for all `S`. -/
theorem exists_hasDerivAt_magnetization (h0 : (0 : Site d) ∈ Λ) (hβ : 0 < β)
    (hφ : ∀ S : Finset (Site d), (0 : Site d) ∈ S → 1 ≤ phi β S) :
    ∃ M' : ℝ, HasDerivAt (fun t => magnetization Λ 1 t) M' β
      ∧ 1 - magnetization Λ 1 β ^ 2 ≤ β * M' := by
  set ends := latticeEnds Λ with hends
  set F : Finset (LatticeEdge Λ) := univ.image Sum.inl with hF
  set J₀ := latticeCoupling Λ (fun _ => 0) 0 with hJ₀
  set o := latticeVertex Λ 0 with ho
  have hcoup : ∀ t : ℝ, couplingAt F J₀ t = latticeCoupling Λ (fun _ => t.toNNReal) 0 := by
    intro t
    funext e
    cases e <;> simp [couplingAt, hF, hJ₀, latticeCoupling]
  set J := latticeCoupling Λ (fun _ => β.toNNReal) 0 with hJ
  have hM : ∀ t, 0 ≤ t → magnetization Λ 1 t
      = currentCorr ends (couplingAt F J₀ t) ({o} ∆ {none}) := fun t ht => by
    rw [magnetization_eq_latticeCorr ht, hcoup]
    rfl
  have hder := hasDerivAt_currentCorr (ends := ends) F J₀ ({o} ∆ {none}) hβ
  rw [hcoup, ← hJ] at hder
  refine ⟨_, hder.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [eventually_gt_nhds hβ] with t ht
    exact hM t ht.le
  have hineq := sum_clusterProb_le_deriv (ends := ends) (J := J) none o F (c := 1) zero_le_one
    fun _ _ _ _ => currentCorr_le_one _ _ _
  rw [one_mul] at hineq
  have htanh : 0 < tanh β := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr hβ) (cosh_pos _)
  have htanhle : tanh β ≤ β := tanh_le_self hβ.le
  -- Each cluster of the ghost that avoids the origin leaves a set `S` around it.
  have hcluster : ∀ C ∈ separating (none : Option Λ) o,
      1 / β ≤ ∑ e ∈ F with Crosses ends C e,
        currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {innerEnd ends Cᶜ e}) := by
    intro C hC
    obtain ⟨hg, hoC⟩ := mem_separating.mp hC
    set S : Finset (Site d) := Λ.filter fun x => latticeVertex Λ x ∉ C with hS
    have hSΛ : S ⊆ Λ := filter_subset _ _
    have h0S : (0 : Site d) ∈ S := mem_filter.mpr ⟨h0, hoC⟩
    have hmem : ∀ x, latticeVertex Λ x ∈ Cᶜ ↔ x ∈ S := fun x => by
      by_cases hx : x ∈ Λ
      · simp [hS, hx]
      · simp [hS, hx, latticeVertex_of_notMem hx, hg]
    have hcross : ∀ b : bonds Λ, Crosses ends C (.inl b) ↔ b.1 ∈ boundaryBonds S := fun b => by
      rw [mem_boundaryBonds, ← hmem, ← hmem]
      simp only [Crosses, hends, latticeEnds, Sum.elim_inl, mem_compl]
      tauto
    have hin : innerCoupling ends Cᶜ J = latticeCoupling Λ (insideCoupling S β) 0 := by
      funext e
      cases e with
      | inl b =>
        have hiff : (.inl b : LatticeEdge Λ) ∈ innerEdges ends Cᶜ
            ↔ b.1.1 ∈ S ∧ b.1.head ∈ S := by
          rw [innerEdges, mem_filter]
          simp only [hends, latticeEnds, Sum.elim_inl, mem_univ, true_and, hmem]
        unfold innerCoupling restrictCoupling
        simp only [hiff, hJ, latticeCoupling, Sum.elim_inl, insideCoupling]
      | inr x =>
        unfold innerCoupling restrictCoupling
        simp [hJ, latticeCoupling]
    have hterm : ∀ b : bonds Λ,
        (if Crosses ends C (.inl b) then
          currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {innerEnd ends Cᶜ (.inl b)}) else 0)
        = if b.1 ∈ boundaryBonds S then twoPoint S β 0 (insideEnd S b.1) else 0 := by
      intro b
      by_cases hb : b.1 ∈ boundaryBonds S
      swap
      · rw [ite_eq_right (mt (hcross b).mp hb), ite_eq_right hb]
      have he : innerEnd ends Cᶜ (.inl b) = latticeVertex Λ (insideEnd S b.1) := by
        simp only [innerEnd, hends, latticeEnds, Sum.elim_inl, hmem, insideEnd]
        split <;> rfl
      rw [ite_eq_left ((hcross b).mpr hb), ite_eq_left hb, he, hin,
        ← latticeCorr_inner hSΛ hβ.le h0S (insideEnd_mem hb)]
      rfl
    have hsum : ∑ e ∈ F with Crosses ends C e,
          currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {innerEnd ends Cᶜ e})
        = ∑ b ∈ boundaryBonds S, twoPoint S β 0 (insideEnd S b) := by
      have hsub : boundaryBonds S ⊆ bonds Λ := (filter_subset _ _).trans (bonds_mono hSΛ)
      rw [sum_filter, hF, sum_image fun a _ b _ h => Sum.inl_injective h,
        sum_congr rfl fun b _ => hterm b,
        sum_coe_sort (bonds Λ) fun b => if b ∈ boundaryBonds S then
          twoPoint S β 0 (insideEnd S b) else 0,
        sum_ite_mem, inter_eq_right.mpr hsub]
    rw [hsum]
    have h := hφ S h0S
    rw [phi, ← mul_sum] at h
    have hnn : 0 ≤ ∑ b ∈ boundaryBonds S, twoPoint S β 0 (insideEnd S b) :=
      sum_nonneg fun _ _ => twoPoint_nonneg hβ.le _ _ _
    rw [div_le_iff₀ hβ]
    exact h.trans ((mul_le_mul_of_nonneg_right htanhle hnn).trans_eq (mul_comm _ _))
  have h := (sum_le_sum fun C hC => mul_le_mul_of_nonneg_right (hcluster C hC)
    (clusterProb_nonneg (ends := ends) (J := J) none C)).trans hineq
  rw [← mul_sum, sum_clusterProb, one_div, inv_mul_le_iff₀ hβ] at h
  rwa [hM β hβ.le, hcoup, ← hJ]

/-- **The mean field lower bound**: if `φ_{β₀}(S) ≥ 1` for every finite `S ∋ 0`, then
`⟨σ_0⟩⁺_{Λ,β} ≥ (β² - β₀²) / (β² + β₀²)` for every `β ≥ β₀` and every finite `Λ ∋ 0`. -/
theorem le_magnetization_of_one_le_phi {β₀ : ℝ} (h0 : (0 : Site d) ∈ Λ) (hβ₀ : 0 < β₀)
    (hβ : β₀ ≤ β) (hφ : ∀ S : Finset (Site d), (0 : Site d) ∈ S → 1 ≤ phi β₀ S) :
    (β ^ 2 - β₀ ^ 2) / (β ^ 2 + β₀ ^ 2) ≤ magnetization Λ 1 β := by
  set M := fun t => magnetization Λ 1 t with hM
  set g := fun t => t ^ 2 * (1 - M t) / (1 + M t) with hg
  have hpos : ∀ t ∈ Set.Icc β₀ β, ∃ D : ℝ, HasDerivAt g D t ∧ D ≤ 0 := by
    intro t ht
    have ht0 : 0 < t := hβ₀.trans_le ht.1
    obtain ⟨M', hder, hle⟩ := exists_hasDerivAt_magnetization h0 ht0 fun S hS =>
      (hφ S hS).trans (phi_mono hβ₀.le ht.1 S)
    have hMt : 0 ≤ M t := magnetization_nonneg _ ht0.le
    have hne : 1 + M t ≠ 0 := by positivity
    have h := ((hasDerivAt_pow 2 t).mul (hder.const_sub 1)).div (hder.const_add 1) hne
    refine ⟨_, h, div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)⟩
    simp only [Pi.mul_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hle ⊢
    nlinarith [mul_le_mul_of_nonneg_left hle ht0.le]
  have hanti : AntitoneOn g (Set.Icc β₀ β) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := fun t => deriv g t) (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
    · obtain ⟨D, hD, -⟩ := hpos t ht
      exact hD.continuousAt.continuousWithinAt
    · obtain ⟨D, hD, -⟩ := hpos t (interior_subset ht)
      exact (hD.deriv ▸ hD).hasDerivWithinAt
    · obtain ⟨D, hD, hD0⟩ := hpos t (interior_subset ht)
      rwa [hD.deriv]
  have h := hanti (Set.left_mem_Icc.mpr hβ) (Set.right_mem_Icc.mpr hβ) hβ
  have hM0 : 0 ≤ M β₀ := magnetization_nonneg _ hβ₀.le
  have hMβ : 0 ≤ M β := magnetization_nonneg _ (hβ₀.le.trans hβ)
  have h0' : g β₀ ≤ β₀ ^ 2 := by
    rw [hg]
    dsimp only
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h1 := h.trans h0'
  rw [hg] at h1
  dsimp only at h1
  rw [div_le_iff₀ (by positivity)] at h1
  have hβpos : 0 < β := hβ₀.trans_le hβ
  change _ ≤ M β
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end PhysicsMath.StatisticalMechanics.IsingModel
