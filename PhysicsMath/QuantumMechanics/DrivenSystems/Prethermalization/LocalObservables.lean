module

public import PhysicsMath.QuantumMechanics.DrivenSystems.Prethermalization.Clusters
public import PhysicsMath.QuantumMechanics.DrivenSystems.Prethermalization.Heating
public import PhysicsMath.QuantumMechanics.ManyBody.LocalApproximation

/-!
# Local observables follow the effective Hamiltonian

Let the terms of `D` and `V` be clusters (`Clusters.lean`) and `O` an operator of the sites `X`.
At the times `t = m T` the true evolution of `O` is close to its evolution with the effective
Hamiltonian `D*`:

  `‖U† O U - e^{iD*t} O e^{-iD*t}‖ ≤ 2 ‖O‖ v t (|B(X, R)| + K |X| e^{2st - μR/2})`,

with `v = 2^(-N) 128 T J² / κ₀`, `μ = κ₀ / (4a)`, `s = 3J / κ₀`, every `R ≥ 0`, the number
`|B(X, R)|` of sites within the distance `R` of `X`, and a bound `K` of `∑_y e^{-μ d(x, y) / 2}`.
Inside the radius `R` the terms of the remaining drive are bounded by their norm, outside by the
bound of Lieb and Robinson for `D*`. Units with `ħ = 1`.

If `|B(x, r)| ≤ C (1 + r)^d`, then with `R = 4st/μ` the difference is at most `2^(-N)` times a
polynomial in `t`, **with constants that do not depend on the number of sites**.

## Physical assumptions
The Schrödinger equation with a time-dependent Hamiltonian; the potentials are inputs.

## Main results
- `IsDrive.norm_observable_sub_le`
- `IsDrive.norm_observable_sub_le_of_polynomial`

## References
- D. A. Abanin, W. De Roeck, W. W. Ho, F. Huveneers, *A Rigorous Theory of Many-Body
  Prethermalization for Periodically Driven and Closed Quantum Systems*, Commun. Math. Phys.
  354, 809 (2017)
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator
open Complex (I)

namespace PhysicsMath.QuantumMechanics.DrivenSystems

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.Mathematics LocalPotential

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [PseudoMetricSpace Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]

/-- The commutator of one term `W_Z` with `τ_u O`: a set that meets the neighbourhood of radius
`R` of `X` is bounded by the norms, one outside by the bound of Lieb and Robinson. -/
private theorem norm_commutator_term_le {Φ : Interaction Q} {μ s R u : ℝ} (hΦ : Φ.IsLocal μ s)
    (hμ : 0 ≤ μ) (W : LocalPotential Q) (hR : 0 ≤ R) (hs : 0 ≤ s) {X : Finset Λ} {O : Op Q}
    (hO : IsSupportedOn X O) (Z : Finset Λ) :
    ‖W.1 Z * ManyBody.heisenberg Φ.hamiltonian u O
        - ManyBody.heisenberg Φ.hamiltonian u O * W.1 Z‖
      ≤ 2 * ‖O‖ * ((∑ y ∈ neighbourhood X R, if y ∈ Z then ‖W.1 Z‖ else 0)
          + Real.exp (2 * s * |u|) * Real.exp (-(μ * R / 2)) * ∑ x ∈ X, ∑ y,
            if y ∈ Z then Real.exp (-(μ / 2) * dist x y) * ‖W.1 Z‖ else 0) := by
  set B := neighbourhood X R with hB
  set E : ℝ := Real.exp (2 * s * |u|) * Real.exp (-(μ * R / 2)) with hE
  set A := ManyBody.heisenberg Φ.hamiltonian u O with hA
  have hnear : 0 ≤ ∑ y ∈ B, if y ∈ Z then ‖W.1 Z‖ else 0 := sum_nonneg fun y _ => by
    split_ifs
    exacts [norm_nonneg _, le_rfl]
  have hfar : 0 ≤ ∑ x ∈ X, ∑ y,
      if y ∈ Z then Real.exp (-(μ / 2) * dist x y) * ‖W.1 Z‖ else 0 :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => by
      split_ifs
      exacts [by positivity, le_rfl]
  have hE0 : 0 ≤ E := by positivity
  by_cases hZ : Disjoint Z B
  swap
  · obtain ⟨y, hyZ, hyB⟩ := not_disjoint_iff.1 hZ
    have h2 : ‖W.1 Z‖ ≤ ∑ y ∈ B, if y ∈ Z then ‖W.1 Z‖ else 0 := by
      refine le_trans ?_ (single_le_sum (fun z _ => ?_) hyB)
      · rw [ite_eq_left hyZ]
      · split_ifs
        exacts [norm_nonneg _, le_rfl]
    refine (norm_commutator_le _ _).trans ?_
    rw [hA, norm_heisenberg]
    refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
      (le_add_of_le_of_nonneg h2 (mul_nonneg hE0 hfar)) (by positivity))
  have hdist : ∀ x ∈ X, ∀ y ∈ Z, R ≤ dist x y := by
    intro x hx y hy
    by_contra hc
    refine disjoint_left.1 hZ hy ?_
    exact mem_filter.2 ⟨mem_univ _, x, hx, (not_le.1 hc).le⟩
  have hXZ : Disjoint X Z := by
    refine disjoint_left.2 fun x hx hxZ => disjoint_left.1 hZ hxZ ?_
    exact mem_filter.2 ⟨mem_univ _, x, hx, by rwa [dist_self]⟩
  have h3 : decaySum μ X Z * ‖W.1 Z‖
      ≤ Real.exp (-(μ * R / 2)) * ∑ x ∈ X, ∑ y,
          if y ∈ Z then Real.exp (-(μ / 2) * dist x y) * ‖W.1 Z‖ else 0 := by
    rw [decaySum, sum_mul, mul_sum]
    refine sum_le_sum fun x hx => ?_
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · simp [W.apply_empty]
    obtain ⟨y, hy, hxy⟩ := Z.finite_toSet.isCompact.exists_infDist_eq_dist
      (coe_nonempty.2 hne) x
    have h4 : Real.exp (-μ * Metric.infDist x (Z : Set Λ))
        ≤ Real.exp (-(μ * R / 2)) * Real.exp (-(μ / 2) * dist x y) := by
      rw [← Real.exp_add, Real.exp_le_exp, hxy]
      nlinarith [mul_le_mul_of_nonneg_left (hdist x hx y hy) hμ]
    refine (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine le_trans ?_ (single_le_sum (fun z _ => ?_) (mem_univ y))
    · rw [ite_eq_left (mem_coe.1 hy)]
    · split_ifs
      exacts [by positivity, le_rfl]
  have h5 := norm_commutator_heisenberg_le_sum Φ hΦ hμ hO (W.supported Z) u
  rw [ite_eq_left hXZ, zero_add, ← hA] at h5
  have e : ‖W.1 Z * A - A * W.1 Z‖ = ‖A * W.1 Z - W.1 Z * A‖ := norm_sub_rev _ _
  rw [e]
  refine h5.trans ?_
  have h6 : decaySum μ X Z * ‖W.1 Z‖ * (Real.exp (2 * s * |u|) - 1)
      ≤ E * ∑ x ∈ X, ∑ y,
          if y ∈ Z then Real.exp (-(μ / 2) * dist x y) * ‖W.1 Z‖ else 0 := by
    refine (mul_le_mul h3 (sub_le_self _ zero_le_one)
      (sub_nonneg.2 (Real.one_le_exp (by positivity)))
      (mul_nonneg (Real.exp_pos _).le hfar)).trans_eq ?_
    rw [hE]
    ring
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_of_le hnear h6) (by positivity))

/-- The commutators of the terms of a potential with `τ_u O`: inside the radius `R` bounded by the
norms, outside by the bound of Lieb and Robinson. -/
private theorem sum_norm_commutator_le {Φ : Interaction Q} {μ s v R K u : ℝ}
    (hΦ : Φ.IsLocal μ s) (hμ : 0 ≤ μ) {W : LocalPotential Q} (hW : W.HasStrength 0 v)
    (hv : 0 ≤ v) (hR : 0 ≤ R) (hs : 0 ≤ s) (hK : ∀ x : Λ, ∑ y, Real.exp (-(μ / 2) * dist x y) ≤ K)
    {X : Finset Λ} {O : Op Q} (hO : IsSupportedOn X O) :
    ∑ Z, ‖W.1 Z * ManyBody.heisenberg Φ.hamiltonian u O
        - ManyBody.heisenberg Φ.hamiltonian u O * W.1 Z‖
      ≤ 2 * ‖O‖ * v * ((neighbourhood X R).card
          + K * X.card * (Real.exp (2 * s * |u|) * Real.exp (-(μ * R / 2)))) := by
  set B := neighbourhood X R with hB
  set E : ℝ := Real.exp (2 * s * |u|) * Real.exp (-(μ * R / 2)) with hE
  set A := ManyBody.heisenberg Φ.hamiltonian u O with hA
  have hterm : ∀ y, ∑ Z with y ∈ Z, ‖W.1 Z‖ ≤ v := fun y => by
    simpa using hW y
  have h1 := norm_commutator_term_le (u := u) hΦ hμ W hR hs hO
  rw [← hB, ← hE, ← hA] at h1
  refine (sum_le_sum fun Z _ => h1 Z).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum]
  have h2 : ∑ Z : Finset Λ, ∑ y ∈ B, (if y ∈ Z then ‖W.1 Z‖ else 0) ≤ B.card * v := by
    rw [sum_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun y _ => ?_
    rw [← sum_filter]
    exact hterm y
  have h3 : ∑ Z : Finset Λ, ∑ x ∈ X, ∑ y,
      (if y ∈ Z then Real.exp (-(μ / 2) * dist x y) * ‖W.1 Z‖ else 0) ≤ X.card * (K * v) := by
    rw [sum_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x _ => ?_
    rw [sum_comm]
    have h4 : ∀ y, ∑ Z : Finset Λ,
        (if y ∈ Z then Real.exp (-(μ / 2) * dist x y) * ‖W.1 Z‖ else 0)
          ≤ Real.exp (-(μ / 2) * dist x y) * v := fun y => by
      rw [← sum_filter, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (hterm y) (Real.exp_pos _).le
    refine (sum_le_sum fun y _ => h4 y).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hK x) hv
  refine (mul_le_mul_of_nonneg_left (add_le_add h2
    (mul_le_mul_of_nonneg_left h3 (show 0 ≤ E by positivity))) (by positivity)).trans_eq ?_
  ring

namespace IsDrive

variable {T : ℝ} {D : LocalPotential Q} {V : ℝ → LocalPotential Q} (h : IsDrive T D V)
  {J κ₀ a : ℝ} {N : ℕ}

include h

/-- The effective static part of a clustered drive is a local interaction, with the decay rate
`κ₀ / (4a)` and the strength `3J / κ₀`. -/
private theorem isLocal_effective (hT : 0 < T) (hJ : 0 ≤ J) (hκ : 0 < κ₀) (hN : 1 ≤ N)
    (hfast : 256 * N * T * J ≤ κ₀) (hD : D.HasStrength κ₀ J)
    (hV : ∀ t, (V t).HasStrength κ₀ J) (ha : 0 < a)
    (hc : (rotationStage false T D V (N + 1)).1.IsClustered a)
    (hH : (rotationStage false T D V (N + 1)).1.IsHermitian) :
    ((rotationStage false T D V (N + 1)).1.toInteraction hH).IsLocal (κ₀ / (4 * a))
      (3 * J / κ₀) := by
  have h3 := isLocal_toInteraction hH hc ha (half_pos hκ)
    (h.hasStrength_effective false hT hJ hκ hN hfast hD hV)
  have e : κ₀ / 2 / (2 * a) = κ₀ / (4 * a) := by ring
  rw [e] at h3
  have hu : 128 * T * J ^ 2 / κ₀ ≤ J / 2 := effective_change_le_half hT.le hJ hκ hN hfast
  have he : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  refine fun x => (h3 x).trans ?_
  have h4 : 2 / (Real.exp 1 * (κ₀ / 2)) ≤ 2 / κ₀ :=
    div_le_div_of_nonneg_left zero_le_two hκ (by nlinarith)
  calc 2 / (Real.exp 1 * (κ₀ / 2)) * (J + 128 * T * J ^ 2 / κ₀)
      ≤ 2 / κ₀ * (J + J / 2) := mul_le_mul h4 (add_le_add le_rfl hu)
        (add_nonneg hJ (by positivity)) (by positivity)
    _ = 3 * J / κ₀ := by ring

/-- **Local observables follow the effective Hamiltonian**: for clustered potentials, any
solution of `U' = -i H U`, `U 0 = 1`, the effective Hamiltonian `H* = D*`, an operator `O` of the
sites `X` and every `R ≥ 0`, at the time `t = m T`
`‖U† O U - e^{itD*} O e^{-itD*}‖ ≤ 2 ‖O‖ v t (|B(X, R)| + K |X| e^{2st} e^{-μR/2})`, where
`v = 2^(-N) 128 T J² / κ₀`, `μ = κ₀ / (4a)`, `s = 3J / κ₀` and `∑_y e^{-μ d(x,y)/2} ≤ K`. -/
theorem norm_observable_sub_le (hT : 0 < T) (hJ : 0 ≤ J) (hκ : 0 < κ₀) (hN : 1 ≤ N)
    (hfast : 256 * N * T * J ≤ κ₀) (hD : D.HasStrength κ₀ J)
    (hV : ∀ t, (V t).HasStrength κ₀ J) (ha : 0 < a) (hDc : D.IsClustered a)
    (hVc : ∀ t, (V t).IsClustered a) {U : ℝ → Op Q} (hU0 : U 0 = 1)
    (hU : ∀ t, HasDerivAt U ((-I) • (total (D + V t) * U t)) t) (Hs : selfAdjoint (Op Q))
    (hHs : (Hs : Op Q) = total (rotationStage false T D V (N + 1)).1) {K : ℝ}
    (hK : ∀ x : Λ, ∑ y, Real.exp (-(κ₀ / (4 * a) / 2) * dist x y) ≤ K) {X : Finset Λ} {O : Op Q}
    (hO : IsSupportedOn X O) {R : ℝ} (hR : 0 ≤ R) (m : ℕ) :
    ‖star (U (m * T)) * O * U (m * T) - ManyBody.heisenberg Hs (m * T) O‖
      ≤ 2 * ‖O‖ * ((1 / 2) ^ N * (128 * T * J ^ 2 / κ₀)) * (m * T)
          * ((neighbourhood X R).card + K * X.card
            * (Real.exp (2 * (3 * J / κ₀) * (m * T)) * Real.exp (-(κ₀ / (4 * a) * R / 2)))) := by
  set Dn := (rotationStage false T D V (N + 1)).1 with hDn
  set Vn := (rotationStage false T D V (N + 1)).2 with hVn
  set Y := rotationFrame false T D V (N + 1) with hY
  set v : ℝ := (1 / 2) ^ N * (128 * T * J ^ 2 / κ₀) with hv
  set μ : ℝ := κ₀ / (4 * a) with hμ
  set s : ℝ := 3 * J / κ₀ with hs
  have hstage := h.isDrive_rotationStage false hT.ne' (N + 1)
  have hframe := h.isFrame_rotationStage false hT.ne' (N + 1)
  have h2 := (h.hasStrength_rotationStage false hT hJ hκ hN hfast hD hV).2
  have hv0 : 0 ≤ v := by positivity
  have hμ0 : 0 ≤ μ := by positivity
  have hs0 : 0 ≤ s := by positivity
  -- `D*` is a local interaction
  have hDnc := (h.isClustered_rotationStage false hT.ne' hDc hVc (N + 1)).1
  set Φ := Dn.toInteraction hstage.static_hermitian with hΦdef
  have hΦ : Φ.IsLocal μ s :=
    h.isLocal_effective hT hJ hκ hN hfast hD hV ha hDnc hstage.static_hermitian
  have hHΦ : Φ.hamiltonian = Hs :=
    Subtype.ext ((hamiltonian_toInteraction hstage.static_hermitian).trans hHs.symm)
  -- the evolution in the rotating frame
  set W : ℝ → Op Q := fun t => star (Y t) * U t with hW
  have hWd : ∀ t, HasDerivAt W ((-I) • (((Hs : Op Q) + total (Vn t)) * W t)) t := by
    intro t
    refine (hframe.hasDerivAt_mul hU t).congr_deriv ?_
    rw [hHs, map_add]
  have hY0 : Y 0 = 1 := rotationFrame_zero _ _ _ _
  have hW0 : W 0 = 1 := by simp [hW, hY0, hU0]
  have hH : ∀ t, star ((Hs : Op Q) + total (Vn t)) = (Hs : Op Q) + total (Vn t) := fun t => by
    rw [star_add, selfAdjoint.star_val_eq,
      (hstage.drive_hermitian t).isSelfAdjoint_total.star_eq]
  have hWu : ∀ t, W t ∈ unitary (Op Q) :=
    mem_unitary_of_hasDerivAt (fun t => Hs.2.add
      (hstage.drive_hermitian t).isSelfAdjoint_total) hW0 hWd
  set t : ℝ := m * T with ht
  have ht0 : 0 ≤ t := mul_nonneg m.cast_nonneg hT.le
  have hUW : U t = W t := by
    have h3 := (h.periodic_rotationFrame false hT.ne' (N + 1)).nat_mul m 0
    rw [zero_add, ← hY, hY0, ← ht] at h3
    simp only [hW, h3, star_one, one_mul]
  -- the derivative of `W† τ_(t-r)(O) W`
  set F : ℝ → Op Q := fun r => star (W r) * ManyBody.heisenberg Hs (t - r) O * W r with hF
  have hFd : ∀ r, HasDerivAt F (I • (star (W r)
      * (total (Vn r) * ManyBody.heisenberg Hs (t - r) O
        - ManyBody.heisenberg Hs (t - r) O * total (Vn r)) * W r)) r := by
    intro r
    have hτ := (hasDerivAt_heisenberg Hs O (t - r)).scomp r ((hasDerivAt_id r).const_sub t)
    refine (((hWd r).star.mul hτ).mul (hWd r)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply]
    set B := ManyBody.heisenberg Hs (t - r) O
    rw [star_smul, star_mul, hH, star_neg, Complex.star_def, Complex.conj_I, neg_neg, neg_one_smul]
    simp only [sub_eq_add_neg, smul_add, smul_neg, neg_smul, mul_add, add_mul, mul_neg, neg_mul,
      smul_mul_assoc, mul_smul_comm, mul_assoc]
    abel
  set C : ℝ := 2 * ‖O‖ * v * ((neighbourhood X R).card
    + K * X.card * (Real.exp (2 * s * t) * Real.exp (-(μ * R / 2)))) with hC
  have hbound : ∀ r ∈ Set.Ico (0 : ℝ) t, ‖I • (star (W r)
      * (total (Vn r) * ManyBody.heisenberg Hs (t - r) O
        - ManyBody.heisenberg Hs (t - r) O * total (Vn r)) * W r)‖ ≤ C := by
    intro r hr
    have hu : 0 ≤ t - r := sub_nonneg.2 hr.2.le
    rw [norm_smul, Complex.norm_I, one_mul, CStarRing.norm_mul_mem_unitary _ (hWu r),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hWu r)), total_apply, sum_mul, mul_sum,
      ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have h3 := sum_norm_commutator_le (u := t - r) (K := K) hΦ hμ0
      ((h2 r).mono (κ' := 0) (by positivity) le_rfl) hv0 hR hs0 hK hO
    rw [hHΦ, abs_of_nonneg hu] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (by linarith [hr.1]) (by positivity)))
        (Real.exp_pos _).le) ?_)) (by positivity))
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, _⟩
    · simp
    exact mul_nonneg ((sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hK x)) (Nat.cast_nonneg _)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := F) (a := 0) (b := t)
    (fun r _ => (hFd r).hasDerivWithinAt) hbound t (Set.right_mem_Icc.2 ht0)
  have e1 : F t = star (U t) * O * U t := by
    simp only [hF, sub_self, heisenberg_zero, hUW]
  have e2 : F 0 = ManyBody.heisenberg Hs t O := by
    simp only [hF, sub_zero, hW0, star_one, one_mul, mul_one]
  rw [e1, e2, sub_zero] at hmv
  refine hmv.trans_eq ?_
  rw [hC]
  ring

/-- **Polynomially growing lattices**: if every ball of radius `r` has at most `C (1 + r)^d`
sites, then at the times `t = m T` the difference is at most
`2 ‖O‖ v t |X| (C (1 + 48 a J t / κ₀²)^d + K)` with `v = 2^(-N) 128 T J² / κ₀` and
`K = C ∑_n (n + 2)^d e^{-κ₀ n / (8a)}`: **exponentially small in `N` times a polynomial in the
time**, with constants that do not depend on the number of sites. -/
theorem norm_observable_sub_le_of_polynomial (hT : 0 < T) (hJ : 0 ≤ J) (hκ : 0 < κ₀) (hN : 1 ≤ N)
    (hfast : 256 * N * T * J ≤ κ₀) (hD : D.HasStrength κ₀ J)
    (hV : ∀ t, (V t).HasStrength κ₀ J) (ha : 0 < a) (hDc : D.IsClustered a)
    (hVc : ∀ t, (V t).IsClustered a) {U : ℝ → Op Q} (hU0 : U 0 = 1)
    (hU : ∀ t, HasDerivAt U ((-I) • (total (D + V t) * U t)) t) (Hs : selfAdjoint (Op Q))
    (hHs : (Hs : Op Q) = total (rotationStage false T D V (N + 1)).1) {C : ℝ} (hC : 0 ≤ C)
    {d : ℕ}
    (hball : ∀ x : Λ, ∀ r : ℝ, 0 ≤ r →
      ((univ.filter fun y => dist x y ≤ r).card : ℝ) ≤ C * (1 + r) ^ d)
    {X : Finset Λ} {O : Op Q} (hO : IsSupportedOn X O) (m : ℕ) :
    ‖star (U (m * T)) * O * U (m * T) - ManyBody.heisenberg Hs (m * T) O‖
      ≤ 2 * ‖O‖ * ((1 / 2) ^ N * (128 * T * J ^ 2 / κ₀)) * (m * T) * X.card
          * (C * (1 + 48 * a * J * (m * T) / κ₀ ^ 2) ^ d
            + C * ∑' n : ℕ, ((n : ℝ) + 2) ^ d * Real.exp (-(κ₀ / (4 * a) / 2) * n)) := by
  set t : ℝ := m * T with ht
  have ht0 : 0 ≤ t := mul_nonneg m.cast_nonneg hT.le
  set K := C * ∑' n : ℕ, ((n : ℝ) + 2) ^ d * Real.exp (-(κ₀ / (4 * a) / 2) * n) with hKdef
  have hK : ∀ x : Λ, ∑ y, Real.exp (-(κ₀ / (4 * a) / 2) * dist x y) ≤ K := fun x =>
    sum_exp_neg_dist_le d (by positivity) hC x (hball x)
  set R : ℝ := 48 * a * J * t / κ₀ ^ 2 with hR
  have hR0 : 0 ≤ R := by positivity
  refine (h.norm_observable_sub_le hT hJ hκ hN hfast hD hV ha hDc hVc hU0 hU Hs hHs hK hO hR0
    m).trans ?_
  have hexp : Real.exp (2 * (3 * J / κ₀) * t) * Real.exp (-(κ₀ / (4 * a) * R / 2)) = 1 := by
    rw [← Real.exp_add, Real.exp_eq_one_iff, hR]
    field_simp
    ring
  have hB : ((neighbourhood X R).card : ℝ) ≤ X.card * (C * (1 + R) ^ d) := by
    have h1 : neighbourhood X R ⊆ X.biUnion fun x => univ.filter fun y => dist x y ≤ R := by
      intro y hy
      obtain ⟨-, x, hx, hxy⟩ := mem_filter.1 hy
      exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨mem_univ _, hxy⟩⟩
    refine le_trans (Nat.cast_le.2 ((card_le_card h1).trans card_biUnion_le)) ?_
    rw [Nat.cast_sum, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x _ => hball x R hR0
  rw [hexp, mul_one, ← ht]
  refine (mul_le_mul_of_nonneg_left (add_le_add hB le_rfl) (by positivity)).trans_eq ?_
  ring

end IsDrive

end PhysicsMath.QuantumMechanics.DrivenSystems
