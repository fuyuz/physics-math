module

public import PhysicsMath.Mathematics.ConeEnergy
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import PhysicsMath.Mathematics.CompactParametricDeriv
public import PhysicsMath.Electromagnetism.Maxwell.ChargeConservation
public import PhysicsMath.Electromagnetism.Radiation.Poynting
public import PhysicsMath.Electromagnetism.Radiation.Retarded

/-!
# Uniqueness and the finite speed of propagation

The fields of a solution of Maxwell's equations inside the double cone
`|t - t₁| + |x - x₀| < R` are determined by the current in the cone and by the fields on the ball
`|x - x₀| < R` at the time `t₁`. Hence two solutions with the same current whose fields agree at one
time have the same fields at all times, without any condition at infinity, and the retarded
solution is the only one without a field before the source is switched on.

The finite speed of propagation is `eq_zero_of_cone_of_conservation` applied to the energy density
`u` and the Poynting vector `S`: they obey Poynting's theorem and `|S| ≤ u`.

## Physical assumptions
- The field equations `SolvesMaxwell`, which follow from stationary action.

## Main results
- `fields_eq_zero_of_cone`: the finite speed of propagation
- `fields_eq_of_cone`: the fields in the cone depend only on the current in the cone and on the
  fields on its base
- `fields_eq_of_eq_at_time`: uniqueness
- `fields_eq_retardedSolution`: the retarded solution

## References
- J. D. Jackson, *Classical Electrodynamics*, 3rd ed., §6.4, §6.7
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §62
-/

@[expose] public section

open MeasureTheory Set Filter Metric PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology ContDiff

namespace PhysicsMath.Electromagnetism.Radiation

variable {A A' : Potential} {J J' : Current}

/-- Differentiation of an integral over space with respect to time. -/
theorem hasDerivAt_integral_space {F : FourVector → ℝ} (hF : ContDiff ℝ 1 F) {K : Set Space}
    (hK : IsCompact K) {t : ℝ} (hs : ∀ s ∈ ball t 1, ∀ y ∉ K, F (Fin.cons s y) = 0) :
    HasDerivAt (fun s => ∫ y, F (Fin.cons s y)) (∫ y, partialDeriv 0 F (Fin.cons t y)) t := by
  have hG : ContDiff ℝ 1 fun p : ℝ × Space => F (Fin.cons p.1 p.2) := by
    refine hF.comp (contDiff_pi.2 fun μ => ?_)
    refine Fin.cases ?_ (fun i => ?_) μ
    · exact contDiff_fst
    · exact contDiff_pi.1 contDiff_snd i
  refine (hasDerivAt_integral_prod (μ := volume) hG hK one_pos hs).congr_deriv
    (integral_congr_ae (ae_of_all _ fun y => ?_))
  have h1 : HasDerivAt (fun q : ℝ => (Fin.cons q y : FourVector)) (Pi.single 0 1) t := by
    refine hasDerivAt_pi.2 fun μ => ?_
    refine Fin.cases ?_ (fun i => ?_) μ
    · simpa using hasDerivAt_id' t
    · simpa [Fin.succ_ne_zero] using hasDerivAt_const t (y i)
  have h2 := (hF.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h1
  have h3 := (hG.differentiable one_ne_zero (t, y)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
  exact h3.unique h2

/-- `u + n · (E × B) ≥ 0` for `|n| ≤ 1`: energy is not transported faster than light. -/
theorem energyDensity_add_flux_nonneg (A : Potential) (x : FourVector) {n : Fin 3 → ℝ}
    (hn : ∑ i, n i ^ 2 ≤ 1) : 0 ≤ energyDensity A x + ∑ i, n i * poyntingVector A x i := by
  simp only [energyDensity, poyntingVector, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hn ⊢
  set E := electricField A x
  set B := magneticField A x
  have hB : 0 ≤ (B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2) * (1 - (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith [sq_nonneg (E 0 + (B 1 * n 2 - B 2 * n 1)), sq_nonneg (E 1 + (B 2 * n 0 - B 0 * n 2)),
    sq_nonneg (E 2 + (B 0 * n 1 - B 1 * n 0)), sq_nonneg (B 0 * n 0 + B 1 * n 1 + B 2 * n 2), hB]

theorem energyDensity_nonneg (A : Potential) (x : FourVector) : 0 ≤ energyDensity A x :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) zero_le_two

theorem fields_eq_zero_of_energyDensity_eq_zero {x : FourVector} (h : energyDensity A x = 0) :
    electricField A x = 0 ∧ magneticField A x = 0 := by
  have h1 : ∑ i, electricField A x i ^ 2 + ∑ i, magneticField A x i ^ 2 = 0 := by
    rw [energyDensity] at h
    linarith
  obtain ⟨hE, hB⟩ := (add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun i _ => sq_nonneg (electricField A x i))
    (Finset.sum_nonneg fun i _ => sq_nonneg (magneticField A x i))).1 h1
  constructor
  · funext i
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 hE i (Finset.mem_univ i))
  · funext i
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 hB i (Finset.mem_univ i))

/-- **Finite speed of propagation.** If there is no current in the double cone
`|t - t₁| + |x - x₀| < R` and no field on its base at the time `t₁`, then there is no field in the
cone. -/
theorem fields_eq_zero_of_cone (h : SolvesMaxwell J A) {t₁ R : ℝ} {x₀ : Space}
    (hJ : ∀ z : FourVector, |z 0 - t₁| + radius (spatial z - x₀) < R → currentDensity J z = 0)
    (h0 : ∀ y, radius (y - x₀) < R →
      electricField A (Fin.cons t₁ y) = 0 ∧ magneticField A (Fin.cons t₁ y) = 0)
    {x : FourVector} (hx : |x 0 - t₁| + radius (spatial x - x₀) < R) :
    electricField A x = 0 ∧ magneticField A x = 0 := by
  -- the direction of time `s` and the elapsed time `τ`
  obtain ⟨s, hs2, τ, hτ0, hsτ⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ ∃ τ, 0 ≤ τ ∧ x 0 = t₁ + s * τ := by
    rcases le_total t₁ (x 0) with hle | hle
    · exact ⟨1, one_pow 2, x 0 - t₁, sub_nonneg.2 hle, by ring⟩
    · exact ⟨-1, by norm_num, t₁ - x 0, sub_nonneg.2 hle, by ring⟩
  have habs : |s| = 1 := by
    have : |s| ^ 2 = 1 := by rw [sq_abs, hs2]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg s) two_ne_zero).1 this
  have hτ : |x 0 - t₁| = τ := by
    rw [hsτ, add_sub_cancel_left, abs_mul, habs, one_mul, abs_of_nonneg hτ0]
  -- the events `(t₁ + s q, y)` with `y` in Euclidean space
  set M : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] FourVector := ContinuousLinearMap.pi
    (Fin.cons (s • ContinuousLinearMap.fst ℝ ℝ _)
      fun i => (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ _)) with hM
  set L : ℝ × EuclideanSpace ℝ (Fin 3) → FourVector := fun p => M p + Pi.single 0 t₁ with hL
  have hLp : ∀ p, L p = Fin.cons (t₁ + s * p.1) (WithLp.ofLp p.2) := by
    intro p
    funext μ
    refine Fin.cases ?_ (fun i => ?_) μ <;> simp [hL, hM, Fin.succ_ne_zero, add_comm]
  have hLd : ∀ p, HasFDerivAt L M p := fun p => M.hasFDerivAt.add_const _
  have hLc : ContDiff ℝ 1 L := M.contDiff.add contDiff_const
  have hM0 : M (1, 0) = s • (Pi.single 0 1 : FourVector) := by
    funext μ
    refine Fin.cases ?_ (fun i => ?_) μ <;> simp [hM, Fin.succ_ne_zero]
  have hMi : ∀ i : Fin 3, M (0, EuclideanSpace.basisFun (Fin 3) ℝ i) = Pi.single i.succ 1 := by
    intro i
    funext μ
    refine Fin.cases ?_ (fun j => ?_) μ
    · simp [hM, (Fin.succ_ne_zero i).symm]
    · simp [hM, Pi.single_apply, Fin.succ_inj]
  have hchain : ∀ g : FourVector → ℝ, ContDiff ℝ 1 g → ∀ p v,
      fderiv ℝ (fun q => g (L q)) p v = fderiv ℝ g (L p) (M v) := fun g hg p v =>
    DFunLike.congr_fun
      ((hg.differentiable one_ne_zero _).hasFDerivAt.comp p (hLd p)).fderiv v
  have huc : ContDiff ℝ 1 (energyDensity A) := contDiff_energyDensity h.contDiff
  have hSc : ∀ i, ContDiff ℝ 1 fun z => poyntingVector A z i :=
    fun i => contDiff_poyntingVector h.contDiff i
  have hdist : ∀ y : EuclideanSpace ℝ (Fin 3),
      radius (WithLp.ofLp y - x₀) = ‖y - WithLp.toLp 2 x₀‖ := fun y => by
    rw [radius_eq_norm, WithLp.toLp_sub, WithLp.toLp_ofLp]
  have key := eq_zero_of_cone_of_conservation (EuclideanSpace.basisFun (Fin 3) ℝ)
    (e := fun p => energyDensity A (L p)) (S := fun i p => s * poyntingVector A (L p) i)
    (huc.comp hLc) (fun i => contDiff_const.mul ((hSc i).comp hLc))
    (x₀ := WithLp.toLp 2 x₀) (x := WithLp.toLp 2 (spatial x)) (R := R) (t := τ)
    (fun p n hn => ?_) (fun q y hq hy => ?_) (fun y hy => ?_) hτ0 ?_
  · have hx0 : L (τ, WithLp.toLp 2 (spatial x)) = x := by
      rw [hLp, ← hsτ]
      exact Fin.cons_self_tail x
    rw [hx0] at key
    exact fields_eq_zero_of_energyDensity_eq_zero key
  · have e : ∑ i, n i * (s * poyntingVector A (L p) i)
        = ∑ i, (s * n i) * poyntingVector A (L p) i :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    refine energyDensity_add_flux_nonneg A (L p) (n := fun i => s * n i) ?_
    simpa only [mul_pow, hs2, one_mul] using hn
  · have hJ0 : currentDensity J (L (q, y)) = 0 := by
      refine hJ _ ?_
      rw [hLp, Fin.cons_zero, spatial_cons, add_sub_cancel_left, abs_mul, habs, one_mul,
        abs_of_nonneg hq, hdist]
      exact hy
    have hp := poynting h (L (q, y))
    rw [hJ0] at hp
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero] at hp
    have h1 : fderiv ℝ (fun p => energyDensity A (L p)) (q, y) (1, 0)
        = s * partialDeriv 0 (energyDensity A) (L (q, y)) := by
      rw [hchain _ huc, hM0, map_smul, smul_eq_mul, partialDeriv]
    have h2 : ∀ i : Fin 3, fderiv ℝ (fun p => s * poyntingVector A (L p) i) (q, y)
          (0, EuclideanSpace.basisFun (Fin 3) ℝ i)
        = s * partialDeriv i.succ (fun z => poyntingVector A z i) (L (q, y)) := by
      intro i
      have hd : HasFDerivAt (fun p => s * poyntingVector A (L p) i)
          (s • (fderiv ℝ (fun z => poyntingVector A z i) (L (q, y))).comp M) (q, y) :=
        (((hSc i).differentiable one_ne_zero _).hasFDerivAt.comp (q, y) (hLd _)).const_mul s
      rw [hd.fderiv, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, hMi,
        partialDeriv]
    simp only [h1, h2, ← Finset.mul_sum, ← mul_add]
    exact mul_eq_zero_of_right _ hp
  · obtain ⟨hE, hB⟩ := h0 (WithLp.ofLp y) (by rwa [hdist])
    rw [hLp, mul_zero, add_zero]
    simp [energyDensity, hE, hB]
  · rw [← hdist, ← hτ]
    exact hx

/-! ### Differences of solutions -/

theorem fieldStrength_sub (hA : Differentiable ℝ A) (hA' : Differentiable ℝ A') (x : FourVector)
    (μ ν : Fin 4) :
    fieldStrength (A - A') x μ ν = fieldStrength A x μ ν - fieldStrength A' x μ ν := by
  have h : ∀ μ ν : Fin 4, partialDeriv μ (fun y => (A - A') y ν) x
      = partialDeriv μ (fun y => A y ν) x - partialDeriv μ (fun y => A' y ν) x := fun μ ν =>
    partialDeriv_sub (differentiable_pi.1 hA ν x) (differentiable_pi.1 hA' ν x)
  simp only [fieldStrength, h]
  ring

theorem electricField_sub (hA : Differentiable ℝ A) (hA' : Differentiable ℝ A') (x : FourVector) :
    electricField (A - A') x = electricField A x - electricField A' x :=
  funext fun _ => fieldStrength_sub hA hA' _ _ _

theorem magneticField_sub (hA : Differentiable ℝ A) (hA' : Differentiable ℝ A') (x : FourVector) :
    magneticField (A - A') x = magneticField A x - magneticField A' x := by
  funext i
  fin_cases i <;> exact fieldStrength_sub hA hA' _ _ _

/-- **Superposition**: the difference of two solutions solves Maxwell's equations for the
difference of the currents. -/
theorem SolvesMaxwell.sub (h : SolvesMaxwell J A) (h' : SolvesMaxwell J' A') :
    SolvesMaxwell (J - J') (A - A') := by
  refine ⟨h.contDiff.sub h'.contDiff, fun x ν => ?_⟩
  have hd := h.contDiff.differentiable two_ne_zero
  have hd' := h'.contDiff.differentiable two_ne_zero
  have e : ∀ μ, partialDeriv μ (fun y => fieldStrengthUp (A - A') y μ ν) x
      = partialDeriv μ (fun y => fieldStrengthUp A y μ ν) x
        - partialDeriv μ (fun y => fieldStrengthUp A' y μ ν) x := by
    intro μ
    have h1 : (fun y => fieldStrengthUp (A - A') y μ ν)
        = fun y => fieldStrengthUp A y μ ν - fieldStrengthUp A' y μ ν := by
      funext y
      simp only [fieldStrengthUp, fieldStrength_sub hd hd', mul_sub]
    rw [h1, partialDeriv_sub
      ((contDiff_fieldStrengthUp (n := 1) h.contDiff μ ν).differentiable one_ne_zero x)
      ((contDiff_fieldStrengthUp (n := 1) h'.contDiff μ ν).differentiable one_ne_zero x)]
  simp only [e, Finset.sum_sub_distrib, h.equation, h'.equation, Pi.sub_apply]

/-- The fields in the double cone `|t - t₁| + |x - x₀| < R` are determined by the current density
in the cone and by the fields on its base. -/
theorem fields_eq_of_cone (h : SolvesMaxwell J A) (h' : SolvesMaxwell J' A') {t₁ R : ℝ}
    {x₀ : Space}
    (hJ : ∀ z : FourVector, |z 0 - t₁| + radius (spatial z - x₀) < R →
      currentDensity J z = currentDensity J' z)
    (h0 : ∀ y, radius (y - x₀) < R →
      electricField A (Fin.cons t₁ y) = electricField A' (Fin.cons t₁ y)
        ∧ magneticField A (Fin.cons t₁ y) = magneticField A' (Fin.cons t₁ y))
    {x : FourVector} (hx : |x 0 - t₁| + radius (spatial x - x₀) < R) :
    electricField A x = electricField A' x ∧ magneticField A x = magneticField A' x := by
  have hd := h.contDiff.differentiable two_ne_zero
  have hd' := h'.contDiff.differentiable two_ne_zero
  have := fields_eq_zero_of_cone (SolvesMaxwell.sub h h') (t₁ := t₁) (R := R) (x₀ := x₀)
    (fun z hz => by
      funext i
      have := congrFun (hJ z hz) i
      simp only [currentDensity] at this
      simp [currentDensity, this])
    (fun y hy => by
      rw [electricField_sub hd hd', magneticField_sub hd hd', (h0 y hy).1, (h0 y hy).2,
        sub_self, sub_self]
      exact ⟨rfl, rfl⟩) hx
  rwa [electricField_sub hd hd', magneticField_sub hd hd', sub_eq_zero, sub_eq_zero] at this

/-- **Uniqueness**: two solutions with the same current whose fields agree at one time have the
same fields at all times. -/
theorem fields_eq_of_eq_at_time (h : SolvesMaxwell J A) (h' : SolvesMaxwell J A') {t₁ : ℝ}
    (h0 : ∀ y, electricField A (Fin.cons t₁ y) = electricField A' (Fin.cons t₁ y)
      ∧ magneticField A (Fin.cons t₁ y) = magneticField A' (Fin.cons t₁ y)) (x : FourVector) :
    electricField A x = electricField A' x ∧ magneticField A x = magneticField A' x :=
  fields_eq_of_cone h h' (t₁ := t₁) (R := |x 0 - t₁| + radius (spatial x - 0) + 1) (x₀ := 0)
    (fun _ _ => rfl) (fun y _ => h0 y) (lt_add_one _)

/-- **The retarded solution** is the only one whose fields vanish at a time before the source is
switched on. -/
theorem fields_eq_retardedSolution (h : SolvesMaxwell J A) {R t₀ t₁ : ℝ} (hJ : ContDiff ℝ 2 J)
    (hs : SpatiallySupported J R) (hon : ∀ y : FourVector, y 0 < t₀ → J y = 0) (ht : t₁ < t₀)
    (h0 : ∀ y, electricField A (Fin.cons t₁ y) = 0 ∧ magneticField A (Fin.cons t₁ y) = 0)
    (x : FourVector) :
    electricField A x = electricField (retardedSolution J) x
      ∧ magneticField A x = magneticField (retardedSolution J) x := by
  -- the current of a solution is conserved
  have hc := h.isStationary.partialDeriv_current (hJ.of_le one_le_two)
  refine fields_eq_of_eq_at_time h (solvesMaxwell_retardedSolution hJ hs hc) (t₁ := t₁)
    (fun y => ?_) x
  have hlt : (Fin.cons t₁ y : FourVector) 0 < t₀ := by rwa [Fin.cons_zero]
  rw [electricField_retardedSolution_eq_zero hon hlt,
    magneticField_retardedSolution_eq_zero hon hlt]
  exact h0 y

end PhysicsMath.Electromagnetism.Radiation
