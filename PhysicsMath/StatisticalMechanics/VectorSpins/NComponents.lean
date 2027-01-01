module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import PhysicsMath.Mathematics.CoordinateRotation
public import PhysicsMath.StatisticalMechanics.VectorSpins.Basic
public import PhysicsMath.StatisticalMechanics.VectorSpins.Rotators

/-!
# The bound of McBryan and Spencer for spins with `N ≥ 2` components

Turn every spin by its own angle `θ_x` in the plane of the first two components. The measure of
one spin does not change, so one may average over all angles. For fixed spins the integral over
the angles is that of plane rotators with the couplings `β J_b r_{s b} r_{t b} ≤ β J_b`, where
`r_x ≤ 1` is the length of the part of `φ_x` in the plane (`Rotators.lean`). Hence for every real
function `a` on the sites

`|⟨φ_x · φ_y⟩| ≤ (N/2) exp (-(a_x - a_y) + β ∑_b J_b (cosh (a_{s b} - a_{t b}) - 1))`.

## Physical assumptions
Those of `Basic.lean`, with a measure `ν` of one spin that is invariant under the orthogonal maps
of `ℝ^N` (for instance `unitSphereMeasure N`), and ferromagnetic couplings `J_b ≥ 0`.

## Main results
- `abs_spinMean_inner_le`: the bound on a finite graph
- `abs_torusMean_inner_le`: on the torus

## Not covered
`N = 1`: Ising spins order in two dimensions (`IsingModel/PhaseTransition.lean`).

## References
- O. A. McBryan, T. Spencer, *On the decay of correlations in SO(n)-symmetric ferromagnets*, Commun.
  Math. Phys. **53**, 299 (1977)
-/

@[expose] public section

open MeasureTheory Real Finset
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.VectorSpins

open PhysicsMath.StatisticalMechanics.GrandCanonical PhysicsMath.Mathematics
  PhysicsMath.CondensedMatter.LatticeVibrations

variable {V B : Type*} [Fintype V] [Fintype B] {N : ℕ} {ν : Measure (Spin N)} {β : ℝ}
  {s t : B → V} {J : B → ℝ} {i j : Fin N}

/-! ### Turning one spin in the plane -/

/-- `(u_i + i u_j) (v_i - i v_j)`: the components of two spins in the plane of the rotation, as
one complex number. -/
private noncomputable def planeProduct (i j : Fin N) (u v : Spin N) : ℂ :=
  ((u i : ℂ) + (u j : ℂ) * Complex.I) * conj ((v i : ℂ) + (v j : ℂ) * Complex.I)

private theorem norm_planeProduct_le_one (hij : i ≠ j) {u v : Spin N} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) : ‖planeProduct i j u v‖ ≤ 1 := by
  have h : ∀ w : Spin N, ‖w‖ = 1 → ‖(w i : ℂ) + (w j : ℂ) * Complex.I‖ ≤ 1 := by
    intro w hw
    rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_add_mul_I,
      ← one_pow 2, ← hw, EuclideanSpace.real_norm_sq_eq,
      ← sum_pair (f := fun k => w k ^ 2) hij]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => sq_nonneg _
  rw [planeProduct, norm_mul, RCLike.norm_conj]
  exact (mul_le_mul (h u hu) (h v hv) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- The part of the inner product in the plane is that of two rotators. -/
private theorem plane_coordinateRotation_eq_cos (hij : i ≠ j) (α α' : ℝ) (u v : Spin N) :
    coordinateRotation hij α u i * coordinateRotation hij α' v i
        + coordinateRotation hij α u j * coordinateRotation hij α' v j
      = ‖planeProduct i j u v‖ * cos (α - α' + Complex.arg (planeProduct i j u v)) := by
  have hre : (planeProduct i j u v).re = u i * v i + u j * v j := by
    simp [planeProduct, Complex.mul_re]
  have him : (planeProduct i j u v).im = -(u i * v j - u j * v i) := by
    simp [planeProduct, Complex.mul_im]
    ring
  rw [plane_coordinateRotation, cos_add, mul_sub ‖planeProduct i j u v‖, mul_left_comm,
    Complex.norm_mul_cos_arg, mul_left_comm ‖planeProduct i j u v‖, Complex.norm_mul_sin_arg,
    hre, him]
  ring

omit [Fintype V] in
/-- **The Boltzmann factor of turned spins** is that of plane rotators, up to a factor that does
not depend on the angles. -/
private theorem exp_neg_spinEnergy_coordinateRotation (hij : i ≠ j) (φ : V → Spin N)
    (θ : V → ℝ) :
    exp (-β * spinEnergy s t J fun v => coordinateRotation hij (θ v) (φ v))
      = exp (∑ b, β * J b * (⟪φ (s b), φ (t b)⟫_ℝ
          - (φ (s b) i * φ (t b) i + φ (s b) j * φ (t b) j)))
        * exp (∑ b, β * J b * ‖planeProduct i j (φ (s b)) (φ (t b))‖
          * cos (θ (s b) - θ (t b) + Complex.arg (planeProduct i j (φ (s b)) (φ (t b))))) := by
  rw [← exp_add, ← sum_add_distrib, spinEnergy, neg_mul_neg, mul_sum]
  refine congrArg _ (sum_congr rfl fun b _ => ?_)
  rw [inner_coordinateRotation, ← plane_coordinateRotation hij,
    plane_coordinateRotation_eq_cos hij]
  ring

/-- The inner integral over the angles, for fixed spins of length one. -/
private theorem abs_integral_rotated_le (hij : i ≠ j) (hβ : 0 ≤ β) (hJ : ∀ b, 0 ≤ J b)
    (a : V → ℝ) (x y : V) {φ : V → Spin N} (hφ : ∀ v, ‖φ v‖ = 1) :
    |∫ θ, (coordinateRotation hij (θ x) (φ x) i * coordinateRotation hij (θ y) (φ y) i
          + coordinateRotation hij (θ x) (φ x) j * coordinateRotation hij (θ y) (φ y) j)
        * exp (-β * spinEnergy s t J fun v => coordinateRotation hij (θ v) (φ v))
        ∂Measure.pi (fun _ : V => periodVolume)|
      ≤ exp (-(a x - a y) + β * ∑ b, J b * (cosh (a (s b) - a (t b)) - 1))
        * ∫ θ, exp (-β * spinEnergy s t J fun v => coordinateRotation hij (θ v) (φ v))
          ∂Measure.pi (fun _ : V => periodVolume) := by
  set z : V → V → ℂ := fun u v => planeProduct i j (φ u) (φ v) with hz
  have hz1 : ∀ u v, ‖z u v‖ ≤ 1 := fun u v => norm_planeProduct_le_one hij (hφ u) (hφ v)
  set J' : B → ℝ := fun b => β * J b * ‖z (s b) (t b)‖ with hJ'
  set δ : B → ℝ := fun b => Complex.arg (z (s b) (t b)) with hδ
  set C := exp (∑ b, β * J b * (⟪φ (s b), φ (t b)⟫_ℝ
    - (φ (s b) i * φ (t b) i + φ (s b) j * φ (t b) j))) with hC
  have hobs : ∀ θ : V → ℝ,
      coordinateRotation hij (θ x) (φ x) i * coordinateRotation hij (θ y) (φ y) i
          + coordinateRotation hij (θ x) (φ x) j * coordinateRotation hij (θ y) (φ y) j
        = ‖z x y‖ * cos (θ x - θ y + Complex.arg (z x y)) := fun θ =>
    plane_coordinateRotation_eq_cos hij _ _ _ _
  have hweight : ∀ θ : V → ℝ,
      exp (-β * spinEnergy s t J fun v => coordinateRotation hij (θ v) (φ v))
        = C * exp (∑ b, J' b * cos (θ (s b) - θ (t b) + δ b)) := fun θ =>
    exp_neg_spinEnergy_coordinateRotation hij φ θ
  simp only [hobs, hweight, mul_mul_mul_comm ‖z x y‖ _ C]
  rw [integral_const_mul, integral_const_mul, abs_mul,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (exp_pos _).le : 0 ≤ ‖z x y‖ * C), mul_left_comm]
  have h := abs_integral_cos_mul_rotator_le (s := s) (t := t) (J := J') (δ := δ)
    (fun b => mul_nonneg (mul_nonneg hβ (hJ b)) (norm_nonneg _)) a x y (Complex.arg (z x y))
  -- the couplings of the rotators are at most `β J`
  have hexp : exp (-(a x - a y) + ∑ b, J' b * (cosh (a (s b) - a (t b)) - 1))
      ≤ exp (-(a x - a y) + β * ∑ b, J b * (cosh (a (s b) - a (t b)) - 1)) := by
    rw [exp_le_exp, mul_sum]
    refine add_le_add le_rfl (sum_le_sum fun b _ => ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (mul_nonneg hβ (hJ b)) (hz1 _ _))
      (sub_nonneg.2 (one_le_cosh _))
  have hI : 0 ≤ ∫ θ, exp (∑ b, J' b * cos (θ (s b) - θ (t b) + δ b))
      ∂Measure.pi (fun _ : V => periodVolume) := integral_nonneg fun _ => (exp_pos _).le
  have hC0 : 0 ≤ C := (exp_pos _).le
  rw [mul_assoc ‖z x y‖]
  refine (mul_le_of_le_one_left (mul_nonneg hC0 (abs_nonneg _)) (hz1 x y)).trans ?_
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hexp hI)) hC0

variable [IsFiniteMeasure ν]

/-- **Averaging over the rotations of every spin**: the reference measure does not change. -/
private theorem pow_mul_integral_eq (hij : i ≠ j) (hrot : IsRotationInvariant ν)
    (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) {g : (V → Spin N) → ℝ} (hg : Continuous g) :
    (periodVolume.real Set.univ) ^ Fintype.card V * ∫ φ, g φ ∂Measure.pi (fun _ : V => ν)
      = ∫ φ, ∫ θ, g (fun v => coordinateRotation hij (θ v) (φ v))
          ∂Measure.pi (fun _ : V => periodVolume) ∂Measure.pi (fun _ : V => ν) := by
  set π₀ := Measure.pi fun _ : V => ν with hπ
  set Θ := Measure.pi fun _ : V => periodVolume with hΘ
  have hcont : Continuous fun p : (V → ℝ) × (V → Spin N) =>
      g fun v => coordinateRotation hij (p.1 v) (p.2 v) := by
    refine hg.comp (continuous_pi fun v => ?_)
    exact continuous_coordinateRotation hij ((continuous_apply v).comp continuous_fst)
      ((continuous_apply v).comp continuous_snd)
  have hint : Integrable (Function.uncurry fun (θ : V → ℝ) (φ : V → Spin N) =>
      g fun v => coordinateRotation hij (θ v) (φ v)) (Θ.prod π₀) := by
    have hK : IsCompact ((Set.univ.pi fun _ : V => Set.Icc 0 (2 * π))
        ×ˢ (Set.univ.pi fun _ : V => Metric.closedBall (0 : Spin N) 1)) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod
        (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine .of_bound hcont.aestronglyMeasurable M ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_pi_periodVolume_mem_Icc,
      Measure.quasiMeasurePreserving_snd.ae (ae_norm_eq_one (V := V) hν)] with p hθ hφ
    exact hM p ⟨fun v _ => hθ v, fun v _ => mem_closedBall_zero_iff.2 (hφ v).le⟩
  have hinv : ∀ θ : V → ℝ,
      ∫ φ, g (fun v => coordinateRotation hij (θ v) (φ v)) ∂π₀ = ∫ φ, g φ ∂π₀ := by
    intro θ
    set T : (V → Spin N) ≃ᵐ (V → Spin N) := MeasurableEquiv.piCongrRight fun v =>
      (coordinateRotation hij (θ v)).toHomeomorph.toMeasurableEquiv with hT
    have hmp : MeasurePreserving T π₀ π₀ :=
      measurePreserving_pi _ _ fun v => hrot (coordinateRotation hij (θ v))
    exact hmp.integral_comp' g
  rw [← integral_integral_swap hint]
  simp only [hinv, integral_const, smul_eq_mul]
  simp only [hΘ, measureReal_def, Measure.pi_univ, prod_const, card_univ, ENNReal.toReal_pow]

/-- The two components in the plane. -/
private theorem abs_spinMean_plane_le [NeZero ν] (hij : i ≠ j) (hrot : IsRotationInvariant ν)
    (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hβ : 0 ≤ β) (hJ : ∀ b, 0 ≤ J b) (a : V → ℝ) (x y : V) :
    |spinMean ν (spinEnergy s t J) β (fun φ => φ x i * φ y i + φ x j * φ y j)|
      ≤ exp (-(a x - a y) + β * ∑ b, J b * (cosh (a (s b) - a (t b)) - 1)) := by
  set π₀ := Measure.pi fun _ : V => ν with hπ
  set Θ := Measure.pi fun _ : V => periodVolume with hΘ
  set E := exp (-(a x - a y) + β * ∑ b, J b * (cosh (a (s b) - a (t b)) - 1)) with hE
  set w : (V → Spin N) → ℝ := fun φ => exp (-β * spinEnergy s t J φ) with hw
  set P : (V → Spin N) → ℝ := fun φ => φ x i * φ y i + φ x j * φ y j with hP
  have hH := continuous_spinEnergy (N := N) s t J
  have hwc : Continuous w := continuous_exp.comp (continuous_const.mul hH)
  have hPc : Continuous P := by
    have h : ∀ (v : V) (k : Fin N), Continuous fun φ : V → Spin N => φ v k := fun v k =>
      (PiLp.continuous_apply 2 _ k).comp (continuous_apply v)
    exact ((h x i).mul (h y i)).add ((h x j).mul (h y j))
  set T := (periodVolume.real Set.univ) ^ Fintype.card V with hT
  have hT0 : 0 < T := by
    rw [hT, periodVolume_real_univ]
    exact pow_pos Real.two_pi_pos _
  have h1 := pow_mul_integral_eq (V := V) hij hrot hν (g := fun φ => w φ * P φ) (hwc.mul hPc)
  have h2 := pow_mul_integral_eq (V := V) hij hrot hν hwc
  rw [← hπ, ← hΘ, ← hT] at h1 h2
  have hle : |∫ φ, ∫ θ, w (fun v => coordinateRotation hij (θ v) (φ v))
        * P (fun v => coordinateRotation hij (θ v) (φ v)) ∂Θ ∂π₀|
      ≤ E * ∫ φ, ∫ θ, w (fun v => coordinateRotation hij (θ v) (φ v)) ∂Θ ∂π₀ := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    have hcont : ∀ {g : (V → Spin N) → ℝ}, Continuous g → Continuous fun φ : V → Spin N =>
        ∫ θ, g (fun v => coordinateRotation hij (θ v) (φ v)) ∂Θ := by
      intro g hg
      have hc : Continuous (Function.uncurry fun (φ : V → Spin N) (θ : V → ℝ) =>
          g fun v => coordinateRotation hij (θ v) (φ v)) := by
        refine hg.comp (continuous_pi fun v => ?_)
        exact continuous_coordinateRotation hij ((continuous_apply v).comp continuous_snd)
          ((continuous_apply v).comp continuous_fst)
      exact continuous_integral_pi_periodVolume hc
    refine norm_integral_le_of_norm_le (integrable_of_continuous hν
      (continuous_const.mul (hcont hwc))) ?_
    filter_upwards [ae_norm_eq_one (V := V) hν] with φ hφ
    have h := abs_integral_rotated_le (s := s) (t := t) hij hβ hJ a x y hφ
    rw [← hΘ, ← hE] at h
    simpa only [Real.norm_eq_abs, hw, hP, mul_comm (exp _)] using h
  rw [← h1, ← h2, abs_mul, abs_of_pos hT0, mul_left_comm] at hle
  have h3 := le_of_mul_le_mul_left hle hT0
  have hZ := statePartitionFunction_pos (V := V) (β := β) hν hH
  rw [← hπ] at hZ
  rw [spinMean_eq_div, ← hπ, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  exact h3

/-- **McBryan and Spencer** for spins with `N ≥ 2` components on a finite graph: for every real
function `a` on the sites
`|⟨φ_x · φ_y⟩| ≤ (N/2) exp (-(a_x - a_y) + β ∑_b J_b (cosh (a_{s b} - a_{t b}) - 1))`. -/
theorem abs_spinMean_inner_le [NeZero ν] (hN : 2 ≤ N) (hrot : IsRotationInvariant ν)
    (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hβ : 0 ≤ β) (hJ : ∀ b, 0 ≤ J b) (a : V → ℝ) (x y : V) :
    |spinMean ν (spinEnergy s t J) β (fun φ => ⟪φ x, φ y⟫_ℝ)|
      ≤ N / 2 * exp (-(a x - a y) + β * ∑ b, J b * (cosh (a (s b) - a (t b)) - 1)) := by
  set i₀ : Fin N := ⟨0, by omega⟩ with hi₀
  set i₁ : Fin N := ⟨1, by omega⟩ with hi₁
  have h01 : i₀ ≠ i₁ := by simp [hi₀, hi₁]
  have hH := continuous_spinEnergy (N := N) s t J
  have hc : ∀ k : Fin N, Continuous fun φ : V → Spin N => φ x k * φ y k := fun k => by
    have h : ∀ v : V, Continuous fun φ : V → Spin N => φ v k := fun v =>
      (PiLp.continuous_apply 2 _ k).comp (continuous_apply v)
    exact (h x).mul (h y)
  set m : Fin N → ℝ := fun k => spinMean ν (spinEnergy s t J) β fun φ => φ x k * φ y k with hm
  -- all components carry the same correlation
  have hsame : ∀ k, m k = m i₀ := by
    intro k
    have h := spinMean_comp_isometry (V := V) (β := β) (s := s) (t := t) (J := J) hrot
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap k i₀))
      fun φ => φ x i₀ * φ y i₀
    have happ : ∀ v : Spin N,
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap k i₀) v i₀ = v k := fun v => by
      simp [Equiv.piCongrLeft'_apply]
    simp only [happ] at h
    exact h
  have hsum : spinMean ν (spinEnergy s t J) β (fun φ => ⟪φ x, φ y⟫_ℝ) = N * m i₀ := by
    have e : (fun φ : V → Spin N => ⟪φ x, φ y⟫_ℝ) = fun φ => ∑ k, φ x k * φ y k := by
      funext φ
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [e, spinMean_sum univ hν hH hc]
    change ∑ k, m k = N * m i₀
    rw [sum_congr rfl fun k _ => hsame k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hplane : spinMean ν (spinEnergy s t J) β
      (fun φ => φ x i₀ * φ y i₀ + φ x i₁ * φ y i₁) = 2 * m i₀ := by
    rw [spinMean_add hν hH (hc i₀) (hc i₁), two_mul]
    exact congrArg _ (hsame i₁)
  have h := abs_spinMean_plane_le (s := s) (t := t) h01 hrot hν hβ hJ a x y
  rw [hplane, abs_mul, abs_two] at h
  rw [hsum, abs_mul, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left (show |m i₀| ≤ _ / 2 from (le_div_iff₀' two_pos).2 h)
    (Nat.cast_nonneg N)).trans_eq ?_
  ring

/-- **McBryan and Spencer on the torus**:
`|⟨φ_x · φ_y⟩| ≤ (N/2) exp (-(a_x - a_y) + β ∑_{u,i} (cosh (a_u - a_{u+e_i}) - 1))`. -/
theorem abs_torusMean_inner_le {d L : ℕ} [NeZero L] [NeZero ν] (hN : 2 ≤ N)
    (hrot : IsRotationInvariant ν) (hν : ∀ᵐ v ∂ν, ‖v‖ = 1) (hβ : 0 ≤ β) (a : Site d L → ℝ)
    (x y : Site d L) :
    |torusMean ν β (fun φ : Site d L → Spin N => ⟪φ x, φ y⟫_ℝ)|
      ≤ N / 2 * exp (-(a x - a y)
        + β * ∑ b : Site d L × Fin d, (cosh (a b.1 - a (b.1 + step b.2)) - 1)) := by
  have h := abs_spinMean_inner_le (V := Site d L) (s := Prod.fst)
    (t := fun b : Site d L × Fin d => b.1 + step b.2) (J := fun _ => 1) hN hrot hν hβ
    (fun _ => zero_le_one) a x y
  simp only [one_mul] at h
  exact h

end PhysicsMath.StatisticalMechanics.VectorSpins
