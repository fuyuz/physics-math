module

public import PhysicsMath.Mathematics.LatticeRecurrence
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.VoterModel

/-!
# The voter model on `ℤ^d`: agreement or coexistence

Two opinions, initially independent with mean zero, on the torus `(ℤ/Lℤ)^d`; every site adopts at
rate `1/(2d)` the opinion of each of its `2d` neighbours. `D_x(t) = 1 - ⟨σ_0 σ_x⟩` satisfies the
equation of the walk absorbed at the origin, `dD_x/dt = d⁻¹ ∑_e (D_{x+e} - D_x)`, and for `L → ∞`
it tends to the bounded solution of that equation on `ℤ^d`. Its limit for `t → ∞` is `0` for
`d = 1, 2`: neighbours agree in the end. For `d ≥ 3` the probability that two neighbours disagree,
`D_e/2`, tends to `1/(2 G(0)) > 0`: the opinions coexist.

## Physical assumptions
Those of `VoterModel.lean`, with the uniform initial distribution.

## Main definitions
- `torusStep`, `torusCouplings d L`: the nearest neighbours of the torus
- `torusDisagreement p z`: `1 - ⟨σ_0 σ_z⟩`

## Main results
- `hasDerivWithinAt_torusDisagreement`
- `tendsto_torusDisagreement`: the limit `L → ∞` is `absorbedSolution`
- `tendsto_disagreement_neighbour`: `d ≥ 3`, the fraction of disagreeing neighbours

For `d ≤ 2` all pairs agree in the end (`tendsto_absorbedSolution_recurrent`), and the limit at
every `x` for `d ≥ 3` is `tendsto_absorbedSolution_transient`.

## Not covered
The invariant measures of the infinite system.

## References
- P. Clifford, A. Sudbury, *A model for spatial conflict*, Biometrika **60**, 581 (1973)
- R. A. Holley, T. M. Liggett, *Ergodic Theorems for Weakly Interacting Infinite Systems and the
  Voter Model*, Ann. Probab. **3**, 643 (1975)
-/

@[expose] public section

open Finset Filter Set Real
open scoped Topology Nat

namespace PhysicsMath.StatisticalMechanics.OrderingDynamics

open Mathematics Canonical StochasticThermodynamics ExclusionProcesses

variable {d L : ℕ} [NeZero L]

/-- The unit vector `±e_i` of the torus. -/
def torusStep (L : ℕ) (e : Fin d × Bool) : Fin d → ZMod L :=
  Pi.single e.1 (if e.2 then 1 else -1)

/-- Every site copies each of its `2d` neighbours at rate `1/(2d)`. -/
noncomputable def torusCouplings (d L : ℕ) [NeZero L] (x y : Fin d → ZMod L) : ℝ :=
  (2 * d : ℝ)⁻¹ * ∑ e : Fin d × Bool, if y = x + torusStep L e then 1 else 0

/-- `D_z = 1 - ⟨σ_0 σ_z⟩`, twice the probability that the sites `0` and `z` disagree. -/
noncomputable def torusDisagreement (p : ((Fin d → ZMod L) → ℤˣ) → ℝ) (z : Fin d → ZMod L) : ℝ :=
  1 - meanOf p fun σ => spin σ 0 * spin σ z

theorem torusCouplings_nonneg (x y : Fin d → ZMod L) : 0 ≤ torusCouplings d L x y :=
  mul_nonneg (by positivity) (sum_nonneg fun e _ => by split_ifs <;> norm_num)

private theorem sum_torusCouplings_mul (x : Fin d → ZMod L) (g : (Fin d → ZMod L) → ℝ) :
    ∑ y, torusCouplings d L x y * g y
      = (2 * d : ℝ)⁻¹ * ∑ e : Fin d × Bool, g (x + torusStep L e) := by
  simp only [torusCouplings, mul_assoc, ← mul_sum, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq', Finset.mem_univ, ite_true]

variable {p : ℝ → ((Fin d → ZMod L) → ℤˣ) → ℝ}

/-- The shift of a configuration by `k`. -/
private def torusShift (k : Fin d → ZMod L) :
    ((Fin d → ZMod L) → ℤˣ) ≃ ((Fin d → ZMod L) → ℤˣ) :=
  Equiv.arrowCongr (Equiv.subRight k) (Equiv.refl _)

omit [NeZero L] in
private theorem torusShift_apply (k : Fin d → ZMod L) (σ : (Fin d → ZMod L) → ℤˣ) :
    torusShift k σ = fun x => σ (x + k) := by
  funext x
  simp [torusShift]

omit [NeZero L] in
private theorem torusShift_flipSpin (k x : Fin d → ZMod L) (σ : (Fin d → ZMod L) → ℤˣ) :
    torusShift k (flipSpin x σ) = flipSpin (x - k) (torusShift k σ) := by
  funext y
  simp only [torusShift_apply, flipSpin, Function.update_apply, sub_add_cancel]
  rcases eq_or_ne y (x - k) with h | h
  · rw [ite_eq_left h, ite_eq_left (by rw [h, sub_add_cancel])]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (by rw [← h', add_sub_cancel_right])]

private theorem voterRate_torusShift (k x : Fin d → ZMod L) (σ : (Fin d → ZMod L) → ℤˣ) :
    voterRate (torusCouplings d L) (x - k) (torusShift k σ)
      = voterRate (torusCouplings d L) x σ := by
  simp only [voterRate, sum_torusCouplings_mul]
  refine congrArg _ (sum_congr rfl fun e _ => ?_)
  simp only [spin, torusShift_apply, sub_add_cancel, add_right_comm (x - k)]

/-- A translated solution of the master equation is a solution. -/
private theorem solves_torusShift
    (hp : SolvesMasterEquation (fun _ => voterRates (torusCouplings d L)) p (Ici 0))
    (k : Fin d → ZMod L) :
    SolvesMasterEquation (fun _ => voterRates (torusCouplings d L))
      (fun t σ => p t (torusShift k σ)) (Ici 0) := by
  have h := solvesMasterEquation_map (torusShift k).symm
    (r := voterRates (torusCouplings d L)) (q := voterRates (torusCouplings d L)) ?_ hp
  · refine fun t ht σ => ?_
    have e : ∀ (u : ℝ) (τ : (Fin d → ZMod L) → ℤˣ),
        ∑ σ' with (torusShift k).symm σ' = τ, p u σ' = p u (torusShift k τ) := fun u τ => by
      rw [sum_filter]
      simp only [Equiv.symm_apply_eq, sum_ite_eq', Finset.mem_univ, ite_true]
    have h' := h t ht σ
    simp only [e] at h'
    exact h'
  intro σ g
  set τ := (torusShift k).symm σ with hτ
  have hσ : σ = torusShift k τ := by rw [hτ, Equiv.apply_symm_apply]
  have hgen : ∀ (σ : (Fin d → ZMod L) → ℤˣ) (f : ((Fin d → ZMod L) → ℤˣ) → ℝ),
      ∑ σ', voterRates (torusCouplings d L) σ σ' * (f σ' - f σ)
        = ∑ x, voterRate (torusCouplings d L) x σ * (f (flipSpin x σ) - f σ) := by
    intro σ f
    unfold voterRates moveRates
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by rw [sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  have hflip : ∀ x, (torusShift k).symm (flipSpin x σ) = flipSpin (x + k) τ := by
    intro x
    rw [Equiv.symm_apply_eq, torusShift_flipSpin, add_sub_cancel_right, ← hσ]
  rw [hgen σ (fun σ => g ((torusShift k).symm σ)), hgen]
  simp only [hflip, ← hτ]
  rw [← Equiv.sum_comp (Equiv.addRight k)
    (fun y => voterRate (torusCouplings d L) y τ * (g (flipSpin y τ) - g τ))]
  refine sum_congr rfl fun x _ => ?_
  have h := voterRate_torusShift k (x + k) τ
  rw [add_sub_cancel_right, ← hσ] at h
  rw [Equiv.coe_addRight, h]

/-- The uniform distribution of the opinions: independent with mean zero. -/
noncomputable def uniformOpinions (d L : ℕ) [NeZero L] : ((Fin d → ZMod L) → ℤˣ) → ℝ :=
  fun _ => (Fintype.card ((Fin d → ZMod L) → ℤˣ) : ℝ)⁻¹

theorem isDistribution_uniformOpinions : IsDistribution (uniformOpinions d L) := by
  refine ⟨fun _ => inv_nonneg.2 (Nat.cast_nonneg _), ?_⟩
  simp only [uniformOpinions, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

private theorem meanOf_uniformOpinions_mul {x y : Fin d → ZMod L} (hxy : x ≠ y) :
    (meanOf (uniformOpinions d L) fun σ => spin σ x * spin σ y) = 0 := by
  have h : (meanOf (uniformOpinions d L) fun σ => spin σ x * spin σ y)
      = -meanOf (uniformOpinions d L) fun σ => spin σ x * spin σ y := by
    unfold meanOf
    conv_lhs => rw [← Equiv.sum_comp ((flipSpin_involutive x).toPerm _)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Function.Involutive.coe_toPerm, spin_flipSpin_self,
      spin_flipSpin_of_ne σ hxy.symm, uniformOpinions, neg_mul, mul_neg]
  linarith

theorem torusDisagreement_zero (hp : ∑ σ, p 0 σ = 1) : torusDisagreement (p 0) 0 = 0 := by
  unfold torusDisagreement meanOf
  simp only [spin_mul_self, mul_one, hp, sub_self]

/-- At the start two different sites disagree with probability one half. -/
theorem torusDisagreement_uniform {z : Fin d → ZMod L} (hz : z ≠ 0) :
    torusDisagreement (uniformOpinions d L) z = 1 := by
  rw [torusDisagreement, meanOf_uniformOpinions_mul hz.symm, sub_zero]

/-- **The equation of the disagreement**: for `z ≠ 0`,
`dD_z/dt = d⁻¹ ∑_e (D_{z+e} - D_z)`. -/
theorem hasDerivWithinAt_torusDisagreement
    (hp : SolvesMasterEquation (fun _ => voterRates (torusCouplings d L)) p (Ici 0))
    (h0 : p 0 = uniformOpinions d L) [NeZero d] {t : ℝ} (ht : 0 ≤ t) {z : Fin d → ZMod L}
    (hz : z ≠ 0) :
    HasDerivWithinAt (fun u => torusDisagreement (p u) z)
      ((d : ℝ)⁻¹ * ∑ e : Fin d × Bool,
        (torusDisagreement (p t) (z + torusStep L e) - torusDisagreement (p t) z)) (Ici 0) t := by
  -- translation invariance
  have hinv : ∀ (k : Fin d → ZMod L) σ, p t (torusShift k σ) = p t σ := by
    intro k σ
    have h := eq_of_solves (r := fun _ => voterRates (torusCouplings d L)) (τ := t)
      (fun _ _ => continuousOn_const) (p := fun u σ => p u (torusShift k σ)) (q := p)
      (fun u hu σ => (solves_torusShift hp k u hu.1 σ).mono Icc_subset_Ici_self)
      (fun u hu σ => (hp u hu.1 σ).mono Icc_subset_Ici_self)
      (funext fun σ => by rw [h0]; rfl) t ⟨ht, le_rfl⟩
    exact congrFun h σ
  have hC : ∀ x y : Fin d → ZMod L, (meanOf (p t) fun σ => spin σ x * spin σ y)
      = 1 - torusDisagreement (p t) (y - x) := by
    intro x y
    rw [torusDisagreement, sub_sub_cancel]
    symm
    unfold meanOf
    rw [← Equiv.sum_comp (torusShift x) fun σ => p t σ * (spin σ 0 * spin σ (y - x))]
    refine sum_congr rfl fun σ _ => ?_
    rw [hinv]
    simp only [spin, torusShift_apply, zero_add, sub_add_cancel]
  have h := hasDerivWithinAt_meanOf (s := Ici (0 : ℝ)) ht hp fun σ => spin σ 0 * spin σ z
  refine (h.const_sub 1).congr_deriv ?_
  -- the generator on the product of two spins
  have hgen : ∀ σ, generatorOn flipSpin (voterRate (torusCouplings d L))
        (fun σ => spin σ 0 * spin σ z) σ
      = (2 * d : ℝ)⁻¹ * ∑ e : Fin d × Bool,
        (spin σ (0 + torusStep L e) * spin σ z + spin σ 0 * spin σ (z + torusStep L e)
          - 2 * (spin σ 0 * spin σ z)) := by
    intro σ
    rw [generatorOn_spin_mul _ hz.symm]
    have hr : ∀ x, voterRate (torusCouplings d L) x σ
        = (2 * d : ℝ)⁻¹ * ∑ e : Fin d × Bool, (1 - spin σ x * spin σ (x + torusStep L e)) / 2 :=
      fun x => sum_torusCouplings_mul x _
    rw [hr, hr, ← mul_add, ← sum_add_distrib]
    simp only [mul_sum, sum_mul]
    refine sum_congr rfl fun e _ => ?_
    linear_combination
      (2 * d : ℝ)⁻¹ * (spin σ z * spin σ (0 + torusStep L e)) * spin_mul_self σ 0
      + (2 * d : ℝ)⁻¹ * (spin σ 0 * spin σ (z + torusStep L e)) * spin_mul_self σ z
  have hmean : (meanOf (p t) (generatorOn flipSpin (voterRate (torusCouplings d L))
        fun σ => spin σ 0 * spin σ z))
      = (2 * d : ℝ)⁻¹ * ∑ e : Fin d × Bool,
        ((meanOf (p t) fun σ => spin σ (torusStep L e) * spin σ z)
          + (meanOf (p t) fun σ => spin σ 0 * spin σ (z + torusStep L e))
          - 2 * meanOf (p t) fun σ => spin σ 0 * spin σ z) := by
    simp only [meanOf, hgen, zero_add, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun σ _ => by ring
  rw [hmean]
  simp only [hC, sub_zero]
  -- the neighbours come in pairs `±e`
  have hsym : ∑ e : Fin d × Bool, torusDisagreement (p t) (z - torusStep L e)
      = ∑ e : Fin d × Bool, torusDisagreement (p t) (z + torusStep L e) := by
    refine Fintype.sum_equiv ((Equiv.refl (Fin d)).prodCongr (Bool.involutive_not.toPerm _))
      _ _ fun e => ?_
    have h : torusStep L ((Equiv.refl (Fin d)).prodCongr (Bool.involutive_not.toPerm _) e)
        = -torusStep L e := by
      obtain ⟨i, b⟩ := e
      unfold torusStep
      cases b <;> simp [← Pi.single_neg]
    rw [h, ← sub_eq_add_neg]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  simp only [sum_sub_distrib, sum_add_distrib, hsym, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-! ### The limit of the infinite lattice -/

/-- The point of the torus below a point of `ℤ^d`. -/
def torusPoint (L : ℕ) (x : Fin d → ℤ) : Fin d → ZMod L := fun i => x i

omit [NeZero L] in
private theorem torusPoint_ne_zero {x : Fin d → ℤ} (hx : x ≠ 0) (h : latticeNorm x < L) :
    torusPoint L x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  refine fun h0 => hi ?_
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) L).1 (congrFun h0 i)
  refine Int.eq_zero_of_abs_lt_dvd hdvd ?_
  have h1 : (x i).natAbs ≤ latticeNorm x :=
    single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h1.trans_lt h

variable [NeZero d]

/-- **The disagreement on the torus tends to the solution on `ℤ^d`** as the torus grows. -/
theorem tendsto_torusDisagreement
    {p : (n : ℕ) → ℝ → ((Fin d → ZMod (n + 1)) → ℤˣ) → ℝ}
    (hp : ∀ n, SolvesMasterEquation (fun _ => voterRates (torusCouplings d (n + 1))) (p n) (Ici 0))
    (h0 : ∀ n, p n 0 = uniformOpinions d (n + 1)) {t : ℝ} (ht : 0 ≤ t) (x : Fin d → ℤ) :
    Tendsto (fun n => torusDisagreement (p n t) (torusPoint (n + 1) x)) atTop
      (𝓝 (absorbedSolution d t x)) := by
  -- the difference of the periodic lift and the solution on `ℤ^d`
  set y : ℕ → ℝ → (Fin d → ℤ) → ℝ := fun n s x =>
    torusDisagreement (p n s) (torusPoint (n + 1) x) - absorbedSolution d s x with hy
  have hbound : ∀ n, latticeNorm x ≤ n →
      |y n t x| ≤ 3 * ((4 * t) ^ (n - latticeNorm x) / (n - latticeNorm x) !) := by
    intro n hn
    rw [mul_div_assoc']
    refine abs_le_of_absorbed (y := y n) (M := 3) (T := t) (R := n) (fun z hz => ?_)
      (fun s hs z => ?_) (fun s hs z hz => ?_) (n - latticeNorm x) (by omega) ⟨ht, le_rfl⟩
    · have hdist := isDistribution_uniformOpinions (d := d) (L := n + 1)
      simp only [hy, absorbedSolution_time_zero]
      split_ifs with h
      · subst h
        have e : torusPoint (n + 1) (0 : Fin d → ℤ) = 0 := funext fun i => by simp [torusPoint]
        rw [e, torusDisagreement_zero (by rw [h0 n]; exact hdist.sum_eq_one), sub_zero]
      · rw [h0 n, torusDisagreement_uniform (torusPoint_ne_zero h (by omega)), sub_self]
    · have hd := isDistribution_of_solves_Ici
        (isRateMatrix_voterRates torusCouplings_nonneg) (hp n)
        (h0 n ▸ isDistribution_uniformOpinions) hs.1
      have h1 : |meanOf (p n s) fun σ => spin σ 0 * spin σ (torusPoint (n + 1) z)| ≤ 1 := by
        refine (abs_sum_le_sum_abs _ _).trans_eq ?_
        rw [← hd.sum_eq_one]
        exact sum_congr rfl fun σ _ => by
          rw [abs_mul, abs_mul, abs_spin, abs_spin, mul_one, mul_one, abs_of_nonneg (hd.nonneg σ)]
      have h2 : |torusDisagreement (p n s) (torusPoint (n + 1) z)| ≤ 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_one]
        linarith
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (absorbedSolution_nonneg hs.1 z)]
      linarith [absorbedSolution_le_one hs.1 z]
    · have hA := (hasDerivAt_absorbedSolution z s).hasDerivWithinAt (s := Icc 0 t)
      have hT : HasDerivWithinAt
          (fun u => torusDisagreement (p n u) (torusPoint (n + 1) z))
          (absorbedGen (fun z => torusDisagreement (p n s) (torusPoint (n + 1) z)) z)
          (Icc 0 t) s := by
        unfold absorbedGen
        split_ifs with h
        · have e : torusPoint (n + 1) z = 0 := by
            rw [h]
            exact funext fun i => by simp [torusPoint]
          have hsum : ∀ u ∈ Icc (0 : ℝ) t, torusDisagreement (p n u) (torusPoint (n + 1) z)
              = 0 := fun u hu => by
            rw [e]
            unfold torusDisagreement meanOf
            simp only [spin_mul_self, mul_one]
            rw [(isDistribution_of_solves_Ici (isRateMatrix_voterRates torusCouplings_nonneg)
              (hp n) (h0 n ▸ isDistribution_uniformOpinions) hu.1).sum_eq_one, sub_self]
          exact (hasDerivWithinAt_const s _ 0).congr hsum (hsum s hs)
        have hstep : ∀ e : Fin d × Bool, torusPoint (n + 1) (z + latticeStep e)
            = torusPoint (n + 1) z + torusStep (n + 1) e := by
          intro e
          funext i
          simp only [torusPoint, latticeStep, torusStep, Pi.add_apply, Pi.single_apply,
            Int.cast_add]
          split_ifs <;> simp
        simp only [hstep]
        exact (hasDerivWithinAt_torusDisagreement (hp n) (h0 n) hs.1
          (torusPoint_ne_zero h (by omega))).mono Icc_subset_Ici_self
      refine (hT.sub hA).congr_deriv ?_
      unfold absorbedGen
      split_ifs
      · rw [sub_zero]
      rw [← mul_sub, ← sum_sub_distrib]
      exact congrArg _ (sum_congr rfl fun e _ => by simp only [hy]; ring)
  have hlim : Tendsto (fun n => y n t x) atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun n => 3 * ((4 * t) ^ (n - latticeNorm x) / (n - latticeNorm x) !)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (latticeNorm x)] with n hn
      rw [Real.norm_eq_abs]
      exact hbound n hn
    · have h := ((FloorSemiring.tendsto_pow_div_factorial_atTop (4 * t)).comp
        (tendsto_sub_atTop_nat (latticeNorm x))).const_mul 3
      rwa [mul_zero] at h
  have h := hlim.add_const (absorbedSolution d t x)
  rw [zero_add] at h
  exact h.congr fun n => by simp only [hy, sub_add_cancel]

/-- **In three and more dimensions the opinions coexist**: the probability `D_e/2` that two
neighbours disagree tends to `1/(2 G(0))`, where `G(0) = G_0(0)` is positive. -/
theorem tendsto_disagreement_neighbour (hd : 3 ≤ d) (e : Fin d × Bool) :
    0 < latticeGreen d 0 0 ∧ Tendsto (fun t => absorbedSolution d t (latticeStep e) / 2) atTop
      (𝓝 (1 / (2 * latticeGreen d 0 0))) := by
  have hI := integral_inv_one_sub_latticeSymbol_pos hd
  have hπ : (0 : ℝ) < (2 * π) ^ d := by positivity
  rw [latticeGreen_zero_zero]
  refine ⟨div_pos hI hπ, ?_⟩
  have h := (tendsto_absorbedSolution_neighbour hd e).div_const 2
  refine h.trans_eq ?_
  congr 1
  have := hI.ne'
  have := hπ.ne'
  field_simp

end PhysicsMath.StatisticalMechanics.OrderingDynamics
