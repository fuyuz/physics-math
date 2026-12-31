module

public import PhysicsMath.QuantumMechanics.Nonlocality.CHSH

/-!
# Monogamy of correlations

Three parties with two settings and two outcomes `±1` each. If no party's choice of setting changes
the statistics of the other two, then `CHSH(A, B) + CHSH(A, C) ≤ 4`: if `A` and `B` violate Bell's
inequality, `A` and `C` do not. No quantum mechanics is used, only no-signalling. The statistics of
a quantum state of three systems are no-signalling, as shown here.

## Physical assumptions
No-signalling between three parties (`IsTripartiteNoSignalling`, a property that describes the
statistics). For the quantum example, the composition postulate and the Born rule.

## Main definitions
- `TripartiteBehaviour`, `IsTripartiteNoSignalling`
- `marginalAB p`, `marginalAC p`: the statistics of two of the parties

## Main results
- `abs_chshAt_add_abs_chshAt_le_four`: **monogamy**, for all sixty-four pairs of the CHSH
  expressions
- `chsh_le_two_of_two_lt_chsh`: if `A` and `B` violate the inequality, `A` and `C` do not
- `isTripartiteNoSignalling_quantum`: quantum statistics of three parties are no-signalling

## References
- B. Toner, *Monogamy of non-local quantum correlations*, Proc. R. Soc. A 465, 59 (2009),
  doi 10.1098/rspa.2008.0149
-/

@[expose] public section

open scoped TensorProduct

namespace PhysicsMath.QuantumMechanics.Entanglement

open Foundations Composite MixedStates MixedStates.DensityOperator Nonlocality

/-- The probabilities `p a b c x y z` of the outcomes of three parties for the settings `x`, `y`,
`z`. -/
abbrev TripartiteBehaviour :=
  Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ

/-- **No-signalling between three parties**: for each pair of settings of two parties, their joint
statistics do not depend on the setting of the third. -/
structure IsTripartiteNoSignalling (p : TripartiteBehaviour) : Prop where
  /-- Probabilities are not negative. -/
  nonneg : ∀ a b c x y z, 0 ≤ p a b c x y z
  /-- Some triple of outcomes occurs. -/
  sum_eq_one : ∀ x y z, ∑ a, ∑ b, ∑ c, p a b c x y z = 1
  /-- The setting of the first party does not change the statistics of the other two. -/
  indep_fst : ∀ b c x x' y z, ∑ a, p a b c x y z = ∑ a, p a b c x' y z
  /-- The setting of the second party does not change the statistics of the other two. -/
  indep_snd : ∀ a c x y y' z, ∑ b, p a b c x y z = ∑ b, p a b c x y' z
  /-- The setting of the third party does not change the statistics of the other two. -/
  indep_thd : ∀ a b x y z z', ∑ c, p a b c x y z = ∑ c, p a b c x y z'

/-- The statistics of the first and the second party. By no-signalling the setting of the third
party does not matter; here it is `0`. -/
def marginalAB (p : TripartiteBehaviour) : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  fun a b x y => ∑ c, p a b c x y 0

/-- The statistics of the first and the third party. -/
def marginalAC (p : TripartiteBehaviour) : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  fun a c x z => ∑ b, p a b c x 0 z

variable {p : TripartiteBehaviour}

/-- The core of monogamy: `E(A₀(B + s C)) + E(A₁(B - s C)) ≤ 2`, with arbitrary signs. -/
private theorem sum_two_correlators_le (hp : IsTripartiteNoSignalling p) (y z : Fin 2)
    {s₀ s₁ t₀ t₁ : ℝ} (hs₀ : |s₀| = 1) (hs₁ : |s₁| = 1) (ht₀ : |t₀| = 1) (ht₁ : |t₁| = 1)
    (h : s₀ * s₁ = -(t₀ * t₁)) :
    s₀ * correlator (marginalAB p) 0 y + s₁ * correlator (marginalAB p) 1 y
      + t₀ * correlator (marginalAC p) 0 z + t₁ * correlator (marginalAC p) 1 z ≤ 2 := by
  have hAB : ∀ x, correlator (marginalAB p) x y
      = ∑ b, ∑ c, sign b * ∑ a, sign a * p a b c x y z := fun x => by
    have hz : ∀ a b, marginalAB p a b x y = ∑ c, p a b c x y z := fun a b =>
      hp.indep_thd a b x y 0 z
    simp only [correlator, hz, Fin.sum_univ_two]
    ring
  have hAC : ∀ x, correlator (marginalAC p) x z
      = ∑ b, ∑ c, sign c * ∑ a, sign a * p a b c x y z := fun x => by
    have hy : ∀ a c, marginalAC p a c x z = ∑ b, p a b c x y z := fun a c =>
      hp.indep_snd a c x 0 y z
    simp only [correlator, hy, Fin.sum_univ_two]
    ring
  set q : Fin 2 → Fin 2 → ℝ := fun b c => ∑ a, p a b c 0 y z with hq
  have hbound : ∀ (x : Fin 2) (u v : ℝ),
      (∑ b, ∑ c, (u * sign b + v * sign c) * ∑ a, sign a * p a b c x y z)
        ≤ ∑ b, ∑ c, |u * sign b + v * sign c| * q b c := fun x u v => by
    refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
    have hqx : q b c = ∑ a, p a b c x y z := hp.indep_fst b c 0 x y z
    have habs : |∑ a, sign a * p a b c x y z| ≤ q b c := by
      rw [hqx]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      have h1 : |sign a| = 1 := by fin_cases a <;> simp
      rw [abs_mul, h1, one_mul, abs_of_nonneg (hp.nonneg _ _ _ _ _ _)]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left habs (abs_nonneg _))
  have hsum : ∑ b, ∑ c, q b c = 1 := by
    rw [← hp.sum_eq_one 0 y z]
    simp only [q, Fin.sum_univ_two]
    ring
  have hle : ∀ b c : Fin 2,
      |s₀ * sign b + t₀ * sign c| + |s₁ * sign b + t₁ * sign c| ≤ 2 := fun b c => by
    have h1 : ∀ {w : ℝ}, |w| = 1 → w = 1 ∨ w = -1 := fun hw => (abs_eq zero_le_one).mp hw
    rcases h1 hs₀ with rfl | rfl <;> rcases h1 hs₁ with rfl | rfl <;>
      rcases h1 ht₀ with rfl | rfl <;> rcases h1 ht₁ with rfl | rfl <;>
      first
        | (exfalso; norm_num at h; done)
        | (fin_cases b <;> fin_cases c <;> norm_num)
  have hsplit : ∀ (x : Fin 2) (u v : ℝ),
      u * correlator (marginalAB p) x y + v * correlator (marginalAC p) x z
        = ∑ b, ∑ c, (u * sign b + v * sign c) * ∑ a, sign a * p a b c x y z := fun x u v => by
    rw [hAB, hAC]
    simp only [Fin.sum_univ_two]
    ring
  have h2 : ∑ b, ∑ c, (|s₀ * sign b + t₀ * sign c| + |s₁ * sign b + t₁ * sign c|) * q b c
      ≤ ∑ b, ∑ c, 2 * q b c := by
    refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
    refine mul_le_mul_of_nonneg_right (hle b c) ?_
    exact Finset.sum_nonneg fun a _ => hp.nonneg _ _ _ _ _ _
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum (a := (2 : ℝ)), hsum] at h2
  have h3 := add_le_add (hbound 0 s₀ t₀) (hbound 1 s₁ t₁)
  rw [← hsplit, ← hsplit] at h3
  linarith

/-- The CHSH expression with the sign `-1` at `(x', y')`, written out. -/
private theorem chshAt_eq_sum (q : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2)) (x' y' y : Fin 2) :
    chshAt q x' y' = ∑ x, (if x = x' ∧ y = y' then -1 else 1) * correlator q x y
      + ∑ x, (if x = x' ∧ y + 1 = y' then -1 else 1) * correlator q x (y + 1) := by
  have h : ∀ x, ∑ w, (if x = x' ∧ w = y' then (-1 : ℝ) else 1) * correlator q x w
      = (if x = x' ∧ y = y' then -1 else 1) * correlator q x y
        + (if x = x' ∧ y + 1 = y' then -1 else 1) * correlator q x (y + 1) := fun x => by
    have h01 : ∀ f : Fin 2 → ℝ, ∑ w, f w = f y + f (y + 1) := fun f => by
      fin_cases y <;> simp [Fin.sum_univ_two, add_comm]
    exact h01 _
  rw [chshAt, Finset.sum_congr rfl fun x _ => h x, Finset.sum_add_distrib]

/-- Monogamy without the absolute values, with overall signs `u` and `v`. -/
private theorem mul_chshAt_add_mul_chshAt_le (hp : IsTripartiteNoSignalling p)
    (x₁ y₁ x₂ y₂ : Fin 2) {u v : ℝ} (hu : |u| = 1) (hv : |v| = 1) :
    u * chshAt (marginalAB p) x₁ y₁ + v * chshAt (marginalAC p) x₂ y₂ ≤ 4 := by
  set s : Fin 2 → Fin 2 → ℝ := fun x y => if x = x₁ ∧ y = y₁ then -1 else 1 with hs
  set t : Fin 2 → Fin 2 → ℝ := fun x z => if x = x₂ ∧ z = y₂ then -1 else 1 with ht
  have habs : ∀ (P : Prop) [Decidable P], |(if P then (-1 : ℝ) else 1)| = 1 := fun P _ => by
    split <;> simp
  set σ : Fin 2 := if y₁ = y₂ then 1 else 0 with hσ
  have hpair : ∀ y, s 0 y * s 1 y = -(t 0 (y + σ) * t 1 (y + σ)) := by
    intro y
    simp only [s, t, σ]
    fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;> fin_cases y <;>
      simp
  have key : ∀ y, u * (s 0 y * correlator (marginalAB p) 0 y)
      + u * (s 1 y * correlator (marginalAB p) 1 y)
      + v * (t 0 (y + σ) * correlator (marginalAC p) 0 (y + σ))
      + v * (t 1 (y + σ) * correlator (marginalAC p) 1 (y + σ)) ≤ 2 := fun y => by
    have h1 : ∀ a b : ℝ, |a| = 1 → |b| = 1 → |a * b| = 1 := fun a b ha hb => by
      rw [abs_mul, ha, hb, one_mul]
    have h := sum_two_correlators_le hp y (y + σ) (h1 _ _ hu (habs _)) (h1 _ _ hu (habs _))
      (h1 _ _ hv (habs _)) (h1 _ _ hv (habs _)) (s₀ := u * s 0 y) (s₁ := u * s 1 y)
      (t₀ := v * t 0 (y + σ)) (t₁ := v * t 1 (y + σ)) (by
        have hu2 : u * u = 1 := by rw [← abs_mul_abs_self, hu, one_mul]
        have hv2 : v * v = 1 := by rw [← abs_mul_abs_self, hv, one_mul]
        rw [mul_mul_mul_comm, hu2, mul_mul_mul_comm v, hv2, one_mul, one_mul]
        exact hpair y)
    simpa only [mul_assoc] using h
  have hC : chshAt (marginalAC p) x₂ y₂
      = ∑ x, t x σ * correlator (marginalAC p) x σ
        + ∑ x, t x (1 + σ) * correlator (marginalAC p) x (1 + σ) := by
    rw [chshAt_eq_sum _ _ _ σ, add_comm 1 σ]
  have h0 := key 0
  have h1 := key 1
  rw [zero_add] at h0
  rw [chshAt_eq_sum (marginalAB p) x₁ y₁ 0, hC, zero_add]
  simp only [s, t, Fin.sum_univ_two] at h0 h1 ⊢
  linarith

/-- **Monogamy of correlations**: for no-signalling statistics of three parties the CHSH
expressions of `A` with `B` and of `A` with `C` add up, in modulus, to at most `4`, wherever the
minus signs are placed. -/
theorem abs_chshAt_add_abs_chshAt_le_four (hp : IsTripartiteNoSignalling p)
    (x₁ y₁ x₂ y₂ : Fin 2) :
    |chshAt (marginalAB p) x₁ y₁| + |chshAt (marginalAC p) x₂ y₂| ≤ 4 := by
  have h : ∀ w : ℝ, ∃ u : ℝ, |u| = 1 ∧ |w| = u * w := fun w => by
    rcases le_total 0 w with hw | hw
    · exact ⟨1, abs_one, by rw [abs_of_nonneg hw, one_mul]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos hw, neg_one_mul]⟩
  obtain ⟨u, hu, hu'⟩ := h (chshAt (marginalAB p) x₁ y₁)
  obtain ⟨v, hv, hv'⟩ := h (chshAt (marginalAC p) x₂ y₂)
  rw [hu', hv']
  exact mul_chshAt_add_mul_chshAt_le hp x₁ y₁ x₂ y₂ hu hv

/-- `CHSH(A, B) + CHSH(A, C) ≤ 4`. -/
theorem chsh_add_chsh_le_four (hp : IsTripartiteNoSignalling p) :
    chsh (marginalAB p) + chsh (marginalAC p) ≤ 4 := by
  rw [← chshAt_one_one, ← chshAt_one_one]
  exact (add_le_add (le_abs_self _) (le_abs_self _)).trans
    (abs_chshAt_add_abs_chshAt_le_four hp 1 1 1 1)

/-- **If `A` and `B` violate Bell's inequality, `A` and `C` do not.** -/
theorem chsh_le_two_of_two_lt_chsh (hp : IsTripartiteNoSignalling p)
    (h : 2 < chsh (marginalAB p)) : chsh (marginalAC p) < 2 := by
  linarith [chsh_add_chsh_le_four hp]

/-! ### Quantum statistics of three parties -/

variable {H₁ H₂ H₃ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [CompleteSpace H₂]
variable [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [FiniteDimensional ℂ H₃]
  [CompleteSpace H₃]

/-- The statistics of the measurements `M x`, `N y`, `R z` on the three parts of a system in the
state `ρ`, by the composition postulate and the Born rule. -/
noncomputable def quantumTripartite (ρ : DensityOperator (H₁ ⊗[ℂ] (H₂ ⊗[ℂ] H₃)))
    (M : Fin 2 → ProjectiveMeasurement H₁ (Fin 2))
    (N : Fin 2 → ProjectiveMeasurement H₂ (Fin 2))
    (R : Fin 2 → ProjectiveMeasurement H₃ (Fin 2)) : TripartiteBehaviour :=
  fun a b c x y z => ρ.expectation
    ((jointMeasurement (M x) (jointMeasurement (N y) (R z))).proj (a, (b, c)))

/-- **Quantum statistics of three parties are no-signalling.** -/
theorem isTripartiteNoSignalling_quantum (ρ : DensityOperator (H₁ ⊗[ℂ] (H₂ ⊗[ℂ] H₃)))
    (M : Fin 2 → ProjectiveMeasurement H₁ (Fin 2))
    (N : Fin 2 → ProjectiveMeasurement H₂ (Fin 2))
    (R : Fin 2 → ProjectiveMeasurement H₃ (Fin 2)) :
    IsTripartiteNoSignalling (quantumTripartite ρ M N R) := by
  have hproj : ∀ a b c x y z,
      (jointMeasurement (M x) (jointMeasurement (N y) (R z))).proj (a, (b, c))
        = TensorProduct.mapL ((M x).proj a) (TensorProduct.mapL ((N y).proj b) ((R z).proj c)) :=
    fun _ _ _ _ _ _ => rfl
  have hfst : ∀ b c x y z,
      ∑ a, quantumTripartite ρ M N R a b c x y z
        = ρ.expectation (((jointMeasurement (N y) (R z)).proj (b, c)).lTensor H₁) :=
    fun b c x y z => by
      simp only [quantumTripartite]
      rw [← expectation_sum,
        (isJointLocalMeasurement_jointMeasurement (M x)
          (jointMeasurement (N y) (R z))).sum_proj_fst]
  have hsnd : ∀ a c x y z,
      ∑ b, quantumTripartite ρ M N R a b c x y z = ρ.expectation
        (TensorProduct.mapL ((M x).proj a) (((R z).proj c).lTensor H₂)) := fun a c x y z => by
    simp only [quantumTripartite, hproj]
    rw [← expectation_sum]
    congr 1
    refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun u v => ?_)
    have h := DFunLike.congr_fun
      ((isJointLocalMeasurement_jointMeasurement (N y) (R z)).sum_proj_fst c) v
    simp only [_root_.sum_apply] at h
    simp only [ContinuousLinearMap.coe_coe, _root_.sum_apply, TensorProduct.mapL_tmul,
      ← TensorProduct.tmul_sum]
    exact congrArg _ h
  have hthd : ∀ a b x y z,
      ∑ c, quantumTripartite ρ M N R a b c x y z = ρ.expectation
        (TensorProduct.mapL ((M x).proj a) (((N y).proj b).rTensor H₃)) := fun a b x y z => by
    simp only [quantumTripartite, hproj]
    rw [← expectation_sum]
    congr 1
    refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun u v => ?_)
    have h := DFunLike.congr_fun
      ((isJointLocalMeasurement_jointMeasurement (N y) (R z)).sum_proj_snd b) v
    simp only [_root_.sum_apply] at h
    simp only [ContinuousLinearMap.coe_coe, _root_.sum_apply, TensorProduct.mapL_tmul,
      ← TensorProduct.tmul_sum]
    exact congrArg _ h
  refine ⟨fun a b c x y z => expectation_nonneg ρ
      ((ProjectiveMeasurement.isStarProjection _ _).nonneg), fun x y z => ?_,
    fun b c x x' y z => by rw [hfst, hfst], fun a c x y y' z => by rw [hsnd, hsnd],
    fun a b x y z z' => by rw [hthd, hthd]⟩
  have h := (jointMeasurement (M x) (jointMeasurement (N y) (R z))).sum_proj
  simp only [Fintype.sum_prod_type] at h
  simp only [quantumTripartite, ← expectation_sum, h, expectation_one]

end PhysicsMath.QuantumMechanics.Entanglement
