module

public import PhysicsMath.ParticlePhysics.Partons.SplittingExistence

/-!
# Quarks and gluons

A quark radiates a gluon (`q → q g`, rate `P(z)`, the gluon has the fraction `1 - z`), a gluon
splits into two gluons (`g → g g`, fractions `z` and `1 - z`, each pair counted once:
`½ · 2 C_A (z/(1-z) + (1-z)/z + z(1-z))`) or into a quark and an antiquark of one of `n_f`
flavours (`g → q q̄`, `T_F (z² + (1-z)²)`), `C_A = 3`, `T_F = ½`. The densities are momentum
weighted, `x q_i(x)`, `x q̄_i(x)` and `x g(x)` as finite measures on `[0, 1]`: the number of soft
gluons is infinite, their momentum is not. For test functions `f` (quarks and antiquarks) and `h`
(gluons), `C¹` on `[0, 1]`, the balance of gain and loss is

`d/dτ [∑ ∫ f_κ dQ_κ + ∫ h dG]`
`  = ∑ ∫ dQ_κ(y) ∫₀¹ P(z) (z f_κ(zy) + (1-z) h((1-z)y) - f_κ(y)) dz`
`  + ∫ dG(y) ∫₀¹ [½P_gg(z) (z h(zy) + (1-z) h((1-z)y) - h(y))`
`      + ∑_i T_F (z² + (1-z)²) (z f_i(zy) + (1-z) f̄_i((1-z)y) - h(y))] dz`.

Every branching conserves the momentum, so the total momentum is conserved without any further
condition.

## Physical assumptions
The rates of the branchings (inputs; only that of `q → q g` is derived from the amplitude, in
`SplittingAmplitude.lean`) and that they happen independently.

## Main definitions
- `gluonColour` (`C_A`), `quarkIndex` (`T_F`), `gluonPairRate`, `quarkPairRate`
- `quarkBranching`, `gluonBranching`
- `IsPartonEvolution nf Q G`: the equations, flavour by flavour
- `IsPairEvolution nf S G`: those of all quarks and antiquarks together and the gluons

## Main results
- `IsPartonEvolution.pair`: the sum over the flavours obeys the equations of the pair
- `IsPairEvolution.momentum_eq`: **the momentum is conserved**
- `isPartonEvolution_soft`: solutions exist (all momentum at `x = 0`)

## Not covered
The derivation of the rates of the gluon branchings, the existence of solutions with momentum at
`x > 0`, higher orders.

## References
- G. Altarelli, G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126, 298 (1977)
- D. J. Gross, F. Wilczek, *Asymptotically free gauge theories. II*, Phys. Rev. D 9, 980 (1974)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Partons

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
open scoped Topology NNReal ENNReal

/-- `C_A = 3` for three colours. -/
noncomputable def gluonColour : ℝ := 3

/-- `T_F = ½`. -/
noncomputable def quarkIndex : ℝ := 1 / 2

/-- `½ P_gg(z)`: the rate of `g → g g` with the fractions `z`, `1 - z`, each pair once. -/
noncomputable def gluonPairRate (z : ℝ) : ℝ :=
  gluonColour * (z / (1 - z) + (1 - z) / z + z * (1 - z))

/-- The rate `T_F (z² + (1-z)²)` of `g → q q̄` for one flavour, the quark with `z`. -/
noncomputable def quarkPairRate (z : ℝ) : ℝ := quarkIndex * (z ^ 2 + (1 - z) ^ 2)

/-- The balance of a quark: it goes over into a quark and a gluon. -/
noncomputable def quarkBranching (f h : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z in Ioo (0 : ℝ) 1,
    splittingKernel z * (z * f (z * y) + (1 - z) * h ((1 - z) * y) - f y)

/-- The balance of a gluon: it goes over into two gluons, or into a quark and an antiquark of one
of the flavours `i`, with the test functions `f i false` for quarks and `f i true` for
antiquarks. -/
noncomputable def gluonBranching {nf : ℕ} (f : Fin nf → Bool → ℝ → ℝ) (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z in Ioo (0 : ℝ) 1,
    (gluonPairRate z * (z * h (z * y) + (1 - z) * h ((1 - z) * y) - h y)
      + ∑ i, quarkPairRate z * (z * f i false (z * y) + (1 - z) * f i true ((1 - z) * y) - h y))

/-! ### The equations -/

/-- A family of finite measures on `[0, 1]`, one for each time. -/
structure IsDensityFamily (μ : ℝ → Measure ℝ) : Prop where
  /-- The momentum is finite. -/
  finite : ∀ τ, IsFiniteMeasure (μ τ)
  /-- The momentum fractions lie in `[0, 1]`. -/
  supported : ∀ τ, ∀ᵐ x ∂μ τ, x ∈ Icc (0 : ℝ) 1

/-- **The equations of evolution of quarks, antiquarks and gluons**: `Q i false τ` is the momentum
distribution of the quarks of flavour `i`, `Q i true τ` that of the antiquarks, `G τ` that of the
gluons. -/
structure IsPartonEvolution (nf : ℕ) (Q : Fin nf → Bool → ℝ → Measure ℝ) (G : ℝ → Measure ℝ) :
    Prop where
  /-- Quark distributions. -/
  quarks : ∀ i b, IsDensityFamily (Q i b)
  /-- Gluon distribution. -/
  gluons : IsDensityFamily G
  /-- The balance of gain and loss. -/
  evolves : ∀ (f : Fin nf → Bool → ℝ → ℝ) (h : ℝ → ℝ),
    (∀ i b, ContDiffOn ℝ 1 (f i b) (Icc 0 1)) → ContDiffOn ℝ 1 h (Icc 0 1) →
    ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt
      (fun τ => (∑ i, ∑ b, ∫ x, f i b x ∂Q i b τ) + ∫ x, h x ∂G τ)
      ((∑ i, ∑ b, ∫ x, quarkBranching (f i b) h x ∂Q i b τ) + ∫ x, gluonBranching f h x ∂G τ)
      (Ici 0) τ

/-- **The equations for the pair**: `S` is the momentum distribution of all quarks and antiquarks,
`G` that of the gluons. -/
structure IsPairEvolution (nf : ℕ) (S G : ℝ → Measure ℝ) : Prop where
  /-- Quarks and antiquarks. -/
  quarks : IsDensityFamily S
  /-- Gluons. -/
  gluons : IsDensityFamily G
  /-- The balance of gain and loss. -/
  evolves : ∀ f h : ℝ → ℝ, ContDiffOn ℝ 1 f (Icc 0 1) → ContDiffOn ℝ 1 h (Icc 0 1) →
    ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt
      (fun τ => (∫ x, f x ∂S τ) + ∫ x, h x ∂G τ)
      ((∫ x, quarkBranching f h x ∂S τ)
        + ∫ x, gluonBranching (fun (_ : Fin nf) _ => f) h x ∂G τ) (Ici 0) τ

/-! ### The integrals over `z` exist -/

private theorem mul_mem_unit_pair {z y : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    z * y ∈ Icc (0 : ℝ) 1 ∧ (1 - z) * y ∈ Icc (0 : ℝ) 1 := by
  have h1 : 0 ≤ 1 - z := sub_nonneg.2 hz.2.le
  have h2 : 1 - z ≤ 1 := sub_le_self _ hz.1.le
  exact ⟨⟨mul_nonneg hz.1.le hy.1, (mul_le_mul hz.2.le hy.2 hy.1 zero_le_one).trans_eq
    (one_mul 1)⟩, mul_nonneg h1 hy.1, (mul_le_mul h2 hy.2 hy.1 zero_le_one).trans_eq (one_mul 1)⟩

/-- On `[0, 1]` the balance of a quark only sees the values of the test functions there. -/
theorem quarkBranching_congr {f f' h h' : ℝ → ℝ} (hf : EqOn f f' (Icc 0 1))
    (hh : EqOn h h' (Icc 0 1)) : EqOn (quarkBranching f h) (quarkBranching f' h') (Icc 0 1) := by
  intro y hy
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  simp only [hf (mul_mem_unit_pair hz hy).1, hh (mul_mem_unit_pair hz hy).2, hf hy]

/-- The same for the balance of a gluon. -/
theorem gluonBranching_congr {nf : ℕ} {f f' : Fin nf → Bool → ℝ → ℝ} {h h' : ℝ → ℝ}
    (hf : ∀ i b, EqOn (f i b) (f' i b) (Icc 0 1)) (hh : EqOn h h' (Icc 0 1)) :
    EqOn (gluonBranching f h) (gluonBranching f' h') (Icc 0 1) := by
  intro y hy
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  simp only [hf _ _ (mul_mem_unit_pair hz hy).1, hf _ _ (mul_mem_unit_pair hz hy).2,
    hh (mul_mem_unit_pair hz hy).1, hh (mul_mem_unit_pair hz hy).2, hh hy]

/-- A continuous function on the square `[0,1]²` of `(z, y)` is bounded there. -/
private theorem exists_bound_unit {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    ∃ C, ∀ z ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |F z y| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hF.continuousOn
  exact ⟨C, fun z hz y hy => hC (z, y) ⟨hz, hy⟩⟩

private theorem continuousOn_setIntegral_unit {F : ℝ → ℝ → ℝ}
    (hm : ∀ y ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable (F y) (volume.restrict (Ioo 0 1)))
    {C : ℝ} (hb : ∀ y ∈ Icc (0 : ℝ) 1, ∀ z ∈ Ioo (0 : ℝ) 1, |F y z| ≤ C)
    (hc : ∀ z ∈ Ioo (0 : ℝ) 1, Continuous fun y => F y z) :
    (∀ y ∈ Icc (0 : ℝ) 1, IntegrableOn (F y) (Ioo 0 1)) ∧
      ContinuousOn (fun y => ∫ z in Ioo (0 : ℝ) 1, F y z) (Icc 0 1) := by
  have hb' : ∀ y ∈ Icc (0 : ℝ) 1, ∀ᵐ z ∂volume.restrict (Ioo (0 : ℝ) 1), ‖F y z‖ ≤ C :=
    fun y hy => by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact hb y hy z hz
  refine ⟨fun y hy => Integrable.of_bound (hm y hy) C (hb' y hy), ?_⟩
  refine continuousOn_of_dominated hm hb' (integrable_const C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact (hc z hz).continuousOn

/-- For Lipschitz test functions the balance of a quark is a convergent integral and continuous
on `[0, 1]`. -/
theorem quarkBranching_regular {f h : ℝ → ℝ} {K L : ℝ≥0} (hf : LipschitzWith K f)
    (hh : LipschitzWith L h) :
    (∀ y ∈ Icc (0 : ℝ) 1, IntegrableOn (fun z => splittingKernel z
        * (z * f (z * y) + (1 - z) * h ((1 - z) * y) - f y)) (Ioo 0 1)) ∧
      ContinuousOn (quarkBranching f h) (Icc 0 1) := by
  have hfc := hf.continuous
  have hhc := hh.continuous
  obtain ⟨B, hB⟩ := exists_bound_unit (F := fun z y => h ((1 - z) * y) - f y)
    (by simp only [Function.uncurry_def]; fun_prop)
  refine continuousOn_setIntegral_unit (C := 2 * colourFactor * (K + B))
    (fun y _ => ?_) (fun y hy z hz => ?_) (fun z _ => by fun_prop)
  · have h1 := measurable_splittingKernel
    have h2 := hfc.measurable
    have h3 := hhc.measurable
    exact (by fun_prop : Measurable _).aestronglyMeasurable
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  have hk : 0 ≤ splittingKernel z := by
    have := hz.1
    unfold splittingKernel colourFactor
    positivity
  have h2 : |f (z * y) - f y| ≤ K * (1 - z) := by
    have := hf.dist_le_mul (z * y) y
    rw [Real.dist_eq, Real.dist_eq] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ K.2)
    rw [show z * y - y = -((1 - z) * y) by ring, abs_neg, abs_mul, abs_of_pos h1,
      abs_of_nonneg hy.1]
    exact mul_le_of_le_one_right h1.le hy.2
  have h3 := hB z (Ioo_subset_Icc_self hz) y hy
  have e : z * f (z * y) + (1 - z) * h ((1 - z) * y) - f y
      = z * (f (z * y) - f y) + (1 - z) * (h ((1 - z) * y) - f y) := by ring
  have h4 : |z * f (z * y) + (1 - z) * h ((1 - z) * y) - f y| ≤ (1 - z) * (K + B) := by
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hz.1, abs_of_pos h1, mul_add]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left h3 h1.le)
    calc z * |f (z * y) - f y| ≤ 1 * (K * (1 - z)) :=
          mul_le_mul hz.2.le h2 (abs_nonneg _) zero_le_one
      _ = (1 - z) * K := by ring
  have hB0 : 0 ≤ (K : ℝ) + B := add_nonneg K.2 ((abs_nonneg _).trans h3)
  rw [abs_mul, abs_of_nonneg hk]
  refine (mul_le_mul_of_nonneg_left h4 hk).trans ?_
  have e2 : splittingKernel z * ((1 - z) * (K + B))
      = (1 + z ^ 2) * (colourFactor * (K + B)) := by
    unfold splittingKernel
    field_simp
  rw [e2, mul_assoc 2]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by unfold colourFactor; norm_num) hB0)
  have := pow_le_one₀ (n := 2) hz.1.le hz.2.le
  linarith

/-- The same for the balance of a gluon: at `z → 0` and `z → 1` the momentum of the soft gluon
suppresses the pole. -/
theorem gluonBranching_regular {nf : ℕ} {f : Fin nf → Bool → ℝ → ℝ} {h : ℝ → ℝ} {L : ℝ≥0}
    (hf : ∀ i b, Continuous (f i b)) (hh : LipschitzWith L h) :
    (∀ y ∈ Icc (0 : ℝ) 1, IntegrableOn (fun z => gluonPairRate z
        * (z * h (z * y) + (1 - z) * h ((1 - z) * y) - h y)
        + ∑ i, quarkPairRate z
          * (z * f i false (z * y) + (1 - z) * f i true ((1 - z) * y) - h y)) (Ioo 0 1)) ∧
      ContinuousOn (gluonBranching f h) (Icc 0 1) := by
  have hhc := hh.continuous
  obtain ⟨B, hB⟩ := exists_bound_unit (F := fun z y => ∑ i, quarkPairRate z
      * (z * f i false (z * y) + (1 - z) * f i true ((1 - z) * y) - h y))
    (by
      simp only [Function.uncurry_def, quarkPairRate]
      exact continuous_finsetSum _ fun i _ => by
        have h1 := hf i false
        have h2 := hf i true
        fun_prop)
  refine continuousOn_setIntegral_unit (C := 2 * L * (3 * gluonColour) + B)
    (fun y _ => ?_) (fun y hy z hz => ?_) (fun z _ => ?_)
  · have h1 : Measurable gluonPairRate := by
      unfold gluonPairRate
      fun_prop
    have h2 : Measurable quarkPairRate := by
      unfold quarkPairRate
      fun_prop
    have h3 := hhc.measurable
    have h4 := fun i b => (hf i b).measurable
    refine (Measurable.add (by fun_prop) ?_).aestronglyMeasurable
    exact Finset.measurable_fun_sum _ fun i _ => by
      have := h4 i false
      have := h4 i true
      fun_prop
  swap
  · refine Continuous.add (by fun_prop) (continuous_finsetSum _ fun i _ => ?_)
    have h1 := hf i false
    have h2 := hf i true
    fun_prop
  have h1 : 0 < 1 - z := sub_pos.2 hz.2
  have hz0 := hz.1
  have hL : ∀ a b : ℝ, |h a - h b| ≤ L * |a - b| := fun a b => by
    have := hh.dist_le_mul a b
    rwa [Real.dist_eq, Real.dist_eq] at this
  have h2 : |h (z * y) - h y| ≤ L * (1 - z) := by
    refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ L.2)
    rw [show z * y - y = -((1 - z) * y) by ring, abs_neg, abs_mul, abs_of_pos h1,
      abs_of_nonneg hy.1]
    exact mul_le_of_le_one_right h1.le hy.2
  have h3 : |h ((1 - z) * y) - h y| ≤ L * z := by
    refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ L.2)
    rw [show (1 - z) * y - y = -(z * y) by ring, abs_neg, abs_mul, abs_of_pos hz0,
      abs_of_nonneg hy.1]
    exact mul_le_of_le_one_right hz0.le hy.2
  have h4 : |z * h (z * y) + (1 - z) * h ((1 - z) * y) - h y| ≤ 2 * L * (z * (1 - z)) := by
    have e : z * h (z * y) + (1 - z) * h ((1 - z) * y) - h y
        = z * (h (z * y) - h y) + (1 - z) * (h ((1 - z) * y) - h y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hz0, abs_of_pos h1]
    refine (add_le_add (mul_le_mul_of_nonneg_left h2 hz0.le)
      (mul_le_mul_of_nonneg_left h3 h1.le)).trans_eq ?_
    ring
  have hg0 : 0 ≤ gluonPairRate z := by
    unfold gluonPairRate gluonColour
    positivity
  have hg : gluonPairRate z * (z * (1 - z)) ≤ 3 * gluonColour := by
    have e : gluonPairRate z * (z * (1 - z))
        = gluonColour * (z ^ 2 + (1 - z) ^ 2 + (z * (1 - z)) ^ 2) := by
      unfold gluonPairRate
      field_simp
    have a : z ^ 2 ≤ 1 := pow_le_one₀ hz0.le hz.2.le
    have b : (1 - z) ^ 2 ≤ 1 := pow_le_one₀ h1.le (by linarith)
    have c : (z * (1 - z)) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg hz0.le h1.le)
      ((mul_le_mul hz.2.le (by linarith) h1.le zero_le_one).trans_eq (one_mul 1))
    rw [e, mul_comm 3]
    exact mul_le_mul_of_nonneg_left (by linarith) (by unfold gluonColour; norm_num)
  refine (abs_add_le _ _).trans (add_le_add ?_ (hB z (Ioo_subset_Icc_self hz) y hy))
  rw [abs_mul, abs_of_nonneg hg0]
  refine (mul_le_mul_of_nonneg_left h4 hg0).trans ?_
  calc gluonPairRate z * (2 * L * (z * (1 - z)))
      = 2 * L * (gluonPairRate z * (z * (1 - z))) := by ring
    _ ≤ 2 * L * (3 * gluonColour) := mul_le_mul_of_nonneg_left hg (by positivity)

/-- The balances of `C¹` test functions are continuous on `[0, 1]`. -/
theorem continuousOn_branching {nf : ℕ} {f : Fin nf → Bool → ℝ → ℝ} {g h : ℝ → ℝ}
    (hf : ∀ i b, ContDiffOn ℝ 1 (f i b) (Icc 0 1)) (hg : ContDiffOn ℝ 1 g (Icc 0 1))
    (hh : ContDiffOn ℝ 1 h (Icc 0 1)) :
    ContinuousOn (quarkBranching g h) (Icc 0 1) ∧
      ContinuousOn (gluonBranching f h) (Icc 0 1) := by
  obtain ⟨G, K, hG, eG⟩ := exists_lipschitzWith_eqOn hg
  obtain ⟨H, L, hH, eH⟩ := exists_lipschitzWith_eqOn hh
  choose F M hF eF using fun i b => exists_lipschitzWith_eqOn (hf i b)
  exact ⟨(quarkBranching_regular hG hH).2.congr (quarkBranching_congr eG eH).symm,
    (gluonBranching_regular (fun i b => (hF i b).continuous) hH).2.congr
      (gluonBranching_congr eF eH).symm⟩

/-! ### The pair and the momentum -/

/-- **The sum over the flavours** of quarks and antiquarks obeys the equations of the pair. -/
theorem IsPartonEvolution.pair {nf : ℕ} {Q : Fin nf → Bool → ℝ → Measure ℝ} {G : ℝ → Measure ℝ}
    (h : IsPartonEvolution nf Q G) : IsPairEvolution nf (fun τ => ∑ i, ∑ b, Q i b τ) G := by
  have hfin : ∀ i b τ, IsFiniteMeasure (Q i b τ) := fun i b => (h.quarks i b).finite
  have hsum : ∀ (φ : ℝ → ℝ), ContinuousOn φ (Icc 0 1) → ∀ τ,
      ∫ x, φ x ∂(∑ i, ∑ b, Q i b τ) = ∑ i, ∑ b, ∫ x, φ x ∂Q i b τ := by
    intro φ hφ τ
    have hi : ∀ i b, Integrable φ (Q i b τ) := fun i b =>
      integrable_of_continuousOn_unit ((h.quarks i b).supported τ) hφ
    rw [integral_finsetSum_measure fun i _ => integrable_finsetSum_measure.2 fun b _ => hi i b]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum_measure fun b _ => hi i b
  refine ⟨⟨fun τ => inferInstance, fun τ => ?_⟩, h.gluons, fun f g hf hg τ hτ => ?_⟩
  · have hz : (∑ i, ∑ b, Q i b τ) (Icc (0 : ℝ) 1)ᶜ = 0 := by
      simp only [FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ =>
        mem_ae_iff.1 ((h.quarks i b).supported τ)
    exact mem_ae_iff.2 hz
  have hq := (continuousOn_branching (nf := nf) (f := fun _ _ => f) (fun _ _ => hf) hf hg).1
  simp only [hsum f hf.continuousOn, hsum _ hq]
  exact h.evolves (fun _ _ => f) g (fun _ _ => hf) hg τ hτ

/-- **The momentum is conserved**: every branching conserves it. -/
theorem IsPairEvolution.momentum_eq {nf : ℕ} {S G : ℝ → Measure ℝ} (h : IsPairEvolution nf S G)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (S τ).real univ + (G τ).real univ = (S 0).real univ + (G 0).real univ := by
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t => (S t).real univ + (G t).real univ)
      (-0 * ((S t).real univ + (G t).real univ)) (Ici 0) t := by
    intro t ht
    have h1 := h.evolves (fun _ => 1) (fun _ => 1) contDiffOn_const contDiffOn_const t ht
    have e1 : quarkBranching (fun _ => 1) (fun _ => 1) = fun _ => 0 := by
      funext y
      simp [quarkBranching]
    have e2 : gluonBranching (fun (_ : Fin nf) _ _ => (1 : ℝ)) (fun _ => 1) = fun _ => 0 := by
      funext y
      simp [gluonBranching]
    simpa [e1, e2] using h1
  rw [eq_mul_exp_neg_of_hasDerivWithinAt hd hτ, neg_zero, zero_mul, exp_zero, mul_one]

/-! ### A solution -/

/-- The momentum of the quarks in the solution with all momentum at `x = 0`. -/
noncomputable def softQuarkMomentum (nf : ℕ) (s₀ g₀ τ : ℝ) : ℝ :=
  3 * nf * (s₀ + g₀) / (16 + 3 * nf)
    + (s₀ - 3 * nf * (s₀ + g₀) / (16 + 3 * nf)) * exp (-(16 / 9 + nf / 3) * τ)

private theorem softQuarkMomentum_mem {nf : ℕ} {s₀ g₀ τ : ℝ} (hs : 0 ≤ s₀) (hg : 0 ≤ g₀)
    (hτ : 0 ≤ τ) :
    0 ≤ softQuarkMomentum nf s₀ g₀ τ ∧ softQuarkMomentum nf s₀ g₀ τ ≤ s₀ + g₀ := by
  set E := exp (-(16 / 9 + (nf : ℝ) / 3) * τ) with hE
  have hE0 : 0 < E := exp_pos _
  have hE1 : E ≤ 1 := by
    rw [hE, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) hτ
  set c := 3 * (nf : ℝ) * (s₀ + g₀) / (16 + 3 * nf) with hc
  have hc0 : 0 ≤ c := by
    rw [hc]
    positivity
  have hcM : c ≤ s₀ + g₀ := by
    rw [hc, div_le_iff₀ (by positivity)]
    nlinarith
  have e : softQuarkMomentum nf s₀ g₀ τ = c * (1 - E) + s₀ * E := by
    simp only [softQuarkMomentum, ← hc, ← hE]
    ring
  rw [e]
  have h1 : 0 ≤ 1 - E := sub_nonneg.2 hE1
  refine ⟨add_nonneg (mul_nonneg hc0 h1) (mul_nonneg hs hE0.le), ?_⟩
  calc c * (1 - E) + s₀ * E ≤ (s₀ + g₀) * (1 - E) + (s₀ + g₀) * E :=
        add_le_add (mul_le_mul_of_nonneg_right hcM h1)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hg) hE0.le)
    _ = s₀ + g₀ := by ring

private theorem integral_splitting_soft (a b : ℝ) :
    ∫ z in Ioo (0 : ℝ) 1, splittingKernel z * (z * a + (1 - z) * b - a)
      = 16 / 9 * (b - a) := by
  have h : ∫ z in Ioo (0 : ℝ) 1, splittingKernel z * (z * a + (1 - z) * b - a)
      = ∫ z in Ioo (0 : ℝ) 1, colourFactor * (b - a) * (1 + z ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
    have : 1 - z ≠ 0 := (sub_pos.2 hz.2).ne'
    simp only [splittingKernel]
    field_simp
    ring
  rw [h, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add (by simp)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow]
  norm_num [colourFactor]
  ring

private theorem integral_quarkPair_soft (a b c : ℝ) :
    ∫ z in Ioo (0 : ℝ) 1, quarkPairRate z * (z * a + (1 - z) * b - c)
      = (a + b) / 6 - c / 3 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have e : ∀ z : ℝ, quarkPairRate z * (z * a + (1 - z) * b - c)
      = (b - c) / 2 + (a / 2 - 3 * b / 2 + c) * z + (-a + 2 * b - c) * z ^ 2
        + (a - b) * z ^ 3 := fun z => by
    unfold quarkPairRate quarkIndex
    ring
  simp only [e]
  set k₀ := (b - c) / 2 with h₀
  set k₁ := a / 2 - 3 * b / 2 + c with h₁
  set k₂ := -a + 2 * b - c with h₂
  set k₃ := a - b with h₃
  have hd : ∀ z : ℝ, HasDerivAt (fun z => k₀ * z + k₁ * z ^ 2 / 2 + k₂ * z ^ 3 / 3
      + k₃ * z ^ 4 / 4) (k₀ + k₁ * z + k₂ * z ^ 2 + k₃ * z ^ 3) z := fun z => by
    have := (((hasDerivAt_id z).const_mul k₀).add (((hasDerivAt_pow 2 z).const_mul k₁).div_const 2)
      |>.add (((hasDerivAt_pow 3 z).const_mul k₂).div_const 3)
      |>.add (((hasDerivAt_pow 4 z).const_mul k₃).div_const 4))
    refine this.congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    (Continuous.intervalIntegrable (by fun_prop) _ _), h₀, h₁, h₂, h₃]
  ring

/-- **The equations have solutions**: all momentum at `x = 0`, shared between quarks and gluons
in any way at the start. -/
theorem isPartonEvolution_soft {nf : ℕ} (hnf : 0 < nf) {s₀ g₀ : ℝ} (hs : 0 ≤ s₀)
    (hg : 0 ≤ g₀) :
    IsPartonEvolution nf
      (fun _ _ τ => ENNReal.ofReal (softQuarkMomentum nf s₀ g₀ (max τ 0) / (2 * nf))
        • Measure.dirac 0)
      (fun τ => ENNReal.ofReal (s₀ + g₀ - softQuarkMomentum nf s₀ g₀ (max τ 0))
        • Measure.dirac 0) := by
  have hfam : ∀ c : ℝ → ℝ, IsDensityFamily fun τ => ENNReal.ofReal (c τ) • Measure.dirac 0 :=
    fun c => ⟨fun τ => Measure.smul_finite _ ENNReal.ofReal_ne_top, fun τ =>
      Measure.ae_smul_measure (by
        rw [ae_dirac_iff (p := fun x => x ∈ Icc (0 : ℝ) 1) measurableSet_Icc]
        exact left_mem_Icc.2 zero_le_one) _⟩
  refine ⟨fun _ _ => hfam _, hfam _, fun f h _ _ τ hτ => ?_⟩
  have hn : (nf : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hnf.ne'
  set s := softQuarkMomentum nf s₀ g₀ with hsdef
  have hmem : ∀ t : ℝ, 0 ≤ t → 0 ≤ s t ∧ s t ≤ s₀ + g₀ := fun t ht =>
    softQuarkMomentum_mem hs hg ht
  have hint : ∀ (c : ℝ) (φ : ℝ → ℝ), 0 ≤ c →
      ∫ x, φ x ∂(ENNReal.ofReal c • Measure.dirac (0 : ℝ)) = c * φ 0 := fun c φ hc => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hc, smul_eq_mul]
  set F := ∑ i, ∑ b, f i b 0 with hF
  have hq : ∀ i b, quarkBranching (f i b) h 0 = 16 / 9 * (h 0 - f i b 0) := fun i b => by
    simp only [quarkBranching, mul_zero]
    exact integral_splitting_soft _ _
  have hgl : gluonBranching f h 0 = ∑ i, ((f i false 0 + f i true 0) / 6 - h 0 / 3) := by
    have e : ∀ z : ℝ, gluonPairRate z * (z * h 0 + (1 - z) * h 0 - h 0) = 0 := fun z => by
      ring
    simp only [gluonBranching, mul_zero, e, zero_add]
    rw [integral_finsetSum _ fun i _ => ?_]
    · exact Finset.sum_congr rfl fun i _ => integral_quarkPair_soft _ _ _
    refine (Continuous.continuousOn ?_).integrableOn_compact (μ := volume)
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) |>.mono_set Ioo_subset_Icc_self
    unfold quarkPairRate
    fun_prop
  have hL : ∀ t : ℝ, 0 ≤ t →
      (∑ i, ∑ b, ∫ x, f i b x ∂(ENNReal.ofReal (s (max t 0) / (2 * nf)) • Measure.dirac 0))
        + ∫ x, h x ∂(ENNReal.ofReal (s₀ + g₀ - s (max t 0)) • Measure.dirac 0)
      = s t / (2 * nf) * F + (s₀ + g₀ - s t) * h 0 := by
    intro t ht
    have h1 := hmem t ht
    rw [max_eq_left ht]
    simp only [hint _ _ (div_nonneg h1.1 (by positivity : (0 : ℝ) ≤ 2 * nf)),
      hint _ _ (sub_nonneg.2 h1.2), ← Finset.mul_sum, ← hF]
  have hR : (∑ i, ∑ b, ∫ x, quarkBranching (f i b) h x
          ∂(ENNReal.ofReal (s (max τ 0) / (2 * nf)) • Measure.dirac 0))
        + ∫ x, gluonBranching f h x ∂(ENNReal.ofReal (s₀ + g₀ - s (max τ 0)) • Measure.dirac 0)
      = s τ / (2 * nf) * (16 / 9 * (2 * nf * h 0 - F))
        + (s₀ + g₀ - s τ) * (F / 6 - nf * h 0 / 3) := by
    have h1 := hmem τ hτ
    have e1 : ∑ i, ∑ b, (h 0 - f i b 0) = 2 * nf * h 0 - F := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, ← hF]
      push_cast
      ring
    have e2 : ∑ i, ((f i false 0 + f i true 0) / 6 - h 0 / 3) = F / 6 - nf * h 0 / 3 := by
      have : F = ∑ i, (f i false 0 + f i true 0) := by
        rw [hF]
        exact Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_bool, add_comm]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← this, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]
    rw [max_eq_left hτ]
    simp only [hint _ _ (div_nonneg h1.1 (by positivity : (0 : ℝ) ≤ 2 * nf)),
      hint _ _ (sub_nonneg.2 h1.2), hq, hgl, ← Finset.mul_sum, e1, e2]
  have hd : HasDerivAt s (-(16 / 9 + (nf : ℝ) / 3)
      * (s τ - 3 * nf * (s₀ + g₀) / (16 + 3 * nf))) τ := by
    rw [hsdef]
    unfold softQuarkMomentum
    have := (((hasDerivAt_id τ).const_mul (-(16 / 9 + (nf : ℝ) / 3))).exp.const_mul
      (s₀ - 3 * nf * (s₀ + g₀) / (16 + 3 * nf))).const_add (3 * nf * (s₀ + g₀) / (16 + 3 * nf))
    refine this.congr_deriv ?_
    simp only [id]
    ring
  have htot := ((hd.div_const (2 * (nf : ℝ))).mul_const F).add
    ((hd.const_sub (s₀ + g₀)).mul_const (h 0))
  rw [hR]
  refine (htot.hasDerivWithinAt.congr_of_mem (fun t ht => ?_) hτ).congr_deriv ?_
  · exact hL t ht
  have : (16 : ℝ) + 3 * nf ≠ 0 := by positivity
  field_simp
  ring

end PhysicsMath.ParticlePhysics.Partons
