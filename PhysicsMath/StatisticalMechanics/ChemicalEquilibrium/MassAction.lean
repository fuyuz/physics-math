module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PhysicsMath.StatisticalMechanics.ChemicalEquilibrium.IdealSpecies

/-!
# The law of mass action

Species `i` of an ideal mixture in the volume `V` take part in one reaction with the
stoichiometric coefficients `ν i`: at the extent `ξ` there are `N i = N⁰ i + ν i ξ` particles.
The free energy at temperature `T` is
`F(ξ) = ∑ N i (T log (N i c i/V) - T + ε i)`, with `c i = λ i³/g i`. On the interval on which no
number is negative it is strictly convex and has exactly one minimum, which lies in the interior
and is the only point with `∏ n i ^ ν i = K(T)`, `n i = N i/V`; equivalently `∑ ν i μ i = 0`.

Units with `k_B = 1`.

## Physical assumptions
- Equilibrium at fixed temperature and volume is the minimum of the free energy
  (`Thermodynamics/`), and the free energy of an ideal mixture is the sum of those of its species.

## Inputs
The free energy of a species is `-T log Z_N` of the classical ideal gas with `g` internal states
of energy `ε` (`IdealSpecies.lean`), `Z_N = (gV)^N e^{-Nε/T}/(N! λ^{3N})`, with Stirling's
approximation `log N! = N log N - N`. One reaction, ideal gases.

## Main definitions
- `particleCount`, `extentSet`, `mixtureFreeEnergy`, `chemicalPotential`
- `reactionQuotient`, `massActionConstant`

## Main results
- `strictConvexOn_mixtureFreeEnergy`
- `existsUnique_isMinOn_mixtureFreeEnergy`
- `particleCount_pos_of_isMinOn`: the minimum is in the interior
- `reactionQuotient_eq_massActionConstant_iff`: the **law of mass action**
- `sum_mul_chemicalPotential_eq_zero_iff`: `∑ ν i μ i = 0`
- `hasDerivAt_log_massActionConstant`: **van 't Hoff's equation** `d log K/dT = ΔU/T²`
- `extent_lt_extent_of_heating`

## Not covered
Several reactions, interacting species, the approach to equilibrium.

## References
- L. D. Landau, E. M. Lifshitz, *Statistical Physics*, §101–§103
-/

@[expose] public section

open Real Set Filter PhysicsMath.StatisticalMechanics.IdealGases
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.ChemicalEquilibrium

variable {ι : Type*} [Fintype ι] {N0 c ε : ι → ℝ} {ν : ι → ℤ} {T V ξ : ℝ}

/-- The number `N⁰ i + ν i ξ` of particles of the species `i` at the extent `ξ` of the
reaction. -/
def particleCount (N0 : ι → ℝ) (ν : ι → ℤ) (i : ι) (ξ : ℝ) : ℝ := N0 i + ν i * ξ

/-- The extents at which no number of particles is negative. -/
def extentSet (N0 : ι → ℝ) (ν : ι → ℤ) : Set ℝ := {ξ | ∀ i, 0 ≤ particleCount N0 ν i ξ}

/-- The free energy `∑ N i (T log (N i c i/V) - T + ε i)` of the mixture, with `c i = λ i³/g i`. -/
noncomputable def mixtureFreeEnergy (N0 c ε : ι → ℝ) (ν : ι → ℤ) (T V ξ : ℝ) : ℝ :=
  ∑ i, particleCount N0 ν i ξ
    * (T * log (particleCount N0 ν i ξ * c i / V) - T + ε i)

/-- The **chemical potential** `μ i = T log (n i λ i³/g i) + ε i` of the species `i`. -/
noncomputable def chemicalPotential (N0 c ε : ι → ℝ) (ν : ι → ℤ) (T V : ℝ) (i : ι) (ξ : ℝ) : ℝ :=
  T * log (particleCount N0 ν i ξ * c i / V) + ε i

/-- The product `∏ n i ^ ν i` of the densities. -/
noncomputable def reactionQuotient (N0 : ι → ℝ) (ν : ι → ℤ) (V ξ : ℝ) : ℝ :=
  ∏ i, (particleCount N0 ν i ξ / V) ^ ν i

/-- The **equilibrium constant** `K(T) = ∏ (g i/λ i³) ^ ν i e^{-∑ ν i ε i/T}`. -/
noncomputable def massActionConstant (c ε : ι → ℝ) (ν : ι → ℤ) (T : ℝ) : ℝ :=
  (∏ i, (c i)⁻¹ ^ ν i) * exp (-(∑ i, ν i * ε i) / T)

theorem massActionConstant_pos (hc : ∀ i, 0 < c i) : 0 < massActionConstant c ε ν T :=
  mul_pos (Finset.prod_pos fun i _ => zpow_pos (inv_pos.2 (hc i)) _) (exp_pos _)

omit [Fintype ι] in
theorem particleCount_combo (N0 : ι → ℝ) (ν : ι → ℤ) (i : ι) {a b : ℝ} (hab : a + b = 1)
    (x y : ℝ) : particleCount N0 ν i (a * x + b * y)
      = a * particleCount N0 ν i x + b * particleCount N0 ν i y := by
  obtain rfl : b = 1 - a := by linarith
  simp only [particleCount]
  ring

omit [Fintype ι] in
theorem convex_extentSet : Convex ℝ (extentSet N0 ν) := by
  intro x hx y hy a b ha hb hab i
  rw [smul_eq_mul, smul_eq_mul, particleCount_combo N0 ν i hab]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

omit [Fintype ι] in
theorem hasDerivAt_particleCount (N0 : ι → ℝ) (ν : ι → ℤ) (i : ι) (ξ : ℝ) :
    HasDerivAt (particleCount N0 ν i) (ν i) ξ := by
  unfold particleCount
  exact (((hasDerivAt_id ξ).const_mul (ν i : ℝ)).const_add (N0 i)).congr_deriv (mul_one _)

/-- The free energy of one species, split into `T n log n` and a linear term. -/
private theorem term_eq {n c V : ℝ} (hc : 0 < c) (hV : 0 < V) (T ε : ℝ) :
    n * (T * log (n * c / V) - T + ε) = T * (n * log n) + n * (T * log (c / V) - T + ε) := by
  rcases eq_or_ne n 0 with h | h
  · simp [h]
  rw [mul_div_assoc, log_mul h (div_pos hc hV).ne']
  ring

theorem continuous_mixtureFreeEnergy (hc : ∀ i, 0 < c i) (hV : 0 < V) :
    Continuous (mixtureFreeEnergy N0 c ε ν T V) := by
  unfold mixtureFreeEnergy
  refine continuous_finsetSum _ fun i _ => ?_
  simp only [term_eq (hc i) hV]
  have h : Continuous (particleCount N0 ν i) := by
    unfold particleCount
    fun_prop
  exact ((continuous_mul_log.comp h).const_mul T).add (h.mul_const _)

/-- **The free energy is strictly convex** in the extent of the reaction. -/
theorem strictConvexOn_mixtureFreeEnergy [Nonempty ι] (hc : ∀ i, 0 < c i) (hν : ∀ i, ν i ≠ 0)
    (hT : 0 < T) (hV : 0 < V) :
    StrictConvexOn ℝ (extentSet N0 ν) (mixtureFreeEnergy N0 c ε ν T V) := by
  refine ⟨convex_extentSet, fun x hx y hy hxy a b ha hb hab => ?_⟩
  simp only [mixtureFreeEnergy, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
  have hne : particleCount N0 ν i x ≠ particleCount N0 ν i y := fun h =>
    hxy (mul_left_cancel₀ (Int.cast_ne_zero.2 (hν i)) (add_left_cancel h))
  have h := strictConvexOn_mul_log.2 (hx i) (hy i) hne ha hb hab
  simp only [smul_eq_mul] at h
  simp only [term_eq (hc i) hV, particleCount_combo N0 ν i hab]
  have := mul_lt_mul_of_pos_left h hT
  linarith

omit [Fintype ι] in
theorem isCompact_extentSet (hpos : ∃ i, 0 < ν i) (hneg : ∃ i, ν i < 0) :
    IsCompact (extentSet N0 ν) := by
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj⟩ := hneg
  have hi' : (0 : ℝ) < ν i := Int.cast_pos.2 hi
  have hj' : (ν j : ℝ) < 0 := Int.cast_lt_zero.2 hj
  refine (isCompact_Icc (a := -N0 i / ν i) (b := N0 j / -ν j)).of_isClosed_subset ?_ ?_
  · rw [extentSet, Set.ofPred_forall]
    refine isClosed_iInter fun k => isClosed_le continuous_const ?_
    unfold particleCount
    fun_prop
  · intro x hx
    have h1 := hx i
    have h2 := hx j
    rw [particleCount] at h1 h2
    constructor
    · rw [div_le_iff₀ hi']
      linarith
    · rw [le_div_iff₀ (neg_pos.2 hj')]
      linarith

/-- The derivative of the free energy where all species are present: `F' = ∑ ν i μ i`. -/
theorem hasDerivAt_mixtureFreeEnergy (hc : ∀ i, 0 < c i) (hV : 0 < V)
    (hξ : ∀ i, 0 < particleCount N0 ν i ξ) :
    HasDerivAt (mixtureFreeEnergy N0 c ε ν T V)
      (∑ i, ν i * chemicalPotential N0 c ε ν T V i ξ) ξ := by
  unfold mixtureFreeEnergy
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hn := hasDerivAt_particleCount N0 ν i ξ
  have h0 : particleCount N0 ν i ξ * c i / V ≠ 0 := (div_pos (mul_pos (hξ i) (hc i)) hV).ne'
  have hl := ((hn.mul_const (c i)).div_const V).log h0
  refine (hn.fun_mul (((hl.const_mul T).sub_const T).add_const (ε i))).congr_deriv ?_
  have h1 := (hξ i).ne'
  have h2 := (hc i).ne'
  have h3 := hV.ne'
  rw [chemicalPotential]
  field_simp
  ring

/-- **The minimum lies in the interior**: if the reaction can proceed at all, every species is
present in equilibrium. -/
theorem particleCount_pos_of_isMinOn (hc : ∀ i, 0 < c i) (hν : ∀ i, ν i ≠ 0) (hT : 0 < T)
    (hV : 0 < V) (hnt : (extentSet N0 ν).Nontrivial) (hξ : ξ ∈ extentSet N0 ν)
    (hmin : IsMinOn (mixtureFreeEnergy N0 c ε ν T V) (extentSet N0 ν) ξ) (i : ι) :
    0 < particleCount N0 ν i ξ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  set m := (1 / 2 : ℝ) * x + (1 / 2) * y with hm
  have hmpos : ∀ k, 0 < particleCount N0 ν k m := fun k => by
    rw [hm, particleCount_combo N0 ν k (by norm_num)]
    have hne : particleCount N0 ν k x ≠ particleCount N0 ν k y := fun h =>
      hxy (mul_left_cancel₀ (Int.cast_ne_zero.2 (hν k)) (add_left_cancel h))
    have h1 := hx k
    have h2 := hy k
    rcases lt_or_gt_of_ne hne with h | h <;> linarith
  have hmS : m ∈ extentSet N0 ν := fun k => (hmpos k).le
  by_contra hcon
  have hi0 : particleCount N0 ν i ξ = 0 := le_antisymm (not_lt.1 hcon) (hξ i)
  -- the free energy along the segment from `ξ` to `m`
  set γ : ℝ → ℝ := fun t => (1 - t) * ξ + t * m with hγ
  have hcount : ∀ k t, particleCount N0 ν k (γ t)
      = (1 - t) * particleCount N0 ν k ξ + t * particleCount N0 ν k m := fun k t =>
    particleCount_combo N0 ν k (sub_add_cancel 1 t) ξ m
  have hpos : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ k, 0 < particleCount N0 ν k (γ t) := fun t ht k => by
    rw [hcount]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) (hξ k))
      (mul_pos ht.1 (hmpos k))
  set D : ℝ → ℝ := fun t => ∑ k, (particleCount N0 ν k m - particleCount N0 ν k ξ)
    * chemicalPotential N0 c ε ν T V k (γ t) with hD
  have hder : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => mixtureFreeEnergy N0 c ε ν T V (γ t)) (D t) t := fun t ht => by
    have hγd : HasDerivAt γ (m - ξ) t :=
      ((((hasDerivAt_id t).const_sub 1).mul_const ξ).add ((hasDerivAt_id t).mul_const m))
        |>.congr_deriv (by ring)
    refine ((hasDerivAt_mixtureFreeEnergy hc hV (hpos t ht)).comp t hγd).congr_deriv ?_
    rw [hD, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [particleCount]
    ring
  -- its derivative tends to `-∞` at the start
  have htend : ∀ k, Tendsto (fun t => particleCount N0 ν k (γ t) * c k / V) (𝓝[>] 0)
      (𝓝 (particleCount N0 ν k ξ * c k / V)) := fun k => by
    have h : Continuous fun t => particleCount N0 ν k (γ t) * c k / V := by
      unfold particleCount
      fun_prop
    have h0 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [hγ] using h0
  have hbot : ∀ k, particleCount N0 ν k ξ = 0 → Tendsto (fun t =>
      (particleCount N0 ν k m - particleCount N0 ν k ξ)
        * chemicalPotential N0 c ε ν T V k (γ t)) (𝓝[>] 0) atBot := fun k hk => by
    rw [hk, sub_zero]
    have h1 : Tendsto (fun t => particleCount N0 ν k (γ t) * c k / V) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa [hk] using htend k, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      exact div_pos (mul_pos (hpos t ht k) (hc k)) hV
    exact (tendsto_atBot_add_const_right _ (ε k)
      ((tendsto_log_nhdsGT_zero.comp h1).const_mul_atBot hT)).const_mul_atBot (hmpos k)
  classical
  have hD0 : Tendsto D (𝓝[>] 0) atBot := by
    set f : ι → ℝ → ℝ := fun k t => (particleCount N0 ν k m - particleCount N0 ν k ξ)
      * chemicalPotential N0 c ε ν T V k (γ t) with hf
    set g : ι → ℝ → ℝ := fun k t => if particleCount N0 ν k ξ = 0 then 0 else f k t with hg
    have hg' : ∀ k, ∃ l, Tendsto (g k) (𝓝[>] 0) (𝓝 l) := fun k => by
      by_cases hk : particleCount N0 ν k ξ = 0
      · exact ⟨0, by simp [hg, hk]⟩
      have h0 : particleCount N0 ν k ξ * c k / V ≠ 0 :=
        (div_pos (mul_pos (lt_of_le_of_ne (hξ k) (Ne.symm hk)) (hc k)) hV).ne'
      refine ⟨(particleCount N0 ν k m - particleCount N0 ν k ξ)
        * (T * log (particleCount N0 ν k ξ * c k / V) + ε k), ?_⟩
      simp only [hg, hk, ite_false, hf, chemicalPotential]
      exact ((((htend k).log h0).const_mul T).add_const _).const_mul _
    choose l hl using hg'
    have hsum : Tendsto (fun t => f i t + ∑ k, g k t) (𝓝[>] 0) atBot :=
      (hbot i hi0).atBot_add (tendsto_finsetSum _ fun k _ => hl k)
    refine tendsto_atBot.2 fun b => ?_
    have hfin : ∀ᶠ t in 𝓝[>] (0 : ℝ), D t ≤ f i t + ∑ k, g k t := ?_
    · filter_upwards [hfin, tendsto_atBot.1 hsum b] with t h1 h2 using h1.trans h2
    have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, particleCount N0 ν k ξ = 0 → f k t ≤ 0 := by
      refine eventually_all.2 fun k => ?_
      by_cases hk : particleCount N0 ν k ξ = 0
      · exact ((hbot k hk).eventually_le_atBot 0).mono fun t ht _ => ht
      · exact Eventually.of_forall fun t h => absurd h hk
    filter_upwards [hle] with t ht
    have h1 : D t = ∑ k, f k t := by simp only [hD, hf]
    have h2 : ∀ k, f k t - g k t ≤ if k = i then f i t else 0 := fun k => by
      by_cases hk : particleCount N0 ν k ξ = 0
      · have h3 : g k t = 0 := by simp [hg, hk]
        rw [h3, sub_zero]
        split_ifs with h
        · rw [h]
        · exact ht k hk
      · have h3 : g k t = f k t := by simp [hg, hk]
        have h4 : k ≠ i := fun h => hk (h ▸ hi0)
        rw [h3, sub_self, ite_eq_right h4]
    have h5 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h2 k
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i,
      ite_eq_left (Finset.mem_univ i)] at h5
    rw [h1]
    linarith
  obtain ⟨δ, hδ, hneg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hD0.eventually_lt_atBot 0)
  have hδ0 : (0 : ℝ) < δ := hδ
  set τ := min δ 1 / 2 with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ < 1 := by linarith [min_le_right δ 1]
  have hτδ : τ < δ := by linarith [min_le_left δ 1]
  have hcont : Continuous fun t => mixtureFreeEnergy N0 c ε ν T V (γ t) :=
    (continuous_mixtureFreeEnergy hc hV).comp (by fun_prop)
  have hanti : StrictAntiOn (fun t => mixtureFreeEnergy N0 c ε ν T V (γ t)) (Icc 0 τ) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := D) (convex_Icc _ _) hcont.continuousOn
      (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Icc] at ht
      exact (hder t ⟨ht.1, ht.2.trans hτ1⟩).hasDerivWithinAt
    · rw [interior_Icc] at ht
      exact hneg ⟨ht.1, ht.2.trans hτδ⟩
  have h1 := hanti (left_mem_Icc.2 hτ0.le) (right_mem_Icc.2 hτ0.le) hτ0
  have h2 : γ 0 = ξ := by simp [hγ]
  have h3 : γ τ ∈ extentSet N0 ν := by
    have := convex_extentSet hξ hmS (a := 1 - τ) (b := τ) (by linarith) hτ0.le (by ring)
    simpa [hγ, smul_eq_mul] using this
  have h4 := isMinOn_iff.1 hmin _ h3
  simp only [h2] at h1
  linarith

/-- **The free energy has exactly one minimum** on the interval of the possible extents. -/
theorem existsUnique_isMinOn_mixtureFreeEnergy (hc : ∀ i, 0 < c i) (hN0 : ∀ i, 0 ≤ N0 i)
    (hpos : ∃ i, 0 < ν i) (hneg : ∃ i, ν i < 0) (hν : ∀ i, ν i ≠ 0) (hT : 0 < T) (hV : 0 < V) :
    ∃! ξ, ξ ∈ extentSet N0 ν ∧
      IsMinOn (mixtureFreeEnergy N0 c ε ν T V) (extentSet N0 ν) ξ := by
  have : Nonempty ι := ⟨hpos.choose⟩
  have h0 : (0 : ℝ) ∈ extentSet N0 ν := fun i => by simp [particleCount, hN0 i]
  obtain ⟨ξ, hξ, hmin⟩ := (isCompact_extentSet hpos hneg).exists_isMinOn ⟨0, h0⟩
    (continuous_mixtureFreeEnergy (ε := ε) (T := T) hc hV).continuousOn
  exact ⟨ξ, ⟨hξ, hmin⟩, fun y hy =>
    (strictConvexOn_mixtureFreeEnergy hc hν hT hV).eq_of_isMinOn hy.2 hmin hy.1 hξ⟩

/-- `∑ ν i μ i = T (log ∏ n i ^ ν i - log K)`. -/
private theorem sum_mul_chemicalPotential (hc : ∀ i, 0 < c i) (hT : 0 < T) (hV : 0 < V)
    (hξ : ∀ i, 0 < particleCount N0 ν i ξ) :
    ∑ i, ν i * chemicalPotential N0 c ε ν T V i ξ
      = T * (log (reactionQuotient N0 ν V ξ) - log (massActionConstant c ε ν T)) := by
  have hn : ∀ i, 0 < particleCount N0 ν i ξ / V := fun i => div_pos (hξ i) hV
  rw [reactionQuotient, massActionConstant,
    log_mul (Finset.prod_pos fun i _ => zpow_pos (inv_pos.2 (hc i)) _).ne' (exp_ne_zero _), log_exp,
    log_prod fun i _ => (zpow_pos (hn i) _).ne',
    log_prod fun i _ => (zpow_pos (inv_pos.2 (hc i)) _).ne']
  have h : ∀ i, (ν i : ℝ) * chemicalPotential N0 c ε ν T V i ξ
      = T * (log ((particleCount N0 ν i ξ / V) ^ ν i) - log ((c i)⁻¹ ^ ν i))
        + ν i * ε i := fun i => by
    rw [chemicalPotential, log_zpow, log_zpow, log_inv, mul_div_right_comm,
      log_mul (hn i).ne' (hc i).ne']
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  field_simp
  ring

/-- Where all species are present, **`∑ ν i μ i = 0` is the law of mass action**. -/
theorem sum_mul_chemicalPotential_eq_zero_iff (hc : ∀ i, 0 < c i) (hT : 0 < T) (hV : 0 < V)
    (hξ : ∀ i, 0 < particleCount N0 ν i ξ) :
    ∑ i, ν i * chemicalPotential N0 c ε ν T V i ξ = 0
      ↔ reactionQuotient N0 ν V ξ = massActionConstant c ε ν T := by
  rw [sum_mul_chemicalPotential hc hT hV hξ, mul_eq_zero, or_iff_right hT.ne', sub_eq_zero]
  refine log_injOn_pos.eq_iff ?_ (massActionConstant_pos hc)
  exact Finset.prod_pos fun i _ => zpow_pos (div_pos (hξ i) hV) _

/-- **The law of mass action**: the free energy is smallest at exactly the extent at which
`∏ n i ^ ν i = K(T)`. -/
theorem reactionQuotient_eq_massActionConstant_iff (hc : ∀ i, 0 < c i) (hν : ∀ i, ν i ≠ 0)
    [Nonempty ι] (hT : 0 < T) (hV : 0 < V) (hnt : (extentSet N0 ν).Nontrivial)
    (hξ : ξ ∈ extentSet N0 ν) :
    reactionQuotient N0 ν V ξ = massActionConstant c ε ν T
      ↔ IsMinOn (mixtureFreeEnergy N0 c ε ν T V) (extentSet N0 ν) ξ := by
  constructor
  · intro h
    have hpos : ∀ i, 0 < particleCount N0 ν i ξ := fun i => by
      refine lt_of_le_of_ne (hξ i) fun h0 => (massActionConstant_pos (ε := ε) (ν := ν)
        (T := T) hc).ne (Eq.trans ?_ h)
      rw [reactionQuotient, Finset.prod_eq_zero (Finset.mem_univ i)]
      rw [← h0, zero_div, zero_zpow _ (hν i)]
    have hd := hasDerivAt_mixtureFreeEnergy (ε := ε) (T := T) hc hV hpos
    rw [(sum_mul_chemicalPotential_eq_zero_iff hc hT hV hpos).2 h] at hd
    have hconv := (strictConvexOn_mixtureFreeEnergy (ε := ε) hc hν hT hV (N0 := N0)).convexOn
    refine isMinOn_iff.2 fun y hy => ?_
    rcases lt_trichotomy ξ y with hlt | rfl | hlt
    · have := hconv.le_slope_of_hasDerivAt hξ hy hlt hd
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt), zero_mul] at this
      linarith
    · exact le_rfl
    · have := hconv.slope_le_of_hasDerivAt hy hξ hlt hd
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt), zero_mul] at this
      linarith
  · intro hmin
    have hpos := particleCount_pos_of_isMinOn hc hν hT hV hnt hξ hmin
    refine (sum_mul_chemicalPotential_eq_zero_iff hc hT hV hpos).1 ?_
    have hnhds : extentSet N0 ν ∈ 𝓝 ξ := by
      have h : ∀ᶠ y in 𝓝 ξ, ∀ i, 0 < particleCount N0 ν i y := eventually_all.2 fun i =>
        continuousAt_const.eventually_lt (hasDerivAt_particleCount N0 ν i ξ).continuousAt (hpos i)
      exact mem_of_superset h fun y hy i => (hy i).le
    exact (hmin.isLocalMin hnhds).hasDerivAt_eq_zero
      (hasDerivAt_mixtureFreeEnergy hc hV hpos)

/-- The product of the densities grows with the extent of the reaction. -/
theorem strictMonoOn_reactionQuotient [Nonempty ι] (hν : ∀ i, ν i ≠ 0) (hV : 0 < V) :
    StrictMonoOn (reactionQuotient N0 ν V) {ξ | ∀ i, 0 < particleCount N0 ν i ξ} := by
  set s := {ξ | ∀ i, 0 < particleCount N0 ν i ξ} with hs
  have hconv : Convex ℝ s := by
    intro x hx y hy a b ha hb hab i
    rw [smul_eq_mul, smul_eq_mul, particleCount_combo N0 ν i hab]
    rcases ha.lt_or_eq with ha' | ha'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)
    · obtain rfl : b = 1 := by linarith
      rw [← ha', zero_mul, zero_add, one_mul]
      exact hy i
  have hq : ∀ x ∈ s, 0 < reactionQuotient N0 ν V x := fun x hx =>
    Finset.prod_pos fun i _ => zpow_pos (div_pos (hx i) hV) _
  have hd : ∀ x ∈ s, HasDerivAt (fun y => ∑ i, ν i * log (particleCount N0 ν i y / V))
      (∑ i, (ν i : ℝ) ^ 2 / particleCount N0 ν i x) x := fun x hx => by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h := (((hasDerivAt_particleCount N0 ν i x).div_const V).log
      (div_pos (hx i) hV).ne').const_mul (ν i : ℝ)
    refine h.congr_deriv ?_
    have := (hx i).ne'
    have := hV.ne'
    field_simp
  have hmono : StrictMonoOn (fun y => ∑ i, ν i * log (particleCount N0 ν i y / V)) s := by
    refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun x => ∑ i, (ν i : ℝ) ^ 2 / particleCount N0 ν i x) hconv
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
    refine Finset.sum_pos (fun i _ => div_pos ?_ (interior_subset hx i)) Finset.univ_nonempty
    have : (ν i : ℝ) ≠ 0 := Int.cast_ne_zero.2 (hν i)
    positivity
  have hlog : ∀ x ∈ s, log (reactionQuotient N0 ν V x)
      = ∑ i, ν i * log (particleCount N0 ν i x / V) := fun x hx => by
    rw [reactionQuotient, log_prod fun i _ => (zpow_pos (div_pos (hx i) hV) _).ne']
    simp only [log_zpow]
  intro x hx y hy hxy
  refine (log_lt_log_iff (hq x hx) (hq y hy)).1 ?_
  rw [hlog x hx, hlog y hy]
  exact hmono hx hy hxy

/-! ### The dependence on the temperature -/

/-- `c = λ³/g` for particles of mass `M i` with `g i` internal states: the volume per state at the
temperature `T`. -/
noncomputable def stateVolume (M g : ι → ℝ) (h T : ℝ) (i : ι) : ℝ :=
  thermalWavelength (M i) h T⁻¹ ^ 3 / g i

omit [Fintype ι] in
theorem stateVolume_pos {M g : ι → ℝ} {h : ℝ} (hM : ∀ i, 0 < M i) (hg : ∀ i, 0 < g i)
    (hh : 0 < h) (hT : 0 < T) (i : ι) : 0 < stateVolume M g h T i :=
  div_pos (pow_pos (thermalWavelength_pos (hM i) hh (inv_pos.2 hT)) 3) (hg i)

/-- **Van 't Hoff's equation**: `d log K/dT = ΔU/T²` with `ΔU = ∑ ν i (ε i + 3T/2)`. -/
theorem hasDerivAt_log_massActionConstant {M g : ι → ℝ} {h : ℝ} (hM : ∀ i, 0 < M i)
    (hg : ∀ i, 0 < g i) (hh : 0 < h) (hT : 0 < T) :
    HasDerivAt (fun τ => log (massActionConstant (stateVolume M g h τ) ε ν τ))
      ((∑ i, ν i * (ε i + 3 / 2 * T)) / T ^ 2) T := by
  set A : ℝ := ∑ i, ν i * (log (g i) - 3 * log h + 3 / 2 * log (2 * π * M i)) with hA
  set B : ℝ := ∑ i, (ν i : ℝ) with hB
  set E : ℝ := ∑ i, ν i * ε i with hE
  have key : ∀ τ, 0 < τ → log (massActionConstant (stateVolume M g h τ) ε ν τ)
      = A + 3 / 2 * B * log τ - E / τ := fun τ hτ => by
    have hc := stateVolume_pos hM hg hh hτ
    rw [massActionConstant,
      log_mul (Finset.prod_pos fun i _ => zpow_pos (inv_pos.2 (hc i)) _).ne' (exp_ne_zero _),
      log_exp, log_prod fun i _ => (zpow_pos (inv_pos.2 (hc i)) _).ne']
    have h1 : ∀ i, log ((stateVolume M g h τ i)⁻¹ ^ ν i)
        = ν i * (log (g i) - 3 * log h + 3 / 2 * log (2 * π * M i))
          + 3 / 2 * (ν i) * log τ := fun i => by
      have h2 : 0 < 2 * π * M i * τ := by
        have := hM i
        positivity
      have hl := thermalWavelength_pos (hM i) hh (inv_pos.2 hτ)
      have h3 : log (thermalWavelength (M i) h τ⁻¹)
          = log h - (log (2 * π * M i) + log τ) / 2 := by
        rw [thermalWavelength, div_inv_eq_mul, log_div hh.ne' (sqrt_pos.mpr h2).ne',
          log_sqrt h2.le, log_mul (by have := hM i; positivity) hτ.ne']
      rw [log_zpow, stateVolume, inv_div, log_div (hg i).ne' (pow_ne_zero 3 hl.ne'), log_pow, h3]
      push_cast
      ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← hA, ← hB, ← hE]
    ring
  have hd := (((hasDerivAt_log hT.ne').const_mul (3 / 2 * B)).const_add A).sub
    ((hasDerivAt_const T E).fun_div (hasDerivAt_id T) hT.ne')
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hT] with τ hτ
    rw [key τ hτ, Pi.sub_apply, id_eq]
  · have h1 : ∑ i, (ν i : ℝ) * (ε i + 3 / 2 * T) = E + 3 / 2 * T * B := by
      rw [hE, hB, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, id_eq]
    have := hT.ne'
    field_simp
    ring

/-- **Heating favours the side with more energy**: if `ΔU = ∑ ν i (ε i + 3T/2) > 0` between two
temperatures, the equilibrium extent is larger at the higher one. -/
theorem extent_lt_extent_of_heating [Nonempty ι] {M g : ι → ℝ} {h T₁ T₂ ξ₁ ξ₂ : ℝ}
    (hM : ∀ i, 0 < M i) (hg : ∀ i, 0 < g i) (hh : 0 < h) (hν : ∀ i, ν i ≠ 0) (hV : 0 < V)
    (hT₁ : 0 < T₁) (hT : T₁ < T₂) (hU : ∀ T ∈ Icc T₁ T₂, 0 < ∑ i, ν i * (ε i + 3 / 2 * T))
    (h₁ : ∀ i, 0 < particleCount N0 ν i ξ₁) (h₂ : ∀ i, 0 < particleCount N0 ν i ξ₂)
    (hK₁ : reactionQuotient N0 ν V ξ₁ = massActionConstant (stateVolume M g h T₁) ε ν T₁)
    (hK₂ : reactionQuotient N0 ν V ξ₂ = massActionConstant (stateVolume M g h T₂) ε ν T₂) :
    ξ₁ < ξ₂ := by
  have hpos : ∀ τ ∈ Icc T₁ T₂, 0 < τ := fun τ hτ => hT₁.trans_le hτ.1
  have hmono : StrictMonoOn (fun τ => log (massActionConstant (stateVolume M g h τ) ε ν τ))
      (Icc T₁ T₂) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun τ => (∑ i, ν i * (ε i + 3 / 2 * τ)) / τ ^ 2) (convex_Icc _ _)
      (fun τ hτ => (hasDerivAt_log_massActionConstant hM hg hh
        (hpos τ hτ)).continuousAt.continuousWithinAt)
      (fun τ hτ => (hasDerivAt_log_massActionConstant hM hg hh
        (hpos τ (interior_subset hτ))).hasDerivWithinAt) fun τ hτ => ?_
    exact div_pos (hU τ (interior_subset hτ)) (pow_pos (hpos τ (interior_subset hτ)) 2)
  have h := hmono (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le) hT
  have hK := (log_lt_log_iff (massActionConstant_pos (stateVolume_pos hM hg hh hT₁))
    (massActionConstant_pos (stateVolume_pos hM hg hh (hT₁.trans hT)))).1 h
  rw [← hK₁, ← hK₂] at hK
  exact (strictMonoOn_reactionQuotient hν hV).lt_iff_lt h₁ h₂ |>.1 hK

end PhysicsMath.StatisticalMechanics.ChemicalEquilibrium
