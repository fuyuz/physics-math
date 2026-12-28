module

public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.ExponentialAverage
public import PhysicsMath.StatisticalMechanics.FluctuationTheorems.Postulates

/-!
# Several heat baths: entropy production

The baths are labelled by a finite type `κ`, with inverse temperatures `β r`. In step `k` the bath
`r` makes the system jump from `x` to `y` with probability `W k r x y`; these probabilities add up
to one over all `r` and `y`. A trajectory consists of the microstates `x : Fin (N+1) → ι` and of the
baths `r : Fin N → κ` that acted. `E k` is the energy function during step `k + 1`, and
`E k (x (k+1)) - E k (x k)` is the heat absorbed from the bath `r k`. A predetermined order of the
baths is the special case in which `W k r` vanishes for all but one `r`.

The *entropy production* of a trajectory is the change of `-log p`, where `p` is the distribution at
that time, plus the entropy change `-∑ β r Q` of the baths.

## Physical assumptions
- Markov property, and `IsDetailedBalance` for the jumps of each bath at its own temperature.

## Main results
- `expect_exp_neg_entropyProduction_le_one`: `⟨exp (-Σ)⟩ ≤ 1`
- `expect_exp_neg_entropyProduction`: equality if the initial distribution is positive
- `expect_entropyProduction_nonneg`: `⟨Σ⟩ ≥ 0`
- `expect_entropyProduction_eq`: `⟨Σ⟩ = S (final) - S (initial) - ⟨∑ β r Q⟩`
- `heat_from_hot_nonneg`: in a stationary state between two baths, no heat flows on average from
  the colder to the hotter one

## References
- U. Seifert, *Entropy production along a stochastic trajectory and an integral fluctuation
  theorem*, Phys. Rev. Lett. **95**, 040602 (2005)
- M. Esposito, C. Van den Broeck, *Three faces of the second law*, Phys. Rev. E **82**, 011143
  (2010)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.FluctuationTheorems

open Canonical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {N : ℕ}

/-- The jump matrix if one does not record which bath acted. -/
def totalMatrix (W : κ → ι → ι → ℝ) (x y : ι) : ℝ :=
  ∑ r, W r x y

/-- The jump probabilities of a system with several baths: nonnegative, and adding up to one over
all baths and final microstates. -/
structure IsBathStep (W : κ → ι → ι → ℝ) : Prop where
  /-- Each jump probability is nonnegative. -/
  nonneg : ∀ r x y, 0 ≤ W r x y
  /-- Some bath acts and the system ends in some microstate. -/
  sum_total : ∀ x, ∑ y, totalMatrix W x y = 1

/-- The jump matrix that does not record the bath is a transition matrix. -/
theorem IsBathStep.total {W : κ → ι → ι → ℝ} (hW : IsBathStep W) :
    IsTransitionMatrix (totalMatrix W) :=
  ⟨fun x y => Finset.sum_nonneg fun r _ => hW.nonneg r x y, hW.sum_total⟩

/-- The probability of the trajectory with microstates `t.1` and baths `t.2`. -/
def bathPathProb (p : ι → ℝ) (W : Fin N → κ → ι → ι → ℝ)
    (t : (Fin (N + 1) → ι) × (Fin N → κ)) : ℝ :=
  p (t.1 0) * ∏ k, W k (t.2 k) (t.1 k.castSucc) (t.1 k.succ)

/-- The entropy production of a trajectory: the change of `-log p` of the system, plus the entropy
change `-∑ β r Q` of the baths. -/
noncomputable def entropyProduction (β : κ → ℝ) (E : Fin N → ι → ℝ) (p : ι → ℝ)
    (W : Fin N → κ → ι → ι → ℝ) (t : (Fin (N + 1) → ι) × (Fin N → κ)) : ℝ :=
  -log (evolve p (fun k => totalMatrix (W k)) (Fin.last N) (t.1 (Fin.last N))) + log (p (t.1 0))
    - ∑ k, β (t.2 k) * (E k (t.1 k.succ) - E k (t.1 k.castSucc))

/-- Summing over the baths gives the probability of the microstate trajectory. -/
theorem sum_bathPathProb_mul (p : ι → ℝ) (W : Fin N → κ → ι → ι → ℝ)
    (f : (Fin (N + 1) → ι) → ℝ) :
    ∑ t, bathPathProb p W t * f t.1 = ∑ x, pathProb p (fun k => totalMatrix (W k)) x * f x := by
  classical
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [bathPathProb, pathProb, totalMatrix, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [Fintype.prod_sum]

variable {β : κ → ℝ} {E : Fin N → ι → ℝ} {p : ι → ℝ} {W : Fin N → κ → ι → ι → ℝ}

/-- The trajectory probabilities form a probability distribution. -/
theorem isDistribution_bathPathProb (hp : IsDistribution p) (hW : ∀ k, IsBathStep (W k)) :
    IsDistribution (bathPathProb (N := N) p W) := by
  refine ⟨fun t => mul_nonneg (hp.nonneg _) (Finset.prod_nonneg fun k _ => (hW k).nonneg _ _ _),
    ?_⟩
  have h := sum_bathPathProb_mul p W fun _ => 1
  simp only [mul_one] at h
  rw [h, sum_pathProb (fun k => (hW k).total), hp.sum_eq_one]

/-- The probability of the reversed trajectory in the process that starts from the final
distribution. -/
private def backProb (p : ι → ℝ) (W : Fin N → κ → ι → ι → ℝ)
    (t : (Fin (N + 1) → ι) × (Fin N → κ)) : ℝ :=
  evolve p (fun k => totalMatrix (W k)) (Fin.last N) (t.1 (Fin.last N))
    * ∏ k, W k (t.2 k) (t.1 k.succ) (t.1 k.castSucc)

private theorem sum_backProb (hp : IsDistribution p) (hW : ∀ k, IsBathStep (W k)) :
    ∑ t, backProb p W t = 1 := by
  set q := evolve p (fun k => totalMatrix (W k)) (Fin.last N) with hq
  have hqdist : IsDistribution q := isDistribution_evolve hp (fun k => (hW k).total) _
  have h := (isDistribution_bathPathProb (W := fun k => W k.rev) hqdist
    fun k => hW k.rev).sum_eq_one
  rw [← h, ← ((Fin.revPerm.arrowCongr (Equiv.refl ι)).prodCongr
    (Fin.revPerm.arrowCongr (Equiv.refl κ))).sum_comp (bathPathProb q fun k => W k.rev)]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [backProb, bathPathProb, ← hq, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq, Fin.revPerm_symm,
    Fin.revPerm_apply, Fin.rev_zero]
  congr 1
  rw [← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ]

variable [Nonempty ι]

private theorem bathJump_eq {E : ι → ℝ} {β : ℝ} {M : ι → ι → ℝ} (h : IsDetailedBalance E β M)
    (x y : ι) : M x y * exp (β * (E y - E x)) = M y x := by
  have h' := h x y
  have hZ := (partitionFunction_pos E β).ne'
  simp only [canonical, div_mul_eq_mul_div, div_left_inj₀ hZ] at h'
  refine mul_left_cancel₀ (exp_ne_zero (-β * E y)) ?_
  have : exp (-β * E y) * exp (β * (E y - E x)) = exp (-β * E x) := by
    rw [← exp_add]; congr 1; ring
  rw [← h', ← this]
  ring

/-- On every possible trajectory, `P exp (-Σ)` is the probability of the reversed trajectory. -/
private theorem bathPathProb_mul_exp (hp : IsDistribution p) (hW : ∀ k, IsBathStep (W k))
    (hdb : ∀ k r, IsDetailedBalance (E k) (β r) (W k r))
    {t : (Fin (N + 1) → ι) × (Fin N → κ)} (ht : bathPathProb p W t ≠ 0) :
    bathPathProb p W t * exp (-entropyProduction β E p W t) = backProb p W t := by
  obtain ⟨h₀, hprod⟩ := mul_ne_zero_iff.mp ht
  have hp₀ : 0 < p (t.1 0) := (hp.nonneg _).lt_of_ne' h₀
  have hjump : ∀ k, 0 < totalMatrix (W k) (t.1 k.castSucc) (t.1 k.succ) := fun k =>
    have hk : 0 < W k (t.2 k) (t.1 k.castSucc) (t.1 k.succ) := ((hW k).nonneg _ _ _).lt_of_ne'
      (Finset.prod_ne_zero_iff.mp hprod k (Finset.mem_univ k))
    Finset.sum_pos' (fun r _ => (hW k).nonneg _ _ _) ⟨t.2 k, Finset.mem_univ _, hk⟩
  have hpos : ∀ k, 0 < evolve p (fun k => totalMatrix (W k)) k (t.1 k) := by
    intro k
    induction k using Fin.induction with
    | zero => exact hp₀
    | succ j ih =>
      rw [evolve_succ]
      exact Finset.sum_pos'
        (fun a _ => mul_nonneg ((isDistribution_evolve hp (fun k => (hW k).total) _).nonneg a)
          ((hW j).total.nonneg _ _))
        ⟨_, Finset.mem_univ _, mul_pos ih (hjump j)⟩
  have hexp : exp (-entropyProduction β E p W t)
      = evolve p (fun k => totalMatrix (W k)) (Fin.last N) (t.1 (Fin.last N)) / p (t.1 0)
        * ∏ k, exp (β (t.2 k) * (E k (t.1 k.succ) - E k (t.1 k.castSucc))) := by
    rw [entropyProduction, neg_sub, sub_eq_add_neg, neg_add, neg_neg, ← sub_eq_add_neg, exp_add,
      exp_sub, exp_log (hpos _), exp_log hp₀, exp_sum, mul_comm]
  have hback : ∏ k, W k (t.2 k) (t.1 k.succ) (t.1 k.castSucc)
      = (∏ k, W k (t.2 k) (t.1 k.castSucc) (t.1 k.succ))
        * ∏ k, exp (β (t.2 k) * (E k (t.1 k.succ) - E k (t.1 k.castSucc))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => (bathJump_eq (hdb k (t.2 k)) _ _).symm
  rw [hexp, bathPathProb, backProb, hback]
  field_simp

/-- **Integral fluctuation theorem** in general: `⟨exp (-Σ)⟩ ≤ 1`. -/
theorem expect_exp_neg_entropyProduction_le_one (hp : IsDistribution p)
    (hW : ∀ k, IsBathStep (W k)) (hdb : ∀ k r, IsDetailedBalance (E k) (β r) (W k r)) :
    expect (bathPathProb p W) (fun t => exp (-entropyProduction β E p W t)) ≤ 1 := by
  rw [← sum_backProb hp hW, expect]
  refine Finset.sum_le_sum fun t _ => ?_
  rcases eq_or_ne (bathPathProb p W t) 0 with ht | ht
  · rw [ht, zero_mul]
    exact mul_nonneg ((isDistribution_evolve hp (fun k => (hW k).total) _).nonneg _)
      (Finset.prod_nonneg fun k _ => (hW k).nonneg _ _ _)
  · exact (bathPathProb_mul_exp hp hW hdb ht).le

/-- **Integral fluctuation theorem**: `⟨exp (-Σ)⟩ = 1` if every microstate is initially
possible. -/
theorem expect_exp_neg_entropyProduction (hp : IsDistribution p) (hp_pos : ∀ i, 0 < p i)
    (hW : ∀ k, IsBathStep (W k)) (hdb : ∀ k r, IsDetailedBalance (E k) (β r) (W k r)) :
    expect (bathPathProb p W) (fun t => exp (-entropyProduction β E p W t)) = 1 := by
  rw [← sum_backProb hp hW, expect]
  refine Finset.sum_congr rfl fun t _ => ?_
  rcases eq_or_ne (bathPathProb p W t) 0 with ht | ht
  · rw [ht, zero_mul]
    -- A jump is possible exactly if the reverse jump is, so the reversed trajectory is impossible.
    have hprod := (mul_eq_zero.mp ht).resolve_left (hp_pos _).ne'
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hprod
    have hk' : W k (t.2 k) (t.1 k.succ) (t.1 k.castSucc) = 0 := by
      rw [← bathJump_eq (hdb k (t.2 k)) (t.1 k.castSucc) (t.1 k.succ), hk, zero_mul]
    rw [backProb, Finset.prod_eq_zero (Finset.mem_univ k) hk', mul_zero]
  · exact bathPathProb_mul_exp hp hW hdb ht

/-- **Second law**: the mean entropy production is nonnegative. -/
theorem expect_entropyProduction_nonneg (hp : IsDistribution p) (hW : ∀ k, IsBathStep (W k))
    (hdb : ∀ k r, IsDetailedBalance (E k) (β r) (W k r)) :
    0 ≤ expect (bathPathProb p W) (entropyProduction β E p W) :=
  expect_nonneg_of_expect_exp_neg_le_one (isDistribution_bathPathProb hp hW)
    (expect_exp_neg_entropyProduction_le_one hp hW hdb)

omit [Nonempty ι] in
/-- `⟨Σ⟩ = S (final) - S (initial) - ⟨∑ β r Q⟩`. -/
theorem expect_entropyProduction_eq (hW : ∀ k, IsBathStep (W k)) (β : κ → ℝ)
    (E : Fin N → ι → ℝ) (p : ι → ℝ) :
    expect (bathPathProb p W) (entropyProduction β E p W)
      = entropy (evolve p (fun k => totalMatrix (W k)) (Fin.last N)) - entropy p
        - expect (bathPathProb p W)
            (fun t => ∑ k, β (t.2 k) * (E k (t.1 k.succ) - E k (t.1 k.castSucc))) := by
  set M := fun k => totalMatrix (W k) with hM
  set q := evolve p M (Fin.last N) with hq
  have hstoch : ∀ k, IsTransitionMatrix (M k) := fun k => (hW k).total
  have hlast : ∑ t, bathPathProb p W t * -log (q (t.1 (Fin.last N))) = entropy q := by
    rw [sum_bathPathProb_mul p W fun x => -log (q (x (Fin.last N))), ← hM,
      sum_pathProb_mul_last p M fun y => -log (q y), ← hq, entropy]
    exact Finset.sum_congr rfl fun y _ => by rw [negMulLog]; ring
  have hfirst : ∑ t, bathPathProb p W t * log (p (t.1 0)) = -entropy p := by
    rw [sum_bathPathProb_mul p W fun x => log (p (x 0)), ← hM]
    have h : ∀ x, pathProb p M x * log (p (x 0))
        = pathProb (fun a => p a * log (p a)) M x := fun x => by
      simp only [pathProb]; ring
    simp only [h]
    rw [sum_pathProb hstoch, entropy, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [negMulLog]; ring
  simp only [expect, entropyProduction, ← hM, ← hq, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hlast, hfirst]
  ring

/-- The mean heat absorbed from the bath `r` in one step, starting from the distribution `p`. -/
def bathHeat (E p : ι → ℝ) (W : κ → ι → ι → ℝ) (r : κ) : ℝ :=
  ∑ x, ∑ y, p x * W r x y * (E y - E x)

omit [Nonempty ι] in
/-- In a stationary state the heats absorbed from all baths add up to zero. -/
theorem sum_bathHeat_eq_zero {E p : ι → ℝ} {W : κ → ι → ι → ℝ} (hW : IsBathStep W)
    (hstat : push p (totalMatrix W) = p) : ∑ r, bathHeat E p W r = 0 := by
  have h : ∑ r, bathHeat E p W r = ∑ x, ∑ y, p x * totalMatrix W x y * (E y - E x) := by
    simp only [bathHeat, totalMatrix, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  have h₁ : ∑ x, ∑ y, p x * totalMatrix W x y * E y = ∑ y, p y * E y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, ← congrFun hstat y, push]
  have h₂ : ∑ x, ∑ y, p x * totalMatrix W x y * E x = ∑ x, p x * E x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hW.total.sum_row, mul_one]
  rw [h]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h₁, h₂, sub_self]

/-- In a stationary state `∑ β r Q r ≤ 0`. -/
theorem sum_mul_bathHeat_nonpos {E p : ι → ℝ} {β : κ → ℝ} {W : κ → ι → ι → ℝ}
    (hW : IsBathStep W) (hdb : ∀ r, IsDetailedBalance E (β r) (W r)) (hp : IsDistribution p)
    (hstat : push p (totalMatrix W) = p) : ∑ r, β r * bathHeat E p W r ≤ 0 := by
  -- The entropy production of one step from the stationary state.
  have h := expect_entropyProduction_nonneg (N := 1) (β := β) (E := fun _ => E)
    (W := fun _ => W) hp (fun _ => hW) (fun _ => hdb)
  have hfinal : evolve p (fun _ : Fin 1 => totalMatrix W) (Fin.last 1) = p := by
    rw [show Fin.last 1 = (0 : Fin 1).succ from rfl, evolve_succ, Fin.castSucc_zero, evolve_zero,
      hstat]
  rw [expect_entropyProduction_eq (fun _ => hW), hfinal, sub_self, zero_sub,
    neg_nonneg] at h
  refine le_of_eq_of_le ?_ h
  have hsum : expect (bathPathProb p fun _ : Fin 1 => W)
      (fun t => ∑ k : Fin 1, β (t.2 k) * (E (t.1 k.succ) - E (t.1 k.castSucc)))
      = ∑ r, ∑ x, ∑ y, p x * W r x y * (β r * (E y - E x)) := by
    have e₁ : ∀ (x : Fin 2 → ι) (s : Fin 1 → κ),
        bathPathProb p (fun _ : Fin 1 => W) (x, s) = p (x 0) * W (s 0) (x 0) (x 1) :=
      fun x s => by simp [bathPathProb]
    rw [expect, Fintype.sum_prod_type, Finset.sum_comm,
      ← (Equiv.funUnique (Fin 1) κ).symm.sum_comp]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp [e₁]
  rw [hsum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [bathHeat, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- In a stationary state of baths that all have the same temperature, no bath gives heat. -/
private theorem bathHeat_eq_zero_of_detailedBalance {E p : ι → ℝ} {β : ℝ} {W : κ → ι → ι → ℝ}
    (hW : IsBathStep W) (hdb : ∀ r, IsDetailedBalance E β (W r))
    (hstat : push p (totalMatrix W) = p) (r : κ) : bathHeat E p W r = 0 := by
  set q := canonical E β with hq
  set M := totalMatrix W with hM
  set h : ι → ℝ := fun x => p x / q x with hh
  have hq0 : ∀ x, 0 < q x := fun x => canonical_pos _ _ _
  have hph : ∀ x, p x = q x * h x := fun x => (mul_div_cancel₀ _ (hq0 x).ne').symm
  have hdbM : ∀ x y, q x * M x y = q y * M y x := fun x y => by
    simp only [hM, totalMatrix, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => hdb r x y
  -- the Dirichlet form of `p / canonical E β` vanishes
  have h₁ : ∑ x, ∑ y, q x * M x y * h x ^ 2 = ∑ x, q x * h x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hW.total.sum_row, mul_one]
  have h₂ : ∑ x, ∑ y, q x * M x y * h y ^ 2 = ∑ x, q x * h x ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hdbM _ y]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hW.total.sum_row, mul_one]
  have h₃ : ∑ x, ∑ y, q x * M x y * (h x * h y) = ∑ x, q x * h x ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e : ∀ x, q x * M x y * (h x * h y) = p x * M x y * h y := fun x => by
      rw [hph x]; ring
    have hy : ∑ x, p x * M x y = p y := congrFun hstat y
    simp only [e, ← Finset.sum_mul, hy]
    rw [hph y]; ring
  have hD : ∑ x, ∑ y, q x * M x y * (h x - h y) ^ 2 = 0 := by
    have e : ∀ x y, q x * M x y * (h x - h y) ^ 2
        = q x * M x y * h x ^ 2 + q x * M x y * h y ^ 2
          - 2 * (q x * M x y * (h x * h y)) := fun x y => by ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum (a := (2 : ℝ))]
    rw [h₁, h₂, h₃]; ring
  have hnn : ∀ x y, 0 ≤ q x * M x y * (h x - h y) ^ 2 := fun x y =>
    mul_nonneg (mul_nonneg (hq0 x).le (hW.total.nonneg x y)) (sq_nonneg _)
  have h0 : ∀ x y, q x * M x y * (h x - h y) ^ 2 = 0 := fun x y =>
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hnn x y).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => hnn x y).1 hD x
        (Finset.mem_univ x)) y (Finset.mem_univ y)
  -- hence each bath is in detailed balance with `p`
  have hbal : ∀ x y, p x * W r x y = p y * W r y x := fun x y => by
    rcases (hW.nonneg r x y).eq_or_lt with hw | hw
    · have hyx : W r y x = 0 := by
        have := hdb r x y
        rw [← hw, mul_zero] at this
        exact (mul_eq_zero.1 this.symm).resolve_left (hq0 y).ne'
      rw [← hw, hyx, mul_zero, mul_zero]
    have hMpos : 0 < M x y :=
      hw.trans_le (Finset.single_le_sum (fun s _ => hW.nonneg s x y) (Finset.mem_univ r))
    have hxy : h x = h y := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 (h0 x y)).resolve_left (mul_pos (hq0 x) hMpos).ne'))
    rw [hph x, hph y, hxy, mul_right_comm, mul_right_comm (q y)]
    exact congrArg (· * h y) (hdb r x y)
  have hanti : bathHeat E p W r = -bathHeat E p W r := by
    conv_lhs => rw [bathHeat, Finset.sum_comm]
    simp only [bathHeat, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hbal y x]; ring
  linarith

/-- In a stationary state between two baths, heat flows on average from the hotter bath (smaller
`β`) into the system, and hence on to the colder one. -/
theorem heat_from_hot_nonneg {E p : ι → ℝ} {β : Fin 2 → ℝ} {W : Fin 2 → ι → ι → ℝ}
    (hW : IsBathStep W) (hdb : ∀ r, IsDetailedBalance E (β r) (W r)) (hp : IsDistribution p)
    (hstat : push p (totalMatrix W) = p) (hβ : β 0 ≤ β 1) :
    0 ≤ bathHeat E p W 0 ∧ bathHeat E p W 1 = -bathHeat E p W 0 := by
  have h₀ := sum_bathHeat_eq_zero (E := E) hW hstat
  have h₁ := sum_mul_bathHeat_nonpos hW hdb hp hstat
  rw [Fin.sum_univ_two] at h₀ h₁
  have h₂ : bathHeat E p W 1 = -bathHeat E p W 0 := by linarith
  refine ⟨?_, h₂⟩
  rcases hβ.eq_or_lt with hβ | hβ
  · refine (bathHeat_eq_zero_of_detailedBalance (β := β 0) hW (fun r => ?_) hstat 0).ge
    fin_cases r
    · exact hdb 0
    · exact hβ ▸ hdb 1
  rw [h₂, mul_neg, ← sub_eq_add_neg, ← sub_mul] at h₁
  by_contra h
  exact absurd h₁ (not_le.mpr (mul_pos_of_neg_of_neg (sub_neg.mpr hβ) (not_le.mp h)))

end PhysicsMath.StatisticalMechanics.FluctuationTheorems
