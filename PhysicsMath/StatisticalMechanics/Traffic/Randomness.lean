module

public import PhysicsMath.Mathematics.StationaryReversal
public import PhysicsMath.Mathematics.StrictChebyshevSum
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Stationary
public import PhysicsMath.StatisticalMechanics.Traffic.Automaton

/-!
# Traffic with randomness: the stationary state of the parallel update

In the automaton of `Automaton.lean` a car with an empty site in front of it now moves only with
probability `q`, independently of the others, all in the same step. This is a Markov chain on the
configurations of `N` cars on the ring. Its only stationary distribution gives the configuration
`η` the weight `(1 - q) ^ (-n η)`, where `n η` is the number of cars with an empty site in front.
It is the weight of an Ising chain. For `q → 0` it becomes uniform, as for the process in
continuous time; for `q > 0` it prefers configurations with many free cars, so neighbouring sites
are correlated.

## Physical assumptions
The rule of motion: in every step each car with an empty site in front moves by one site with
probability `q`, independently of everything else. A Markov chain; it is the description of the
system.

## Main definitions
- `jump η S`: the configuration after the cars in `S` have moved
- `noisyMatrix q`: the transition matrix
- `noisyDist q`: the stationary distribution

## Main results
- `sum_noisyMatrix`: the probabilities of a step add up to one
- `sum_noisyWeight_mul_noisyMatrix`: **the weight `(1 - q) ^ (-n)` is stationary**
- `eq_noisyDist`: it is the only stationary distribution for `0 < q < 1`
- `tendsto_noisyDist`: it tends to the uniform distribution for `q → 0`
- `uniform_mean_lt_noisyDist_mean`: for `q > 0` there are more free cars than in the uniform
  distribution

## Not covered
Larger speeds; the relaxation to the stationary state.

## References
- M. Schreckenberg, A. Schadschneider, K. Nagel, N. Ito, *Discrete stochastic models for traffic
  flow*, Phys. Rev. E **51**, 2939 (1995)
- M. R. Evans, *Exact steady states of disordered hopping particle models with parallel and ordered
  sequential dynamics*, J. Phys. A **30**, 5669 (1997)
-/

@[expose] public section

open Finset Filter Relation
open scoped Topology
open PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.Canonical
open PhysicsMath.StatisticalMechanics.ExclusionProcesses
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics

namespace PhysicsMath.StatisticalMechanics.Traffic

variable {L N : ℕ} [NeZero L] {q : ℝ} {η η' : ZMod L → Bool} {S : Finset (ZMod L)}

/-- The configuration after the cars on the sites of `S` have moved forward by one site. -/
def jump (η : ZMod L → Bool) (S : Finset (ZMod L)) : ZMod L → Bool :=
  fun x => if x ∈ S then false else if x - 1 ∈ S then true else η x

/-- The configuration before the cars now in front of the sites of `S` came from them. -/
def unjump (η : ZMod L → Bool) (S : Finset (ZMod L)) : ZMod L → Bool :=
  fun x => if x ∈ S then true else if x - 1 ∈ S then false else η x

/-- The empty sites with a car in front: those from which a car can just have come. -/
def vacated (η : ZMod L → Bool) : Finset (ZMod L) := {x | η x = false ∧ η (x + 1) = true}

theorem mem_vacated {x : ZMod L} : x ∈ vacated η ↔ η x = false ∧ η (x + 1) = true := by
  simp [vacated]

private theorem movers_iff (hS : S ⊆ movers η) {x : ZMod L} (hx : x ∈ S) :
    η x = true ∧ η (x + 1) = false := mem_movers.1 (hS hx)

private theorem vacated_iff (hS : S ⊆ vacated η) {x : ZMod L} (hx : x ∈ S) :
    η x = false ∧ η (x + 1) = true := mem_vacated.1 (hS hx)

theorem subset_vacated_jump (hS : S ⊆ movers η) : S ⊆ vacated (jump η S) := by
  intro x hx
  have h := movers_iff hS hx
  have h' : x + 1 ∉ S := fun c => by
    rw [(movers_iff hS c).1] at h
    exact Bool.true_eq_false_eq_False h.2
  rw [mem_vacated]
  simp [jump, hx, h']

theorem subset_movers_unjump (hS : S ⊆ vacated η) : S ⊆ movers (unjump η S) := by
  intro x hx
  have h := vacated_iff hS hx
  have h' : x + 1 ∉ S := fun c => by
    rw [(vacated_iff hS c).1] at h
    exact Bool.false_ne_true h.2
  rw [mem_movers]
  simp [unjump, hx, h']

theorem unjump_jump (hS : S ⊆ movers η) : unjump (jump η S) S = η := by
  funext x
  simp only [unjump, jump]
  split_ifs with h1 h2
  · exact (movers_iff hS h1).1.symm
  · have := (movers_iff hS h2).2
    rw [sub_add_cancel] at this
    exact this.symm
  · rfl

theorem jump_unjump (hS : S ⊆ vacated η) : jump (unjump η S) S = η := by
  funext x
  simp only [unjump, jump]
  split_ifs with h1 h2
  · exact (vacated_iff hS h1).1.symm
  · have := (vacated_iff hS h2).2
    rw [sub_add_cancel] at this
    exact this.symm
  · rfl

/-- A step conserves the number of cars. -/
theorem particleNumber_jump (hS : S ⊆ movers η) :
    particleNumber (jump η S) = particleNumber η := by
  have key : ∀ x, occupation (jump η S) x
      = occupation η x + ((if x - 1 ∈ S then 1 else 0) - if x ∈ S then 1 else 0) := fun x => by
    unfold occupation jump
    by_cases h1 : x ∈ S
    · have h2 : x - 1 ∉ S := fun c => by
        have := (movers_iff hS c).2
        rw [sub_add_cancel, (movers_iff hS h1).1] at this
        exact Bool.true_eq_false_eq_False this
      simp [h1, h2, (movers_iff hS h1).1]
    · by_cases h2 : x - 1 ∈ S
      · have := (movers_iff hS h2).2
        rw [sub_add_cancel] at this
        simp [h1, h2, this]
      · simp [h1, h2]
  have shift : ∑ x, (if x - 1 ∈ S then (1 : ℝ) else 0) = ∑ x, if x ∈ S then (1 : ℝ) else 0 :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun x => if x ∈ S then (1 : ℝ) else 0
  have : ∑ x, occupation (jump η S) x = ∑ x, occupation η x := by
    simp only [key, sum_add_distrib, sum_sub_distrib, shift, sub_self, add_zero]
  rw [sum_occupation, sum_occupation] at this
  exact_mod_cast this

/-- On a ring there are as many sites from which a car can have come as cars that can move. -/
theorem card_vacated (η : ZMod L → Bool) : #(vacated η) = #(movers η) := by
  have key : ∀ x, (if η x = false ∧ η (x + 1) = true then (1 : ℝ) else 0)
      = (if η x = true ∧ η (x + 1) = false then 1 else 0)
        + (occupation η (x + 1) - occupation η x) := fun x => by
    unfold occupation
    cases h0 : η x <;> cases h1 : η (x + 1) <;> simp
  have shift : ∑ x, occupation η (x + 1) = ∑ x, occupation η x :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) (occupation η)
  have := sum_congr rfl fun x (_ : x ∈ univ) => key x
  rw [sum_add_distrib, sum_sub_distrib, shift, sub_self, add_zero, sum_boole, sum_boole] at this
  exact_mod_cast this

/-- **The transition matrix**: each of the `n` cars that can move does so with probability `q`, so
the set `S` of cars moves with probability `q ^ |S| (1 - q) ^ (n - |S|)`. -/
def noisyMatrix (q : ℝ) (η η' : Sector L N) : ℝ :=
  ∑ S ∈ (movers η.1).powerset,
    if jump η.1 S = η'.1 then q ^ #S * (1 - q) ^ (#(movers η.1) - #S) else 0

theorem noisyMatrix_nonneg (h0 : 0 ≤ q) (h1 : q ≤ 1) (η η' : Sector L N) :
    0 ≤ noisyMatrix q η η' := by
  refine sum_nonneg fun S _ => ?_
  split_ifs
  exacts [mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.2 h1) _), le_rfl]

/-- The probabilities of a step add up to one. -/
theorem sum_noisyMatrix (q : ℝ) (η : Sector L N) : ∑ η', noisyMatrix q η η' = 1 := by
  unfold noisyMatrix
  rw [sum_comm]
  have h : ∀ S ∈ (movers η.1).powerset,
      (∑ η' : Sector L N, if jump η.1 S = η'.1
        then q ^ #S * (1 - q) ^ (#(movers η.1) - #S) else 0)
        = q ^ #S * (1 - q) ^ (#(movers η.1) - #S) := fun S hS => by
    rw [Fintype.sum_eq_single
      ⟨jump η.1 S, (particleNumber_jump (mem_powerset.1 hS)).trans η.2⟩]
    · exact ite_eq_left rfl
    · exact fun η' h => ite_eq_right fun c => h (Subtype.ext c.symm)
  rw [sum_congr rfl h, sum_pow_mul_eq_add_pow, add_sub_cancel, one_pow]

/-- The weight `(1 - q) ^ (-n η)`. -/
noncomputable def noisyWeight (q : ℝ) (η : Sector L N) : ℝ := ((1 - q)⁻¹) ^ #(movers η.1)

/-- **The weight `(1 - q) ^ (-n)` is stationary.** -/
theorem sum_noisyWeight_mul_noisyMatrix (hq : q ≠ 1) (η' : Sector L N) :
    ∑ η, noisyWeight q η * noisyMatrix q η η' = noisyWeight q η' := by
  have h1q : (1 - q) ≠ 0 := sub_ne_zero.2 hq.symm
  have term : ∀ η : Sector L N, noisyWeight q η * noisyMatrix q η η'
      = ∑ S ∈ (movers η.1).powerset with jump η.1 S = η'.1, (q / (1 - q)) ^ #S := fun η => by
    rw [noisyWeight, noisyMatrix, mul_sum, sum_filter]
    refine sum_congr rfl fun S hS => ?_
    rw [mul_ite, mul_zero]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    have hcard := card_le_card (mem_powerset.1 hS)
    rw [show ((1 - q)⁻¹) ^ #(movers η.1)
        = ((1 - q)⁻¹) ^ #S * ((1 - q)⁻¹) ^ (#(movers η.1) - #S) by
      rw [← pow_add, Nat.add_sub_cancel' hcard], inv_pow (1 - q) (#(movers η.1) - #S), div_pow,
      inv_pow]
    field_simp
  have mem : ∀ S ∈ (vacated η'.1).powerset, particleNumber (unjump η'.1 S) = N := fun S hS => by
    have hS' := mem_powerset.1 hS
    have h := particleNumber_jump (subset_movers_unjump hS')
    rw [jump_unjump hS'] at h
    exact h.symm.trans η'.2
  have reindex : ∑ η : Sector L N,
      ∑ S ∈ (movers η.1).powerset with jump η.1 S = η'.1, (q / (1 - q)) ^ #S
        = ∑ S ∈ (vacated η'.1).powerset, (q / (1 - q)) ^ #S := by
    rw [sum_sigma']
    refine sum_bij' (fun a _ => a.2) (fun S hS => ⟨⟨unjump η'.1 S, mem S hS⟩, S⟩)
      (fun a ha => ?_) (fun S hS => ?_) (fun a ha => ?_) (fun _ _ => rfl) fun _ _ => rfl
    · simp only [mem_sigma, mem_univ, true_and, mem_filter, mem_powerset] at ha ⊢
      exact ha.2 ▸ subset_vacated_jump ha.1
    · have hS' := mem_powerset.1 hS
      simp only [mem_sigma, mem_univ, true_and, mem_filter, mem_powerset]
      exact ⟨subset_movers_unjump hS', jump_unjump hS'⟩
    · simp only [mem_sigma, mem_univ, true_and, mem_filter, mem_powerset] at ha
      obtain ⟨⟨η, hη⟩, S⟩ := a
      have : unjump η'.1 S = η := by rw [← ha.2, unjump_jump ha.1]
      subst this
      rfl
  have binom := sum_pow_mul_eq_add_pow (q / (1 - q)) 1 (vacated η'.1)
  simp only [one_pow, mul_one] at binom
  rw [sum_congr rfl fun η _ => term η, reindex, binom, card_vacated, noisyWeight]
  congr 1
  field_simp
  ring

/-- The **stationary distribution**: the normalized weight. -/
noncomputable def noisyDist (q : ℝ) : Sector L N → ℝ :=
  fun η => noisyWeight q η / ∑ η' : Sector L N, noisyWeight q η'

theorem noisyWeight_pos (hq : q < 1) (η : Sector L N) : 0 < noisyWeight q η :=
  pow_pos (inv_pos.2 (sub_pos.2 hq)) _

private theorem sum_noisyWeight_pos (hq : q < 1) (h : N ≤ L) :
    0 < ∑ η : Sector L N, noisyWeight q η := by
  have := nonempty_sector h
  exact sum_pos (fun η _ => noisyWeight_pos hq η) univ_nonempty

theorem isDistribution_noisyDist (hq : q < 1) (h : N ≤ L) :
    IsDistribution (noisyDist (L := L) (N := N) q) := by
  have hZ := sum_noisyWeight_pos hq h
  refine ⟨fun η => div_nonneg (noisyWeight_pos hq η).le hZ.le, ?_⟩
  simp only [noisyDist, ← sum_div]
  exact div_self hZ.ne'

/-- For a stochastic matrix, read as a rate matrix, the master equation has the right-hand side
`pP - p`. So "stationary" means `pP = p`. -/
theorem masterRHS_noisyMatrix (q : ℝ) (p : Sector L N → ℝ) (η : Sector L N) :
    masterRHS (noisyMatrix q) p η = ∑ η', p η' * noisyMatrix q η' η - p η := by
  have h : ∀ a b : Sector L N, flux (noisyMatrix q) p a b
      = p a * noisyMatrix q a b - if a = b then p a * noisyMatrix q a b else 0 := fun a b => by
    unfold flux
    split_ifs <;> ring
  simp only [masterRHS, h, sum_sub_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ite_true,
    ← mul_sum, sum_noisyMatrix, mul_one]
  ring

theorem isStationary_noisyDist (hq : q ≠ 1) :
    IsStationaryDistribution (noisyMatrix q) (noisyDist (L := L) (N := N) q) := fun η => by
  rw [masterRHS_noisyMatrix, sub_eq_zero]
  simp only [noisyDist, div_mul_eq_mul_div, ← sum_div,
    sum_noisyWeight_mul_noisyMatrix hq]

/-- A single car that moves. -/
private theorem noisyMatrix_exchange_pos (h0 : 0 < q) (h1 : q < 1) {x : ZMod L}
    (a : Sector L N) (hx : a.1 x = true) (hx' : a.1 (x + 1) = false) :
    0 < noisyMatrix q a (exchange x (x + 1) a) := by
  have hmem : {x} ⊆ movers a.1 := by simpa [mem_movers] using ⟨hx, hx'⟩
  have hjump : jump a.1 {x} = (exchange x (x + 1) a).1 := by
    have hne : x + 1 ≠ x := fun c => by
      rw [c, hx] at hx'
      exact Bool.true_eq_false_eq_False hx'
    funext y
    simp only [jump, exchange, mem_singleton, Function.comp_apply, sub_eq_iff_eq_add]
    rcases eq_or_ne y x with rfl | h
    · simp [hx']
    rcases eq_or_ne y (x + 1) with rfl | h'
    · simp [hne, hx]
    · rw [ite_eq_right h, ite_eq_right (add_comm x 1 ▸ h'), Equiv.swap_apply_of_ne_of_ne h h']
  refine sum_pos' (fun S _ => ?_) ⟨{x}, mem_powerset.2 hmem, ?_⟩
  · split_ifs
    exacts [mul_nonneg (pow_nonneg h0.le _) (pow_nonneg (sub_nonneg.2 h1.le) _), le_rfl]
  · rw [ite_eq_left hjump]
    exact mul_pos (pow_pos h0 _) (pow_pos (sub_pos.2 h1) _)

/-- **The chain is irreducible**: every configuration with `N` cars is reached from every other
one. -/
theorem isIrreducible_noisyMatrix (h0 : 0 < q) (h1 : q < 1) :
    IsIrreducible (noisyMatrix (L := L) (N := N) q) := by
  set R : Sector L N → Sector L N → Prop := fun a b => 0 < noisyMatrix q a b with hR
  have swap : ∀ (x : ZMod L) (a : Sector L N), ReflTransGen R a (exchange x (x + 1) a) := by
    intro x a
    by_cases h : a.1 x = a.1 (x + 1)
    · have : exchange x (x + 1) a = a := by
        refine Subtype.ext (funext fun i => ?_)
        simp only [exchange, Function.comp_apply, Equiv.swap_apply_def]
        split_ifs with h2 h3
        exacts [h2 ▸ h.symm, h3 ▸ h, rfl]
      rw [this]
    cases hx : a.1 x
    · have hx' : a.1 (x + 1) = true := by
        rw [← Bool.not_eq_false]
        exact fun c => h (hx.trans c.symm)
      have hstep := noisyMatrix_exchange_pos h0 h1 (x := x) (exchange x (x + 1) a)
        (by simpa [exchange] using hx') (by simpa [exchange] using hx)
      rw [exchange_involutive x (x + 1) a] at hstep
      exact reflTransGen_reverse_of_stationary (noisyMatrix_nonneg h0.le h1.le)
        (sum_noisyMatrix q) (noisyWeight_pos h1) (sum_noisyWeight_mul_noisyMatrix h1.ne) hstep
    · have hx' : a.1 (x + 1) = false := by
        rw [← Bool.not_eq_true]
        exact fun c => h (hx.trans c.symm)
      exact .single (noisyMatrix_exchange_pos h0 h1 a hx hx')
  intro η η'
  have reach : ReflTransGen R η η' := by
    induction isIrreducible_ringRates (L := L) (N := N) one_pos one_pos η η' with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hab.2.ne'
      have hb : exchange x (x + 1) a = b := by
        by_contra c
        exact hx (ite_eq_right c)
      exact ih.trans (hb ▸ swap x a)
  induction reach with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    rcases eq_or_ne a b with rfl | hne
    exacts [ih, ih.tail ⟨hne, hab⟩]

/-- **The only stationary distribution.** -/
theorem eq_noisyDist (h0 : 0 < q) (h1 : q < 1) (h : N ≤ L) {p : Sector L N → ℝ}
    (hp : IsDistribution p) (hstat : IsStationaryDistribution (noisyMatrix q) p) :
    p = noisyDist q := by
  have hr : IsRateMatrix (noisyMatrix (L := L) (N := N) q) := fun a b _ =>
    noisyMatrix_nonneg h0.le h1.le a b
  have hirr := isIrreducible_noisyMatrix (L := L) (N := N) h0 h1
  rw [eq_stationaryDistribution hr hirr hp hstat, eq_stationaryDistribution hr hirr
    (isDistribution_noisyDist h1 h) (isStationary_noisyDist h1.ne)]

/-- **For `q → 0` the stationary distribution becomes uniform**, as for the process in continuous
time. -/
theorem tendsto_noisyDist (η : Sector L N) :
    Tendsto (fun q => noisyDist q η) (𝓝 0) (𝓝 (uniform L N η)) := by
  have hw : ∀ η : Sector L N, Tendsto (fun q => noisyWeight q η) (𝓝 0) (𝓝 1) := fun η => by
    have h : ContinuousAt (fun q : ℝ => ((1 - q)⁻¹) ^ #(movers η.1)) 0 :=
      ((continuousAt_const.sub continuousAt_id).inv₀ (by simp)).pow _
    simpa [noisyWeight] using h.tendsto
  have : Nonempty (Sector L N) := ⟨η⟩
  have h : Tendsto (fun q => noisyWeight q η / ∑ η' : Sector L N, noisyWeight q η') (𝓝 0)
      (𝓝 (1 / ∑ _η' : Sector L N, (1 : ℝ))) :=
    (hw η).div (tendsto_finsetSum univ fun η' _ => hw η') (by simp)
  simpa only [noisyDist, uniform, sum_const, card_univ, nsmul_eq_mul, mul_one, one_div] using h

/-- There are configurations with one and with two cars that can move, if there are at least two
cars and two empty sites. -/
private theorem exists_movers_card_ne (hN : 2 ≤ N) (hNL : N + 2 ≤ L) :
    ∃ a b : Sector L N, #(movers a.1) = 1 ∧ #(movers b.1) = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  set η : ZMod L → Bool := fun x => decide (x.val < m + 2) with hη
  have cast : ∀ k < L, (k : ZMod L).val = k := fun k hk => ZMod.val_cast_of_lt hk
  have eq_cast : ∀ (x : ZMod L) (k : ℕ), k < L → (x = k ↔ x.val = k) := fun x k hk =>
    ⟨fun h => h ▸ cast k hk, fun h => h ▸ (ZMod.natCast_zmod_val x).symm⟩
  have succ : ∀ x : ZMod L, x.val + 1 < L → (x + 1).val = x.val + 1 := fun x hx => by
    have h := cast _ hx
    rwa [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at h
  have hcard : particleNumber η = m + 2 := by
    have : ({x | η x = true} : Finset (ZMod L)) = (range (m + 2)).image Nat.cast := by
      ext x
      simp only [hη, decide_eq_true_eq, mem_filter_univ, mem_image, mem_range]
      refine ⟨fun h => ⟨x.val, h, ZMod.natCast_zmod_val x⟩, ?_⟩
      rintro ⟨k, hk, rfl⟩
      rwa [cast k (by omega)]
    rw [particleNumber, this, card_image_of_injOn, card_range]
    intro i hi j hj hij
    rw [coe_range, Set.mem_Iio] at hi hj
    have := congrArg ZMod.val hij
    rwa [cast i (by omega), cast j (by omega)] at this
  set a : Sector L (m + 2) := ⟨η, hcard⟩
  refine ⟨a, exchange ((m + 1 : ℕ) : ZMod L) ((m + 2 : ℕ) : ZMod L) a, ?_, ?_⟩
  · rw [card_eq_one]
    refine ⟨((m + 1 : ℕ) : ZMod L), ?_⟩
    ext x
    rw [mem_movers, mem_singleton, eq_cast x _ (by omega)]
    have hx := ZMod.val_lt x
    simp only [a, hη, decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro ⟨h1, h2⟩
      rw [succ x (by omega)] at h2
      omega
    · intro h
      rw [succ x (by omega)]
      omega
  · have val : ∀ y : ZMod L,
        (exchange ((m + 1 : ℕ) : ZMod L) ((m + 2 : ℕ) : ZMod L) a).1 y = true
          ↔ y.val < m + 1 ∨ y.val = m + 2 := fun y => by
      have h1 := cast (m + 1) (by omega)
      have h2 := cast (m + 2) (by omega)
      simp only [exchange, Function.comp_apply, a, Equiv.swap_apply_def, eq_cast y (m + 1)
        (by omega), eq_cast y (m + 2) (by omega)]
      split_ifs with c1 c2
      · simp only [hη, h2, decide_eq_true_eq]
        omega
      · simp only [hη, h1, decide_eq_true_eq]
        omega
      · simp only [hη, decide_eq_true_eq]
        omega
    rw [card_eq_two]
    refine ⟨(m : ℕ), ((m + 2 : ℕ) : ZMod L), fun c => ?_, ?_⟩
    · have := congrArg ZMod.val c
      rw [cast m (by omega), cast (m + 2) (by omega)] at this
      omega
    ext x
    rw [mem_movers, mem_insert, mem_singleton, eq_cast x m (by omega),
      eq_cast x (m + 2) (by omega), ← Bool.not_eq_true, val, val]
    have hx := ZMod.val_lt x
    rcases lt_or_ge (x.val + 1) L with h | h
    · rw [succ x h]
      omega
    · have h0 : x + 1 = 0 := by
        have : ((x.val + 1 : ℕ) : ZMod L) = 0 := by
          rw [show x.val + 1 = L by omega, ZMod.natCast_self]
        rwa [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at this
      rw [h0, ZMod.val_zero]
      omega

/-- **Randomness correlates neighbouring sites**: for `0 < q < 1`, at least two cars and two empty
sites, the mean number of cars that can move is larger than in the uniform distribution. The flow
of the ring is `q / L` times this number. -/
theorem uniform_mean_lt_noisyDist_mean (h0 : 0 < q) (h1 : q < 1) (hN : 2 ≤ N)
    (hNL : N + 2 ≤ L) :
    ∑ η : Sector L N, uniform L N η * #(movers η.1)
      < ∑ η : Sector L N, noisyDist q η * #(movers η.1) := by
  have := nonempty_sector (L := L) (N := N) (by omega)
  obtain ⟨a, b, ha, hb⟩ := exists_movers_card_ne (L := L) hN hNL
  have hx : 1 < (1 - q)⁻¹ := one_lt_inv_iff₀.2 ⟨sub_pos.2 h1, by linarith⟩
  have mono : Monotone fun n : ℕ => ((1 - q)⁻¹) ^ n := fun _ _ h => pow_le_pow_right₀ hx.le h
  have key := sum_mul_sum_lt_card_mul_sum (f := fun η : Sector L N => (#(movers η.1) : ℝ))
    (g := noisyWeight q) (fun i j => by
      rcases le_total #(movers i.1) #(movers j.1) with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (by exact_mod_cast h))
          (sub_nonpos.2 (mono h))
      · exact mul_nonneg (sub_nonneg.2 (by exact_mod_cast h)) (sub_nonneg.2 (mono h)))
    (a := b) (b := a) (by
      simp only [noisyWeight, ha, hb, Nat.cast_ofNat, Nat.cast_one, pow_one]
      exact mul_pos (by norm_num) (sub_pos.2 (lt_self_pow₀ hx one_lt_two)))
  have hZ := sum_noisyWeight_pos (L := L) (N := N) h1 (by omega)
  have hc : (0 : ℝ) < Fintype.card (Sector L N) := Nat.cast_pos.2 Fintype.card_pos
  simp only [uniform, noisyDist, div_mul_eq_mul_div, ← sum_div, ← mul_sum]
  rw [inv_mul_eq_div, div_lt_div_iff₀ hc hZ]
  simp only [mul_comm (noisyWeight q _)]
  linarith [mul_comm (Fintype.card (Sector L N) : ℝ)
    (∑ η : Sector L N, (#(movers η.1) : ℝ) * noisyWeight q η)]

end PhysicsMath.StatisticalMechanics.Traffic
