module

public import Mathlib.Analysis.SpecificLimits.Basic
public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.Moves

/-!
# The symmetric exclusion process between two reservoirs

Particles on a chain of `L = n + 1` sites, at most one per site, jump to free neighbours with rate
`1`. At the left end a particle enters with rate `α` and leaves with rate `γ`; at the right end it
leaves with rate `β` and enters with rate `δ`. The reservoirs have the densities `ρ_a = α/(α+γ)`
and `ρ_b = δ/(β+δ)`. In a stationary state the density profile is linear and the current through
every bond is `J = (ρ_a - ρ_b) / (L + 1/(α+γ) + 1/(β+δ) - 1)`: for a long chain `L J → ρ_a - ρ_b`,
**Fick's law**. For `ρ_a = ρ_b` the stationary state is a product state with detailed balance.

## Physical assumptions
Those of `StochasticThermodynamics.Postulates`: a Markov jump process. The exclusion process is a
description of a system, not a further assumption. The rates satisfy `α, β, γ, δ ≥ 0` with
`α + γ > 0` and `β + δ > 0`: both reservoirs exchange particles with the system.

## Main definitions
- `Reservoirs`, `boundaryRates`, `density`, `boundaryCurrent`, `productState`

## Main results
- `generator_occupation`: the equation of the densities
- `density_eq`, `current_eq`: **the linear profile and the current**
- `bond_current`: the current through every bond
- `tendsto_length_mul_current`: **Fick's law**
- `isStationary_productState`, `productState_detailedBalance`: equilibrium

## References
- B. Derrida, *Non-equilibrium steady states: fluctuations and large deviations of the density and
  of the current*, J. Stat. Mech. P07023 (2007)
-/

@[expose] public section

open Finset Filter
open scoped Topology
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.ExclusionProcesses

/-- The rates of exchange with the two reservoirs. -/
structure Reservoirs where
  /-- The rate at which a particle enters at the left end. -/
  α : ℝ
  /-- The rate at which a particle leaves at the left end. -/
  γ : ℝ
  /-- The rate at which a particle leaves at the right end. -/
  β : ℝ
  /-- The rate at which a particle enters at the right end. -/
  δ : ℝ
  α_nonneg : 0 ≤ α
  γ_nonneg : 0 ≤ γ
  β_nonneg : 0 ≤ β
  δ_nonneg : 0 ≤ δ
  /-- The left reservoir exchanges particles with the system. -/
  left_pos : 0 < α + γ
  /-- The right reservoir exchanges particles with the system. -/
  right_pos : 0 < β + δ

variable {n : ℕ} (R : Reservoirs)

/-- The density `ρ_a = α/(α+γ)` of the left reservoir. -/
noncomputable def Reservoirs.leftDensity : ℝ := R.α / (R.α + R.γ)

/-- The density `ρ_b = δ/(β+δ)` of the right reservoir. -/
noncomputable def Reservoirs.rightDensity : ℝ := R.δ / (R.β + R.δ)

/-! ### The moves of a chain with open ends -/

/-- The moves of an open chain of `n + 1` sites: an exchange across one of the `n` bonds, or a
change at the left (`false`) or the right (`true`) end. -/
abbrev ChainMove (n : ℕ) : Type := Fin n ⊕ Bool

/-- The site of an end of the chain. -/
def endSite (n : ℕ) (b : Bool) : Fin (n + 1) := if b then Fin.last n else 0

/-- What a move does to a configuration. -/
def chainMove (m : ChainMove n) (η : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  m.elim (fun x => η ∘ Equiv.swap x.castSucc x.succ)
    fun b => Function.update η (endSite n b) (!η (endSite n b))

theorem chainMove_involutive (m : ChainMove n) : Function.Involutive (chainMove m) := by
  intro η
  rcases m with x | b
  · funext i
    simp only [chainMove, Sum.elim_inl, Function.comp_apply, Equiv.swap_apply_self]
  · simp only [chainMove, Sum.elim_inr, Function.update_self, Bool.not_not,
      Function.update_idem, Function.update_eq_self]

/-- The rates of the moves of the symmetric process between two reservoirs. -/
def boundaryRate (m : ChainMove n) (η : Fin (n + 1) → Bool) : ℝ :=
  m.elim (fun _ => 1) fun b =>
    if η (endSite n b) then (if b then R.β else R.γ) else (if b then R.δ else R.α)

/-- The rates of the symmetric exclusion process between two reservoirs. -/
def boundaryRates : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) → ℝ :=
  moveRates chainMove (boundaryRate R)

theorem boundaryRate_nonneg (m : ChainMove n) (η : Fin (n + 1) → Bool) :
    0 ≤ boundaryRate R m η := by
  rcases m with x | b
  · exact zero_le_one
  · simp only [boundaryRate, Sum.elim_inr]
    split_ifs
    exacts [R.β_nonneg, R.γ_nonneg, R.δ_nonneg, R.α_nonneg]

theorem isRateMatrix_boundaryRates : IsRateMatrix (boundaryRates (n := n) R) :=
  isRateMatrix_moveRates (boundaryRate_nonneg R)

/-- The density of particles at the site `i` in the distribution `p`. -/
def density {σ : Type*} [Fintype σ] [DecidableEq σ] (p : (σ → Bool) → ℝ) (i : σ) : ℝ :=
  meanOf p fun η => occupation η i

/-! ### The equation of the densities -/

/-- The occupations of the two reservoirs and of the sites, numbered `0, 1, …, n + 2`: the value at
`0` is `α`, at `n + 2` it is `δ`, and in between it is the occupation of a site. -/
def extended (η : Fin (n + 1) → Bool) (k : ℕ) : ℝ :=
  if k = 0 then R.α else if h : k < n + 2 then occupation η ⟨k - 1, by omega⟩ else R.δ

theorem extended_site (η : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    extended R η (i + 1) = occupation η i := by
  have h : (i : ℕ) + 1 < n + 2 := by omega
  rw [extended, ite_eq_right (Nat.succ_ne_zero _), dite_eq_left h]
  congr 1

/-- The exchanges change the occupation of `i` by what flows in from its neighbours. -/
theorem sum_exchange_occupation (η : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    ∑ x : Fin n, (occupation (η ∘ Equiv.swap x.castSucc x.succ) i - occupation η i)
      = (if h : (i : ℕ) < n then occupation η ⟨i + 1, by omega⟩ - occupation η i else 0)
        + if h : 0 < (i : ℕ) then occupation η ⟨i - 1, by omega⟩ - occupation η i else 0 := by
  have hterm : ∀ x : Fin n,
      occupation (η ∘ Equiv.swap x.castSucc x.succ) i - occupation η i
        = (if x.castSucc = i then occupation η x.succ - occupation η i else 0)
          + if x.succ = i then occupation η x.castSucc - occupation η i else 0 := by
    intro x
    have hne : x.castSucc ≠ x.succ := Fin.castSucc_lt_succ.ne
    have hval : occupation (η ∘ Equiv.swap x.castSucc x.succ) i
        = occupation η (Equiv.swap x.castSucc x.succ i) := by
      simp only [occupation, Function.comp_apply]
    rw [hval]
    by_cases h1 : x.castSucc = i
    · rw [ite_eq_left h1, ite_eq_right (h1 ▸ hne.symm), add_zero, ← h1, Equiv.swap_apply_left]
    by_cases h2 : x.succ = i
    · rw [ite_eq_right h1, ite_eq_left h2, zero_add, ← h2, Equiv.swap_apply_right]
    rw [ite_eq_right h1, ite_eq_right h2, Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2),
      sub_self,
      add_zero]
  rw [sum_congr rfl fun x _ => hterm x, sum_add_distrib]
  congr 1
  · split_ifs with h
    · rw [sum_eq_single ⟨i, h⟩]
      · rw [ite_eq_left (show (⟨i, h⟩ : Fin n).castSucc = i from Fin.ext rfl)]
        congr 2
      · exact fun x _ hx => ite_eq_right fun hc => hx (Fin.ext (by simp [← hc]))
      · exact fun hc => absurd (mem_univ _) hc
    · refine sum_eq_zero fun x _ => ite_eq_right fun hc => h ?_
      rw [← hc]
      exact x.isLt
  · split_ifs with h
    · have hi : (i : ℕ) - 1 < n := by omega
      rw [sum_eq_single ⟨i - 1, hi⟩]
      · rw [ite_eq_left (Fin.ext (by simp only [Fin.val_succ]; omega))]
        congr 2
      · exact fun x _ hx => ite_eq_right fun hc => hx (Fin.ext (by simp [← hc]))
      · exact fun hc => absurd (mem_univ _) hc
    · refine sum_eq_zero fun x _ => ite_eq_right fun hc => h ?_
      rw [← hc]
      simp

private theorem occupation_update_not (η : Fin (n + 1) → Bool) (i j : Fin (n + 1)) :
    occupation (Function.update η j (!η j)) i - occupation η i
      = if j = i then 1 - 2 * occupation η i else 0 := by
  split_ifs with h
  · subst h
    simp only [occupation, Function.update_self]
    cases η j <;> norm_num
  · simp only [occupation, Function.update_of_ne (Ne.symm h), sub_self]

private theorem end_term (η : Fin (n + 1) → Bool) (i : Fin (n + 1)) (b : Bool) :
    boundaryRate R (.inr b) η * (occupation (chainMove (.inr b) η) i - occupation η i)
      = if endSite n b = i then
          (if b then R.δ else R.α) * (1 - occupation η i)
            - (if b then R.β else R.γ) * occupation η i
        else 0 := by
  simp only [boundaryRate, chainMove, Sum.elim_inr, occupation_update_not]
  split_ifs with h h1 <;> subst_vars <;> simp_all [occupation] <;> norm_num

/-- **The equation of the densities**: the occupation of the site `i` changes on average by the
currents from its two sides. -/
theorem generator_occupation (η : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    generatorOn chainMove (boundaryRate R) (fun η => occupation η i) η
      = (if h : (i : ℕ) < n then occupation η ⟨i + 1, by omega⟩ - occupation η i else 0)
        + (if h : 0 < (i : ℕ) then occupation η ⟨i - 1, by omega⟩ - occupation η i else 0)
        + (if (i : ℕ) = 0 then R.α * (1 - occupation η i) - R.γ * occupation η i else 0)
        + (if (i : ℕ) = n then R.δ * (1 - occupation η i) - R.β * occupation η i else 0) := by
  have h0 : endSite n false = i ↔ (i : ℕ) = 0 := by
    rw [endSite, ite_eq_right Bool.false_ne_true, eq_comm, Fin.ext_iff, Fin.val_zero]
  have h1 : endSite n true = i ↔ (i : ℕ) = n := by
    rw [endSite, ite_eq_left rfl, eq_comm, Fin.ext_iff, Fin.val_last]
  have hbulk : ∑ x : Fin n, boundaryRate R (.inl x) η
        * (occupation (chainMove (.inl x) η) i - occupation η i)
      = ∑ x : Fin n, (occupation (η ∘ Equiv.swap x.castSucc x.succ) i - occupation η i) :=
    sum_congr rfl fun x _ => one_mul _
  rw [generatorOn, Fintype.sum_sum_type, hbulk, sum_exchange_occupation, Fintype.sum_bool,
    end_term, end_term]
  simp only [h0, h1, ite_true, Bool.false_eq_true, ite_false]
  ring

/-! ### The stationary profile -/

/-- The stationary current `J = (ρ_a - ρ_b) / (L + 1/(α+γ) + 1/(β+δ) - 1)` with `L = n + 1`. -/
noncomputable def boundaryCurrent (n : ℕ) : ℝ :=
  (R.leftDensity - R.rightDensity) / (n + (R.α + R.γ)⁻¹ + (R.β + R.δ)⁻¹)

private theorem denominator_pos (n : ℕ) :
    0 < (n : ℝ) + (R.α + R.γ)⁻¹ + (R.β + R.δ)⁻¹ :=
  add_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (inv_pos.2 R.left_pos))
    (inv_pos.2 R.right_pos)

/-- The currents of a stationary state: the current through every bond and into the right reservoir
equals the current that enters from the left. -/
private theorem currents_of_balance (ρ : ℕ → ℝ) (J : ℝ)
    (h : ∀ i ≤ n, (if i < n then ρ (i + 1) - ρ i else 0)
      + (if 0 < i then ρ (i - 1) - ρ i else 0)
      + (if i = 0 then J else 0)
      + (if i = n then R.δ * (1 - ρ i) - R.β * ρ i else 0) = 0) :
    (∀ k < n, ρ k - ρ (k + 1) = J) ∧ (R.β + R.δ) * ρ n - R.δ = J := by
  have hbond : ∀ k < n, ρ k - ρ (k + 1) = J := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := h 0 (Nat.zero_le _)
      rw [ite_eq_left hk, ite_eq_right (lt_irrefl 0), ite_eq_left rfl, ite_eq_right hk.ne] at h0
      rw [zero_add]
      linarith
    | succ k ih =>
      intro hk
      have h1 := h (k + 1) hk.le
      rw [ite_eq_left hk, ite_eq_left k.succ_pos, ite_eq_right k.succ_ne_zero, ite_eq_right hk.ne,
        Nat.add_sub_cancel] at h1
      linarith [ih (by omega)]
  refine ⟨hbond, ?_⟩
  have hn := h n le_rfl
  rw [ite_eq_right (lt_irrefl n), ite_eq_left (rfl : n = n)] at hn
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · rw [ite_eq_right (show ¬0 < n by omega), ite_eq_left h0] at hn
    linarith
  · rw [ite_eq_left h0, ite_eq_right h0.ne'] at hn
    have h1 := hbond (n - 1) (by omega)
    rw [Nat.sub_add_cancel h0] at h1
    linarith

variable {p : (Fin (n + 1) → Bool) → ℝ}

/-- The balance of the densities in a stationary state. -/
private theorem balance (hp : IsDistribution p)
    (hstat : IsStationaryDistribution (boundaryRates R) p) (i : Fin (n + 1)) :
    (if h : (i : ℕ) < n then density p ⟨i + 1, by omega⟩ - density p i else 0)
      + (if h : 0 < (i : ℕ) then density p ⟨i - 1, by omega⟩ - density p i else 0)
      + (if (i : ℕ) = 0 then R.α - (R.α + R.γ) * density p i else 0)
      + (if (i : ℕ) = n then R.δ * (1 - density p i) - R.β * density p i else 0) = 0 := by
  have h := isStationary_iff.1 hstat fun η => occupation η i
  have hsub : ∀ j k : Fin (n + 1), ∑ η, p η * (occupation η j - occupation η k)
      = density p j - density p k := fun j k => by
    simp only [density, meanOf, mul_sub, sum_sub_distrib]
  have hres : ∀ a b : ℝ, ∑ η, p η * (a * (1 - occupation η i) - b * occupation η i)
      = a - (a + b) * density p i := fun a b => by
    have h1 : ∀ η, p η * (a * (1 - occupation η i) - b * occupation η i)
        = a * p η - (a + b) * (p η * occupation η i) := fun η => by ring
    rw [sum_congr rfl fun η _ => h1 η, sum_sub_distrib, ← mul_sum, ← mul_sum, hp.sum_eq_one,
      mul_one, density, meanOf]
  have hite : ∀ (c : Prop) [Decidable c] (g : c → (Fin (n + 1) → Bool) → ℝ),
      ∑ η, p η * (if h : c then g h η else 0) = if h : c then ∑ η, p η * g h η else 0 := by
    intro c _ g
    split_ifs
    · rfl
    · simp
  have hite' : ∀ (c : Prop) [Decidable c] (g : (Fin (n + 1) → Bool) → ℝ),
      ∑ η, p η * (if c then g η else 0) = if c then ∑ η, p η * g η else 0 := by
    intro c _ g
    split_ifs
    · rfl
    · simp
  simp only [meanOf, generator_occupation, mul_add, sum_add_distrib, hite, hite', hsub, hres] at h
  have hright : R.δ - (R.δ + R.β) * density p i
      = R.δ * (1 - density p i) - R.β * density p i := by ring
  rwa [hright] at h

/-- The densities as a function on the natural numbers. -/
private def profile (p : (Fin (n + 1) → Bool) → ℝ) (k : ℕ) : ℝ :=
  density p ⟨min k n, by omega⟩

private theorem profile_of_le {k : ℕ} (hk : k ≤ n) :
    profile p k = density p ⟨k, by omega⟩ := by
  unfold profile
  simp only [min_eq_left hk]

private theorem currents (hp : IsDistribution p)
    (hstat : IsStationaryDistribution (boundaryRates R) p) :
    (∀ k < n, profile p k - profile p (k + 1) = R.α - (R.α + R.γ) * profile p 0)
      ∧ (R.β + R.δ) * profile p n - R.δ = R.α - (R.α + R.γ) * profile p 0 := by
  refine currents_of_balance R (profile p) _ fun i hi => ?_
  have h := balance R hp hstat ⟨i, by omega⟩
  dsimp only at h
  have hi' := profile_of_le (p := p) hi
  have h1 : (if i < n then profile p (i + 1) - profile p i else 0)
      = if h : i < n then density p ⟨i + 1, by omega⟩ - density p ⟨i, by omega⟩ else 0 := by
    split_ifs with h
    · rw [profile_of_le (Nat.succ_le_of_lt h), hi']
    · rfl
  have h2 : (if 0 < i then profile p (i - 1) - profile p i else 0)
      = if h : 0 < i then density p ⟨i - 1, by omega⟩ - density p ⟨i, by omega⟩ else 0 := by
    split_ifs with h
    · rw [profile_of_le (by omega), hi']
    · rfl
  have h3 : (if i = 0 then R.α - (R.α + R.γ) * profile p 0 else 0)
      = if i = 0 then R.α - (R.α + R.γ) * density p ⟨i, by omega⟩ else 0 := by
    split_ifs with h
    · subst h
      rw [hi']
    · rfl
  rw [h1, h2, h3, hi']
  exact h

/-- The current that enters from the left and the density of the first site. -/
private theorem current_and_density (hp : IsDistribution p)
    (hstat : IsStationaryDistribution (boundaryRates R) p) :
    R.α - (R.α + R.γ) * profile p 0 = boundaryCurrent R n ∧
      ∀ k ≤ n, profile p k
        = R.leftDensity - boundaryCurrent R n * ((R.α + R.γ)⁻¹ + k) := by
  obtain ⟨hbond, hright⟩ := currents R hp hstat
  set J := R.α - (R.α + R.γ) * profile p 0 with hJ
  have hlin : ∀ k ≤ n, profile p k = profile p 0 - k * J := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h1 := hbond k (by omega)
      have h2 := ih (by omega)
      push_cast
      linarith
  have ha := R.left_pos.ne'
  have hb := R.right_pos.ne'
  have h0 : profile p 0 = R.leftDensity - J * (R.α + R.γ)⁻¹ := by
    rw [hJ, Reservoirs.leftDensity]
    field_simp
    ring
  have hJeq : J = boundaryCurrent R n := by
    have h1 : profile p n = R.rightDensity + J * (R.β + R.δ)⁻¹ := by
      rw [Reservoirs.rightDensity, ← hright]
      field_simp
      ring
    rw [hlin n le_rfl, h0] at h1
    rw [boundaryCurrent, eq_div_iff (denominator_pos R n).ne']
    linear_combination -h1
  refine ⟨hJeq, fun k hk => ?_⟩
  rw [hlin k hk, h0, ← hJeq]
  ring

/-- **The stationary density profile is linear**: at the site `i = 0, …, n` it is
`ρ_a - J (i + 1/(α+γ))`. -/
theorem density_eq (hp : IsDistribution p)
    (hstat : IsStationaryDistribution (boundaryRates R) p) (i : Fin (n + 1)) :
    density p i = R.leftDensity - boundaryCurrent R n * ((R.α + R.γ)⁻¹ + i) := by
  have hi : (i : ℕ) ≤ n := by omega
  rw [← (current_and_density R hp hstat).2 i hi, profile_of_le hi]

/-- **The stationary current** that enters from the left reservoir. -/
theorem current_eq (hp : IsDistribution p)
    (hstat : IsStationaryDistribution (boundaryRates R) p) :
    R.α - (R.α + R.γ) * density p 0 = boundaryCurrent R n := by
  have h := (current_and_density R hp hstat).1
  rwa [profile_of_le (Nat.zero_le n)] at h

/-- The mean current `ρ(x) - ρ(x+1)` through every bond is the same, and it is the current into the
right reservoir. -/
theorem bond_current (hp : IsDistribution p)
    (hstat : IsStationaryDistribution (boundaryRates R) p) :
    (∀ x : Fin n, density p x.castSucc - density p x.succ = boundaryCurrent R n)
      ∧ (R.β + R.δ) * density p (Fin.last n) - R.δ = boundaryCurrent R n := by
  obtain ⟨hbond, hright⟩ := currents R hp hstat
  rw [(current_and_density R hp hstat).1] at hbond hright
  refine ⟨fun x => ?_, ?_⟩
  · have h := hbond x x.isLt
    rwa [profile_of_le x.isLt.le, profile_of_le (Nat.succ_le_of_lt x.isLt)] at h
  · rwa [profile_of_le le_rfl] at hright

/-- There is a stationary distribution, to which the statements above apply. -/
theorem exists_stationary (n : ℕ) :
    ∃ p : (Fin (n + 1) → Bool) → ℝ,
      IsDistribution p ∧ IsStationaryDistribution (boundaryRates R) p :=
  exists_stationaryDistribution (isRateMatrix_boundaryRates R)

/-- **Fick's law**: the current times the length of the chain tends to the difference of the
densities of the reservoirs. -/
theorem tendsto_length_mul_current :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * boundaryCurrent R n) atTop
      (𝓝 (R.leftDensity - R.rightDensity)) := by
  set Δ := R.leftDensity - R.rightDensity with hΔ
  set c := (R.α + R.γ)⁻¹ + (R.β + R.δ)⁻¹ with hc
  have hlim : Tendsto (fun n : ℕ => Δ + Δ * (1 - c) / ((n : ℝ) + c)) atTop (𝓝 Δ) := by
    simpa using (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_add Δ
  refine hlim.congr fun n => ?_
  have h := (denominator_pos R n).ne'
  rw [add_assoc, ← hc] at h
  rw [boundaryCurrent, add_assoc, ← hc, ← hΔ]
  field_simp
  ring

/-! ### Equilibrium -/

/-- The product state in which every site is occupied with probability `ρ`, independently. -/
def productState {σ : Type*} [Fintype σ] (ρ : σ → ℝ) (η : σ → Bool) : ℝ :=
  ∏ i, if η i then ρ i else 1 - ρ i

theorem isDistribution_productState {σ : Type*} [Fintype σ] [DecidableEq σ] {ρ : σ → ℝ}
    (h0 : ∀ i, 0 ≤ ρ i) (h1 : ∀ i, ρ i ≤ 1) : IsDistribution (productState ρ) := by
  refine ⟨fun η => prod_nonneg fun i _ => ?_, ?_⟩
  · split_ifs
    exacts [h0 i, sub_nonneg.2 (h1 i)]
  · unfold productState
    rw [← Fintype.prod_sum fun i (b : Bool) => if b then ρ i else 1 - ρ i]
    exact prod_eq_one fun i _ => by
      rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, add_sub_cancel]

/-- For equal densities of the reservoirs every move is balanced in the product state. -/
private theorem productState_balance {ρ : ℝ} (ha : R.leftDensity = ρ) (hb : R.rightDensity = ρ)
    (m : ChainMove n) (η : Fin (n + 1) → Bool) :
    productState (fun _ => ρ) η * boundaryRate R m η
      = productState (fun _ => ρ) (chainMove m η) * boundaryRate R m (chainMove m η) := by
  rcases m with x | b
  · have h : productState (fun _ => ρ) (chainMove (.inl x) η) = productState (fun _ => ρ) η :=
      Equiv.prod_comp (Equiv.swap x.castSucc x.succ) fun i => if η i then ρ else 1 - ρ
    rw [h]
    simp only [boundaryRate, Sum.elim_inl]
  set j := endSite n b with hj
  set rest := ∏ i ∈ univ.erase j, (if η i then ρ else 1 - ρ) with hrest
  have h1 : productState (fun _ => ρ) η = (if η j then ρ else 1 - ρ) * rest :=
    (mul_prod_erase univ (fun i => if η i then ρ else 1 - ρ) (mem_univ j)).symm
  have h2 : productState (fun _ => ρ) (chainMove (.inr b) η)
      = (if !η j then ρ else 1 - ρ) * rest := by
    rw [productState, ← mul_prod_erase univ _ (mem_univ j)]
    simp only [chainMove, Sum.elim_inr, ← hj, Function.update_self]
    congr 1
    exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  have h3 : chainMove (.inr b) η j = !η j := by
    simp only [chainMove, Sum.elim_inr, ← hj, Function.update_self]
  have hres : (1 - ρ) * (if b then R.δ else R.α) = ρ * (if b then R.β else R.γ) := by
    have hl := R.left_pos.ne'
    have hr := R.right_pos.ne'
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      rw [← ha, Reservoirs.leftDensity]
      field_simp
      ring
    · simp only [ite_true]
      rw [← hb, Reservoirs.rightDensity]
      field_simp
      ring
  simp only [boundaryRate, Sum.elim_inr, ← hj, h1, h2, h3]
  cases η j <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
  · linear_combination rest * hres
  · linear_combination -rest * hres

/-- **Equilibrium**: for equal reservoir densities the product state satisfies detailed balance. -/
theorem productState_detailedBalance {ρ : ℝ} (ha : R.leftDensity = ρ) (hb : R.rightDensity = ρ)
    (η η' : Fin (n + 1) → Bool) :
    flux (boundaryRates R) (productState fun _ => ρ) η η'
      = flux (boundaryRates R) (productState fun _ => ρ) η' η :=
  flux_eq_flux_of_move chainMove_involutive (productState_balance R ha hb) η η'

/-- For equal reservoir densities the product state is stationary. -/
theorem isStationary_productState {ρ : ℝ} (ha : R.leftDensity = ρ) (hb : R.rightDensity = ρ) :
    IsStationaryDistribution (boundaryRates (n := n) R) (productState fun _ => ρ) :=
  isStationary_of_flux_eq (productState_detailedBalance R ha hb)

end PhysicsMath.StatisticalMechanics.ExclusionProcesses
