module

public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.BoundaryDriven

/-!
# Long-range correlations out of equilibrium

For the symmetric exclusion process between two reservoirs with `α + γ = β + δ = 1` the occupations
of two sites `i < j` (counted `1, …, L`) are correlated in the stationary state:

`⟨τ_i τ_j⟩ - ⟨τ_i⟩ ⟨τ_j⟩ = -(ρ_a - ρ_b)² i (L + 1 - j) / (L (L + 1)²)`.

The correlation is of order `1/L` between sites at distances of order `L`; it vanishes exactly in
equilibrium.

## Physical assumptions
Those of `BoundaryDriven.lean`; in addition `α + γ = 1` and `β + δ = 1`, which makes each reservoir
act like one more site with a fixed mean occupation.

## Main results
- `correlation_eq`

## Not covered
Other rates of the reservoirs and correlations of more than two sites.

## References
- B. Derrida, *Non-equilibrium steady states: fluctuations and large deviations of the density and
  of the current*, J. Stat. Mech. P07023 (2007)
-/

@[expose] public section

open Finset
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.ExclusionProcesses

variable {n : ℕ} (R : Reservoirs) {p : (Fin (n + 1) → Bool) → ℝ}

/-- A function on the pairs `a < b` of `0, …, n + 2` that vanishes if `a = 0` or `b = n + 2` and is
the mean of its neighbours elsewhere is nonpositive. -/
private theorem nonpos_of_mean_value {D : ℕ → ℕ → ℝ}
    (hleft : ∀ b, b ≤ n + 2 → D 0 b = 0) (hright : ∀ a, a < n + 2 → D a (n + 2) = 0)
    (hbulk : ∀ a b, 0 < a → a + 1 < b → b < n + 2 →
      D (a - 1) b + D (a + 1) b + D a (b - 1) + D a (b + 1) - 4 * D a b = 0)
    (hadj : ∀ a, 0 < a → a + 1 < n + 2 → D (a - 1) (a + 1) + D a (a + 2) - 2 * D a (a + 1) = 0) :
    ∀ a b, a < b → b ≤ n + 2 → D a b ≤ 0 := by
  set s := (range (n + 3) ×ˢ range (n + 3)).filter fun x => x.1 < x.2 with hs
  have hmem : ∀ a b, a < b → b ≤ n + 2 → (a, b) ∈ s := fun a b hab hb => by
    rw [hs, mem_filter, mem_product, mem_range, mem_range]
    exact ⟨⟨by omega, by omega⟩, hab⟩
  obtain ⟨m, hm, hmax⟩ := exists_max_image s (fun x => D x.1 x.2)
    ⟨(0, 1), hmem 0 1 one_pos (by omega)⟩
  set M := D m.1 m.2 with hM
  have hle : ∀ a b, a < b → b ≤ n + 2 → D a b ≤ M := fun a b hab hb =>
    hmax (a, b) (hmem a b hab hb)
  suffices h : M ≤ 0 from fun a b hab hb => (hle a b hab hb).trans h
  -- the maximum is passed on to the left neighbour, down to the boundary
  have key : ∀ a b, a < b → b ≤ n + 2 → D a b = M → M ≤ 0 := by
    intro a
    induction a with
    | zero => exact fun b _ hb h => (h ▸ hleft b hb).le
    | succ a ih =>
      intro b hab hb h
      rcases hb.eq_or_lt with rfl | hb'
      · exact (h ▸ hright _ hab).le
      rcases (Nat.succ_le_of_lt hab).eq_or_lt with hadj' | hfar
      · subst hadj'
        have h1 := hadj (a + 1) a.succ_pos hb'
        rw [Nat.add_sub_cancel, h] at h1
        have h2 := hle a (a + 1 + 1) (by omega) hb
        have h3 := hle (a + 1) (a + 1 + 2) (by omega) (by omega)
        exact ih (a + 1 + 1) (by omega) hb (le_antisymm h2 (by linarith))
      · have h1 := hbulk (a + 1) b a.succ_pos hfar hb'
        rw [Nat.add_sub_cancel, h] at h1
        have h2 := hle a b (by omega) hb
        have h3 := hle (a + 1 + 1) b hfar hb
        have h4 := hle (a + 1) (b - 1) (by omega) (by omega)
        have h5 := hle (a + 1) (b + 1) (by omega) (by omega)
        exact ih b (by omega) hb (le_antisymm h2 (by linarith))
  have h := (mem_filter.1 hm)
  rw [mem_product, mem_range, mem_range] at h
  exact key m.1 m.2 h.2 (by omega) hM.symm

/-- The equation of a site, with the reservoirs as additional sites. -/
private theorem generator_extended (h1 : R.α + R.γ = 1) (h2 : R.β + R.δ = 1)
    (η : Fin (n + 1) → Bool) {k : ℕ} (hk : 0 < k) (hk' : k < n + 2) :
    generatorOn chainMove (boundaryRate R) (fun η => extended R η k) η
      = extended R η (k - 1) + extended R η (k + 1) - 2 * extended R η k := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), k = i + 1 := ⟨⟨k - 1, by omega⟩, by simp; omega⟩
  have hfun : (fun η => extended R η k) = fun η => occupation η i := by
    funext η
    rw [hi, extended_site]
  rw [hfun, generator_occupation, hi, Nat.add_sub_cancel, extended_site]
  have hγ : R.γ = 1 - R.α := by linarith
  have hβ : R.β = 1 - R.δ := by linarith
  have hin : (i : ℕ) < n + 1 := i.isLt
  have hleft : extended R η i
      = if h : 0 < (i : ℕ) then occupation η ⟨i - 1, by omega⟩ else R.α := by
    split_ifs with h
    · rw [extended, ite_eq_right h.ne', dite_eq_left (by omega : (i : ℕ) < n + 2)]
    · rw [extended, ite_eq_left (by omega : (i : ℕ) = 0)]
  have hright : extended R η (i + 1 + 1)
      = if h : (i : ℕ) < n then occupation η ⟨i + 1, by omega⟩ else R.δ := by
    split_ifs with h
    · exact extended_site R η ⟨i + 1, by omega⟩
    · rw [extended, ite_eq_right (Nat.succ_ne_zero _),
        dite_eq_right (by omega : ¬(i : ℕ) + 1 + 1 < n + 2)]
  rw [hleft, hright, hγ, hβ]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0 <;>
    rcases (Nat.lt_succ_iff.1 hin).lt_or_eq with hn | hn
  · rw [dite_eq_left hn, dite_eq_right (by omega : ¬0 < (i : ℕ)), dite_eq_left hn,
      dite_eq_right (by omega : ¬0 < (i : ℕ)), ite_eq_left h0, ite_eq_right hn.ne]
    ring
  · rw [dite_eq_right (by omega : ¬(i : ℕ) < n), dite_eq_right (by omega : ¬0 < (i : ℕ)),
      dite_eq_right (by omega : ¬0 < (i : ℕ)), dite_eq_right (by omega : ¬(i : ℕ) < n),
      ite_eq_left h0, ite_eq_left hn]
    ring
  · rw [dite_eq_left hn, dite_eq_left h0, dite_eq_left h0, dite_eq_left hn,
      ite_eq_right h0.ne', ite_eq_right hn.ne]
    ring
  · rw [dite_eq_right (by omega : ¬(i : ℕ) < n), dite_eq_left h0, dite_eq_left h0,
      dite_eq_right (by omega : ¬(i : ℕ) < n), ite_eq_right h0.ne', ite_eq_left hn]
    ring

/-- How a move changes the occupation of a site. -/
private theorem exchange_change (η : Fin (n + 1) → Bool) (x : Fin n) (i : Fin (n + 1)) :
    occupation (chainMove (.inl x) η) i - occupation η i
      = if x.castSucc = i then occupation η x.succ - occupation η x.castSucc
        else if x.succ = i then occupation η x.castSucc - occupation η x.succ else 0 := by
  have hval : occupation (chainMove (.inl x) η) i
      = occupation η (Equiv.swap x.castSucc x.succ i) := by
    simp only [occupation, chainMove, Sum.elim_inl, Function.comp_apply]
    congr
  rw [hval]
  split_ifs with h h'
  · rw [← h, Equiv.swap_apply_left]
  · rw [← h', Equiv.swap_apply_right]
  · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm h) (Ne.symm h'), sub_self]

/-- Two different sites change together only by the exchange of the two, if they are
neighbours. -/
private theorem sum_change_mul_change (η : Fin (n + 1) → Bool) {i j : Fin (n + 1)}
    (hij : (i : ℕ) < j) :
    ∑ m, boundaryRate R m η * ((occupation (chainMove m η) i - occupation η i)
        * (occupation (chainMove m η) j - occupation η j))
      = if (j : ℕ) = i + 1 then -(occupation η i - occupation η j) ^ 2 else 0 := by
  have hne : i ≠ j := fun h => hij.ne (congrArg Fin.val h)
  have hend : ∀ b, (occupation (chainMove (.inr b) η) i - occupation η i)
      * (occupation (chainMove (.inr b) η) j - occupation η j) = 0 := by
    intro b
    have h : ∀ k, endSite n b ≠ k → occupation (chainMove (.inr b) η) k - occupation η k = 0 := by
      intro k hk
      simp only [occupation, chainMove, Sum.elim_inr, Function.update_of_ne (Ne.symm hk), sub_self]
    by_cases hi : endSite n b = i
    · rw [h j (hi ▸ hne), mul_zero]
    · rw [h i hi, zero_mul]
  have hbond : ∀ x : Fin n, (occupation (chainMove (.inl x) η) i - occupation η i)
      * (occupation (chainMove (.inl x) η) j - occupation η j)
        = if x.castSucc = i ∧ x.succ = j then -(occupation η i - occupation η j) ^ 2 else 0 := by
    intro x
    rw [exchange_change, exchange_change]
    have hx : (x.succ : ℕ) = x.castSucc + 1 := by simp
    by_cases h : x.castSucc = i ∧ x.succ = j
    · obtain ⟨rfl, rfl⟩ := h
      rw [ite_eq_left rfl, ite_eq_right hne, ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩]
      ring
    rw [ite_eq_right h]
    by_cases h1 : x.castSucc = i
    · have h2 : x.castSucc ≠ j := h1 ▸ hne
      have h3 : x.succ ≠ j := fun hc => h ⟨h1, hc⟩
      rw [ite_eq_right h2, ite_eq_right h3, mul_zero]
    by_cases h2 : x.succ = i
    · have h3 : x.castSucc ≠ j := fun hc => by
        rw [h2] at hx
        rw [hc] at hx
        omega
      have h4 : x.succ ≠ j := h2 ▸ hne
      rw [ite_eq_right h3, ite_eq_right h4, mul_zero]
    rw [ite_eq_right h1, ite_eq_right h2, zero_mul]
  rw [Fintype.sum_sum_type, sum_eq_zero (s := univ) (f := fun b : Bool =>
    boundaryRate R (.inr b) η * ((occupation (chainMove (.inr b) η) i - occupation η i)
      * (occupation (chainMove (.inr b) η) j - occupation η j)))
    (fun b _ => by rw [hend, mul_zero]), add_zero]
  have h1 : ∀ x : Fin n, boundaryRate R (.inl x) η
      * ((occupation (chainMove (.inl x) η) i - occupation η i)
        * (occupation (chainMove (.inl x) η) j - occupation η j))
      = if x.castSucc = i ∧ x.succ = j then -(occupation η i - occupation η j) ^ 2 else 0 :=
    fun x => by rw [hbond]; exact one_mul _
  rw [sum_congr rfl fun x _ => h1 x]
  split_ifs with h
  · have hi : (i : ℕ) < n := by omega
    rw [sum_eq_single ⟨i, hi⟩]
    · exact ite_eq_left ⟨Fin.ext rfl, Fin.ext (by simp [h])⟩
    · exact fun x _ hx => ite_eq_right fun hc => hx (Fin.ext (by simp [← hc.1]))
    · exact fun hc => absurd (mem_univ _) hc
  · refine sum_eq_zero fun x _ => ite_eq_right fun hc => h ?_
    rw [← hc.1, ← hc.2]
    simp

/-- The equation of the product of two occupations. -/
private theorem generator_extended_mul (h1 : R.α + R.γ = 1) (h2 : R.β + R.δ = 1)
    (η : Fin (n + 1) → Bool) {a b : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < n + 2) :
    generatorOn chainMove (boundaryRate R) (fun η => extended R η a * extended R η b) η
      = extended R η b * (extended R η (a - 1) + extended R η (a + 1) - 2 * extended R η a)
        + extended R η a * (extended R η (b - 1) + extended R η (b + 1) - 2 * extended R η b)
        - if b = a + 1 then (extended R η a - extended R η b) ^ 2 else 0 := by
  rw [← generator_extended R h1 h2 η ha (hab.trans hb),
    ← generator_extended R h1 h2 η (ha.trans hab) hb]
  obtain ⟨i, rfl⟩ : ∃ i : Fin (n + 1), a = i + 1 := ⟨⟨a - 1, by omega⟩, by simp; omega⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin (n + 1), b = j + 1 :=
    ⟨⟨b - 1, by omega⟩, by simp; omega⟩
  have hij : (i : ℕ) < j := by omega
  simp only [generatorOn, extended_site]
  have hcross := sum_change_mul_change R η hij
  have hsplit : ∀ m, boundaryRate R m η
        * (occupation (chainMove m η) i * occupation (chainMove m η) j
          - occupation η i * occupation η j)
      = occupation η j * (boundaryRate R m η * (occupation (chainMove m η) i - occupation η i))
        + occupation η i * (boundaryRate R m η * (occupation (chainMove m η) j - occupation η j))
        + boundaryRate R m η * ((occupation (chainMove m η) i - occupation η i)
          * (occupation (chainMove m η) j - occupation η j)) := fun m => by ring
  rw [sum_congr rfl fun m _ => hsplit m, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    hcross]
  simp only [Nat.add_right_cancel_iff]
  split_ifs <;> ring

/-- `⟨τ_a τ_b⟩`, with the reservoirs as the sites `0` and `n + 2`. -/
private def pairMean (p : (Fin (n + 1) → Bool) → ℝ) (a b : ℕ) : ℝ :=
  meanOf p fun η => extended R η a * extended R η b

/-- The stationary two-point function. -/
private noncomputable def pairExact (n a b : ℕ) : ℝ :=
  let Δ := R.leftDensity - R.rightDensity
  (R.leftDensity - Δ * a / (n + 2)) * (R.leftDensity - Δ * b / (n + 2))
    - Δ ^ 2 * a * (n + 2 - b) / ((n + 1) * (n + 2) ^ 2)

private theorem leftDensity_eq (h1 : R.α + R.γ = 1) : R.leftDensity = R.α := by
  rw [Reservoirs.leftDensity, h1, div_one]

private theorem rightDensity_eq (h2 : R.β + R.δ = 1) : R.rightDensity = R.δ := by
  rw [Reservoirs.rightDensity, h2, div_one]

private theorem mean_extended (h1 : R.α + R.γ = 1) (h2 : R.β + R.δ = 1) (hp : IsDistribution p)
    (hstat : IsStationaryDistribution (boundaryRates R) p) {k : ℕ} (hk : k ≤ n + 2) :
    meanOf p (fun η => extended R η k)
      = R.leftDensity - (R.leftDensity - R.rightDensity) * k / (n + 2) := by
  have hconst : ∀ c : ℝ, meanOf p (fun _ => c) = c := fun c => by
    rw [meanOf, ← sum_mul, hp.sum_eq_one, one_mul]
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · have h : (fun η => extended R η 0) = fun _ : Fin (n + 1) → Bool => R.α :=
      funext fun η => ite_eq_left rfl
    rw [h, hconst, Nat.cast_zero, mul_zero, zero_div, sub_zero, leftDensity_eq R h1]
  rcases hk.eq_or_lt with rfl | hk'
  · have h : (fun η => extended R η (n + 2)) = fun _ : Fin (n + 1) → Bool => R.δ :=
      funext fun η => by
        rw [extended, ite_eq_right (by omega : n + 2 ≠ 0), dite_eq_right (lt_irrefl _)]
    rw [h, hconst, Nat.cast_add, Nat.cast_ofNat, mul_div_cancel_right₀ _ hn, sub_sub_cancel,
      rightDensity_eq R h2]
  obtain ⟨i, rfl⟩ : ∃ i : Fin (n + 1), k = i + 1 := ⟨⟨k - 1, by omega⟩, by simp; omega⟩
  have h : (fun η => extended R η (i + 1)) = fun η => occupation η i :=
    funext fun η => extended_site R η i
  have hd := density_eq R hp hstat i
  rw [density] at hd
  rw [h, hd, boundaryCurrent, h1, h2, inv_one, Nat.cast_add, Nat.cast_one]
  have : (n : ℝ) + 1 + 1 = n + 2 := by ring
  rw [this]
  ring

/-- The mean of a combination of products of occupations of the pairs. -/
private theorem pair_balance (h1 : R.α + R.γ = 1) (h2 : R.β + R.δ = 1)
    (hstat : IsStationaryDistribution (boundaryRates R) p) {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hb : b < n + 2) :
    (a + 1 < b → pairMean R p (a - 1) b + pairMean R p (a + 1) b + pairMean R p a (b - 1)
        + pairMean R p a (b + 1) - 4 * pairMean R p a b = 0) ∧
      (b = a + 1 → pairMean R p (a - 1) b + pairMean R p a (b + 1) - 2 * pairMean R p a b = 0) := by
  have h := isStationary_iff.1 hstat fun η => extended R η a * extended R η b
  constructor
  · intro hfar
    have hg : ∀ η, generatorOn chainMove (boundaryRate R)
          (fun η => extended R η a * extended R η b) η
        = extended R η (a - 1) * extended R η b + extended R η (a + 1) * extended R η b
          + extended R η a * extended R η (b - 1) + extended R η a * extended R η (b + 1)
          - 4 * (extended R η a * extended R η b) := fun η => by
      rw [generator_extended_mul R h1 h2 η ha hab hb, ite_eq_right (by omega : ¬b = a + 1)]
      ring
    rw [← h]
    simp only [pairMean, meanOf, hg, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun η _ => by ring
  · intro hadj
    have hg : ∀ η, generatorOn chainMove (boundaryRate R)
          (fun η => extended R η a * extended R η b) η
        = extended R η (a - 1) * extended R η b + extended R η a * extended R η (b + 1)
          - 2 * (extended R η a * extended R η b) := fun η => by
      rw [generator_extended_mul R h1 h2 η ha hab hb, ite_eq_left hadj]
      have e1 : a + 1 = b := hadj.symm
      have e2 : b - 1 = a := by omega
      rw [e1, e2]
      ring
    rw [← h]
    simp only [pairMean, meanOf, hg, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun η _ => by ring

private theorem pairMean_eq (h1 : R.α + R.γ = 1) (h2 : R.β + R.δ = 1) (hp : IsDistribution p)
    (hstat : IsStationaryDistribution (boundaryRates R) p) {a b : ℕ} (hab : a < b)
    (hb : b ≤ n + 2) : pairMean R p a b = pairExact R n a b := by
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  set D : ℕ → ℕ → ℝ := fun a b => pairMean R p a b - pairExact R n a b with hD
  have hleft : ∀ b, b ≤ n + 2 → D 0 b = 0 := fun b hb => by
    have h : pairMean R p 0 b = R.α * meanOf p fun η => extended R η b := by
      rw [pairMean, meanOf, meanOf, mul_sum]
      exact sum_congr rfl fun η _ => by
        rw [show extended R η 0 = R.α from ite_eq_left rfl]
        ring
    simp only [hD, h, mean_extended R h1 h2 hp hstat hb, pairExact, ← leftDensity_eq R h1,
      Nat.cast_zero]
    ring
  have hright : ∀ a, a < n + 2 → D a (n + 2) = 0 := fun a ha => by
    have h : pairMean R p a (n + 2) = R.δ * meanOf p fun η => extended R η a := by
      rw [pairMean, meanOf, meanOf, mul_sum]
      exact sum_congr rfl fun η _ => by
        have hδ : extended R η (n + 2) = R.δ := by
          rw [extended, ite_eq_right (by omega : n + 2 ≠ 0), dite_eq_right (lt_irrefl _)]
        rw [hδ]
        ring
    simp only [hD, h, mean_extended R h1 h2 hp hstat ha.le, pairExact, ← rightDensity_eq R h2,
      Nat.cast_add, Nat.cast_ofNat]
    field_simp
    ring
  have hbulk : ∀ a b, 0 < a → a + 1 < b → b < n + 2 →
      D (a - 1) b + D (a + 1) b + D a (b - 1) + D a (b + 1) - 4 * D a b = 0 := by
    intro a b ha hfar hb
    have h := (pair_balance R h1 h2 hstat ha (by omega) hb).1 hfar
    have hex : pairExact R n (a - 1) b + pairExact R n (a + 1) b + pairExact R n a (b - 1)
        + pairExact R n a (b + 1) - 4 * pairExact R n a b = 0 := by
      simp only [pairExact, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 1 ≤ b),
        Nat.cast_add, Nat.cast_one]
      ring
    simp only [hD]
    linear_combination h - hex
  have hadj : ∀ a, 0 < a → a + 1 < n + 2 →
      D (a - 1) (a + 1) + D a (a + 2) - 2 * D a (a + 1) = 0 := by
    intro a ha hb
    have h := (pair_balance R h1 h2 hstat ha (Nat.lt_succ_self a) hb).2 rfl
    have hex : pairExact R n (a - 1) (a + 1) + pairExact R n a (a + 2)
        - 2 * pairExact R n a (a + 1) = 0 := by
      simp only [pairExact, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_add, Nat.cast_one,
        Nat.cast_ofNat]
      field_simp
      ring
    simp only [hD]
    linear_combination h - hex
  have hle := nonpos_of_mean_value hleft hright hbulk hadj a b hab hb
  have hge := nonpos_of_mean_value (n := n) (D := fun a b => -D a b)
    (fun b hb => by rw [hleft b hb, neg_zero]) (fun a ha => by rw [hright a ha, neg_zero])
    (fun a b ha hfar hb => by linear_combination -hbulk a b ha hfar hb)
    (fun a ha hb => by linear_combination -hadj a ha hb) a b hab hb
  exact sub_eq_zero.1 (le_antisymm hle (neg_nonpos.1 hge))

/-- **The stationary correlation of two sites** `i < j` (counted from `0`, `L = n + 1`):
`-(ρ_a - ρ_b)² (i + 1) (L - j) / (L (L + 1)²)`. -/
theorem correlation_eq (h1 : R.α + R.γ = 1) (h2 : R.β + R.δ = 1) (hp : IsDistribution p)
    (hstat : IsStationaryDistribution (boundaryRates R) p) {i j : Fin (n + 1)} (hij : i < j) :
    meanOf p (fun η => occupation η i * occupation η j) - density p i * density p j
      = -((R.leftDensity - R.rightDensity) ^ 2 * (i + 1) * (n + 1 - j)
        / ((n + 1) * (n + 2) ^ 2)) := by
  have hij' : (i : ℕ) < j := hij
  have hpair := pairMean_eq R h1 h2 hp hstat (a := i + 1) (b := j + 1) (by omega) (by omega)
  have hmean : ∀ k : Fin (n + 1), density p k
      = R.leftDensity - (R.leftDensity - R.rightDensity) * ((k : ℝ) + 1) / (n + 2) := fun k => by
    have h := mean_extended R h1 h2 hp hstat (k := k + 1) (by omega)
    rw [Nat.cast_add, Nat.cast_one] at h
    rw [← h, density]
    simp only [extended_site]
  have hfun : (fun η => extended R η (i + 1) * extended R η (j + 1))
      = fun η => occupation η i * occupation η j :=
    funext fun η => by rw [extended_site, extended_site]
  rw [pairMean, hfun] at hpair
  rw [hpair, hmean, hmean, pairExact, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  ring

end PhysicsMath.StatisticalMechanics.ExclusionProcesses
