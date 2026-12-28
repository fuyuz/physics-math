module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecificLimits.Basic
public import PhysicsMath.Mathematics.CoinParity
public import PhysicsMath.StatisticalMechanics.Irreversibility.KacRing

/-!
# The ring of Kac: what holds on average, and for a typical large ring

Every link carries a marker with probability `μ`, independently. The **average over the markers**
of the mean colour obeys Boltzmann's law `E Δ t = (1 - 2μ)^t Δ 0` for `t ≤ N`, and
`E Δ t = (1 - 2μ)^(2N - t) Δ 0` for `N ≤ t ≤ 2N`, when the average grows again. The variance is
at most `(2t - 1)/N`, uniformly in the initial colours. So for a large ring all but a small part of
the arrangements of markers follow Boltzmann's law at a fixed time, although every single ring
returns after `2N` steps.

## Physical assumptions
The ring of Kac (`KacRing`). That the markers are random and independent is a choice of the
ensemble of rings; the motion of each ring is deterministic. Time is discrete.

## Main definitions
- `markerAverage`, `markerProbability`: average and probability over the arrangements of markers

## Main results
- `markerAverage_magnetization`, `markerAverage_magnetization_late`: the average colour
- `markerAverage_sq_magnetization_sub_le`: the variance
- `markerProbability_magnetization_sub_le`: Chebyshev's bound
- `tendsto_markerProbability_magnetization`: large rings obey Boltzmann's law

## Not covered
Times that grow with `N`; an almost sure statement along a sequence of rings.

## References
- G. A. Gottwald, M. Oliver, *Boltzmann's dilemma: an introduction to statistical mechanics via
  the Kac ring*, SIAM Rev. **51**, 613 (2009)
-/

@[expose] public section

open Finset Filter PhysicsMath.Mathematics
open scoped symmDiff Topology

namespace PhysicsMath.StatisticalMechanics.Irreversibility

variable {N : ℕ}

/-- The arrangement of markers in which the links in `S` are marked. -/
def markerSign (S : Finset (ZMod N)) (i : ZMod N) : ℤˣ := if i ∈ S then -1 else 1

variable [NeZero N] {μ : ℝ} {t : ℕ}

/-- The average of `f` over the arrangements of markers, when every link is marked with
probability `μ`, independently of the others. -/
noncomputable def markerAverage (μ : ℝ) (f : (ZMod N → ℤˣ) → ℝ) : ℝ :=
  ∑ S : Finset (ZMod N), coinWeight (fun _ => μ) S * f (markerSign S)

open Classical in
/-- The probability that the markers have the property `A`. -/
noncomputable def markerProbability (μ : ℝ) (A : (ZMod N → ℤˣ) → Prop) : ℝ :=
  markerAverage μ fun ε => if A ε then 1 else 0

theorem markerAverage_const (c : ℝ) : markerAverage (N := N) μ (fun _ => c) = c := by
  rw [markerAverage, ← sum_mul, sum_coinWeight, one_mul]

theorem markerAverage_sum {ι : Type*} (s : Finset ι) (f : ι → (ZMod N → ℤˣ) → ℝ) :
    markerAverage μ (fun ε => ∑ a ∈ s, f a ε) = ∑ a ∈ s, markerAverage μ (f a) := by
  simp only [markerAverage, mul_sum]
  exact sum_comm

theorem markerAverage_mul_const (f : (ZMod N → ℤˣ) → ℝ) (c : ℝ) :
    markerAverage μ (fun ε => f ε * c) = markerAverage μ f * c := by
  simp only [markerAverage, sum_mul, mul_assoc]

theorem markerAverage_mono (h0 : 0 ≤ μ) (h1 : μ ≤ 1) {f g : (ZMod N → ℤˣ) → ℝ}
    (h : ∀ ε, f ε ≤ g ε) : markerAverage μ f ≤ markerAverage μ g :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _)
    (mul_nonneg (prod_nonneg fun _ _ => h0) (prod_nonneg fun _ _ => sub_nonneg.2 h1))

/-- The mean of a product of markers at distinct links. -/
theorem markerAverage_prod (μ : ℝ) (s : Finset (ZMod N)) :
    markerAverage μ (fun ε => signValue (∏ i ∈ s, ε i)) = (1 - 2 * μ) ^ s.card := by
  have h : ∀ S : Finset (ZMod N),
      signValue (∏ i ∈ s, markerSign S i) = (-1) ^ (s ∩ S).card := by
    intro S
    simp only [markerSign, prod_ite_mem, prod_const]
    simp [signValue]
  simp only [markerAverage, h]
  rw [sum_coinWeight_mul_neg_one_pow, prod_const]

/-- The links passed in `t` steps by the ball that starts at `j`. -/
def windowSet (t : ℕ) (j : ZMod N) : Finset (ZMod N) := (range t).image fun k : ℕ => j + k

omit [NeZero N] in
private theorem injOn_window (ht : t ≤ N) (j : ZMod N) :
    Set.InjOn (fun k : ℕ => j + (k : ZMod N)) (range t : Set ℕ) := by
  intro a ha b hb h
  have h' := congrArg ZMod.val (add_left_cancel h)
  rwa [ZMod.val_natCast_of_lt ((mem_range.1 ha).trans_le ht),
    ZMod.val_natCast_of_lt ((mem_range.1 hb).trans_le ht)] at h'

omit [NeZero N] in
theorem card_windowSet (ht : t ≤ N) (j : ZMod N) : (windowSet t j).card = t := by
  rw [windowSet, card_image_of_injOn (injOn_window ht j), card_range]

omit [NeZero N] in
theorem windowProduct_eq_prod_windowSet (ht : t ≤ N) (ε : ZMod N → ℤˣ) (j : ZMod N) :
    windowProduct ε t j = ∏ i ∈ windowSet t j, ε i :=
  (prod_image (injOn_window ht j)).symm

omit [NeZero N] in
/-- For `N ≤ t ≤ 2N` the markers passed twice cancel, and `2N - t` markers remain. -/
theorem windowProduct_late (h1 : N ≤ t) (h2 : t ≤ 2 * N) (ε : ZMod N → ℤˣ) (j : ZMod N) :
    windowProduct ε t j = windowProduct ε (2 * N - t) (j + (t - N : ℕ)) := by
  have hadd : ∀ (a b : ℕ) (l : ZMod N),
      windowProduct ε (a + b) l = windowProduct ε a l * windowProduct ε b (l + a) := by
    intro a b l
    simp only [windowProduct, prod_range_add, Nat.cast_add, add_assoc]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b, hb⟩ : ∃ b, N = a + b := Nat.exists_eq_add_of_le (by omega)
  have e1 : 2 * N - (N + a) = b := by omega
  have e2 : N + a - N = a := by omega
  have hN : windowProduct ε N j = windowProduct ε a j * windowProduct ε b (j + a) := by
    rw [← hadd, ← hb]
  rw [e1, e2, hadd, ZMod.natCast_self, add_zero, hN, mul_right_comm, Int.units_mul_self, one_mul]

private theorem markerAverage_magnetization_of (η : ZMod N → ℤˣ) (c : ℝ)
    (h : ∀ j : ZMod N,
      markerAverage μ (fun ε => signValue (windowProduct ε t j)) = c) :
    markerAverage μ (fun ε => magnetization ((kacStep ε)^[t] η)) = c * magnetization η := by
  have e : (fun ε : ZMod N → ℤˣ => magnetization ((kacStep ε)^[t] η))
      = fun ε => ∑ j, signValue (windowProduct ε t j) * (signValue (η j) / N) := by
    funext ε
    rw [magnetization_iterate, sum_div]
    exact sum_congr rfl fun j _ => mul_div_assoc _ _ _
  rw [e, markerAverage_sum]
  simp only [markerAverage_mul_const, h, ← mul_sum, ← sum_div, magnetization]

/-- **The average over the markers obeys Boltzmann's law** up to the time `N`. -/
theorem markerAverage_magnetization (ht : t ≤ N) (η : ZMod N → ℤˣ) :
    markerAverage μ (fun ε => magnetization ((kacStep ε)^[t] η))
      = (1 - 2 * μ) ^ t * magnetization η := by
  refine markerAverage_magnetization_of η _ fun j => ?_
  simp only [windowProduct_eq_prod_windowSet ht]
  rw [markerAverage_prod, card_windowSet ht]

/-- **After the time `N` the average grows again** and is back at time `2N`. -/
theorem markerAverage_magnetization_late (h1 : N ≤ t) (h2 : t ≤ 2 * N) (η : ZMod N → ℤˣ) :
    markerAverage μ (fun ε => magnetization ((kacStep ε)^[t] η))
      = (1 - 2 * μ) ^ (2 * N - t) * magnetization η := by
  have h : 2 * N - t ≤ N := by omega
  refine markerAverage_magnetization_of η _ fun j => ?_
  simp only [windowProduct_late h1 h2, windowProduct_eq_prod_windowSet h]
  rw [markerAverage_prod, card_windowSet h]

private theorem markerAverage_covariance (ht : t ≤ N) (j l : ZMod N) :
    markerAverage μ (fun ε =>
        (signValue (windowProduct ε t j) - (1 - 2 * μ) ^ t)
          * (signValue (windowProduct ε t l) - (1 - 2 * μ) ^ t))
      = (1 - 2 * μ) ^ (windowSet t j ∆ windowSet t l).card - (1 - 2 * μ) ^ (2 * t) := by
  set q := 1 - 2 * μ with hq
  have hmean : ∀ j : ZMod N,
      markerAverage μ (fun ε => signValue (windowProduct ε t j)) = q ^ t := by
    intro j
    simp only [windowProduct_eq_prod_windowSet ht]
    rw [markerAverage_prod, card_windowSet ht]
  have e : (fun ε : ZMod N → ℤˣ => (signValue (windowProduct ε t j) - q ^ t)
        * (signValue (windowProduct ε t l) - q ^ t))
      = fun ε => signValue (∏ i ∈ windowSet t j ∆ windowSet t l, ε i)
        + signValue (windowProduct ε t j) * (-q ^ t)
        + signValue (windowProduct ε t l) * (-q ^ t) + q ^ (2 * t) := by
    funext ε
    rw [← prod_mul_prod_eq_prod_symmDiff (fun i => Int.units_mul_self (ε i)), signValue_mul,
      ← windowProduct_eq_prod_windowSet ht, ← windowProduct_eq_prod_windowSet ht]
    ring
  have hadd : ∀ f g : (ZMod N → ℤˣ) → ℝ,
      markerAverage μ (fun ε => f ε + g ε) = markerAverage μ f + markerAverage μ g := by
    intro f g
    simp only [markerAverage, mul_add, sum_add_distrib]
  rw [e, hadd, hadd, hadd, markerAverage_prod, markerAverage_mul_const,
    markerAverage_mul_const, markerAverage_const, hmean, hmean]
  ring

private theorem sum_covariance_le (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (ht1 : 1 ≤ t) (ht : t ≤ N)
    (η : ZMod N → ℤˣ) (j : ZMod N) :
    ∑ l, ((1 - 2 * μ) ^ (windowSet t j ∆ windowSet t l).card - (1 - 2 * μ) ^ (2 * t))
        * (signValue (η j) * signValue (η l)) ≤ 2 * t - 1 := by
  set q := 1 - 2 * μ with hq
  -- only the windows that start less than `t` sites away overlap with the window of `j`
  set near : Finset (ZMod N) := (range (2 * t - 1)).image fun k : ℕ => j + k - (t - 1 : ℕ)
    with hnear
  have hfar : ∀ l, l ∉ near → (windowSet t j ∩ windowSet t l).card = 0 := by
    intro l hl
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨hij, hil⟩ := mem_inter.1 hi
    obtain ⟨a, ha, haj⟩ := mem_image.1 hij
    obtain ⟨b, hb, hbl⟩ := mem_image.1 hil
    rw [mem_range] at ha hb
    refine hl (mem_image.2 ⟨a + (t - 1) - b, mem_range.2 (by omega), ?_⟩)
    have hc : ((a + (t - 1) - b : ℕ) : ZMod N) = a + (t - 1 : ℕ) - b := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
    rw [hc]
    linear_combination haj - hbl
  have hterm : ∀ l, (q ^ (windowSet t j ∆ windowSet t l).card - q ^ (2 * t))
      * (signValue (η j) * signValue (η l)) ≤ if l ∈ near then 1 else 0 := by
    intro l
    have hcard := card_symmDiff_add_two_mul_card_inter (windowSet t j) (windowSet t l)
    rw [card_windowSet ht, card_windowSet ht] at hcard
    split_ifs with hl
    · have hq2 : q ^ 2 ≤ 1 := by
        rw [hq]
        nlinarith
      obtain ⟨m, hm⟩ : ∃ m, (windowSet t j ∆ windowSet t l).card = 2 * m :=
        ⟨t - (windowSet t j ∩ windowSet t l).card, by omega⟩
      have hmt : m ≤ t := by omega
      rw [hm, pow_mul, pow_mul]
      have hle : (q ^ 2) ^ t ≤ (q ^ 2) ^ m := pow_le_pow_of_le_one (sq_nonneg q) hq2 hmt
      have hm1 : (q ^ 2) ^ m ≤ 1 := pow_le_one₀ (sq_nonneg q) hq2
      have ht0 : 0 ≤ (q ^ 2) ^ t := pow_nonneg (sq_nonneg q) t
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_signValue, abs_signValue, mul_one, mul_one,
        abs_of_nonneg (sub_nonneg.2 hle)]
      linarith
    · rw [hfar l hl, mul_zero, add_zero, ← two_mul] at hcard
      rw [hcard, sub_self, zero_mul]
  refine (sum_le_sum fun l _ => hterm l).trans ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_one]
  have hc : near.card ≤ 2 * t - 1 := card_image_le.trans (card_range _).le
  have h' : (near.card : ℝ) ≤ (2 * t - 1 : ℕ) := by exact_mod_cast hc
  rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h'

/-- **The variance of the mean colour** is at most `(2t - 1)/N`, for every initial state. -/
theorem markerAverage_sq_magnetization_sub_le (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (ht1 : 1 ≤ t)
    (ht : t ≤ N) (η : ZMod N → ℤˣ) :
    markerAverage μ (fun ε => (magnetization ((kacStep ε)^[t] η)
        - (1 - 2 * μ) ^ t * magnetization η) ^ 2) ≤ (2 * t - 1) / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set q := 1 - 2 * μ with hq
  have e : (fun ε : ZMod N → ℤˣ =>
        (magnetization ((kacStep ε)^[t] η) - q ^ t * magnetization η) ^ 2)
      = fun ε => ∑ j, ∑ l, (signValue (windowProduct ε t j) - q ^ t)
          * (signValue (windowProduct ε t l) - q ^ t)
          * (signValue (η j) * signValue (η l) / (N : ℝ) ^ 2) := by
    funext ε
    have hd : magnetization ((kacStep ε)^[t] η) - q ^ t * magnetization η
        = ∑ j, (signValue (windowProduct ε t j) - q ^ t) * signValue (η j) / N := by
      rw [magnetization_iterate, magnetization, ← mul_div_assoc, ← sub_div, mul_sum,
        ← sum_sub_distrib, sum_div]
      simp only [sub_mul]
    rw [hd, sq, sum_mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
  rw [e, markerAverage_sum]
  simp only [markerAverage_sum, markerAverage_mul_const]
  simp only [hq, markerAverage_covariance ht]
  simp only [← mul_div_assoc, ← sum_div]
  have hsum := sum_le_sum fun j (_ : j ∈ (univ : Finset (ZMod N))) =>
    sum_covariance_le h0 h1 ht1 ht η j
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hsum
  calc _ ≤ (N : ℝ) * (2 * t - 1) / (N : ℝ) ^ 2 := by gcongr
    _ = (2 * t - 1) / N := by field_simp

/-- **Chebyshev's bound**: the probability that the mean colour differs from Boltzmann's value
by more than `δ`. -/
theorem markerProbability_magnetization_sub_le (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (ht1 : 1 ≤ t)
    (ht : t ≤ N) (η : ZMod N → ℤˣ) {δ : ℝ} (hδ : 0 < δ) :
    markerProbability μ (fun ε => δ < |magnetization ((kacStep ε)^[t] η)
        - (1 - 2 * μ) ^ t * magnetization η|) ≤ (2 * t - 1) / N / δ ^ 2 := by
  classical
  rw [le_div_iff₀ (by positivity), markerProbability, ← markerAverage_mul_const]
  refine (markerAverage_mono h0 h1 fun ε => ?_).trans
    (markerAverage_sq_magnetization_sub_le h0 h1 ht1 ht η)
  split_ifs with h
  · rw [one_mul]
    exact (pow_le_pow_left₀ hδ.le h.le 2).trans_eq (sq_abs _)
  · rw [zero_mul]
    exact sq_nonneg _

/-- **Large rings obey Boltzmann's law**: at a fixed time the probability of a deviation larger
than `δ` tends to zero as the size of the ring grows, for any sequence of initial colours. -/
theorem tendsto_markerProbability_magnetization (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (t : ℕ)
    (η : (N : ℕ) → ZMod (N + 1) → ℤˣ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N => markerProbability μ fun ε : ZMod (N + 1) → ℤˣ =>
        δ < |magnetization ((kacStep ε)^[t] (η N))
          - (1 - 2 * μ) ^ t * magnetization (η N)|) atTop (𝓝 0) := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · refine tendsto_const_nhds.congr fun N => ?_
    simp [markerProbability, markerAverage, hδ.le.not_gt]
  have hlim : Tendsto (fun N : ℕ => (2 * (t : ℝ) - 1) / (N + 1 : ℕ) / δ ^ 2) atTop (𝓝 0) := by
    have := ((tendsto_const_div_atTop_nhds_zero_nat (2 * (t : ℝ) - 1)).comp
      (tendsto_add_atTop_nat 1)).div_const (δ ^ 2)
    rwa [zero_div] at this
  refine squeeze_zero' (Eventually.of_forall fun N => ?_) ?_ hlim
  · refine le_of_eq_of_le (markerAverage_const (N := N + 1) (μ := μ) 0).symm
      (markerAverage_mono h0 h1 fun ε => ?_)
    split_ifs <;> norm_num
  · filter_upwards [eventually_ge_atTop t] with N hN
    exact markerProbability_magnetization_sub_le h0 h1 ht1 (hN.trans N.le_succ) (η N) hδ

end PhysicsMath.StatisticalMechanics.Irreversibility
