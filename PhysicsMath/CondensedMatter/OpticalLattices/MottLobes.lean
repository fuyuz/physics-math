module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

/-!
# Bosons in an optical lattice: the Mott insulator is stable inside its lobe

Bosons in a lattice with the on-site repulsion `U`, the hopping `J` to `z` neighbours and the
chemical potential `μ`. In the **Gutzwiller ansatz** every site is in the same state
`∑ f_n |n⟩`, and the energy per site is

`∑ |f_n|² (U n(n-1)/2 - μn) - zJ |∑ √(n+1) f̄_n f_{n+1}|²`, `∑ |f_n|² = 1`,

with finitely many `f_n ≠ 0`. For `U(n-1) < μ < Un` put

`c = (n+1)/(Un - μ) + n/(μ - U(n-1))`.

The state with exactly `n` atoms on every site is **a strict local minimum, up to a phase, if
`zJ c < 1`**. Inside, the density stays `n` whatever `μ` is: a Mott insulator. The other side of
the boundary and the tip of the lobe are in `MottBoundary.lean`.

## Physical assumptions
- Input: the Bose–Hubbard model, and the product ansatz of Gutzwiller with a translation-invariant
  state (an approximation, exact in infinite dimension).

## Not covered
The exact ground state of the Bose–Hubbard model, the superfluid state outside the lobes and the
order of the transition, the points `zJ c = 1`, the trap, the relation of `U` and `J` to the depth
of the lattice.

## Main definitions
- `onSiteEnergy`, `orderParameter`, `gutzwillerEnergy`, `IsSiteState`, `fluctuation`, `lobe`

## Main results
- `mott_of_fluctuation_eq_zero`, `density_of_fluctuation_eq_zero`: the density is an integer
- `mott_isStrictLocalMin`: **the Mott state is stable inside the lobe**

## References
- M. P. A. Fisher, P. B. Weichman, G. Grinstein, D. S. Fisher, *Boson localization and the
  superfluid-insulator transition*, Phys. Rev. B **40**, 546 (1989)
- D. Jaksch, C. Bruder, J. I. Cirac, C. W. Gardiner, P. Zoller, *Cold bosonic atoms in optical
  lattices*, Phys. Rev. Lett. **81**, 3108 (1998)
- M. Greiner, O. Mandel, T. Esslinger, T. W. Hänsch, I. Bloch, *Quantum phase transition from a
  superfluid to a Mott insulator in a gas of ultracold atoms*, Nature **415**, 39 (2002)
-/

@[expose] public section

open Finset Complex
open scoped ComplexConjugate

namespace PhysicsMath.CondensedMatter.OpticalLattices

variable {U μ t : ℝ} {N n : ℕ} {f : ℕ → ℂ}

/-- The energy `U n(n-1)/2 - μn` of `n` atoms on a site. -/
noncomputable def onSiteEnergy (U μ : ℝ) (n : ℕ) : ℝ :=
  U * n * (n - 1) / 2 - μ * n

/-- A normalized state of a site with at most `N` atoms. -/
def IsSiteState (N : ℕ) (f : ℕ → ℂ) : Prop :=
  ∑ m ∈ range (N + 1), ‖f m‖ ^ 2 = 1

/-- The mean value `⟨a⟩ = ∑ √(m+1) f̄_m f_{m+1}` of the annihilation operator. -/
noncomputable def orderParameter (N : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ m ∈ range N, (√(m + 1) : ℂ) * conj (f m) * f (m + 1)

/-- **The Gutzwiller energy per site**, with `t = zJ`. -/
noncomputable def gutzwillerEnergy (U μ t : ℝ) (N : ℕ) (f : ℕ → ℂ) : ℝ :=
  (∑ m ∈ range (N + 1), ‖f m‖ ^ 2 * onSiteEnergy U μ m) - t * ‖orderParameter N f‖ ^ 2

/-- The weight of the occupations other than `n`: the distance from the Mott state. -/
noncomputable def fluctuation (N n : ℕ) (f : ℕ → ℂ) : ℝ :=
  ∑ m ∈ (range (N + 1)).erase n, ‖f m‖ ^ 2

/-- The quantity `(n+1)/(Un - μ) + n/(μ - U(n-1))` that fixes the boundary of the lobe. -/
noncomputable def lobe (U μ : ℝ) (n : ℕ) : ℝ :=
  (n + 1) / (U * n - μ) + n / (μ - U * (n - 1))

/-- At distance zero the state is the Mott state: `|f_n| = 1`, and it has the energy of `n` atoms
and no order parameter. -/
theorem mott_of_fluctuation_eq_zero (hn : n ≤ N) (h : IsSiteState N f)
    (h0 : fluctuation N n f = 0) :
    ‖f n‖ = 1 ∧ (∀ m ≤ N, m ≠ n → f m = 0) ∧ orderParameter N f = 0 ∧
      gutzwillerEnergy U μ t N f = onSiteEnergy U μ n := by
  have zero : ∀ m ≤ N, m ≠ n → f m = 0 := fun m hm hmn => by
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0 m
      (mem_erase.2 ⟨hmn, mem_range.2 (by omega)⟩)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 this)
  have mem : n ∈ range (N + 1) := mem_range.2 (by omega)
  have norm : ‖f n‖ ^ 2 = 1 := by
    have e := add_sum_erase (range (N + 1)) (fun m => ‖f m‖ ^ 2) mem
    rw [← fluctuation, h0, add_zero, h] at e
    exact e
  have alpha : orderParameter N f = 0 := by
    refine sum_eq_zero fun m hm => ?_
    rw [mem_range] at hm
    by_cases e : m = n
    · rw [zero (m + 1) (by omega) (by omega), mul_zero]
    · rw [zero m (by omega) e, map_zero, mul_zero, zero_mul]
  refine ⟨(sq_eq_one_iff.1 norm).resolve_right fun e => ?_, zero, alpha, ?_⟩
  · linarith [norm_nonneg (f n)]
  · rw [gutzwillerEnergy, alpha, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero,
      sum_eq_single n]
    · rw [norm, one_mul]
    · intro m hm hmn
      rw [mem_range] at hm
      rw [zero m (by omega) hmn, norm_zero, zero_pow two_ne_zero, zero_mul]
    · exact fun h => absurd mem h

/-- The number of atoms per site in the Mott state is `n`, whatever `μ` is. -/
theorem density_of_fluctuation_eq_zero (hn : n ≤ N) (h : IsSiteState N f)
    (h0 : fluctuation N n f = 0) : ∑ m ∈ range (N + 1), ‖f m‖ ^ 2 * m = n := by
  obtain ⟨norm, zero, -, -⟩ := mott_of_fluctuation_eq_zero (U := 0) (μ := 0) (t := 0) hn h h0
  rw [sum_eq_single n]
  · rw [norm, one_pow, one_mul]
  · intro m hm hmn
    rw [mem_range] at hm
    rw [zero m (by omega) hmn, norm_zero, zero_pow two_ne_zero, zero_mul]
  · exact fun h => absurd (mem_range.2 (by omega)) h

/-- Convexity of the on-site energy: every other occupation costs at least the gap per atom. -/
private theorem gap_le {g : ℝ} (hp : g ≤ U * n - μ) (hm : g ≤ μ - U * (n - 1))
    (hU : 0 ≤ U) {m : ℕ} (h : m ≠ n) :
    g * |(m : ℝ) - n| ≤ onSiteEnergy U μ m - onSiteEnergy U μ n := by
  have e : onSiteEnergy U μ m - onSiteEnergy U μ n
      = ((m : ℝ) - n) * (U * (m + n - 1) / 2 - μ) := by
    unfold onSiteEnergy
    ring
  rw [e]
  rcases lt_or_gt_of_ne h with h | h
  · have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    have h2 : U * (m + n - 1) / 2 - μ ≤ -g := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hU]
    rw [abs_of_nonpos (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ n - m)]
  · have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    have h2 : g ≤ U * (m + n - 1) / 2 - μ := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hU]
    rw [abs_of_nonneg (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ m - n)]

/-- Cauchy–Schwarz for two amplitudes with the weights `p` and `q`. -/
theorem two_term_cauchy_schwarz {a b p q x y : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    (√a * x + √b * y) ^ 2 ≤ (a / p + b / q) * (p * x ^ 2 + q * y ^ 2) := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) (univ : Finset (Fin 2))
    (r := ![√a * x, √b * y]) (f := ![a / p, b / q]) (g := ![p * x ^ 2, q * y ^ 2])
    (fun i _ => by
      fin_cases i
      · exact div_nonneg ha hp.le
      · exact div_nonneg hb hq.le)
    (fun i _ => by
      fin_cases i
      · exact mul_nonneg hp.le (sq_nonneg x)
      · exact mul_nonneg hq.le (sq_nonneg y))
    (fun i _ => by
      fin_cases i
      · change (√a * x) ^ 2 ≤ a / p * (p * x ^ 2)
        rw [mul_pow, Real.sq_sqrt ha]
        exact le_of_eq (by field_simp)
      · change (√b * y) ^ 2 ≤ b / q * (q * y ^ 2)
        rw [mul_pow, Real.sq_sqrt hb]
        exact le_of_eq (by field_simp))
  simpa [Fin.sum_univ_two] using h

/-- **Inside the lobe the Mott state is a strict local minimum**: if `zJ c < 1`, every
normalized state close to it has a larger energy, unless it is the Mott state itself. The
neighbourhood does not depend on the cut-off `N`. -/
theorem mott_isStrictLocalMin (hp : μ < U * n) (hm : U * (n - 1) < μ) (ht : 0 ≤ t)
    (h : t * lobe U μ n < 1) :
    ∃ η > 0, ∀ N, n < N → ∀ f : ℕ → ℂ, IsSiteState N f → fluctuation N n f < η →
      fluctuation N n f ≠ 0 → onSiteEnergy U μ n < gutzwillerEnergy U μ t N f := by
  have U0 : 0 ≤ U := by linarith
  set p := U * n - μ with hpdef
  set q := μ - U * (n - 1) with hqdef
  have p0 : 0 < p := sub_pos.2 hp
  have q0 : 0 < q := sub_pos.2 hm
  set g := min p q with hg
  have g0 : 0 < g := lt_min p0 q0
  set c := lobe U μ n with hc
  have c0 : 0 ≤ c := by
    rw [hc, lobe]
    positivity
  set K := (n + 1) / g with hK
  have K0 : 0 < K := by positivity
  -- room in `zJ c < 1`
  set s := (1 - t * c) / (2 * (t * c + 1)) with hs
  have tc : 0 ≤ t * c := mul_nonneg ht c0
  have s0 : 0 < s := div_pos (by linarith) (by positivity)
  have room : t * ((1 + s) * c) ≤ (1 + t * c) / 2 := by
    have e : s * (t * c + 1) = (1 - t * c) / 2 := by
      rw [hs]
      field_simp
    nlinarith
  set η := (1 - t * c) / (4 * (t * (1 + s⁻¹) * K + 1)) with hη
  have η0 : 0 < η := div_pos (by linarith) (by positivity)
  refine ⟨η, η0, fun N hN f norm small ne => ?_⟩
  set δ := fluctuation N n f with hδ
  have δ0 : 0 < δ := lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm ne)
  set S := (range (N + 1)).erase n with hS
  set W := ∑ m ∈ S, ‖f m‖ ^ 2 * (onSiteEnergy U μ m - onSiteEnergy U μ n) with hW
  have mem : n ∈ range (N + 1) := mem_range.2 (by omega)
  -- the excess energy
  have energy : gutzwillerEnergy U μ t N f - onSiteEnergy U μ n
      = W - t * ‖orderParameter N f‖ ^ 2 := by
    have e : ∑ m ∈ range (N + 1), ‖f m‖ ^ 2 * onSiteEnergy U μ m - onSiteEnergy U μ n
        = ∑ m ∈ range (N + 1), ‖f m‖ ^ 2 * (onSiteEnergy U μ m - onSiteEnergy U μ n) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      rw [norm, one_mul]
    rw [gutzwillerEnergy, sub_right_comm, e, ← add_sum_erase _ _ mem, sub_self, mul_zero,
      zero_add]
  have term : ∀ m ∈ S, ‖f m‖ ^ 2 * (g * |(m : ℝ) - n|)
      ≤ ‖f m‖ ^ 2 * (onSiteEnergy U μ m - onSiteEnergy U μ n) := fun m hm' =>
    mul_le_mul_of_nonneg_left (gap_le (min_le_left _ _) (min_le_right _ _) U0
      (mem_erase.1 hm').1) (sq_nonneg _)
  have dist : ∀ m ∈ S, (1 : ℝ) ≤ |(m : ℝ) - n| := fun m hm' => by
    rcases lt_or_gt_of_ne (mem_erase.1 hm').1 with h | h
    · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      exact le_abs.2 (Or.inr (by linarith))
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      exact le_abs.2 (Or.inl (by linarith))
  have Wδ : g * δ ≤ W := by
    rw [hδ, fluctuation, ← hS, mul_sum]
    refine sum_le_sum fun m hm' => le_trans ?_ (term m hm')
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right g0.le (dist m hm')) (sq_nonneg _)
  have W0 : 0 < W := lt_of_lt_of_le (mul_pos g0 δ0) Wδ
  -- `∑ m |f_m|²` over the other occupations is bounded by the excess of the on-site energy
  have weighted : ∑ m ∈ S, (m : ℝ) * ‖f m‖ ^ 2 ≤ K * W := by
    rw [hW, mul_sum]
    refine sum_le_sum fun m hm' => ?_
    have d := dist m hm'
    have h1 : (m : ℝ) ≤ (n + 1) * |(m : ℝ) - n| := by
      have h2 := le_abs_self ((m : ℝ) - n)
      nlinarith [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h3 : K * (‖f m‖ ^ 2 * (g * |(m : ℝ) - n|))
        = (n + 1) * |(m : ℝ) - n| * ‖f m‖ ^ 2 := by
      rw [hK]
      field_simp
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (term m hm') K0.le)
    rw [h3]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  -- the two terms of the order parameter next to `n`, and the rest
  set A : ℕ → ℂ := fun m => (√(m + 1) : ℂ) * conj (f m) * f (m + 1) with hA
  have normA : ∀ m, ‖A m‖ = √(m + 1) * ‖f m‖ * ‖f (m + 1)‖ := fun m => by
    simp only [hA, norm_mul, norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  set near := (range N).filter (fun m => m = n ∨ m + 1 = n) with hnear
  set far := (range N).filter (fun m => ¬(m = n ∨ m + 1 = n)) with hfar
  have split : orderParameter N f = ∑ m ∈ near, A m + ∑ m ∈ far, A m :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have le_one : ‖f n‖ ≤ 1 := by
    have h1 := single_le_sum (f := fun m => ‖f m‖ ^ 2) (fun _ _ => sq_nonneg _) mem
    rw [norm] at h1
    nlinarith [norm_nonneg (f n)]
  -- the far part
  have farle : ‖∑ m ∈ far, A m‖ ^ 2 ≤ δ * (K * W) := by
    have h1 : ‖∑ m ∈ far, A m‖ ≤ ∑ m ∈ far, ‖f m‖ * (√(m + 1) * ‖f (m + 1)‖) :=
      (norm_sum_le _ _).trans_eq (sum_congr rfl fun m _ => by rw [normA]; ring)
    have h2 := sum_mul_sq_le_sq_mul_sq far (fun m => ‖f m‖)
      (fun m => √(m + 1) * ‖f (m + 1)‖)
    have h3 : ∑ m ∈ far, ‖f m‖ ^ 2 ≤ δ := by
      refine sum_le_sum_of_subset_of_nonneg (fun m hm' => ?_) fun _ _ _ => sq_nonneg _
      rw [hfar, mem_filter, mem_range] at hm'
      exact mem_erase.2 ⟨fun e => hm'.2 (Or.inl e), mem_range.2 (by omega)⟩
    have h4 : ∑ m ∈ far, (√(m + 1) * ‖f (m + 1)‖) ^ 2 ≤ K * W := by
      refine le_trans ?_ weighted
      have e : ∑ m ∈ far, (√(m + 1) * ‖f (m + 1)‖) ^ 2
          = ∑ j ∈ far.map (addRightEmbedding 1), (j : ℝ) * ‖f j‖ ^ 2 := by
        rw [sum_map]
        refine sum_congr rfl fun m _ => ?_
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        simp
      rw [e]
      refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => by positivity
      obtain ⟨m, hm', rfl⟩ := mem_map.1 hj
      rw [hfar, mem_filter, mem_range] at hm'
      exact mem_erase.2 ⟨fun e => hm'.2 (Or.inr e), mem_range.2 (by
        simp only [addRightEmbedding_apply]
        omega)⟩
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans
      (mul_le_mul h3 h4 (sum_nonneg fun _ _ => sq_nonneg _) δ0.le))
  -- the near part
  have nearle : ‖∑ m ∈ near, A m‖ ^ 2 ≤ c * W := by
    have up : ‖A n‖ ≤ √(n + 1) * ‖f (n + 1)‖ := by
      rw [normA]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.sqrt_nonneg _) le_one)
        (norm_nonneg _)
    have up_mem : n + 1 ∈ S := mem_erase.2 ⟨by omega, mem_range.2 (by omega)⟩
    have gapu : onSiteEnergy U μ (n + 1) - onSiteEnergy U μ n = p := by
      unfold onSiteEnergy
      push_cast
      rw [hpdef]
      ring
    have key : ∀ y : ℝ, 0 ≤ y → ‖∑ m ∈ near, A m‖
        ≤ √(n + 1) * ‖f (n + 1)‖ + √n * y →
        p * ‖f (n + 1)‖ ^ 2 + q * y ^ 2 ≤ W → ‖∑ m ∈ near, A m‖ ^ 2 ≤ c * W := by
      intro y _ h1 h2
      have h3 := two_term_cauchy_schwarz (x := ‖f (n + 1)‖) (y := y) p0 q0
        (by positivity : (0 : ℝ) ≤ n + 1) (Nat.cast_nonneg n)
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h3.trans ?_)
      rw [show ((n : ℝ) + 1) / p + n / q = c from rfl]
      exact mul_le_mul_of_nonneg_left h2 c0
    have nonneg : ∀ m ∈ S, 0 ≤ ‖f m‖ ^ 2 * (onSiteEnergy U μ m - onSiteEnergy U μ n) :=
      fun m hm' => le_trans (by positivity) (term m hm')
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have e : near = {n} := by
        ext m
        simp only [hnear, mem_filter, mem_range, mem_singleton]
        omega
      refine key 0 le_rfl ?_ ?_
      · rw [e, sum_singleton, mul_zero, add_zero]
        exact up
      · rw [zero_pow two_ne_zero, mul_zero, add_zero, mul_comm, ← gapu]
        exact single_le_sum nonneg up_mem
    · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have down_mem : k ∈ S := mem_erase.2 ⟨by omega, mem_range.2 (by omega)⟩
      have gapd : onSiteEnergy U μ k - onSiteEnergy U μ n = q := by
        unfold onSiteEnergy
        rw [hqdef, hk]
        push_cast
        ring
      have down : ‖A k‖ ≤ √n * ‖f k‖ := by
        have e : (√((k : ℝ) + 1)) = √n := by
          rw [hk]
          push_cast
          rfl
        rw [normA, e, ← hk]
        exact mul_le_of_le_one_right (by positivity) le_one
      have e : near = {n, k} := by
        ext m
        simp only [hnear, mem_filter, mem_range, mem_insert, mem_singleton]
        omega
      refine key ‖f k‖ (norm_nonneg _) ?_ ?_
      · rw [e, sum_pair (by omega)]
        exact (norm_add_le _ _).trans (add_le_add up down)
      · have h1 : ∑ m ∈ ({n + 1, k} : Finset ℕ),
            ‖f m‖ ^ 2 * (onSiteEnergy U μ m - onSiteEnergy U μ n) ≤ W := by
          refine sum_le_sum_of_subset_of_nonneg (fun m hm' => ?_) fun m hm' _ => nonneg m hm'
          rcases mem_insert.1 hm' with rfl | hm'
          · exact up_mem
          · rw [mem_singleton.1 hm']
            exact down_mem
        rw [sum_pair (by omega), gapu, gapd] at h1
        linear_combination h1
  -- together
  have young : ∀ a b : ℝ, (a + b) ^ 2 ≤ (1 + s) * a ^ 2 + (1 + s⁻¹) * b ^ 2 := by
    intro a b
    have e : (1 + s) * a ^ 2 + (1 + s⁻¹) * b ^ 2 - (a + b) ^ 2 = (s * a - b) ^ 2 / s := by
      field_simp
      ring
    have : 0 ≤ (s * a - b) ^ 2 / s := div_nonneg (sq_nonneg _) s0.le
    linarith
  have alpha : ‖orderParameter N f‖ ^ 2 ≤ ((1 + s) * c + (1 + s⁻¹) * K * δ) * W := by
    rw [split]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ((young _ _).trans ?_)
    have h1 := mul_le_mul_of_nonneg_left nearle (by positivity : (0 : ℝ) ≤ 1 + s)
    have h2 := mul_le_mul_of_nonneg_left farle (by positivity : (0 : ℝ) ≤ 1 + s⁻¹)
    linear_combination h1 + h2
  have coeff : t * ((1 + s) * c + (1 + s⁻¹) * K * δ) < 1 := by
    have h1 : (t * (1 + s⁻¹) * K) * δ ≤ (1 - t * c) / 4 := by
      have h2 : δ * (4 * (t * (1 + s⁻¹) * K + 1)) < 1 - t * c := by
        rwa [hη, lt_div_iff₀ (by positivity)] at small
      nlinarith [δ0]
    linear_combination room + h1 + (1 / 4) * h
  have final : 0 < W - t * ‖orderParameter N f‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left alpha ht
    have h2 := mul_lt_mul_of_pos_right coeff W0
    linear_combination h1 + h2
  linarith

end PhysicsMath.CondensedMatter.OpticalLattices
