module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import PhysicsMath.Mathematics.WeightedSquares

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

open Finset Complex PhysicsMath.Mathematics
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

/-- The excess of the on-site energy over that of the Mott state. -/
private noncomputable def excess (U μ : ℝ) (N n : ℕ) (f : ℕ → ℂ) : ℝ :=
  ∑ m ∈ (range (N + 1)).erase n, ‖f m‖ ^ 2 * (onSiteEnergy U μ m - onSiteEnergy U μ n)

/-- The energy above the Mott state is the excess of the on-site energy less the hopping. -/
private theorem gutzwillerEnergy_sub_onSiteEnergy (hN : n ≤ N) (h : IsSiteState N f) :
    gutzwillerEnergy U μ t N f - onSiteEnergy U μ n
      = excess U μ N n f - t * ‖orderParameter N f‖ ^ 2 := by
  have e : ∑ m ∈ range (N + 1), ‖f m‖ ^ 2 * onSiteEnergy U μ m - onSiteEnergy U μ n
      = ∑ m ∈ range (N + 1), ‖f m‖ ^ 2 * (onSiteEnergy U μ m - onSiteEnergy U μ n) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [h, one_mul]
  rw [gutzwillerEnergy, sub_right_comm, e,
    ← add_sum_erase _ _ (mem_range.2 (by omega : n < N + 1)), sub_self, mul_zero, zero_add, excess]

/-- Every other occupation costs at least `g |m - n|`. -/
private theorem term_le_excess {g : ℝ} (hp : g ≤ U * n - μ) (hm : g ≤ μ - U * (n - 1))
    (hU : 0 ≤ U) : ∀ m ∈ (range (N + 1)).erase n, ‖f m‖ ^ 2 * (g * |(m : ℝ) - n|)
      ≤ ‖f m‖ ^ 2 * (onSiteEnergy U μ m - onSiteEnergy U μ n) := fun _ hm' =>
  mul_le_mul_of_nonneg_left (gap_le hp hm hU (mem_erase.1 hm').1) (sq_nonneg _)

private theorem one_le_abs_sub {m : ℕ} (h : m ≠ n) : (1 : ℝ) ≤ |(m : ℝ) - n| := by
  rcases lt_or_gt_of_ne h with h | h
  · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    exact le_abs.2 (Or.inr (by linarith))
  · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    exact le_abs.2 (Or.inl (by linarith))

/-- The gap bounds the distance from the Mott state. -/
private theorem gap_mul_fluctuation_le {g : ℝ} (g0 : 0 ≤ g) (hp : g ≤ U * n - μ)
    (hm : g ≤ μ - U * (n - 1)) (hU : 0 ≤ U) : g * fluctuation N n f ≤ excess U μ N n f := by
  rw [fluctuation, excess, mul_sum]
  refine sum_le_sum fun m hm' => le_trans ?_ (term_le_excess hp hm hU m hm')
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right g0 (one_le_abs_sub (mem_erase.1 hm').1)) (sq_nonneg _)

/-- The number of atoms in the other occupations is bounded by the excess. -/
private theorem sum_atoms_le_excess {g : ℝ} (g0 : 0 < g) (hp : g ≤ U * n - μ)
    (hm : g ≤ μ - U * (n - 1)) (hU : 0 ≤ U) :
    ∑ m ∈ (range (N + 1)).erase n, (m : ℝ) * ‖f m‖ ^ 2 ≤ (n + 1) / g * excess U μ N n f := by
  have K0 : 0 ≤ (n + 1) / g := by positivity
  rw [excess, mul_sum]
  refine sum_le_sum fun m hm' => ?_
  have d := one_le_abs_sub (mem_erase.1 hm').1
  have h1 : (m : ℝ) ≤ (n + 1) * |(m : ℝ) - n| := by
    have h2 := le_abs_self ((m : ℝ) - n)
    nlinarith [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h3 : (n + 1) / g * (‖f m‖ ^ 2 * (g * |(m : ℝ) - n|))
      = (n + 1) * |(m : ℝ) - n| * ‖f m‖ ^ 2 := by
    field_simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (term_le_excess hp hm hU m hm') K0)
  rw [h3]
  exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-- The term `√(m+1) f̄_m f_{m+1}` of the order parameter. -/
private noncomputable def hop (f : ℕ → ℂ) (m : ℕ) : ℂ :=
  (√(m + 1) : ℂ) * conj (f m) * f (m + 1)

private theorem norm_hop (f : ℕ → ℂ) (m : ℕ) : ‖hop f m‖ = √(m + 1) * ‖f m‖ * ‖f (m + 1)‖ := by
  simp only [hop, norm_mul, norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The terms of the order parameter that do not contain `f_n` are small: they are bounded by the
distance from the Mott state times the number of atoms in the other occupations. -/
private theorem norm_sq_sum_hop_far_le :
    ‖∑ m ∈ range N with ¬(m = n ∨ m + 1 = n), hop f m‖ ^ 2
      ≤ fluctuation N n f * ∑ m ∈ (range (N + 1)).erase n, (m : ℝ) * ‖f m‖ ^ 2 := by
  set far := (range N).filter (fun m => ¬(m = n ∨ m + 1 = n)) with hfar
  have h1 : ‖∑ m ∈ far, hop f m‖ ≤ ∑ m ∈ far, ‖f m‖ * (√(m + 1) * ‖f (m + 1)‖) :=
    (norm_sum_le _ _).trans_eq (sum_congr rfl fun m _ => by rw [norm_hop]; ring)
  have h2 := sum_mul_sq_le_sq_mul_sq far (fun m => ‖f m‖)
    (fun m => √(m + 1) * ‖f (m + 1)‖)
  have h3 : ∑ m ∈ far, ‖f m‖ ^ 2 ≤ fluctuation N n f := by
    refine sum_le_sum_of_subset_of_nonneg (fun m hm' => ?_) fun _ _ _ => sq_nonneg _
    rw [hfar, mem_filter, mem_range] at hm'
    exact mem_erase.2 ⟨fun e => hm'.2 (Or.inl e), mem_range.2 (by omega)⟩
  have h4 : ∑ m ∈ far, (√(m + 1) * ‖f (m + 1)‖) ^ 2
      ≤ ∑ m ∈ (range (N + 1)).erase n, (m : ℝ) * ‖f m‖ ^ 2 := by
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
    (mul_le_mul h3 h4 (sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _)))

/-- The two terms of the order parameter next to `n` are bounded by the excess of the on-site
energy, with the constant of the lobe. -/
private theorem norm_sq_sum_hop_near_le (p0 : 0 < U * n - μ) (q0 : 0 < μ - U * (n - 1))
    (hN : n < N) (h : IsSiteState N f) :
    ‖∑ m ∈ range N with m = n ∨ m + 1 = n, hop f m‖ ^ 2 ≤ lobe U μ n * excess U μ N n f := by
  have U0 : 0 ≤ U := by linarith
  have c0 : 0 ≤ lobe U μ n := by
    rw [lobe]
    positivity
  set near := (range N).filter (fun m => m = n ∨ m + 1 = n) with hnear
  have le_one : ‖f n‖ ≤ 1 := by
    have h1 := single_le_sum (f := fun m => ‖f m‖ ^ 2) (fun _ _ => sq_nonneg _)
      (mem_range.2 (by omega : n < N + 1))
    rw [h] at h1
    nlinarith [norm_nonneg (f n)]
  have nonneg : ∀ m ∈ (range (N + 1)).erase n,
      0 ≤ ‖f m‖ ^ 2 * (onSiteEnergy U μ m - onSiteEnergy U μ n) := fun m hm' =>
    le_trans (mul_nonneg (sq_nonneg _) (mul_nonneg (le_min p0.le q0.le) (abs_nonneg _)))
      (term_le_excess (min_le_left _ _) (min_le_right _ _) U0 m hm')
  have up : ‖hop f n‖ ≤ √(n + 1) * ‖f (n + 1)‖ := by
    rw [norm_hop]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.sqrt_nonneg _) le_one)
      (norm_nonneg _)
  have up_mem : n + 1 ∈ (range (N + 1)).erase n :=
    mem_erase.2 ⟨by omega, mem_range.2 (by omega)⟩
  have gapu : onSiteEnergy U μ (n + 1) - onSiteEnergy U μ n = U * n - μ := by
    unfold onSiteEnergy
    push_cast
    ring
  have key : ∀ y : ℝ, ‖∑ m ∈ near, hop f m‖ ≤ √(n + 1) * ‖f (n + 1)‖ + √n * y →
      (U * n - μ) * ‖f (n + 1)‖ ^ 2 + (μ - U * (n - 1)) * y ^ 2 ≤ excess U μ N n f →
      ‖∑ m ∈ near, hop f m‖ ^ 2 ≤ lobe U μ n * excess U μ N n f := by
    intro y h1 h2
    have h3 := sq_sqrt_mul_add_le p0 q0 (by positivity : (0 : ℝ) ≤ n + 1) (Nat.cast_nonneg n)
      ‖f (n + 1)‖ y
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (h3.trans (mul_le_mul_of_nonneg_left h2 c0))
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have e : near = {n} := by
      ext m
      simp only [hnear, mem_filter, mem_range, mem_singleton]
      omega
    refine key 0 ?_ ?_
    · rw [e, sum_singleton, mul_zero, add_zero]
      exact up
    · rw [zero_pow two_ne_zero, mul_zero, add_zero, mul_comm, ← gapu]
      exact single_le_sum nonneg up_mem
  · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have down_mem : k ∈ (range (N + 1)).erase n :=
      mem_erase.2 ⟨by omega, mem_range.2 (by omega)⟩
    have gapd : onSiteEnergy U μ k - onSiteEnergy U μ n = μ - U * (n - 1) := by
      unfold onSiteEnergy
      rw [hk]
      push_cast
      ring
    have down : ‖hop f k‖ ≤ √n * ‖f k‖ := by
      have e : (√((k : ℝ) + 1)) = √n := by
        rw [hk, Nat.cast_add_one]
      rw [norm_hop, e, ← hk]
      exact mul_le_of_le_one_right (by positivity) le_one
    have e : near = {n, k} := by
      ext m
      simp only [hnear, mem_filter, mem_range, mem_insert, mem_singleton]
      omega
    refine key ‖f k‖ ?_ ?_
    · rw [e, sum_pair (by omega)]
      exact (norm_add_le _ _).trans (add_le_add up down)
    · have h1 : ∑ m ∈ ({n + 1, k} : Finset ℕ),
          ‖f m‖ ^ 2 * (onSiteEnergy U μ m - onSiteEnergy U μ n) ≤ excess U μ N n f := by
        refine sum_le_sum_of_subset_of_nonneg (fun m hm' => ?_) fun m hm' _ => nonneg m hm'
        rcases mem_insert.1 hm' with rfl | hm'
        · exact up_mem
        · rw [mem_singleton.1 hm']
          exact down_mem
      rw [sum_pair (by omega), gapu, gapd] at h1
      linear_combination h1

/-- **Inside the lobe the Mott state is a strict local minimum**: if `zJ c < 1`, every
normalized state close to it has a larger energy, unless it is the Mott state itself. The
neighbourhood does not depend on the cut-off `N`. -/
theorem mott_isStrictLocalMin (hp : μ < U * n) (hm : U * (n - 1) < μ)
    (h : t * lobe U μ n < 1) :
    ∃ η > 0, ∀ N, n < N → ∀ f : ℕ → ℂ, IsSiteState N f → fluctuation N n f < η →
      fluctuation N n f ≠ 0 → onSiteEnergy U μ n < gutzwillerEnergy U μ t N f := by
  -- a negative `t` only raises the energy
  wlog ht : 0 ≤ t generalizing t
  · obtain ⟨η, η0, H⟩ := this (t := 0) (by rw [zero_mul]; exact one_pos) le_rfl
    refine ⟨η, η0, fun N hN f norm small ne => (H N hN f norm small ne).trans_le ?_⟩
    exact sub_le_sub_left
      (mul_le_mul_of_nonneg_right (not_le.1 ht).le (sq_nonneg _)) _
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
  set W := excess U μ N n f with hW
  have Wδ : g * δ ≤ W := gap_mul_fluctuation_le g0.le (min_le_left _ _) (min_le_right _ _) U0
  have W0 : 0 < W := lt_of_lt_of_le (mul_pos g0 δ0) Wδ
  have energy : gutzwillerEnergy U μ t N f - onSiteEnergy U μ n
      = W - t * ‖orderParameter N f‖ ^ 2 := gutzwillerEnergy_sub_onSiteEnergy (by omega) norm
  have split : orderParameter N f = ∑ m ∈ range N with m = n ∨ m + 1 = n, hop f m
      + ∑ m ∈ range N with ¬(m = n ∨ m + 1 = n), hop f m :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have farle : ‖∑ m ∈ range N with ¬(m = n ∨ m + 1 = n), hop f m‖ ^ 2 ≤ δ * (K * W) :=
    norm_sq_sum_hop_far_le.trans (mul_le_mul_of_nonneg_left
      (sum_atoms_le_excess g0 (min_le_left _ _) (min_le_right _ _) U0) δ0.le)
  have nearle : ‖∑ m ∈ range N with m = n ∨ m + 1 = n, hop f m‖ ^ 2 ≤ c * W :=
    norm_sq_sum_hop_near_le p0 q0 hN norm
  -- together
  have alpha : ‖orderParameter N f‖ ^ 2 ≤ ((1 + s) * c + (1 + s⁻¹) * K * δ) * W := by
    rw [split]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      ((sq_add_le_one_add_mul s0 _ _).trans ?_)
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
