module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The eigenvectors of the Laplacian of a path

The Laplacian of the path with the sites `0, …, N-1`, `(Lx)ₙ = ∑ (xₙ - xₘ)` over the neighbours
`m` of `n`. Its eigenvectors are `cos(πp(n + ½)/N)`, `p = 0, …, N-1`, with the eigenvalues
`4 sin²(πp/(2N))`; normalized, they are an orthonormal basis. Also the sum of the inverses of the
nonzero eigenvalues, `(N² - 1)/6`. Pure mathematics; no physical assumption is used.

## Main definitions
- `pathLaplacian N x`: the Laplacian, for `x : ℕ → ℝ` of which the first `N` values matter
- `pathMode N p`, `pathEigenvalue N p`
- `pathAmplitude N p x`: the component of `x` along the mode `p`

## Main results
- `sum_pathMode_mul_pathMode`: orthonormality
- `pathLaplacian_pathMode`: the eigenvalue equation
- `sum_pathAmplitude_mul_pathMode`: completeness
- `sum_mul_pathLaplacian`: summation by parts
- `sum_inv_pathEigenvalue`: `∑_{p=1}^{N-1} 1/λ_p = (N² - 1)/6`
-/

@[expose] public section

open Finset Real Matrix

namespace PhysicsMath.Mathematics

variable {N p q n : ℕ}

/-- The Laplacian of the path with the sites `0, …, N-1`: the sum of `xₙ - xₘ` over the
neighbours `m` of the site `n`. -/
def pathLaplacian (N : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (if n + 1 < N then x n - x (n + 1) else 0) + (if 0 < n then x n - x (n - 1) else 0)

/-- The eigenvalue `4 sin²(πp/(2N))`. -/
noncomputable def pathEigenvalue (N p : ℕ) : ℝ :=
  4 * sin (π * p / (2 * N)) ^ 2

/-- The normalized eigenvector `√(2/N) cos(πp(n + ½)/N)`, with `√(1/N)` for `p = 0`. -/
noncomputable def pathMode (N p n : ℕ) : ℝ :=
  √((if p = 0 then 1 else 2) / N) * cos (π * p * (n + 1 / 2) / N)

/-- The component `∑ₙ φ_p(n) xₙ` of `x` along the mode `p`. -/
noncomputable def pathAmplitude (N p : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ n ∈ range N, pathMode N p n * x n

@[simp]
theorem pathEigenvalue_zero (N : ℕ) : pathEigenvalue N 0 = 0 := by
  simp [pathEigenvalue]

private theorem half_angle_mem (hp : p ≠ 0) (hpN : p < N) :
    0 < π * p / (2 * N) ∧ π * p / (2 * N) < π / 2 := by
  have h1 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have h2 : (p : ℝ) < N := by exact_mod_cast hpN
  have h3 : (0 : ℝ) < N := h1.trans h2
  have h4 := pi_pos
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have := mul_lt_mul_of_pos_left h2 h4
  linarith

theorem sin_half_angle_pos (hp : p ≠ 0) (hpN : p < N) : 0 < sin (π * p / (2 * N)) := by
  obtain ⟨h1, h2⟩ := half_angle_mem hp hpN
  exact sin_pos_of_pos_of_lt_pi h1 (h2.trans (by linarith [pi_pos]))

theorem cos_half_angle_pos (hp : p ≠ 0) (hpN : p < N) : 0 < cos (π * p / (2 * N)) := by
  obtain ⟨h1, h2⟩ := half_angle_mem hp hpN
  exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h2⟩

theorem pathEigenvalue_pos (hp : p ≠ 0) (hpN : p < N) : 0 < pathEigenvalue N p := by
  unfold pathEigenvalue
  exact mul_pos four_pos (pow_pos (sin_half_angle_pos hp hpN) 2)

/-! ### Orthonormality -/

private theorem sum_cos_half (N : ℕ) {m : ℤ} (hm : m ≠ 0) (hm' : |m| < 2 * N) :
    ∑ n ∈ range N, cos (π * m * (n + 1 / 2) / N) = 0 := by
  have hN : (0 : ℝ) < N := by
    have : (0 : ℤ) < N := by
      have := abs_nonneg m
      omega
    exact_mod_cast this
  set a : ℝ := π * m / N with ha
  have hs : sin (a / 2) ≠ 0 := by
    intro h
    have hb : |(m : ℝ)| < 2 * N := by exact_mod_cast hm'
    have h2 : |a / 2| < π := by
      rw [ha, abs_div, abs_div, abs_mul, abs_of_pos pi_pos, Nat.abs_cast, abs_two, div_div,
        div_lt_iff₀ (by positivity), mul_comm (N : ℝ)]
      exact mul_lt_mul_of_pos_left hb pi_pos
    rw [abs_lt] at h2
    rw [sin_eq_zero_iff_of_lt_of_lt h2.1 h2.2, ha] at h
    have : (m : ℝ) = 0 := by
      have h3 : π * m = 0 := by
        field_simp at h
        simpa [pi_ne_zero] using h
      exact (mul_eq_zero.1 h3).resolve_left pi_ne_zero
    exact hm (by exact_mod_cast this)
  have htel : ∀ n : ℕ, 2 * sin (a / 2) * cos (π * m * (n + 1 / 2) / N)
      = sin (a * (n + 1 : ℕ)) - sin (a * n) := by
    intro n
    rw [sin_sub_sin]
    have h1 : (a * ((n + 1 : ℕ) : ℝ) - a * n) / 2 = a / 2 := by push_cast; ring
    have h2 : (a * ((n + 1 : ℕ) : ℝ) + a * n) / 2 = π * m * (n + 1 / 2) / N := by
      rw [ha]; push_cast; ring
    rw [h1, h2]
  have hsum : 2 * sin (a / 2) * ∑ n ∈ range N, cos (π * m * (n + 1 / 2) / N) = 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun n _ => htel n,
      Finset.sum_range_sub (fun n : ℕ => sin (a * n))]
    have h1 : a * N = m * π := by
      rw [ha]; field_simp
    rw [h1, sin_int_mul_pi]
    simp
  exact (mul_eq_zero.1 hsum).resolve_left (mul_ne_zero two_ne_zero hs)

/-- **The modes are orthonormal.** -/
theorem sum_pathMode_mul_pathMode (hp : p < N) (hq : q < N) :
    ∑ n ∈ range N, pathMode N p n * pathMode N q n = if p = q then 1 else 0 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le p).trans_lt hp
  have hprod : ∀ n : ℕ, cos (π * p * (n + 1 / 2) / N) * cos (π * q * (n + 1 / 2) / N)
      = (cos (π * ((p : ℤ) - q : ℤ) * (n + 1 / 2) / N)
        + cos (π * ((p : ℤ) + q : ℤ) * (n + 1 / 2) / N)) / 2 := by
    intro n
    have h1 : π * ((p : ℤ) - q : ℤ) * (n + 1 / 2) / N
        = π * p * (n + 1 / 2) / N - π * q * (n + 1 / 2) / N := by push_cast; ring
    have h2 : π * ((p : ℤ) + q : ℤ) * (n + 1 / 2) / N
        = π * p * (n + 1 / 2) / N + π * q * (n + 1 / 2) / N := by push_cast; ring
    rw [h1, h2, cos_sub, cos_add]
    ring
  have hsum : ∑ n ∈ range N, pathMode N p n * pathMode N q n
      = √((if p = 0 then 1 else 2) / N) * √((if q = 0 then 1 else 2) / N)
        * (((∑ n ∈ range N, cos (π * ((p : ℤ) - q : ℤ) * (n + 1 / 2) / N))
          + ∑ n ∈ range N, cos (π * ((p : ℤ) + q : ℤ) * (n + 1 / 2) / N)) / 2) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← hprod, pathMode, pathMode, mul_mul_mul_comm]
  rw [hsum]
  rcases eq_or_ne p q with rfl | hpq
  · rw [ite_eq_left rfl]
    rcases eq_or_ne p 0 with rfl | hp0
    · simp only [ite_true, CharP.cast_eq_zero, sub_self, add_zero, Int.cast_zero, mul_zero,
        zero_mul, zero_div, cos_zero, sum_const, card_range, nsmul_eq_mul, mul_one]
      rw [mul_self_sqrt (by positivity)]
      field_simp
      ring
    · rw [ite_eq_right hp0, mul_self_sqrt (by positivity),
        sum_cos_half N (m := (p : ℤ) + p) (by omega)
          (by rw [abs_of_nonneg (by positivity)]; omega)]
      simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, zero_div, cos_zero, sum_const,
        card_range, nsmul_eq_mul, mul_one, add_zero]
      field_simp
  · rw [ite_eq_right hpq,
      sum_cos_half N (m := (p : ℤ) - q) (by omega) (by rw [abs_lt]; omega),
      sum_cos_half N (m := (p : ℤ) + q) (by omega)
        (by rw [abs_of_nonneg (by positivity)]; omega),
      add_zero, zero_div, mul_zero]

/-- **The modes are complete**: every `x` is the sum of its components. -/
theorem sum_pathAmplitude_mul_pathMode (x : ℕ → ℝ) (hn : n < N) :
    ∑ p ∈ range N, pathAmplitude N p x * pathMode N p n = x n := by
  set M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun p n => pathMode N p n with hM
  have h1 : M * Mᵀ = 1 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [hM, Matrix.transpose_apply, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range fun n => pathMode N p n * pathMode N q n,
      sum_pathMode_mul_pathMode p.2 q.2]
    simp only [Fin.val_inj]
  have h2 : Mᵀ * M = 1 := mul_eq_one_comm.1 h1
  have h3 : ∀ m < N, ∑ p ∈ range N, pathMode N p n * pathMode N p m = if n = m then 1 else 0 := by
    intro m hm
    have := congrFun (congrFun h2 ⟨n, hn⟩) ⟨m, hm⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [hM, Matrix.transpose_apply, Matrix.of_apply, Fin.mk.injEq] at this
    rwa [Fin.sum_univ_eq_sum_range fun p => pathMode N p n * pathMode N p m] at this
  calc ∑ p ∈ range N, pathAmplitude N p x * pathMode N p n
      = ∑ m ∈ range N, (∑ p ∈ range N, pathMode N p n * pathMode N p m) * x m := by
        simp only [pathAmplitude, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => by ring
    _ = ∑ m ∈ range N, (if n = m then 1 else 0) * x m :=
        Finset.sum_congr rfl fun m hm => by rw [h3 m (mem_range.1 hm)]
    _ = x n := by simp [hn]

/-- **Parseval**: `∑ₙ xₙ yₙ = ∑_p x_p y_p` for the components. -/
theorem sum_pathAmplitude_mul_pathAmplitude (x y : ℕ → ℝ) :
    ∑ p ∈ range N, pathAmplitude N p x * pathAmplitude N p y = ∑ n ∈ range N, x n * y n := by
  have h : ∀ p, pathAmplitude N p x * pathAmplitude N p y
      = ∑ n ∈ range N, (pathAmplitude N p x * pathMode N p n) * y n := fun p => by
    conv_lhs => arg 2; rw [pathAmplitude]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← Finset.sum_mul, sum_pathAmplitude_mul_pathMode x (mem_range.1 hn)]

/-! ### The eigenvalues and summation by parts -/

/-- **The modes are eigenvectors** of the Laplacian of the path. -/
theorem pathLaplacian_pathMode (hn : n < N) :
    pathLaplacian N (pathMode N p) n = pathEigenvalue N p * pathMode N p n := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set a : ℝ := π * p / N with ha
  set θ : ℝ := π * p * (n + 1 / 2) / N with hθ
  -- the boundary conditions of Neumann: the ghost sites repeat the end values
  have hup : (if n + 1 < N then pathMode N p n - pathMode N p (n + 1) else 0)
      = √((if p = 0 then 1 else 2) / N) * (cos θ - cos (θ + a)) := by
    have h1 : π * p * ((n + 1 : ℕ) + 1 / 2) / N = θ + a := by
      rw [hθ, ha]; push_cast; ring
    split_ifs with h h0 h0
    all_goals try (rw [pathMode, pathMode, h1, ← hθ, mul_sub]; simp [h0])
    all_goals
      have h2 : cos (θ + a) = cos θ := by
        have h3 : θ + a = (p : ℤ) * (2 * π) - θ := by
          have hn1 : (n : ℝ) + 1 = N := by exact_mod_cast (by omega : n + 1 = N)
          rw [hθ, ha, ← hn1]
          have : (n : ℝ) + 1 ≠ 0 := by positivity
          push_cast
          field_simp
          ring
        rw [h3, cos_int_mul_two_pi_sub]
      rw [h2, sub_self, mul_zero]
  have hdown : (if 0 < n then pathMode N p n - pathMode N p (n - 1) else 0)
      = √((if p = 0 then 1 else 2) / N) * (cos θ - cos (θ - a)) := by
    split_ifs with h h0 h0
    all_goals try
      have h1 : π * p * ((n - 1 : ℕ) + 1 / 2) / N = θ - a := by
        rw [hθ, ha, Nat.cast_sub h]; push_cast; ring
      rw [pathMode, pathMode, h1, ← hθ, mul_sub]
      simp [h0]
    all_goals
      have h0' : n = 0 := by omega
      have h2 : θ - a = -θ := by
        rw [hθ, ha, h0']
        push_cast
        ring
      rw [h2, cos_neg, sub_self, mul_zero]
  have hlam : pathEigenvalue N p = 2 - 2 * cos a := by
    have h1 : a = 2 * (π * p / (2 * N)) := by rw [ha]; ring
    rw [pathEigenvalue, h1, cos_two_mul']
    linear_combination 2 * sin_sq_add_cos_sq (π * p / (2 * N))
  rw [pathLaplacian, hup, hdown, hlam, pathMode, ← hθ, cos_add, cos_sub]
  ring

/-- **Summation by parts**: `∑ fₙ (Lx)ₙ` is the sum over the bonds of the products of the
differences. -/
theorem sum_mul_pathLaplacian (N : ℕ) (f x : ℕ → ℝ) :
    ∑ n ∈ range N, f n * pathLaplacian N x n
      = ∑ m ∈ range (N - 1), (f (m + 1) - f m) * (x (m + 1) - x m) := by
  rcases N with _ | M
  · simp
  have h1 : ∑ n ∈ range (M + 1), f n * (if n + 1 < M + 1 then x n - x (n + 1) else 0)
      = ∑ m ∈ range M, f m * (x m - x (m + 1)) := by
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl _), mul_zero, add_zero]
    exact Finset.sum_congr rfl fun m hm => by
      rw [ite_eq_left (Nat.succ_lt_succ (mem_range.1 hm))]
  have h2 : ∑ n ∈ range (M + 1), f n * (if 0 < n then x n - x (n - 1) else 0)
      = ∑ m ∈ range M, f (m + 1) * (x (m + 1) - x m) := by
    rw [Finset.sum_range_succ', ite_eq_right (lt_irrefl _), mul_zero, add_zero]
    exact Finset.sum_congr rfl fun m _ => by
      rw [ite_eq_left (Nat.succ_pos m), Nat.add_sub_cancel]
  simp only [pathLaplacian, mul_add, Finset.sum_add_distrib, h1, h2]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

theorem sum_pathLaplacian (N : ℕ) (x : ℕ → ℝ) : ∑ n ∈ range N, pathLaplacian N x n = 0 := by
  have h := sum_mul_pathLaplacian N (fun _ => 1) x
  simpa using h

/-- The component of `Lx` is the eigenvalue times the component of `x`: `L` is symmetric. -/
theorem pathAmplitude_pathLaplacian (x : ℕ → ℝ) :
    pathAmplitude N p (pathLaplacian N x) = pathEigenvalue N p * pathAmplitude N p x := by
  have h : ∑ n ∈ range N, pathMode N p n * pathLaplacian N x n
      = ∑ n ∈ range N, x n * pathLaplacian N (pathMode N p) n := by
    rw [sum_mul_pathLaplacian, sum_mul_pathLaplacian]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  rw [pathAmplitude, h, pathAmplitude, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n hn => by
    rw [pathLaplacian_pathMode (mem_range.1 hn)]; ring

/-- The component along a mode in terms of the differences over the bonds. -/
theorem pathEigenvalue_mul_pathAmplitude (x : ℕ → ℝ) :
    pathEigenvalue N p * pathAmplitude N p x
      = ∑ m ∈ range (N - 1), (pathMode N p (m + 1) - pathMode N p m) * (x (m + 1) - x m) := by
  rw [← pathAmplitude_pathLaplacian, pathAmplitude, sum_mul_pathLaplacian]

/-- The differences of the modes over the bonds are orthogonal. -/
theorem sum_bond_pathMode (hp : p < N) (hq : q < N) :
    ∑ m ∈ range (N - 1), (pathMode N p (m + 1) - pathMode N p m)
        * (pathMode N q (m + 1) - pathMode N q m)
      = if p = q then pathEigenvalue N p else 0 := by
  rw [← sum_mul_pathLaplacian]
  have h : ∀ n ∈ range N, pathMode N p n * pathLaplacian N (pathMode N q) n
      = pathEigenvalue N q * (pathMode N p n * pathMode N q n) := fun n hn => by
    rw [pathLaplacian_pathMode (mem_range.1 hn)]; ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, sum_pathMode_mul_pathMode hp hq]
  split_ifs with hpq
  · rw [hpq, mul_one]
  · rw [mul_zero]

/-! ### The end points and the sum of the inverse eigenvalues -/

/-- The difference of a mode between the two ends of the path: zero for even `p`. -/
theorem pathMode_end_sub (hp : p ≠ 0) (hN : N ≠ 0) :
    pathMode N p (N - 1) - pathMode N p 0
      = if Even p then 0 else -2 * √(2 / N) * cos (π * p / (2 * N)) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h1 : π * p * (((N - 1 : ℕ) : ℝ) + 1 / 2) / N = p * π - π * p / (2 * N) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hN)]
    push_cast
    field_simp
    ring
  have h2 : π * p * (((0 : ℕ) : ℝ) + 1 / 2) / N = π * p / (2 * N) := by
    push_cast
    ring
  rw [pathMode, pathMode, h1, h2, ite_eq_right hp, cos_nat_mul_pi_sub]
  split_ifs with he
  · rw [he.neg_one_pow]
    ring
  · rw [(Nat.not_even_iff_odd.1 he).neg_one_pow]
    ring

/-- **The sum of the inverse eigenvalues**: `∑_{p=1}^{N-1} 1/λ_p = (N² - 1)/6`. -/
theorem sum_inv_pathEigenvalue (hN : N ≠ 0) :
    ∑ p ∈ Ico 1 N, (pathEigenvalue N p)⁻¹ = ((N : ℝ) ^ 2 - 1) / 6 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  -- the step at the bond `m`
  set s : ℕ → ℕ → ℝ := fun m n => if m < n then 1 else 0 with hs
  have hbond : ∀ m < N - 1, ∀ p ∈ Ico 1 N,
      pathAmplitude N p (s m)
        = (pathMode N p (m + 1) - pathMode N p m) / pathEigenvalue N p := by
    intro m hm p hp
    rw [mem_Ico] at hp
    have hl := pathEigenvalue_pos (N := N) (p := p) (by omega) hp.2
    rw [eq_div_iff hl.ne', mul_comm, pathEigenvalue_mul_pathAmplitude]
    have hd : ∀ j ∈ range (N - 1),
        (pathMode N p (j + 1) - pathMode N p j) * (s m (j + 1) - s m j)
          = if j = m then pathMode N p (m + 1) - pathMode N p m else 0 := by
      intro j _
      by_cases hj : j = m
      · subst hj
        simp [hs]
      · have : s m (j + 1) = s m j := by
          simp only [hs]
          exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl
        rw [this, sub_self, mul_zero, ite_eq_right hj]
    rw [Finset.sum_congr rfl hd, Finset.sum_ite_eq', ite_eq_left (mem_range.2 hm)]
  have hcard : ∀ m < N - 1, ∑ n ∈ range N, s m n = N - (m + 1) := by
    intro m hm
    have h1 : (range N).filter (m < ·) = Ico (m + 1) N := by
      ext n
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    simp only [hs]
    rw [Finset.sum_boole, h1, Nat.card_Ico, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hzero : ∀ x : ℕ → ℝ, pathAmplitude N 0 x ^ 2 = (∑ n ∈ range N, x n) ^ 2 / N := by
    intro x
    simp only [pathAmplitude, pathMode, ite_true, CharP.cast_eq_zero, mul_zero, zero_mul,
      zero_div, cos_zero, mul_one]
    rw [← Finset.mul_sum, mul_pow, sq_sqrt (by positivity)]
    ring
  have hnorm : ∀ m < N - 1, ∑ p ∈ Ico 1 N, pathAmplitude N p (s m) ^ 2
      = ((m : ℝ) + 1) * (N - (m + 1)) / N := by
    intro m hm
    have h1 := sum_pathAmplitude_mul_pathAmplitude (N := N) (s m) (s m)
    have h2 : ∀ n ∈ range N, s m n * s m n = s m n := fun n _ => by
      simp only [hs]; split_ifs <;> simp
    rw [Finset.sum_congr rfl h2, hcard m hm, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero hN)] at h1
    simp only [← sq] at h1
    rw [hzero, hcard m hm, zero_add] at h1
    rw [eq_sub_of_add_eq' h1]
    field_simp
    ring
  have htotal : ∑ m ∈ range (N - 1), ∑ p ∈ Ico 1 N, pathAmplitude N p (s m) ^ 2
      = ∑ p ∈ Ico 1 N, (pathEigenvalue N p)⁻¹ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := mem_Ico.1 hp
    have hl := pathEigenvalue_pos (N := N) (p := p) (by omega) hp'.2
    have h1 := sum_bond_pathMode (N := N) (p := p) (q := p) hp'.2 hp'.2
    rw [ite_eq_left rfl] at h1
    simp only [← sq] at h1
    rw [Finset.sum_congr rfl fun m hm => by rw [hbond m (mem_range.1 hm) p hp, div_pow],
      ← Finset.sum_div, h1]
    field_simp
  have hsum : ∀ M : ℕ, ∑ m ∈ range M, ((m : ℝ) + 1) * (N - (m + 1))
      = M * (M + 1) * (3 * N - 2 * M - 1) / 6 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [← htotal, Finset.sum_congr rfl fun m hm => hnorm m (mem_range.1 hm), ← Finset.sum_div,
    hsum, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hN)]
  push_cast
  field_simp
  ring

end PhysicsMath.Mathematics
