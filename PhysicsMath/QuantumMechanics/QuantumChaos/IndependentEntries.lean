module

public import PhysicsMath.Mathematics.RotationInvariantDensity
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Independent entries and invariance leave only Gaussian ensembles (Porter and Rosenzweig)

Suppose that a random real symmetric matrix `H` (a Hamiltonian with time reversal symmetry,
`SymmetryClasses`) has independent entries `H_ij`, `i ≤ j`, with positive differentiable
densities, and that no basis is preferred: the density does not change under `H → O H Oᵀ` for
orthogonal `O`. Then the density is `C exp (-a tr H² + b tr H)`.

## Physical assumptions
Both properties of the distribution are **statistical assumptions** about the Hamiltonian of a
complicated system, inputs and not laws of nature; everything that follows from them is exact.
Invariance expresses that the system has no preferred direction in its Hilbert space; the
independence of the entries has no physical motivation.

## Main definitions
- `entryDensity p r`: the density of a symmetric matrix with independent entries
- `IsOrthogonallyInvariantDensity`: rotations do not change it

## Main results
- `eq_gaussian_of_isOrthogonallyInvariantDensity`

## Not covered
The same for Hermitian matrices; densities that are not differentiable or vanish somewhere;
`a > 0` (it follows from the normalization).

## References
- C. E. Porter, N. Rosenzweig, *Statistical properties of atomic and nuclear spectra*,
  Ann. Acad. Sci. Fenn. A VI **44** (1960)
-/

@[expose] public section

open Matrix Finset Real PhysicsMath.Mathematics

namespace PhysicsMath.QuantumMechanics.QuantumChaos

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-- The density of a symmetric matrix whose entries `H i j`, `i ≤ j`, are independent: `p i` is
the density of `H i i`, and `r i j` that of `H i j` for `i < j`. -/
def entryDensity (p : ι → ℝ → ℝ) (r : ι → ι → ℝ → ℝ) (H : Matrix ι ι ℝ) : ℝ :=
  (∏ i, p i (H i i)) * ∏ x ∈ univ.filter (fun x : ι × ι => x.1 < x.2), r x.1 x.2 (H x.1 x.2)

/-- A density of symmetric matrices that no orthogonal change of the basis changes. -/
def IsOrthogonallyInvariantDensity (P : Matrix ι ι ℝ → ℝ) : Prop :=
  ∀ O ∈ orthogonalGroup ι ℝ, ∀ H : Matrix ι ι ℝ, H.IsSymm → P (O * H * Oᵀ) = P H

/-- The two basis vectors `i` and `j` as the columns of a matrix. -/
private def twoColumns (i j : ι) : Matrix ι (Fin 2) ℝ :=
  of fun a s => if a = ![i, j] s then 1 else 0

omit [LinearOrder ι] in
private theorem transpose_twoColumns_mul {i j : ι} (hij : i ≠ j) :
    (twoColumns i j)ᵀ * twoColumns i j = 1 := by
  ext s t
  fin_cases s <;> fin_cases t <;>
    simp [twoColumns, Matrix.mul_apply, hij.symm]

omit [Fintype ι] [LinearOrder ι] in
private theorem twoColumns_mul_apply (i j : ι) (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ι) :
    (twoColumns i j * M * (twoColumns i j)ᵀ) a b
      = (if a = i then (if b = i then M 0 0 else 0) + (if b = j then M 0 1 else 0) else 0)
        + (if a = j then (if b = i then M 1 0 else 0) + (if b = j then M 1 1 else 0)
          else 0) := by
  simp only [Matrix.mul_apply, transpose_apply, twoColumns, of_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  by_cases h1 : a = i <;> by_cases h2 : a = j <;> by_cases h3 : b = i <;> by_cases h4 : b = j <;>
    simp [h1, h2, h3, h4] <;> split_ifs <;> ring

/-- A density with independent entries, evaluated at a matrix that lives in the plane of two basis
vectors. -/
private theorem entryDensity_plane (p : ι → ℝ → ℝ) (r : ι → ι → ℝ → ℝ) {i j : ι} (hij : i < j)
    (x y z : ℝ) :
    entryDensity p r (twoColumns i j * !![x, z; z, y] * (twoColumns i j)ᵀ)
      = p i x * p j y * r i j z
        * ((∏ a ∈ (univ.erase i).erase j, p a 0)
          * ∏ e ∈ (univ.filter fun e : ι × ι => e.1 < e.2).erase (i, j), r e.1 e.2 0) := by
  set H := twoColumns i j * !![x, z; z, y] * (twoColumns i j)ᵀ with hH
  have happ : ∀ a b, H a b
      = (if a = i then (if b = i then x else 0) + (if b = j then z else 0) else 0)
        + (if a = j then (if b = i then z else 0) + (if b = j then y else 0) else 0) :=
    fun a b => by
      rw [hH, twoColumns_mul_apply]
      simp
  have hne := hij.ne
  have hj : j ∈ univ.erase i := mem_erase.2 ⟨hne.symm, mem_univ j⟩
  have hdiag : ∏ a, p a (H a a) = p i x * (p j y * ∏ a ∈ (univ.erase i).erase j, p a 0) := by
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase _ _ hj]
    congr 1
    · simp [happ, hne]
    congr 1
    · simp [happ, hne.symm]
    refine prod_congr rfl fun a ha => ?_
    rw [mem_erase, mem_erase] at ha
    simp [happ, ha.1, ha.2.1]
  have hmem : (i, j) ∈ univ.filter fun e : ι × ι => e.1 < e.2 := by simpa using hij
  have hoff : ∏ e ∈ univ.filter (fun e : ι × ι => e.1 < e.2), r e.1 e.2 (H e.1 e.2)
      = r i j z * ∏ e ∈ (univ.filter fun e : ι × ι => e.1 < e.2).erase (i, j), r e.1 e.2 0 := by
    rw [← mul_prod_erase _ _ hmem]
    congr 1
    · simp [happ, hne, hne.symm]
    refine prod_congr rfl fun e he => ?_
    obtain ⟨a, b⟩ := e
    rw [mem_erase, mem_filter] at he
    obtain ⟨h1, -, h2⟩ := he
    have h0 : H a b = 0 := by
      rw [happ]
      split_ifs <;> subst_vars <;>
        first
          | exact absurd rfl h1
          | exact absurd h2 (lt_irrefl _)
          | exact absurd h2 (lt_asymm hij)
          | simp
    rw [h0]
  rw [entryDensity, hdiag, hoff]
  ring

/-- Two basis vectors: the densities of the three entries in their plane are Gaussians. -/
private theorem exists_gaussian_pair {p : ι → ℝ → ℝ} {r : ι → ι → ℝ → ℝ}
    (hp : ∀ i x, 0 < p i x) (hr : ∀ i j x, 0 < r i j x) (hpd : ∀ i, Differentiable ℝ (p i))
    (hrd : ∀ i j, Differentiable ℝ (r i j))
    (hinv : IsOrthogonallyInvariantDensity (entryDensity p r)) {i j : ι} (hij : i < j) :
    ∃ k b : ℝ, (∀ x, p i x = p i 0 * exp (k / 2 * x ^ 2 + b * x))
      ∧ (∀ y, p j y = p j 0 * exp (k / 2 * y ^ 2 + b * y))
      ∧ ∀ z, r i j z = r i j 0 * exp (k * z ^ 2) := by
  refine exists_gaussian_of_rotation_invariant_prod (hp i) (hp j) (hr i j) (hpd i) (hpd j)
    (hrd i j) fun θ x y z => ?_
  set V := twoColumns i j with hV
  have hVV : Vᵀ * V = 1 := transpose_twoColumns_mul hij.ne
  set R : Matrix (Fin 2) (Fin 2) ℝ := !![cos θ, -sin θ; sin θ, cos θ] with hR
  have hRR : R * Rᵀ = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [hR, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination cos_sq_add_sin_sq θ
  set O : Matrix ι ι ℝ := 1 + V * (R - 1) * Vᵀ with hO
  have hOV : O * V = V * R := by
    rw [hO, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hVV, Matrix.mul_one,
      Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
  have hOO : O ∈ orthogonalGroup ι ℝ := by
    rw [mem_orthogonalGroup_iff]
    have hOt : Oᵀ = 1 + V * (Rᵀ - 1) * Vᵀ := by
      rw [hO, transpose_add, transpose_one, transpose_mul, transpose_mul, transpose_transpose,
        transpose_sub, transpose_one, Matrix.mul_assoc]
    have h0 : (R - 1) + (Rᵀ - 1) + (R - 1) * (Rᵀ - 1) = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hRR, Matrix.mul_one, Matrix.one_mul,
        Matrix.one_mul]
      abel
    have hmul : V * (R - 1) * Vᵀ * (V * (Rᵀ - 1) * Vᵀ) = V * ((R - 1) * (Rᵀ - 1)) * Vᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᵀ V, hVV, Matrix.one_mul]
    have h1 : V * (R - 1) * Vᵀ + V * (Rᵀ - 1) * Vᵀ + V * ((R - 1) * (Rᵀ - 1)) * Vᵀ = 0 := by
      rw [← Matrix.add_mul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.mul_add, h0,
        Matrix.mul_zero, Matrix.zero_mul]
    rw [hOt, hO, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hmul]
    calc 1 + V * (Rᵀ - 1) * Vᵀ + (V * (R - 1) * Vᵀ + V * ((R - 1) * (Rᵀ - 1)) * Vᵀ)
        = 1 + (V * (R - 1) * Vᵀ + V * (Rᵀ - 1) * Vᵀ + V * ((R - 1) * (Rᵀ - 1)) * Vᵀ) := by
          abel
      _ = 1 := by rw [h1, add_zero]
  have hsymm : (V * !![x, z; z, y] * Vᵀ).IsSymm := by
    have hM : (!![x, z; z, y] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![x, z; z, y] := by
      ext a b
      fin_cases a <;> fin_cases b <;> rfl
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hM, Matrix.mul_assoc]
  have hrot : R * !![x, z; z, y] * Rᵀ
      = !![cos θ ^ 2 * x - 2 * cos θ * sin θ * z + sin θ ^ 2 * y,
          cos θ * sin θ * (x - y) + (cos θ ^ 2 - sin θ ^ 2) * z;
          cos θ * sin θ * (x - y) + (cos θ ^ 2 - sin θ ^ 2) * z,
          sin θ ^ 2 * x + 2 * cos θ * sin θ * z + cos θ ^ 2 * y] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [hR, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have h := hinv O hOO _ hsymm
  have hconj : O * (V * !![x, z; z, y] * Vᵀ) * Oᵀ = V * (R * !![x, z; z, y] * Rᵀ) * Vᵀ := by
    have h1 : O * (V * !![x, z; z, y] * Vᵀ) * Oᵀ = (O * V) * !![x, z; z, y] * (O * V)ᵀ := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [h1, hOV]
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [hconj, hrot, hV, entryDensity_plane p r hij, entryDensity_plane p r hij] at h
  exact mul_right_cancel₀ (mul_pos (prod_pos fun a _ => hp a 0)
    (prod_pos fun e _ => hr e.1 e.2 0)).ne' h

private theorem coeff_unique {k b k' b' : ℝ}
    (h : ∀ x : ℝ, exp (k / 2 * x ^ 2 + b * x) = exp (k' / 2 * x ^ 2 + b' * x)) :
    k = k' ∧ b = b' := by
  have h1 := exp_injective (h 1)
  have h2 := exp_injective (h (-1))
  constructor <;> linarith

/-- `tr H²` of a symmetric matrix. -/
private theorem trace_sq_eq_sum {H : Matrix ι ι ℝ} (hH : H.IsSymm) :
    (H * H).trace = (∑ i, H i i ^ 2)
      + 2 * ∑ e ∈ univ.filter (fun e : ι × ι => e.1 < e.2), H e.1 e.2 ^ 2 := by
  have h1 : (H * H).trace = ∑ e : ι × ι, H e.1 e.2 ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sq]
    congr 1
    exact hH.apply i j
  have hsplit : ∀ e : ι × ι, H e.1 e.2 ^ 2
      = (if e.1 = e.2 then H e.1 e.2 ^ 2 else 0) + (if e.1 < e.2 then H e.1 e.2 ^ 2 else 0)
        + (if e.2 < e.1 then H e.1 e.2 ^ 2 else 0) := fun e => by
    rcases lt_trichotomy e.1 e.2 with h | h | h
    · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right h.asymm, zero_add, add_zero]
    · rw [ite_eq_left h, ite_eq_right h.not_lt, ite_eq_right h.symm.not_lt, add_zero,
        add_zero]
    · rw [ite_eq_right h.ne', ite_eq_right h.asymm, ite_eq_left h, zero_add, zero_add]
  have hdiag : ∑ e : ι × ι, (if e.1 = e.2 then H e.1 e.2 ^ 2 else 0) = ∑ i, H i i ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp
  have hswap : ∑ e : ι × ι, (if e.2 < e.1 then H e.1 e.2 ^ 2 else 0)
      = ∑ e : ι × ι, (if e.1 < e.2 then H e.1 e.2 ^ 2 else 0) := by
    refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun e => ?_
    rw [show H e.1 e.2 = H e.2 e.1 from hH.apply e.2 e.1]
    rfl
  rw [h1, sum_congr rfl fun e _ => hsplit e, sum_add_distrib, sum_add_distrib, hdiag, hswap,
    ← sum_filter]
  ring

/-- **Porter and Rosenzweig**: a density of real symmetric matrices with independent entries,
positive and differentiable factors, that no orthogonal change of basis changes, is
`C exp (-a tr H² + b tr H)`. -/
theorem eq_gaussian_of_isOrthogonallyInvariantDensity [Nontrivial ι] {p : ι → ℝ → ℝ}
    {r : ι → ι → ℝ → ℝ} (hp : ∀ i x, 0 < p i x) (hr : ∀ i j x, 0 < r i j x)
    (hpd : ∀ i, Differentiable ℝ (p i)) (hrd : ∀ i j, Differentiable ℝ (r i j))
    (hinv : IsOrthogonallyInvariantDensity (entryDensity p r)) :
    ∃ a b C : ℝ, 0 < C ∧ ∀ H : Matrix ι ι ℝ, H.IsSymm →
      entryDensity p r H = C * exp (-a * (H * H).trace + b * H.trace) := by
  have pair := fun {i j : ι} => exists_gaussian_pair (i := i) (j := j) hp hr hpd hrd hinv
  obtain ⟨i₀, i₁, h01⟩ : ∃ i j : ι, i < j := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne ι
    rcases hxy.lt_or_gt with h | h
    exacts [⟨x, y, h⟩, ⟨y, x, h⟩]
  obtain ⟨k, b, h0, -, -⟩ := pair h01
  have hcoeff : ∀ i : ι, ∀ k' b' : ℝ,
      (∀ x, p i x = p i 0 * exp (k' / 2 * x ^ 2 + b' * x)) →
      (∀ x, p i x = p i 0 * exp (k / 2 * x ^ 2 + b * x)) → k' = k ∧ b' = b :=
    fun i k' b' h1 h2 => coeff_unique fun x =>
      mul_left_cancel₀ (hp i 0).ne' ((h1 x).symm.trans (h2 x))
  have hpform : ∀ i x, p i x = p i 0 * exp (k / 2 * x ^ 2 + b * x) := by
    intro i
    rcases lt_trichotomy i i₀ with h | rfl | h
    · obtain ⟨k', b', hi, hi0, -⟩ := pair h
      obtain ⟨rfl, rfl⟩ := hcoeff i₀ k' b' hi0 h0
      exact hi
    · exact h0
    · obtain ⟨k', b', hi0, hi, -⟩ := pair h
      obtain ⟨rfl, rfl⟩ := hcoeff i₀ k' b' hi0 h0
      exact hi
  have hrform : ∀ i j, i < j → ∀ z, r i j z = r i j 0 * exp (k * z ^ 2) := by
    intro i j hij
    obtain ⟨k', b', hi, -, hz⟩ := pair hij
    obtain ⟨rfl, rfl⟩ := hcoeff i k' b' hi (hpform i)
    exact hz
  refine ⟨-(k / 2), b,
    (∏ i, p i 0) * ∏ e ∈ univ.filter (fun e : ι × ι => e.1 < e.2), r e.1 e.2 0,
    mul_pos (prod_pos fun i _ => hp i 0) (prod_pos fun e _ => hr e.1 e.2 0), fun H hH => ?_⟩
  rw [entryDensity, prod_congr rfl fun i _ => hpform i (H i i),
    prod_congr rfl fun e he => hrform e.1 e.2 (mem_filter.1 he).2 (H e.1 e.2),
    prod_mul_distrib, prod_mul_distrib, ← exp_sum, ← exp_sum, mul_mul_mul_comm, ← exp_add]
  congr 2
  rw [trace_sq_eq_sum hH, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  simp only [Matrix.trace, diag_apply]
  ring

end PhysicsMath.QuantumMechanics.QuantumChaos
