module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# The Laplacian of a product over pairs

For `ψ(x) = exp(∑_{i<j} w(x_i - x_j) + ∑_i v(x_i))`, a product of functions of pairs and of single
coordinates, `∑_k ∂_k² ψ = ψ ∑_k (G_k² + ∂_k G_k)` with `G_k = ∑_{j ≠ k} w'(x_k - x_j) + v'(x_k)`.
If the pair terms satisfy a three-term identity, the sum of the squares reduces to pairs. Pure
analysis; no physical assumption is used.

## Main results
- `laplacian_exp_pairPotentialSum`: the formula
- `contDiffOn_exp_pairPotentialSum`: the product is `C²`
- `sum_sq_sum_erase`: `∑_i (∑_{j≠i} f_ij)² = ∑ f_ij² + c N(N-1)(N-2)/3`
- `sum_erase_eq_two_mul_sum_Ioi`: ordered and unordered pairs
- `cot_cot_add_add`: `cot a cot b + cot b cot c + cot c cot a = 1` for `a + b + c = 0`
-/

@[expose] public section

open Finset Real
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {N : ℕ}

/-- The exponent `(1/2) ∑_{i,j} w(x_i - x_j) + ∑_i v(x_i)`. -/
noncomputable def pairPotentialSum (w v : ℝ → ℝ) (x : Fin N → ℝ) : ℝ :=
  (1 / 2) * ∑ i, ∑ j, w (x i - x j) + ∑ i, v (x i)

/-- The points at which all differences of coordinates lie in `D`. -/
def pairDomain (N : ℕ) (D : Set ℝ) : Set (Fin N → ℝ) :=
  {x | ∀ i j, i ≠ j → x i - x j ∈ D}

theorem isOpen_pairDomain {D : Set ℝ} (hD : IsOpen D) : IsOpen (pairDomain N D) := by
  have e : pairDomain N D = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), (fun x : Fin N → ℝ => x i - x j) ⁻¹' D := by
    ext x
    simp [pairDomain]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => hD.preimage (by fun_prop)

private theorem sum_sum_ite_sub (a : Fin N → Fin N → ℝ) (ha : ∀ i j, i ≠ j → a j i = -a i j)
    (k : Fin N) :
    (1 / 2) * ∑ i, ∑ j, (if i = j then 0 else
        a i j * ((if i = k then (1 : ℝ) else 0) - if j = k then 1 else 0))
      = ∑ j ∈ univ.erase k, a k j := by
  have e : ∀ i j, (if i = j then 0 else
        a i j * ((if i = k then (1 : ℝ) else 0) - if j = k then 1 else 0))
      = (if i = k then (if k = j then 0 else a k j) else 0)
        + (if j = k then (if k = i then 0 else a k i) else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · simp [hik]
      · simp [hik]
    by_cases hik : i = k
    · subst hik
      simp [hij, Ne.symm hij]
    by_cases hjk : j = k
    · subst hjk
      simp [hik, Ne.symm hik, ha i j hij]
    simp [hij, hik, hjk]
  have h : ∑ j, (if k = j then 0 else a k j) = ∑ j ∈ univ.erase k, a k j := by
    rw [← sum_erase univ (a := k) (f := fun j => if k = j then (0 : ℝ) else a k j)
      (ite_eq_left rfl)]
    exact sum_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj).symm
  simp only [e, sum_add_distrib, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_eq_left,
    h]
  ring

section

variable {D : Set ℝ} {w w' w'' v v' v'' : ℝ → ℝ} {x : Fin N → ℝ}

/-- `∂_k` of the exponent: `G_k = ∑_{j≠k} w'(x_k - x_j) + v'(x_k)`. -/
private theorem partialDeriv_exp_pairPotentialSum (hw : ∀ s ∈ D, HasDerivAt w (w' s) s)
    (hv : ∀ s, HasDerivAt v (v' s) s) (hodd : ∀ s, w' (-s) = -w' s) (hx : x ∈ pairDomain N D)
    (k : Fin N) :
    DifferentiableAt ℝ (fun y => exp (pairPotentialSum w v y)) x ∧
      partialDeriv k (fun y => exp (pairPotentialSum w v y)) x
        = exp (pairPotentialSum w v x) * (∑ j ∈ univ.erase k, w' (x k - x j) + v' (x k)) := by
  have hpair : ∀ i j : Fin N, HasFDerivAt (fun y : Fin N → ℝ => w (y i - y j))
      (if i = j then 0 else w' (x i - x j) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i
          - ContinuousLinearMap.proj j)) x := by
    intro i j
    split_ifs with h
    · subst h
      simp only [sub_self]
      exact hasFDerivAt_const _ _
    exact (hw _ (hx i j h)).comp_hasFDerivAt x
      ((hasFDerivAt_apply i x).sub (hasFDerivAt_apply j x))
  have hone : ∀ i : Fin N, HasFDerivAt (fun y : Fin N → ℝ => v (y i))
      (v' (x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) x := fun i =>
    (hv _).comp_hasFDerivAt x (hasFDerivAt_apply i x)
  have h := (((HasFDerivAt.fun_sum (u := univ) fun i _ =>
    HasFDerivAt.fun_sum (u := univ) fun j _ => hpair i j).const_mul (1 / 2)).add
    (HasFDerivAt.fun_sum (u := univ) fun i _ => hone i)).exp
  refine ⟨h.differentiableAt, ?_⟩
  rw [partialDeriv, show (fun y => exp (pairPotentialSum w v y))
    = fun y : Fin N → ℝ => exp ((1 / 2) * ∑ i, ∑ j, w (y i - y j) + ∑ i, v (y i)) from rfl]
  refine (congrArg (fun L : (Fin N → ℝ) →L[ℝ] ℝ => L (Pi.single k 1)) h.fderiv).trans ?_
  have e : ∀ i j : Fin N, (if i = j then (0 : (Fin N → ℝ) →L[ℝ] ℝ) else w' (x i - x j) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i - ContinuousLinearMap.proj j))
          (Pi.single k 1)
      = if i = j then 0 else
        w' (x i - x j) * ((if i = k then (1 : ℝ) else 0) - if j = k then 1 else 0) := by
    intro i j
    split_ifs <;> simp_all
  have hs := sum_sum_ite_sub (fun i j => w' (x i - x j))
    (fun i j _ => by rw [← hodd, neg_sub]) k
  have hv1 : ∑ i, v' (x i) * (Pi.single k 1 : Fin N → ℝ) i = v' (x k) := by
    simp [Pi.single_apply]
  simp only [_root_.smul_apply, _root_.add_apply, _root_.sum_apply, e,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [hs, hv1, pairPotentialSum]
  rfl

/-- **The Laplacian of a product over pairs.** -/
theorem laplacian_exp_pairPotentialSum (hD : IsOpen D) (hw : ∀ s ∈ D, HasDerivAt w (w' s) s)
    (hw' : ∀ s ∈ D, HasDerivAt w' (w'' s) s) (hv : ∀ s, HasDerivAt v (v' s) s)
    (hv' : ∀ s, HasDerivAt v' (v'' s) s) (hodd : ∀ s, w' (-s) = -w' s) (hx : x ∈ pairDomain N D) :
    ∑ k, partialDeriv k (partialDeriv k fun y => exp (pairPotentialSum w v y)) x
      = exp (pairPotentialSum w v x) * ∑ k, ((∑ j ∈ univ.erase k, w' (x k - x j) + v' (x k)) ^ 2
          + (∑ j ∈ univ.erase k, w'' (x k - x j) + v'' (x k))) := by
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  set G : (Fin N → ℝ) → ℝ := fun y => ∑ j ∈ univ.erase k, w' (y k - y j) + v' (y k) with hG
  have heq : (partialDeriv k fun y => exp (pairPotentialSum w v y))
      =ᶠ[𝓝 x] fun y => exp (pairPotentialSum w v y) * G y := by
    filter_upwards [(isOpen_pairDomain hD).mem_nhds hx] with y hy
    exact (partialDeriv_exp_pairPotentialSum hw hv hodd hy k).2
  have hGd : HasFDerivAt G ((∑ j ∈ univ.erase k, w'' (x k - x j) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k - ContinuousLinearMap.proj j))
      + v'' (x k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k) x := by
    refine (HasFDerivAt.fun_sum fun j hj => ?_).add
      ((hv' _).comp_hasFDerivAt x (hasFDerivAt_apply k x))
    exact (hw' _ (hx k j (ne_of_mem_erase hj).symm)).comp_hasFDerivAt x
      ((hasFDerivAt_apply k x).sub (hasFDerivAt_apply j x))
  have hE := partialDeriv_exp_pairPotentialSum hw hv hodd hx k
  have hmul := (hE.1.hasFDerivAt.mul hGd).fderiv
  have h1 : fderiv ℝ (fun y => exp (pairPotentialSum w v y)) x (Pi.single k 1)
      = exp (pairPotentialSum w v x) * G x := hE.2
  have h2 : ∑ j ∈ univ.erase k,
        (w'' (x k - x j) - w'' (x k - x j) * (Pi.single k 1 : Fin N → ℝ) j)
      = ∑ j ∈ univ.erase k, w'' (x k - x j) :=
    sum_congr rfl fun j hj => by
      rw [Pi.single_eq_of_ne (ne_of_mem_erase hj), mul_zero, sub_zero]
  rw [partialDeriv, heq.fderiv_eq, show (fun y => exp (pairPotentialSum w v y) * G y)
    = (fun y => exp (pairPotentialSum w v y)) * G from rfl, hmul]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, _root_.sub_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, h1, Pi.single_eq_same, mul_one, mul_sub]
  rw [h2]
  simp only [hG]
  ring

/-- The product over pairs is twice continuously differentiable where the pair function is. -/
theorem contDiffOn_exp_pairPotentialSum (hw : ContDiffOn ℝ 2 w D) (hw0 : ∀ s : ℝ, s = 0 →
    w s = w 0) (hv : ContDiff ℝ 2 v) :
    ContDiffOn ℝ 2 (fun y => exp (pairPotentialSum w v y)) (pairDomain N D) := by
  refine ContDiffOn.exp (ContDiffOn.add (contDiffOn_const.mul
    (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_))
    (ContDiffOn.sum fun i _ => ?_))
  · rcases eq_or_ne i j with rfl | hij
    · exact (contDiffOn_const (c := w 0)).congr fun y _ => hw0 _ (sub_self _)
    exact hw.comp (by fun_prop : ContDiff ℝ 2 fun y : Fin N → ℝ => y i - y j).contDiffOn
      fun y hy => hy i j hij
  · exact (hv.comp (by fun_prop : ContDiff ℝ 2 fun y : Fin N → ℝ => y i)).contDiffOn

end

/-- Sums over ordered pairs of a symmetric function are twice the sums over unordered pairs. -/
theorem sum_erase_eq_two_mul_sum_Ioi (g : Fin N → Fin N → ℝ) (hg : ∀ i j, g j i = g i j) :
    ∑ i, ∑ j ∈ univ.erase i, g i j = 2 * ∑ i, ∑ j ∈ Ioi i, g i j := by
  have e : ∀ i : Fin N, univ.erase i = Iio i ∪ Ioi i := fun i => by
    ext j
    simp [lt_or_lt_iff_ne]
  have hd : ∀ i : Fin N, Disjoint (Iio i) (Ioi i) := fun i =>
    disjoint_left.2 fun j h1 h2 => lt_asymm (mem_Iio.1 h1) (mem_Ioi.1 h2)
  have h : ∑ i, ∑ j ∈ Iio i, g i j = ∑ i, ∑ j ∈ Ioi i, g i j := by
    rw [sum_comm' (t' := univ) (s' := fun j => Ioi j) (by simp)]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => hg j i
  simp only [e, sum_union (hd _), sum_add_distrib, h, two_mul]

private theorem sum_ite_distinct (c : ℝ) :
    ∑ i : Fin N, ∑ j, ∑ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then c else 0)
      = c * (N * (N - 1) * (N - 2)) := by
  have h3 : ∀ i j : Fin N, ∑ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then c else 0)
      = if i = j then 0 else c * ((N : ℝ) - 2) := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    rw [ite_eq_right hij]
    have e : ∀ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then c else 0)
        = c - (if i = k then c else 0) - (if j = k then c else 0) := by
      intro k
      rcases eq_or_ne i k with rfl | hik
      · simp [hij, hij.symm]
      rcases eq_or_ne j k with rfl | hjk
      · simp [hik]
      simp [hij, hik, hjk]
    simp only [e, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, sum_ite_eq, mem_univ,
      ite_eq_left, nsmul_eq_mul]
    ring
  have h2 : ∀ i : Fin N, ∑ j : Fin N, (if i = j then 0 else c * ((N : ℝ) - 2))
      = c * ((N : ℝ) - 2) * ((N : ℝ) - 1) := by
    intro i
    have e : ∀ j : Fin N, (if i = j then (0 : ℝ) else c * ((N : ℝ) - 2))
        = c * ((N : ℝ) - 2) - if i = j then c * ((N : ℝ) - 2) else 0 := fun j => by
      split_ifs <;> ring
    simp only [e, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, sum_ite_eq, mem_univ,
      ite_eq_left, nsmul_eq_mul]
    ring
  simp only [h3, h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The three-body terms reduce to a constant** if `f` is antisymmetric and the cyclic sum
`f_ij f_ik + f_jk f_ji + f_ki f_kj` is the constant `c` for distinct indices. -/
theorem sum_sq_sum_erase (f : Fin N → Fin N → ℝ) {c : ℝ}
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → f i j * f i k + f j k * f j i + f k i * f k j = c) :
    ∑ i, (∑ j ∈ univ.erase i, f i j) ^ 2
      = (∑ i, ∑ j ∈ univ.erase i, f i j ^ 2) + c * (N * (N - 1) * (N - 2)) / 3 := by
  set g : Fin N → Fin N → Fin N → ℝ :=
    fun i j k => if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j * f i k else 0 with hg
  have hsq : ∀ i, (∑ j ∈ univ.erase i, f i j) ^ 2
      = (∑ j ∈ univ.erase i, f i j ^ 2) + ∑ j, ∑ k, g i j k := by
    intro i
    have e : ∀ u : Fin N → ℝ, ∑ j ∈ univ.erase i, u j = ∑ j, if i = j then 0 else u j := by
      intro u
      rw [← sum_erase univ (a := i) (f := fun j => if i = j then (0 : ℝ) else u j)
        (ite_eq_left rfl)]
      exact sum_congr rfl fun j hj => (ite_eq_right (ne_of_mem_erase hj).symm).symm
    rw [e, e, sq, sum_mul_sum]
    have split : ∀ j k : Fin N, (if i = j then 0 else f i j) * (if i = k then 0 else f i k)
        = (if j = k then (if i = j then 0 else f i j ^ 2) else 0) + g i j k := by
      intro j k
      simp only [hg]
      rcases eq_or_ne j k with rfl | hjk
      · split_ifs <;> simp_all [sq]
      split_ifs <;> simp_all
    simp only [split, sum_add_distrib, sum_ite_eq, mem_univ, ite_eq_left]
  have rot : ∑ i, ∑ j, ∑ k, g j k i = ∑ i, ∑ j, ∑ k, g i j k := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  have rot' : ∑ i, ∑ j, ∑ k, g k i j = ∑ i, ∑ j, ∑ k, g i j k :=
    (sum_congr rfl fun i _ => sum_comm).trans sum_comm
  have three : ∑ i, ∑ j, ∑ k, (g i j k + g j k i + g k i j)
      = c * (N * (N - 1) * (N - 2)) := by
    rw [← sum_ite_distinct c]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp only [hg]
    by_cases hd : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · obtain ⟨h1, h2, h3⟩ := hd
      rw [ite_eq_left ⟨h1, h2, h3⟩, ite_eq_left ⟨h3, h1.symm, h2.symm⟩,
        ite_eq_left ⟨h2.symm, h3.symm, h1⟩, ite_eq_left ⟨h1, h2, h3⟩]
      exact h i j k h1 h2 h3
    rw [ite_eq_right hd, ite_eq_right (fun e => hd ⟨e.2.1.symm, e.2.2.symm, e.1⟩),
      ite_eq_right (fun e => hd ⟨e.2.2, e.1.symm, e.2.1.symm⟩), add_zero, add_zero,
      ite_eq_right hd]
  simp only [sum_add_distrib, rot, rot'] at three
  simp only [hsq, sum_add_distrib]
  linear_combination (1 / 3 : ℝ) * three

/-- `cot a cot b + cot b cot c + cot c cot a = 1` if `a + b + c = 0`. -/
theorem cot_cot_add_add {a b c : ℝ} (h : a + b + c = 0) (ha : sin a ≠ 0) (hb : sin b ≠ 0)
    (hc : sin c ≠ 0) : cot a * cot b + cot b * cot c + cot c * cot a = 1 := by
  obtain rfl : c = -(a + b) := by linarith
  rw [sin_neg, neg_ne_zero, sin_add] at hc
  simp only [cot_eq_cos_div_sin, cos_neg, sin_neg, cos_add, sin_add]
  field_simp
  ring

end PhysicsMath.Mathematics
