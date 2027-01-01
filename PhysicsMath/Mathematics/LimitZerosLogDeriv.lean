module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.LimitZerosLeNegOne

/-!
# The logarithm of an entire function with zeros on `(-∞, -1]`

Let `W` be a limit of real polynomials whose zeros are all real and at most `-1`
(`LimitZerosLeNegOne.lean`). Then `log W` is increasing and concave on `(-1, ∞)`, and its
derivatives of higher order have alternating signs, because the derivative of `log W` is a limit
of sums `∑ 1/(t + x)` with `x ≥ 1`. Pure mathematics; no physical assumption is used.

## Main results
- `LimitZerosLeNegOne.neg_one_pow_mul_iteratedDeriv_log_nonneg`: **the signs of the derivatives of
  `log W`**
-/

@[expose] public section

open Polynomial Filter Set
open scoped Topology Nat

namespace PhysicsMath.Mathematics

private theorem hasDerivAt_sum_inv_pow (k : ℕ) {z : ℂ} {x : Multiset ℝ}
    (hx : ∀ r ∈ x, z + (r : ℂ) ≠ 0) :
    HasDerivAt (fun z : ℂ => (x.map fun r : ℝ => ((z + r) ^ (k + 1))⁻¹).sum)
      (-(k + 1) * (x.map fun r : ℝ => ((z + r) ^ (k + 2))⁻¹).sum) z := by
  induction x using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const z (0 : ℂ)
  | cons r x ih =>
    have h0 := hx r (Multiset.mem_cons_self r x)
    have h1 := ((((hasDerivAt_id z).add_const (r : ℂ)).pow (k + 1)).fun_inv
      (pow_ne_zero _ h0)).add (ih fun s hs => hx s (Multiset.mem_cons_of_mem hs))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    refine h1.congr_deriv ?_
    simp only [id, Nat.add_sub_cancel, Pi.pow_apply]
    push_cast
    field_simp
    ring

private theorem hasDerivAt_prod_add {z : ℂ} {x : Multiset ℝ} (hx : ∀ r ∈ x, z + (r : ℂ) ≠ 0) :
    HasDerivAt (fun z : ℂ => (x.map fun r : ℝ => z + (r : ℂ)).prod)
      ((x.map fun r : ℝ => z + (r : ℂ)).prod * (x.map fun r : ℝ => (z + r)⁻¹).sum) z := by
  induction x using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const z (1 : ℂ)
  | cons r x ih =>
    have h0 := hx r (Multiset.mem_cons_self r x)
    have h1 := ((hasDerivAt_id z).add_const (r : ℂ)).fun_mul
      (ih fun s hs => hx s (Multiset.mem_cons_of_mem hs))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    refine h1.congr_deriv ?_
    simp only [id]
    field_simp

/-- The derivatives of the logarithmic derivative of `a ∏ (X + x)`. -/
private theorem iterate_deriv_logDeriv_eqOn {p : ℝ[X]} (hp : ZerosLeNegOne p) :
    ∃ x : Multiset ℝ, (∀ r ∈ x, 1 ≤ r) ∧ ∀ k : ℕ,
      EqOn (deriv^[k] (logDeriv fun z : ℂ => aeval z p))
        (fun z => (-1) ^ k * k ! * (x.map fun r : ℝ => ((z + r) ^ (k + 1))⁻¹).sum) slitNegOne := by
  obtain ⟨x, hx, -, h⟩ := hp.exists_eq_prod
  have hne : ∀ z ∈ slitNegOne, ∀ r ∈ x, z + (r : ℂ) ≠ 0 := fun z hz r hr h0 => hz (by
    have h1 : z = ((-r : ℝ) : ℂ) := by rw [Complex.ofReal_neg]; linear_combination h0
    rw [h1, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, by linarith [hx r hr]⟩)
  refine ⟨x, hx, fun k => ?_⟩
  induction k with
  | zero =>
    intro z hz
    have hval : (fun z : ℂ => aeval z p)
        = fun z => (p.leadingCoeff : ℂ) * (x.map fun r : ℝ => z + (r : ℂ)).prod := by
      funext z
      conv_lhs => rw [h]
      rw [map_smul, map_multiset_prod, Multiset.map_map, Complex.real_smul]
      simp
    have ha : (p.leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.leadingCoeff_pos.ne'
    have hprod : (x.map fun r : ℝ => z + (r : ℂ)).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 => ?_
      obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.1 h0
      exact hne z hz r hr hr0
    rw [Function.iterate_zero, id, hval, logDeriv_const_mul z _ ha, logDeriv_apply,
      (hasDerivAt_prod_add (hne z hz)).deriv, mul_div_cancel_left₀ _ hprod]
    simp
  | succ k ih =>
    intro z hz
    rw [Function.iterate_succ_apply', (ih.eventuallyEq_of_mem
      (isOpen_slitNegOne.mem_nhds hz)).deriv_eq,
      ((hasDerivAt_sum_inv_pow k (hne z hz)).const_mul _).deriv, Nat.factorial_succ]
    push_cast
    ring

namespace LimitZerosLeNegOne

variable {W : ℂ → ℂ}

theorem differentiableOn_logDeriv (hW : LimitZerosLeNegOne W) :
    DifferentiableOn ℂ (logDeriv W) slitNegOne :=
  (hW.differentiable.differentiableOn.deriv isOpen_slitNegOne).div
    hW.differentiable.differentiableOn fun _ hz => hW.ne_zero hz

theorem differentiableOn_iterate_deriv_logDeriv (hW : LimitZerosLeNegOne W) (k : ℕ) :
    DifferentiableOn ℂ (deriv^[k] (logDeriv W)) slitNegOne := by
  induction k with
  | zero => exact hW.differentiableOn_logDeriv
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.deriv isOpen_slitNegOne

/-- The derivatives of `log W`, as the real parts of holomorphic functions. -/
theorem iteratedDeriv_log_eq (hW : LimitZerosLeNegOne W) (k : ℕ) {t : ℝ} (ht : -1 < t) :
    iteratedDeriv (k + 1) (fun s : ℝ => Real.log (W s).re) t
      = (deriv^[k] (logDeriv W) t).re := by
  induction k generalizing t with
  | zero =>
    rw [zero_add, iteratedDeriv_one]
    have h1 := ((hW.differentiable t).hasDerivAt.real_of_complex).log (hW.re_pos ht).ne'
    rw [h1.deriv, Function.iterate_zero, id, logDeriv_apply, ← hW.ofReal_re t,
      Complex.div_ofReal_re, hW.ofReal_re]
  | succ k ih =>
    have h1 : iteratedDeriv (k + 1) (fun s : ℝ => Real.log (W s).re)
        =ᶠ[𝓝 t] fun s : ℝ => (deriv^[k] (logDeriv W) s).re := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using ih hs
    rw [iteratedDeriv_succ, h1.deriv_eq, Function.iterate_succ_apply']
    exact (((hW.differentiableOn_iterate_deriv_logDeriv k).differentiableAt
      (isOpen_slitNegOne.mem_nhds (ofReal_mem_slitNegOne ht))).hasDerivAt.real_of_complex).deriv

/-- **The derivatives of `log W` have alternating signs** on `(-1, ∞)`: the first one is
non-negative, the second one is non-positive, and so on. -/
theorem neg_one_pow_mul_iteratedDeriv_log_nonneg (hW : LimitZerosLeNegOne W) (k : ℕ) {t : ℝ}
    (ht : -1 < t) : 0 ≤ (-1) ^ k * iteratedDeriv (k + 1) (fun s : ℝ => Real.log (W s).re) t := by
  rw [hW.iteratedDeriv_log_eq k ht]
  obtain ⟨p, hp, hlim⟩ := hW.exists_tendsto
  have hd : ∀ j, DifferentiableOn ℂ (fun z : ℂ => aeval z (p j)) slitNegOne := fun j =>
    (Polynomial.differentiable_aeval (p j)).differentiableOn
  have hlim' := (tendstoLocallyUniformlyOn_univ.2 hlim).mono (subset_univ slitNegOne)
  have h0 : TendstoLocallyUniformlyOn (fun j => logDeriv fun z : ℂ => aeval z (p j)) (logDeriv W)
      atTop slitNegOne :=
    (hlim'.deriv (.of_forall hd) isOpen_slitNegOne).div₀ hlim'
      (hW.differentiable.differentiableOn.deriv isOpen_slitNegOne).continuousOn
      hW.differentiable.continuous.continuousOn fun _ hz => hW.ne_zero hz
  have hk : ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun j => deriv^[k] (logDeriv fun z : ℂ => aeval z (p j))) (deriv^[k] (logDeriv W))
      atTop slitNegOne := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact ih.deriv (.of_forall fun j =>
        (of_polynomial (hp j)).differentiableOn_iterate_deriv_logDeriv k) isOpen_slitNegOne
  refine ge_of_tendsto' (((Complex.continuous_re.tendsto _).comp
    ((hk k).tendsto_at (ofReal_mem_slitNegOne ht))).const_mul ((-1 : ℝ) ^ k)) fun j => ?_
  obtain ⟨x, hx, h⟩ := iterate_deriv_logDeriv_eqOn (hp j)
  have e : (-1 : ℂ) ^ k * k ! * (x.map fun r : ℝ => (((t : ℂ) + r) ^ (k + 1))⁻¹).sum
      = (((-1) ^ k * k ! * (x.map fun r : ℝ => ((t + r) ^ (k + 1))⁻¹).sum : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, ← Complex.ofRealHom_eq_coe (Multiset.sum _), map_multiset_sum,
      Multiset.map_map]
    simp
  rw [Function.comp_apply, (h k (ofReal_mem_slitNegOne ht)).trans e, Complex.ofReal_re, ← mul_assoc,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  refine mul_nonneg (Nat.cast_nonneg _) (Multiset.sum_nonneg fun y hy => ?_)
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
  have := hx r hr
  exact inv_nonneg.2 (pow_nonneg (by linarith) _)

end LimitZerosLeNegOne

end PhysicsMath.Mathematics
