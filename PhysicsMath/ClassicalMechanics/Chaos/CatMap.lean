module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Dynamics.PeriodicPts.Defs
public import PhysicsMath.Mathematics.TorusMatrix

/-!
# Arnold's cat map: a reversible area-preserving map with exponential separation

`A = [[2, 1], [1, 1]]` acts on the torus `(ℝ/ℤ)²`. The map preserves the area and is reversible.
Along one eigenvector distances are multiplied by `λ = (3 + √5)/2` at every step, along the other
by `1/λ`. It has `λⁿ + λ⁻ⁿ - 2` periodic points of period dividing `n`, and the periodic points
are dense. `CatMapMixing` shows that it is mixing.

## Physical assumptions
The map is a model, not derived from mechanics. Time is discrete.

## Main definitions
- `catMap`, `catInv`, `catReversal`
- `catEigenvalue`: `λ = (3 + √5)/2`

## Main results
- `measurePreserving_catMap`, `catReversal_catMap`: area preserving and reversible
- `iterate_catMap_add_unstable`, `iterate_catMap_add_stable`: stretching and squeezing
- `natCard_fixedPoints_iterate_catMap`: the number of periodic points
- `mem_periodicPts_catMap_of_nsmul_eq_zero`, `dense_periodicPts_catMap`

## References
- R. M. May, *Simple mathematical models with very complicated dynamics*, Nature **261**, 459
  (1976)
- J. Banks, J. Brooks, G. Cairns, G. Davis, P. Stacey, *On Devaney's definition of chaos*, Am.
  Math. Mon. **99**, 332 (1992)
-/

@[expose] public section

open Matrix MeasureTheory Function Real PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.Chaos

/-- The matrix of the cat map. -/
def catMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 1]

/-- The cat map `(θ₀, θ₁) ↦ (2θ₀ + θ₁, θ₀ + θ₁)`. -/
def catMap (θ : UnitAddTorus (Fin 2)) : UnitAddTorus (Fin 2) := torusMap catMatrix θ

/-- The inverse of the cat map. -/
def catInv (θ : UnitAddTorus (Fin 2)) : UnitAddTorus (Fin 2) := torusMap !![1, -1; -1, 2] θ

/-- The reversal `(θ₀, θ₁) ↦ (θ₁ - θ₀, θ₁)`. -/
def catReversal (θ : UnitAddTorus (Fin 2)) : UnitAddTorus (Fin 2) :=
  torusMap !![-1, 1; 0, 1] θ

theorem catInv_catMap (θ : UnitAddTorus (Fin 2)) : catInv (catMap θ) = θ := by
  have h : (!![1, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) * catMatrix = 1 := by decide
  rw [catInv, catMap, ← torusMap_mul, h, torusMap_one]

theorem catMap_catInv (θ : UnitAddTorus (Fin 2)) : catMap (catInv θ) = θ := by
  have h : catMatrix * (!![1, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by decide
  rw [catInv, catMap, ← torusMap_mul, h, torusMap_one]

theorem catReversal_catReversal (θ : UnitAddTorus (Fin 2)) :
    catReversal (catReversal θ) = θ := by
  have h : (!![-1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![-1, 1; 0, 1] = 1 := by decide
  rw [catReversal, catReversal, ← torusMap_mul, h, torusMap_one]

/-- **The cat map is reversible**: `R A R = A⁻¹` with `R² = 1`. -/
theorem catReversal_catMap (θ : UnitAddTorus (Fin 2)) :
    catReversal (catMap (catReversal θ)) = catInv θ := by
  have h : (!![-1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * catMatrix * !![-1, 1; 0, 1]
      = !![1, -1; -1, 2] := by decide
  rw [catReversal, catReversal, catMap, catInv, ← torusMap_mul, ← torusMap_mul, h]

theorem det_catMatrix : catMatrix.det = 1 := by decide

/-- **The cat map preserves the area.** -/
theorem measurePreserving_catMap : MeasurePreserving catMap volume volume :=
  measurePreserving_torusMap (det_catMatrix ▸ isUnit_one)

theorem injective_catMap : Injective catMap := LeftInverse.injective catInv_catMap

theorem iterate_catMap (n : ℕ) (θ : UnitAddTorus (Fin 2)) :
    catMap^[n] θ = torusMap (catMatrix ^ n) θ :=
  iterate_torusMap catMatrix n θ

/-- The factor `λ = (3 + √5)/2` by which the unstable direction is stretched. -/
noncomputable def catEigenvalue : ℝ := (3 + √5) / 2

theorem one_lt_catEigenvalue : 1 < catEigenvalue := by
  have := sqrt_nonneg 5
  rw [catEigenvalue]
  linarith

theorem catEigenvalue_inv : catEigenvalue⁻¹ = (3 - √5) / 2 := by
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  refine inv_eq_of_mul_eq_one_right ?_
  rw [catEigenvalue]
  linear_combination (-1 / 4 : ℝ) * h5

/-- An eigenvector of the integer matrix gives a direction along which distances are multiplied
by the eigenvalue. -/
private theorem iterate_catMap_add_eigenvector {c : ℝ} {v : Fin 2 → ℝ}
    (hv : (catMatrix.map (Int.castRingHom ℝ)) *ᵥ v = c • v) (n : ℕ)
    (θ : UnitAddTorus (Fin 2)) (s : ℝ) :
    catMap^[n] (θ + fun i => ((s * v i : ℝ) : UnitAddCircle))
      = catMap^[n] θ + fun i => ((c ^ n * s * v i : ℝ) : UnitAddCircle) := by
  have step : ∀ (θ : UnitAddTorus (Fin 2)) (s : ℝ),
      catMap (θ + fun i => ((s * v i : ℝ) : UnitAddCircle))
        = catMap θ + fun i => ((c * s * v i : ℝ) : UnitAddCircle) := by
    intro θ s
    have h : (catMatrix.map (Int.castRingHom ℝ)) *ᵥ (fun i => s * v i)
        = fun i => c * s * v i := by
      have e : (fun i => s * v i) = s • v := by
        funext i
        rw [Pi.smul_apply, smul_eq_mul]
      rw [e, mulVec_smul, hv]
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [catMap, catMap, map_add, torusMap_coe, h]
  induction n generalizing θ s with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply, step, ih]
    simp only [pow_succ, mul_assoc]

/-- **Stretching**: along `(1, (√5 - 1)/2)` distances are multiplied by `λ` at every step. -/
theorem iterate_catMap_add_unstable (n : ℕ) (θ : UnitAddTorus (Fin 2)) (s : ℝ) :
    catMap^[n] (θ + fun i => ((s * ![1, (√5 - 1) / 2] i : ℝ) : UnitAddCircle))
      = catMap^[n] θ
        + fun i => ((catEigenvalue ^ n * s * ![1, (√5 - 1) / 2] i : ℝ) : UnitAddCircle) := by
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  refine iterate_catMap_add_eigenvector ?_ n θ s
  funext i
  fin_cases i <;> simp [catMatrix, catEigenvalue, mulVec, dotProduct, Fin.sum_univ_two]
  · ring
  · linear_combination (-1 / 4 : ℝ) * h5

/-- **Squeezing**: along `(1, -(√5 + 1)/2)` distances are multiplied by `1/λ` at every step. -/
theorem iterate_catMap_add_stable (n : ℕ) (θ : UnitAddTorus (Fin 2)) (s : ℝ) :
    catMap^[n] (θ + fun i => ((s * ![1, -(√5 + 1) / 2] i : ℝ) : UnitAddCircle))
      = catMap^[n] θ
        + fun i => ((catEigenvalue⁻¹ ^ n * s * ![1, -(√5 + 1) / 2] i : ℝ) : UnitAddCircle) := by
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  refine iterate_catMap_add_eigenvector ?_ n θ s
  funext i
  rw [catEigenvalue_inv]
  fin_cases i <;> simp [catMatrix, mulVec, dotProduct, Fin.sum_univ_two]
  · ring
  · linear_combination (-1 / 4 : ℝ) * h5

/-- `tr Aⁿ = λⁿ + λ⁻ⁿ`. -/
theorem trace_catMatrix_pow (n : ℕ) :
    ((catMatrix ^ n).trace : ℝ) = catEigenvalue ^ n + catEigenvalue⁻¹ ^ n := by
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have hrec : ∀ n, (catMatrix ^ (n + 2)).trace
      = 3 * (catMatrix ^ (n + 1)).trace - (catMatrix ^ n).trace := by
    intro n
    have h : catMatrix ^ 2 = (3 : ℤ) • catMatrix - 1 := by decide
    rw [pow_add, h, mul_sub, mul_one, mul_smul_comm, ← pow_succ, trace_sub, trace_smul,
      smul_eq_mul]
  have hl : catEigenvalue ^ 2 = 3 * catEigenvalue - 1 := by
    rw [catEigenvalue]
    linear_combination (1 / 4 : ℝ) * h5
  have hi : catEigenvalue⁻¹ ^ 2 = 3 * catEigenvalue⁻¹ - 1 := by
    rw [catEigenvalue_inv]
    linear_combination (1 / 4 : ℝ) * h5
  suffices h : ∀ n, ((catMatrix ^ n).trace : ℝ) = catEigenvalue ^ n + catEigenvalue⁻¹ ^ n
      ∧ ((catMatrix ^ (n + 1)).trace : ℝ)
        = catEigenvalue ^ (n + 1) + catEigenvalue⁻¹ ^ (n + 1) from (h n).1
  intro n
  induction n with
  | zero =>
    have h1 : catMatrix.trace = 3 := by decide
    refine ⟨by norm_num [trace_one], ?_⟩
    rw [zero_add, pow_one, pow_one, pow_one, h1, catEigenvalue_inv, catEigenvalue]
    push_cast
    ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [hrec, Int.cast_sub, Int.cast_mul, ih.1, ih.2]
    push_cast
    linear_combination -(catEigenvalue ^ n) * hl - (catEigenvalue⁻¹ ^ n) * hi

private theorem two_lt_trace_catMatrix_pow {n : ℕ} (hn : n ≠ 0) :
    2 < (catMatrix ^ n).trace := by
  have h : (2 : ℝ) < ((catMatrix ^ n).trace : ℝ) := by
    rw [trace_catMatrix_pow, inv_pow]
    set x := catEigenvalue ^ n with hx
    have h1 : 1 < x := one_lt_pow₀ one_lt_catEigenvalue hn
    have h0 : 0 < x := zero_lt_one.trans h1
    have e : x + x⁻¹ = 2 + (x - 1) ^ 2 / x := by
      field_simp
      ring
    rw [e]
    have := sub_pos.2 h1
    exact lt_add_of_pos_right _ (by positivity)
  exact_mod_cast h

/-- `det (Aⁿ - 1) = 2 - tr Aⁿ`. -/
theorem det_catMatrix_pow_sub_one (n : ℕ) :
    (catMatrix ^ n - 1).det = 2 - (catMatrix ^ n).trace := by
  have h : (catMatrix ^ n).det = 1 := by rw [det_pow, det_catMatrix, one_pow]
  rw [det_fin_two] at h
  rw [det_fin_two, trace_fin_two]
  simp only [Matrix.sub_apply, one_apply_eq,
    one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
    sub_zero]
  linear_combination h

theorem det_catMatrix_pow_sub_one_ne_zero {n : ℕ} (hn : n ≠ 0) :
    (catMatrix ^ n - 1).det ≠ 0 := by
  have := two_lt_trace_catMatrix_pow hn
  rw [det_catMatrix_pow_sub_one]
  omega

/-- **The number of periodic points**: `Aⁿ` has exactly `λⁿ + λ⁻ⁿ - 2` fixed points. -/
theorem natCard_fixedPoints_iterate_catMap {n : ℕ} (hn : n ≠ 0) :
    (Nat.card (fixedPoints catMap^[n]) : ℝ)
      = catEigenvalue ^ n + catEigenvalue⁻¹ ^ n - 2 := by
  have hset : fixedPoints catMap^[n] = (torusMap (catMatrix ^ n - 1)).ker := by
    ext θ
    have h : torusMap (catMatrix ^ n - 1) θ = torusMap (catMatrix ^ n) θ - θ := by
      conv_rhs => arg 2; rw [← torusMap_one θ]
      funext i
      simp only [Pi.sub_apply, torusMap_apply, Matrix.sub_apply, sub_smul,
        Finset.sum_sub_distrib]
    rw [mem_fixedPoints, IsFixedPt, iterate_catMap, SetLike.mem_coe, AddMonoidHom.mem_ker, h,
      sub_eq_zero]
  have hcard : Nat.card (fixedPoints catMap^[n]) = (catMatrix ^ n - 1).det.natAbs := by
    rw [hset]
    exact natCard_ker_torusMap (det_catMatrix_pow_sub_one_ne_zero hn)
  have h2 := two_lt_trace_catMatrix_pow hn
  rw [hcard, det_catMatrix_pow_sub_one, Nat.cast_natAbs, abs_of_neg (by omega), neg_sub,
    Int.cast_sub, trace_catMatrix_pow, Int.cast_ofNat]

/-- **Points with rational coordinates are periodic.** -/
theorem mem_periodicPts_catMap_of_nsmul_eq_zero {θ : UnitAddTorus (Fin 2)} {N : ℕ} (hN : N ≠ 0)
    (hθ : N • θ = 0) : θ ∈ periodicPts catMap := by
  -- the points with `N θ = 0` form a finite invariant set
  set M : Matrix (Fin 2) (Fin 2) ℤ := diagonal fun _ => (N : ℤ) with hM
  have hMθ : ∀ x : UnitAddTorus (Fin 2), torusMap M x = N • x := by
    intro x
    funext i
    rw [torusMap_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hM, hj.symm]) (by simp),
      hM, diagonal_apply_eq, natCast_zsmul, Pi.smul_apply]
  have hdet : M.det ≠ 0 := by
    rw [hM, det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun _ _ => Int.natCast_ne_zero.2 hN
  have hfin : ((torusMap M).ker : Set (UnitAddTorus (Fin 2))).Finite := by
    have : Finite (torusMap M).ker := Nat.finite_of_card_ne_zero (by
      rw [natCard_ker_torusMap hdet]
      exact Int.natAbs_ne_zero.2 hdet)
    exact Set.toFinite _
  have hmem : ∀ n, catMap^[n] θ ∈ ((torusMap M).ker : Set (UnitAddTorus (Fin 2))) := by
    intro n
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, hMθ, iterate_catMap, ← map_nsmul, hθ, map_zero]
  obtain ⟨a, b, hab, h⟩ := hfin.exists_lt_map_eq_of_forall_mem hmem
  refine mk_mem_periodicPts (Nat.sub_pos_of_lt hab) (injective_catMap.iterate a ?_)
  rw [← iterate_add_apply, Nat.add_sub_cancel' hab.le]
  exact h.symm

/-- **The periodic points are dense.** -/
theorem dense_periodicPts_catMap : Dense (periodicPts catMap) := by
  have hQ : DenseRange fun q : ℚ => ((q : ℝ) : UnitAddCircle) :=
    (QuotientAddGroup.mk_surjective.denseRange).comp Rat.denseRange_cast
      (AddCircle.continuous_mk' (1 : ℝ))
  refine (dense_pi Set.univ fun (_ : Fin 2) _ => hQ).mono fun θ hθ => ?_
  choose q hq using fun i => hθ i (Set.mem_univ i)
  have hden : ∀ r : ℚ, r.den • ((r : ℝ) : UnitAddCircle) = 0 := by
    intro r
    have h : (r.den : ℝ) * r = (r.num : ℝ) := by
      exact_mod_cast (Rat.den_mul_eq_num r)
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, h, AddCircle.coe_eq_zero_iff]
    exact ⟨r.num, by simp⟩
  refine mem_periodicPts_catMap_of_nsmul_eq_zero (N := (q 0).den * (q 1).den)
    (mul_ne_zero (q 0).den_ne_zero (q 1).den_ne_zero) (funext fun i => ?_)
  rw [Pi.smul_apply, ← hq i, Pi.zero_apply]
  fin_cases i
  · rw [mul_comm, mul_nsmul']
    simp [hden]
  · rw [mul_nsmul']
    simp [hden]

end PhysicsMath.ClassicalMechanics.Chaos
