module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Instances.Real.Lemmas
public import PhysicsMath.Mathematics.LinearODE

/-!
# Energy bands and gaps in one dimension: Hill's equation

An electron on the line in a potential `V` of period `a` with the energy `E` obeys (in units with
`ħ²/2m = 1`)

`-ψ'' + V ψ = E ψ`.

The **monodromy matrix** carries `(ψ, ψ')` at `0` to `(ψ, ψ')` at `a`. It has determinant one, and
its trace `D(E)`, the **discriminant**, is real. There is a bounded solution other than zero
exactly if `|D(E)| ≤ 2`: these energies form the bands, the others the gaps. For `|D(E)| < 2` all
solutions are bounded and two Bloch waves `ψ(x + a) = e^{±iθ} ψ(x)` with `D = 2 cos θ` form a
basis.

## Physical assumptions
- The time-independent Schrödinger equation with a real, continuous and periodic potential.

## Not covered
The self-adjoint operator on `L²(ℝ)` and the fact that its spectrum is `{E | |D(E)| ≤ 2}`; the
number and position of the bands; more than one dimension.

## Main definitions
- `IsHillSolution V E ψ`, `monodromy`, `discriminant`

## Main results
- `det_monodromy`: the determinant is one
- `exists_bounded_solution_iff`: **bands and gaps**
- `exists_bloch_basis`: **Bloch waves** inside a band

## References
- F. Bloch, Z. Phys. **52**, 555 (1929)
- W. Magnus, S. Winkler, *Hill's Equation*, ch. 1 and 2
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 8
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Electrons

open Matrix Complex Set
open PhysicsMath.Mathematics
open scoped Real ComplexConjugate NNReal

/-- `ψ` solves `-ψ'' + V ψ = E ψ`. -/
structure IsHillSolution (V : ℝ → ℝ) (E : ℝ) (ψ : ℝ → ℂ) : Prop where
  /-- `ψ` is differentiable. -/
  hasDerivAt : ∀ x, HasDerivAt ψ (deriv ψ x) x
  /-- The Schrödinger equation `ψ'' = (V - E) ψ`. -/
  equation : ∀ x, HasDerivAt (deriv ψ) (((V x - E : ℝ) : ℂ) * ψ x) x

variable {V : ℝ → ℝ} {E a : ℝ} {ψ φ : ℝ → ℂ}

theorem isHillSolution_of_hasDerivAt {ψ' : ℝ → ℂ} (h : ∀ x, HasDerivAt ψ (ψ' x) x)
    (h' : ∀ x, HasDerivAt ψ' (((V x - E : ℝ) : ℂ) * ψ x) x) : IsHillSolution V E ψ := by
  have e : deriv ψ = ψ' := funext fun x => (h x).deriv
  exact ⟨by rwa [e], by rwa [e]⟩

theorem IsHillSolution.continuous (h : IsHillSolution V E ψ) : Continuous ψ :=
  continuous_iff_continuousAt.2 fun x => (h.hasDerivAt x).continuousAt

/-- The solutions form a vector space. -/
theorem IsHillSolution.linearCombination (h : IsHillSolution V E ψ) (h' : IsHillSolution V E φ)
    (α β : ℂ) : IsHillSolution V E fun x => α * ψ x + β * φ x :=
  isHillSolution_of_hasDerivAt (ψ' := fun x => α * deriv ψ x + β * deriv φ x)
    (fun x => ((h.hasDerivAt x).const_mul α).add ((h'.hasDerivAt x).const_mul β))
    fun x => (((h.equation x).const_mul α).add ((h'.equation x).const_mul β)).congr_deriv
      (by ring)

theorem deriv_linearCombination (h : IsHillSolution V E ψ) (h' : IsHillSolution V E φ)
    (α β : ℂ) (x : ℝ) :
    deriv (fun x => α * ψ x + β * φ x) x = α * deriv ψ x + β * deriv φ x :=
  (((h.hasDerivAt x).const_mul α).add ((h'.hasDerivAt x).const_mul β)).deriv

/-- The shift by a period of the potential is again a solution. -/
theorem IsHillSolution.shift (h : IsHillSolution V E ψ) (hV : Function.Periodic V a) :
    IsHillSolution V E fun x => ψ (x + a) :=
  isHillSolution_of_hasDerivAt (ψ' := fun x => deriv ψ (x + a))
    (fun x => (h.hasDerivAt (x + a)).comp_add_const x a)
    fun x => ((h.equation (x + a)).comp_add_const x a).congr_deriv (by rw [hV x])

theorem deriv_shift (ψ : ℝ → ℂ) (a x : ℝ) : deriv (fun y => ψ (y + a)) x = deriv ψ (x + a) :=
  deriv_comp_add_const ψ a x

/-- The complex conjugate of a solution is a solution, since `V` and `E` are real. -/
theorem IsHillSolution.conj (h : IsHillSolution V E ψ) :
    IsHillSolution V E fun x => conj (ψ x) :=
  isHillSolution_of_hasDerivAt (ψ' := fun x => conj (deriv ψ x))
    (fun x => (h.hasDerivAt x).star)
    fun x => (h.equation x).star.congr_deriv (by
      rw [star_mul', ← starRingEnd_apply (((V x - E : ℝ)) : ℂ), conj_ofReal, starRingEnd_apply])

/-- A periodic continuous potential and the energy bound the coefficient of the equation. -/
private theorem exists_coefficient_bound (hc : Continuous V) (hV : Function.Periodic V a)
    (ha : a ≠ 0) (E : ℝ) : ∃ K : ℝ≥0, ∀ x, |V x - E| ≤ K := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (hV.isBounded_of_continuous ha hc)
  refine ⟨(C + |E|).toNNReal, fun x => le_trans ?_ (Real.le_coe_toNNReal _)⟩
  exact (abs_sub _ _).trans (add_le_add (hC _ ⟨x, rfl⟩) le_rfl)

/-- **Uniqueness**: a solution is determined by `ψ(0)` and `ψ'(0)`. -/
theorem IsHillSolution.ext (hc : Continuous V) (hV : Function.Periodic V a) (ha : a ≠ 0)
    (h : IsHillSolution V E ψ) (h' : IsHillSolution V E φ) (h0 : ψ 0 = φ 0)
    (h1 : deriv ψ 0 = deriv φ 0) : ψ = φ := by
  obtain ⟨K, hK⟩ := exists_coefficient_bound hc hV ha E
  have lipschitz : ∀ t : ℝ, LipschitzOnWith (max 1 K)
      (fun p : ℂ × ℂ => (p.2, ((V t - E : ℝ) : ℂ) * p.1)) univ := by
    intro t
    refine (LipschitzWith.of_dist_le_mul fun p q => ?_).lipschitzOnWith
    rw [Prod.dist_eq, NNReal.coe_max, NNReal.coe_one]
    have first : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have second : dist p.2 q.2 ≤ dist p q := le_max_right _ _
    refine max_le (second.trans (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))) ?_
    rw [dist_eq_norm, ← mul_sub, norm_mul, norm_real, Real.norm_eq_abs, ← dist_eq_norm]
    exact mul_le_mul ((hK t).trans (le_max_right _ _)) first dist_nonneg
      (le_trans zero_le_one (le_max_left _ _))
  have pair : ∀ χ : ℝ → ℂ, IsHillSolution V E χ → ∀ t,
      HasDerivAt (fun x => (χ x, deriv χ x)) (deriv χ t, ((V t - E : ℝ) : ℂ) * χ t) t :=
    fun χ hχ t => (hχ.hasDerivAt t).prodMk (hχ.equation t)
  have eq := ODE_solution_unique_univ
    (v := fun t (p : ℂ × ℂ) => (p.2, ((V t - E : ℝ) : ℂ) * p.1)) (s := fun _ => univ)
    (f := fun x => (ψ x, deriv ψ x)) (g := fun x => (φ x, deriv φ x)) (t₀ := 0) lipschitz
    (fun t => ⟨pair ψ h t, mem_univ _⟩) (fun t => ⟨pair φ h' t, mem_univ _⟩)
    (Prod.ext h0 h1)
  funext x
  exact congrArg Prod.fst (congrFun eq x)

/-- **Existence**: there is a solution for all initial values. -/
theorem exists_isHillSolution (hc : Continuous V) (E : ℝ) (y z : ℂ) :
    ∃ ψ, IsHillSolution V E ψ ∧ ψ 0 = y ∧ deriv ψ 0 = z := by
  set A : ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := fun x =>
    (ContinuousLinearMap.snd ℝ ℂ ℂ).prod ((V x - E) • ContinuousLinearMap.fst ℝ ℂ ℂ) with hA
  have continuous : Continuous A := by
    have e : A = fun x => (ContinuousLinearMap.inl ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
        + (V x - E) • (ContinuousLinearMap.inr ℝ ℂ ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) := by
      funext x
      refine ContinuousLinearMap.ext fun p => ?_
      simp [hA]
    rw [e]
    fun_prop
  obtain ⟨Y, h0, hY⟩ := exists_hasDerivAt_linear continuous (g := fun _ => 0) continuous_const
    (y, z)
  have first : ∀ x, HasDerivAt (fun x => (Y x).1) (Y x).2 x := by
    intro x
    have h := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x (hY x)
    exact h.congr_deriv (by simp [hA])
  have second : ∀ x, HasDerivAt (fun x => (Y x).2) (((V x - E : ℝ) : ℂ) * (Y x).1) x := by
    intro x
    have h := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x (hY x)
    refine h.congr_deriv ?_
    simp [hA, Complex.real_smul]
  refine ⟨fun x => (Y x).1, isHillSolution_of_hasDerivAt first second, ?_, ?_⟩
  · simp only [h0]
  · rw [(first 0).deriv, h0]

section Monodromy

variable (hc : Continuous V) (E)

/-- The solution with `ψ(0) = 1`, `ψ'(0) = 0`. -/
noncomputable def cosSolution : ℝ → ℂ := (exists_isHillSolution hc E 1 0).choose

/-- The solution with `ψ(0) = 0`, `ψ'(0) = 1`. -/
noncomputable def sinSolution : ℝ → ℂ := (exists_isHillSolution hc E 0 1).choose

theorem isHillSolution_cos : IsHillSolution V E (cosSolution E hc) :=
  (exists_isHillSolution hc E 1 0).choose_spec.1

theorem isHillSolution_sin : IsHillSolution V E (sinSolution E hc) :=
  (exists_isHillSolution hc E 0 1).choose_spec.1

@[simp] theorem cosSolution_zero : cosSolution E hc 0 = 1 :=
  (exists_isHillSolution hc E 1 0).choose_spec.2.1

@[simp] theorem deriv_cosSolution_zero : deriv (cosSolution E hc) 0 = 0 :=
  (exists_isHillSolution hc E 1 0).choose_spec.2.2

@[simp] theorem sinSolution_zero : sinSolution E hc 0 = 0 :=
  (exists_isHillSolution hc E 0 1).choose_spec.2.1

@[simp] theorem deriv_sinSolution_zero : deriv (sinSolution E hc) 0 = 1 :=
  (exists_isHillSolution hc E 0 1).choose_spec.2.2

/-- The **monodromy matrix** of the period `a`. -/
noncomputable def monodromy (a : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![cosSolution E hc a, sinSolution E hc a;
    deriv (cosSolution E hc) a, deriv (sinSolution E hc) a]

/-- The **discriminant** `D(E)`, the trace of the monodromy matrix. -/
noncomputable def discriminant (a : ℝ) : ℝ := (monodromy E hc a).trace.re

variable {E}

/-- Every solution is `ψ(0) c + ψ'(0) s`. -/
theorem IsHillSolution.eq_cos_sin (h : IsHillSolution V E ψ) (hV : Function.Periodic V a)
    (ha : a ≠ 0) :
    ψ = fun x => ψ 0 * cosSolution E hc x + deriv ψ 0 * sinSolution E hc x := by
  refine h.ext hc hV ha
    ((isHillSolution_cos E hc).linearCombination (isHillSolution_sin E hc) _ _) (by simp) ?_
  rw [deriv_linearCombination (isHillSolution_cos E hc) (isHillSolution_sin E hc)]
  simp

/-- The monodromy matrix carries the initial values to the values after one period. -/
theorem monodromy_mulVec (h : IsHillSolution V E ψ) (hV : Function.Periodic V a) (ha : a ≠ 0) :
    monodromy E hc a *ᵥ ![ψ 0, deriv ψ 0] = ![ψ a, deriv ψ a] := by
  have e := h.eq_cos_sin hc hV ha
  have value : ψ a = ψ 0 * cosSolution E hc a + deriv ψ 0 * sinSolution E hc a :=
    congrFun e a
  have slope : deriv ψ a
      = ψ 0 * deriv (cosSolution E hc) a + deriv ψ 0 * deriv (sinSolution E hc) a := by
    conv_lhs => rw [e]
    exact deriv_linearCombination (isHillSolution_cos E hc) (isHillSolution_sin E hc) _ _ _
  ext i
  fin_cases i <;>
    simp only [monodromy, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero,
      cons_val_one, cons_val_fin_one, Fin.zero_eta, Fin.mk_one, value, slope] <;> ring

/-- **The determinant of the monodromy matrix is one** (constancy of the Wronskian). -/
theorem det_monodromy (a : ℝ) : (monodromy E hc a).det = 1 := by
  have hC := isHillSolution_cos E hc
  have hS := isHillSolution_sin E hc
  set W := fun x => cosSolution E hc x * deriv (sinSolution E hc) x
    - sinSolution E hc x * deriv (cosSolution E hc) x with hW
  have zero : ∀ x, HasDerivAt W 0 x := fun x =>
    (((hC.hasDerivAt x).mul (hS.equation x)).sub
      ((hS.hasDerivAt x).mul (hC.equation x))).congr_deriv (by ring)
  have const := is_const_of_deriv_eq_zero (fun x => (zero x).differentiableAt)
    (fun x => (zero x).deriv) a 0
  rw [monodromy, det_fin_two_of]
  have e : W 0 = 1 := by simp [hW]
  exact const.trans e

/-- The trace of the monodromy matrix is real. -/
theorem trace_monodromy (hV : Function.Periodic V a) (ha : a ≠ 0) :
    (monodromy E hc a).trace = discriminant E hc a := by
  have hC := isHillSolution_cos E hc
  have hS := isHillSolution_sin E hc
  have real : ∀ χ : ℝ → ℂ, IsHillSolution V E χ → conj (χ 0) = χ 0 →
      conj (deriv χ 0) = deriv χ 0 → (∀ x, conj (χ x) = χ x) ∧
        ∀ x, conj (deriv χ x) = deriv χ x := by
    intro χ hχ h0 h1
    have d : ∀ x, deriv (fun x => conj (χ x)) x = conj (deriv χ x) := fun x =>
      (hχ.hasDerivAt x).star.deriv
    have eq := hχ.conj.ext hc hV ha hχ h0 ((d 0).trans h1)
    refine ⟨fun x => congrFun eq x, fun x => ?_⟩
    rw [← d x, eq]
  have h1 := (real _ hC (by simp) (by simp)).1 a
  have h2 := (real _ hS (by simp) (by simp)).2 a
  have trace : conj (monodromy E hc a).trace = (monodromy E hc a).trace := by
    rw [monodromy, trace_fin_two_of, map_add, h1, h2]
  exact (conj_eq_iff_re.1 trace).symm

/-- `ψ(x + 2a) = D ψ(x + a) - ψ(x)`. -/
theorem IsHillSolution.recurrence (h : IsHillSolution V E ψ) (hV : Function.Periodic V a)
    (ha : a ≠ 0) (x : ℝ) :
    ψ (x + a + a) = discriminant E hc a * ψ (x + a) - ψ x := by
  set D : ℂ := (discriminant E hc a : ℂ) with hD
  have h1 := h.shift hV
  have h2 := h1.shift hV
  have step : ∀ χ, IsHillSolution V E χ →
      χ (a + a) = D * χ a - χ 0 ∧ deriv χ (a + a) = D * deriv χ a - deriv χ 0 := by
    intro χ hχ
    have one := monodromy_mulVec hc hχ hV ha
    have two := monodromy_mulVec hc (hχ.shift hV) hV ha
    simp only [zero_add, deriv_shift] at two
    have cayley : monodromy E hc a * monodromy E hc a = D • monodromy E hc a - 1 := by
      have det := det_monodromy (E := E) hc a
      have trace := trace_monodromy (E := E) hc hV ha
      rw [← hD] at trace
      rw [det_fin_two] at det
      rw [trace_fin_two] at trace
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
          zero_ne_one, one_ne_zero, sub_zero]
      · linear_combination (monodromy E hc a 0 0) * trace - det
      · linear_combination (monodromy E hc a 0 1) * trace
      · linear_combination (monodromy E hc a 1 0) * trace
      · linear_combination (monodromy E hc a 1 1) * trace - det
    have key : ![χ (a + a), deriv χ (a + a)] = D • ![χ a, deriv χ a] - ![χ 0, deriv χ 0] := by
      rw [← two, ← one, mulVec_mulVec, cayley, sub_mulVec, smul_mulVec, one_mulVec]
    exact ⟨by simpa using congrFun key 0, by simpa using congrFun key 1⟩
  have zero := step ψ h
  have comb : IsHillSolution V E fun x => D * ψ (x + a) - ψ x := by
    have := h1.linearCombination h D (-1)
    simpa only [neg_one_mul, ← sub_eq_add_neg] using this
  have d : deriv (fun x => D * ψ (x + a) - ψ x) 0 = D * deriv ψ a - deriv ψ 0 := by
    have := (((h1.hasDerivAt 0).const_mul D).sub (h.hasDerivAt 0)).deriv
    rw [deriv_shift, zero_add] at this
    exact this
  have d2 : deriv (fun x => ψ (x + a + a)) 0 = deriv ψ (a + a) := by
    rw [deriv_shift (fun y => ψ (y + a)), zero_add, deriv_shift]
  have eq := h2.ext hc hV ha comb (by simpa only [zero_add] using zero.1)
    (d2.trans (zero.2.trans d.symm))
  exact congrFun eq x

/-- A root `λ` of `λ² - Dλ + 1` is the factor of a Bloch wave. -/
theorem exists_solution_of_root (hV : Function.Periodic V a) (ha : a ≠ 0) {l : ℂ}
    (hl : l ^ 2 - discriminant E hc a * l + 1 = 0) :
    ∃ ψ, IsHillSolution V E ψ ∧ ψ ≠ 0 ∧ ∀ x, ψ (x + a) = l * ψ x := by
  have det : (monodromy E hc a - l • 1).det = 0 := by
    have det := det_monodromy (E := E) hc a
    have trace := trace_monodromy (E := E) hc hV ha
    rw [det_fin_two] at det
    rw [trace_fin_two] at trace
    rw [det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero, sub_zero]
    linear_combination det - l * trace + hl
  obtain ⟨v, hv, eig⟩ := exists_mulVec_eq_zero_iff.2 det
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at eig
  obtain ⟨ψ, hψ, h0, h1⟩ := exists_isHillSolution hc E (v 0) (v 1)
  have data : ![ψ 0, deriv ψ 0] = v := by
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have after : ![ψ a, deriv ψ a] = l • v := by
    rw [← monodromy_mulVec hc hψ hV ha, data, eig]
  have value : ψ a = l * ψ 0 := by
    rw [h0]
    exact congrFun after 0
  have slope : deriv ψ a = l * deriv ψ 0 := by
    rw [h1]
    exact congrFun after 1
  refine ⟨ψ, hψ, fun zero => hv ?_, fun x => ?_⟩
  · rw [← data, zero]
    ext i
    fin_cases i <;> simp
  · have scaled : IsHillSolution V E fun x => l * ψ x := by
      have := hψ.linearCombination hψ l 0
      simpa only [zero_mul, add_zero] using this
    have eq := (hψ.shift hV).ext hc hV ha scaled (by simpa only [zero_add] using value)
      (by rw [deriv_shift, zero_add, ((hψ.hasDerivAt 0).const_mul l).deriv, slope])
    exact congrFun eq x

end Monodromy

/-- A continuous function with `ψ(x + a) = λ ψ(x)` and `|λ| = 1` is bounded. -/
theorem exists_bound_of_quasiperiodic (hψ : Continuous ψ) (ha : a ≠ 0) {l : ℂ} (hl : ‖l‖ = 1)
    (h : ∀ x, ψ (x + a) = l * ψ x) : ∃ C, ∀ x, ‖ψ x‖ ≤ C := by
  have periodic : Function.Periodic (fun x => ‖ψ x‖) a := fun x => by
    simp only [h, norm_mul, hl, one_mul]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (periodic.isBounded_of_continuous ha hψ.norm)
  exact ⟨C, fun x => by simpa only [norm_norm] using hC _ ⟨x, rfl⟩⟩

/-- A bounded function with `w(x + a) = λ w(x)` and `|λ| > 1` vanishes. -/
private theorem eq_zero_of_bounded_of_expanding {w : ℝ → ℂ} {l C : ℝ} (hl : 1 < |l|)
    (h : ∀ x, w (x + a) = l * w x) (hC : ∀ x, ‖w x‖ ≤ C) (x : ℝ) : w x = 0 := by
  have iterate : ∀ n : ℕ, w (x + n * a) = (l : ℂ) ^ n * w x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : x + ((n + 1 : ℕ) : ℝ) * a = x + n * a + a := by
        push_cast
        ring
      rw [e, h, ih, pow_succ']
      ring
  by_contra hne
  have pos : 0 < ‖w x‖ := norm_pos_iff.2 hne
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖w x‖) hl
  rw [div_lt_iff₀ pos] at hn
  have := hC (x + n * a)
  rw [iterate, norm_mul, norm_pow, norm_real, Real.norm_eq_abs] at this
  linarith

private theorem exists_expanding_root {D : ℝ} (hD : 2 < |D|) :
    ∃ l : ℝ, 1 < |l| ∧ l ^ 2 - D * l + 1 = 0 := by
  have h4 : 4 < D ^ 2 := by
    rw [← sq_abs]
    nlinarith
  set r := √(D ^ 2 - 4) with hr
  have r2 : r ^ 2 = D ^ 2 - 4 := Real.sq_sqrt (by linarith)
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  rcases lt_abs.1 hD with h | h
  · refine ⟨(D + r) / 2, ?_, by linear_combination (1 / 4 : ℝ) * r2⟩
    rw [abs_of_pos (by linarith)]
    linarith
  · refine ⟨(D - r) / 2, ?_, by linear_combination (1 / 4 : ℝ) * r2⟩
    rw [abs_of_neg (by linarith)]
    linarith

/-- **Gaps**: for `|D(E)| > 2` the only bounded solution is zero. -/
theorem eq_zero_of_bounded_of_two_lt (hc : Continuous V) (hV : Function.Periodic V a)
    (ha : a ≠ 0) (hD : 2 < |discriminant E hc a|) (h : IsHillSolution V E ψ) {C : ℝ}
    (hC : ∀ x, ‖ψ x‖ ≤ C) : ψ = 0 := by
  obtain ⟨l, hl, root⟩ := exists_expanding_root hD
  have l0 : l ≠ 0 := by
    rintro rfl
    norm_num at hl
  set D := discriminant E hc a with hDdef
  have sum : D = l + l⁻¹ := by
    field_simp
    linear_combination -root
  have decay : ∀ x, ψ (x + a) = (l⁻¹ : ℝ) * ψ x := by
    intro x
    set w := fun x => ψ (x + a) - (l⁻¹ : ℝ) * ψ x with hw
    have expanding : ∀ x, w (x + a) = l * w x := by
      intro x
      have l0' : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 l0
      simp only [hw]
      rw [h.recurrence hc hV ha, ← hDdef, sum]
      push_cast
      field_simp
      ring
    have bounded : ∀ x, ‖w x‖ ≤ C + |l⁻¹| * C := by
      intro x
      refine (norm_sub_le _ _).trans (add_le_add (hC _) ?_)
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
    exact sub_eq_zero.1 (eq_zero_of_bounded_of_expanding hl expanding bounded x)
  funext x
  have back : ∀ x, ψ (x + -a) = l * ψ x := by
    intro x
    have h1 := decay (x + -a)
    rw [neg_add_cancel_right] at h1
    rw [h1, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ l0, ofReal_one, one_mul]
  exact eq_zero_of_bounded_of_expanding hl back hC x

/-- **Energy bands and gaps**: there is a bounded solution other than zero exactly if
`|D(E)| ≤ 2`. -/
theorem exists_bounded_solution_iff (hc : Continuous V) (hV : Function.Periodic V a)
    (ha : a ≠ 0) :
    (∃ ψ, IsHillSolution V E ψ ∧ ψ ≠ 0 ∧ ∃ C, ∀ x, ‖ψ x‖ ≤ C)
      ↔ |discriminant E hc a| ≤ 2 := by
  constructor
  · rintro ⟨ψ, h, hne, C, hC⟩
    exact le_of_not_gt fun hD => hne (eq_zero_of_bounded_of_two_lt hc hV ha hD h hC)
  · intro hD
    obtain ⟨low, high⟩ := abs_le.1 hD
    set θ := Real.arccos (discriminant E hc a / 2)
    have cos : Real.cos θ = discriminant E hc a / 2 :=
      Real.cos_arccos (by linarith) (by linarith)
    have root : exp (θ * I) ^ 2 - discriminant E hc a * exp (θ * I) + 1 = 0 := by
      have inv : exp (θ * I) * exp (-θ * I) = 1 := by
        rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
      have sum : exp (θ * I) + exp (-θ * I) = discriminant E hc a := by
        rw [← two_cos, ← ofReal_cos, cos]
        push_cast
        ring
      linear_combination exp (θ * I) * sum - inv
    obtain ⟨ψ, h, hne, quasi⟩ := exists_solution_of_root hc hV ha root
    exact ⟨ψ, h, hne,
      exists_bound_of_quasiperiodic h.continuous ha (norm_exp_ofReal_mul_I θ) quasi⟩

/-- **Bloch waves**: inside a band, `|D(E)| < 2`, there are `θ ∈ (0, π)` with `2 cos θ = D(E)`
and a solution `ψ(x + a) = e^{iθ} ψ(x)` such that `ψ` and its conjugate, which picks up `e^{-iθ}`,
are a basis of all solutions. In particular all solutions are bounded. -/
theorem exists_bloch_basis (hc : Continuous V) (hV : Function.Periodic V a) (ha : a ≠ 0)
    (hD : |discriminant E hc a| < 2) :
    ∃ θ ∈ Ioo 0 π, 2 * Real.cos θ = discriminant E hc a ∧ ∃ ψ, IsHillSolution V E ψ ∧
      (∀ x, ψ (x + a) = exp (θ * I) * ψ x) ∧
      (∀ α β : ℂ, (∀ x, α * ψ x + β * conj (ψ x) = 0) → α = 0 ∧ β = 0) ∧
      (∀ φ, IsHillSolution V E φ → ∃ α β : ℂ, ∀ x, φ x = α * ψ x + β * conj (ψ x)) ∧
      ∀ φ, IsHillSolution V E φ → ∃ C, ∀ x, ‖φ x‖ ≤ C := by
  obtain ⟨low, high⟩ := abs_lt.1 hD
  set θ := Real.arccos (discriminant E hc a / 2) with hθ
  have cos : Real.cos θ = discriminant E hc a / 2 :=
    Real.cos_arccos (by linarith) (by linarith)
  have θ0 : 0 < θ := Real.arccos_pos.2 (by linarith)
  have θπ : θ < π := lt_of_le_of_ne (Real.arccos_le_pi _) fun h => by
    have := Real.arccos_eq_pi.1 h
    linarith
  have root : exp (θ * I) ^ 2 - discriminant E hc a * exp (θ * I) + 1 = 0 := by
    have inv : exp (θ * I) * exp (-θ * I) = 1 := by
      rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    have sum : exp (θ * I) + exp (-θ * I) = discriminant E hc a := by
      rw [← two_cos, ← ofReal_cos, cos]
      push_cast
      ring
    linear_combination exp (θ * I) * sum - inv
  obtain ⟨ψ, h, hne, quasi⟩ := exists_solution_of_root hc hV ha root
  set l := exp (θ * I) with hl
  have distinct : l - conj l ≠ 0 := by
    intro eq
    have him : (l - conj l).im = 2 * Real.sin θ := by
      rw [sub_im, conj_im, hl, exp_ofReal_mul_I_im]
      ring
    rw [eq, zero_im] at him
    have := Real.sin_pos_of_pos_of_lt_pi θ0 θπ
    linarith
  have independent : ∀ α β : ℂ, (∀ x, α * ψ x + β * conj (ψ x) = 0) → α = 0 ∧ β = 0 := by
    intro α β zero
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hne
    have separate : ∀ x, α * (l - conj l) * ψ x = 0 := by
      intro x
      have h1 := zero (x + a)
      rw [quasi, map_mul] at h1
      linear_combination h1 - conj l * zero x
    have hα : α = 0 := by
      have := separate x₀
      simpa only [mul_eq_zero, distinct, show ψ x₀ ≠ 0 from hx₀, or_false] using this
    refine ⟨hα, ?_⟩
    have := zero x₀
    rw [hα, zero_mul, zero_add, mul_eq_zero] at this
    exact this.resolve_right ((map_ne_zero _).2 hx₀)
  have spans : ∀ φ, IsHillSolution V E φ → ∃ α β : ℂ, ∀ x, φ x = α * ψ x + β * conj (ψ x) := by
    intro φ hφ
    set M : Matrix (Fin 2) (Fin 2) ℂ :=
      !![ψ 0, conj (ψ 0); deriv ψ 0, deriv (fun x => conj (ψ x)) 0] with hM
    have det : M.det ≠ 0 := by
      intro zero
      obtain ⟨v, hv, kernel⟩ := exists_mulVec_eq_zero_iff.2 zero
      have comb := h.linearCombination h.conj (v 0) (v 1)
      have first := congrFun kernel 0
      have second := congrFun kernel 1
      simp only [hM, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero,
        cons_val_one, cons_val_fin_one, Pi.zero_apply] at first second
      have trivial : IsHillSolution V E fun _ => (0 : ℂ) :=
        isHillSolution_of_hasDerivAt (ψ' := fun _ => 0) (fun x => hasDerivAt_const x 0)
          fun x => by simpa using hasDerivAt_const x (0 : ℂ)
      have eq := comb.ext hc hV ha trivial (by linear_combination first) (by
        rw [deriv_linearCombination h h.conj, deriv_const]
        linear_combination second)
      obtain ⟨h0, h1⟩ := independent (v 0) (v 1) fun x => congrFun eq x
      exact hv (funext fun i => by fin_cases i <;> assumption)
    set v := M⁻¹ *ᵥ ![φ 0, deriv φ 0] with hv
    have solve : M *ᵥ v = ![φ 0, deriv φ 0] := by
      rw [hv, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 det), one_mulVec]
    have first := congrFun solve 0
    have second := congrFun solve 1
    simp only [hM, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero,
      cons_val_one, cons_val_fin_one] at first second
    have eq := hφ.ext hc hV ha (h.linearCombination h.conj (v 0) (v 1))
      (by linear_combination -first) (by
        rw [deriv_linearCombination h h.conj]
        linear_combination -second)
    exact ⟨v 0, v 1, fun x => congrFun eq x⟩
  refine ⟨θ, ⟨θ0, θπ⟩, by rw [cos]; ring, ψ, h, quasi, independent, spans, fun φ hφ => ?_⟩
  obtain ⟨α, β, e⟩ := spans φ hφ
  obtain ⟨C, hC⟩ := exists_bound_of_quasiperiodic h.continuous ha
    (norm_exp_ofReal_mul_I θ) quasi
  refine ⟨‖α‖ * C + ‖β‖ * C, fun x => ?_⟩
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_conj]
  exact add_le_add (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))

end PhysicsMath.CondensedMatter.Electrons
