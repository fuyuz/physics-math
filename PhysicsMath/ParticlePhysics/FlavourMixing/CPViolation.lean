module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import PhysicsMath.ParticlePhysics.FlavourMixing.Probability

/-!
# CP violation needs three generations

CP symmetry replaces the mixing matrix `U` by `U*`. Phases of the states cannot be observed. Every
unitary `2 × 2` matrix becomes real by a choice of these phases, so with two generations particles
and antiparticles oscillate alike. With three generations the difference is proportional to the
Jarlskog invariant `J = Im (U_αi U_βj U*_αj U*_βi)`, which is the same up to its sign for every
choice of two flavours and two masses, and does not depend on the phases of the states. This is the
argument of Kobayashi and Maskawa. `KMMatrix.lean` gives unitary matrices with `J ≠ 0`.

## Physical assumptions
None beyond the model: a unitary mixing matrix.

## Main results
- `exists_rephase_eq_rotation`: a unitary `2 × 2` matrix is a rotation up to phases
- `probability_antiMixing_two`: no CP violation with two generations
- `probability_sub_antiMixing`: the difference for any number of generations
- `jarlskog_three`, `abs_jarlskog_three`: there is one Jarlskog invariant for three generations
- `probability_sub_antiMixing_three`: the difference `∓4 J ∑ sin (…)`
- `exists_probability_ne`, `rephase_not_real`: `J ≠ 0` means CP violation

## References
- M. Kobayashi, T. Maskawa, *CP-violation in the renormalizable theory of weak interaction*,
  Prog. Theor. Phys. 49, 652 (1973)
- C. Jarlskog, *Commutator of the quark mass matrices in the standard electroweak model and a
  measure of maximal CP nonconservation*, Phys. Rev. Lett. 55, 1039 (1985)
-/

@[expose] public section

open Matrix Complex
open scoped ComplexConjugate

namespace PhysicsMath.ParticlePhysics.FlavourMixing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}

omit [Fintype ι] [DecidableEq ι] in
theorem antiMixing_apply (U : Matrix ι ι ℂ) (α i : ι) : antiMixing U α i = conj (U α i) := rfl

theorem antiMixing_mem_unitaryGroup (hU : U ∈ unitaryGroup ι ℂ) :
    antiMixing U ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff]
  ext α β
  have h := congrArg conj (sum_row_mul_conj hU α β)
  rw [map_sum] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h.trans ?_)
  · rw [star_apply, antiMixing_apply, antiMixing_apply, star_def, map_mul]
  · split <;> simp

omit [Fintype ι] [DecidableEq ι] in
theorem antiMixing_rephase (a b : ι → ℝ) (U : Matrix ι ι ℂ) :
    antiMixing (rephase a b U) = rephase (-a) (-b) (antiMixing U) := by
  ext α i
  simp only [antiMixing_apply, rephase, of_apply, map_mul, ← exp_conj, map_neg, conj_I,
    conj_ofReal, Pi.neg_apply, ofReal_neg, neg_mul, mul_neg]

omit [DecidableEq ι] in
/-- **A mixing matrix that can be made real gives no CP violation.** -/
theorem probability_antiMixing_of_real {a b : ι → ℝ}
    (h : antiMixing (rephase a b U) = rephase a b U) (φ : ι → ℝ) (α β : ι) :
    probability (antiMixing U) φ α β = probability U φ α β := by
  rw [← probability_rephase (-a) (-b), ← antiMixing_rephase, h, probability_rephase]

/-! ### Two generations -/

private theorem conj_exp_mul_I (x : ℝ) : conj (exp (x * I)) = (exp (x * I))⁻¹ := by
  rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, exp_neg]

/-- Every unitary `2 × 2` matrix is a rotation up to the phases of the states. -/
theorem exists_rephase_eq_rotation {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ (a b : Fin 2 → ℝ) (θ : ℝ), rephase a b U = rotation θ := by
  have hU' : star U * U = 1 := mem_unitaryGroup_iff'.1 hU
  have hadj : U.adjugate = U.det • star U := by
    have h := congrArg (star U * ·) (mul_adjugate U)
    simpa only [← Matrix.mul_assoc, hU', Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] using h
  have hdet : ‖U.det‖ = 1 := by
    have h := congrArg det hU'
    rw [det_mul, star_eq_conjTranspose, det_conjTranspose, det_one, star_def,
      ← normSq_eq_conj_mul_self, ofReal_eq_one, normSq_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  rw [adjugate_fin_two] at hadj
  have h11 : U 1 1 = U.det * conj (U 0 0) := by
    simpa using congrFun (congrFun hadj 0) 0
  have h10 : U 1 0 = -(U.det * conj (U 0 1)) := by
    have h := congrFun (congrFun hadj 1) 0
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
      Matrix.smul_apply, star_apply, star_def, smul_eq_mul] at h
    linear_combination -h
  set r := ‖U 0 0‖ with hr
  set s := ‖U 0 1‖ with hs
  have hrs : r ^ 2 + s ^ 2 = 1 := by
    have h := sum_row_mul_conj hU 0 0
    rw [Fin.sum_univ_two, ite_eq_left rfl, mul_conj, mul_conj, ← ofReal_add, ofReal_eq_one,
      normSq_eq_norm_sq, normSq_eq_norm_sq] at h
    exact h
  have hr1 : r ≤ 1 := by
    nlinarith [sq_nonneg s, norm_nonneg (U 0 0)]
  have hcos : Real.cos (Real.arccos r) = r :=
    Real.cos_arccos (le_trans (by norm_num) (norm_nonneg _)) hr1
  have hsin : Real.sin (Real.arccos r) = s := by
    rw [Real.sin_arccos, show 1 - r ^ 2 = s ^ 2 by linear_combination -hrs,
      Real.sqrt_sq (norm_nonneg _)]
  set α := arg (U 0 0) with hα
  set β := arg (U 0 1) with hβ
  set γ := arg U.det with hγ
  have e00 : U 0 0 = r * exp (α * I) := (norm_mul_exp_arg_mul_I _).symm
  have e01 : U 0 1 = s * exp (β * I) := (norm_mul_exp_arg_mul_I _).symm
  have edet : U.det = exp (γ * I) := by
    have h := norm_mul_exp_arg_mul_I U.det
    rw [hdet, ofReal_one, one_mul] at h
    exact h.symm
  rw [e00, edet, map_mul, conj_ofReal, conj_exp_mul_I] at h11
  rw [e01, edet, map_mul, conj_ofReal, conj_exp_mul_I] at h10
  refine ⟨![-α, β - γ], ![0, β - α], Real.arccos r, ?_⟩
  have hphase : ∀ x : ℝ, exp (I * x) = exp (x * I) := fun x => by rw [mul_comm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rephase, rotation, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, Fin.zero_eta, Fin.mk_one, hcos, hsin, hphase, e00, e01, h10, h11,
      ofReal_neg, ofReal_sub, ofReal_zero, neg_mul, sub_mul, zero_mul, exp_neg, exp_sub,
      exp_zero, inv_one, mul_one] <;>
    field_simp

/-- **No CP violation with two generations**: particles and antiparticles oscillate alike. -/
theorem probability_antiMixing_two {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) (φ : Fin 2 → ℝ) (α β : Fin 2) :
    probability (antiMixing U) φ α β = probability U φ α β := by
  obtain ⟨a, b, θ, h⟩ := exists_rephase_eq_rotation hU
  refine probability_antiMixing_of_real (a := a) (b := b) ?_ φ α β
  rw [h]
  ext i j
  rw [antiMixing_apply]
  fin_cases i <;> fin_cases j <;> simp [rotation, -ofReal_cos, -ofReal_sin]

/-- **Two-flavour oscillations** for any unitary mixing matrix:
`P = sin² 2θ sin² (Δ/2)`. -/
theorem exists_probability_two {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ θ : ℝ, ∀ φ : Fin 2 → ℝ,
      probability U φ 0 1 = Real.sin (2 * θ) ^ 2 * Real.sin ((φ 1 - φ 0) / 2) ^ 2 := by
  obtain ⟨a, b, θ, h⟩ := exists_rephase_eq_rotation hU
  exact ⟨θ, fun φ => by rw [← probability_rephase a b, h, probability_rotation]⟩

/-! ### The Jarlskog invariant -/

/-- The quartet `J = Im (U_αi U_βj U*_αj U*_βi)`. -/
noncomputable def jarlskog (U : Matrix ι ι ℂ) (α β i j : ι) : ℝ :=
  (U α i * U β j * conj (U α j) * conj (U β i)).im

omit [Fintype ι] [DecidableEq ι] in
theorem jarlskog_swap_mass (U : Matrix ι ι ℂ) (α β i j : ι) :
    jarlskog U α β j i = -jarlskog U α β i j := by
  rw [jarlskog, jarlskog, ← conj_im]
  simp only [map_mul, conj_conj]
  congr 1
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem jarlskog_swap_flavour (U : Matrix ι ι ℂ) (α β i j : ι) :
    jarlskog U β α i j = -jarlskog U α β i j := by
  rw [jarlskog, jarlskog, ← conj_im]
  simp only [map_mul, conj_conj]
  congr 1
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem jarlskog_self_mass (U : Matrix ι ι ℂ) (α β i : ι) : jarlskog U α β i i = 0 := by
  have h := jarlskog_swap_mass U α β i i
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- The Jarlskog invariant does not depend on the phases of the states. -/
theorem jarlskog_rephase (a b : ι → ℝ) (U : Matrix ι ι ℂ) (α β i j : ι) :
    jarlskog (rephase a b U) α β i j = jarlskog U α β i j := by
  have h : ∀ x : ℝ, conj (exp (I * x)) * exp (I * x) = 1 := fun x => by
    rw [← exp_conj, map_mul, conj_I, conj_ofReal, ← exp_add, neg_mul, neg_add_cancel, exp_zero]
  have h' : ∀ x : ℝ, conj (exp (-(I * x))) * exp (-(I * x)) = 1 := fun x => by
    rw [← exp_conj, map_neg, map_mul, conj_I, conj_ofReal, ← exp_add, neg_mul, neg_neg,
      add_neg_cancel, exp_zero]
  unfold jarlskog
  congr 1
  simp only [rephase, of_apply, map_mul]
  linear_combination
    (U α i * U β j * conj (U α j) * conj (U β i)) *
      ((conj (exp (I * a β)) * exp (I * a β)) * (conj (exp (-(I * b i))) * exp (-(I * b i)))
          * (conj (exp (-(I * b j))) * exp (-(I * b j))) * h (a α)
        + (conj (exp (-(I * b i))) * exp (-(I * b i)))
          * (conj (exp (-(I * b j))) * exp (-(I * b j))) * h (a β)
        + (conj (exp (-(I * b j))) * exp (-(I * b j))) * h' (b i) + h' (b j))

/-- The invariants of one pair of flavours add up to zero over the masses. -/
theorem sum_jarlskog (hU : U ∈ unitaryGroup ι ℂ) (α β i : ι) :
    ∑ j, jarlskog U α β i j = 0 := by
  have h : ∑ j, U α i * U β j * conj (U α j) * conj (U β i)
      = U α i * conj (U β i) * if β = α then 1 else 0 := by
    rw [← sum_row_mul_conj hU β α, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [jarlskog, ← im_sum, h]
  split_ifs with hab
  · rw [hab, mul_one, mul_conj, ofReal_im]
  · rw [mul_zero, zero_im]

/-- **The CP asymmetry** `P(α → β) - P(ᾱ → β̄) = -2 ∑_ij J_ij sin (φ_i - φ_j)`. -/
theorem probability_sub_antiMixing (hU : U ∈ unitaryGroup ι ℂ) (φ : ι → ℝ) (α β : ι) :
    probability U φ α β - probability (antiMixing U) φ α β
      = -2 * ∑ i, ∑ j, jarlskog U α β i j * Real.sin (φ i - φ j) := by
  have hw : ∀ i j, mixingWeight (antiMixing U) α β i j = conj (mixingWeight U α β i j) :=
    fun i j => by simp only [mixingWeight, antiMixing_apply, map_mul]
  have him : ∀ i j, (mixingWeight U α β i j).im = -jarlskog U α β i j := fun i j => by
    rw [← jarlskog_swap_mass, mixingWeight, jarlskog]
    congr 1
    ring
  rw [probability_eq hU, probability_eq (antiMixing_mem_unitaryGroup hU)]
  simp only [hw, conj_re, conj_im, him, neg_neg, neg_mul, Finset.sum_neg_distrib]
  ring

/-! ### Three generations -/

private theorem cyclic_eq {f : Fin 3 → Fin 3 → ℝ} (hanti : ∀ i j, f j i = -f i j)
    (hsum : ∀ i, ∑ j, f i j = 0) (i : Fin 3) : f i (i + 1) = f 0 1 := by
  have hd : ∀ i, f i i = 0 := fun i => by linarith [hanti i i]
  have h0 := hsum 0
  have h1 := hsum 1
  rw [Fin.sum_univ_three] at h0 h1
  have h12 : f 1 2 = f 0 1 := by linarith [hd 1, hanti 0 1]
  have h20 : f 2 0 = f 0 1 := by linarith [hd 0, hanti 0 2]
  fin_cases i
  exacts [rfl, h12, h20]

/-- **One invariant**: for three generations all cyclic choices of flavours and masses give the
same `J`. -/
theorem jarlskog_three {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (α i : Fin 3) : jarlskog U α (α + 1) i (i + 1) = jarlskog U 0 1 0 1 := by
  have hmass : ∀ α β i, jarlskog U α β i (i + 1) = jarlskog U α β 0 1 := fun α β =>
    cyclic_eq (fun i j => jarlskog_swap_mass U α β i j) (sum_jarlskog hU α β)
  rw [hmass]
  refine cyclic_eq (f := fun α β => jarlskog U α β 0 1)
    (fun α β => jarlskog_swap_flavour U α β 0 1) (fun α => ?_) α
  have h : ∀ β, jarlskog U α β 0 1 = jarlskog (Uᵀ) 0 1 α β := fun β => by
    rw [jarlskog, jarlskog]
    congr 1
    simp only [transpose_apply]
    ring
  simp only [h]
  refine sum_jarlskog ?_ 0 1 α
  rw [mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (sum_col_conj_mul hU j i |>.trans ?_)
  · rw [star_apply, transpose_apply, transpose_apply, star_def, mul_comm]
  · simp only [eq_comm]

/-- The invariant is independent of the choice of two flavours and two masses up to its sign. -/
theorem abs_jarlskog_three {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    {α β i j : Fin 3} (hαβ : α ≠ β) (hij : i ≠ j) :
    |jarlskog U α β i j| = |jarlskog U 0 1 0 1| := by
  have cyc : ∀ x y : Fin 3, x ≠ y → y = x + 1 ∨ x = y + 1 := by decide
  rcases cyc α β hαβ with rfl | rfl <;> rcases cyc i j hij with rfl | rfl
  · rw [jarlskog_three hU]
  · rw [jarlskog_swap_mass, abs_neg, jarlskog_three hU]
  · rw [jarlskog_swap_flavour, abs_neg, jarlskog_three hU]
  · rw [jarlskog_swap_flavour, abs_neg, jarlskog_swap_mass, abs_neg, jarlskog_three hU]

/-- **CP violation with three generations**:
`P(α → α+1) - P(ᾱ → ᾱ+1) = -4 J (sin Δ₁₂ + sin Δ₂₃ + sin Δ₃₁)`. -/
theorem probability_sub_antiMixing_three {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U ∈ unitaryGroup (Fin 3) ℂ) (φ : Fin 3 → ℝ) (α : Fin 3) :
    probability U φ α (α + 1) - probability (antiMixing U) φ α (α + 1)
      = -4 * jarlskog U 0 1 0 1
        * (Real.sin (φ 0 - φ 1) + Real.sin (φ 1 - φ 2) + Real.sin (φ 2 - φ 0)) := by
  have h01 : jarlskog U α (α + 1) 0 1 = jarlskog U 0 1 0 1 := jarlskog_three hU α 0
  have h12 : jarlskog U α (α + 1) 1 2 = jarlskog U 0 1 0 1 := jarlskog_three hU α 1
  have h20 : jarlskog U α (α + 1) 2 0 = jarlskog U 0 1 0 1 := jarlskog_three hU α 2
  have hs : ∀ x y : Fin 3, Real.sin (φ y - φ x) = -Real.sin (φ x - φ y) := fun x y => by
    rw [← Real.sin_neg, neg_sub]
  rw [probability_sub_antiMixing hU]
  simp only [Fin.sum_univ_three, jarlskog_self_mass, zero_mul, add_zero, zero_add]
  rw [jarlskog_swap_mass U α (α + 1) 0 1, jarlskog_swap_mass U α (α + 1) 1 2,
    jarlskog_swap_mass U α (α + 1) 2 0, h01, h12, h20, hs 0 1, hs 1 2, hs 2 0]
  ring

/-- If `J ≠ 0`, particles and antiparticles oscillate differently for suitable phases. -/
theorem exists_probability_ne {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ)
    (hJ : jarlskog U 0 1 0 1 ≠ 0) :
    ∃ φ : Fin 3 → ℝ, probability U φ 0 1 ≠ probability (antiMixing U) φ 0 1 := by
  refine ⟨![0, Real.pi / 2, Real.pi], fun h => hJ ?_⟩
  have h3 := probability_sub_antiMixing_three hU ![0, Real.pi / 2, Real.pi] 0
  have e1 : (0 : ℝ) - Real.pi / 2 = -(Real.pi / 2) := by ring
  have e2 : Real.pi / 2 - Real.pi = -(Real.pi / 2) := by ring
  rw [zero_add, h, sub_self] at h3
  simp only [cons_val_zero, cons_val_one, cons_val, e1, e2, sub_zero, Real.sin_neg,
    Real.sin_pi_div_two, Real.sin_pi] at h3
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- If `J ≠ 0`, no choice of the phases of the states makes the mixing matrix real. -/
theorem rephase_not_real {U : Matrix ι ι ℂ} {α β i j : ι} (hJ : jarlskog U α β i j ≠ 0)
    (a b : ι → ℝ) : antiMixing (rephase a b U) ≠ rephase a b U := by
  intro h
  refine hJ ?_
  have hreal : ∀ k l, (rephase a b U k l).im = 0 := fun k l =>
    conj_eq_iff_im.1 (congrFun (congrFun h k) l)
  have hc : ∀ k l, conj (rephase a b U k l) = rephase a b U k l := fun k l =>
    congrFun (congrFun h k) l
  rw [← jarlskog_rephase a b U, jarlskog, hc, hc]
  simp only [mul_im, hreal, mul_zero, zero_mul, add_zero]

end PhysicsMath.ParticlePhysics.FlavourMixing
