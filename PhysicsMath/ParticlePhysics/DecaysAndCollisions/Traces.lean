module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.LinearCombination
public import PhysicsMath.ParticlePhysics.DiracEquation.Gamma5

/-!
# Traces of gamma matrices

The traces that turn a sum over the spins into a polynomial of the four-momenta, and the two
contractions of the resulting tensors that occur in processes with two currents. Pure algebra for
any matrices with the Clifford relations of dimension four; nothing is assumed about nature.

## Conventions
The signature is `(+, -, -, -)`, `γ⁵ = i γ⁰γ¹γ²γ³`, `slash γ p = γ^μ p_μ` for a four-vector with
contravariant components `p^μ`. `fourDet a b c d` is the determinant of the matrix whose rows are
the contravariant components of `a, b, c, d`; in terms of the Levi-Civita symbol with
`ε_{0123} = 1` it is `ε_{μνρσ} a^μ b^ν c^ρ d^σ`. With these conventions
`tr (γ⁵ a̸ b̸ c̸ d̸) = 4i det(a, b, c, d)`, that is, `tr (γ⁵ γ⁰γ¹γ²γ³) = -4i`.

## Main results
- `trace_prod_slash_of_odd`: the trace of an odd number of slashes vanishes
- `trace_slash_mul_slash`, `trace_four_slash`, `trace_gamma5_two_slash`,
  `trace_gamma5_four_slash`
- `trace_chiral_current`: the trace of two `V - A` currents
- `trace_vector_current`: the trace of two vector currents
- `contract_chiral`, `contract_vector`: the contractions of two such traces

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §3.4, §5.1
- J. D. Bjorken, S. D. Drell, *Relativistic Quantum Mechanics*, Ch. 7
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation

variable {m : Type*} [Fintype m] [DecidableEq m] {γ : Fin 4 → Matrix m m ℂ}

omit [Fintype m] [DecidableEq m] in
theorem slash_add (p q : FourVector) : slash γ (p + q) = slash γ p + slash γ q := by
  simp only [slash, ← Finset.sum_add_distrib, ← add_smul, ← ofReal_add, Pi.add_apply, mul_add]

omit [Fintype m] [DecidableEq m] in
theorem slash_smul (c : ℝ) (p : FourVector) : slash γ (c • p) = (c : ℂ) • slash γ p := by
  simp only [slash, Finset.smul_sum, smul_smul, ← ofReal_mul, Pi.smul_apply, smul_eq_mul,
    mul_left_comm]

/-- `slash γ` as a linear map of the four-vector. -/
def slashLinear (γ : Fin 4 → Matrix m m ℂ) : FourVector →ₗ[ℝ] Matrix m m ℂ where
  toFun := slash γ
  map_add' := slash_add
  map_smul' c p := by rw [slash_smul, RingHom.id_apply, Complex.coe_smul]

omit [Fintype m] [DecidableEq m] in
/-- `γ^μ = η^μμ slash γ e_μ`, where `e_μ` is the unit vector. -/
theorem gamma_eq_smul_slash (μ : Fin 4) :
    γ μ = (metricSign μ : ℂ) • slash γ (Pi.single μ 1) := by
  rw [slash, Finset.sum_eq_single μ (fun ν _ hν => by
    rw [Pi.single_eq_of_ne hν, mul_zero, ofReal_zero, zero_smul]) (by simp), Pi.single_eq_same,
    mul_one, smul_smul, ← ofReal_mul]
  have h : metricSign μ * metricSign μ = 1 := by fin_cases μ <;> simp [metricSign]
  rw [h, ofReal_one, one_smul]

/-- `a̸ γ⁵ = -γ⁵ a̸`. -/
theorem slash_mul_gamma5 (h : IsClifford γ) (a : FourVector) :
    slash γ a * gamma5 γ = -(gamma5 γ * slash γ a) := by
  rw [slash, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun μ _ => by
    rw [Matrix.smul_mul, Matrix.mul_smul, h.gamma_mul_gamma5, smul_neg]

private theorem prod_mul_gamma5 (h : IsClifford γ) (l : List FourVector) :
    (l.map (slash γ)).prod * gamma5 γ
      = (-1 : ℂ) ^ l.length • (gamma5 γ * (l.map (slash γ)).prod) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc,
      slash_mul_gamma5 h, List.length_cons, pow_succ, Matrix.neg_mul, Matrix.mul_assoc,
      mul_neg_one, neg_smul, smul_neg]

/-- **The trace of a product of an odd number of slashes vanishes**, also with `γ⁵`. -/
theorem trace_prod_slash_of_odd (h : IsClifford γ) {l : List FourVector} (hl : Odd l.length) :
    (l.map (slash γ)).prod.trace = 0 ∧ (gamma5 γ * (l.map (slash γ)).prod).trace = 0 := by
  have key : ∀ X : Matrix m m ℂ, X * gamma5 γ = -(gamma5 γ * X) → X.trace = 0 := by
    intro X hX
    refine PhysicsMath.Mathematics.trace_eq_zero_of_anticomm (U := gamma5 γ) (c := 1) one_ne_zero
      (by rw [one_smul, h.gamma5_mul_self]) ?_
    rw [hX, neg_neg]
  have h1 := prod_mul_gamma5 h l
  rw [hl.neg_one_pow, neg_one_smul] at h1
  refine ⟨key _ h1, key _ ?_⟩
  rw [Matrix.mul_assoc, h1, Matrix.mul_neg]

/-- `tr (a̸ b̸ c̸) = 0`. -/
theorem trace_three_slash (h : IsClifford γ) (a b c : FourVector) :
    (slash γ a * slash γ b * slash γ c).trace = 0 := by
  have := (trace_prod_slash_of_odd h (l := [a, b, c]) (by simp [Nat.odd_iff])).1
  simpa [Matrix.mul_assoc] using this

/-- `tr (γ⁵ a̸ b̸ c̸) = 0`. -/
theorem trace_gamma5_three_slash (h : IsClifford γ) (a b c : FourVector) :
    (gamma5 γ * (slash γ a * slash γ b * slash γ c)).trace = 0 := by
  have := (trace_prod_slash_of_odd h (l := [a, b, c]) (by simp [Nat.odd_iff])).2
  simpa [Matrix.mul_assoc] using this

/-- **`tr (a̸ b̸) = 4 a · b`.** -/
theorem trace_slash_mul_slash (h : IsClifford γ) (hcard : Fintype.card m = 4) (a b : FourVector) :
    (slash γ a * slash γ b).trace = ((4 * minkowski a b : ℝ) : ℂ) := by
  have h1 := congrArg Matrix.trace (h.slash_mul_slash_add a b)
  rw [trace_add, trace_mul_comm (slash γ b), trace_smul, trace_one, hcard, smul_eq_mul] at h1
  push_cast at h1 ⊢
  linear_combination h1 / 2

/-- `b̸ a̸ = 2 (a · b) - a̸ b̸`. -/
private theorem slash_swap (h : IsClifford γ) (a b : FourVector) :
    slash γ b * slash γ a
      = ((2 * minkowski a b : ℝ) : ℂ) • 1 - slash γ a * slash γ b :=
  eq_sub_of_add_eq' (h.slash_mul_slash_add a b)

/-- **`tr (a̸ b̸ c̸ d̸) = 4 [(a·b)(c·d) - (a·c)(b·d) + (a·d)(b·c)]`.** -/
theorem trace_four_slash (h : IsClifford γ) (hcard : Fintype.card m = 4)
    (a b c d : FourVector) :
    (slash γ a * slash γ b * slash γ c * slash γ d).trace
      = ((4 * (minkowski a b * minkowski c d - minkowski a c * minkowski b d
          + minkowski a d * minkowski b c) : ℝ) : ℂ) := by
  have h1 : slash γ a * slash γ b * slash γ c * slash γ d
      = ((2 * minkowski a b : ℝ) : ℂ) • (slash γ c * slash γ d)
        - ((2 * minkowski a c : ℝ) : ℂ) • (slash γ b * slash γ d)
        + ((2 * minkowski a d : ℝ) : ℂ) • (slash γ b * slash γ c)
        - slash γ b * slash γ c * slash γ d * slash γ a := by
    have s1 : slash γ a * slash γ b
        = ((2 * minkowski a b : ℝ) : ℂ) • 1 - slash γ b * slash γ a :=
      eq_sub_of_add_eq (h.slash_mul_slash_add a b)
    have s2 : slash γ a * slash γ c
        = ((2 * minkowski a c : ℝ) : ℂ) • 1 - slash γ c * slash γ a :=
      eq_sub_of_add_eq (h.slash_mul_slash_add a c)
    have s3 : slash γ a * slash γ d
        = ((2 * minkowski a d : ℝ) : ℂ) • 1 - slash γ d * slash γ a :=
      eq_sub_of_add_eq (h.slash_mul_slash_add a d)
    rw [s1]
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc (slash γ b) (slash γ a) (slash γ c), s2]
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul]
    rw [← Matrix.mul_assoc (slash γ b), Matrix.mul_assoc (slash γ b * slash γ c), s3]
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc]
    abel
  have h2 := congrArg Matrix.trace h1
  have hc : (slash γ b * slash γ c * slash γ d * slash γ a).trace
      = (slash γ a * slash γ b * slash γ c * slash γ d).trace := by
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [trace_sub, trace_add, trace_sub, trace_smul, trace_smul, trace_smul, hc,
    trace_slash_mul_slash h hcard, trace_slash_mul_slash h hcard,
    trace_slash_mul_slash h hcard] at h2
  simp only [smul_eq_mul] at h2
  push_cast at h2 ⊢
  linear_combination h2 / 2

/-- **`tr (γ⁵ a̸ b̸) = 0`.** -/
theorem trace_gamma5_two_slash (h : IsClifford γ) (a b : FourVector) :
    (gamma5 γ * (slash γ a * slash γ b)).trace = 0 := by
  have key : ∀ μ ν : Fin 4, (gamma5 γ * (γ μ * γ ν)).trace = 0 := by
    intro μ ν
    obtain ⟨ρ, hμ, hν⟩ : ∃ ρ : Fin 4, ρ ≠ μ ∧ ρ ≠ ν := by
      revert μ ν; decide
    refine PhysicsMath.Mathematics.trace_eq_zero_of_anticomm (U := γ ρ) (c := metricSign ρ) ?_
      (h.mul_self ρ) ?_
    · fin_cases ρ <;> simp [metricSign]
    rw [← Matrix.mul_assoc, h.gamma_mul_gamma5, Matrix.neg_mul, neg_inj, Matrix.mul_assoc,
      Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, h.mul_eq_neg hμ, Matrix.neg_mul, Matrix.mul_assoc,
      h.mul_eq_neg hν, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  rw [slash, slash, Finset.sum_mul_sum, Matrix.mul_sum, trace_sum]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [Matrix.mul_sum, trace_sum]
  refine Finset.sum_eq_zero fun ν _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul,
    key, smul_zero, smul_zero]

/-- The determinant of four four-vectors, `ε_{μνρσ} a^μ b^ν c^ρ d^σ` with `ε_{0123} = 1`. -/
def fourDet (a b c d : FourVector) : ℝ := (Matrix.of ![a, b, c, d]).det

/-- `(a, b, c, d) ↦ tr (γ⁵ a̸ b̸ c̸ d̸)` as a multilinear map. -/
private noncomputable def gamma5Form (γ : Fin 4 → Matrix m m ℂ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => FourVector) ℂ :=
  ((traceLinearMap m ℝ ℂ).comp (LinearMap.mulLeft ℝ (gamma5 γ))).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℝ 4 (Matrix m m ℂ)).compLinearMap fun _ => slashLinear γ)

private theorem gamma5Form_apply (v : Fin 4 → FourVector) :
    gamma5Form γ v = (gamma5 γ * (slash γ (v 0) * slash γ (v 1) * slash γ (v 2)
      * slash γ (v 3))).trace := by
  simp [gamma5Form, slashLinear, Matrix.mul_assoc]

/-- The form vanishes if two of the vectors agree. -/
private theorem gamma5Form_eq_zero (h : IsClifford γ) (v : Fin 4 → FourVector) (i j : Fin 4)
    (hv : v i = v j) (hij : i ≠ j) : gamma5Form γ v = 0 := by
  have two := trace_gamma5_two_slash h
  have sq : ∀ a : FourVector, slash γ a * slash γ a = (minkowski a a : ℂ) • 1 :=
    h.slash_mul_self
  have sq' : ∀ (a : FourVector) (X : Matrix m m ℂ),
      slash γ a * (slash γ a * X) = (minkowski a a : ℂ) • X := by
    intro a X
    rw [← Matrix.mul_assoc, sq, Matrix.smul_mul, Matrix.one_mul]
  have sw : ∀ (a b : FourVector) (X : Matrix m m ℂ),
      slash γ a * (slash γ b * X)
        = ((2 * minkowski a b : ℝ) : ℂ) • X - slash γ b * (slash γ a * X) := by
    intro a b X
    rw [← Matrix.mul_assoc, slash_swap h b a, minkowski_comm, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_assoc]
  have H : ∀ a b c : FourVector,
      (gamma5 γ * (slash γ a * slash γ a * slash γ b * slash γ c)).trace = 0 ∧
      (gamma5 γ * (slash γ a * slash γ b * slash γ b * slash γ c)).trace = 0 ∧
      (gamma5 γ * (slash γ a * slash γ b * slash γ c * slash γ c)).trace = 0 ∧
      (gamma5 γ * (slash γ a * slash γ b * slash γ a * slash γ c)).trace = 0 ∧
      (gamma5 γ * (slash γ a * slash γ b * slash γ c * slash γ b)).trace = 0 := by
    intro a b c
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [sq, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, two,
        smul_zero]
    · rw [Matrix.mul_assoc (slash γ a), sq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, trace_smul, two, smul_zero]
    · rw [Matrix.mul_assoc (slash γ a * slash γ b), sq, Matrix.mul_smul, Matrix.mul_one,
        Matrix.mul_smul, trace_smul, two, smul_zero]
    · simp only [Matrix.mul_assoc]
      rw [sw b a, Matrix.mul_sub, Matrix.mul_smul, sq']
      simp only [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, two, smul_zero,
        sub_zero]
    · rw [Matrix.mul_assoc (slash γ a * slash γ b), slash_swap h b c, Matrix.mul_sub,
        Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc (slash γ a * slash γ b),
        Matrix.mul_assoc (slash γ a) (slash γ b) (slash γ b), sq, Matrix.mul_smul,
        Matrix.mul_one, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        trace_sub, trace_smul, trace_smul, two, two, smul_zero, smul_zero, sub_zero]
  have H6 : ∀ a b c : FourVector,
      (gamma5 γ * (slash γ a * slash γ b * slash γ c * slash γ a)).trace = 0 := by
    intro a b c
    have h1 : slash γ a * gamma5 γ = -(gamma5 γ * slash γ a) := slash_mul_gamma5 h a
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.neg_mul, trace_neg,
      neg_eq_zero]
    simp only [Matrix.mul_assoc]
    rw [sq', Matrix.mul_smul, trace_smul, two, smul_zero]
  have key : ∀ i j : Fin 4, i < j → v i = v j → gamma5Form γ v = 0 := by
    intro i j hij hv
    rw [gamma5Form_apply]
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hv
    · rw [hv]
      exact (H (v 1) (v 2) (v 3)).1
    · rw [hv]
      exact (H (v 2) (v 1) (v 3)).2.2.2.1
    · rw [hv]
      exact H6 (v 3) (v 1) (v 2)
    · rw [hv]
      exact (H (v 0) (v 2) (v 3)).2.1
    · rw [hv]
      exact (H (v 0) (v 3) (v 2)).2.2.2.2
    · rw [hv]
      exact (H (v 0) (v 1) (v 3)).2.2.1
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt hv
  · exact key j i hlt hv.symm

/-- **`tr (γ⁵ a̸ b̸ c̸ d̸) = 4i det(a, b, c, d)`.** -/
theorem trace_gamma5_four_slash (h : IsClifford γ) (hcard : Fintype.card m = 4)
    (a b c d : FourVector) :
    (gamma5 γ * (slash γ a * slash γ b * slash γ c * slash γ d)).trace
      = 4 * I * (fourDet a b c d : ℂ) := by
  set f : AlternatingMap ℝ FourVector ℂ (Fin 4) :=
    { gamma5Form γ with map_eq_zero_of_eq' := gamma5Form_eq_zero h } with hf
  set e := Pi.basisFun ℝ (Fin 4) with he
  have hdet : ∀ v : Fin 4 → FourVector, e.det v = fourDet (v 0) (v 1) (v 2) (v 3) := by
    intro v
    have hv : ![v 0, v 1, v 2, v 3] = v := by
      funext i
      fin_cases i <;> rfl
    rw [fourDet, hv, he, Pi.basisFun_det]
    rfl
  have hbase : f e = 4 * I := by
    have hs : ∀ μ : Fin 4, slash γ (e μ) = (metricSign μ : ℂ) • γ μ := by
      intro μ
      have h1 : metricSign μ * metricSign μ = 1 := by fin_cases μ <;> simp [metricSign]
      rw [gamma_eq_smul_slash (γ := γ) μ, smul_smul, ← ofReal_mul, h1, ofReal_one, one_smul,
        he, Pi.basisFun_apply]
    have h0 : f e = gamma5Form γ e := rfl
    have m0 : (metricSign 0 : ℂ) = 1 := by simp [metricSign]
    have m1 : (metricSign 1 : ℂ) = -1 := by simp [metricSign]
    have m2 : (metricSign 2 : ℂ) = -1 := by simp [metricSign]
    have m3 : (metricSign 3 : ℂ) = -1 := by simp [metricSign]
    have h5 : γ 0 * γ 1 * γ 2 * γ 3 = (-I) • gamma5 γ := by
      rw [gamma5, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
    rw [h0, gamma5Form_apply, hs, hs, hs, hs, m0, m1, m2, m3]
    simp only [one_smul, neg_smul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, trace_neg]
    rw [h5, Matrix.mul_smul, h.gamma5_mul_self, trace_smul, trace_one, hcard, smul_eq_mul]
    push_cast
    ring
  set g : AlternatingMap ℝ FourVector ℂ (Fin 4) :=
    (LinearMap.toSpanSingleton ℝ ℂ (4 * I)).compAlternatingMap e.det with hg
  have hfg : f = g := by
    refine Module.Basis.ext_alternating e fun v hv => ?_
    set σ : Equiv.Perm (Fin 4) := Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv) with hσ
    have hcomp : (fun i => e (v i)) = (fun i => e i) ∘ σ := rfl
    rw [hcomp, f.map_perm, g.map_perm]
    congr 1
    rw [hbase, hg, LinearMap.compAlternatingMap_apply, Module.Basis.det_self,
      LinearMap.toSpanSingleton_apply, one_smul]
  have h2 : f ![a, b, c, d] = gamma5Form γ ![a, b, c, d] := rfl
  rw [hfg, hg, LinearMap.compAlternatingMap_apply, LinearMap.toSpanSingleton_apply, hdet,
    gamma5Form_apply] at h2
  simpa [Complex.real_smul, mul_comm] using h2.symm

/-- **Two `V - A` currents**: `tr (a̸(1-γ⁵) (p̸ + M) b̸(1-γ⁵) (k̸ + M'))`. The masses drop out. -/
theorem trace_chiral_current (h : IsClifford γ) (hcard : Fintype.card m = 4)
    (a b p k : FourVector) (M M' : ℂ) :
    (slash γ a * (1 - gamma5 γ) * (slash γ p + M • 1) * (slash γ b * (1 - gamma5 γ))
        * (slash γ k + M' • 1)).trace
      = ((8 * (minkowski a p * minkowski b k - minkowski a b * minkowski p k
          + minkowski a k * minkowski p b) : ℝ) : ℂ) + 8 * I * (fourDet a p b k : ℂ) := by
  set G := gamma5 γ with hG
  have hGG : G * G = 1 := h.gamma5_mul_self
  have hPS : ∀ x, (1 - G) * slash γ x = slash γ x * (1 + G) := by
    intro x
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, slash_mul_gamma5 h,
      sub_eq_add_neg]
  have hQS : ∀ x, (1 + G) * slash γ x = slash γ x * (1 - G) := by
    intro x
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, slash_mul_gamma5 h,
      sub_neg_eq_add]
  have hPS' : ∀ x (X : Matrix m m ℂ), (1 - G) * (slash γ x * X) = slash γ x * ((1 + G) * X) := by
    intro x X
    rw [← Matrix.mul_assoc, hPS, Matrix.mul_assoc]
  have hQS' : ∀ x (X : Matrix m m ℂ), (1 + G) * (slash γ x * X) = slash γ x * ((1 - G) * X) := by
    intro x X
    rw [← Matrix.mul_assoc, hQS, Matrix.mul_assoc]
  have hQP : (1 + G) * (1 - G) = 0 := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hGG]
    simp only [Matrix.one_mul, Matrix.mul_one]
    abel
  have hPP : (1 - G) * (1 - G) = (2 : ℂ) • (1 - G) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hGG, two_smul]
    simp only [Matrix.one_mul, Matrix.mul_one]
    abel
  have key : slash γ a * (1 - G) * (slash γ p + M • 1) * (slash γ b * (1 - G))
      * (slash γ k + M' • 1)
      = (2 : ℂ) • (slash γ a * slash γ p * slash γ b * slash γ k * (1 + G))
        + (2 * M') • (slash γ a * slash γ p * slash γ b * (1 - G)) := by
    have hm : slash γ a * (1 - G) * (M • 1) * (slash γ b * (1 - G)) = 0 := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_assoc, hPS',
        hQP, Matrix.mul_zero, Matrix.mul_zero, smul_zero]
    have hp : slash γ a * (1 - G) * slash γ p * (slash γ b * (1 - G))
        = (2 : ℂ) • (slash γ a * slash γ p * slash γ b * (1 - G)) := by
      simp only [Matrix.mul_assoc]
      rw [hPS', hQS', hPP]
      simp only [Matrix.mul_smul]
    rw [Matrix.mul_add (slash γ a * (1 - G)), Matrix.add_mul, hm, add_zero, hp, Matrix.mul_add,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    congr 2
    rw [Matrix.mul_assoc _ (1 - G), hPS, ← Matrix.mul_assoc]
  have t1 : (slash γ a * slash γ p * slash γ b * slash γ k * G).trace
      = 4 * I * (fourDet a p b k : ℂ) := by
    rw [trace_mul_comm, hG, trace_gamma5_four_slash h hcard]
  have t2 : (slash γ a * slash γ p * slash γ b * G).trace = 0 := by
    rw [trace_mul_comm, hG, trace_gamma5_three_slash h]
  rw [key, trace_add, trace_smul, trace_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_one, trace_add, trace_sub, t1, t2, trace_three_slash h,
    trace_four_slash h hcard, sub_self, smul_zero, add_zero, smul_eq_mul]
  push_cast
  ring

/-- **Two vector currents**: `tr (x̸ (p̸ + M) y̸ (k̸ + M'))`. -/
theorem trace_vector_current (h : IsClifford γ) (hcard : Fintype.card m = 4)
    (x y p k : FourVector) (M M' : ℂ) :
    (slash γ x * (slash γ p + M • 1) * slash γ y * (slash γ k + M' • 1)).trace
      = ((4 * (minkowski x p * minkowski y k - minkowski x y * minkowski p k
          + minkowski x k * minkowski p y) : ℝ) : ℂ)
        + M * M' * ((4 * minkowski x y : ℝ) : ℂ) := by
  have hexp : slash γ x * (slash γ p + M • 1) * slash γ y * (slash γ k + M' • 1)
      = slash γ x * slash γ p * slash γ y * slash γ k
        + M • (slash γ x * slash γ y * slash γ k)
        + M' • (slash γ x * slash γ p * slash γ y)
        + (M * M') • (slash γ x * slash γ y) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      smul_add, smul_smul]
    rw [mul_comm M' M]
    abel
  rw [hexp, trace_add, trace_add, trace_add, trace_smul, trace_smul, trace_smul,
    trace_three_slash h, trace_three_slash h, trace_four_slash h hcard,
    trace_slash_mul_slash h hcard, smul_zero, smul_zero, add_zero, add_zero, smul_eq_mul]

/-! ### Contractions of two current tensors -/

/-- The unit vector `e_α`, so that `γ^α = η^αα slash γ e_α`. -/
def unitFour (α : Fin 4) : FourVector := Pi.single α 1

/-- **Contraction of two `V - A` tensors**: with `T(α, β)` the right side of
`trace_chiral_current`, `∑ η_αα η_ββ T_{p k}(α, β) T_{k' q}(α, β) = 256 (p·k') (k·q)`. -/
theorem contract_chiral (p k q k' : FourVector) :
    ∑ α, ∑ β, ((metricSign α * metricSign β : ℝ) : ℂ)
      * (((8 * (minkowski (unitFour α) p * minkowski (unitFour β) k
            - minkowski (unitFour α) (unitFour β) * minkowski p k
            + minkowski (unitFour α) k * minkowski p (unitFour β)) : ℝ) : ℂ)
          + 8 * I * (fourDet (unitFour α) p (unitFour β) k : ℂ))
      * (((8 * (minkowski (unitFour α) k' * minkowski (unitFour β) q
            - minkowski (unitFour α) (unitFour β) * minkowski k' q
            + minkowski (unitFour α) q * minkowski k' (unitFour β)) : ℝ) : ℂ)
          + 8 * I * (fourDet (unitFour α) k' (unitFour β) q : ℂ))
      = ((256 * (minkowski p k' * minkowski k q) : ℝ) : ℂ) := by
  have hI : I ^ 2 = -1 := I_sq
  simp [unitFour, minkowski_apply, fourDet, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Fin.succAbove, metricSign, Pi.single_apply]
  ring_nf
  rw [hI]
  ring

/-- **Contraction of two vector tensors**, the first one for massless particles. -/
theorem contract_vector (a b c d : FourVector) (M : ℝ) :
    ∑ α, ∑ β, ((metricSign α * metricSign β : ℝ) : ℂ)
      * (((4 * (minkowski (unitFour α) a * minkowski (unitFour β) b
            - minkowski (unitFour α) (unitFour β) * minkowski a b
            + minkowski (unitFour α) b * minkowski a (unitFour β)) : ℝ) : ℂ))
      * (((4 * (minkowski (unitFour α) d * minkowski (unitFour β) c
            - minkowski (unitFour α) (unitFour β) * minkowski d c
            + minkowski (unitFour α) c * minkowski d (unitFour β)) : ℝ) : ℂ)
          + -(M : ℂ) * M * ((4 * minkowski (unitFour α) (unitFour β) : ℝ) : ℂ))
      = ((32 * (minkowski a c * minkowski b d + minkowski a d * minkowski b c
          + M ^ 2 * minkowski a b) : ℝ) : ℂ) := by
  simp [Fin.sum_univ_four, unitFour, minkowski_apply, metricSign, Pi.single_apply]
  ring

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
