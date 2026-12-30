module

public import PhysicsMath.Relativity.BlackHoles.Rotating.Connection
public import PhysicsMath.Relativity.General.EinsteinEquation

/-!
# Kerr's metric solves Einstein's equation in the vacuum

**`Ric = 0`** for Kerr's metric of `Metric.lean`, for all `M` and `a`, on the whole chart, so also
on and inside the horizons.

The computation: only `∂_r` and `∂_u` do not vanish, and `det g = -Σ²` gives the contraction
`Γ^a_{ab} = ∂_b Σ / Σ`. So

`R_bd = ∂_r Γ^r_{db} + ∂_u Γ^u_{db} - ∂_d t_b + t_e Γ^e_{db} - Γ^a_{de} Γ^e_{ab}`,

with `t_b = ∂_b Σ / Σ`, which is checked component by component with rational functions.

## Physical assumptions
- Einstein's equation in the vacuum, `SatisfiesEinsteinEquation`, is what is verified. The metric
  is a solution of it and is not assumed.

## Main results
- `ricci_kerrMetric`
- `satisfiesEinsteinEquation_kerrMetric`

## Not covered
The uniqueness of this solution (Carter, Robinson), and its derivation.

## References
- R. P. Kerr, *Gravitational Field of a Spinning Mass as an Example of Algebraically Special
  Metrics*, Phys. Rev. Lett. 11, 237 (1963), doi 10.1103/PhysRevLett.11.237
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.BlackHoles

variable {M a r u : ℝ} {y : Fin 4 → ℝ}

/-- The derivatives `∂_r Γ^r_{cb}`, as the entry `(c, b)`. -/
private noncomputable def radialPart (M a r u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![
    -2 * M * (r^5 - 3 * M * r^4 - 4 * a^2 * r^3 * u^2 + 2 * a^2 * r^3 + 8 * M * a^2 * r^2 * u^2
      + a^4 * r * u^4 - 4 * a^4 * r * u^2 - M * a^4 * u^4) / kerrSigma a r u^4,
    2 * M * r * (r^2 - 3 * a^2 * u^2) / kerrSigma a r u^3,
    0,
    2 * M * a * (1 - u^2) * (r^5 - 3 * M * r^4 - 4 * a^2 * r^3 * u^2 + 2 * a^2 * r^3 + 8 * M *
      a^2 * r^2 * u^2 + a^4 * r * u^4 - 4 * a^4 * r * u^2 - M * a^4 * u^4) / kerrSigma a r u^4;
    2 * M * r * (r^2 - 3 * a^2 * u^2) / kerrSigma a r u^3,
    0,
    -2 * a^2 * r * u / kerrSigma a r u^2,
    -a * (1 - u^2) * (r^4 + 2 * M * r^3 - 6 * M * a^2 * r * u^2 - a^4 * u^4) / kerrSigma a r
      u^3;
    0,
    -2 * a^2 * r * u / kerrSigma a r u^2,
    -(r^4 + 3 * a^2 * r^2 * u^2 - a^2 * r^2 - 4 * M * a^2 * r * u^2 + a^4 * u^2) / (kerrSigma a
      r u^2 * (1 - u^2)),
    0;
    2 * M * a * (1 - u^2) * (r^5 - 3 * M * r^4 - 4 * a^2 * r^3 * u^2 + 2 * a^2 * r^3 + 8 * M *
      a^2 * r^2 * u^2 + a^4 * r * u^4 - 4 * a^4 * r * u^2 - M * a^4 * u^4) / kerrSigma a r u^4,
    -a * (1 - u^2) * (r^4 + 2 * M * r^3 - 6 * M * a^2 * r * u^2 - a^4 * u^4) / kerrSigma a r
      u^3,
    0,
    -(1 - u^2) * (r^8 + 5 * a^2 * r^6 * u^2 - a^2 * r^6 - 6 * M * a^2 * r^5 * u^2 + 2 * M * a^2
      * r^5 + 7 * a^4 * r^4 * u^4 + 6 * M^2 * a^2 * r^4 * u^2 - a^4 * r^4 * u^2 - 6 * M^2 * a^2
      * r^4 - 12 * M * a^4 * r^3 * u^2 + 4 * M * a^4 * r^3 + 3 * a^6 * r^2 * u^6 - 16 * M^2 *
      a^4 * r^2 * u^4 + a^6 * r^2 * u^4 + 16 * M^2 * a^4 * r^2 * u^2 - 6 * M * a^6 * r * u^6 +
      10 * M * a^6 * r * u^4 - 8 * M * a^6 * r * u^2 + 2 * M^2 * a^6 * u^6 + a^8 * u^6 - 2 *
      M^2 * a^6 * u^4) / kerrSigma a r u^4]

/-- The derivatives `∂_u Γ^u_{cb}`, as the entry `(c, b)`. -/
private noncomputable def polarPart (M a r u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![
    -2 * M * a^2 * r * (3 * r^2 * u^2 - r^2 - 3 * a^2 * u^4 + 5 * a^2 * u^2) / kerrSigma a r
      u^4,
    0,
    0,
    2 * M * a * r * (r^2 + a^2) * (3 * r^2 * u^2 - r^2 - 3 * a^2 * u^4 + 5 * a^2 * u^2) /
      kerrSigma a r u^4;
    0,
    0,
    -2 * a^2 * r * u / kerrSigma a r u^2,
    a * (3 * r^2 * u^2 - r^2 + a^2 * u^4 + a^2 * u^2) / kerrSigma a r u^2;
    0,
    -2 * a^2 * r * u / kerrSigma a r u^2,
    (r^2 + a^2) * (r^2 * u^2 + r^2 + 3 * a^2 * u^4 - a^2 * u^2) / (kerrSigma a r u^2 * (1 -
      u^2)^2),
    0;
    2 * M * a * r * (r^2 + a^2) * (3 * r^2 * u^2 - r^2 - 3 * a^2 * u^4 + 5 * a^2 * u^2) /
      kerrSigma a r u^4,
    a * (3 * r^2 * u^2 - r^2 + a^2 * u^4 + a^2 * u^2) / kerrSigma a r u^2,
    0,
    -(3 * r^8 * u^2 - r^8 + 7 * a^2 * r^6 * u^4 + 2 * a^2 * r^6 * u^2 - a^2 * r^6 - 20 * M *
      a^2 * r^5 * u^4 + 24 * M * a^2 * r^5 * u^2 - 4 * M * a^2 * r^5 + 5 * a^4 * r^4 * u^6 + 8
      * a^4 * r^4 * u^4 - a^4 * r^4 * u^2 - 10 * M * a^4 * r^3 * u^6 - 14 * M * a^4 * r^3 * u^4
      + 26 * M * a^4 * r^3 * u^2 - 2 * M * a^4 * r^3 + a^6 * r^2 * u^8 + 6 * a^6 * r^2 * u^6 +
      a^6 * r^2 * u^4 - 2 * M * a^6 * r * u^8 - 2 * M * a^6 * r * u^6 - 6 * M * a^6 * r * u^4 +
      10 * M * a^6 * r * u^2 + a^8 * u^8 + a^8 * u^6) / kerrSigma a r u^4]

/-- The derivatives `∂_d t_b`, as the entry `(d, b)`. -/
private noncomputable def traceDeriv (a r u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![
    0, 0, 0, 0;
    0, -2 * (r^2 - a^2 * u^2) / kerrSigma a r u^2, -4 * a^2 * r * u / kerrSigma a r u^2, 0;
    0,
    -4 * a^2 * r * u / kerrSigma a r u^2,
    2 * a^2 * (r^2 - a^2 * u^2) / kerrSigma a r u^2,
    0;
    0, 0, 0, 0]

/-- The contraction `t_b = Γ^a_{ab}`. -/
private noncomputable def traceVec (a r u : ℝ) : Fin 4 → ℝ :=
  ![0, 2 * r / kerrSigma a r u, 2 * a^2 * u / kerrSigma a r u, 0]

private theorem differentiableAt_kerrChristoffel (hS : kerrSigma a r u ≠ 0)
    (hu : 1 - u ^ 2 ≠ 0) (c i j : Fin 4) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => kerrChristoffel M a p.1 p.2 c i j) (r, u) := by
  have hS' : r ^ 2 + a ^ 2 * u ^ 2 ≠ 0 := hS
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp only [kerrChristoffel, kerrSigma, kerrDelta, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    fun_prop (disch := nonzero_factors)

private theorem hasDerivAt_radial (hS : kerrSigma a r u ≠ 0) (hu : 1 - u ^ 2 ≠ 0)
    (c b : Fin 4) :
    HasDerivAt (fun s => kerrChristoffel M a s u c 1 b) (radialPart M a r u c b) r := by
  have hS' : r ^ 2 + a ^ 2 * u ^ 2 ≠ 0 := hS
  fin_cases c <;> fin_cases b <;>
    simp only [kerrChristoffel, radialPart, kerrSigma, kerrDelta, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    apply HasDerivAt.congr_deriv <;>
    has_deriv_rules
  all_goals nonzero_factors
  all_goals generalize hT : r ^ 2 + a ^ 2 * u ^ 2 = T at *
  all_goals generalize hV : 1 - u ^ 2 = V at *
  all_goals field_simp
  all_goals subst hT hV
  all_goals ring

private theorem hasDerivAt_polar (hS : kerrSigma a r u ≠ 0) (hu : 1 - u ^ 2 ≠ 0)
    (c b : Fin 4) :
    HasDerivAt (fun s => kerrChristoffel M a r s c 2 b) (polarPart M a r u c b) u := by
  have hS' : r ^ 2 + a ^ 2 * u ^ 2 ≠ 0 := hS
  fin_cases c <;> fin_cases b <;>
    simp only [kerrChristoffel, polarPart, kerrSigma, kerrDelta, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    apply HasDerivAt.congr_deriv <;>
    has_deriv_rules
  all_goals nonzero_factors
  all_goals generalize hT : r ^ 2 + a ^ 2 * u ^ 2 = T at *
  all_goals generalize hV : 1 - u ^ 2 = V at *
  all_goals field_simp
  all_goals subst hT hV
  all_goals ring

private theorem sum_kerrChristoffel (hS : kerrSigma a r u ≠ 0) (hu : 1 - u ^ 2 ≠ 0)
    (b : Fin 4) : ∑ c, kerrChristoffel M a r u c c b = traceVec a r u b := by
  rw [Fin.sum_univ_four]
  fin_cases b <;> simp [kerrChristoffel, traceVec] <;> field_simp <;>
    (try simp only [kerrSigma]) <;> ring

private theorem hasDerivAt_traceVec_radius (hS : kerrSigma a r u ≠ 0) (b : Fin 4) :
    HasDerivAt (fun s => traceVec a s u b) (traceDeriv a r u 1 b) r := by
  have hS' : r ^ 2 + a ^ 2 * u ^ 2 ≠ 0 := hS
  fin_cases b <;>
    simp only [traceVec, traceDeriv, kerrSigma, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    apply HasDerivAt.congr_deriv <;>
    has_deriv_rules
  all_goals nonzero_factors
  all_goals field_simp
  all_goals ring

private theorem hasDerivAt_traceVec_cosine (hS : kerrSigma a r u ≠ 0) (b : Fin 4) :
    HasDerivAt (fun s => traceVec a r s b) (traceDeriv a r u 2 b) u := by
  have hS' : r ^ 2 + a ^ 2 * u ^ 2 ≠ 0 := hS
  fin_cases b <;>
    simp only [traceVec, traceDeriv, kerrSigma, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    apply HasDerivAt.congr_deriv <;>
    has_deriv_rules
  all_goals nonzero_factors
  all_goals field_simp
  all_goals ring

private theorem differentiableAt_traceVec (hS : kerrSigma a r u ≠ 0) (b : Fin 4) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => traceVec a p.1 p.2 b) (r, u) := by
  have hS' : r ^ 2 + a ^ 2 * u ^ 2 ≠ 0 := hS
  fin_cases b <;>
    simp only [traceVec, kerrSigma, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    fun_prop (disch := assumption)

private theorem matrixDeriv_christoffel (hy : y ∈ (kerrMetric M a).domain) (c d i j : Fin 4) :
    matrixDeriv c (fun z => (kerrMetric M a).christoffel z d) y i j
      = partialDeriv c (fun z => kerrChristoffel M a (z 1) (z 2) d i j) y := by
  rw [matrixDeriv_apply]
  exact partialDeriv_congr (((kerrMetric M a).eventually_mem hy).mono fun z hz => by
    dsimp only
    rw [christoffel_kerrMetric hz])

/-- The first term of the Ricci tensor, `∂_a Γ^a_{db}`. -/
private theorem sum_matrixDeriv_upper (hy : y ∈ (kerrMetric M a).domain) (d b : Fin 4) :
    ∑ i, matrixDeriv i (fun z => (kerrMetric M a).christoffel z d) y i b
      = radialPart M a (y 1) (y 2) d b + polarPart M a (y 1) (y 2) d b := by
  obtain ⟨hS, hu⟩ := ne_zero_of_mem_kerrDomain hy
  have h : ∀ i c : Fin 4, partialDeriv c (fun z => kerrChristoffel M a (z 1) (z 2) d i b) y
      = (if c = 1 then deriv (fun s => kerrChristoffel M a s (y 2) d i b) (y 1) else 0)
        + (if c = 2 then deriv (fun s => kerrChristoffel M a (y 1) s d i b) (y 2) else 0) := by
    intro i c
    have hd := differentiableAt_kerrChristoffel (M := M) hS hu d i b
    refine partialDeriv_two_coords (F := fun r u => kerrChristoffel M a r u d i b) hd ?_ ?_ c
    · exact (DifferentiableAt.comp (g := fun p : ℝ × ℝ => kerrChristoffel M a p.1 p.2 d i b)
        (y 1) hd (differentiableAt_id.prodMk (differentiableAt_const _))).hasDerivAt
    · exact (DifferentiableAt.comp (g := fun p : ℝ × ℝ => kerrChristoffel M a p.1 p.2 d i b)
        (y 2) hd ((differentiableAt_const _).prodMk differentiableAt_id)).hasDerivAt
  simp only [matrixDeriv_christoffel hy, h, Fin.sum_univ_four, Fin.reduceEq, ite_true, ite_false,
    add_zero, zero_add]
  rw [(hasDerivAt_radial hS hu d b).deriv, (hasDerivAt_polar hS hu d b).deriv]

/-- The second term of the Ricci tensor, `∂_d Γ^a_{ab}`. -/
private theorem sum_matrixDeriv_trace (hy : y ∈ (kerrMetric M a).domain) (d b : Fin 4) :
    ∑ i, matrixDeriv d (fun z => (kerrMetric M a).christoffel z i) y i b
      = traceDeriv a (y 1) (y 2) d b := by
  obtain ⟨hS, hu⟩ := ne_zero_of_mem_kerrDomain hy
  have hsum : ∑ i, partialDeriv d (fun z => kerrChristoffel M a (z 1) (z 2) i i b) y
      = partialDeriv d (fun z => traceVec a (z 1) (z 2) b) y := by
    have hd : ∀ i ∈ Finset.univ, DifferentiableAt ℝ
        (fun z : Fin 4 → ℝ => kerrChristoffel M a (z 1) (z 2) i i b) y := fun i _ =>
      differentiableAt_two_coords (F := fun r u => kerrChristoffel M a r u i i b)
        (differentiableAt_kerrChristoffel hS hu i i b)
    rw [← partialDeriv_sum hd]
    refine partialDeriv_congr (((kerrMetric M a).eventually_mem hy).mono fun z hz => ?_)
    obtain ⟨hS', hu'⟩ := ne_zero_of_mem_kerrDomain hz
    exact sum_kerrChristoffel hS' hu' b
  simp only [matrixDeriv_christoffel hy]
  rw [hsum, partialDeriv_two_coords (F := fun r u => traceVec a r u b)
    (differentiableAt_traceVec hS b) (hasDerivAt_traceVec_radius hS b)
    (hasDerivAt_traceVec_cosine hS b)]
  fin_cases d <;> fin_cases b <;> simp [traceDeriv]

private theorem ricci_eq (hy : y ∈ (kerrMetric M a).domain) (b d : Fin 4) :
    (kerrMetric M a).ricci y b d
      = radialPart M a (y 1) (y 2) d b + polarPart M a (y 1) (y 2) d b
        - traceDeriv a (y 1) (y 2) d b
        + ∑ e, traceVec a (y 1) (y 2) e * kerrChristoffel M a (y 1) (y 2) d e b
        - ∑ i, ∑ e, kerrChristoffel M a (y 1) (y 2) d i e
          * kerrChristoffel M a (y 1) (y 2) i e b := by
  obtain ⟨hS, hu⟩ := ne_zero_of_mem_kerrDomain hy
  have htr : ∑ i, ((kerrMetric M a).christoffel y i * (kerrMetric M a).christoffel y d) i b
      = ∑ e, traceVec a (y 1) (y 2) e * kerrChristoffel M a (y 1) (y 2) d e b := by
    simp only [christoffel_kerrMetric hy, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← sum_kerrChristoffel (M := M) hS hu, Finset.sum_mul]
  have hq : ∑ i, ((kerrMetric M a).christoffel y d * (kerrMetric M a).christoffel y i) i b
      = ∑ i, ∑ e, kerrChristoffel M a (y 1) (y 2) d i e
          * kerrChristoffel M a (y 1) (y 2) i e b := by
    simp only [christoffel_kerrMetric hy, Matrix.mul_apply]
  simp only [ChartMetric.ricci, Matrix.of_apply, ChartMetric.riemann, Matrix.sub_apply,
    Matrix.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_matrixDeriv_upper hy, sum_matrixDeriv_trace hy, htr, hq]

private theorem ricci_eq_zero_0 (hy : y ∈ (kerrMetric M a).domain) (d : Fin 4) :
    (kerrMetric M a).ricci y 0 d = 0 := by
  obtain ⟨hS, hu⟩ := ne_zero_of_mem_kerrDomain hy
  have hS' : y 1 ^ 2 + a ^ 2 * y 2 ^ 2 ≠ 0 := hS
  rw [ricci_eq hy]
  simp only [Fin.sum_univ_four]
  fin_cases d <;>
    simp [radialPart, polarPart, traceDeriv, traceVec, kerrChristoffel, kerrSigma, kerrDelta] <;>
    generalize hT : y 1 ^ 2 + a ^ 2 * y 2 ^ 2 = T at * <;>
    generalize hV : 1 - y 2 ^ 2 = V at * <;>
    field_simp <;>
    subst hT hV <;>
    ring

private theorem ricci_eq_zero_1 (hy : y ∈ (kerrMetric M a).domain) (d : Fin 4) :
    (kerrMetric M a).ricci y 1 d = 0 := by
  obtain ⟨hS, hu⟩ := ne_zero_of_mem_kerrDomain hy
  have hS' : y 1 ^ 2 + a ^ 2 * y 2 ^ 2 ≠ 0 := hS
  rw [ricci_eq hy]
  simp only [Fin.sum_univ_four]
  fin_cases d <;>
    simp [radialPart, polarPart, traceDeriv, traceVec, kerrChristoffel, kerrSigma, kerrDelta] <;>
    generalize hT : y 1 ^ 2 + a ^ 2 * y 2 ^ 2 = T at * <;>
    generalize hV : 1 - y 2 ^ 2 = V at * <;>
    field_simp <;>
    subst hT hV <;>
    ring

private theorem ricci_eq_zero_2 (hy : y ∈ (kerrMetric M a).domain) (d : Fin 4) :
    (kerrMetric M a).ricci y 2 d = 0 := by
  obtain ⟨hS, hu⟩ := ne_zero_of_mem_kerrDomain hy
  have hS' : y 1 ^ 2 + a ^ 2 * y 2 ^ 2 ≠ 0 := hS
  rw [ricci_eq hy]
  simp only [Fin.sum_univ_four]
  fin_cases d <;>
    simp [radialPart, polarPart, traceDeriv, traceVec, kerrChristoffel, kerrSigma, kerrDelta] <;>
    generalize hT : y 1 ^ 2 + a ^ 2 * y 2 ^ 2 = T at * <;>
    generalize hV : 1 - y 2 ^ 2 = V at * <;>
    field_simp <;>
    subst hT hV <;>
    ring

private theorem ricci_eq_zero_3 (hy : y ∈ (kerrMetric M a).domain) (d : Fin 4) :
    (kerrMetric M a).ricci y 3 d = 0 := by
  obtain ⟨hS, hu⟩ := ne_zero_of_mem_kerrDomain hy
  have hS' : y 1 ^ 2 + a ^ 2 * y 2 ^ 2 ≠ 0 := hS
  rw [ricci_eq hy]
  simp only [Fin.sum_univ_four]
  fin_cases d <;>
    simp [radialPart, polarPart, traceDeriv, traceVec, kerrChristoffel, kerrSigma, kerrDelta] <;>
    generalize hT : y 1 ^ 2 + a ^ 2 * y 2 ^ 2 = T at * <;>
    generalize hV : 1 - y 2 ^ 2 = V at * <;>
    field_simp <;>
    subst hT hV <;>
    ring

/-- **Kerr's metric has no Ricci curvature.** -/
theorem ricci_kerrMetric (hy : y ∈ (kerrMetric M a).domain) : (kerrMetric M a).ricci y = 0 := by
  ext b d
  fin_cases b
  · exact ricci_eq_zero_0 hy d
  · exact ricci_eq_zero_1 hy d
  · exact ricci_eq_zero_2 hy d
  · exact ricci_eq_zero_3 hy d

/-- **Kerr's metric solves Einstein's equation in the vacuum** with `Λ = 0`. -/
theorem satisfiesEinsteinEquation_kerrMetric (M a κ : ℝ) :
    SatisfiesEinsteinEquation (kerrMetric M a) 0 κ 0 := fun x hx => by
  rw [(einstein_eq_zero_iff_ricci_eq_zero (by norm_num) hx).2 (ricci_kerrMetric hx)]
  simp

end PhysicsMath.Relativity.BlackHoles
