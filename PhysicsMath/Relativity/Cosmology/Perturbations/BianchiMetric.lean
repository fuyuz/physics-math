module

public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.Relativity.Cosmology.Examples.Flat
public import PhysicsMath.Relativity.Cosmology.HubbleRate

/-!
# An anisotropic universe: Bianchi's type I

The metric `diag(1, -a₁², -a₂², -a₃²)` with three scale factors `a_i(x⁰)`: a universe that is
homogeneous and flat, but expands differently in the three directions. With `H_i = a_i'/a_i`:

`G_00 = H₁H₂ + H₁H₃ + H₂H₃`,  `G_11 = -a₁² (a₂''/a₂ + a₃''/a₃ + H₂H₃)`, and so on.

For a comoving perfect fluid the differences `H_i - H_j` fall like `1/V`, `V = a₁a₂a₃`. In empty
space `a_i = (x⁰)^(p_i)` with `∑ p_i = ∑ p_i² = 1` (Kasner).

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`.

## Inputs
The form of the metric and the matter. All results are exact.

## Main definitions
- `bianchiMetric a`, `bianchiHubble`, `bianchiVolume`, `BianchiEquations`

## Main results
- `einstein_bianchiMetric`
- `satisfiesEinsteinEquation_bianchi_iff`
- `BianchiEquations.hasDerivAt_volume_mul_sub`: `(V (H_i - H_j))' = 0`
- `satisfiesEinsteinEquation_kasner`, `kasner_exponents`

## Not covered
Other types of Bianchi, anisotropic stresses, rotation.

## References
- E. Kasner, *Geometrical theorems on Einstein's cosmological equations*, Amer. J. Math. 43, 217
  (1921)
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §117
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.Cosmology

variable (a : Fin 3 → ScaleFactor)

/-- The values of `x⁰` for which all three scale factors are defined. -/
def bianchiTimes : Set ℝ := ⋂ i, (a i).times

theorem isOpen_bianchiTimes : IsOpen (bianchiTimes a) :=
  isOpen_iInter_of_finite fun i => (a i).isOpen_times

/-- The diagonal entries `1, -a₁², -a₂², -a₃²`. -/
noncomputable def bianchiDiagonal : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  Fin.cons (fun _ => 1) fun i y => -(a i).toFun (y 0) ^ 2

/-- The metric `diag(1, -a₁², -a₂², -a₃²)` of **Bianchi's type I**. -/
noncomputable def bianchiMetric : ChartMetric 4 :=
  ChartMetric.ofDiagonal {y | y 0 ∈ bianchiTimes a}
    ((isOpen_bianchiTimes a).preimage (continuous_apply 0)) (bianchiDiagonal a)
    (Fin.cases contDiffOn_const fun i =>
      (((a i).smooth.comp
        (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0 |>.contDiffOn
          (s := {y : Fin 4 → ℝ | y 0 ∈ bianchiTimes a}))
        fun _ hy => mem_iInter.1 hy i).pow 2).neg)
    fun _ hy => Fin.cases one_ne_zero fun i =>
      neg_ne_zero.2 (pow_ne_zero 2 ((a i).ne_zero (mem_iInter.1 hy i)))

/-- The Hubble rate `H_i = a_i'/a_i` of the direction `i`. -/
noncomputable def bianchiHubble (i : Fin 3) (t : ℝ) : ℝ := hubbleRate (a i) t

/-- The volume `V = a₁ a₂ a₃`. -/
noncomputable def bianchiVolume (t : ℝ) : ℝ := ∏ i, (a i).toFun t

/-- The Christoffel symbols in terms of `H_i` and `P_i = a_i a_i'`. -/
private noncomputable def bianchiChristoffel (H P : Fin 3 → ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, 0, 0, 0; 0, H 0, 0, 0; 0, 0, H 1, 0; 0, 0, 0, H 2],
    !![0, P 0, 0, 0; H 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, P 1, 0; 0, 0, 0, 0; H 1, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, P 2; 0, 0, 0, 0; 0, 0, 0, 0; H 2, 0, 0, 0]]

/-- The algebraic part of the computation of the Ricci tensor. -/
private theorem bianchiRicci_algebra (H P dH dP : Fin 3 → ℝ) :
    let Γ := bianchiChristoffel H P
    let D : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun c d =>
      if c = 0 then bianchiChristoffel dH dP d else 0
    (Matrix.of fun b d => ∑ i, (D i d - D d i + Γ i * Γ d - Γ d * Γ i) i b)
      = !![-(dH 0 + H 0 ^ 2 + (dH 1 + H 1 ^ 2) + (dH 2 + H 2 ^ 2)), 0, 0, 0;
          0, dP 0 + P 0 * (H 1 + H 2 - H 0), 0, 0;
          0, 0, dP 1 + P 1 * (H 0 + H 2 - H 1), 0;
          0, 0, 0, dP 2 + P 2 * (H 0 + H 1 - H 2)] := by
  intro Γ D
  ext b d
  fin_cases b <;> fin_cases d <;>
    simp [Γ, D, bianchiChristoffel, Fin.sum_univ_four, Matrix.mul_apply] <;> ring

variable {a} {y : Fin 4 → ℝ}

private theorem christoffel_bianchiMetric (hy : y 0 ∈ bianchiTimes a) (c : Fin 4) :
    (bianchiMetric a).christoffel y c
      = bianchiChristoffel (fun i => bianchiHubble a i (y 0))
          (fun i => (a i).toFun (y 0) * deriv (a i).toFun (y 0)) c := by
  have h0 : ∀ i : Fin 3, partialDeriv c (bianchiDiagonal a 0) y = 0 := fun _ =>
    partialDeriv_const _ _ _
  have hs : ∀ i : Fin 3, partialDeriv c (bianchiDiagonal a i.succ) y
      = if c = 0 then -(2 * (a i).toFun (y 0) * deriv (a i).toFun (y 0)) else 0 := by
    intro i
    have h : HasDerivAt (fun t => -(a i).toFun t ^ 2)
        (-(2 * (a i).toFun (y 0) * deriv (a i).toFun (y 0))) (y 0) := by
      refine (((a i).hasDerivAt (mem_iInter.1 hy i)).pow 2).neg.congr_deriv ?_
      push_cast
      ring
    exact partialDeriv_coord (F := fun t => -(a i).toFun t ^ 2) h c
  ext i b
  refine (ChartMetric.christoffel_ofDiagonal (h := bianchiDiagonal a) hy c i b).trans ?_
  have h00 : ∀ c : Fin 4, partialDeriv c (bianchiDiagonal a 0) y = 0 := fun c =>
    partialDeriv_const _ _ _
  have hs1 := hs 0
  have hs2 := hs 1
  have hs3 := hs 2
  simp only [show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl,
    show (2 : Fin 3).succ = 3 from rfl] at hs1 hs2 hs3
  have n : ∀ i : Fin 3, (a i).toFun (y 0) ≠ 0 := fun i => (a i).ne_zero (mem_iInter.1 hy i)
  have n0 := n 0
  have n1 := n 1
  have n2 := n 2
  have partial' : ∀ (j d : Fin 4), partialDeriv d (bianchiDiagonal a j) y
      = if d = 0 then
          ![0, -(2 * (a 0).toFun (y 0) * deriv (a 0).toFun (y 0)),
            -(2 * (a 1).toFun (y 0) * deriv (a 1).toFun (y 0)),
            -(2 * (a 2).toFun (y 0) * deriv (a 2).toFun (y 0))] j
        else 0 := by
    intro j d
    have key : ∀ i : Fin 3, partialDeriv d (bianchiDiagonal a i.succ) y
        = if d = 0 then -(2 * (a i).toFun (y 0) * deriv (a i).toFun (y 0)) else 0 := by
      intro i
      have h : HasDerivAt (fun t => -(a i).toFun t ^ 2)
          (-(2 * (a i).toFun (y 0) * deriv (a i).toFun (y 0))) (y 0) := by
        refine (((a i).hasDerivAt (mem_iInter.1 hy i)).pow 2).neg.congr_deriv ?_
        push_cast
        ring
      exact partialDeriv_coord (F := fun t => -(a i).toFun t ^ 2) h d
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [h00]
      simp
    · rw [key]
      fin_cases i <;> rfl
  have v : ∀ i : Fin 3, bianchiDiagonal a i.succ y = -(a i).toFun (y 0) ^ 2 := fun _ => rfl
  have v0 : bianchiDiagonal a 0 y = 1 := rfl
  have v1 : bianchiDiagonal a 1 y = -(a 0).toFun (y 0) ^ 2 := v 0
  have v2 : bianchiDiagonal a 2 y = -(a 1).toFun (y 0) ^ 2 := v 1
  have v3 : bianchiDiagonal a 3 y = -(a 2).toFun (y 0) ^ 2 := v 2
  simp only [partial']
  fin_cases c <;> fin_cases i <;> fin_cases b <;>
    simp [bianchiChristoffel, bianchiHubble, hubbleRate, v0, v1, v2, v3] <;> field_simp

/-- The Ricci tensor. -/
private theorem ricci_bianchiMetric (hy : y 0 ∈ bianchiTimes a) :
    let H := fun i => bianchiHubble a i (y 0)
    let A := fun i => (a i).toFun (y 0)
    let A'' := fun i => deriv (deriv (a i).toFun) (y 0)
    let R := fun i j k => A i * A'' i + A i ^ 2 * H i * (H j + H k)
    (bianchiMetric a).ricci y
      = !![-(A'' 0 / A 0 + A'' 1 / A 1 + A'' 2 / A 2), 0, 0, 0;
          0, R 0 1 2, 0, 0;
          0, 0, R 1 0 2, 0;
          0, 0, 0, R 2 0 1] := by
  intro H A A'' R
  let A' := fun i => deriv (a i).toFun (y 0)
  have n : ∀ i : Fin 3, A i ≠ 0 := fun i => (a i).ne_zero (mem_iInter.1 hy i)
  set dH := fun i => A'' i / A i - H i ^ 2 with hdH
  set dP := fun i => A' i ^ 2 + A i * A'' i with hdP
  have hΓ : ∀ c d : Fin 4, matrixDeriv c (fun w => (bianchiMetric a).christoffel w d) y
      = if c = 0 then bianchiChristoffel dH dP d else 0 := by
    intro c d
    have hU : IsOpen {w : Fin 4 → ℝ | w 0 ∈ bianchiTimes a} :=
      (isOpen_bianchiTimes a).preimage (continuous_apply 0)
    have he : (fun w => (bianchiMetric a).christoffel w d) =ᶠ[𝓝 y] fun w =>
        bianchiChristoffel (fun i => bianchiHubble a i (w 0))
          (fun i => (a i).toFun (w 0) * deriv (a i).toFun (w 0)) d :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hy) fun w hw => christoffel_bianchiMetric hw d
    rw [matrixDeriv_congr he]
    have dh : ∀ i, HasDerivAt (bianchiHubble a i) (dH i) (y 0) := fun i =>
      hasDerivAt_hubbleRate (a i) (mem_iInter.1 hy i)
    have dp : ∀ i, HasDerivAt (fun t => (a i).toFun t * deriv (a i).toFun t) (dP i) (y 0) := by
      intro i
      refine (((a i).hasDerivAt (mem_iInter.1 hy i)).mul
        ((a i).hasDerivAt_deriv (mem_iInter.1 hy i))).congr_deriv ?_
      simp only [hdP, A, A', A'']
      ring
    have pH := fun i => partialDeriv_coord (F := bianchiHubble a i) (dh i) c
    have pP := fun i => partialDeriv_coord
      (F := fun t => (a i).toFun t * deriv (a i).toFun t) (dp i) c
    ext i j
    rw [matrixDeriv_apply]
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte] at pH pP ⊢
      fin_cases d <;> fin_cases i <;> fin_cases j <;>
        simp [bianchiChristoffel, partialDeriv_const, pH, pP]
    · simp only [hc, ↓reduceIte] at pH pP ⊢
      fin_cases d <;> fin_cases i <;> fin_cases j <;>
        simp [bianchiChristoffel, partialDeriv_const, pH, pP]
  have alg := bianchiRicci_algebra H (fun i => A i * A' i) dH dP
  have e : (bianchiMetric a).ricci y
      = Matrix.of fun b d => ∑ i,
        ((if i = 0 then bianchiChristoffel dH dP d else 0)
          - (if d = 0 then bianchiChristoffel dH dP i else 0)
          + bianchiChristoffel H (fun i => A i * A' i) i
            * bianchiChristoffel H (fun i => A i * A' i) d
          - bianchiChristoffel H (fun i => A i * A' i) d
            * bianchiChristoffel H (fun i => A i * A' i) i) i b := by
    ext b d
    rw [ChartMetric.ricci, Matrix.of_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ChartMetric.riemann, hΓ, hΓ, christoffel_bianchiMetric hy,
      christoffel_bianchiMetric hy]
  rw [e, alg]
  have h0 := n 0
  have h1 := n 1
  have h2 := n 2
  have eH : ∀ i, H i = A' i / A i := fun _ => rfl
  ext b d
  fin_cases b <;> fin_cases d <;> simp [R, hdH, hdP, eH] <;> field_simp <;> ring

/-- **The Einstein tensor of Bianchi's type I.** -/
theorem einstein_bianchiMetric (hy : y 0 ∈ bianchiTimes a) :
    let H := fun i => bianchiHubble a i (y 0)
    let q := fun i => deriv (deriv (a i).toFun) (y 0) / (a i).toFun (y 0)
    (bianchiMetric a).einstein y
      = Matrix.diagonal ![H 0 * H 1 + H 0 * H 2 + H 1 * H 2,
          -(a 0).toFun (y 0) ^ 2 * (q 1 + q 2 + H 1 * H 2),
          -(a 1).toFun (y 0) ^ 2 * (q 0 + q 2 + H 0 * H 2),
          -(a 2).toFun (y 0) ^ 2 * (q 0 + q 1 + H 0 * H 1)] := by
  intro H q
  have n : ∀ i : Fin 3, (a i).toFun (y 0) ≠ 0 := fun i => (a i).ne_zero (mem_iInter.1 hy i)
  have h0 := n 0
  have h1 := n 1
  have h2 := n 2
  have hg : (bianchiMetric a).toFun y = Matrix.diagonal fun i => bianchiDiagonal a i y := rfl
  have hinv : (bianchiMetric a).inverse y
      = Matrix.diagonal fun i => (bianchiDiagonal a i y)⁻¹ := ChartMetric.inverse_ofDiagonal hy
  have v0 : bianchiDiagonal a 0 y = 1 := rfl
  have v1 : bianchiDiagonal a 1 y = -(a 0).toFun (y 0) ^ 2 := rfl
  have v2 : bianchiDiagonal a 2 y = -(a 1).toFun (y 0) ^ 2 := rfl
  have v3 : bianchiDiagonal a 3 y = -(a 2).toFun (y 0) ^ 2 := rfl
  have hR : (bianchiMetric a).scalarCurvature y
      = -2 * (q 0 + q 1 + q 2) - 2 * (H 0 * H 1 + H 0 * H 2 + H 1 * H 2) := by
    rw [ChartMetric.scalarCurvature, hinv, ricci_bianchiMetric hy, Matrix.trace,
      Fin.sum_univ_four]
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one,
      Matrix.empty_val', v0, v1, v2, v3, q, H]
    field_simp
    ring
  rw [ChartMetric.einstein, hR, ricci_bianchiMetric hy, hg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [v0, v1, v2, v3, q, H] <;> field_simp <;> ring

/-- The equations of a **comoving perfect fluid** in Bianchi's type I at the time `t`. -/
structure BianchiEquations (a : Fin 3 → ScaleFactor) (Λ κ : ℝ) (ε p : ℝ → ℝ) (t : ℝ) : Prop where
  /-- `H₁H₂ + H₁H₃ + H₂H₃ = κ ε + Λ`. -/
  first : bianchiHubble a 0 t * bianchiHubble a 1 t + bianchiHubble a 0 t * bianchiHubble a 2 t
    + bianchiHubble a 1 t * bianchiHubble a 2 t = κ * ε t + Λ
  /-- `a_j''/a_j + a_k''/a_k + H_j H_k - Λ = -κ p` for the two directions `j`, `k` other than
  `i`. -/
  second : ∀ i : Fin 3, deriv (deriv (a (i + 1)).toFun) t / (a (i + 1)).toFun t
      + deriv (deriv (a (i + 2)).toFun) t / (a (i + 2)).toFun t
      + bianchiHubble a (i + 1) t * bianchiHubble a (i + 2) t - Λ = -(κ * p t)

/-- **Einstein's equation for a comoving perfect fluid** in Bianchi's type I. -/
theorem satisfiesEinsteinEquation_bianchi_iff {Λ κ : ℝ} {ε p : ℝ → ℝ} :
    SatisfiesEinsteinEquation (bianchiMetric a) Λ κ
        (fun y => perfectFluid (bianchiMetric a) (ε (y 0)) (p (y 0)) (Pi.single 0 1) y)
      ↔ ∀ t ∈ bianchiTimes a, BianchiEquations a Λ κ ε p t := by
  have key : ∀ y : Fin 4 → ℝ, y 0 ∈ bianchiTimes a →
      ((bianchiMetric a).einstein y - Λ • (bianchiMetric a).toFun y
          = κ • perfectFluid (bianchiMetric a) (ε (y 0)) (p (y 0)) (Pi.single 0 1) y
        ↔ BianchiEquations a Λ κ ε p (y 0)) := by
    intro y hy
    have n : ∀ i : Fin 3, (a i).toFun (y 0) ≠ 0 := fun i => (a i).ne_zero (mem_iInter.1 hy i)
    have hg : (bianchiMetric a).toFun y
        = Matrix.diagonal ![1, -(a 0).toFun (y 0) ^ 2, -(a 1).toFun (y 0) ^ 2,
          -(a 2).toFun (y 0) ^ 2] := by
      change Matrix.diagonal (fun i => bianchiDiagonal a i y) = _
      congr 1
      funext i
      fin_cases i <;> rfl
    have hu : (bianchiMetric a).toFun y *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      rw [hg]
      ext i
      rw [Matrix.mulVec_diagonal]
      fin_cases i <;> simp
    have eT : perfectFluid (bianchiMetric a) (ε (y 0)) (p (y 0)) (Pi.single 0 1) y
        = Matrix.diagonal ![ε (y 0), p (y 0) * (a 0).toFun (y 0) ^ 2,
          p (y 0) * (a 1).toFun (y 0) ^ 2, p (y 0) * (a 2).toFun (y 0) ^ 2] := by
      rw [perfectFluid, hu, hg]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
    rw [einstein_bianchiMetric hy, hg, eT, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
      Matrix.diagonal_sub, Matrix.diagonal_injective.eq_iff]
    have space : ∀ (b x c : ℝ), b ≠ 0 →
        (-b ^ 2 * x - Λ * -b ^ 2 = κ * (c * b ^ 2) ↔ x - Λ = -(κ * c)) := by
      intro b x c hb
      constructor
      · intro h
        refine mul_left_cancel₀ (neg_ne_zero.2 (pow_ne_zero 2 hb)) ?_
        linear_combination h
      · intro h
        linear_combination (-b ^ 2) * h
    constructor
    · intro h
      refine ⟨?_, fun i => ?_⟩
      · have h0 := congrFun h 0
        simp at h0
        linear_combination h0
      · fin_cases i
        · exact (space _ _ _ (n 0)).1 (congrFun h 1)
        · have h2 := (space _ _ _ (n 1)).1 (congrFun h 2)
          change deriv (deriv (a 2).toFun) (y 0) / (a 2).toFun (y 0)
              + deriv (deriv (a 0).toFun) (y 0) / (a 0).toFun (y 0)
              + bianchiHubble a 2 (y 0) * bianchiHubble a 0 (y 0) - Λ = -(κ * p (y 0))
          linear_combination h2
        · exact (space _ _ _ (n 2)).1 (congrFun h 3)
    · intro h
      funext i
      fin_cases i
      · simp
        linear_combination h.first
      · exact (space _ _ _ (n 0)).2 (h.second 0)
      · refine (space _ _ _ (n 1)).2 ?_
        have h1 : deriv (deriv (a 2).toFun) (y 0) / (a 2).toFun (y 0)
            + deriv (deriv (a 0).toFun) (y 0) / (a 0).toFun (y 0)
            + bianchiHubble a 2 (y 0) * bianchiHubble a 0 (y 0) - Λ = -(κ * p (y 0)) :=
          h.second 1
        linear_combination h1
      · exact (space _ _ _ (n 2)).2 (h.second 2)
  constructor
  · intro h t ht
    exact (key ![t, 0, 0, 0] ht).1 (h _ ht)
  · intro h y hy
    exact (key y hy).2 (h _ hy)

/-- **The anisotropy falls like one over the volume**: `(V (H_i - H_j))' = 0`. -/
theorem BianchiEquations.hasDerivAt_volume_mul_sub {Λ κ t : ℝ} {ε p : ℝ → ℝ}
    (h : BianchiEquations a Λ κ ε p t) (ht : t ∈ bianchiTimes a) (i j : Fin 3) :
    HasDerivAt (fun s => bianchiVolume a s * (bianchiHubble a i s - bianchiHubble a j s)) 0 t := by
  have n : ∀ i : Fin 3, (a i).toFun t ≠ 0 := fun i => (a i).ne_zero (mem_iInter.1 ht i)
  have hd : ∀ i, HasDerivAt (bianchiHubble a i)
      (deriv (deriv (a i).toFun) t / (a i).toFun t - bianchiHubble a i t ^ 2) t := fun i =>
    hasDerivAt_hubbleRate (a i) (mem_iInter.1 ht i)
  have hV : HasDerivAt (bianchiVolume a) (bianchiVolume a t
      * (bianchiHubble a 0 t + bianchiHubble a 1 t + bianchiHubble a 2 t)) t := by
    have e : bianchiVolume a = fun s => (a 0).toFun s * (a 1).toFun s * (a 2).toFun s :=
      funext fun s => Fin.prod_univ_three fun i => (a i).toFun s
    rw [e]
    have d := fun i => (a i).hasDerivAt (mem_iInter.1 ht i)
    refine (((d 0).mul (d 1)).mul (d 2)).congr_deriv ?_
    have ea : ∀ i, deriv (a i).toFun t = bianchiHubble a i t * (a i).toFun t := fun i =>
      (div_mul_cancel₀ _ (n i)).symm
    simp only [Pi.mul_apply, ea]
    ring
  refine (hV.mul ((hd i).sub (hd j))).congr_deriv ?_
  have s0 : _ = _ := h.second 0
  have s1 : _ = _ := h.second 1
  have s2 : _ = _ := h.second 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at s0 s1 s2
  simp only [Pi.sub_apply]
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  · ring
  · linear_combination (bianchiVolume a t) * (s1 - s0)
  · linear_combination (bianchiVolume a t) * (s2 - s0)
  · linear_combination (bianchiVolume a t) * (s0 - s1)
  · ring
  · linear_combination (bianchiVolume a t) * (s2 - s1)
  · linear_combination (bianchiVolume a t) * (s0 - s2)
  · linear_combination (bianchiVolume a t) * (s1 - s2)
  · ring

/-- **Kasner's universe**: `a_i = (x⁰)^(p_i)` with `∑ p_i = ∑ p_i² = 1` solves the vacuum
equation. -/
theorem satisfiesEinsteinEquation_kasner {p : Fin 3 → ℝ} (h1 : ∑ i, p i = 1)
    (h2 : ∑ i, p i ^ 2 = 1) (κ : ℝ) :
    SatisfiesEinsteinEquation (bianchiMetric fun i => powerScaleFactor (p i)) 0 κ
      (fun _ => 0) := by
  intro y hy
  have ht : 0 < y 0 := mem_iInter.1 hy 0
  rw [Fin.sum_univ_three] at h1 h2
  have hH : ∀ i, bianchiHubble (fun i => powerScaleFactor (p i)) i (y 0) = p i / y 0 := by
    intro i
    have h0 := (powerScaleFactor (p i)).ne_zero (t := y 0) ht
    rw [bianchiHubble, hubbleRate, (powerScaleFactor_deriv (p i) ht).1]
    field_simp
  have hq : ∀ i, deriv (deriv (powerScaleFactor (p i)).toFun) (y 0)
      / (powerScaleFactor (p i)).toFun (y 0) = p i * (p i - 1) / y 0 ^ 2 := by
    intro i
    have h0 := (powerScaleFactor (p i)).ne_zero (t := y 0) ht
    rw [(powerScaleFactor_deriv (p i) ht).2]
    field_simp
  have e2 : p 2 = 1 - p 0 - p 1 := by linear_combination h1
  rw [e2] at h2
  rw [einstein_bianchiMetric (a := fun i => powerScaleFactor (p i)) hy, zero_smul, sub_zero,
    smul_zero, ← Matrix.diagonal_zero]
  congr 1
  funext i
  simp only [hH, hq]
  have := ht.ne'
  fin_cases i <;> simp [e2] <;> field_simp
  · linear_combination (-1 / 2 : ℝ) * h2
  · right
    linear_combination (1 / 2 : ℝ) * h2
  · right
    linear_combination (1 / 2 : ℝ) * h2
  · right
    linear_combination (1 / 2 : ℝ) * h2

/-- **One direction contracts** in Kasner's universe, unless it expands in one direction only. -/
theorem kasner_exponents {p : Fin 3 → ℝ} (h1 : ∑ i, p i = 1) (h2 : ∑ i, p i ^ 2 = 1) :
    (∃ i, p i < 0) ∨ ∃ i j, i ≠ j ∧ p i = 0 ∧ p j = 0 := by
  refine or_iff_not_imp_left.2 fun h => ?_
  push Not at h
  rw [Fin.sum_univ_three] at h1 h2
  have h3 : p 0 * p 1 + p 0 * p 2 + p 1 * p 2 = 0 := by
    linear_combination (p 0 + p 1 + p 2 + 1) / 2 * h1 - (1 / 2 : ℝ) * h2
  have a01 := mul_nonneg (h 0) (h 1)
  have a02 := mul_nonneg (h 0) (h 2)
  have a12 := mul_nonneg (h 1) (h 2)
  have b01 : p 0 * p 1 = 0 := by linarith
  have b02 : p 0 * p 2 = 0 := by linarith
  have b12 : p 1 * p 2 = 0 := by linarith
  rcases mul_eq_zero.1 b01 with h0 | h0
  · rcases mul_eq_zero.1 b12 with h' | h'
    exacts [⟨0, 1, by decide, h0, h'⟩, ⟨0, 2, by decide, h0, h'⟩]
  · rcases mul_eq_zero.1 b02 with h' | h'
    exacts [⟨0, 1, by decide, h', h0⟩, ⟨1, 2, by decide, h0, h'⟩]

/-- There are Kasner exponents with a contracting direction: `(-1/3, 2/3, 2/3)`. -/
example : (∑ i : Fin 3, (![-1 / 3, 2 / 3, 2 / 3] : Fin 3 → ℝ) i = 1) ∧
    ∑ i : Fin 3, (![-1 / 3, 2 / 3, 2 / 3] : Fin 3 → ℝ) i ^ 2 = 1 := by
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

end PhysicsMath.Relativity.Cosmology
