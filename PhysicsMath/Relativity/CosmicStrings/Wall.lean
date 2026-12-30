module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.PseudoRiemannian.Diagonal
public import PhysicsMath.Relativity.General.EinsteinEquation

/-!
# The gravitational field of a domain wall (Vilenkin)

The metric `n(x)² (dt² - e^(2Kt) (dy² + dz²)) - dx²` has the Einstein tensor
`G^t_t = G^y_y = G^z_z = -(2 n''/n + (n'² - K²)/n²)`, `G^x_x = -3 (n'² - K²)/n²`. It vanishes for
`n = 1 ∓ Kx`: with `n = 1 - K|x|` there is vacuum on both sides of the plane `x = 0`. If the kink
of `|x|` is smoothed over a thickness `2d`, the energy per area `∫ T^t_t dx` tends to `4K/κ` for
`d → 0`: the wall has the surface energy `σ = 4K/κ`. For `K > 0`, a body at rest beside the wall,
where `n = 1 - K|x| > 0`, is accelerated away from it: a domain wall repels.

The coordinates are `(t, x, y, z)`, the signature `(+,-,-,-)` and `c = 1`.

## Physical assumptions
Einstein's equations (`Relativity/General`). The thin wall with a stress that is concentrated in a
plane is described by the limit of smooth profiles.

## Main definitions
- `wallMetric K n hn`

## Main results
- `einstein_wallMetric`
- `einstein_wallMetric_vacuum`
- `tendsto_wall_energy`: `∫ G^t_t dx → 4K`, with profiles as in `wall_profile_example`
- `acceleration_at_rest_wall`: for `K > 0`, where `n > 0`, free bodies are pushed away

## Not covered
The distributional Einstein tensor of the singular metric, its full stress (the tension of the wall
equals its energy per area), and the global structure of the spacetime.

## References
- A. Vilenkin, *Gravitational field of vacuum domain walls*, Phys. Lett. B **133**, 177 (1983),
  doi 10.1016/0370-2693(83)90554-3
-/

@[expose] public section

open Set Filter Real Matrix MeasureTheory PhysicsMath.Mathematics PhysicsMath.Relativity.General
  PhysicsMath.Mathematics.PseudoRiemannian
open scoped Topology ContDiff

namespace PhysicsMath.Relativity.CosmicStrings

variable {n : ℝ → ℝ} {K : ℝ} {y : Fin 4 → ℝ}

/-- The diagonal entries `n², -1, -n² e^(2Kt), -n² e^(2Kt)`. -/
noncomputable def wallDiagonal (K : ℝ) (n : ℝ → ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![fun y => n (y 1) ^ 2, fun _ => -1, fun y => -(n (y 1) * exp (K * y 0)) ^ 2,
    fun y => -(n (y 1) * exp (K * y 0)) ^ 2]

/-- The chart: all points at which `n ≠ 0`. -/
def wallDomain (n : ℝ → ℝ) : Set (Fin 4 → ℝ) := {y | n (y 1) ≠ 0}

theorem isOpen_wallDomain (hn : Continuous n) : IsOpen (wallDomain n) :=
  isOpen_ne_fun (hn.comp (continuous_apply 1)) continuous_const

theorem contDiffOn_wallDiagonal (hn : ContDiff ℝ ∞ n) (K : ℝ) (a : Fin 4) :
    ContDiffOn ℝ ∞ (wallDiagonal K n a) (wallDomain n) := by
  have h1 : ContDiff ℝ ∞ fun y : Fin 4 → ℝ => n (y 1) :=
    hn.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1)
  have h2 : ContDiff ℝ ∞ fun y : Fin 4 → ℝ => -(n (y 1) * exp (K * y 0)) ^ 2 :=
    ((h1.mul ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0)).exp)).pow 2).neg
  fin_cases a
  · exact (h1.pow 2).contDiffOn
  · exact contDiffOn_const
  · exact h2.contDiffOn
  · exact h2.contDiffOn

theorem wallDiagonal_ne_zero (y : Fin 4 → ℝ) (hy : y ∈ wallDomain n) (a : Fin 4) :
    wallDiagonal K n a y ≠ 0 := by
  have h : n (y 1) * exp (K * y 0) ≠ 0 := mul_ne_zero hy (exp_ne_zero _)
  fin_cases a
  · exact pow_ne_zero 2 hy
  · exact neg_ne_zero.2 one_ne_zero
  · exact neg_ne_zero.2 (pow_ne_zero 2 h)
  · exact neg_ne_zero.2 (pow_ne_zero 2 h)

/-- The metric `diag(n², -1, -n² e^(2Kt), -n² e^(2Kt))`. -/
noncomputable def wallMetric (K : ℝ) (n : ℝ → ℝ) (hn : ContDiff ℝ ∞ n) : ChartMetric 4 :=
  ChartMetric.ofDiagonal (wallDomain n) (isOpen_wallDomain hn.continuous) (wallDiagonal K n)
    (contDiffOn_wallDiagonal hn K) wallDiagonal_ne_zero

/-- The derivatives of a product `F(x) G(t)`. -/
private theorem partialDeriv_split {F G : ℝ → ℝ} {F' G' : ℝ} (hF : HasDerivAt F F' (y 1))
    (hG : HasDerivAt G G' (y 0)) (c : Fin 4) :
    partialDeriv c (fun z => F (z 1) * G (z 0)) y
      = if c = 1 then F' * G (y 0) else if c = 0 then F (y 1) * G' else 0 := by
  have h1 : HasFDerivAt (fun z : Fin 4 → ℝ => F (z 1))
      (F' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) y :=
    hF.comp_hasFDerivAt y (hasFDerivAt_apply 1 y)
  have h0 : HasFDerivAt (fun z : Fin 4 → ℝ => G (z 0))
      (G' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) y :=
    hG.comp_hasFDerivAt y (hasFDerivAt_apply 0 y)
  have h := h1.mul h0
  rw [partialDeriv]
  change fderiv ℝ ((fun z => F (z 1)) * fun z => G (z 0)) y _ = _
  rw [h.fderiv]
  fin_cases c <;> simp [mul_comm]

/-- The Christoffel symbols `(Γ_c)^a_b`. -/
noncomputable def wallSymbols (K : ℝ) (n : ℝ → ℝ) (y : Fin 4 → ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  let q := deriv n (y 1) / n (y 1)
  let m := n (y 1) * deriv n (y 1)
  let E := exp (K * y 0) ^ 2
  ![!![0, q, 0, 0; m, 0, 0, 0; 0, 0, K, 0; 0, 0, 0, K],
    !![q, 0, 0, 0; 0, 0, 0, 0; 0, 0, q, 0; 0, 0, 0, q],
    !![0, 0, K * E, 0; 0, 0, -(m * E), 0; K, q, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, K * E; 0, 0, 0, -(m * E); 0, 0, 0, 0; K, q, 0, 0]]

theorem christoffel_wallMetric (hn : ContDiff ℝ ∞ n) (hy : y ∈ wallDomain n) (c : Fin 4) :
    (wallMetric K n hn).christoffel y c = wallSymbols K n y c := by
  have hn0 : n (y 1) ≠ 0 := hy
  have he : exp (K * y 0) ≠ 0 := exp_ne_zero _
  have hdn : HasDerivAt n (deriv n (y 1)) (y 1) := (hn.differentiable (by simp) (y 1)).hasDerivAt
  have hE : HasDerivAt (fun t => exp (K * t) ^ 2) (2 * K * exp (K * y 0) ^ 2) (y 0) := by
    refine ((((hasDerivAt_id (y 0)).const_mul K).exp).fun_pow 2).congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  have hd : ∀ c a : Fin 4, partialDeriv c (wallDiagonal K n a) y
      = ![if c = 1 then 2 * n (y 1) * deriv n (y 1) else 0, 0,
          if c = 1 then -(2 * n (y 1) * deriv n (y 1)) * exp (K * y 0) ^ 2
            else if c = 0 then -(n (y 1) ^ 2) * (2 * K * exp (K * y 0) ^ 2) else 0,
          if c = 1 then -(2 * n (y 1) * deriv n (y 1)) * exp (K * y 0) ^ 2
            else if c = 0 then -(n (y 1) ^ 2) * (2 * K * exp (K * y 0) ^ 2) else 0] a := by
    intro c a
    have h0 := partialDeriv_split (y := y) (F := fun x => n x ^ 2) (G := fun _ => 1)
      (hdn.fun_pow 2) (hasDerivAt_const _ _) c
    have h2 := partialDeriv_split (y := y) (F := fun x => -(n x ^ 2))
      (G := fun t => exp (K * t) ^ 2) (hdn.fun_pow 2).fun_neg hE c
    have e2 : (fun z : Fin 4 → ℝ => -(n (z 1) * exp (K * z 0)) ^ 2)
        = fun z => -(n (z 1) ^ 2) * exp (K * z 0) ^ 2 := funext fun z => by ring
    fin_cases a
    · change partialDeriv c (fun z => n (z 1) ^ 2) y = _
      simp only [mul_one] at h0
      rw [h0]
      fin_cases c <;> simp
    · change partialDeriv c (fun _ => (-1 : ℝ)) y = _
      simp
    · change partialDeriv c (fun z => -(n (z 1) * exp (K * z 0)) ^ 2) y = _
      rw [e2, h2]
      simp
    · change partialDeriv c (fun z => -(n (z 1) * exp (K * z 0)) ^ 2) y = _
      rw [e2, h2]
      simp
  ext a e
  rw [wallMetric, ChartMetric.christoffel_ofDiagonal hy]
  simp only [hd]
  fin_cases c <;> fin_cases a <;> fin_cases e <;>
    simp [wallSymbols, wallDiagonal] <;> field_simp

/-- The derivatives `∂_c (Γ_d)` of the Christoffel symbols. -/
private noncomputable def wallSymbolsDeriv (K : ℝ) (n : ℝ → ℝ) (y : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun c d =>
  let q' := (deriv (deriv n) (y 1) * n (y 1) - deriv n (y 1) * deriv n (y 1)) / n (y 1) ^ 2
  let m' := deriv n (y 1) * deriv n (y 1) + n (y 1) * deriv (deriv n) (y 1)
  let E := exp (K * y 0) ^ 2
  let E' := 2 * K * exp (K * y 0) ^ 2
  let m := n (y 1) * deriv n (y 1)
  if c = 1 then
    ![!![0, q', 0, 0; m', 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
      !![q', 0, 0, 0; 0, 0, 0, 0; 0, 0, q', 0; 0, 0, 0, q'],
      !![0, 0, 0, 0; 0, 0, -(m' * E), 0; 0, q', 0, 0; 0, 0, 0, 0],
      !![0, 0, 0, 0; 0, 0, 0, -(m' * E); 0, 0, 0, 0; 0, q', 0, 0]] d
  else if c = 0 then
    ![0, 0, !![0, 0, K * E', 0; 0, 0, -(m * E'), 0; 0, 0, 0, 0; 0, 0, 0, 0],
      !![0, 0, 0, K * E'; 0, 0, 0, -(m * E'); 0, 0, 0, 0; 0, 0, 0, 0]] d
  else 0

/-- The matrix derivatives of the Christoffel symbols. -/
private theorem matrixDeriv_christoffel_wallMetric (hn : ContDiff ℝ ∞ n) (hy : y ∈ wallDomain n)
    (c d : Fin 4) :
    matrixDeriv c (fun z => (wallMetric K n hn).christoffel z d) y
      = wallSymbolsDeriv K n y c d := by
  have hn0 : n (y 1) ≠ 0 := hy
  have he : exp (K * y 0) ≠ 0 := exp_ne_zero _
  have h1 : HasDerivAt n (deriv n (y 1)) (y 1) := (hn.differentiable (by simp) (y 1)).hasDerivAt
  have h2 : HasDerivAt (deriv n) (deriv (deriv n) (y 1)) (y 1) :=
    ((contDiff_infty_iff_deriv.1 hn).2.differentiable (by simp) (y 1)).hasDerivAt
  have hΓ : ∀ d, (fun z => (wallMetric K n hn).christoffel z d)
      =ᶠ[𝓝 y] fun z => wallSymbols K n z d := fun d =>
    Filter.eventuallyEq_of_mem ((isOpen_wallDomain hn.continuous).mem_nhds hy)
      fun z hz => christoffel_wallMetric hn hz d
  have hE : HasDerivAt (fun t => exp (K * t) ^ 2) (2 * K * exp (K * y 0) ^ 2) (y 0) := by
    refine ((((hasDerivAt_id (y 0)).const_mul K).exp).fun_pow 2).congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  -- the derivatives of the functions that occur
  have hq : ∀ c, partialDeriv c (fun z => deriv n (z 1) / n (z 1)) y
      = if c = 1 then (deriv (deriv n) (y 1) * n (y 1) - deriv n (y 1) * deriv n (y 1))
          / n (y 1) ^ 2 else 0 := fun c => by
    have h := partialDeriv_split (y := y) (F := fun x => deriv n x / n x) (G := fun _ => 1)
      (h2.fun_div h1 hn0) (hasDerivAt_const _ _) c
    simpa using h
  have hm : ∀ c, partialDeriv c (fun z => n (z 1) * deriv n (z 1)) y
      = if c = 1 then deriv n (y 1) * deriv n (y 1) + n (y 1) * deriv (deriv n) (y 1) else 0 :=
    fun c => by
      have h := partialDeriv_split (y := y) (F := fun x => n x * deriv n x) (G := fun _ => 1)
        (h1.mul h2) (hasDerivAt_const _ _) c
      simpa using h
  have hKE : ∀ c, partialDeriv c (fun z => K * exp (K * z 0) ^ 2) y
      = if c = 0 then K * (2 * K * exp (K * y 0) ^ 2) else 0 := fun c => by
    have h := partialDeriv_split (y := y) (F := fun _ => 1) (G := fun t => K * exp (K * t) ^ 2)
      (hasDerivAt_const _ _) (hE.const_mul K) c
    simp only [one_mul, zero_mul] at h
    rw [h]
    fin_cases c <;> simp
  have hmE : ∀ c, partialDeriv c (fun z => -(n (z 1) * deriv n (z 1) * exp (K * z 0) ^ 2)) y
      = if c = 1 then -((deriv n (y 1) * deriv n (y 1) + n (y 1) * deriv (deriv n) (y 1))
            * exp (K * y 0) ^ 2)
        else if c = 0 then -(n (y 1) * deriv n (y 1) * (2 * K * exp (K * y 0) ^ 2)) else 0 :=
    fun c => by
      have h := partialDeriv_split (y := y) (F := fun x => -(n x * deriv n x))
        (G := fun t => exp (K * t) ^ 2) (h1.mul h2).neg hE c
      simp only [neg_mul] at h
      exact h
  ext a e
  rw [matrixDeriv_apply]
  have hev : (fun z => (wallMetric K n hn).christoffel z d a e)
      =ᶠ[𝓝 y] fun z => wallSymbols K n z d a e :=
    (hΓ d).mono fun z hz => by
      dsimp only at hz ⊢
      rw [hz]
  rw [partialDeriv, hev.fderiv_eq, ← partialDeriv]
  fin_cases d <;> fin_cases a <;> fin_cases e <;>
    simp only [wallSymbols, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.cons_val_fin_one, partialDeriv_const, hq, hm, hKE, hmE,
      wallSymbolsDeriv] <;>
    fin_cases c <;> simp

/-- The Ricci tensor of the metric of a wall. -/
private theorem ricci_wallMetric (hn : ContDiff ℝ ∞ n) (hy : y ∈ wallDomain n) :
    (wallMetric K n hn).ricci y = Matrix.diagonal
    ![n (y 1) * deriv (deriv n) (y 1) + 2 * deriv n (y 1) ^ 2 - 2 * K ^ 2,
      -(3 * deriv (deriv n) (y 1) / n (y 1)),
      -((n (y 1) * deriv (deriv n) (y 1) + 2 * deriv n (y 1) ^ 2 - 2 * K ^ 2)
        * exp (K * y 0) ^ 2),
      -((n (y 1) * deriv (deriv n) (y 1) + 2 * deriv n (y 1) ^ 2 - 2 * K ^ 2)
        * exp (K * y 0) ^ 2)] := by
  have hn0 : n (y 1) ≠ 0 := hy
  have he : exp (K * y 0) ≠ 0 := exp_ne_zero _
  have hR : ∀ c d, (wallMetric K n hn).riemann y c d
      = wallSymbolsDeriv K n y c d - wallSymbolsDeriv K n y d c
        + wallSymbols K n y c * wallSymbols K n y d
        - wallSymbols K n y d * wallSymbols K n y c := fun c d => by
    rw [ChartMetric.riemann, matrixDeriv_christoffel_wallMetric,
      matrixDeriv_christoffel_wallMetric, christoffel_wallMetric hn hy,
      christoffel_wallMetric hn hy]
    all_goals exact hy
  ext i j
  simp only [ChartMetric.ricci, Matrix.of_apply, hR, Fin.sum_univ_four, Matrix.add_apply,
    Matrix.sub_apply, Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [wallSymbolsDeriv, wallSymbols] <;> field_simp <;> ring

/-- **The Einstein tensor of the metric of a wall**, with lower indices `g_aa G^a_a`. -/
theorem einstein_wallMetric (hn : ContDiff ℝ ∞ n) (hy : y ∈ wallDomain n) :
    (wallMetric K n hn).einstein y
      = Matrix.diagonal fun a => wallDiagonal K n a y
        * ![-(2 * deriv (deriv n) (y 1) / n (y 1) + (deriv n (y 1) ^ 2 - K ^ 2) / n (y 1) ^ 2),
            -(3 * (deriv n (y 1) ^ 2 - K ^ 2) / n (y 1) ^ 2),
            -(2 * deriv (deriv n) (y 1) / n (y 1) + (deriv n (y 1) ^ 2 - K ^ 2) / n (y 1) ^ 2),
            -(2 * deriv (deriv n) (y 1) / n (y 1) + (deriv n (y 1) ^ 2 - K ^ 2) / n (y 1) ^ 2)]
          a := by
  have hn0 : n (y 1) ≠ 0 := hy
  have hS : (wallMetric K n hn).scalarCurvature y
      = 6 * deriv (deriv n) (y 1) / n (y 1) + 6 * (deriv n (y 1) ^ 2 - K ^ 2) / n (y 1) ^ 2 := by
    have hinv : (wallMetric K n hn).inverse y
        = Matrix.diagonal fun a => (wallDiagonal K n a y)⁻¹ := ChartMetric.inverse_ofDiagonal hy
    rw [ChartMetric.scalarCurvature, ricci_wallMetric hn hy, hinv, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_four]
    simp [wallDiagonal]
    field_simp
    ring
  have hg : (wallMetric K n hn).toFun y = Matrix.diagonal fun a => wallDiagonal K n a y := rfl
  rw [ChartMetric.einstein, hS, ricci_wallMetric hn hy, hg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wallDiagonal] <;> field_simp <;> ring

/-- **Vacuum on both sides of the wall**: the profiles `n = 1 - s K x` with `s = ±1` give
`G = 0`. -/
theorem einstein_wallMetric_vacuum {s : ℝ} (hs : s ^ 2 = 1)
    (hn : ContDiff ℝ ∞ fun x : ℝ => 1 - s * K * x) (hy : 1 - s * K * y 1 ≠ 0) :
    (wallMetric K (fun x => 1 - s * K * x) hn).einstein y = 0 := by
  have h1 : deriv (fun x : ℝ => 1 - s * K * x) = fun _ => -(s * K) := funext fun x => by
    refine (((hasDerivAt_id x).const_mul (s * K)).const_sub 1).deriv.trans ?_
    rw [mul_one]
  have h : (s * K) ^ 2 - K ^ 2 = 0 := by
    rw [mul_pow, hs, one_mul, sub_self]
  have hy' : y ∈ wallDomain fun x => 1 - s * K * x := hy
  rw [einstein_wallMetric hn hy', h1, ← diagonal_zero]
  refine congrArg diagonal (funext fun a => ?_)
  fin_cases a <;> simp [h]

/-- Across a wall of half width `d`, the energy density is a total derivative, which gives
`4K/(1 - K d)`, and a bounded remainder. -/
private theorem integral_wall_energy_eq {d : ℝ} {p : ℝ → ℝ} (hd0 : 0 < d) (hp : ContDiff ℝ 2 p)
    (hpos : 0 < 1 - K * d) (hval : p d = 1 - K * d ∧ p (-d) = 1 - K * d)
    (hder : deriv p d = -K ∧ deriv p (-d) = K)
    (hbound : ∀ x ∈ Icc (-d) d, 1 - K * d ≤ p x) :
    ∫ x in (-d)..d, -(2 * deriv (deriv p) x / p x + (deriv p x ^ 2 - K ^ 2) / p x ^ 2)
      = 4 * K / (1 - K * d) + ∫ x in (-d)..d, (K ^ 2 - 3 * deriv p x ^ 2) / p x ^ 2 := by
  have hle : -d ≤ d := by linarith
  have hne : ∀ x ∈ uIcc (-d) d, p x ≠ 0 := fun x hx => by
    rw [uIcc_of_le hle] at hx
    exact (lt_of_lt_of_le hpos (hbound x hx)).ne'
  have hp1 : ContDiff ℝ 1 (deriv p) := hp.deriv'
  have hc0 := hp.continuous
  have hc1 := hp1.continuous
  have hc2 := hp1.continuous_deriv le_rfl
  have hF : ∀ x ∈ uIcc (-d) d, HasDerivAt (fun x => -2 * (deriv p x / p x))
      (-(2 * deriv (deriv p) x / p x) + 2 * deriv p x ^ 2 / p x ^ 2) x := by
    intro x hx
    have h := (((hp1.differentiable one_ne_zero x).hasDerivAt).fun_div
      ((hp.differentiable two_ne_zero x).hasDerivAt) (hne x hx)).const_mul (-2)
    refine h.congr_deriv ?_
    have := hne x hx
    field_simp
    ring
  have hi1 : IntervalIntegrable
      (fun x => -(2 * deriv (deriv p) x / p x) + 2 * deriv p x ^ 2 / p x ^ 2) volume (-d) d :=
    ((((continuousOn_const.mul hc2.continuousOn).div hc0.continuousOn hne).neg).add
      ((continuousOn_const.mul (hc1.pow 2).continuousOn).div (hc0.pow 2).continuousOn
        fun x hx => pow_ne_zero 2 (hne x hx))).intervalIntegrable
  have hi2 : IntervalIntegrable (fun x => (K ^ 2 - 3 * deriv p x ^ 2) / p x ^ 2) volume (-d) d :=
    ((continuousOn_const.sub (continuousOn_const.mul (hc1.pow 2).continuousOn)).div
      (hc0.pow 2).continuousOn fun x hx => pow_ne_zero 2 (hne x hx)).intervalIntegrable
  have e : ∫ x in (-d)..d, -(2 * deriv (deriv p) x / p x + (deriv p x ^ 2 - K ^ 2) / p x ^ 2)
      = ∫ x in (-d)..d, (-(2 * deriv (deriv p) x / p x) + 2 * deriv p x ^ 2 / p x ^ 2)
        + (K ^ 2 - 3 * deriv p x ^ 2) / p x ^ 2 :=
    intervalIntegral.integral_congr fun x _ => by ring
  rw [e, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF hi1, hder.1, hder.2, hval.1, hval.2]
  ring

/-- The remainder is small if the wall is thin. -/
private theorem norm_integral_wall_remainder_le {d : ℝ} {p : ℝ → ℝ} (hd0 : 0 < d)
    (hpos : 1 / 2 ≤ 1 - K * d)
    (hbound : ∀ x ∈ Icc (-d) d, |deriv p x| ≤ K ∧ 1 - K * d ≤ p x) :
    ‖∫ x in (-d)..d, (K ^ 2 - 3 * deriv p x ^ 2) / p x ^ 2‖ ≤ 16 * K ^ 2 * (2 * d) := by
  have hle : -d ≤ d := by linarith
  have h : ∀ x ∈ uIoc (-d) d, ‖(K ^ 2 - 3 * deriv p x ^ 2) / p x ^ 2‖ ≤ 16 * K ^ 2 := by
    intro x hx
    rw [uIoc_of_le hle] at hx
    obtain ⟨h1, h2⟩ := hbound x (Ioc_subset_Icc_self hx)
    have h3 : 1 / 2 ≤ p x := hpos.trans h2
    have h4 : deriv p x ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h5 : |K ^ 2 - 3 * deriv p x ^ 2| ≤ 4 * K ^ 2 := by
      have hK2 : 0 ≤ K ^ 2 := sq_nonneg _
      have hd2 : 0 ≤ deriv p x ^ 2 := sq_nonneg _
      rw [abs_le]
      constructor <;> linarith
    have h6 : 1 / 4 ≤ p x ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (p x)), div_le_iff₀ (by linarith)]
    have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 16 * K ^ 2)
    linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const h).trans_eq ?_
  rw [abs_of_nonneg (by linarith)]
  ring

/-- **The surface energy of the wall** is `4K/κ`: for smooth profiles that replace the kink of
`1 - K|x|` over `-d_i ≤ x ≤ d_i`, with `d_i → 0`, the integral of `G^t_t` across the wall tends to
`4K`. -/
theorem tendsto_wall_energy {ι : Type*} {l : Filter ι} {d : ι → ℝ} {p : ι → ℝ → ℝ}
    (hd : Tendsto d l (𝓝 0)) (hd0 : ∀ i, 0 < d i) (hp : ∀ i, ContDiff ℝ 2 (p i))
    (hval : ∀ i, p i (d i) = 1 - K * d i ∧ p i (-d i) = 1 - K * d i)
    (hder : ∀ i, deriv (p i) (d i) = -K ∧ deriv (p i) (-d i) = K)
    (hbound : ∀ i, ∀ x ∈ Icc (-d i) (d i), |deriv (p i) x| ≤ K ∧ 1 - K * d i ≤ p i x) :
    Tendsto (fun i => ∫ x in (-d i)..(d i),
        -(2 * deriv (deriv (p i)) x / p i x + (deriv (p i) x ^ 2 - K ^ 2) / p i x ^ 2))
      l (𝓝 (4 * K)) := by
  have hKd : Tendsto (fun i => 1 - K * d i) l (𝓝 1) := by
    have h := (hd.const_mul K).const_sub 1
    rwa [mul_zero, sub_zero] at h
  have hpos : ∀ᶠ i in l, 1 / 2 < 1 - K * d i := hKd.eventually_const_lt (by norm_num)
  -- the total derivative and the remainder
  set R := fun i => ∫ x in (-d i)..(d i), (K ^ 2 - 3 * deriv (p i) x ^ 2) / p i x ^ 2 with hR
  have heq : ∀ᶠ i in l, ∫ x in (-d i)..(d i),
        -(2 * deriv (deriv (p i)) x / p i x + (deriv (p i) x ^ 2 - K ^ 2) / p i x ^ 2)
      = 4 * K / (1 - K * d i) + R i := by
    filter_upwards [hpos] with i hi
    exact integral_wall_energy_eq (hd0 i) (hp i) (by linarith) (hval i) (hder i)
      fun x hx => (hbound i x hx).2
  have hR0 : Tendsto R l (𝓝 0) := by
    have hb : Tendsto (fun i => 16 * K ^ 2 * (2 * d i)) l (𝓝 0) := by
      have h := (hd.const_mul 2).const_mul (16 * K ^ 2)
      rwa [mul_zero, mul_zero] at h
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hpos] with i hi
    exact norm_integral_wall_remainder_le (hd0 i) hi.le (hbound i)
  have hlim : Tendsto (fun i => 4 * K / (1 - K * d i) + R i) l (𝓝 (4 * K)) := by
    have h := (tendsto_const_nhds (x := 4 * K) (f := l)).div hKd one_ne_zero
    have h' := h.add hR0
    rwa [div_one, add_zero] at h'
  exact hlim.congr' (heq.mono fun i hi => hi.symm)

/-- The profiles `1 - K (x²/d + d)/2` satisfy the conditions of `tendsto_wall_energy`. -/
theorem wall_profile_example {d : ℝ} (hK : 0 ≤ K) (hd : 0 < d) :
    let p := fun x : ℝ => 1 - K * (x ^ 2 / d + d) / 2
    (p d = 1 - K * d ∧ p (-d) = 1 - K * d) ∧ (deriv p d = -K ∧ deriv p (-d) = K) ∧
      ∀ x ∈ Icc (-d) d, |deriv p x| ≤ K ∧ 1 - K * d ≤ p x := by
  intro p
  have hp : ∀ x, deriv p x = -(K * x / d) := fun x => by
    refine ((((((hasDerivAt_pow 2 x).div_const d).add_const d).const_mul K).div_const
      2).const_sub 1).deriv.trans ?_
    push_cast
    ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · simp only [p]
    field_simp
    ring
  · simp only [p]
    field_simp
    ring
  · rw [hp]
    field_simp
  · rw [hp]
    field_simp
  · have h : |x| ≤ d := abs_le.2 hx
    rw [hp, abs_neg, abs_div, abs_mul, abs_of_nonneg hK, abs_of_pos hd, div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left h hK
  · have h : x ^ 2 / d ≤ d := by
      rw [div_le_iff₀ hd, ← sq]
      exact sq_le_sq' hx.1 hx.2
    have h' := mul_le_mul_of_nonneg_left h hK
    simp only [p]
    linarith

/-- **A domain wall repels**: a free body that is momentarily at rest at a point with `x > 0` (or
`x < 0`) has the acceleration `x'' = -n n' t'²`, which for `n = 1 - s K x` is
`s K n t'²`. For `K > 0` and where `n = 1 - s K x > 0` this points away from the wall, for `s = 1`
on the side `x > 0` and for `s = -1` on the side `x < 0`. -/
theorem acceleration_at_rest_wall {s : ℝ} (hn : ContDiff ℝ ∞ fun x : ℝ => 1 - s * K * x)
    {γ : ℝ → Fin 4 → ℝ} (h : IsGeodesic (wallMetric K (fun x => 1 - s * K * x) hn) γ) {τ : ℝ}
    (hrest : ∀ i, i ≠ 0 → deriv γ τ i = 0) :
    HasDerivAt (fun τ => deriv γ τ 1)
      (s * K * (1 - s * K * γ τ 1) * deriv γ τ 0 ^ 2) τ := by
  have h1 : deriv (fun x : ℝ => 1 - s * K * x) = fun _ => -(s * K) := funext fun x => by
    refine (((hasDerivAt_id x).const_mul (s * K)).const_sub 1).deriv.trans ?_
    rw [mul_one]
  have hdom : γ τ ∈ wallDomain fun x => 1 - s * K * x := h.mem_domain τ
  refine (hasDerivAt_pi.1 (h.equation τ) 1).congr_deriv ?_
  have h2 := hrest 1 one_ne_zero
  have h3 := hrest 2 (by decide)
  have h4 := hrest 3 (by decide)
  simp [geodesicTerm, christoffel_wallMetric hn hdom, Fin.sum_univ_four,
    dotProduct, wallSymbols, h1, h2, h3, h4]
  ring

end PhysicsMath.Relativity.CosmicStrings
