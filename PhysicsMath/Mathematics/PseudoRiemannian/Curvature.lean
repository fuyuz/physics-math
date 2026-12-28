module

public import PhysicsMath.Mathematics.PseudoRiemannian.CovariantDerivative

/-!
# The Riemann curvature tensor

Pure geometry; no physical assumption is used.

## Sign convention
The Riemann tensor is defined by

`∇_c ∇_d V^a - ∇_d ∇_c V^a = R^a_{bcd} V^b`,

so that `R^a_{bcd} = ∂_c Γ^a_{db} - ∂_d Γ^a_{cb} + Γ^a_{ce} Γ^e_{db} - Γ^a_{de} Γ^e_{cb}`. The Ricci
tensor (`Ricci.lean`) is `R_bd = R^a_{bad}`. These are the conventions of Misner, Thorne and Wheeler
and of Wald, and of Landau and Lifshitz.

`riemann g x c d` is the matrix with entries `(a, b)` equal to `R^a_{bcd}`.

## Main definitions
- `riemann`, `riemannLower` (`R_abcd`), `covDerivRiemann` (`∇_e R^a_{bcd}`)

## Main results
- `commutator_covDerivVec`: the commutator of covariant derivatives
- `riemann_antisymm`, `riemannLower_antisymm_left`, `riemannLower_pair_symm`: the symmetries
- `first_bianchi`, `second_bianchi`: the Bianchi identities

## References
- R. M. Wald, *General Relativity*, §3.2
- C. W. Misner, K. S. Thorne, J. A. Wheeler, *Gravitation*, §13
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter

namespace PhysicsMath.Mathematics.PseudoRiemannian

namespace ChartMetric

variable {n : ℕ} (g : ChartMetric n) {x : Fin n → ℝ} {V : (Fin n → ℝ) → Fin n → ℝ}

/-- The **Riemann tensor** `R^a_{bcd}`, as the matrix `(R_cd)^a_b`:
`R_cd = ∂_c Γ_d - ∂_d Γ_c + Γ_c Γ_d - Γ_d Γ_c`. -/
noncomputable def riemann (x : Fin n → ℝ) (c d : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  matrixDeriv c (fun y => g.christoffel y d) x - matrixDeriv d (fun y => g.christoffel y c) x
    + g.christoffel x c * g.christoffel x d - g.christoffel x d * g.christoffel x c

/-- The Riemann tensor with all indices down, `R_abcd = g_ae R^e_{bcd}`. -/
noncomputable def riemannLower (x : Fin n → ℝ) (a b c d : Fin n) : ℝ :=
  (g.toFun x * g.riemann x c d) a b

/-- The second covariant derivative `∇_c ∇_d V^a` of a vector field. -/
noncomputable def covDerivVec₂ (V : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (c d : Fin n) :
    Fin n → ℝ :=
  fun a => g.covDerivMixed (g.gradVec V) x c a d

private theorem covDerivVec₂_eq (hx : x ∈ g.domain) (hV : SmoothVecAt V x) (c d : Fin n) :
    g.covDerivVec₂ V x c d
      = vecDeriv c (vecDeriv d V) x
        + matrixDeriv c (fun y => g.christoffel y d) x *ᵥ V x
        + g.christoffel x d *ᵥ vecDeriv c V x
        + g.christoffel x c *ᵥ g.covDerivVec V x d
        - ∑ e, g.christoffel x c e d • g.covDerivVec V x e := by
  have h1 : vecDeriv c (fun y => g.covDerivVec V y d) x
      = vecDeriv c (vecDeriv d V) x
        + (matrixDeriv c (fun y => g.christoffel y d) x *ᵥ V x
          + g.christoffel x d *ᵥ vecDeriv c V x) := by
    have hΓ := g.smooth_christoffel hx d
    rw [← vecDeriv_mulVec hΓ hV]
    ext a
    exact partialDeriv_add (differentiableAt_of_smooth (hV.vecDeriv a))
      (differentiableAt_of_smooth (hΓ.mulVec hV a))
  ext a
  have h1a := congrFun h1 a
  have h2 : (g.christoffel x c * g.gradVec V x) a d
      = (g.christoffel x c *ᵥ g.covDerivVec V x d) a := rfl
  have h3 : (g.gradVec V x * g.christoffel x c) a d
      = ∑ e, g.christoffel x c e d * g.covDerivVec V x e a := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun e _ => mul_comm _ _
  have h4 : matrixDeriv c (g.gradVec V) x a d
      = vecDeriv c (fun y => g.covDerivVec V y d) x a := rfl
  simp only [covDerivVec₂, covDerivMixed, Matrix.sub_apply, Matrix.add_apply, h2, h3, h4, h1a,
    Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The Riemann tensor is the commutator of covariant derivatives**:
`∇_c ∇_d V^a - ∇_d ∇_c V^a = R^a_{bcd} V^b`. -/
theorem commutator_covDerivVec (hx : x ∈ g.domain) (hV : SmoothVecAt V x) (c d : Fin n) :
    g.covDerivVec₂ V x c d - g.covDerivVec₂ V x d c = g.riemann x c d *ᵥ V x := by
  have hdd : vecDeriv c (vecDeriv d V) x = vecDeriv d (vecDeriv c V) x :=
    funext fun a => partialDeriv_comm_of_contDiffAt (contDiffAt_infty.1 (hV a) 2) c d
  have hΓ : ∑ e, g.christoffel x c e d • g.covDerivVec V x e
      = ∑ e, g.christoffel x d e c • g.covDerivVec V x e :=
    Finset.sum_congr rfl fun e _ => by rw [g.christoffel_symm hx]
  rw [g.covDerivVec₂_eq hx hV, g.covDerivVec₂_eq hx hV, hdd, hΓ]
  simp only [riemann, covDerivVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_mulVec]
  abel

/-! ### Symmetries -/

/-- `R^a_{bcd} = -R^a_{bdc}`. -/
theorem riemann_antisymm (x : Fin n → ℝ) (c d : Fin n) : g.riemann x c d = -g.riemann x d c := by
  simp only [riemann]
  abel

@[simp]
theorem riemann_self (x : Fin n → ℝ) (c : Fin n) : g.riemann x c c = 0 := by
  simp only [riemann]
  abel

/-- **First Bianchi identity** `R^a_{bcd} + R^a_{cdb} + R^a_{dbc} = 0`. -/
theorem first_bianchi (hx : x ∈ g.domain) (a b c d : Fin n) :
    g.riemann x c d a b + g.riemann x d b a c + g.riemann x b c a d = 0 := by
  have hd : ∀ i j k : Fin n, matrixDeriv i (fun y => g.christoffel y j) x a k
      = matrixDeriv i (fun y => g.christoffel y k) x a j := fun i j k =>
    partialDeriv_congr ((g.eventually_mem hx).mono fun y hy => g.christoffel_symm hy j a k)
  have hm : ∀ i j k : Fin n, (g.christoffel x i * g.christoffel x j) a k
      = (g.christoffel x i * g.christoffel x k) a j := fun i j k => by
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun e _ => by rw [g.christoffel_symm hx j e k]
  simp only [riemann, Matrix.sub_apply, Matrix.add_apply]
  rw [hd c d b, hd d b c, hd b c d, hm c d b, hm d b c, hm b c d]
  ring

/-- `g R_cd` is antisymmetric: the matrix form of `R_abcd = -R_bacd`. -/
theorem transpose_metric_mul_riemann (hx : x ∈ g.domain) (c d : Fin n) :
    (g.toFun x * g.riemann x c d)ᵀ = -(g.toFun x * g.riemann x c d) := by
  have hdg : ∀ i j : Fin n, matrixDeriv i (matrixDeriv j g.toFun) x
      = (matrixDeriv i (fun y => g.christoffel y j) x)ᵀ * g.toFun x
        + (g.christoffel x j)ᵀ
          * ((g.christoffel x i)ᵀ * g.toFun x + g.toFun x * g.christoffel x i)
        + (((g.christoffel x i)ᵀ * g.toFun x + g.toFun x * g.christoffel x i)
          * g.christoffel x j
        + g.toFun x * matrixDeriv i (fun y => g.christoffel y j) x) := fun i j => by
    have hg := g.smooth x hx
    have hΓ := g.smooth_christoffel hx j
    have h : matrixDeriv j g.toFun =ᶠ[𝓝 x] fun y =>
        (g.christoffel y j)ᵀ * g.toFun y + g.toFun y * g.christoffel y j :=
      (g.eventually_mem hx).mono fun y hy => g.matrixDeriv_metric hy j
    rw [matrixDeriv_congr h, matrixDeriv_add (hΓ.transpose.mul hg) (hg.mul hΓ),
      matrixDeriv_mul hΓ.transpose hg, matrixDeriv_mul hg hΓ, matrixDeriv_transpose,
      g.matrixDeriv_metric hx]
  have h := matrixDeriv_comm (g.smooth x hx) c d
  rw [hdg, hdg, ← sub_eq_zero] at h
  rw [eq_neg_iff_add_eq_zero, ← h]
  simp only [riemann, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_sub,
    g.transpose_eq hx]
  noncomm_ring

/-- `R_abcd = -R_bacd`. -/
theorem riemannLower_antisymm_left (hx : x ∈ g.domain) (a b c d : Fin n) :
    g.riemannLower x a b c d = -g.riemannLower x b a c d :=
  congrFun (congrFun (g.transpose_metric_mul_riemann hx c d) b) a

/-- `R_abcd = -R_abdc`. -/
theorem riemannLower_antisymm_right (x : Fin n → ℝ) (a b c d : Fin n) :
    g.riemannLower x a b c d = -g.riemannLower x a b d c := by
  simp [riemannLower, g.riemann_antisymm x c d]

/-- The first Bianchi identity with all indices down. -/
theorem riemannLower_first_bianchi (hx : x ∈ g.domain) (a b c d : Fin n) :
    g.riemannLower x a b c d + g.riemannLower x a c d b + g.riemannLower x a d b c = 0 := by
  simp only [riemannLower, Matrix.mul_apply, ← Finset.sum_add_distrib, ← mul_add,
    g.first_bianchi hx, mul_zero, Finset.sum_const_zero]

/-- **Pair symmetry** `R_abcd = R_cdab`. -/
theorem riemannLower_pair_symm (hx : x ∈ g.domain) (a b c d : Fin n) :
    g.riemannLower x a b c d = g.riemannLower x c d a b := by
  have B := g.riemannLower_first_bianchi hx
  have L := g.riemannLower_antisymm_left hx
  have R := g.riemannLower_antisymm_right x
  linarith [B a b c d, B b c d a, B c d a b, B d a b c, L a b c d, L a c d b, L a d b c,
    L b c d a, L b d a c, L c d a b, R a b c d, R a c d b, R a d b c, R b a c d, R b c d a,
    R b d a c, R c a d b, R c b d a, R c d a b, R d a b c, R d b c a, R d c a b,
    L b a c d, L c a d b, L d a b c, L c b d a, L d b a c, L d c a b]

/-! ### The second Bianchi identity -/

/-- The covariant derivative `∇_e R^a_{bcd}` of the Riemann tensor, as a matrix in `(a, b)`. -/
noncomputable def covDerivRiemann (x : Fin n → ℝ) (e c d : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  matrixDeriv e (fun y => g.riemann y c d) x
    + g.christoffel x e * g.riemann x c d - g.riemann x c d * g.christoffel x e
    - ∑ f, g.christoffel x e f c • g.riemann x f d
    - ∑ f, g.christoffel x e f d • g.riemann x c f

theorem smooth_riemann (hx : x ∈ g.domain) (c d : Fin n) :
    SmoothMatrixAt (fun y => g.riemann y c d) x := by
  have hΓ := g.smooth_christoffel hx
  exact (((hΓ d).matrixDeriv.sub (hΓ c).matrixDeriv).add ((hΓ c).mul (hΓ d))).sub
    ((hΓ d).mul (hΓ c))

private theorem matrixDeriv_riemann (hx : x ∈ g.domain) (e c d : Fin n) :
    matrixDeriv e (fun y => g.riemann y c d) x
      = matrixDeriv e (matrixDeriv c fun y => g.christoffel y d) x
        - matrixDeriv e (matrixDeriv d fun y => g.christoffel y c) x
        + (matrixDeriv e (fun y => g.christoffel y c) x * g.christoffel x d
          + g.christoffel x c * matrixDeriv e (fun y => g.christoffel y d) x)
        - (matrixDeriv e (fun y => g.christoffel y d) x * g.christoffel x c
          + g.christoffel x d * matrixDeriv e (fun y => g.christoffel y c) x) := by
  have hΓ := g.smooth_christoffel hx
  have h1 : SmoothMatrixAt (matrixDeriv c fun y => g.christoffel y d) x := (hΓ d).matrixDeriv
  have h2 : SmoothMatrixAt (matrixDeriv d fun y => g.christoffel y c) x := (hΓ c).matrixDeriv
  unfold riemann
  rw [matrixDeriv_sub ((h1.sub h2).add ((hΓ c).mul (hΓ d))) ((hΓ d).mul (hΓ c)),
    matrixDeriv_add (h1.sub h2) ((hΓ c).mul (hΓ d)), matrixDeriv_sub h1 h2,
    matrixDeriv_mul (hΓ c) (hΓ d), matrixDeriv_mul (hΓ d) (hΓ c)]

/-- **Second Bianchi identity** `∇_e R^a_{bcd} + ∇_c R^a_{bde} + ∇_d R^a_{bec} = 0`. -/
theorem second_bianchi (hx : x ∈ g.domain) (e c d : Fin n) :
    g.covDerivRiemann x e c d + g.covDerivRiemann x c d e + g.covDerivRiemann x d e c = 0 := by
  have hsum : ∀ i j k : Fin n, ∑ f, g.christoffel x i f j • g.riemann x f k
      = -∑ f, g.christoffel x j f i • g.riemann x k f := fun i j k => by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [g.christoffel_symm hx i f j, g.riemann_antisymm x f k, smul_neg]
  have hcomm : ∀ i j k : Fin n, matrixDeriv i (matrixDeriv j fun y => g.christoffel y k) x
      = matrixDeriv j (matrixDeriv i fun y => g.christoffel y k) x := fun i j k =>
    matrixDeriv_comm (g.smooth_christoffel hx k) i j
  simp only [covDerivRiemann]
  rw [hsum e c d, hsum c d e, hsum d e c, g.matrixDeriv_riemann hx, g.matrixDeriv_riemann hx,
    g.matrixDeriv_riemann hx, hcomm c e d, hcomm d e c, hcomm d c e]
  simp only [riemann]
  noncomm_ring

end ChartMetric

end PhysicsMath.Mathematics.PseudoRiemannian
