module

public import PhysicsMath.Mathematics.PseudoRiemannian.Variation.Perturbation

/-!
# The variation of the connection and of the curvature

The derivatives at `ε = 0` of the inverse metric, the volume density, the Christoffel symbols and
the curvature of `g + ε h`, at each point of the chart. Pure geometry; no physical assumption is
used.

## Conventions
A field `C` of the type of a connection is given like the Christoffel symbols: one matrix `C_c` for
each direction `c`, with `(C_c)^a_b = C^a_{cb}`.

## Main definitions
- `ChartMetric.deltaChristoffel`: `δΓ^a_{cb} = ½ g^ad (∇_c h_db + ∇_b h_dc - ∇_d h_cb)`
- `ChartMetric.covDerivConnection`: `∇_e C^a_{cb}`
- `ChartMetric.deltaRiemann`, `ChartMetric.deltaRicci`
- `ChartMetric.palatiniVector`: `W^a = g^bd δΓ^a_{db} - g^ab δΓ^c_{cb}`

## Main results
- `hasEntryDerivAt_inverse`: `δg^ab = -g^ac h_cd g^db`
- `hasDerivAt_volumeDensity`: `δ√|det g| = ½ √|det g| g^ab h_ab` (Jacobi)
- `hasEntryDerivAt_christoffel`: `δΓ` is the tensor `deltaChristoffel`
- `hasEntryDerivAt_riemann`: `δR^a_{bcd} = ∇_c δΓ^a_{db} - ∇_d δΓ^a_{cb}`
- `hasEntryDerivAt_ricci`: **the Palatini identity**
  `δR_bd = ∇_a δΓ^a_{db} - ∇_d δΓ^a_{ab}`
- `hasDerivAt_scalarCurvature`: `δR = -h_ab R^ab + ∇_a W^a`

## References
- R. M. Wald, *General Relativity*, §7.5 and appendix E.1
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §95
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter

namespace PhysicsMath.Mathematics.PseudoRiemannian

namespace ChartMetric

variable {n : ℕ} (g : ChartMetric n) {x : Fin n → ℝ}

/-! ### The variations as tensors -/

/-- `δΓ^a_{cb} = ½ g^ad (∇_c h_db + ∇_b h_dc - ∇_d h_cb)`, as the matrix `(δΓ_c)^a_b`. -/
noncomputable def deltaChristoffel (h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (c : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  g.inverse x * Matrix.of fun d b =>
    (g.covDerivLower h x c d b + g.covDerivLower h x b d c - g.covDerivLower h x d c b) / 2

/-- The covariant derivative `∇_e C^a_{cb}` of a tensor of the type of a connection, as a matrix in
`(a, b)`. -/
noncomputable def covDerivConnection (C : (Fin n → ℝ) → Fin n → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (e c : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  matrixDeriv e (fun y => C y c) x + g.christoffel x e * C x c - C x c * g.christoffel x e
    - ∑ f, g.christoffel x e f c • C x f

/-- `δR^a_{bcd} = ∇_c δΓ^a_{db} - ∇_d δΓ^a_{cb}`, as a matrix in `(a, b)`. -/
noncomputable def deltaRiemann (h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (c d : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  g.covDerivConnection (g.deltaChristoffel h) x c d
    - g.covDerivConnection (g.deltaChristoffel h) x d c

/-- `δR_bd = ∇_a δΓ^a_{db} - ∇_d δΓ^a_{ab}`. -/
noncomputable def deltaRicci (h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun b d => ∑ a, g.covDerivConnection (g.deltaChristoffel h) x a d a b
    - ∑ a, g.covDerivConnection (g.deltaChristoffel h) x d a a b

/-- The vector `W^a = g^bd δΓ^a_{db} - g^ab δΓ^c_{cb}`, whose divergence is `g^bd δR_bd`. -/
noncomputable def palatiniVector (h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  fun a => ∑ b, ∑ d, g.inverse x b d * g.deltaChristoffel h x d a b
    - ∑ b, g.inverse x a b * (g.deltaChristoffel h x b).trace

variable {h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}

theorem smooth_covDerivLower (hx : x ∈ g.domain) (hh : SmoothMatrixAt h x) (c : Fin n) :
    SmoothMatrixAt (fun y => g.covDerivLower h y c) x :=
  (hh.matrixDeriv.sub ((g.smooth_christoffel hx c).transpose.mul hh)).sub
    (hh.mul (g.smooth_christoffel hx c))

theorem smooth_deltaChristoffel (hx : x ∈ g.domain) (hh : SmoothMatrixAt h x) (c : Fin n) :
    SmoothMatrixAt (fun y => g.deltaChristoffel h y c) x :=
  (g.smooth_inverse hx).mul fun d b =>
    (((g.smooth_covDerivLower hx hh c d b).add (g.smooth_covDerivLower hx hh b d c)).sub
      (g.smooth_covDerivLower hx hh d c b)).div_const 2

theorem smooth_palatiniVector (hx : x ∈ g.domain) (hh : SmoothMatrixAt h x) :
    SmoothVecAt (g.palatiniVector h) x := fun a => by
  have hC := g.smooth_deltaChristoffel hx hh
  have hi := g.smooth_inverse hx
  refine (ContDiffAt.sum fun b _ => ContDiffAt.sum fun d _ => (hi b d).mul (hC d a b)).sub
    (ContDiffAt.sum fun b _ => (hi a b).mul ?_)
  exact ContDiffAt.sum fun c _ => hC b c c

/-- `δΓ^a_{cb}` is symmetric in `c` and `b`. -/
theorem deltaChristoffel_symm (hh : ∀ᶠ y in 𝓝 x, (h y).IsSymm)
    (c a b : Fin n) : g.deltaChristoffel h x c a b = g.deltaChristoffel h x b a c := by
  have hsymm : ∀ e i j : Fin n, g.covDerivLower h x e i j = g.covDerivLower h x e j i := by
    intro e i j
    have hT : (g.covDerivLower h x e)ᵀ = g.covDerivLower h x e := by
      have hd : (matrixDeriv e h x)ᵀ = matrixDeriv e h x := by
        rw [← matrixDeriv_transpose]
        exact matrixDeriv_congr (hh.mono fun y hy => hy)
      simp only [covDerivLower, Matrix.transpose_sub, Matrix.transpose_mul,
        Matrix.transpose_transpose, hd, hh.self_of_nhds.eq]
      abel
    exact congrFun (congrFun hT j) i
  simp only [deltaChristoffel, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hsymm d c b]
  ring

/-- `½ (∇_c h_db + ∇_b h_dc - ∇_d h_cb) = ½ (∂_c h_db + ∂_b h_dc - ∂_d h_cb) - h_de Γ^e_{cb}`. -/
private theorem covDeriv_combination (hx : x ∈ g.domain) (hh : ∀ᶠ y in 𝓝 x, (h y).IsSymm)
    (c : Fin n) :
    (Matrix.of fun d b =>
      (g.covDerivLower h x c d b + g.covDerivLower h x b d c - g.covDerivLower h x d c b) / 2)
      = (Matrix.of fun d b => (matrixDeriv c h x d b + matrixDeriv b h x d c
          - matrixDeriv d h x c b) / 2) - h x * g.christoffel x c := by
  have hs : ∀ i j, h x i j = h x j i := fun i j => hh.self_of_nhds.apply j i
  have hD : ∀ e i j : Fin n, g.covDerivLower h x e i j
      = matrixDeriv e h x i j - ∑ k, g.christoffel x e k i * h x k j
        - ∑ k, h x i k * g.christoffel x e k j := fun e i j => rfl
  ext d b
  have h1 : ∑ k, g.christoffel x c k d * h x k b = ∑ k, g.christoffel x d k c * h x k b :=
    Finset.sum_congr rfl fun k _ => by rw [g.christoffel_symm hx]
  have h2 : ∑ k, g.christoffel x b k d * h x k c = ∑ k, h x c k * g.christoffel x d k b :=
    Finset.sum_congr rfl fun k _ => by rw [g.christoffel_symm hx b, hs k c, mul_comm]
  have h3 : ∑ k, h x d k * g.christoffel x b k c = ∑ k, h x d k * g.christoffel x c k b :=
    Finset.sum_congr rfl fun k _ => by rw [g.christoffel_symm hx]
  simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply, hD, h1, h2, h3]
  ring

/-! ### The derivatives along `g + ε h` -/

variable (v : g.Variation)

private theorem eventually_toFun (hx : x ∈ g.domain) :
    ∀ᶠ p : ℝ × (Fin n → ℝ) in 𝓝 (0, x), p.2 ∈ g.domain ∧
      (g.perturb v p.1).toFun = fun y => g.toFun y + p.1 • v.toFun y := by
  rw [nhds_prod_eq]
  exact ((g.eventually_perturb_toFun v).prod_mk (g.eventually_mem hx)).mono fun p hp =>
    ⟨hp.2, hp.1⟩

private theorem family_toFun (hx : x ∈ g.domain) (a b : Fin n) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => (g.perturb v p.1).toFun p.2 a b) (0, x) := by
  have h : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => g.toFun p.2 a b + p.1 * v.toFun p.2 a b)
      (0, x) :=
    ((g.smooth x hx a b).comp (0, x) contDiffAt_snd).add
      (contDiffAt_fst.mul ((v.smoothMatrixAt x a b).comp (0, x) contDiffAt_snd))
  refine h.congr_of_eventuallyEq ((g.eventually_toFun v hx).mono fun p hp => ?_)
  simp [hp.2]

private theorem det_perturb_zero (hx : x ∈ g.domain) : ((g.perturb v 0).toFun x).det ≠ 0 := by
  rw [g.perturb_zero_toFun]; exact g.det_ne_zero x hx

private theorem family_inverse (hx : x ∈ g.domain) (a b : Fin n) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => (g.perturb v p.1).inverse p.2 a b) (0, x) :=
  contDiffAt_inv_of_entries (M := fun p : ℝ × (Fin n → ℝ) => (g.perturb v p.1).toFun p.2)
    (g.family_toFun v hx) (g.det_perturb_zero v hx) a b

private theorem family_christoffelLower (hx : x ∈ g.domain) (c a b : Fin n) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => (g.perturb v p.1).christoffelLower p.2 c a b)
      (0, x) := by
  have h : ∀ i j k : Fin n, ContDiffAt ℝ ∞
      (fun p : ℝ × (Fin n → ℝ) => partialDeriv i (fun y => (g.perturb v p.1).toFun y j k) p.2)
      (0, x) := fun i j k =>
    contDiffAt_partialDeriv_family (f := fun ε y => (g.perturb v ε).toFun y j k)
      (g.family_toFun v hx j k)
  exact (((h c a b).add (h b a c)).sub (h a c b)).div_const 2

private theorem family_christoffel (hx : x ∈ g.domain) (c a b : Fin n) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => (g.perturb v p.1).christoffel p.2 c a b)
      (0, x) := by
  simp only [christoffel, Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ =>
    (g.family_inverse v hx a k).mul (g.family_christoffelLower v hx c k b)

private theorem family_riemann (hx : x ∈ g.domain) (c d a b : Fin n) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => (g.perturb v p.1).riemann p.2 c d a b) (0, x) := by
  have hΓ := g.family_christoffel v hx
  have hd : ∀ i j : Fin n, ContDiffAt ℝ ∞
      (fun p : ℝ × (Fin n → ℝ) =>
        partialDeriv i (fun y => (g.perturb v p.1).christoffel y j a b) p.2) (0, x) := fun i j =>
    contDiffAt_partialDeriv_family (f := fun ε y => (g.perturb v ε).christoffel y j a b)
      (hΓ j a b)
  simp only [riemann, Matrix.sub_apply, Matrix.add_apply, matrixDeriv_apply, Matrix.mul_apply]
  exact (((hd c d).sub (hd d c)).add
    (ContDiffAt.sum fun k _ => (hΓ c a k).mul (hΓ d k b))).sub
    (ContDiffAt.sum fun k _ => (hΓ d a k).mul (hΓ c k b))

private theorem family_scalarCurvature (hx : x ∈ g.domain) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => (g.perturb v p.1).scalarCurvature p.2)
      (0, x) := by
  simp only [scalarCurvature, Matrix.trace, Matrix.diag, Matrix.mul_apply, ricci, Matrix.of_apply]
  exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
    (g.family_inverse v hx a b).mul (ContDiffAt.sum fun c _ => g.family_riemann v hx c a c b)

private theorem family_volumeDensity (hx : x ∈ g.domain) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => (g.perturb v p.1).volumeDensity p.2) (0, x) := by
  have h := g.det_perturb_zero v hx
  exact ((contDiffAt_det_of_entries
    (M := fun p : ℝ × (Fin n → ℝ) => (g.perturb v p.1).toFun p.2)
    (g.family_toFun v hx)).abs h).sqrt (abs_ne_zero.2 h)

/-- The volume density and the scalar curvature of `g + ε h` are smooth in `(ε, x)`. -/
theorem contDiffAt_perturb_density (hx : x ∈ g.domain) :
    ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => (g.perturb v p.1).volumeDensity p.2) (0, x) ∧
      ContDiffAt ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => (g.perturb v p.1).scalarCurvature p.2) (0, x) :=
  ⟨g.family_volumeDensity v hx, g.family_scalarCurvature v hx⟩

/-- `δg_ab = h_ab`. -/
theorem hasEntryDerivAt_toFun (x : Fin n → ℝ) :
    HasEntryDerivAt (fun ε => (g.perturb v ε).toFun x) (v.toFun x) 0 := by
  have h : HasEntryDerivAt (fun ε : ℝ => g.toFun x + ε • v.toFun x) (v.toFun x) 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v.toFun x a b)).const_add (g.toFun x a b)
  exact h.congr_of_eventuallyEq
    ((g.eventually_perturb_toFun v).mono fun ε hε => congrFun hε x)

/-- **Variation of the inverse metric**: `δg^ab = -g^ac h_cd g^db`. -/
theorem hasEntryDerivAt_inverse (hx : x ∈ g.domain) :
    HasEntryDerivAt (fun ε => (g.perturb v ε).inverse x)
      (-(g.inverse x * v.toFun x * g.inverse x)) 0 := by
  have h := (g.hasEntryDerivAt_toFun v x).inv (g.det_perturb_zero v hx) fun a b =>
    (hasDerivAt_family (f := fun ε y => (g.perturb v ε).inverse y a b)
      (g.family_inverse v hx a b)).differentiableAt
  simp only [g.perturb_zero_toFun] at h
  exact h

/-- **Jacobi's formula**: `δ√|det g| = ½ √|det g| g^ab h_ab`. -/
theorem hasDerivAt_volumeDensity (hx : x ∈ g.domain) :
    HasDerivAt (fun ε => (g.perturb v ε).volumeDensity x)
      (g.volumeDensity x / 2 * (g.inverse x * v.toFun x).trace) 0 := by
  have h := hasDerivAt_sqrt_abs_det (g.hasEntryDerivAt_toFun v x) (g.det_perturb_zero v hx)
  simp only [g.perturb_zero_toFun] at h
  exact h

private theorem hasEntryDerivAt_christoffelLower (hx : x ∈ g.domain) (c : Fin n) :
    HasEntryDerivAt (fun ε => (g.perturb v ε).christoffelLower x c)
      (Matrix.of fun d b => (matrixDeriv c v.toFun x d b + matrixDeriv b v.toFun x d c
        - matrixDeriv d v.toFun x c b) / 2) 0 := by
  have h : ∀ i j k : Fin n, HasDerivAt
      (fun ε => partialDeriv i (fun y => (g.perturb v ε).toFun y j k) x)
      (partialDeriv i (fun y => v.toFun y j k) x) 0 := fun i j k => by
    have hd := hasDerivAt_partialDeriv_family (c := i)
      (f := fun ε y => (g.perturb v ε).toFun y j k) (g.family_toFun v hx j k)
    have he : (fun y => deriv (fun ε => (g.perturb v ε).toFun y j k) 0)
        = fun y => v.toFun y j k :=
      funext fun y => (g.hasEntryDerivAt_toFun v y j k).deriv
    rwa [he] at hd
  exact fun d b => (((h c d b).add (h b d c)).sub (h d c b)).div_const 2

/-- **The variation of the Christoffel symbols is the tensor**
`δΓ^a_{cb} = ½ g^ad (∇_c h_db + ∇_b h_dc - ∇_d h_cb)`. -/
theorem hasEntryDerivAt_christoffel (hx : x ∈ g.domain) (c : Fin n) :
    HasEntryDerivAt (fun ε => (g.perturb v ε).christoffel x c)
      (g.deltaChristoffel v.toFun x c) 0 := by
  have h := (g.hasEntryDerivAt_inverse v hx).mul (g.hasEntryDerivAt_christoffelLower v hx c)
  have h0 : (g.perturb v 0).inverse x = g.inverse x := by
    simp only [inverse, g.perturb_zero_toFun]
  have hL : (g.perturb v 0).christoffelLower x c = g.christoffelLower x c := by
    have hd : ∀ i, matrixDeriv i (g.perturb v 0).toFun x = matrixDeriv i g.toFun x := fun i => by
      rw [g.perturb_zero_toFun]
    simp only [christoffelLower, hd]
  have hval : g.deltaChristoffel v.toFun x c
      = -(g.inverse x * v.toFun x * g.inverse x) * (g.perturb v 0).christoffelLower x c
        + (g.perturb v 0).inverse x * Matrix.of fun d b =>
          (matrixDeriv c v.toFun x d b + matrixDeriv b v.toFun x d c
            - matrixDeriv d v.toFun x c b) / 2 := by
    rw [h0, hL, deltaChristoffel,
      g.covDeriv_combination hx (Eventually.of_forall v.isSymm), christoffel, Matrix.mul_sub,
      Matrix.neg_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [hval]
  exact h

private theorem hasEntryDerivAt_matrixDeriv_christoffel (hx : x ∈ g.domain) (i c : Fin n) :
    HasEntryDerivAt (fun ε => matrixDeriv i (fun y => (g.perturb v ε).christoffel y c) x)
      (matrixDeriv i (fun y => g.deltaChristoffel v.toFun y c) x) 0 := fun a b => by
  have hd := hasDerivAt_partialDeriv_family (c := i)
    (f := fun ε y => (g.perturb v ε).christoffel y c a b) (g.family_christoffel v hx c a b)
  have he : (fun y => deriv (fun ε => (g.perturb v ε).christoffel y c a b) 0)
      =ᶠ[𝓝 x] fun y => g.deltaChristoffel v.toFun y c a b :=
    (g.eventually_mem hx).mono fun y hy => (g.hasEntryDerivAt_christoffel v hy c a b).deriv
  rw [partialDeriv_congr he] at hd
  exact hd

/-- **Variation of the Riemann tensor**: `δR^a_{bcd} = ∇_c δΓ^a_{db} - ∇_d δΓ^a_{cb}`. -/
theorem hasEntryDerivAt_riemann (hx : x ∈ g.domain) (c d : Fin n) :
    HasEntryDerivAt (fun ε => (g.perturb v ε).riemann x c d)
      (g.deltaRiemann v.toFun x c d) 0 := by
  have hΓ := g.hasEntryDerivAt_christoffel v hx
  have hd := g.hasEntryDerivAt_matrixDeriv_christoffel v hx
  have h := (((hd c d).sub (hd d c)).add ((hΓ c).mul (hΓ d))).sub ((hΓ d).mul (hΓ c))
  have h0 : ∀ i, (g.perturb v 0).christoffel x i = g.christoffel x i := fun i =>
    congrFun (christoffel_congr (Eventually.of_forall fun y =>
      congrFun (g.perturb_zero_toFun v) y)) i
  simp only [h0] at h
  have hsum : ∑ f, g.christoffel x c f d • g.deltaChristoffel v.toFun x f
      = ∑ f, g.christoffel x d f c • g.deltaChristoffel v.toFun x f :=
    Finset.sum_congr rfl fun f _ => by rw [g.christoffel_symm hx]
  have hval : g.deltaRiemann v.toFun x c d
      = matrixDeriv c (fun y => g.deltaChristoffel v.toFun y d) x
        - matrixDeriv d (fun y => g.deltaChristoffel v.toFun y c) x
        + (g.deltaChristoffel v.toFun x c * g.christoffel x d
          + g.christoffel x c * g.deltaChristoffel v.toFun x d)
        - (g.deltaChristoffel v.toFun x d * g.christoffel x c
          + g.christoffel x d * g.deltaChristoffel v.toFun x c) := by
    rw [deltaRiemann, covDerivConnection, covDerivConnection, hsum]
    abel
  rw [hval]
  exact h

/-- **The Palatini identity**: `δR_bd = ∇_a δΓ^a_{db} - ∇_d δΓ^a_{ab}`. -/
theorem hasEntryDerivAt_ricci (hx : x ∈ g.domain) :
    HasEntryDerivAt (fun ε => (g.perturb v ε).ricci x) (g.deltaRicci v.toFun x) 0 := fun b d => by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    g.hasEntryDerivAt_riemann v hx a d a b
  simp only [deltaRiemann, Matrix.sub_apply, Finset.sum_sub_distrib] at h
  exact h

/-- **The divergence of `g^bd C^a_{db}`** is `g^bd ∇_a C^a_{db}`. -/
private theorem divergenceVec_inverse_mul_connection (hx : x ∈ g.domain)
    {C : (Fin n → ℝ) → Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hCs : ∀ c, SmoothMatrixAt (fun y => C y c) x) :
    g.divergenceVec (fun y a => ∑ b, ∑ d, g.inverse y b d * C y d a b) x
      = ∑ a, ∑ b, ∑ d, g.inverse x b d * g.covDerivConnection C x a d a b := by
  have hi := g.smooth_inverse hx
  set W₁ : (Fin n → ℝ) → Fin n → ℝ := fun y a => ∑ b, ∑ d, g.inverse y b d * C y d a b with hW₁
  -- the derivative of the inverse metric, in components
  have hdi : ∀ e b d : Fin n, partialDeriv e (fun y => g.inverse y b d) x
      = -∑ f, g.christoffel x e b f * g.inverse x f d
        - ∑ f, g.inverse x b f * g.christoffel x e d f := fun e b d => by
    have h := congrFun (congrFun (g.matrixDeriv_inverse hx e) b) d
    rw [matrixDeriv_apply] at h
    rw [h, Matrix.neg_apply, Matrix.add_apply, neg_add']
    rfl
  have hW : ∀ a, g.covDerivVec W₁ x a a
      = ∑ b, ∑ d, (partialDeriv a (fun y => g.inverse y b d) x * C x d a b
          + g.inverse x b d * partialDeriv a (fun y => C y d a b) x)
        + ∑ e, g.christoffel x a a e * W₁ x e := fun a => by
    have hd : partialDeriv a (fun y => W₁ y a) x
        = ∑ b, ∑ d, (partialDeriv a (fun y => g.inverse y b d) x * C x d a b
          + g.inverse x b d * partialDeriv a (fun y => C y d a b) x) := by
      have hterm : ∀ b d : Fin n,
          DifferentiableAt ℝ (fun y => g.inverse y b d * C y d a b) x := fun b d =>
        differentiableAt_of_smooth ((hi b d).mul (hCs d a b))
      rw [hW₁, partialDeriv_sum (f := fun b y => ∑ d, g.inverse y b d * C y d a b)
        fun b _ => DifferentiableAt.fun_sum fun d _ => hterm b d]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [partialDeriv_sum (f := fun d y => g.inverse y b d * C y d a b)
        fun d _ => hterm b d]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [partialDeriv_mul (differentiableAt_of_smooth (hi b d))
        (differentiableAt_of_smooth (hCs d a b))]
    simp only [covDerivVec, Pi.add_apply, vecDeriv_apply, hd]
    rfl
  have key : ∑ a, (∑ b, ∑ d, (partialDeriv a (fun y => g.inverse y b d) x * C x d a b
          + g.inverse x b d * partialDeriv a (fun y => C y d a b) x)
        + ∑ e, g.christoffel x a a e * W₁ x e)
      = ∑ a, ∑ b, ∑ d, g.inverse x b d * g.covDerivConnection C x a d a b := by
    have hR : ∀ a b d : Fin n, g.covDerivConnection C x a d a b
        = partialDeriv a (fun y => C y d a b) x + ∑ e, g.christoffel x a a e * C x d e b
          - ∑ e, C x d a e * g.christoffel x a e b
          - ∑ f, g.christoffel x a f d * C x f a b := fun a b d => by
      simp only [covDerivConnection, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, matrixDeriv_apply, Matrix.mul_apply]
    -- the three sums in which the dummy indices are renamed
    have s1 : ∑ a, ∑ b, ∑ d, (∑ f, g.christoffel x a b f * g.inverse x f d) * C x d a b
        = ∑ a, ∑ b, ∑ d, g.inverse x b d * ∑ e, C x d a e * g.christoffel x a e b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      calc ∑ b, ∑ d, ∑ f, g.christoffel x a b f * g.inverse x f d * C x d a b
          = ∑ b, ∑ f, ∑ d, g.christoffel x a b f * g.inverse x f d * C x d a b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ f, ∑ b, ∑ d, g.christoffel x a b f * g.inverse x f d * C x d a b :=
            Finset.sum_comm
        _ = ∑ f, ∑ d, ∑ b, g.christoffel x a b f * g.inverse x f d * C x d a b :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun d _ =>
            Finset.sum_congr rfl fun b _ => by
              rw [g.christoffel_symm hx a b f]; ring
    have s2 : ∑ a, ∑ b, ∑ d, (∑ f, g.inverse x b f * g.christoffel x a d f) * C x d a b
        = ∑ a, ∑ b, ∑ d, g.inverse x b d * ∑ f, g.christoffel x a f d * C x f a b := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun d _ => by
        rw [g.christoffel_symm hx a d f]; ring
    have s3 : ∑ a, ∑ e, g.christoffel x a a e * W₁ x e
        = ∑ a, ∑ b, ∑ d, g.inverse x b d * ∑ e, g.christoffel x a a e * C x d e b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [hW₁, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring
    have hL : ∑ a, (∑ b, ∑ d, (partialDeriv a (fun y => g.inverse y b d) x * C x d a b
          + g.inverse x b d * partialDeriv a (fun y => C y d a b) x)
          + ∑ e, g.christoffel x a a e * W₁ x e)
        = -(∑ a, ∑ b, ∑ d, (∑ f, g.christoffel x a b f * g.inverse x f d) * C x d a b)
          - (∑ a, ∑ b, ∑ d, (∑ f, g.inverse x b f * g.christoffel x a d f) * C x d a b)
          + (∑ a, ∑ b, ∑ d, g.inverse x b d * partialDeriv a (fun y => C y d a b) x)
          + ∑ a, ∑ e, g.christoffel x a a e * W₁ x e := by
      simp only [hdi, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib]
    have hR' : ∑ a, ∑ b, ∑ d, g.inverse x b d * g.covDerivConnection C x a d a b
        = (∑ a, ∑ b, ∑ d, g.inverse x b d * partialDeriv a (fun y => C y d a b) x)
          + (∑ a, ∑ b, ∑ d, g.inverse x b d * ∑ e, g.christoffel x a a e * C x d e b)
          - (∑ a, ∑ b, ∑ d, g.inverse x b d * ∑ e, C x d a e * g.christoffel x a e b)
          - ∑ a, ∑ b, ∑ d, g.inverse x b d * ∑ f, g.christoffel x a f d * C x f a b := by
      simp only [hR, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hL, hR', s1, s2, s3]
    ring
  simp only [divergenceVec, hW]
  exact key

/-- **The divergence of `g^ab C^c_{bc}`** is `g^bd ∇_d C^a_{ab}`, for a `C` whose two traces
agree. -/
private theorem divergenceVec_inverse_mul_trace (hx : x ∈ g.domain)
    {C : (Fin n → ℝ) → Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hCs : ∀ c, SmoothMatrixAt (fun y => C y c) x)
    (htrace : ∀ᶠ y in 𝓝 x, ∀ b, ∑ a, C y a a b = (C y b).trace) :
    g.divergenceVec (fun y a => ∑ b, g.inverse y a b * (C y b).trace) x
      = ∑ d, ∑ b, g.inverse x b d * ∑ a, g.covDerivConnection C x d a a b := by
  have hi := g.smooth_inverse hx
  set W₂ : (Fin n → ℝ) → Fin n → ℝ := fun y a => ∑ b, g.inverse y a b * (C y b).trace with hW₂
  set τ : (Fin n → ℝ) → Fin n → ℝ := fun y b => (C y b).trace with hτ
  have hτs : SmoothVecAt τ x := fun b => ContDiffAt.sum fun c _ => hCs b c c
  -- the trace of `∇C` is the covariant derivative of the trace
  have hT : ∀ d b : Fin n, ∑ a, g.covDerivConnection C x d a a b
      = g.covDerivCovec τ x d b := fun d b => by
    have hdτ : partialDeriv d (fun y => τ y b) x
        = ∑ a, partialDeriv d (fun y => C y a a b) x := by
      rw [← partialDeriv_sum (f := fun a y => C y a a b) fun a _ =>
        differentiableAt_of_smooth (hCs a a b)]
      exact partialDeriv_congr (htrace.mono fun y hy => (hy b).symm)
    have c1 : ∑ a, (g.christoffel x d * C x a) a b
        = ∑ a, ∑ f, g.christoffel x d f a * C x f a b := by
      simp only [Matrix.mul_apply]
      exact Finset.sum_comm
    have c2 : ∑ a, (C x a * g.christoffel x d) a b
        = ∑ e, g.christoffel x d e b * τ x e := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [show τ x e = ∑ a, C x a a e from (htrace.self_of_nhds e).symm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    have c3 : ((g.christoffel x d)ᵀ *ᵥ τ x) b = ∑ e, g.christoffel x d e b * τ x e := rfl
    simp only [covDerivConnection, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, matrixDeriv_apply, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, c1, c2, covDerivCovec, Pi.sub_apply, vecDeriv_apply, c3, hdτ]
    ring
  -- raising the index commutes with `∇`
  have hraise : ∀ a, g.covDerivVec W₂ x a = g.inverse x *ᵥ g.covDerivCovec τ x a := fun a => by
    have he : W₂ = fun y => g.inverse y *ᵥ τ y := rfl
    rw [covDerivVec, covDerivCovec, he, vecDeriv_mulVec hi hτs, g.matrixDeriv_inverse hx]
    simp only [Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    abel
  simp only [divergenceVec, hraise, hT]
  refine Finset.sum_congr rfl fun d _ => ?_
  change ∑ b, g.inverse x d b * g.covDerivCovec τ x d b = _
  exact Finset.sum_congr rfl fun b _ => by rw [g.inverse_comm hx b d]

/-- `g^bd δR_bd = ∇_a W^a`: the contraction of the variation of the Ricci tensor is a
divergence. -/
theorem trace_inverse_mul_deltaRicci (hx : x ∈ g.domain) (hh : SmoothMatrixAt h x)
    (hsymm : ∀ᶠ y in 𝓝 x, (h y).IsSymm) :
    (g.inverse x * g.deltaRicci h x).trace = g.divergenceVec (g.palatiniVector h) x := by
  set C := g.deltaChristoffel h with hC
  have hCs : ∀ c, SmoothMatrixAt (fun y => C y c) x := g.smooth_deltaChristoffel hx hh
  have hi := g.smooth_inverse hx
  -- the two terms of `W`
  set W₁ : (Fin n → ℝ) → Fin n → ℝ := fun y a => ∑ b, ∑ d, g.inverse y b d * C y d a b with hW₁
  set W₂ : (Fin n → ℝ) → Fin n → ℝ := fun y a => ∑ b, g.inverse y a b * (C y b).trace with hW₂
  have htr : ∀ b, ContDiffAt ℝ ∞ (fun y => (C y b).trace) x := fun b =>
    ContDiffAt.sum fun c _ => hCs b c c
  have hW₁s : SmoothVecAt W₁ x := fun a =>
    ContDiffAt.sum fun b _ => ContDiffAt.sum fun d _ => (hi b d).mul (hCs d a b)
  have hW₂s : SmoothVecAt W₂ x := fun a => ContDiffAt.sum fun b _ => (hi a b).mul (htr b)
  have hdiv : g.divergenceVec (g.palatiniVector h) x
      = g.divergenceVec W₁ x - g.divergenceVec W₂ x := by
    have heq : g.palatiniVector h = fun y => W₁ y - W₂ y := rfl
    simp only [divergenceVec, heq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hd : vecDeriv a (fun y => W₁ y - W₂ y) x = vecDeriv a W₁ x - vecDeriv a W₂ x :=
      funext fun k => partialDeriv_sub (differentiableAt_of_smooth (hW₁s k))
        (differentiableAt_of_smooth (hW₂s k))
    simp only [covDerivVec, hd, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]
    ring
  -- the first term
  have h1 : g.divergenceVec W₁ x
      = ∑ a, ∑ b, ∑ d, g.inverse x b d * g.covDerivConnection C x a d a b :=
    g.divergenceVec_inverse_mul_connection hx hCs
  -- the second term
  have h2 : g.divergenceVec W₂ x
      = ∑ d, ∑ b, g.inverse x b d * ∑ a, g.covDerivConnection C x d a a b := by
    refine g.divergenceVec_inverse_mul_trace hx hCs ?_
    filter_upwards [g.eventually_mem hx, hsymm.eventually_nhds] with y hy hys b
    exact Finset.sum_congr rfl fun a _ => g.deltaChristoffel_symm hys a a b
  rw [hdiv, h1, h2]
  have htr' : (g.inverse x * g.deltaRicci h x).trace
      = ∑ b, ∑ d, g.inverse x b d * g.deltaRicci h x b d := by
    change ∑ b, ∑ d, g.inverse x b d * g.deltaRicci h x d b = _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by
      rw [g.inverse_comm hx b d]
  have h3 : ∑ a, ∑ b, ∑ d, g.inverse x b d * g.covDerivConnection C x a d a b
      = ∑ b, ∑ d, g.inverse x b d * ∑ a, g.covDerivConnection C x a d a b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have h4 : ∑ d, ∑ b, g.inverse x b d * ∑ a, g.covDerivConnection C x d a a b
      = ∑ b, ∑ d, g.inverse x b d * ∑ a, g.covDerivConnection C x d a a b := Finset.sum_comm
  rw [htr', h3, h4]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [deltaRicci, Matrix.of_apply, Finset.sum_sub_distrib, hC]

/-- **Variation of the scalar curvature**: `δR = -h_ab R^ab + ∇_a W^a`. -/
theorem hasDerivAt_scalarCurvature (hx : x ∈ g.domain) :
    HasDerivAt (fun ε => (g.perturb v ε).scalarCurvature x)
      (-(g.inverse x * g.ricci x * g.inverse x * v.toFun x).trace
        + g.divergenceVec (g.palatiniVector v.toFun) x) 0 := by
  have h := ((g.hasEntryDerivAt_inverse v hx).mul (g.hasEntryDerivAt_ricci v hx)).trace
  have h0 : (g.perturb v 0).inverse x = g.inverse x := by
    simp only [inverse, g.perturb_zero_toFun]
  have hR : (g.perturb v 0).ricci x = g.ricci x :=
    ricci_congr (Eventually.of_forall fun y => congrFun (g.perturb_zero_toFun v) y)
  rw [h0, hR, Matrix.trace_add, g.trace_inverse_mul_deltaRicci hx (v.smoothMatrixAt x)
    (Eventually.of_forall v.isSymm), Matrix.neg_mul, Matrix.trace_neg] at h
  have hcycle : (g.inverse x * v.toFun x * g.inverse x * g.ricci x).trace
      = (g.inverse x * g.ricci x * g.inverse x * v.toFun x).trace := by
    rw [Matrix.mul_assoc (g.inverse x * v.toFun x), Matrix.trace_mul_comm, Matrix.mul_assoc
      (g.inverse x * g.ricci x)]
  rw [hcycle] at h
  exact h

end ChartMetric

end PhysicsMath.Mathematics.PseudoRiemannian
