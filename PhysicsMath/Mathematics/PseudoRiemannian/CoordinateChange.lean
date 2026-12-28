module

public import PhysicsMath.Mathematics.PseudoRiemannian.Ricci

/-!
# Independence of the coordinates

A change of coordinates `x = φ(y)` with invertible Jacobian `J^a_b = ∂_b φ^a` pulls the metric back
to `g'(y) = Jᵀ g(φ(y)) J`. The Christoffel symbols pick up an inhomogeneous term, while the
covariant derivative and the curvature transform as tensors. Pure geometry; no physical assumption
is used.

`φ` is not required to be injective or surjective: it only has to be smooth with invertible
Jacobian, so it is a local change of coordinates at each point. Gluing several charts to a manifold
is not covered.

## Main definitions
- `ChartMetric.CoordChange`, `ChartMetric.pullback`

## Main results
- `christoffel_pullback`: the transformation law of `Γ`, from the uniqueness of the Levi-Civita
  connection
- `covDerivVec_pullback`, `covDerivMixed_pullback`: the covariant derivative is a tensor
- `riemann_pullback`, from the commutator; `ricci_pullback`, `scalarCurvature_pullback`,
  `einstein_pullback`, `einsteinUpper_pullback`

## References
- R. M. Wald, *General Relativity*, §2.3, §3.1
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter

namespace PhysicsMath.Mathematics.PseudoRiemannian

/-- The Jacobian matrix `J^a_b = ∂_b φ^a`. -/
noncomputable def jacobian {n : ℕ} (φ : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => partialDeriv b (fun z => φ z a) y

namespace ChartMetric

variable {n : ℕ}

/-- A change of coordinates `x = φ(y)` into the chart of `g`: smooth, with invertible Jacobian, on
an open set. -/
structure CoordChange (g : ChartMetric n) where
  /-- The open set of new coordinate values. -/
  domain : Set (Fin n → ℝ)
  isOpen_domain : IsOpen domain
  /-- The old coordinates as functions of the new ones. -/
  toFun : (Fin n → ℝ) → Fin n → ℝ
  smooth : ∀ y ∈ domain, SmoothVecAt toFun y
  mapsTo : ∀ y ∈ domain, toFun y ∈ g.domain
  det_ne_zero : ∀ y ∈ domain, (jacobian toFun y).det ≠ 0

namespace CoordChange

variable {g : ChartMetric n} (φ : g.CoordChange) {y : Fin n → ℝ}

theorem eventually_mem (hy : y ∈ φ.domain) : ∀ᶠ z in 𝓝 y, z ∈ φ.domain :=
  φ.isOpen_domain.mem_nhds hy

theorem smooth_jacobian (hy : y ∈ φ.domain) : SmoothMatrixAt (jacobian φ.toFun) y :=
  fun a _ => contDiffAt_partialDeriv (φ.smooth y hy a)

theorem contDiffAt_toFun (hy : y ∈ φ.domain) : ContDiffAt ℝ ∞ φ.toFun y :=
  contDiffAt_pi.2 (φ.smooth y hy)

theorem differentiableAt_toFun (hy : y ∈ φ.domain) : DifferentiableAt ℝ φ.toFun y :=
  (φ.contDiffAt_toFun hy).differentiableAt (by simp)

theorem inv_mul_jacobian (hy : y ∈ φ.domain) :
    (jacobian φ.toFun y)⁻¹ * jacobian φ.toFun y = 1 :=
  Matrix.nonsing_inv_mul _ (φ.det_ne_zero y hy).isUnit

theorem jacobian_mul_inv (hy : y ∈ φ.domain) :
    jacobian φ.toFun y * (jacobian φ.toFun y)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (φ.det_ne_zero y hy).isUnit

/-- The composition of a smooth matrix field with `φ` is smooth. -/
theorem smooth_comp {p q : ℕ} {M : (Fin n → ℝ) → Matrix (Fin p) (Fin q) ℝ} (hy : y ∈ φ.domain)
    (hM : SmoothMatrixAt M (φ.toFun y)) : SmoothMatrixAt (fun z => M (φ.toFun z)) y :=
  fun a b => (hM a b).comp y (φ.contDiffAt_toFun hy)

theorem smooth_comp_vec {p : ℕ} {V : (Fin n → ℝ) → Fin p → ℝ} (hy : y ∈ φ.domain)
    (hV : SmoothVecAt V (φ.toFun y)) : SmoothVecAt (fun z => V (φ.toFun z)) y :=
  fun a => (hV a).comp y (φ.contDiffAt_toFun hy)

/-- Chain rule for a matrix field. -/
theorem matrixDeriv_comp {p q : ℕ} {M : (Fin n → ℝ) → Matrix (Fin p) (Fin q) ℝ}
    (hy : y ∈ φ.domain) (hM : SmoothMatrixAt M (φ.toFun y)) (c : Fin n) :
    matrixDeriv c (fun z => M (φ.toFun z)) y
      = ∑ e, jacobian φ.toFun y e c • matrixDeriv e M (φ.toFun y) := by
  ext a b
  simp only [matrixDeriv_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, jacobian,
    Matrix.of_apply]
  exact partialDeriv_comp (f := fun z => M z a b) (differentiableAt_of_smooth (hM a b))
    (φ.differentiableAt_toFun hy)

/-- Chain rule for a vector field. -/
theorem vecDeriv_comp {p : ℕ} {V : (Fin n → ℝ) → Fin p → ℝ} (hy : y ∈ φ.domain)
    (hV : SmoothVecAt V (φ.toFun y)) (c : Fin n) :
    vecDeriv c (fun z => V (φ.toFun z)) y
      = ∑ e, jacobian φ.toFun y e c • vecDeriv e V (φ.toFun y) := by
  ext a
  simp only [vecDeriv_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, jacobian,
    Matrix.of_apply]
  exact partialDeriv_comp (f := fun z => V z a) (differentiableAt_of_smooth (hV a))
    (φ.differentiableAt_toFun hy)

end CoordChange

variable (g : ChartMetric n) (φ : g.CoordChange) {y : Fin n → ℝ}

/-- The metric in the new coordinates, `g'(y) = Jᵀ g(φ(y)) J`. -/
noncomputable def pullback : ChartMetric n where
  domain := φ.domain
  isOpen_domain := φ.isOpen_domain
  toFun y := (jacobian φ.toFun y)ᵀ * g.toFun (φ.toFun y) * jacobian φ.toFun y
  isSymm y hy := by
    simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
      g.transpose_eq (φ.mapsTo y hy), Matrix.mul_assoc]
  det_ne_zero y hy := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero (φ.det_ne_zero y hy) (g.det_ne_zero _ (φ.mapsTo y hy)))
      (φ.det_ne_zero y hy)
  smooth y hy :=
    ((φ.smooth_jacobian hy).transpose.mul
      (φ.smooth_comp hy (g.smooth _ (φ.mapsTo y hy)))).mul (φ.smooth_jacobian hy)

/-- **Transformation of the Christoffel symbols**:
`J Γ'_c = (J^e_c Γ_e) J + ∂_c J`, that is,
`Γ'^a_{cb} = (J⁻¹)^a_d (J^e_c J^f_b Γ^d_{ef} + ∂_c ∂_b φ^d)`. -/
theorem christoffel_pullback (hy : y ∈ φ.domain) (c : Fin n) :
    jacobian φ.toFun y * (g.pullback φ).christoffel y c
      = (∑ e, jacobian φ.toFun y e c • g.christoffel (φ.toFun y) e) * jacobian φ.toFun y
        + matrixDeriv c (jacobian φ.toFun) y := by
  have hx := φ.mapsTo y hy
  set J := jacobian φ.toFun y with hJ
  set N : Fin n → Matrix (Fin n) (Fin n) ℝ := fun c =>
    (∑ e, J e c • g.christoffel (φ.toFun y) e) * J + matrixDeriv c (jacobian φ.toFun) y with hN
  have hJN : ∀ c, J * (J⁻¹ * N c) = N c := fun c => by
    rw [← Matrix.mul_assoc, φ.jacobian_mul_inv hy, Matrix.one_mul]
  have Nsymm : ∀ c d b, N c d b = N b d c := fun c d b => by
    have h1 : matrixDeriv c (jacobian φ.toFun) y d b
        = matrixDeriv b (jacobian φ.toFun) y d c :=
      partialDeriv_comm_of_contDiffAt (contDiffAt_infty.1 (φ.smooth y hy d) 2) c b
    have h2 : ∀ c b, ((∑ e, J e c • g.christoffel (φ.toFun y) e) * J) d b
        = ∑ e, ∑ f, J e c * (g.christoffel (φ.toFun y) e d f * J f b) := fun c b => by
      simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => mul_assoc _ _ _
    simp only [hN, Matrix.add_apply, h1, h2]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun e _ => ?_
    rw [g.christoffel_symm hx e d f]
    ring
  have huniq := (g.pullback φ).christoffel_unique (x := y) hy (fun c => J⁻¹ * N c)
    (fun c a b => by
      simp only [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun d _ => by rw [Nsymm])
    (fun c => by
      have hg := g.smooth _ hx
      have hgφ := φ.smooth_comp hy hg
      have hJs := φ.smooth_jacobian hy
      have h1 : (J⁻¹ * N c)ᵀ * (g.pullback φ).toFun y = (N c)ᵀ * g.toFun (φ.toFun y) * J := by
        change (J⁻¹ * N c)ᵀ * (Jᵀ * g.toFun (φ.toFun y) * J) = _
        rw [Matrix.mul_assoc Jᵀ, ← Matrix.mul_assoc _ Jᵀ, ← Matrix.transpose_mul, hJN,
          Matrix.mul_assoc]
      have h2 : (g.pullback φ).toFun y * (J⁻¹ * N c) = Jᵀ * g.toFun (φ.toFun y) * N c := by
        change Jᵀ * g.toFun (φ.toFun y) * J * (J⁻¹ * N c) = _
        rw [Matrix.mul_assoc _ J, hJN]
      have h3 : matrixDeriv c (fun z => g.toFun (φ.toFun z)) y
          = (∑ e, J e c • g.christoffel (φ.toFun y) e)ᵀ * g.toFun (φ.toFun y)
            + g.toFun (φ.toFun y) * (∑ e, J e c • g.christoffel (φ.toFun y) e) := by
        rw [φ.matrixDeriv_comp hy hg]
        simp only [g.matrixDeriv_metric hx, Matrix.transpose_sum, Matrix.transpose_smul,
          Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_add,
          Finset.sum_add_distrib, ← hJ]
      have h4 : matrixDeriv c (g.pullback φ).toFun y
          = (matrixDeriv c (jacobian φ.toFun) y)ᵀ * g.toFun (φ.toFun y) * J
            + Jᵀ * matrixDeriv c (fun z => g.toFun (φ.toFun z)) y * J
            + Jᵀ * g.toFun (φ.toFun y) * matrixDeriv c (jacobian φ.toFun) y := by
        change matrixDeriv c (fun z => (jacobian φ.toFun z)ᵀ * g.toFun (φ.toFun z)
          * jacobian φ.toFun z) y = _
        rw [matrixDeriv_mul (hJs.transpose.mul hgφ) hJs, matrixDeriv_mul hJs.transpose hgφ,
          matrixDeriv_transpose, Matrix.add_mul]
      rw [h1, h2, h4, h3]
      simp only [hN, Matrix.transpose_add, Matrix.transpose_mul]
      noncomm_ring)
  rw [← huniq]
  exact hJN c

/-- **The covariant derivative of a vector is a tensor**: if `J V' = V ∘ φ` near `y`, then
`J ∇'_c V' = J^e_c (∇_e V) ∘ φ`. -/
theorem covDerivVec_pullback (hy : y ∈ φ.domain) {V V' : (Fin n → ℝ) → Fin n → ℝ}
    (hV : SmoothVecAt V (φ.toFun y)) (hV' : SmoothVecAt V' y)
    (h : ∀ᶠ z in 𝓝 y, jacobian φ.toFun z *ᵥ V' z = V (φ.toFun z)) (c : Fin n) :
    jacobian φ.toFun y *ᵥ (g.pullback φ).covDerivVec V' y c
      = ∑ e, jacobian φ.toFun y e c • g.covDerivVec V (φ.toFun y) e := by
  have hd := vecDeriv_congr (i := c) h
  rw [vecDeriv_mulVec (φ.smooth_jacobian hy) hV', φ.vecDeriv_comp hy hV] at hd
  have h0 : jacobian φ.toFun y *ᵥ V' y = V (φ.toFun y) := h.self_of_nhds
  simp only [covDerivVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, g.christoffel_pullback φ hy,
    Matrix.add_mulVec, smul_add, Finset.sum_add_distrib]
  rw [← hd, ← Matrix.mulVec_mulVec (V' y), h0, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]
  abel

/-- **The covariant derivative of a tensor `T^a_b` is a tensor**: if `J W' = (W ∘ φ) J` near `y`,
then `J ∇'_c W' = J^e_c ((∇_e W) ∘ φ) J`. -/
theorem covDerivMixed_pullback (hy : y ∈ φ.domain)
    {W W' : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hW : SmoothMatrixAt W (φ.toFun y)) (hW' : SmoothMatrixAt W' y)
    (h : ∀ᶠ z in 𝓝 y, jacobian φ.toFun z * W' z = W (φ.toFun z) * jacobian φ.toFun z)
    (c : Fin n) :
    jacobian φ.toFun y * (g.pullback φ).covDerivMixed W' y c
      = (∑ e, jacobian φ.toFun y e c • g.covDerivMixed W (φ.toFun y) e)
        * jacobian φ.toFun y := by
  have hJ := φ.smooth_jacobian hy
  have hd := matrixDeriv_congr (i := c) h
  rw [matrixDeriv_mul hJ hW', matrixDeriv_mul (φ.smooth_comp hy hW) hJ,
    φ.matrixDeriv_comp hy hW] at hd
  have h0 : jacobian φ.toFun y * W' y = W (φ.toFun y) * jacobian φ.toFun y := h.self_of_nhds
  have hΓ := g.christoffel_pullback φ hy c
  set J := jacobian φ.toFun y
  set Γ' := (g.pullback φ).christoffel y c
  set A := ∑ e, J e c • g.christoffel (φ.toFun y) e with hA
  set D := ∑ e, J e c • matrixDeriv e W (φ.toFun y) with hD
  set K := matrixDeriv c (jacobian φ.toFun) y
  set W₀ := W (φ.toFun y)
  have hsum : ∑ e, J e c • g.covDerivMixed W (φ.toFun y) e = D + A * W₀ - W₀ * A := by
    simp only [covDerivMixed, hA, hD, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    rfl
  have e1 : J * (Γ' * W' y) = (A * J + K) * W' y := by rw [← Matrix.mul_assoc, hΓ]
  have e2 : J * (W' y * Γ') = W₀ * (A * J + K) := by
    rw [← Matrix.mul_assoc, h0, Matrix.mul_assoc, hΓ]
  have e3 : J * matrixDeriv c W' y = D * J + W₀ * K - K * W' y := by
    rw [← hd]; abel
  have e4 : A * J * W' y = A * W₀ * J := by
    rw [Matrix.mul_assoc, h0, ← Matrix.mul_assoc]
  rw [hsum, covDerivMixed, Matrix.mul_sub, Matrix.mul_add, e1, e2, e3, Matrix.add_mul, e4]
  noncomm_ring

private theorem eventually_jacobian_mul_gradVec (hy : y ∈ φ.domain)
    {V V' : (Fin n → ℝ) → Fin n → ℝ} (hV : ∀ x ∈ g.domain, SmoothVecAt V x)
    (hV' : ∀ z ∈ φ.domain, SmoothVecAt V' z)
    (h : ∀ z ∈ φ.domain, jacobian φ.toFun z *ᵥ V' z = V (φ.toFun z)) :
    ∀ᶠ z in 𝓝 y, jacobian φ.toFun z * (g.pullback φ).gradVec V' z
      = g.gradVec V (φ.toFun z) * jacobian φ.toFun z := by
  filter_upwards [φ.eventually_mem hy] with z hz
  ext a d
  have hc := congrFun (g.covDerivVec_pullback φ hz (hV _ (φ.mapsTo z hz)) (hV' z hz)
    ((φ.eventually_mem hz).mono fun w hw => h w hw) d) a
  have h2 : (jacobian φ.toFun z * (g.pullback φ).gradVec V' z) a d
      = (jacobian φ.toFun z *ᵥ (g.pullback φ).covDerivVec V' z d) a := rfl
  rw [h2, hc, Matrix.mul_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun e _ => mul_comm _ _

/-- **The Riemann tensor is a tensor**: `J R'_cd = (J^e_c J^f_d R_ef) J`, that is,
`R'^a_{bcd} = (J⁻¹)^a_g J^h_b J^e_c J^f_d R^g_{hef}`. -/
theorem riemann_pullback (hy : y ∈ φ.domain) (c d : Fin n) :
    jacobian φ.toFun y * (g.pullback φ).riemann y c d
      = (∑ e, ∑ f, (jacobian φ.toFun y e c * jacobian φ.toFun y f d)
          • g.riemann (φ.toFun y) e f) * jacobian φ.toFun y := by
  have hx := φ.mapsTo y hy
  refine Matrix.ext_of_mulVec_single fun i => ?_
  generalize (Pi.single i 1 : Fin n → ℝ) = v
  set J := jacobian φ.toFun y with hJ
  -- test on the vector field that is constant in the old coordinates
  set V : (Fin n → ℝ) → Fin n → ℝ := fun _ => J *ᵥ v with hVdef
  set V' : (Fin n → ℝ) → Fin n → ℝ := fun z => (jacobian φ.toFun z)⁻¹ *ᵥ V (φ.toFun z)
  have hV : ∀ x ∈ g.domain, SmoothVecAt V x := fun _ _ => SmoothVecAt.const _
  have hV' : ∀ z ∈ φ.domain, SmoothVecAt V' z := fun z hz =>
    ((φ.smooth_jacobian hz).inv (φ.det_ne_zero z hz)).mulVec (SmoothVecAt.const _)
  have hrel : ∀ z ∈ φ.domain, jacobian φ.toFun z *ᵥ V' z = V (φ.toFun z) := fun z hz => by
    rw [Matrix.mulVec_mulVec, φ.jacobian_mul_inv hz, Matrix.one_mulVec]
  have hv : V' y = v := by
    change J⁻¹ *ᵥ (J *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, φ.inv_mul_jacobian hy, Matrix.one_mulVec]
  have hsecond : ∀ c d, J *ᵥ (g.pullback φ).covDerivVec₂ V' y c d
      = ∑ e, ∑ f, (J e c * J f d) • g.covDerivVec₂ V (φ.toFun y) e f := by
    intro c d
    have hm := g.covDerivMixed_pullback φ hy (g.smooth_gradVec hx (hV _ hx))
      ((g.pullback φ).smooth_gradVec hy (hV' y hy))
      (g.eventually_jacobian_mul_gradVec φ hy hV hV' hrel) c
    ext a
    have h1 : (J *ᵥ (g.pullback φ).covDerivVec₂ V' y c d) a
        = (J * (g.pullback φ).covDerivMixed ((g.pullback φ).gradVec V') y c) a d := rfl
    rw [h1, hm, ← hJ, Matrix.sum_mul, Matrix.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [covDerivVec₂, Pi.smul_apply, smul_eq_mul]
    ring
  have hcomm := (g.pullback φ).commutator_covDerivVec (x := y) hy (hV' y hy) c d
  rw [hv] at hcomm
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hcomm, Matrix.mulVec_sub, hsecond,
    hsecond]
  have hswap : ∑ e, ∑ f, (J e d * J f c) • g.covDerivVec₂ V (φ.toFun y) e f
      = ∑ e, ∑ f, (J e c * J f d) • g.covDerivVec₂ V (φ.toFun y) f e := by
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [hswap]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, ← Finset.sum_sub_distrib, ← smul_sub]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [g.commutator_covDerivVec hx (hV _ hx)]

/-- **The Ricci tensor is a tensor**: `R'_bd = J^a_b J^c_d R_ac`. -/
theorem ricci_pullback (hy : y ∈ φ.domain) :
    (g.pullback φ).ricci y
      = (jacobian φ.toFun y)ᵀ * g.ricci (φ.toFun y) * jacobian φ.toFun y := by
  set J := jacobian φ.toFun y with hJ
  set R := g.riemann (φ.toFun y) with hR
  have hR' : ∀ a d, (g.pullback φ).riemann y a d
      = J⁻¹ * ((∑ e, ∑ f, (J e a * J f d) • R e f) * J) := fun a d => by
    rw [← g.riemann_pullback φ hy, ← hJ, ← Matrix.mul_assoc, φ.inv_mul_jacobian hy,
      Matrix.one_mul]
  ext b d
  have h1 : ∀ a, (g.pullback φ).riemann y a d a b
      = ∑ x, ∑ e, ∑ f, (J e a * J⁻¹ a x) * (J f d * (R e f * J) x b) := fun a => by
    rw [hR', Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.sum_mul, Matrix.sum_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  have h2 : ∀ e x, ∑ a, J e a * J⁻¹ a x = (1 : Matrix (Fin n) (Fin n) ℝ) e x := fun e x => by
    rw [← φ.jacobian_mul_inv hy, Matrix.mul_apply]
  have h3 : (g.pullback φ).ricci y b d = ∑ f, ∑ e, J f d * (R e f * J) e b := by
    simp only [ricci, Matrix.of_apply, h1]
    rw [Finset.sum_comm]
    have h4 : ∀ x, ∑ a, ∑ e, ∑ f, (J e a * J⁻¹ a x) * (J f d * (R e f * J) x b)
        = ∑ f, J f d * (R x f * J) x b := fun x => by
      rw [Finset.sum_comm]
      have h5 : ∀ e, ∑ a, ∑ f, (J e a * J⁻¹ a x) * (J f d * (R e f * J) x b)
          = (1 : Matrix (Fin n) (Fin n) ℝ) e x * ∑ f, J f d * (R e f * J) x b := fun e => by
        rw [← h2, Finset.sum_mul]
        simp only [Finset.mul_sum]
      simp only [h5, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    simp only [h4]
    exact Finset.sum_comm
  have h6 : ∀ f, ∑ e, (R e f * J) e b = ∑ h, g.ricci (φ.toFun y) h f * J h b := fun f => by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ricci, Matrix.of_apply, Finset.sum_mul]
  rw [h3, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_sum, h6, mul_comm, Matrix.mul_apply]
  congr 1
  exact Finset.sum_congr rfl fun h _ => by
    rw [Matrix.transpose_apply, g.ricci_comm (φ.mapsTo y hy), mul_comm]

/-- The inverse metric in the new coordinates: `J g'⁻¹ Jᵀ = g⁻¹`. -/
theorem inverse_pullback (y : Fin n → ℝ) :
    (g.pullback φ).inverse y
      = (jacobian φ.toFun y)⁻¹ * g.inverse (φ.toFun y) * ((jacobian φ.toFun y)⁻¹)ᵀ := by
  change ((jacobian φ.toFun y)ᵀ * g.toFun (φ.toFun y) * jacobian φ.toFun y)⁻¹ = _
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv, ← Matrix.mul_assoc]
  rfl

/-- **The scalar curvature is a scalar.** -/
theorem scalarCurvature_pullback (hy : y ∈ φ.domain) :
    (g.pullback φ).scalarCurvature y = g.scalarCurvature (φ.toFun y) := by
  set J := jacobian φ.toFun y with hJ
  have hT : (J⁻¹)ᵀ * Jᵀ = 1 := by
    rw [← Matrix.transpose_mul, φ.jacobian_mul_inv hy, Matrix.transpose_one]
  have h : (g.pullback φ).inverse y * (g.pullback φ).ricci y
      = J⁻¹ * (g.inverse (φ.toFun y) * g.ricci (φ.toFun y) * J) := by
    rw [g.inverse_pullback φ y, g.ricci_pullback φ hy, ← hJ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (J⁻¹)ᵀ, hT, Matrix.one_mul]
  rw [scalarCurvature, h, Matrix.trace_mul_comm, Matrix.mul_assoc, φ.jacobian_mul_inv hy,
    Matrix.mul_one, scalarCurvature]

/-- **The Einstein tensor is a tensor**: `G'_bd = J^a_b J^c_d G_ac`. -/
theorem einstein_pullback (hy : y ∈ φ.domain) :
    (g.pullback φ).einstein y
      = (jacobian φ.toFun y)ᵀ * g.einstein (φ.toFun y) * jacobian φ.toFun y := by
  have h : (g.pullback φ).toFun y
      = (jacobian φ.toFun y)ᵀ * g.toFun (φ.toFun y) * jacobian φ.toFun y := rfl
  rw [einstein, einstein, g.ricci_pullback φ hy, g.scalarCurvature_pullback φ hy, h,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- The Einstein tensor with upper indices: `J G'^.. Jᵀ = G^..`. -/
theorem einsteinUpper_pullback (hy : y ∈ φ.domain) :
    jacobian φ.toFun y * (g.pullback φ).einsteinUpper y * (jacobian φ.toFun y)ᵀ
      = g.einsteinUpper (φ.toFun y) := by
  set J := jacobian φ.toFun y with hJ
  have h1 : J * J⁻¹ = 1 := φ.jacobian_mul_inv hy
  have hT : (J⁻¹)ᵀ * Jᵀ = 1 := by
    rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  rw [einsteinUpper, g.inverse_pullback φ y, g.einstein_pullback φ hy, ← hJ, einsteinUpper]
  simp only [Matrix.mul_assoc]
  simp only [hT, Matrix.mul_one, ← Matrix.mul_assoc J J⁻¹, h1, Matrix.one_mul,
    ← Matrix.mul_assoc (J⁻¹)ᵀ]

end ChartMetric

end PhysicsMath.Mathematics.PseudoRiemannian
