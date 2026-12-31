module

public import PhysicsMath.Electromagnetism.NonlinearVacuum.Equations

/-!
# Small waves on a constant magnetic field: two indices of refraction

On a constant magnetic field `B₀` small fields `e`, `b` obey Maxwell's equations of a linear
medium with `d = γ e + β (e·B₀) B₀` and `h = γ b - α (B₀·b) B₀`, where `γ = L_S`, `α = L_SS` and
`β = L_PP` at `S = -B₀²/2`, `P = 0`; these are the linear parts of `D` and `H`. A wave that runs at
a right angle to `B₀` has the index of refraction

* `n² = 1 + L_PP B₀²/L_S` with its electric field along `B₀`,
* `n² = L_S/(L_S - L_SS B₀²)` with its magnetic field along `B₀`.

The two differ in general: birefringence. Without second derivatives of `L` there is no effect.

## Physical assumptions
The equations of `Equations.lean`, linearized about a constant magnetic field. The background is
assumed to be a point with `L_P = L_SP = L_PS = 0`, as holds for a Lagrangian that is even in `P`.

## Main definitions
- `IsBackground`: the values of the derivatives of `L` at the field `B₀`
- `linearDisplacement`, `linearMagnetizing`, `IsLinearSolution`, `cosineWave`

## Main results
- `IsBackground.hasDerivAt_displacement`, `IsBackground.hasDerivAt_magnetizingField`:
  **`d` and `h` are the linear parts of `D` and `H`**
- `exists_isLinearSolution_parallel_iff`, `exists_isLinearSolution_perpendicular_iff`:
  **the two dispersion relations**

## References
- R. Baier, P. Breitenlohner, *The vacuum refraction index in the presence of external fields*,
  Nuovo Cimento B **47**, 117 (1967)
- S. L. Adler, *Photon splitting and photon dispersion in a strong magnetic field*, Ann. Phys.
  **67**, 599 (1971)
- G. Boillat, *Nonlinear Electrodynamics: Lagrangians and Equations of Motion*, J. Math. Phys.
  **11**, 941 (1970)
-/

@[expose] public section

namespace PhysicsMath.Electromagnetism.NonlinearVacuum

open Real Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Electrostatics

/-- The **derivatives of `L` at a constant magnetic field** `B₀`: `L_S = γ`, `L_SS = α`,
`L_PP = β`, and `L_P = L_SP = L_PS = 0`. -/
structure IsBackground (L : ℝ → ℝ → ℝ) (B₀ : Space) (γ α β : ℝ) : Prop where
  /-- `L_S = γ`. -/
  derivS_eq : derivS L (-(B₀ ⬝ᵥ B₀) / 2) 0 = γ
  /-- `L_P = 0`. -/
  derivP_eq : derivP L (-(B₀ ⬝ᵥ B₀) / 2) 0 = 0
  /-- `L_SS = α` and `L_SP = 0`. -/
  hasFDerivAt_derivS : HasFDerivAt (fun p : ℝ × ℝ => derivS L p.1 p.2)
    (α • ContinuousLinearMap.fst ℝ ℝ ℝ) (-(B₀ ⬝ᵥ B₀) / 2, 0)
  /-- `L_PP = β` and `L_PS = 0`. -/
  hasFDerivAt_derivP : HasFDerivAt (fun p : ℝ × ℝ => derivP L p.1 p.2)
    (β • ContinuousLinearMap.snd ℝ ℝ ℝ) (-(B₀ ⬝ᵥ B₀) / 2, 0)

/-- The linear part `d = γ e + β (e·B₀) B₀` of the displacement. -/
def linearDisplacement (γ β : ℝ) (B₀ e : Space) : Space := γ • e + (β * (e ⬝ᵥ B₀)) • B₀

/-- The linear part `h = γ b - α (B₀·b) B₀` of the magnetizing field. -/
def linearMagnetizing (γ α : ℝ) (B₀ b : Space) : Space := γ • b - (α * (B₀ ⬝ᵥ b)) • B₀

namespace IsBackground

variable {L : ℝ → ℝ → ℝ} {B₀ : Space} {γ α β : ℝ}

private theorem hasDerivAt_invariants (e b : Space) :
    HasDerivAt (fun t : ℝ => (fieldInvariantS (t • e) (B₀ + t • b),
      fieldInvariantP (t • e) (B₀ + t • b))) (-(B₀ ⬝ᵥ b), e ⬝ᵥ B₀) 0 := by
  have hS : (fun t : ℝ => fieldInvariantS (t • e) (B₀ + t • b))
      = fun t => (t ^ 2 * (e ⬝ᵥ e - b ⬝ᵥ b) - 2 * t * (B₀ ⬝ᵥ b) - B₀ ⬝ᵥ B₀) / 2 := by
    funext t
    simp only [fieldInvariantS, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, dotProduct_comm b B₀]
    ring
  have hP : (fun t : ℝ => fieldInvariantP (t • e) (B₀ + t • b))
      = fun t => t * (e ⬝ᵥ B₀) + t ^ 2 * (e ⬝ᵥ b) := by
    funext t
    simp only [fieldInvariantP, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  refine HasDerivAt.prodMk ?_ ?_
  · rw [hS]
    refine ((((hasDerivAt_pow 2 (0 : ℝ)).mul_const _).sub
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const _)).sub_const _ |>.div_const 2
      ).congr_deriv ?_
    simp
    ring
  · rw [hP]
    refine (((hasDerivAt_id (0 : ℝ)).mul_const _).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)).congr_deriv ?_
    simp

private theorem point_eq (e b : Space) :
    (fieldInvariantS ((0 : ℝ) • e) (B₀ + (0 : ℝ) • b),
      fieldInvariantP ((0 : ℝ) • e) (B₀ + (0 : ℝ) • b)) = (-(B₀ ⬝ᵥ B₀) / 2, 0) := by
  simp [fieldInvariantS, fieldInvariantP]

private theorem hasDerivAt_coefficients (h : IsBackground L B₀ γ α β) (e b : Space) :
    HasDerivAt (fun t : ℝ => derivS L (fieldInvariantS (t • e) (B₀ + t • b))
        (fieldInvariantP (t • e) (B₀ + t • b))) (-(α * (B₀ ⬝ᵥ b))) 0
      ∧ HasDerivAt (fun t : ℝ => derivP L (fieldInvariantS (t • e) (B₀ + t • b))
        (fieldInvariantP (t • e) (B₀ + t • b))) (β * (e ⬝ᵥ B₀)) 0 := by
  constructor
  · have h1 := h.hasFDerivAt_derivS
    rw [← point_eq (B₀ := B₀) e b] at h1
    refine (h1.comp_hasDerivAt 0 (hasDerivAt_invariants e b)).congr_deriv ?_
    simp
  · have h1 := h.hasFDerivAt_derivP
    rw [← point_eq (B₀ := B₀) e b] at h1
    refine (h1.comp_hasDerivAt 0 (hasDerivAt_invariants e b)).congr_deriv ?_
    simp

/-- **`d` is the linear part of the displacement** at the field `B₀`. -/
theorem hasDerivAt_displacement (h : IsBackground L B₀ γ α β) (e b : Space) :
    HasDerivAt (fun t : ℝ => displacement L (t • e) (B₀ + t • b))
      (linearDisplacement γ β B₀ e) 0 := by
  obtain ⟨hS, hP⟩ := h.hasDerivAt_coefficients e b
  have h1 := (hS.smul ((hasDerivAt_id (0 : ℝ)).smul_const e)).add
    (hP.smul (((hasDerivAt_id (0 : ℝ)).smul_const b).const_add B₀))
  refine h1.congr_deriv ?_
  have h0 := point_eq (B₀ := B₀) e b
  rw [Prod.mk.injEq] at h0
  rw [h0.1, h0.2, h.derivS_eq, h.derivP_eq]
  simp only [id_eq, zero_smul, one_smul, smul_zero, add_zero, zero_add, linearDisplacement]

/-- **`h` is the linear part of the magnetizing field** at the field `B₀`. -/
theorem hasDerivAt_magnetizingField (h : IsBackground L B₀ γ α β) (e b : Space) :
    HasDerivAt (fun t : ℝ => magnetizingField L (t • e) (B₀ + t • b))
      (linearMagnetizing γ α B₀ b) 0 := by
  obtain ⟨hS, hP⟩ := h.hasDerivAt_coefficients e b
  have h1 := (hS.smul (((hasDerivAt_id (0 : ℝ)).smul_const b).const_add B₀)).sub
    (hP.smul ((hasDerivAt_id (0 : ℝ)).smul_const e))
  refine h1.congr_deriv ?_
  have h0 := point_eq (B₀ := B₀) e b
  rw [Prod.mk.injEq] at h0
  rw [h0.1, h0.2, h.derivS_eq, h.derivP_eq]
  simp only [id_eq, zero_smul, one_smul, smul_zero, add_zero, linearMagnetizing, neg_smul]
  rw [sub_zero, ← sub_eq_add_neg]

end IsBackground

/-- The **linearized equations** on the field `B₀`. -/
structure IsLinearSolution (γ α β : ℝ) (B₀ : Space) (e b : FourVector → Space) : Prop where
  /-- `e` is differentiable. -/
  differentiable_e : Differentiable ℝ e
  /-- `b` is differentiable. -/
  differentiable_b : Differentiable ℝ b
  /-- `∇·d = 0`. -/
  gauss : ∀ x, spatialDiv (fun y => linearDisplacement γ β B₀ (e y)) x = 0
  /-- `∇×h - ∂_t d = 0`. -/
  ampere : ∀ x i, spatialCurl (fun y => linearMagnetizing γ α B₀ (b y)) x i
    - partialDeriv 0 (fun y => linearDisplacement γ β B₀ (e y) i) x = 0
  /-- `∇·b = 0`. -/
  gauss_magnetic : ∀ x, spatialDiv b x = 0
  /-- `∇×e + ∂_t b = 0`. -/
  faraday : ∀ x i, spatialCurl e x i + partialDeriv 0 (fun y => b y i) x = 0

/-- The wave `a cos(k·x - ω t)`. -/
noncomputable def cosineWave (ω : ℝ) (k a : Space) : FourVector → Space :=
  fun x => cos (wavePhase ω k x) • a

private theorem hasDerivAt_cos_smul (a : Space) (s : ℝ) :
    HasDerivAt (fun t => cos t • a) (-sin s • a) s :=
  (hasDerivAt_cos s).smul_const a

/-- The equations for two cosine waves are the equations of their amplitudes. -/
private theorem isLinearSolution_cosineWave_iff {γ α β ω : ℝ} {B₀ k e₁ b₁ : Space} (hk : k ≠ 0) :
    IsLinearSolution γ α β B₀ (cosineWave ω k e₁) (cosineWave ω k b₁) ↔
      k ⬝ᵥ linearDisplacement γ β B₀ e₁ = 0
        ∧ k ⨯₃ linearMagnetizing γ α B₀ b₁ + ω • linearDisplacement γ β B₀ e₁ = 0
        ∧ k ⬝ᵥ b₁ = 0 ∧ k ⨯₃ e₁ - ω • b₁ = 0 := by
  have hD : (fun y => linearDisplacement γ β B₀ (cosineWave ω k e₁ y))
      = fun y => cos (wavePhase ω k y) • linearDisplacement γ β B₀ e₁ := by
    funext y
    simp only [linearDisplacement, cosineWave, smul_dotProduct, smul_eq_mul]
    module
  have hH : (fun y => linearMagnetizing γ α B₀ (cosineWave ω k b₁ y))
      = fun y => cos (wavePhase ω k y) • linearMagnetizing γ α B₀ b₁ := by
    funext y
    simp only [linearMagnetizing, cosineWave, dotProduct_smul, smul_eq_mul]
    module
  set d := linearDisplacement γ β B₀ e₁
  set h := linearMagnetizing γ α B₀ b₁
  have hdiv : ∀ (a : Space) x, spatialDiv (fun y => cos (wavePhase ω k y) • a) x
      = -sin (wavePhase ω k x) * (k ⬝ᵥ a) := fun a x => by
    rw [spatialDiv_wave (F := fun t => cos t • a) (hasDerivAt_cos_smul a _), dotProduct_smul,
      smul_eq_mul]
  have hcurl : ∀ (a : Space) x, spatialCurl (fun y => cos (wavePhase ω k y) • a) x
      = -sin (wavePhase ω k x) • (k ⨯₃ a) := fun a x => by
    rw [spatialCurl_wave (F := fun t => cos t • a) (hasDerivAt_cos_smul a _), map_smul]
  have ht : ∀ (a : Space) x i, partialDeriv 0 (fun y => (cos (wavePhase ω k y) • a) i) x
      = -ω * (-sin (wavePhase ω k x) * a i) := fun a x i => by
    rw [partialDeriv_zero_wave (F := fun t => cos t • a) (hasDerivAt_cos_smul a _),
      Pi.smul_apply, smul_eq_mul]
  have hdiff : ∀ a : Space, Differentiable ℝ (cosineWave ω k a) := fun a =>
    ((wavePhase ω k).differentiable.cos).smul_const a
  -- a point at which the sine is `1`
  obtain ⟨x, hx⟩ : ∃ x : FourVector, sin (wavePhase ω k x) = 1 := by
    have hkk : k ⬝ᵥ k ≠ 0 := fun h0 => hk (dotProduct_self_eq_zero.1 h0)
    refine ⟨Fin.cons 0 ((π / 2 / (k ⬝ᵥ k)) • k), ?_⟩
    have h1 : spatial (Fin.cons 0 ((π / 2 / (k ⬝ᵥ k)) • k) : FourVector)
        = (π / 2 / (k ⬝ᵥ k)) • k := by
      funext i
      rw [spatial_apply, Fin.cons_succ]
    rw [wavePhase_apply, h1, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hkk, Fin.cons_zero,
      mul_zero, sub_zero, sin_pi_div_two]
  constructor
  · intro H
    have h1 := H.gauss x
    have h2 := H.ampere x
    have h3 := H.gauss_magnetic x
    have h4 := H.faraday x
    rw [hD, hdiv, hx, neg_one_mul, neg_eq_zero] at h1
    unfold cosineWave at h3 h4
    rw [hdiv, hx, neg_one_mul, neg_eq_zero] at h3
    refine ⟨h1, funext fun i => ?_, h3, funext fun i => ?_⟩
    · have := h2 i
      have e : (fun z => linearDisplacement γ β B₀ (cosineWave ω k e₁ z) i)
          = fun z => (cos (wavePhase ω k z) • d) i := funext fun z => congrFun (congrFun hD z) i
      rw [hH, e, hcurl, ht, hx] at this
      simp only [Pi.smul_apply, smul_eq_mul] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination -this
    · have := h4 i
      rw [hcurl, ht, hx] at this
      simp only [Pi.smul_apply, smul_eq_mul] at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination -this
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨hdiff _, hdiff _, fun y => ?_, fun y i => ?_, fun y => ?_, fun y i => ?_⟩
    · rw [hD, hdiv, h1, mul_zero]
    · have e : (fun z => linearDisplacement γ β B₀ (cosineWave ω k e₁ z) i)
          = fun z => (cos (wavePhase ω k z) • d) i := funext fun z => congrFun (congrFun hD z) i
      rw [hH, e, hcurl, ht]
      have := congrFun h2 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination -sin (wavePhase ω k y) * this
    · unfold cosineWave
      rw [hdiv, h3, mul_zero]
    · unfold cosineWave
      rw [hcurl, ht]
      have := congrFun h4 i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination -sin (wavePhase ω k y) * this

/-- Unit vectors `m` along the direction of the wave and `z` along the background, at a right
angle to each other. -/
structure IsTransverseFrame (m z : Space) : Prop where
  /-- `m` is a unit vector. -/
  unit_dir : m ⬝ᵥ m = 1
  /-- `z` is a unit vector. -/
  unit_field : z ⬝ᵥ z = 1
  /-- They are perpendicular. -/
  orth : m ⬝ᵥ z = 0

namespace IsTransverseFrame

variable {m z : Space}

private theorem cross_ne_zero (h : IsTransverseFrame m z) : m ⨯₃ z ≠ 0 := fun h0 => by
  have h1 := cross_dot_cross m z m z
  rw [h0, zero_dotProduct, h.unit_dir, h.unit_field, h.orth, one_mul, zero_mul, sub_zero] at h1
  exact zero_ne_one h1

private theorem cross_cross (h : IsTransverseFrame m z) : m ⨯₃ (m ⨯₃ z) = -z := by
  rw [cross_cross_eq_smul_sub_smul', h.orth, h.unit_dir, zero_smul, one_smul, zero_sub]

end IsTransverseFrame

variable {γ α β ω κ B : ℝ} {m z : Space}

/-- **Electric field along `B₀`**: the wave with `e = z cos(κ m·x - ω t)` exists exactly if
`ω² (γ + β B²) = γ κ²`, that is `n² = κ²/ω² = 1 + β B²/γ`. -/
theorem exists_isLinearSolution_parallel_iff (h : IsTransverseFrame m z) (hγ : γ ≠ 0)
    (hκ : κ ≠ 0) :
    (∃ b₁ : Space, IsLinearSolution γ α β (B • z) (cosineWave ω (κ • m) z)
        (cosineWave ω (κ • m) b₁))
      ↔ ω ^ 2 * (γ + β * B ^ 2) = γ * κ ^ 2 := by
  have hm : m ≠ 0 := fun h0 => by
    have := h.unit_dir
    rw [h0, zero_dotProduct] at this
    exact zero_ne_one this
  have hk : κ • m ≠ 0 := smul_ne_zero hκ hm
  have hd : linearDisplacement γ β (B • z) z = (γ + β * B ^ 2) • z := by
    rw [linearDisplacement, dotProduct_smul, h.unit_field, smul_eq_mul, mul_one]
    module
  have hhb : ∀ c : ℝ, linearMagnetizing γ α (B • z) (c • (m ⨯₃ z)) = (γ * c) • (m ⨯₃ z) := by
    intro c
    rw [linearMagnetizing, smul_dotProduct, dotProduct_smul, dot_cross_self, smul_zero,
      smul_zero, mul_zero, zero_smul, sub_zero, smul_smul]
  have hamp : ∀ c : ℝ, (κ • m) ⨯₃ linearMagnetizing γ α (B • z) (c • (m ⨯₃ z))
      + ω • linearDisplacement γ β (B • z) z = (ω * (γ + β * B ^ 2) - κ * γ * c) • z := by
    intro c
    rw [hhb, hd]
    simp only [map_smul, LinearMap.smul_apply, h.cross_cross]
    module
  have hfar : (κ • m) ⨯₃ z = κ • (m ⨯₃ z) := by rw [map_smul, LinearMap.smul_apply]
  have hz : z ≠ 0 := fun h0 => by
    have := h.unit_field
    rw [h0, zero_dotProduct] at this
    exact zero_ne_one this
  simp only [isLinearSolution_cosineWave_iff hk]
  constructor
  · rintro ⟨b₁, -, h2, -, h4⟩
    rw [hfar, sub_eq_zero] at h4
    have hω : ω ≠ 0 := fun h0 => by
      rw [h0, zero_smul] at h4
      exact smul_ne_zero hκ h.cross_ne_zero h4
    have hb : b₁ = (κ / ω) • (m ⨯₃ z) := by
      rw [div_eq_inv_mul, mul_smul, h4, smul_smul, inv_mul_cancel₀ hω, one_smul]
    rw [hb, hamp, smul_eq_zero] at h2
    have h5 := h2.resolve_right hz
    field_simp at h5
    linear_combination h5
  · intro hr
    have hω : ω ≠ 0 := fun h0 => by
      rw [h0, zero_pow two_ne_zero, zero_mul] at hr
      exact mul_ne_zero hγ (pow_ne_zero 2 hκ) hr.symm
    refine ⟨(κ / ω) • (m ⨯₃ z), ?_, ?_, ?_, ?_⟩
    · rw [hd, smul_dotProduct, dotProduct_smul, h.orth, smul_zero, smul_zero]
    · rw [hamp]
      have e : ω * (γ + β * B ^ 2) - κ * γ * (κ / ω) = 0 := by
        field_simp
        linear_combination hr
      rw [e, zero_smul]
    · rw [smul_dotProduct, dotProduct_smul, dot_self_cross, smul_zero, smul_zero]
    · rw [hfar, smul_smul, mul_div_cancel₀ _ hω, sub_self]

/-- **Magnetic field along `B₀`**: the wave with `b = z cos(κ m·x - ω t)` exists exactly if
`ω² γ = κ² (γ - α B²)`, that is `n² = κ²/ω² = γ/(γ - α B²)`. -/
theorem exists_isLinearSolution_perpendicular_iff (h : IsTransverseFrame m z) (hγ : γ ≠ 0)
    (hκ : κ ≠ 0) :
    (∃ e₁ : Space, IsLinearSolution γ α β (B • z) (cosineWave ω (κ • m) e₁)
        (cosineWave ω (κ • m) z))
      ↔ ω ^ 2 * γ = κ ^ 2 * (γ - α * B ^ 2) := by
  have hm : m ≠ 0 := fun h0 => by
    have := h.unit_dir
    rw [h0, zero_dotProduct] at this
    exact zero_ne_one this
  have hk : κ • m ≠ 0 := smul_ne_zero hκ hm
  have hz : z ≠ 0 := fun h0 => by
    have := h.unit_field
    rw [h0, zero_dotProduct] at this
    exact zero_ne_one this
  have hhz : linearMagnetizing γ α (B • z) z = (γ - α * B ^ 2) • z := by
    rw [linearMagnetizing, smul_dotProduct, h.unit_field, smul_eq_mul, mul_one]
    module
  have hde : ∀ c : ℝ, linearDisplacement γ β (B • z) (c • (m ⨯₃ z)) = (γ * c) • (m ⨯₃ z) := by
    intro c
    rw [linearDisplacement, smul_dotProduct, dotProduct_smul,
      dotProduct_comm (m ⨯₃ z) z, dot_cross_self, smul_zero, smul_zero, mul_zero, zero_smul,
      add_zero, smul_smul]
  have hamp : ∀ c : ℝ, (κ • m) ⨯₃ linearMagnetizing γ α (B • z) z
      + ω • linearDisplacement γ β (B • z) (c • (m ⨯₃ z))
        = (κ * (γ - α * B ^ 2) + ω * γ * c) • (m ⨯₃ z) := by
    intro c
    rw [hhz, hde]
    simp only [map_smul, LinearMap.smul_apply]
    module
  have hfar : ∀ c : ℝ, (κ • m) ⨯₃ (c • (m ⨯₃ z)) = -(κ * c) • z := by
    intro c
    simp only [map_smul, LinearMap.smul_apply, h.cross_cross]
    module
  simp only [isLinearSolution_cosineWave_iff hk]
  constructor
  · rintro ⟨e₁, h1, h2, -, h4⟩
    rw [sub_eq_zero] at h4
    -- Gauss's law makes `e₁` transverse
    have hme : m ⬝ᵥ e₁ = 0 := by
      simp only [linearDisplacement, smul_dotProduct, dotProduct_add, dotProduct_smul, h.orth,
        mul_zero, add_zero, smul_eq_mul] at h1
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hγ)).resolve_left hκ
    have he : κ • e₁ = -(ω • (m ⨯₃ z)) := by
      have h5 := congrArg (fun v => m ⨯₃ v) h4
      simp only [map_smul, LinearMap.smul_apply] at h5
      rw [cross_cross_eq_smul_sub_smul', hme, h.unit_dir, zero_smul, one_smul, zero_sub,
        smul_neg] at h5
      rw [← h5, neg_neg]
    have he1 : e₁ = (-(ω / κ)) • (m ⨯₃ z) := by
      have h6 := congrArg (fun v => κ⁻¹ • v) he
      simp only [smul_smul, inv_mul_cancel₀ hκ, one_smul, smul_neg] at h6
      rw [h6, neg_smul, div_eq_inv_mul]
    rw [he1, hamp, smul_eq_zero] at h2
    have h7 := h2.resolve_right h.cross_ne_zero
    field_simp at h7
    linear_combination -h7
  · intro hr
    refine ⟨(-(ω / κ)) • (m ⨯₃ z), ?_, ?_, ?_, ?_⟩
    · rw [hde, smul_dotProduct, dotProduct_smul, dot_self_cross, smul_zero, smul_zero]
    · rw [hamp]
      have e : κ * (γ - α * B ^ 2) + ω * γ * -(ω / κ) = 0 := by
        field_simp
        linear_combination -hr
      rw [e, zero_smul]
    · rw [smul_dotProduct, h.orth, smul_zero]
    · have e : κ * -(ω / κ) = -ω := by
        field_simp
      rw [hfar, e, neg_neg, sub_self]

/-- **Without second derivatives there is no effect**: for `L_SS = L_PP = 0` both waves exist
exactly if `ω² = κ²`. -/
theorem exists_isLinearSolution_iff_of_second_derivs_eq_zero (h : IsTransverseFrame m z)
    (hγ : γ ≠ 0) (hκ : κ ≠ 0) :
    ((∃ b₁ : Space, IsLinearSolution γ 0 0 (B • z) (cosineWave ω (κ • m) z)
        (cosineWave ω (κ • m) b₁)) ↔ ω ^ 2 = κ ^ 2)
      ∧ ((∃ e₁ : Space, IsLinearSolution γ 0 0 (B • z) (cosineWave ω (κ • m) e₁)
        (cosineWave ω (κ • m) z)) ↔ ω ^ 2 = κ ^ 2) := by
  rw [exists_isLinearSolution_parallel_iff h hγ hκ,
    exists_isLinearSolution_perpendicular_iff h hγ hκ]
  rw [zero_mul, add_zero, sub_zero, mul_comm (κ ^ 2), mul_comm γ (κ ^ 2), mul_left_inj' hγ,
    and_self]

end PhysicsMath.Electromagnetism.NonlinearVacuum
