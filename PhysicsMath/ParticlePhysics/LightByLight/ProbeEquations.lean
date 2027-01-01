module

public import PhysicsMath.Electromagnetism.NonlinearVacuum.Birefringence

/-!
# A weak probe wave on constant fields: the linearized equations

In the theory with the Lagrangian `S + c₁S² + c₂P²` small fields `e`, `b` on constant fields
`(E₀, B₀)` obey the linear equations with `probeDisplacement` and `probeMagnetizing`, which are the
linear parts of `D` and `H`.

## Physical assumptions
The equations of `Electromagnetism/NonlinearVacuum/Equations.lean` with the Lagrangian of fourth
order, an input, linearized about a constant background.

## Main definitions
- `quarticTheory`, `probeDisplacement`, `probeMagnetizing`, `IsProbeSolution`

## Main results
- `hasDerivAt_displacement_probe`, `hasDerivAt_magnetizingField_probe`: the linearization
- `probe_equations_cosineWave`, `isProbeSolution_cosineWave_iff`: plane waves

## Not covered
The derivation of the Lagrangian from quantum electrodynamics.

## References
- J. I. Latorre, P. Pascual, R. Tarrach, *Speed of light in non-trivial vacua*, Nucl. Phys. B
  **437**, 60 (1995)
- S. L. Adler, *Photon splitting and photon dispersion in a strong magnetic field*, Ann. Phys.
  **67**, 599 (1971)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.LightByLight

open Real Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.Electromagnetism.NonlinearVacuum PhysicsMath.Electromagnetism.Electrostatics

variable {c₁ c₂ : ℝ} {E₀ B₀ : Space}

/-- The Lagrangian `S + c₁S² + c₂P²`. -/
def quarticTheory (c₁ c₂ S P : ℝ) : ℝ := S + c₁ * S ^ 2 + c₂ * P ^ 2

/-- The linear part of the displacement in the probe `(e, b)` on the background `(E₀, B₀)`. -/
noncomputable def probeDisplacement (c₁ c₂ : ℝ) (E₀ B₀ e b : Space) : Space :=
  (1 + 2 * c₁ * fieldInvariantS E₀ B₀) • e + (2 * c₂ * fieldInvariantP E₀ B₀) • b
    + (2 * c₁ * (E₀ ⬝ᵥ e - B₀ ⬝ᵥ b)) • E₀ + (2 * c₂ * (E₀ ⬝ᵥ b + B₀ ⬝ᵥ e)) • B₀

/-- The linear part of the magnetizing field in the probe `(e, b)` on the background
`(E₀, B₀)`. -/
noncomputable def probeMagnetizing (c₁ c₂ : ℝ) (E₀ B₀ e b : Space) : Space :=
  (1 + 2 * c₁ * fieldInvariantS E₀ B₀) • b - (2 * c₂ * fieldInvariantP E₀ B₀) • e
    + (2 * c₁ * (E₀ ⬝ᵥ e - B₀ ⬝ᵥ b)) • B₀ - (2 * c₂ * (E₀ ⬝ᵥ b + B₀ ⬝ᵥ e)) • E₀

/-! ### The linearization -/

private theorem derivS_quarticTheory (c₁ c₂ S P : ℝ) :
    derivS (quarticTheory c₁ c₂) S P = 1 + 2 * c₁ * S := by
  refine (((hasDerivAt_id S).add ((hasDerivAt_pow 2 S).const_mul c₁)).add_const
    (c₂ * P ^ 2)).deriv.trans ?_
  rw [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
  ring

private theorem derivP_quarticTheory (c₁ c₂ S P : ℝ) :
    derivP (quarticTheory c₁ c₂) S P = 2 * c₂ * P := by
  refine (((hasDerivAt_pow 2 P).const_mul c₂).const_add (S + c₁ * S ^ 2)).deriv.trans ?_
  rw [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
  ring

private theorem hasDerivAt_invariants_probe (E₀ B₀ e b : Space) :
    HasDerivAt (fun t : ℝ => fieldInvariantS (E₀ + t • e) (B₀ + t • b))
        (E₀ ⬝ᵥ e - B₀ ⬝ᵥ b) 0
      ∧ HasDerivAt (fun t : ℝ => fieldInvariantP (E₀ + t • e) (B₀ + t • b))
        (E₀ ⬝ᵥ b + B₀ ⬝ᵥ e) 0 := by
  have hq : ∀ a₀ a₁ a₂ : ℝ, HasDerivAt (fun t : ℝ => a₀ + t * a₁ + t ^ 2 * a₂) a₁ 0 := by
    intro a₀ a₁ a₂
    refine (((hasDerivAt_id (0 : ℝ)).mul_const a₁).const_add a₀ |>.add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const a₂)).congr_deriv ?_
    simp
  constructor
  · have h : (fun t : ℝ => fieldInvariantS (E₀ + t • e) (B₀ + t • b))
        = fun t => fieldInvariantS E₀ B₀ + t * (E₀ ⬝ᵥ e - B₀ ⬝ᵥ b)
          + t ^ 2 * fieldInvariantS e b := by
      funext t
      simp only [fieldInvariantS, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, dotProduct_comm e E₀, dotProduct_comm b B₀]
      ring
    rw [h]
    exact hq _ _ _
  · have h : (fun t : ℝ => fieldInvariantP (E₀ + t • e) (B₀ + t • b))
        = fun t => fieldInvariantP E₀ B₀ + t * (E₀ ⬝ᵥ b + B₀ ⬝ᵥ e)
          + t ^ 2 * fieldInvariantP e b := by
      funext t
      simp only [fieldInvariantP, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, dotProduct_comm e B₀]
      ring
    rw [h]
    exact hq _ _ _

/-- **`probeDisplacement` is the linear part of the displacement** on the background. -/
theorem hasDerivAt_displacement_probe (c₁ c₂ : ℝ) (E₀ B₀ e b : Space) :
    HasDerivAt (fun t : ℝ => displacement (quarticTheory c₁ c₂) (E₀ + t • e) (B₀ + t • b))
      (probeDisplacement c₁ c₂ E₀ B₀ e b) 0 := by
  obtain ⟨hS, hP⟩ := hasDerivAt_invariants_probe E₀ B₀ e b
  have hv : ∀ x y : Space, HasDerivAt (fun t : ℝ => x + t • y) y 0 := fun x y => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
  have h := (((hS.const_mul (2 * c₁)).const_add 1).smul (hv E₀ e)).add
    ((hP.const_mul (2 * c₂)).smul (hv B₀ b))
  have e' : (fun t : ℝ => displacement (quarticTheory c₁ c₂) (E₀ + t • e) (B₀ + t • b))
      = fun t => (1 + 2 * c₁ * fieldInvariantS (E₀ + t • e) (B₀ + t • b)) • (E₀ + t • e)
        + (2 * c₂ * fieldInvariantP (E₀ + t • e) (B₀ + t • b)) • (B₀ + t • b) := by
    funext t
    rw [displacement, derivS_quarticTheory, derivP_quarticTheory]
  rw [e']
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero, probeDisplacement]
  module

/-- **`probeMagnetizing` is the linear part of the magnetizing field** on the background. -/
theorem hasDerivAt_magnetizingField_probe (c₁ c₂ : ℝ) (E₀ B₀ e b : Space) :
    HasDerivAt (fun t : ℝ => magnetizingField (quarticTheory c₁ c₂) (E₀ + t • e) (B₀ + t • b))
      (probeMagnetizing c₁ c₂ E₀ B₀ e b) 0 := by
  obtain ⟨hS, hP⟩ := hasDerivAt_invariants_probe E₀ B₀ e b
  have hv : ∀ x y : Space, HasDerivAt (fun t : ℝ => x + t • y) y 0 := fun x y => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
  have h := (((hS.const_mul (2 * c₁)).const_add 1).smul (hv B₀ b)).sub
    ((hP.const_mul (2 * c₂)).smul (hv E₀ e))
  have e' : (fun t : ℝ => magnetizingField (quarticTheory c₁ c₂) (E₀ + t • e) (B₀ + t • b))
      = fun t => (1 + 2 * c₁ * fieldInvariantS (E₀ + t • e) (B₀ + t • b)) • (B₀ + t • b)
        - (2 * c₂ * fieldInvariantP (E₀ + t • e) (B₀ + t • b)) • (E₀ + t • e) := by
    funext t
    rw [magnetizingField, derivS_quarticTheory, derivP_quarticTheory]
  rw [e']
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero, probeMagnetizing]
  module

/-- The **linearized equations** on the background `(E₀, B₀)`. -/
structure IsProbeSolution (c₁ c₂ : ℝ) (E₀ B₀ : Space) (e b : FourVector → Space) : Prop where
  /-- `e` is differentiable. -/
  differentiable_e : Differentiable ℝ e
  /-- `b` is differentiable. -/
  differentiable_b : Differentiable ℝ b
  /-- `∇·d = 0`. -/
  gauss : ∀ x, spatialDiv (fun y => probeDisplacement c₁ c₂ E₀ B₀ (e y) (b y)) x = 0
  /-- `∇×h - ∂_t d = 0`. -/
  ampere : ∀ x i, spatialCurl (fun y => probeMagnetizing c₁ c₂ E₀ B₀ (e y) (b y)) x i
    - partialDeriv 0 (fun y => probeDisplacement c₁ c₂ E₀ B₀ (e y) (b y) i) x = 0
  /-- `∇·b = 0`. -/
  gauss_magnetic : ∀ x, spatialDiv b x = 0
  /-- `∇×e + ∂_t b = 0`. -/
  faraday : ∀ x i, spatialCurl e x i + partialDeriv 0 (fun y => b y i) x = 0

/-! ### Plane waves -/

private theorem hasDerivAt_cos_smul (a : Space) (s : ℝ) :
    HasDerivAt (fun t => cos t • a) (-sin s • a) s :=
  (hasDerivAt_cos s).smul_const a

private theorem probeDisplacement_cosineWave (ω : ℝ) (k e₁ b₁ : Space) :
    (fun y => probeDisplacement c₁ c₂ E₀ B₀ (cosineWave ω k e₁ y) (cosineWave ω k b₁ y))
      = cosineWave ω k (probeDisplacement c₁ c₂ E₀ B₀ e₁ b₁) := by
  funext y
  simp only [probeDisplacement, cosineWave, dotProduct_smul, smul_eq_mul]
  module

private theorem probeMagnetizing_cosineWave (ω : ℝ) (k e₁ b₁ : Space) :
    (fun y => probeMagnetizing c₁ c₂ E₀ B₀ (cosineWave ω k e₁ y) (cosineWave ω k b₁ y))
      = cosineWave ω k (probeMagnetizing c₁ c₂ E₀ B₀ e₁ b₁) := by
  funext y
  simp only [probeMagnetizing, cosineWave, dotProduct_smul, smul_eq_mul]
  module

private theorem spatialDiv_cosineWave (ω : ℝ) (k a : Space) (x : FourVector) :
    spatialDiv (cosineWave ω k a) x = -sin (wavePhase ω k x) * (k ⬝ᵥ a) := by
  unfold cosineWave
  rw [spatialDiv_wave (F := fun t => cos t • a) (hasDerivAt_cos_smul a _), dotProduct_smul,
    smul_eq_mul]

private theorem spatialCurl_cosineWave (ω : ℝ) (k a : Space) (x : FourVector) :
    spatialCurl (cosineWave ω k a) x = -sin (wavePhase ω k x) • (k ⨯₃ a) := by
  unfold cosineWave
  rw [spatialCurl_wave (F := fun t => cos t • a) (hasDerivAt_cos_smul a _), map_smul]

private theorem partialDeriv_cosineWave (ω : ℝ) (k a : Space) (x : FourVector) (i : Fin 3) :
    partialDeriv 0 (fun y => cosineWave ω k a y i) x
      = -ω * (-sin (wavePhase ω k x) * a i) := by
  unfold cosineWave
  rw [partialDeriv_zero_wave (F := fun t => cos t • a) (hasDerivAt_cos_smul a _),
    Pi.smul_apply, smul_eq_mul]

/-- **The equations for two plane waves**: the left-hand sides of Gauss's and Ampère's laws are
`-sin(k·x - ωt)` times `k·d₁` and `k × h₁ + ω d₁`. -/
theorem probe_equations_cosineWave (c₁ c₂ ω : ℝ) (E₀ B₀ k e₁ b₁ : Space) (x : FourVector) :
    spatialDiv (fun y => probeDisplacement c₁ c₂ E₀ B₀ (cosineWave ω k e₁ y)
        (cosineWave ω k b₁ y)) x
      = -sin (wavePhase ω k x) * (k ⬝ᵥ probeDisplacement c₁ c₂ E₀ B₀ e₁ b₁)
    ∧ ∀ i, spatialCurl (fun y => probeMagnetizing c₁ c₂ E₀ B₀ (cosineWave ω k e₁ y)
          (cosineWave ω k b₁ y)) x i
        - partialDeriv 0 (fun y => probeDisplacement c₁ c₂ E₀ B₀ (cosineWave ω k e₁ y)
          (cosineWave ω k b₁ y) i) x
      = -sin (wavePhase ω k x) * (k ⨯₃ probeMagnetizing c₁ c₂ E₀ B₀ e₁ b₁
          + ω • probeDisplacement c₁ c₂ E₀ B₀ e₁ b₁) i := by
  refine ⟨by rw [probeDisplacement_cosineWave, spatialDiv_cosineWave], fun i => ?_⟩
  have e : (fun y => probeDisplacement c₁ c₂ E₀ B₀ (cosineWave ω k e₁ y)
      (cosineWave ω k b₁ y) i)
        = fun y => cosineWave ω k (probeDisplacement c₁ c₂ E₀ B₀ e₁ b₁) y i :=
    funext fun y => congrFun (congrFun (probeDisplacement_cosineWave ω k e₁ b₁) y) i
  rw [e, probeMagnetizing_cosineWave, spatialCurl_cosineWave, partialDeriv_cosineWave]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Two plane waves solve the linearized equations exactly if their amplitudes obey the
algebraic equations. -/
theorem isProbeSolution_cosineWave_iff {ω : ℝ} {k e₁ b₁ : Space} :
    IsProbeSolution c₁ c₂ E₀ B₀ (cosineWave ω k e₁) (cosineWave ω k b₁) ↔
      k ⬝ᵥ probeDisplacement c₁ c₂ E₀ B₀ e₁ b₁ = 0
        ∧ k ⨯₃ probeMagnetizing c₁ c₂ E₀ B₀ e₁ b₁
          + ω • probeDisplacement c₁ c₂ E₀ B₀ e₁ b₁ = 0
        ∧ k ⬝ᵥ b₁ = 0 ∧ k ⨯₃ e₁ - ω • b₁ = 0 := by
  have hdiff : ∀ a : Space, Differentiable ℝ (cosineWave ω k a) := fun a =>
    ((wavePhase ω k).differentiable.cos).smul_const a
  have H := fun x => probe_equations_cosineWave c₁ c₂ ω E₀ B₀ k e₁ b₁ x
  have F : ∀ x i, spatialCurl (cosineWave ω k e₁) x i
      + partialDeriv 0 (fun y => cosineWave ω k b₁ y i) x
        = -sin (wavePhase ω k x) * (k ⨯₃ e₁ - ω • b₁) i := fun x i => by
    rw [spatialCurl_cosineWave, partialDeriv_cosineWave]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro h
    -- a point at which the sine is `1`, unless the wave is a constant
    by_cases h0 : k = 0 ∧ ω = 0
    · obtain ⟨rfl, rfl⟩ := h0
      simp
    obtain ⟨x, hx⟩ : ∃ x : FourVector, sin (wavePhase ω k x) = 1 := by
      by_cases hk : k = 0
      · have hω : ω ≠ 0 := fun h => h0 ⟨hk, h⟩
        refine ⟨Fin.cons (-(π / 2) / ω) 0, ?_⟩
        rw [wavePhase_apply, hk, zero_dotProduct, Fin.cons_zero, mul_div_cancel₀ _ hω, zero_sub,
          neg_neg, sin_pi_div_two]
      have hkk : k ⬝ᵥ k ≠ 0 := fun h0 => hk (dotProduct_self_eq_zero.1 h0)
      refine ⟨Fin.cons 0 ((π / 2 / (k ⬝ᵥ k)) • k), ?_⟩
      have h1 : spatial (Fin.cons 0 ((π / 2 / (k ⬝ᵥ k)) • k) : FourVector)
          = (π / 2 / (k ⬝ᵥ k)) • k := by
        funext i
        rw [spatial_apply, Fin.cons_succ]
      rw [wavePhase_apply, h1, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hkk, Fin.cons_zero,
        mul_zero, sub_zero, sin_pi_div_two]
    refine ⟨?_, funext fun i => ?_, ?_, funext fun i => ?_⟩
    · have := (H x).1.symm.trans (h.gauss x)
      rwa [hx, neg_one_mul, neg_eq_zero] at this
    · have := ((H x).2 i).symm.trans (h.ampere x i)
      rwa [hx, neg_one_mul, neg_eq_zero] at this
    · have := (spatialDiv_cosineWave ω k b₁ x).symm.trans (h.gauss_magnetic x)
      rwa [hx, neg_one_mul, neg_eq_zero] at this
    · have := (F x i).symm.trans (h.faraday x i)
      rwa [hx, neg_one_mul, neg_eq_zero] at this
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨hdiff _, hdiff _, fun y => ?_, fun y i => ?_, fun y => ?_, fun y i => ?_⟩
    · rw [(H y).1, h1, mul_zero]
    · rw [(H y).2 i, h2, Pi.zero_apply, mul_zero]
    · rw [spatialDiv_cosineWave, h3, mul_zero]
    · rw [F, h4, Pi.zero_apply, mul_zero]

end PhysicsMath.ParticlePhysics.LightByLight
