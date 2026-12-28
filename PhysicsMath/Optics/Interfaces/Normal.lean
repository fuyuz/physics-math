module

public import PhysicsMath.Optics.Interfaces.Postulates

/-!
# The normal components, and real parts

The normal components of `D = εE` and `B` need no postulate of their own: their time derivatives
are continuous at the interface by Faraday's and Ampère's laws and the continuity of the
tangential components. Also, a real-linear map applied to a solution gives a solution, so that the
real and imaginary parts of a complex solution are physical solutions.

## Physical assumptions
- `SolvesInterface`, `Postulates.lean`.

## Main results
- `SolvesInterface.partialDeriv_normal_B`, `SolvesInterface.partialDeriv_normal_D`:
  `∂_t B_z` and `∂_t D_z` are continuous at the interface
- `SolvesInterface.map`: invariance under real-linear maps, such as the real part
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff

namespace PhysicsMath.Optics.Interfaces

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]
variable {M₁ M₂ : Medium} {E₁ B₁ E₂ B₂ : VectorField V} {x : FourVector}

/-- Functions that agree on the interface have the same derivatives along it. -/
theorem partialDeriv_eq_of_eq_on_interface {f g : FourVector → V} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (h : ∀ y : FourVector, y 3 = 0 → f y = g y) (hx : x 3 = 0)
    {μ : Fin 4} (hμ : μ ≠ 3) : partialDeriv μ f x = partialDeriv μ g x := by
  have hline : ∀ {f : FourVector → V}, Differentiable ℝ f →
      HasDerivAt (fun s : ℝ => f (x + s • Pi.single μ 1)) (partialDeriv μ f x) 0 := by
    intro f hf
    have h1 : HasDerivAt (fun s : ℝ => x + s • (Pi.single μ 1 : FourVector)) (Pi.single μ 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single μ 1 : FourVector)).const_add x
    have h2 := (hf (x + (0 : ℝ) • Pi.single μ 1)).hasFDerivAt.comp_hasDerivAt 0 h1
    simp only [zero_smul, add_zero] at h2
    exact h2
  have heq : (fun s : ℝ => f (x + s • Pi.single μ 1)) = fun s => g (x + s • Pi.single μ 1) := by
    funext s
    refine h _ ?_
    simp [hx, hμ.symm]
  exact (heq ▸ hline hf).unique (hline hg)

/-- The time derivative of the normal component of `B` is continuous at the interface. -/
theorem SolvesInterface.partialDeriv_normal_B (h : SolvesInterface M₁ M₂ E₁ B₁ E₂ B₂)
    (hx : x 3 = 0) :
    partialDeriv 0 (fun y => B₁ y 2) x = partialDeriv 0 (fun y => B₂ y 2) x := by
  have hd₁ : ∀ i, Differentiable ℝ fun y => E₁ y i := fun i =>
    differentiable_pi.1 (h.contDiff_E₁.differentiable one_ne_zero) i
  have hd₂ : ∀ i, Differentiable ℝ fun y => E₂ y i := fun i =>
    differentiable_pi.1 (h.contDiff_E₂.differentiable one_ne_zero) i
  have h1 := (h.maxwell₁ x hx.le).faraday 2
  have h2 := (h.maxwell₂ x hx.ge).faraday 2
  have ha : partialDeriv 1 (fun y => E₁ y 1) x = partialDeriv 1 (fun y => E₂ y 1) x :=
    partialDeriv_eq_of_eq_on_interface (hd₁ 1) (hd₂ 1) (fun y hy => (h.tangential_E y hy).2) hx
      (by decide)
  have hb : partialDeriv 2 (fun y => E₁ y 0) x = partialDeriv 2 (fun y => E₂ y 0) x :=
    partialDeriv_eq_of_eq_on_interface (hd₁ 0) (hd₂ 0) (fun y hy => (h.tangential_E y hy).1) hx
      (by decide)
  change partialDeriv 1 (fun y => E₁ y 1) x - partialDeriv 2 (fun y => E₁ y 0) x = _ at h1
  change partialDeriv 1 (fun y => E₂ y 1) x - partialDeriv 2 (fun y => E₂ y 0) x = _ at h2
  rw [ha, hb, h2] at h1
  exact (neg_injective h1).symm

/-- The time derivative of the normal component of `D = εE` is continuous at the interface. -/
theorem SolvesInterface.partialDeriv_normal_D (h : SolvesInterface M₁ M₂ E₁ B₁ E₂ B₂)
    (hx : x 3 = 0) :
    M₁.ε • partialDeriv 0 (fun y => E₁ y 2) x = M₂.ε • partialDeriv 0 (fun y => E₂ y 2) x := by
  have hd₁ : ∀ i, Differentiable ℝ fun y => B₁ y i := fun i =>
    differentiable_pi.1 (h.contDiff_B₁.differentiable one_ne_zero) i
  have hd₂ : ∀ i, Differentiable ℝ fun y => B₂ y i := fun i =>
    differentiable_pi.1 (h.contDiff_B₂.differentiable one_ne_zero) i
  have hH : ∀ (i : Fin 3) (ν : Fin 4), ν ≠ 3 →
      (∀ y : FourVector, y 3 = 0 → M₁.μ⁻¹ • B₁ y i = M₂.μ⁻¹ • B₂ y i) →
      M₁.μ⁻¹ • partialDeriv ν (fun y => B₁ y i) x
        = M₂.μ⁻¹ • partialDeriv ν (fun y => B₂ y i) x := by
    intro i ν hν hc
    have hs : ∀ {f : FourVector → V}, Differentiable ℝ f → ∀ c : ℝ,
        partialDeriv ν (fun y => c • f y) x = c • partialDeriv ν f x := by
      intro f hf c
      simp only [partialDeriv, fderiv_fun_const_smul (hf x), _root_.smul_apply]
    rw [← hs (hd₁ i), ← hs (hd₂ i)]
    exact partialDeriv_eq_of_eq_on_interface ((hd₁ i).const_smul _) ((hd₂ i).const_smul _) hc hx hν
  have ha := hH 1 1 (by decide) fun y hy => (h.tangential_H y hy).2
  have hb := hH 0 2 (by decide) fun y hy => (h.tangential_H y hy).1
  have h1 := (h.maxwell₁ x hx.le).ampere 2
  have h2 := (h.maxwell₂ x hx.ge).ampere 2
  change M₁.μ⁻¹ • (partialDeriv 1 (fun y => B₁ y 1) x - partialDeriv 2 (fun y => B₁ y 0) x)
    = _ at h1
  change M₂.μ⁻¹ • (partialDeriv 1 (fun y => B₂ y 1) x - partialDeriv 2 (fun y => B₂ y 0) x)
    = _ at h2
  rw [← h1, ← h2, smul_sub, smul_sub, ha, hb]

theorem partialDeriv_clm_comp (L : V →L[ℝ] W) {f : FourVector → V}
    (hf : DifferentiableAt ℝ f x) (μ : Fin 4) :
    partialDeriv μ (fun y => L (f y)) x = L (partialDeriv μ f x) := by
  have h : fderiv ℝ (fun y => L (f y)) x = L.comp (fderiv ℝ f x) :=
    (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  simp only [partialDeriv, h, ContinuousLinearMap.comp_apply]

/-- Applying a real-linear map to every component of the fields. -/
def mapField (L : V →L[ℝ] W) (F : VectorField V) : VectorField W :=
  fun x i => L (F x i)

theorem contDiff_mapField (L : V →L[ℝ] W) {F : VectorField V} {n : ℕ∞ω} (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (mapField L F) :=
  contDiff_pi.2 fun i => L.contDiff.comp (contDiff_pi.1 hF i)

theorem MaxwellAt.map {M : Medium} {E B : VectorField V} (h : MaxwellAt M E B x)
    (hE : Differentiable ℝ E) (hB : Differentiable ℝ B) (L : V →L[ℝ] W) :
    MaxwellAt M (mapField L E) (mapField L B) x := by
  have hdE : ∀ (i : Fin 3) (μ : Fin 4), partialDeriv μ (fun y => mapField L E y i) x
      = L (partialDeriv μ (fun y => E y i) x) := fun i μ =>
    partialDeriv_clm_comp L (differentiable_pi.1 hE i x) μ
  have hdB : ∀ (i : Fin 3) (μ : Fin 4), partialDeriv μ (fun y => mapField L B y i) x
      = L (partialDeriv μ (fun y => B y i) x) := fun i μ =>
    partialDeriv_clm_comp L (differentiable_pi.1 hB i x) μ
  have hcE : ∀ i, spatialCurl (mapField L E) x i = L (spatialCurl E x i) := fun i => by
    fin_cases i <;> simp [spatialCurl, hdE]
  have hcB : ∀ i, spatialCurl (mapField L B) x i = L (spatialCurl B x i) := fun i => by
    fin_cases i <;> simp [spatialCurl, hdB]
  have hvE : spatialDiv (mapField L E) x = L (spatialDiv E x) := by
    simp only [spatialDiv, hdE, map_sum]
  have hvB : spatialDiv (mapField L B) x = L (spatialDiv B x) := by
    simp only [spatialDiv, hdB, map_sum]
  refine ⟨?_, fun i => ?_, ?_, fun i => ?_⟩
  · rw [hvE, ← map_smul, h.gauss, map_zero]
  · rw [hcB, hdE, ← map_smul, ← map_smul, h.ampere i]
  · rw [hvB, h.gauss_magnetism, map_zero]
  · rw [hcE, hdB, h.faraday i, map_neg]

/-- A real-linear map, such as the real or the imaginary part, maps solutions to solutions. -/
theorem SolvesInterface.map (h : SolvesInterface M₁ M₂ E₁ B₁ E₂ B₂) (L : V →L[ℝ] W) :
    SolvesInterface M₁ M₂ (mapField L E₁) (mapField L B₁) (mapField L E₂) (mapField L B₂) where
  contDiff_E₁ := contDiff_mapField L h.contDiff_E₁
  contDiff_B₁ := contDiff_mapField L h.contDiff_B₁
  contDiff_E₂ := contDiff_mapField L h.contDiff_E₂
  contDiff_B₂ := contDiff_mapField L h.contDiff_B₂
  maxwell₁ x hx := (h.maxwell₁ x hx).map (h.contDiff_E₁.differentiable one_ne_zero)
    (h.contDiff_B₁.differentiable one_ne_zero) L
  maxwell₂ x hx := (h.maxwell₂ x hx).map (h.contDiff_E₂.differentiable one_ne_zero)
    (h.contDiff_B₂.differentiable one_ne_zero) L
  tangential_E x hx :=
    ⟨congrArg L (h.tangential_E x hx).1, congrArg L (h.tangential_E x hx).2⟩
  tangential_H x hx := by
    constructor
    · simp only [mapField, ← map_smul, (h.tangential_H x hx).1]
    · simp only [mapField, ← map_smul, (h.tangential_H x hx).2]

end PhysicsMath.Optics.Interfaces
