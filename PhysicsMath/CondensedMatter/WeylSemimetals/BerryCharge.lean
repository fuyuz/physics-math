module

public import PhysicsMath.CondensedMatter.WeylSemimetals.Node
public import PhysicsMath.Electromagnetism.Electrostatics.Coulomb
public import PhysicsMath.Mathematics.EllipsoidSphereIntegral
public import PhysicsMath.Mathematics.PiolaIdentity

/-!
# Weyl points as magnetic charges of the Berry curvature

The real Berry curvature of a band is the vector field `Ω = ∇ × (i⟨u|∇u⟩)` in momentum space.
For the lower band of `d(k)·σ` it is `Ωᵢ = d·(∂ᵢ₊₁d × ∂ᵢ₊₂d) / (2|d|³)`, indices modulo three,
and for the upper band it has the opposite sign. Its component `Ωᵢ` is `i` times the library's
`berryCurvature` of the two-dimensional slice `kᵢ = const`.

Near a Weyl point `Ω` is the field of a **magnetic monopole** in momentum space: for `d = A k` it
is `det A · k / (2|A k|³)`, its divergence vanishes away from the node, and its flux through every
sphere around the node is `2πχ`. The same for small spheres around a general node is in
`NodeFlux.lean`.

## Physical assumptions
Non-interacting electrons in a given two-band Bloch Hamiltonian `d₀(k) + d(k)·σ`. The function `d`
is an input.

## Main definitions
- `bandCurvature d k`: the Berry curvature of the lower band
- `slicePoint i z x`: the momentum with `kᵢ₊₁ = x₁`, `kᵢ₊₂ = x₂`, `kᵢ = z`

## Main results
- `ofReal_bandCurvature_eq_berryCurvature`: **`Ωᵢ = i F`** for the slice `kᵢ = z`
- `bandCurvature_mulVec`: `Ω = det A · k / (2|A k|³)`
- `divergence_bandCurvature`: `∇·Ω = 0` where `d ≠ 0`
- `sphereFlux_bandCurvature_mulVec`: **the flux through every sphere is `2πχ`**

## Not covered
Bands with more than two levels, the Berry curvature as a distribution at the node.

## References
- M. V. Berry, *Quantal phase factors accompanying adiabatic changes*, Proc. R. Soc. Lond. A
  **392**, 45 (1984)
- N. P. Armitage, E. J. Mele, A. Vishwanath, *Weyl and Dirac semimetals in three-dimensional
  solids*, Rev. Mod. Phys. **90**, 015001 (2018)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.WeylSemimetals

open Matrix Complex MeasureTheory Set Filter
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators
open PhysicsMath.Electromagnetism.Electrostatics
open scoped Real Topology ContDiff

variable {d : (Fin 3 → ℝ) → Fin 3 → ℝ}

private theorem continuous_cross {X : Type*} [TopologicalSpace X] {f g : X → Fin 3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => crossProduct (f x) (g x) := by
  refine continuous_pi fun l => ?_
  fin_cases l <;> simp [cross_apply] <;> fun_prop

/-- The **Berry curvature of the lower band** of `d(k)·σ`,
`Ωᵢ = d·(∂ᵢ₊₁d × ∂ᵢ₊₂d) / (2|d|³)`. It describes the band where `d` is differentiable and not
zero. The curvature of the upper band is `-Ω`. -/
noncomputable def bandCurvature (d : (Fin 3 → ℝ) → Fin 3 → ℝ) (k : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => d k ⬝ᵥ crossProduct (partialDeriv (i + 1) d k) (partialDeriv (i + 2) d k)
    / (2 * radius (d k) ^ 3)

/-- The upper band of `d·σ` is the lower band of `-d·σ`: its curvature is `-Ω`. -/
theorem bandCurvature_neg (d : (Fin 3 → ℝ) → Fin 3 → ℝ) (k : Fin 3 → ℝ) :
    bandCurvature (fun q => -d q) k = -bandCurvature d k := by
  funext i
  have h : ∀ j, partialDeriv j (fun q => -d q) k = -partialDeriv j d k := fun j => by
    rw [partialDeriv, fderiv_fun_neg, _root_.neg_apply, partialDeriv]
  simp only [bandCurvature, Pi.neg_apply, h, radius_neg, map_neg, LinearMap.neg_apply, neg_neg,
    neg_dotProduct, neg_div]

/-! ### The slices -/

/-- The momentum with `kᵢ₊₁ = x₁`, `kᵢ₊₂ = x₂` and `kᵢ = z`. -/
def slicePoint (i : Fin 3) (z : ℝ) (x : ℝ × ℝ) : Fin 3 → ℝ :=
  Pi.single (i + 1) x.1 + Pi.single (i + 2) x.2 + Pi.single i z

private theorem hasFDerivAt_slicePoint (i : Fin 3) (z : ℝ) (x : ℝ × ℝ) :
    HasFDerivAt (slicePoint i z)
      ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) (i + 1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)
        + (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) (i + 2)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
  refine ((((ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) (i + 1)).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ)
    + (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) (i + 2)).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt (x := x)).add_const
    (Pi.single i z)).congr_of_eventuallyEq (.of_forall fun y => ?_)
  simp [slicePoint]

/-- **`Ω` is the Berry curvature of the slices**: `Ωᵢ` at `slicePoint i z x` is `i` times the
curvature `tr (P [∂₁P, ∂₂P])` of the lower band `P` of the two-dimensional model
`x ↦ d(slicePoint i z x)`. -/
theorem ofReal_bandCurvature_eq_berryCurvature (i : Fin 3) (z : ℝ) (x : ℝ × ℝ)
    (hd : DifferentiableAt ℝ d (slicePoint i z x)) (h0 : d (slicePoint i z x) ≠ 0) :
    (bandCurvature d (slicePoint i z x) i : ℂ)
      = I * berryCurvature (lowerBand fun y => d (slicePoint i z y)) x := by
  set k := slicePoint i z x with hk
  set e : ℝ × ℝ → Fin 3 → ℝ := fun y => d (slicePoint i z y) with he
  have hr : 0 < radius (d k) := radius_pos h0
  have hD : ∀ j, HasFDerivAt (fun y => e y j)
      ((ContinuousLinearMap.proj (R := ℝ) j).comp ((fderiv ℝ d k).comp
        ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) (i + 1)).comp
            (ContinuousLinearMap.fst ℝ ℝ ℝ)
          + (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) (i + 2)).comp
            (ContinuousLinearMap.snd ℝ ℝ ℝ)))) x := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt.comp x
      (hd.hasFDerivAt.comp x (hasFDerivAt_slicePoint i z x))
  have hnorm : ∀ y, dNorm e y = radius (e y) := fun y => rfl
  -- the derivative of the unit vector
  have hsq : HasFDerivAt (fun y => ∑ j, e y j ^ 2)
      (∑ j, (2 * d k j) • fderiv ℝ (fun y => e y j) x) x :=
    HasFDerivAt.fun_sum fun j _ => by
      have h := (hD j).differentiableAt.hasFDerivAt.pow 2
      have e1 : e x j = d k j := by rw [he]
      simpa [e1] using h
  have hs0 : ∑ j, e x j ^ 2 = radius (d k) ^ 2 := by rw [radius_sq, radiusSq]
  have hsqrt : HasFDerivAt (fun y => dNorm e y)
      ((1 / (2 * radius (d k))) • ∑ j, (2 * d k j) • fderiv ℝ (fun y => e y j) x) x := by
    have h := hsq.sqrt (by rw [hs0]; positivity)
    rw [hs0, Real.sqrt_sq hr.le] at h
    exact h
  have hu : ∀ j, HasFDerivAt (fun y => unitVector e y j)
      (fderiv ℝ (fun y => unitVector e y j) x) x ∧ ∀ v : ℝ × ℝ,
      fderiv ℝ (fun y => unitVector e y j) x v
        = fderiv ℝ (fun y => e y j) x v / radius (d k)
          - d k j * (∑ l, d k l * fderiv ℝ (fun y => e y l) x v) / radius (d k) ^ 3 := by
    intro j
    have hinv := (hasDerivAt_inv hr.ne').comp_hasFDerivAt_of_eq x hsqrt rfl
    have h := (hD j).differentiableAt.hasFDerivAt.mul hinv
    have h' : HasFDerivAt (fun y => unitVector e y j) _ x :=
      h.congr_of_eventuallyEq (.of_forall fun y => by
        simp [unitVector, div_eq_mul_inv])
    refine ⟨h'.differentiableAt.hasFDerivAt, fun v => ?_⟩
    have e1 : e x j = d k j := by rw [he]
    have e2 : dNorm e x = radius (d k) := by rw [hnorm, he]
    rw [h'.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply, smul_eq_mul,
      Function.comp_apply, e1, e2]
    have e3 : ∑ l, 2 * d k l * fderiv ℝ (fun y => e y l) x v
        = 2 * ∑ l, d k l * fderiv ℝ (fun y => e y l) x v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e3]
    field_simp
    ring
  have hP : ∀ v : ℝ × ℝ, matrixDeriv v (lowerBand e) x
      = -(2 : ℂ)⁻¹ • pauliVector (unitVectorDeriv e v x) := by
    intro v
    ext a b
    have h : HasFDerivAt (fun y => lowerBand e y a b)
        ((2 : ℂ)⁻¹ • -(∑ j, (pauliSigma j a b) •
          ofRealCLM.comp (fderiv ℝ (fun y => unitVector e y j) x))) x := by
      have hs : HasFDerivAt (fun y => ∑ j, (unitVector e y j : ℂ) * pauliSigma j a b)
          (∑ j, (pauliSigma j a b) •
            ofRealCLM.comp (fderiv ℝ (fun y => unitVector e y j) x)) x :=
        HasFDerivAt.fun_sum fun j _ =>
          (ofRealCLM.hasFDerivAt.comp x (hu j).1).mul_const _
      refine ((hs.const_sub ((1 : Matrix (Fin 2) (Fin 2) ℂ) a b)).const_mul
        (2 : ℂ)⁻¹).congr_of_eventuallyEq (.of_forall fun y => ?_)
      simp only [lowerBand, pauliVector_eq_sum, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.sum_apply, smul_eq_mul]
    rw [matrixDeriv_apply, h.fderiv, pauliVector_eq_sum]
    simp only [unitVectorDeriv, _root_.smul_apply, _root_.neg_apply, _root_.sum_apply,
      ContinuousLinearMap.comp_apply, ofRealCLM_apply, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    rw [neg_mul, mul_neg]
    exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun j _ => mul_comm _ _))
  have hF : berryCurvature (lowerBand e) x = -(I / 2) * (unitVector e x ⬝ᵥ
      crossProduct (unitVectorDeriv e (1, 0) x) (unitVectorDeriv e (0, 1) x) : ℝ) := by
    rw [berryCurvature, projectionCurvature, hP, hP, lowerBand]
    generalize unitVector e x = v
    generalize unitVectorDeriv e (1, 0) x = a
    generalize unitVectorDeriv e (0, 1) x = b
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, pauliVector, cross_apply,
      dotProduct, Fin.sum_univ_three]
    ring_nf
  have hpart : ∀ j l, fderiv ℝ (fun y => e y l) x (Pi.single (M := fun _ : Fin 2 => ℝ) j 1 0,
      Pi.single (M := fun _ : Fin 2 => ℝ) j 1 1)
      = partialDeriv (i + if j = 0 then 1 else 2) d k l := by
    intro j l
    rw [(hD l).fderiv, partialDeriv]
    fin_cases j <;> simp
  have h10 : ∀ l, fderiv ℝ (fun y => e y l) x (1, 0) = partialDeriv (i + 1) d k l := fun l => by
    simpa using hpart 0 l
  have h01 : ∀ l, fderiv ℝ (fun y => e y l) x (0, 1) = partialDeriv (i + 2) d k l := fun l => by
    simpa using hpart 1 l
  have hn : unitVector e x = fun j => (radius (d k))⁻¹ * d k j := by
    funext j
    rw [unitVector, hnorm, div_eq_inv_mul]
  have ha : ∀ v : ℝ × ℝ, ∀ a : Fin 3 → ℝ, (∀ l, fderiv ℝ (fun y => e y l) x v = a l) →
      unitVectorDeriv e v x = (radius (d k))⁻¹ • a
        - ((d k ⬝ᵥ a) / radius (d k) ^ 3) • d k := by
    intro v a hav
    funext j
    rw [unitVectorDeriv, (hu j).2 v]
    simp only [hav, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hF, hn, ha _ _ h10, ha _ _ h01]
  have key : (bandCurvature d k i) = 1 / 2 * ((fun j => (radius (d k))⁻¹ * d k j) ⬝ᵥ
      crossProduct ((radius (d k))⁻¹ • partialDeriv (i + 1) d k
          - ((d k ⬝ᵥ partialDeriv (i + 1) d k) / radius (d k) ^ 3) • d k)
        ((radius (d k))⁻¹ • partialDeriv (i + 2) d k
          - ((d k ⬝ᵥ partialDeriv (i + 2) d k) / radius (d k) ^ 3) • d k)) := by
    have hv : (fun j => (radius (d k))⁻¹ * d k j) = (radius (d k))⁻¹ • d k := by
      funext j
      rw [Pi.smul_apply, smul_eq_mul]
    have halg : ∀ (v a b : Fin 3 → ℝ) (s α β : ℝ),
        (s • v) ⬝ᵥ crossProduct (s • a - α • v) (s • b - β • v)
          = s ^ 3 * (v ⬝ᵥ crossProduct a b) := by
      intro v a b s α β
      simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, cons_val_zero, cons_val_one, cons_val]
      ring
    rw [hv, halg, bandCurvature]
    field_simp
  rw [key]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-! ### The linear node: a monopole -/

/-- **The curvature of the linear node** `d = A k` is that of a magnetic monopole:
`Ω = det A · k / (2|A k|³)`. -/
theorem bandCurvature_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (q : Fin 3 → ℝ) :
    bandCurvature (fun k => A *ᵥ k) q = (A.det / (2 * radius (A *ᵥ q) ^ 3)) • q := by
  funext i
  have h : ∀ j, partialDeriv j (fun k => A *ᵥ k) q = fun a => A a j := by
    intro j
    rw [partialDeriv, (hasFDerivAt_mulVec A q).fderiv, LinearMap.coe_toContinuousLinearMap',
      toLin'_apply', mulVecLin_apply, mulVec_single_one]
    rfl
  have key : (A *ᵥ q) ⬝ᵥ crossProduct (fun a => A a (i + 1)) (fun a => A a (i + 2))
      = A.det * q i := by
    rw [det_fin_three]
    simp only [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, cons_val_zero,
      cons_val_one, cons_val]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, zero_add] <;> ring
  rw [bandCurvature, h, h, key, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]

/-- The flux through a sphere around `c` as an integral over the surface measure. -/
theorem sphereFlux_eq_integral (E : Space → Space) (c : Space) (R : ℝ) :
    sphereFlux E c R = ∫ n, R ^ 2 * (E (c + R • n) ⬝ᵥ n) ∂sphereMeasure 3 := by
  have h : MeasurableEmbedding fun n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      WithLp.ofLp (n : EuclideanSpace ℝ (Fin 3)) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding.comp
      (MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet)
  rw [integral_const_mul, sphereMeasure, h.integral_map, sphereFlux]
  simp only [dotProduct]

/-- **The flux through every sphere around a linear node is `2πχ`**, `χ = sign det A`. -/
theorem sphereFlux_bandCurvature_mulVec {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    sphereFlux (bandCurvature fun k => A *ᵥ k) 0 R
      = 2 * π * ((SignType.sign A.det : SignType) : ℝ) := by
  have h : ∀ᵐ n ∂sphereMeasure 3,
      R ^ 2 * (bandCurvature (fun k => A *ᵥ k) (0 + R • n) ⬝ᵥ n)
        = A.det / 2 * (radius (A *ᵥ n) ^ 3)⁻¹ := by
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have hAn : radius (A *ᵥ n) ≠ 0 := by
      refine fun h0 => hA (exists_mulVec_eq_zero_iff.1 ⟨n, fun hn0 => ?_, radius_eq_zero.1 h0⟩)
      rw [hn0, zero_dotProduct] at hn
      exact zero_ne_one hn
    rw [zero_add, bandCurvature_mulVec, mulVec_smul, radius_smul, abs_of_pos hR, smul_smul,
      smul_dotProduct, hn, smul_eq_mul, mul_one]
    field_simp
  rw [sphereFlux_eq_integral, integral_congr_ae h, integral_const_mul,
    integral_sphereMeasure_inv_radius_mulVec_pow_three hA]
  have h1 : A.det = ((SignType.sign A.det : SignType) : ℝ) * |A.det| := (sign_mul_abs _).symm
  have h2 : |A.det| ≠ 0 := abs_ne_zero.2 hA
  conv_lhs => enter [1, 1]; rw [h1]
  field_simp
  ring

/-! ### The divergence -/

private theorem divergence_radial {y : Fin 3 → ℝ} (hy : y ≠ 0) :
    ∑ a, partialDeriv a (fun z => z a * radiusSq z ^ (-(3 / 2) : ℝ)) y = 0 := by
  have h : ∀ a : Fin 3, partialDeriv a (fun z => z a * radiusSq z ^ (-(3 / 2) : ℝ)) y
      = radiusSq y ^ (-(3 / 2) : ℝ)
        - 3 * y a ^ 2 * radiusSq y ^ (-(3 / 2) - 1 : ℝ) := by
    intro a
    have h1 : DifferentiableAt ℝ (fun z : Fin 3 → ℝ => radiusSq z ^ (-(3 / 2) : ℝ)) y :=
      (contDiffAt_radiusSq_rpow hy _ (n := 1)).differentiableAt one_ne_zero
    have h2 : HasFDerivAt (fun z : Fin 3 → ℝ => z a)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).hasFDerivAt
    have h3 := h2.mul h1.hasFDerivAt
    have h4 := partialDeriv_radiusSq_rpow hy (-(3 / 2)) a
    rw [partialDeriv] at h4
    change fderiv ℝ ((fun z : Fin 3 → ℝ => z a) * fun z => radiusSq z ^ (-(3 / 2) : ℝ)) y
      (Pi.single a 1) = _
    rw [h3.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, h4, smul_eq_mul,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same]
    ring
  have hr := radiusSq_pos hy
  have e : radiusSq y * radiusSq y ^ (-(3 / 2) - 1 : ℝ) = radiusSq y ^ (-(3 / 2) : ℝ) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (radiusSq y)]
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hs : radiusSq y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by rw [radiusSq, Fin.sum_univ_three]
  simp only [h, Fin.sum_univ_three]
  linear_combination (-3) * e + 3 * radiusSq y ^ (-(3 / 2) - 1 : ℝ) * hs

/-- **The curvature has no sources away from the nodes**: `∇·Ω = 0` where `d ≠ 0`. -/
theorem divergence_bandCurvature (hd : ContDiff ℝ 2 d) {k : Fin 3 → ℝ} (h0 : d k ≠ 0) :
    divergence (bandCurvature d) k = 0 := by
  set φ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y a => y a * radiusSq y ^ (-(3 / 2) : ℝ) with hφ
  have hφd : DifferentiableAt ℝ φ (d k) := differentiableAt_pi.2 fun a =>
    (differentiableAt_pi.1 differentiableAt_id a).mul
      ((contDiffAt_radiusSq_rpow h0 _ (n := 1)).differentiableAt one_ne_zero)
  set g : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i x => ∑ a, φ (d x) a * jacobianCofactor d a i x with hg
  have hΩ : ∀ i x, bandCurvature d x i = 1 / 2 * g i x := by
    intro i x
    have hp : ∀ j a, partialDeriv j d x a = partialDeriv j (fun y => d y a) x := by
      intro j a
      have h : HasFDerivAt (fun y => d y a)
          ((ContinuousLinearMap.proj (R := ℝ) a).comp (fderiv ℝ d x)) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).hasFDerivAt.comp x
          (hd.differentiable two_ne_zero x).hasFDerivAt
      rw [partialDeriv, partialDeriv, h.fderiv]
      rfl
    have hr : radiusSq (d x) ^ (-(3 / 2) : ℝ) = (radius (d x) ^ 3)⁻¹ := by
      rw [← radius_sq, ← Real.rpow_natCast, ← Real.rpow_mul (radius_nonneg _),
        ← Real.rpow_natCast, ← Real.rpow_neg (radius_nonneg _)]
      norm_num
    have hc : d x ⬝ᵥ crossProduct (partialDeriv (i + 1) d x) (partialDeriv (i + 2) d x)
        = ∑ a, d x a * jacobianCofactor d a i x := by
      simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
        cons_val, jacobianCofactor, hp, zero_add, Fin.reduceAdd]
      ring
    have hg' : g i x = (∑ a, d x a * jacobianCofactor d a i x) * (radius (d x) ^ 3)⁻¹ := by
      simp only [hg, hφ, hr, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [bandCurvature, hc, hg']
    field_simp
  have hgd : ∀ i, DifferentiableAt ℝ (g i) k := fun i =>
    DifferentiableAt.fun_sum fun a _ =>
      ((differentiableAt_pi.1 hφd a).comp k (hd.differentiable two_ne_zero k)).mul
        ((contDiff_jacobianCofactor hd a i).differentiable one_ne_zero k)
  have h := sum_partialDeriv_comp_mul_jacobianCofactor hd hφd
  rw [show ∑ a, partialDeriv a (fun y => φ y a) (d k) = 0 from divergence_radial h0,
    zero_mul] at h
  have e : ∀ i, partialDeriv i (fun y => bandCurvature d y i) k
      = 1 / 2 * partialDeriv i (g i) k := by
    intro i
    simp only [hΩ]
    exact partialDeriv_const_mul _ (hgd i)
  simp only [divergence, e, ← Finset.mul_sum]
  rw [show ∑ i, partialDeriv i (g i) k = 0 from h, mul_zero]

end PhysicsMath.CondensedMatter.WeylSemimetals
