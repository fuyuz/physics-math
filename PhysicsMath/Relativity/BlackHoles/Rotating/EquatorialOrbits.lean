module

public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.Relativity.BlackHoles.Rotating.Connection
public import PhysicsMath.Relativity.General.FreeFall
public import PhysicsMath.Relativity.General.LocalGeodesic

/-!
# Geodesics in the equatorial plane of a rotating black hole

In the coordinates of `Metric.lean` a geodesic has two conserved quantities from the symmetries,
the energy `E = g_vμ u^μ` and the angular momentum `L = -g_φμ u^μ`, per mass. A geodesic that
starts in the equatorial plane `u = 0` with a velocity in it stays there, and its radius obeys

`ṙ² = E² - η + 2 M η/r + (a² (E² - η) - L²)/r² + 2 M (L - a E)²/r³`, `η = g(u̇, u̇)`,

with `η = 1` for a body with proper time as parameter and `η = 0` for light.

## Physical assumptions
- Free fall follows geodesics (`General/Postulates.lean`). Test particles and light on a fixed
  metric: their own gravity is neglected.

## Main definitions
- `kerrEnergy`, `kerrAngularMomentum`, `kerrRadialPotential`

## Main results
- `kerrEnergy_eq_of_isGeodesicOn`, `kerrAngularMomentum_eq_of_isGeodesicOn`
- `kerr_stays_equatorial`
- `kerr_radial_equation`, `IsGeodesicOn.kerr_radial_equation`

## Not covered
Geodesics through the axis `u² = 1`, which is not in the chart.

## References
- B. Carter, *Global Structure of the Kerr Family of Gravitational Fields*, Phys. Rev. 174, 1559
  (1968), doi 10.1103/PhysRev.174.1559
- J. M. Bardeen, W. H. Press, S. A. Teukolsky, *Rotating Black Holes: Locally Nonrotating Frames,
  Energy Extraction, and Scalar Synchrotron Radiation*, Astrophys. J. 178, 347 (1972),
  doi 10.1086/151796
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.BlackHoles

variable {M a : ℝ} {x : ℝ → Fin 4 → ℝ} {s : Set ℝ} {l l₀ l₁ l₂ : ℝ}

/-- If the metric does not depend on the coordinate `x^k`, then `g_kμ u^μ` does not change along a
geodesic. -/
theorem hasDerivAt_lowered_velocity {n : ℕ} {g : ChartMetric n} {x : ℝ → Fin n → ℝ} {s : Set ℝ}
    (hx : IsGeodesicOn g x s) (hl : l ∈ s) (k : Fin n)
    (hk : ∀ y ∈ g.domain, matrixDeriv k g.toFun y = 0) :
    HasDerivAt (fun t => (g.toFun (x t) *ᵥ deriv x t) k) 0 l := by
  have hmem := hx.mem_domain l hl
  set v := deriv x l with hv
  set G := geodesicTerm g (x l) v with hG
  set D := ∑ c, v c • matrixDeriv c g.toFun (x l) with hD
  have hvel : ∀ i, HasDerivAt (fun t => deriv x t i) (-G i) l := fun i =>
    hasDerivAt_pi.1 (hx.equation l hl) i
  have h : HasDerivAt (fun t => (g.toFun (x t) *ᵥ deriv x t) k)
      (∑ b, (D k b * v b + g.toFun (x l) k b * (-G b))) l := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      (hasDerivAt_metric_comp (hx.differentiableAt l hl) hmem k b).fun_mul (hvel b)
    exact h
  refine h.congr_deriv ?_
  have h0 : ∀ i j : Fin n, ∑ e, (g.christoffel (x l) k e i * g.toFun (x l) e j
      + g.toFun (x l) i e * g.christoffel (x l) k e j) = 0 := fun i j => by
    have h := congrFun (congrFun (g.matrixDeriv_metric hmem k) i) j
    rw [hk _ hmem] at h
    simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      ← Finset.sum_add_distrib] at h
    exact h.symm
  have hDg : ∀ c, matrixDeriv c g.toFun (x l) = (g.christoffel (x l) c)ᵀ * g.toFun (x l)
      + g.toFun (x l) * g.christoffel (x l) c := fun c => g.matrixDeriv_metric hmem c
  have hDv : D *ᵥ v - g.toFun (x l) *ᵥ G
      = ∑ c, v c • ((g.christoffel (x l) c)ᵀ *ᵥ (g.toFun (x l) *ᵥ v)) := by
    rw [hD, hG, geodesicTerm, Matrix.sum_mulVec, Matrix.mulVec_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hDg, Matrix.smul_mulVec, Matrix.mulVec_smul, ← smul_sub, Matrix.add_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, add_sub_cancel_right]
  have hsum : ∑ b, (D k b * v b + g.toFun (x l) k b * (-G b))
      = (D *ᵥ v - g.toFun (x l) *ᵥ G) k := by
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  have hsw : (∑ c, v c • ((g.christoffel (x l) c)ᵀ *ᵥ (g.toFun (x l) *ᵥ v))) k
      = v ⬝ᵥ (((g.christoffel (x l) k)ᵀ * g.toFun (x l)) *ᵥ v) := by
    rw [Finset.sum_apply, dotProduct]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
    have e : (fun e => (g.christoffel (x l) c)ᵀ k e) = fun e => (g.christoffel (x l) k)ᵀ c e :=
      funext fun e => by
        rw [Matrix.transpose_apply, Matrix.transpose_apply, g.christoffel_symm hmem]
    exact congrArg (v c * ·) (congrArg (· ⬝ᵥ (g.toFun (x l) *ᵥ v)) e)
  rw [hsum, hDv, hsw]
  -- the quadratic form of `Γ_kᵀ g` is half of that of `∂_k g = 0`
  set N := (g.christoffel (x l) k)ᵀ * g.toFun (x l) with hN
  have hNt : Nᵀ = g.toFun (x l) * g.christoffel (x l) k := by
    rw [hN, Matrix.transpose_mul, Matrix.transpose_transpose, g.transpose_eq hmem]
  have hNN : N + Nᵀ = 0 := by
    rw [hNt, hN, ← hDg, hk _ hmem]
  have hq : v ⬝ᵥ (Nᵀ *ᵥ v) = v ⬝ᵥ (N *ᵥ v) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  have h2 : v ⬝ᵥ ((N + Nᵀ) *ᵥ v) = 0 := by rw [hNN, Matrix.zero_mulVec, dotProduct_zero]
  rw [Matrix.add_mulVec, dotProduct_add, hq] at h2
  linarith

/-! ### Energy and angular momentum -/

/-- The **energy** per mass `E = g_vμ w^μ` of a particle with the velocity `w` at the point `y`
(in units of `c²`). -/
noncomputable def kerrEnergy (M a : ℝ) (y w : Fin 4 → ℝ) : ℝ :=
  (kerrMatrix M a (y 1) (y 2) *ᵥ w) 0

/-- The **angular momentum** per mass `L = -g_φμ w^μ` about the axis (in units of `c`, a
length). -/
noncomputable def kerrAngularMomentum (M a : ℝ) (y w : Fin 4 → ℝ) : ℝ :=
  -(kerrMatrix M a (y 1) (y 2) *ᵥ w) 3

private theorem lowered_eq (hx : IsGeodesicOn (kerrMetric M a) x s) (hs : IsOpen s)
    (hs' : IsPreconnected s) (k : Fin 4) (hk : k = 0 ∨ k = 3) (h₁ : l₁ ∈ s) (h₂ : l₂ ∈ s) :
    (kerrMatrix M a (x l₁ 1) (x l₁ 2) *ᵥ deriv x l₁) k
      = (kerrMatrix M a (x l₂ 1) (x l₂ 2) *ᵥ deriv x l₂) k := by
  have h : ∀ l ∈ s, HasDerivAt
      (fun t => ((kerrMetric M a).toFun (x t) *ᵥ deriv x t) k) 0 l := fun l hl => by
    refine hasDerivAt_lowered_velocity hx hl k fun y hy => ?_
    rw [matrixDeriv_kerrMetric hy]
    rcases hk with rfl | rfl <;> simp
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun l hl => (h l hl).differentiableAt.differentiableWithinAt) (fun l hl => (h l hl).deriv)
    h₁ h₂

/-- **The energy is conserved** along geodesics of Kerr's metric. -/
theorem kerrEnergy_eq_of_isGeodesicOn (hx : IsGeodesicOn (kerrMetric M a) x s) (hs : IsOpen s)
    (hs' : IsPreconnected s) (h₁ : l₁ ∈ s) (h₂ : l₂ ∈ s) :
    kerrEnergy M a (x l₁) (deriv x l₁) = kerrEnergy M a (x l₂) (deriv x l₂) :=
  lowered_eq hx hs hs' 0 (Or.inl rfl) h₁ h₂

/-- **The angular momentum is conserved** along geodesics of Kerr's metric. -/
theorem kerrAngularMomentum_eq_of_isGeodesicOn (hx : IsGeodesicOn (kerrMetric M a) x s)
    (hs : IsOpen s) (hs' : IsPreconnected s) (h₁ : l₁ ∈ s) (h₂ : l₂ ∈ s) :
    kerrAngularMomentum M a (x l₁) (deriv x l₁)
      = kerrAngularMomentum M a (x l₂) (deriv x l₂) :=
  congrArg Neg.neg (lowered_eq hx hs hs' 3 (Or.inr rfl) h₁ h₂)

/-! ### The equatorial plane -/

/-- The sign that the reflection `u → -u` gives to the component `i`. -/
private def refl (i : Fin 4) : ℝ := ![1, 1, -1, 1] i

private theorem kerrChristoffel_reflect0 (M a r u : ℝ) (i j : Fin 4) :
    kerrChristoffel M a r (-u) 0 i j
      = refl 0 * refl i * refl j * kerrChristoffel M a r u 0 i j := by
  have hS : kerrSigma a r (-u) = kerrSigma a r u := by simp [kerrSigma]
  have hu : (-u) ^ 2 = u ^ 2 := neg_sq u
  fin_cases i <;> fin_cases j <;> simp [kerrChristoffel, refl, hS, hu] <;> ring

private theorem kerrChristoffel_reflect1 (M a r u : ℝ) (i j : Fin 4) :
    kerrChristoffel M a r (-u) 1 i j
      = refl 1 * refl i * refl j * kerrChristoffel M a r u 1 i j := by
  have hS : kerrSigma a r (-u) = kerrSigma a r u := by simp [kerrSigma]
  have hu : (-u) ^ 2 = u ^ 2 := neg_sq u
  fin_cases i <;> fin_cases j <;> simp [kerrChristoffel, refl, hS, hu] <;> ring

private theorem kerrChristoffel_reflect2 (M a r u : ℝ) (i j : Fin 4) :
    kerrChristoffel M a r (-u) 2 i j
      = refl 2 * refl i * refl j * kerrChristoffel M a r u 2 i j := by
  have hS : kerrSigma a r (-u) = kerrSigma a r u := by simp [kerrSigma]
  have hu : (-u) ^ 2 = u ^ 2 := neg_sq u
  fin_cases i <;> fin_cases j <;> simp [kerrChristoffel, refl, hS, hu] <;> ring

private theorem kerrChristoffel_reflect3 (M a r u : ℝ) (i j : Fin 4) :
    kerrChristoffel M a r (-u) 3 i j
      = refl 3 * refl i * refl j * kerrChristoffel M a r u 3 i j := by
  have hS : kerrSigma a r (-u) = kerrSigma a r u := by simp [kerrSigma]
  have hu : (-u) ^ 2 = u ^ 2 := neg_sq u
  fin_cases i <;> fin_cases j <;> simp [kerrChristoffel, refl, hS, hu] <;> ring

private theorem kerrChristoffel_reflect (M a r u : ℝ) (b i j : Fin 4) :
    kerrChristoffel M a r (-u) b i j
      = refl b * refl i * refl j * kerrChristoffel M a r u b i j := by
  fin_cases b
  · exact kerrChristoffel_reflect0 M a r u i j
  · exact kerrChristoffel_reflect1 M a r u i j
  · exact kerrChristoffel_reflect2 M a r u i j
  · exact kerrChristoffel_reflect3 M a r u i j

private theorem geodesicTerm_reflect {y w : Fin 4 → ℝ} (hy : y ∈ kerrDomain a) (i : Fin 4) :
    geodesicTerm (kerrMetric M a) (fun k => refl k * y k) (fun k => refl k * w k) i
      = refl i * geodesicTerm (kerrMetric M a) y w i := by
  have hy' : (fun k => refl k * y k) ∈ kerrDomain a := by
    simpa [kerrDomain, kerrSigma, refl] using hy
  have h1 : refl 1 * y 1 = y 1 := by simp [refl]
  have h2 : refl 2 * y 2 = -y 2 := by simp [refl]
  have hsq : ∀ k, refl k * refl k = 1 := fun k => by
    fin_cases k <;> simp [refl]
  simp only [geodesicTerm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, christoffel_kerrMetric (M := M) hy', christoffel_kerrMetric (M := M) hy, h1, h2,
    kerrChristoffel_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination (refl i * w b * w j * kerrChristoffel M a (y 1) (y 2) b i j)
    * (refl j * refl j * hsq b + hsq j)

/-- **A geodesic that starts in the equatorial plane with a velocity in it stays there.** -/
theorem kerr_stays_equatorial (hx : IsGeodesicOn (kerrMetric M a) x s) (hs : IsOpen s)
    (hs' : IsPreconnected s) (h₀ : l₀ ∈ s) (hu : x l₀ 2 = 0) (hu' : deriv x l₀ 2 = 0)
    (hl : l ∈ s) : x l 2 = 0 := by
  set z : ℝ → Fin 4 → ℝ := fun t k => refl k * x t k with hz
  have hder : ∀ t ∈ s, HasDerivAt z (fun k => refl k * deriv x t k) t := fun t ht =>
    hasDerivAt_pi.2 fun k =>
      (hasDerivAt_pi.1 (hx.differentiableAt t ht).hasDerivAt k).const_mul (refl k)
  have hderiv : ∀ t ∈ s, deriv z t = fun k => refl k * deriv x t k := fun t ht =>
    (hder t ht).deriv
  have hgeo : IsGeodesicOn (kerrMetric M a) z s := by
    refine ⟨fun t ht => ?_, fun t ht => (hder t ht).differentiableAt, fun t ht => ?_⟩
    · change z t ∈ kerrDomain a
      have h : x t ∈ kerrDomain a := hx.mem_domain t ht
      simpa [kerrDomain, kerrSigma, hz, refl] using h
    · have h : HasDerivAt (fun t k => refl k * deriv x t k)
          (-geodesicTerm (kerrMetric M a) (z t) (deriv z t)) t := by
        refine hasDerivAt_pi.2 fun k => ?_
        refine ((hasDerivAt_pi.1 (hx.equation t ht) k).const_mul (refl k)).congr_deriv ?_
        rw [hderiv t ht, Pi.neg_apply, Pi.neg_apply,
          geodesicTerm_reflect (hx.mem_domain t ht), mul_neg]
      exact h.congr_of_eventuallyEq (eventually_of_mem (hs.mem_nhds ht) hderiv)
  have h0 : x l₀ = z l₀ := by
    funext k
    fin_cases k <;> simp [hz, refl, hu]
  have h0' : deriv x l₀ = deriv z l₀ := by
    rw [hderiv l₀ h₀]
    funext k
    fin_cases k <;> simp [refl, hu']
  have h := congrFun (hx.eqOn_of_initial hgeo hs hs' h₀ h0 h0' hl) 2
  have e : z l 2 = -x l 2 := by simp [hz, refl]
  linarith

/-! ### The radial equation -/

/-- The right-hand side of the radial equation in the equatorial plane,
`E² - η + 2 M η/r + (a² (E² - η) - L²)/r² + 2 M (L - a E)²/r³`. -/
noncomputable def kerrRadialPotential (M a E L η r : ℝ) : ℝ :=
  E ^ 2 - η + 2 * M * η / r + (a ^ 2 * (E ^ 2 - η) - L ^ 2) / r ^ 2
    + 2 * M * (L - a * E) ^ 2 / r ^ 3

/-- **The radial equation** for a velocity `w` in the equatorial plane at a point of it:
`(w^r)² = E² - η + …` with `E`, `L` and `η = g(w, w)` of the velocity. -/
theorem kerr_radial_equation {y w : Fin 4 → ℝ} (hr : y 1 ≠ 0) (hu : y 2 = 0) (hw : w 2 = 0) :
    w 1 ^ 2 = kerrRadialPotential M a (kerrEnergy M a y w) (kerrAngularMomentum M a y w)
      (w ⬝ᵥ (kerrMatrix M a (y 1) (y 2) *ᵥ w)) (y 1) := by
  simp [kerrRadialPotential, kerrEnergy, kerrAngularMomentum, kerrMatrix, kerrSigma, kerrDelta,
    dotProduct, Matrix.mulVec, Fin.sum_univ_four, hu, hw]
  field_simp
  ring

/-- **The radial equation of a geodesic in the equatorial plane**, with its constant energy,
angular momentum and norm. -/
theorem IsGeodesicOn.kerr_radial_equation (hx : IsGeodesicOn (kerrMetric M a) x s) (hs : IsOpen s)
    (hs' : IsPreconnected s) (hplane : ∀ t ∈ s, x t 2 = 0) (hl : l ∈ s) (h₀ : l₀ ∈ s)
    (hr : x l 1 ≠ 0) :
    deriv x l 1 ^ 2 = kerrRadialPotential M a (kerrEnergy M a (x l₀) (deriv x l₀))
      (kerrAngularMomentum M a (x l₀) (deriv x l₀))
      (deriv x l₀ ⬝ᵥ ((kerrMetric M a).toFun (x l₀) *ᵥ deriv x l₀)) (x l 1) := by
  have hw : deriv x l 2 = 0 := by
    have h : (fun t => x t 2) =ᶠ[𝓝 l] fun _ => (0 : ℝ) :=
      eventually_of_mem (hs.mem_nhds hl) hplane
    exact (hasDerivAt_pi.1 (hx.differentiableAt l hl).hasDerivAt 2).unique
      ((hasDerivAt_const l (0 : ℝ)).congr_of_eventuallyEq h)
  rw [BlackHoles.kerr_radial_equation (M := M) (a := a) hr (hplane l hl) hw,
    kerrEnergy_eq_of_isGeodesicOn hx hs hs' hl h₀,
    kerrAngularMomentum_eq_of_isGeodesicOn hx hs hs' hl h₀, ← hx.metric_velocity_eq hs hs' hl h₀]
  rfl

end PhysicsMath.Relativity.BlackHoles
