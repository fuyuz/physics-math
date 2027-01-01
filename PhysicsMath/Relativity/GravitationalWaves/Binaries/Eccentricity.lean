module

public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.Relativity.GravitationalWaves.Binaries.Elliptic
public import PhysicsMath.Relativity.GravitationalWaves.Binaries.Inspiral

/-!
# The inspiral of an eccentric binary: the orbit becomes a circle

The waves carry angular momentum away. On the mean over a period of Kepler's ellipse the flux is
`(32/5)(G³/c⁵) m₁² m₂² √(G M) a^(-7/2) (1 + (7/8) e²)/(1 - e²)²`
along the normal of the orbit. With the balance of energy and of angular momentum the ellipse
changes according to
`a' = -(64/5) K F(e)/a³`, `e' = -(304/15) K e (1 + (121/304) e²)/(a⁴ (1 - e²)^(5/2))`,
`K = G³ m₁ m₂ M/c⁵` (Peters): the eccentricity decreases, and
`a (1 - e²) e^(-12/19) (1 + (121/304) e²)^(-870/2299)` is constant.

## Physical assumptions
- A binary on an ellipse and its mean power, `Binaries/Elliptic.lean`, with its assumptions.
- **The angular momentum of the waves is an input**: a source loses it at the rate
  `(2G/(5c⁵)) ε_ijk ⟨∂_t² Q_jm ∂_t³ Q_km⟩` (Peters). It is not derived here.
- **Balance of energy and angular momentum (adiabatic approximation)**: the energy
  `-G m₁ m₂/(2a)` and the angular momentum `μ √(G M a (1 - e²))` of the ellipse change at the rates
  of minus the mean fluxes, as if the orbit at each time were an ellipse of Newton's motion.

## Main definitions
- `angularMomentumFlux G c M t`, `ellipticMeanAngularMomentumFlux G c m₁ m₂ a e`
- `orbitAngularMomentum G m₁ m₂ a e`

## Main results
- `average_angularMomentumFlux_ellipse`
- `hasDerivAt_of_balance`: the equations for `a` and `e`
- `hasDerivAt_petersInvariant`: the invariant of the inspiral

## References
- P. C. Peters, *Gravitational Radiation and the Motion of Two Point Masses*, Phys. Rev. **136**,
  B1224 (1964)
- P. C. Peters, J. Mathews, *Gravitational Radiation from Point Masses in a Keplerian Orbit*, Phys.
  Rev. **131**, 435 (1963)
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.ClassicalMechanics.Kepler intervalIntegral
open scoped Real ContDiff

namespace PhysicsMath.Relativity.GravitationalWaves

/-- The flux of angular momentum `(2G/(5c⁵)) ε_ijk ∂_t² Q_jm ∂_t³ Q_km` of a source with the second
mass moment `M(t)`, before the average over time. -/
noncomputable def angularMomentumFlux (G c : ℝ) (M : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    Fin 3 → ℝ :=
  (2 * G / (5 * c ^ 5)) • ∑ m,
    crossProduct (fun j => iteratedDeriv 2 (fun s => tracelessPart (M s) j m) t)
      (fun k => iteratedDeriv 3 (fun s => tracelessPart (M s) k m) t)

private theorem iteratedDeriv_tracelessPart {M : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ fun s => M s i j) (n : ℕ) (i j : Fin 3) (t : ℝ) :
    iteratedDeriv n (fun s => tracelessPart (M s) i j) t
      = tracelessPart (Matrix.of fun i j => iteratedDeriv n (fun s => M s i j) t) i j := by
  have c : ∀ a b : Fin 3, ContDiffAt ℝ n (fun s => M s a b) t := fun a b =>
    (contDiff_infty.1 (hM a b) n).contDiffAt
  have e : (fun s => tracelessPart (M s) i j) = fun s => M s i j
      - (M s 0 0 + M s 1 1 + M s 2 2) * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j / 3) := by
    funext s
    simp only [tracelessPart, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, trace_fin_three]
    ring
  have c3 : ContDiffAt ℝ n (fun s => M s 0 0 + M s 1 1 + M s 2 2) t :=
    ((c 0 0).add (c 1 1)).add (c 2 2)
  rw [e, iteratedDeriv_fun_sub (c i j) (c3.mul contDiffAt_const), iteratedDeriv_mul_const_field,
    iteratedDeriv_fun_add ((c 0 0).add (c 1 1)) (c 2 2), iteratedDeriv_fun_add (c 0 0) (c 1 1)]
  simp only [tracelessPart, trace_fin_three, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  ring

/-- The traces of two symmetric matrices drop out of `ε_ijk A_jm B_km`. -/
private theorem sum_crossProduct_tracelessPart {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (hB : B.IsSymm) :
    ∑ m, crossProduct (fun j => tracelessPart A j m) (fun k => tracelessPart B k m)
      = ∑ m, crossProduct (fun j => A j m) (fun k => B k m) := by
  have a10 := hA.apply 0 1
  have a20 := hA.apply 0 2
  have a21 := hA.apply 1 2
  have b10 := hB.apply 0 1
  have b20 := hB.apply 0 2
  have b21 := hB.apply 1 2
  ext i
  fin_cases i <;>
    simp [cross_apply, Fin.sum_univ_three, tracelessPart, trace_fin_three, a10, a20, a21, b10,
      b20, b21] <;> ring

namespace IsKeplerMotion

variable {k : ℝ} {x v : ℝ → Fin 3 → ℝ} (h : IsKeplerMotion k x v)
include h

/-- **The flux of angular momentum of two bodies**:
`(2G/(5c⁵)) μ² k (8 v² - 12 ṙ² + 8 k/r)/r³ · x × v`. -/
theorem angularMomentumFlux_pointMoment (G c μ t : ℝ) :
    angularMomentumFlux G c (pointMoment μ x) t
      = (2 * G / (5 * c ^ 5) * μ ^ 2 * k / radius (x t) ^ 3
        * (8 * (v t ⬝ᵥ v t) - 12 * ((x t ⬝ᵥ v t) / radius (x t)) ^ 2 + 8 * k / radius (x t)))
        • crossProduct (x t) (v t) := by
  have hr := (h.radius_pos t).ne'
  have hsq : x t ⬝ᵥ x t = radius (x t) ^ 2 := by
    rw [radius_sq, radiusSq_eq_dotProduct]
  set r := radius (x t) with hrdef
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
    μ * (2 * (v t i * v t j) - 2 * k * (x t i * x t j) / r ^ 3) with hAdef
  set B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
    -(μ * k) * (4 * (x t i * v t j + v t i * x t j) / r ^ 3
      - 6 * (x t ⬝ᵥ v t) * (x t i * x t j) / r ^ 5) with hBdef
  have hA : A.IsSymm := IsSymm.ext fun i j => by
    simp only [hAdef, Matrix.of_apply]
    ring
  have hB : B.IsSymm := IsSymm.ext fun i j => by
    simp only [hBdef, Matrix.of_apply]
    ring
  have h2 : ∀ j m : Fin 3, iteratedDeriv 2 (fun s => tracelessPart (pointMoment μ x s) j m) t
      = tracelessPart A j m := fun j m => by
    rw [iteratedDeriv_tracelessPart (h.contDiff_pointMoment μ)]
    simp only [h.iteratedDeriv_two_pointMoment, ← hrdef, ← hAdef]
  have h3 : ∀ j m : Fin 3, iteratedDeriv 3 (fun s => tracelessPart (pointMoment μ x s) j m) t
      = tracelessPart B j m := fun j m => by
    rw [iteratedDeriv_tracelessPart (h.contDiff_pointMoment μ)]
    simp only [h.iteratedDeriv_three_pointMoment, ← hrdef, ← hBdef]
  -- the sum of the cross products of the columns
  have key : ∑ m, crossProduct (fun j => A j m) (fun k => B k m)
      = (μ ^ 2 * k / r ^ 3 * (8 * (v t ⬝ᵥ v t) - 12 * ((x t ⬝ᵥ v t) / r) ^ 2 + 8 * k / r))
        • crossProduct (x t) (v t) := by
    have hcol : ∀ m : Fin 3, crossProduct (fun j => A j m) (fun k => B k m)
        = (2 * μ * -(μ * k)) • crossProduct (v t m • v t - (k * x t m / r ^ 3) • x t)
          ((4 * v t m / r ^ 3 - 6 * (x t ⬝ᵥ v t) * x t m / r ^ 5) • x t
            + (4 * x t m / r ^ 3) • v t) := by
      intro m
      have ea : (fun j => A j m)
          = (2 * μ) • (v t m • v t - (k * x t m / r ^ 3) • x t) := by
        funext j
        simp only [hAdef, Matrix.of_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      have eb : (fun j => B j m) = (-(μ * k)) •
          ((4 * v t m / r ^ 3 - 6 * (x t ⬝ᵥ v t) * x t m / r ^ 5) • x t
            + (4 * x t m / r ^ 3) • v t) := by
        funext j
        simp only [hBdef, Matrix.of_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        ring
      simp only [ea, eb, map_smul, LinearMap.smul_apply]
      module
    have hexp : ∀ α β γ δ : ℝ,
        crossProduct (α • v t - β • x t) (γ • x t + δ • v t)
          = (-(α * γ) - β * δ) • crossProduct (x t) (v t) := by
      intro α β γ δ
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        cross_self, smul_zero, ← cross_anticomm (x t) (v t)]
      module
    simp only [hcol, hexp, ← Finset.sum_smul, smul_smul]
    congr 1
    have hv : v t ⬝ᵥ v t = v t 0 ^ 2 + v t 1 ^ 2 + v t 2 ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_three, sq]
    have hxv : x t ⬝ᵥ v t = x t 0 * v t 0 + x t 1 * v t 1 + x t 2 * v t 2 := by
      simp only [dotProduct, Fin.sum_univ_three]
    have hxx : x t 0 ^ 2 + x t 1 ^ 2 + x t 2 ^ 2 = r ^ 2 := by
      rw [← hsq]
      simp only [dotProduct, Fin.sum_univ_three, sq]
    have hsum : ∑ m : Fin 3, (-(v t m * (4 * v t m / r ^ 3 - 6 * (x t ⬝ᵥ v t) * x t m / r ^ 5))
          - k * x t m / r ^ 3 * (4 * x t m / r ^ 3))
        = -(4 * (v t ⬝ᵥ v t) / r ^ 3) + 6 * (x t ⬝ᵥ v t) ^ 2 / r ^ 5
          - 4 * k * r ^ 2 / r ^ 6 := by
      rw [← hxx, hv, hxv, Fin.sum_univ_three]
      ring
    rw [← Finset.mul_sum, hsum]
    field_simp
    ring
  rw [angularMomentumFlux]
  simp only [h2, h3]
  rw [sum_crossProduct_tracelessPart hA hB, key, smul_smul]
  congr 1
  ring

end IsKeplerMotion

/-- The mean flux of angular momentum
`(32/5)(G³/c⁵) m₁² m₂² √(G M)/a^(7/2) · (1 + (7/8) e²)/(1 - e²)²` of a binary on an ellipse. -/
noncomputable def ellipticMeanAngularMomentumFlux (G c m₁ m₂ a e : ℝ) : ℝ :=
  32 / 5 * (G ^ 3 / c ^ 5) * (m₁ ^ 2 * m₂ ^ 2) * √(G * (m₁ + m₂)) / (a ^ 3 * √a)
    * ((1 + 7 / 8 * e ^ 2) / (1 - e ^ 2) ^ 2)

/-- **The mean flux of angular momentum over one period** (Peters), along the normal `P × Q` of the
orbit. -/
theorem average_angularMomentumFlux_ellipse {a e Ω : ℝ} {P Q : EuclideanSpace ℝ (Fin 3)}
    (h : IsEllipseData a e Ω P Q) {G c m₁ m₂ : ℝ} (hM : m₁ + m₂ ≠ 0)
    (h3 : Ω ^ 2 * a ^ 3 = G * (m₁ + m₂)) (t₀ s : ℝ) :
    ⨍ t in s..s + 2 * π / Ω,
        angularMomentumFlux G c
          (pointMoment (m₁ * m₂ / (m₁ + m₂)) (ellipseOrbit a e Ω t₀ P Q)) t
      = ellipticMeanAngularMomentumFlux G c m₁ m₂ a e
        • crossProduct (WithLp.ofLp P) (WithLp.ofLp Q) := by
  have he := h.abs_e_lt_one
  have hΩ := h.ω_pos.ne'
  have hΩ0 := h.ω_pos
  have ha := h.a_pos.ne'
  have ha0 := h.a_pos
  set μ := m₁ * m₂ / (m₁ + m₂) with hμ
  set k := Ω ^ 2 * a ^ 3 with hk
  set β : ℝ := 1 - e ^ 2 with hβ
  have hβ0 : 0 < β := sub_pos.2 (pow_lt_one₀ h.e_nonneg h.e_lt_one two_ne_zero)
  set K : ℝ := 2 * G / (5 * c ^ 5) * μ ^ 2 * k ^ 2 * (Ω * a ^ 2 * √β) / a ^ 4 with hK
  set g : ℝ → ℝ := fun u => K * (12 * β * invOneSubMulCos e 5 u + 4 * invOneSubMulCos e 3 u)
    with hg
  have hgc : Continuous g := by
    have c := continuous_invOneSubMulCos he
    exact continuous_const.mul ((continuous_const.mul (c 5)).add (continuous_const.mul (c 3)))
  have hgp : Function.Periodic g (2 * π) := fun u => by
    simp only [hg, periodic_invOneSubMulCos e _ u]
  have hP : ∀ t, angularMomentumFlux G c (pointMoment μ (ellipseOrbit a e Ω t₀ P Q)) t
      = g (eccentricAnomaly e (Ω * (t - t₀))) • crossProduct (WithLp.ofLp P) (WithLp.ofLp Q) := by
    intro t
    obtain ⟨h1, h2, h4⟩ := ellipseOrbit_radius_velocity h t₀ t
    set u := eccentricAnomaly e (Ω * (t - t₀)) with hu
    have hD := (one_sub_mul_cos_pos he u).ne'
    have hn : crossProduct (ellipseOrbit a e Ω t₀ P Q t) (ellipseOrbitVelocity a e Ω t₀ P Q t)
        = (Ω * a ^ 2 * √β) • crossProduct (WithLp.ofLp P) (WithLp.ofLp Q) := by
      have ex : ellipseOrbit a e Ω t₀ P Q t
          = (a * (Real.cos u - e)) • WithLp.ofLp P + (a * √β * Real.sin u) • WithLp.ofLp Q := by
        rw [ellipseOrbit, ellipsePosition, ← hu, ← hβ]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul]
      have ev : ellipseOrbitVelocity a e Ω t₀ P Q t
          = (a * Ω / (1 - e * Real.cos u))
            • (-Real.sin u • WithLp.ofLp P + (√β * Real.cos u) • WithLp.ofLp Q) := by
        rw [ellipseOrbitVelocity, ellipseVelocity, ← hu, ← hβ]
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul]
      rw [ex, ev]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self,
        smul_zero, ← cross_anticomm (WithLp.ofLp P) (WithLp.ofLp Q)]
      have key : Ω * a ^ 2 * √β = a * Ω / (1 - e * Real.cos u)
          * (a * (Real.cos u - e) * (√β * Real.cos u) + a * √β * Real.sin u * Real.sin u) := by
        have hs : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := Real.sin_sq u
        field_simp
        linear_combination -hs
      rw [key]
      module
    have hkm := isKeplerMotion_ellipse h t₀
    rw [← hk] at hkm
    rw [hkm.angularMomentumFlux_pointMoment, hn, smul_smul, h1, h2, h4]
    congr 1
    have hec : e * Real.cos u = 1 - (1 - e * Real.cos u) := by ring
    set D := 1 - e * Real.cos u with hDdef
    have hsin : e ^ 2 * Real.sin u ^ 2 = e ^ 2 - (1 - D) ^ 2 := by
      rw [show 1 - D = e * Real.cos u by rw [hDdef]; ring, Real.sin_sq]
      ring
    have hk2 : a ^ 2 * Ω ^ 2 = k / a := by
      rw [hk]
      field_simp
    have br : 8 * (a ^ 2 * Ω ^ 2 * (1 + e * Real.cos u) / D)
          - 12 * (a ^ 2 * Ω * e * Real.sin u / (a * D)) ^ 2 + 8 * k / (a * D)
        = k / (a * D ^ 2) * (12 * β + 4 * D ^ 2) := by
      have e1 : (a ^ 2 * Ω * e * Real.sin u / (a * D)) ^ 2
          = a ^ 2 * Ω ^ 2 * (e ^ 2 * Real.sin u ^ 2) / D ^ 2 := by
        field_simp
      rw [e1, hsin, hec, hk2, hβ]
      field_simp
      ring
    rw [br]
    simp only [hg, hK, invOneSubMulCos, ← hDdef]
    field_simp
  have hw : ∀ u, g u * (1 - e * Real.cos u)
      = K * (12 * β * invOneSubMulCos e 4 u + 4 * invOneSubMulCos e 2 u) := by
    intro u
    have hD := (one_sub_mul_cos_pos he u).ne'
    simp only [hg, invOneSubMulCos]
    field_simp
  have hi : ∀ n : ℕ, IntervalIntegrable (invOneSubMulCos e n) MeasureTheory.volume 0 (2 * π) :=
    fun n => (continuous_invOneSubMulCos he n).intervalIntegrable _ _
  have i1 := (hi 4).const_mul (12 * β)
  have i2 := (hi 2).const_mul 4
  simp only [hP]
  rw [interval_average_eq, intervalIntegral.integral_smul_const,
    integral_comp_eccentricAnomaly h hgc hgp, smul_smul]
  congr 1
  simp only [hw]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_inv_one_sub_mul_cos_pow_four he, integral_inv_one_sub_mul_cos_pow_two he]
  have hsq : √β ^ 2 = β := Real.sq_sqrt hβ0.le
  have hs0 : √β ≠ 0 := (Real.sqrt_pos.2 hβ0).ne'
  have hak : √(G * (m₁ + m₂)) = Ω * (a * √a) := by
    rw [← h3, hk, show Ω ^ 2 * a ^ 3 = (Ω * (a * √a)) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt ha0.le]
      ring]
    exact Real.sqrt_sq (by positivity)
  have hsa : √a ≠ 0 := (Real.sqrt_pos.2 ha0).ne'
  have he2 : e ^ 2 = 1 - √β ^ 2 := by
    rw [hsq, hβ, sub_sub_cancel]
  have hG : G = k / (m₁ + m₂) := by
    rw [h3]
    field_simp
  rw [ellipticMeanAngularMomentumFlux, hak, ← hβ, hK, hμ]
  rw [he2]
  have hβs : β = √β ^ 2 := hsq.symm
  set σ := √β
  rw [hβs, hG]
  have hπ := Real.pi_ne_zero
  have hk0 : k ≠ 0 := by
    rw [hk]
    positivity
  field_simp
  ring

/-! ### The inspiral -/

/-- The angular momentum `μ √(G M a (1 - e²))` of a Kepler ellipse. -/
noncomputable def orbitAngularMomentum (G m₁ m₂ a e : ℝ) : ℝ :=
  m₁ * m₂ / (m₁ + m₂) * √(G * (m₁ + m₂) * (a * (1 - e ^ 2)))

/-- **The equations of Peters** for the semi-major axis and the eccentricity, from the balance of
energy and of angular momentum. -/
theorem hasDerivAt_of_balance {G c m₁ m₂ : ℝ} (hG : 0 < G) (hc : 0 < c) (h1 : 0 < m₁)
    (h2 : 0 < m₂) {a e : ℝ → ℝ} {t da de : ℝ} (ha : 0 < a t) (he0 : 0 < e t) (he1 : e t < 1)
    (hda : HasDerivAt a da t) (hde : HasDerivAt e de t)
    (hE : HasDerivAt (fun s => orbitEnergy G m₁ m₂ (a s))
      (-ellipticMeanPower G c m₁ m₂ (a t) (e t)) t)
    (hL : HasDerivAt (fun s => orbitAngularMomentum G m₁ m₂ (a s) (e s))
      (-ellipticMeanAngularMomentumFlux G c m₁ m₂ (a t) (e t)) t) :
    da = -(64 / 5 * (G ^ 3 / c ^ 5) * (m₁ * m₂ * (m₁ + m₂)) / a t ^ 3) * petersFactor (e t)
      ∧ de = -(304 / 15 * (G ^ 3 / c ^ 5) * (m₁ * m₂ * (m₁ + m₂)) * e t
        * (1 + 121 / 304 * e t ^ 2) / (a t ^ 4 * √(1 - e t ^ 2) ^ 5)) := by
  have hM := add_pos h1 h2
  have hβ : 0 < 1 - e t ^ 2 := sub_pos.2 (pow_lt_one₀ he0.le he1 two_ne_zero)
  -- the semi-major axis
  have hEd : HasDerivAt (fun s => orbitEnergy G m₁ m₂ (a s))
      (G * m₁ * m₂ / (2 * a t ^ 2) * da) t := by
    have h0 := ((hda.fun_inv ha.ne').const_mul (-(G * m₁ * m₂) / 2))
    have e' : (fun s => orbitEnergy G m₁ m₂ (a s))
        = fun s => -(G * m₁ * m₂) / 2 * (a s)⁻¹ := by
      funext s
      rw [orbitEnergy]
      ring
    rw [e']
    refine h0.congr_deriv ?_
    have := ha.ne'
    field_simp
  have hda' : da = -(64 / 5 * (G ^ 3 / c ^ 5) * (m₁ * m₂ * (m₁ + m₂)) / a t ^ 3)
      * petersFactor (e t) := by
    have h := hEd.unique hE
    rw [ellipticMeanPower] at h
    have hk : G * m₁ * m₂ / (2 * a t ^ 2) ≠ 0 := by
      have := ha.ne'
      positivity
    refine mul_left_cancel₀ hk (h.trans ?_)
    have := ha.ne'
    have := hc.ne'
    field_simp
    ring
  refine ⟨hda', ?_⟩
  -- the eccentricity
  set σ := √(1 - e t ^ 2) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hβ
  have hσ2 : σ ^ 2 = 1 - e t ^ 2 := Real.sq_sqrt hβ.le
  set w := √(a t) with hw
  have hw0 : 0 < w := Real.sqrt_pos.2 ha
  have haw : a t = w ^ 2 := (Real.sq_sqrt ha.le).symm
  set q := √(G * (m₁ + m₂)) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (mul_pos hG hM)
  have hq2 : G * (m₁ + m₂) = q ^ 2 := (Real.sq_sqrt (mul_pos hG hM).le).symm
  have hroot : √(G * (m₁ + m₂) * (a t * (1 - e t ^ 2))) = q * w * σ := by
    rw [hq2, haw, ← hσ2, show q ^ 2 * (w ^ 2 * σ ^ 2) = (q * w * σ) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hin : HasDerivAt (fun s => G * (m₁ + m₂) * (a s * (1 - e s ^ 2)))
      (G * (m₁ + m₂) * (da * (1 - e t ^ 2) + a t * -(2 * e t * de))) t :=
    ((hda.fun_mul ((hde.fun_pow 2).const_sub 1)).const_mul _).congr_deriv (by push_cast; ring)
  have hpos : 0 < G * (m₁ + m₂) * (a t * (1 - e t ^ 2)) :=
    mul_pos (mul_pos hG hM) (mul_pos ha hβ)
  have hLd := (hin.sqrt hpos.ne').const_mul (m₁ * m₂ / (m₁ + m₂))
  have h := hLd.unique hL
  rw [hroot, ellipticMeanAngularMomentumFlux, ← hq, ← hw, hda', petersFactor,
    one_sub_sq_rpow_seven_halves, ← hσ, hq2] at h
  have he2 : e t ^ 2 = 1 - σ ^ 2 := by linear_combination hσ2
  have he4 : e t ^ 4 = (1 - σ ^ 2) ^ 2 := by
    rw [← he2]
    ring
  have hG' : G = q ^ 2 / (m₁ + m₂) := by
    rw [← hq2]
    field_simp
  have := he0.ne'
  have := hc.ne'
  have := hσ0.ne'
  have := hw0.ne'
  have := hq0.ne'
  have := hM.ne'
  rw [haw, hG'] at h
  field_simp at h
  rw [he4, he2] at h
  -- the equation of `L` is linear in `de`; cancel the factors `σ⁶` and `e`
  have h6 : σ ^ 6 * (15 * (m₁ + m₂) ^ 2 * c ^ 5 * w ^ 8 * σ ^ 5 * de * e t
      + m₁ * m₂ * q ^ 6 * (1 - σ ^ 2) * (304 + 121 * (1 - σ ^ 2))) = 0 := by
    linear_combination (-1 / 12288 : ℝ) * h
  have key : e t * (15 * (m₁ + m₂) ^ 2 * c ^ 5 * w ^ 8 * σ ^ 5 * de
      + m₁ * m₂ * q ^ 6 * e t * (304 + 121 * e t ^ 2)) = 0 := by
    linear_combination (mul_eq_zero.1 h6).resolve_left (pow_ne_zero 6 hσ0.ne')
      + m₁ * m₂ * q ^ 6 * (304 + 121 * (e t ^ 2 + 1 - σ ^ 2)) * he2
  have key' := (mul_eq_zero.1 key).resolve_left he0.ne'
  rw [haw, hG']
  field_simp
  linear_combination key'

/-- **The invariant of the inspiral** (Peters): along solutions of the two equations,
`a (1 - e²) e^(-12/19) (1 + (121/304) e²)^(-870/2299)` does not change. Here `K` is
`G³ m₁ m₂ M/c⁵`. -/
theorem hasDerivAt_petersInvariant {K : ℝ} {a e : ℝ → ℝ} {t : ℝ} (ha : 0 < a t) (he0 : 0 < e t)
    (he1 : e t < 1)
    (hda : HasDerivAt a (-(64 / 5 * K / a t ^ 3) * petersFactor (e t)) t)
    (hde : HasDerivAt e (-(304 / 15 * K * e t * (1 + 121 / 304 * e t ^ 2)
      / (a t ^ 4 * √(1 - e t ^ 2) ^ 5))) t) :
    HasDerivAt (fun s => a s * (1 - e s ^ 2) * e s ^ (-(12 / 19) : ℝ)
      * (1 + 121 / 304 * e s ^ 2) ^ (-(870 / 2299) : ℝ)) 0 t := by
  have hβ : 0 < 1 - e t ^ 2 := sub_pos.2 (pow_lt_one₀ he0.le he1 two_ne_zero)
  have hS : 0 < 1 + 121 / 304 * e t ^ 2 := by positivity
  have h1 := hda.fun_mul ((hde.fun_pow 2).const_sub 1)
  have h2 := hde.rpow_const (p := (-(12 / 19) : ℝ)) (Or.inl he0.ne')
  have h3 := (((hde.fun_pow 2).const_mul (121 / 304)).const_add 1).rpow_const
    (p := (-(870 / 2299) : ℝ)) (Or.inl hS.ne')
  refine ((h1.fun_mul h2).fun_mul h3).congr_deriv ?_
  rw [Real.rpow_sub_one he0.ne', Real.rpow_sub_one hS.ne', petersFactor,
    one_sub_sq_rpow_seven_halves]
  generalize e t ^ (-(12 / 19) : ℝ) = A
  generalize (1 + 121 / 304 * e t ^ 2) ^ (-(870 / 2299) : ℝ) = B
  set σ := √(1 - e t ^ 2) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hβ
  have he2 : e t ^ 2 = 1 - σ ^ 2 := by
    rw [hσ, Real.sq_sqrt hβ.le, sub_sub_cancel]
  have he4 : e t ^ 4 = (1 - σ ^ 2) ^ 2 := by
    rw [← he2]
    ring
  have := he0.ne'
  have := ha.ne'
  have := hσ0.ne'
  have hS' : 304 + 121 * e t ^ 2 ≠ 0 := by positivity
  push_cast
  field_simp
  simp only [he4, he2]
  ring

/-- **The orbit becomes a circle**: the eccentricity decreases. -/
theorem eccentricity_deriv_neg {K a e : ℝ} (hK : 0 < K) (ha : 0 < a) (he0 : 0 < e) (he1 : e < 1) :
    -(304 / 15 * K * e * (1 + 121 / 304 * e ^ 2) / (a ^ 4 * √(1 - e ^ 2) ^ 5)) < 0 := by
  have hβ : 0 < 1 - e ^ 2 := sub_pos.2 (pow_lt_one₀ he0.le he1 two_ne_zero)
  have hσ := Real.sqrt_pos.2 hβ
  exact neg_neg_of_pos (by positivity)

end PhysicsMath.Relativity.GravitationalWaves
