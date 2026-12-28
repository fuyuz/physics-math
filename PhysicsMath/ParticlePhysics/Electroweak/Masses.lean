module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import PhysicsMath.ParticlePhysics.Electroweak.Doublet
public import PhysicsMath.SpaceTime.Minkowski.Basic

/-!
# The masses of the electroweak theory

At the vacuum `φ₀ = (0, v/√2)` the generators of `su(2) ⊕ u(1)` that leave `φ₀` invariant are the
multiples of `T₃ + Y`: one gauge boson stays massless, three get masses, and the three directions of
the orbit are the three flat directions of the potential. With couplings `g`, `g'` the term
`|D_μ φ₀|²` of the Lagrangian density is
`m_W² (W¹² + W²²)/2 + m_Z² Z²/2`, where `Z = cos θ_W W³ - sin θ_W B`. The fields are components of
one Lorentz index, or their contraction. Units are `ħ = c = 1`.

## Physical assumptions
None beyond the inputs: the doublet, its potential and the Yukawa couplings. The masses are read off
the quadratic part of the Lagrangian density; `Proca.lean` relates such a term to an equation of
motion.

## Main results
- `ewRep_vacuum_eq_zero_iff`: the unbroken generators are the multiples of `T₃ + Y`
- `finrank_stabilizer`, `finrank_orbit`, `range_orbitMap_vacuum`: one massless and three massive
  gauge bosons, three Goldstone directions
- `norm_sq_ewRep_vacuum_coupled`: `m_W = g v/2`, `m_Z = v √(g² + g'²)/2`, a massless photon
- `wMass_eq_zMass_mul_cos`, `rho_parameter`: `ρ = 1`
- `neutral_coupling`: the photon couples to `T₃ + Y` with `e = g sin θ_W`
- `higgsPotential_vacuum_add`: the Higgs boson has `m_H² = 2 λ v²`
- `leptonYukawa_vacuum_add`, `upYukawa_vacuum_add`: fermion masses `y v/√2`

## References
- S. Weinberg, *A model of leptons*, Phys. Rev. Lett. 19, 1264 (1967)
- P. W. Higgs, *Broken symmetries and the masses of gauge bosons*, Phys. Rev. Lett. 13, 508 (1964)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §20.1, §20.2
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.GaugeTheory.YangMills
  PhysicsMath.SpaceTime.Minkowski
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.ParticlePhysics.Electroweak

variable {lam v g g' : ℝ}

/-! ### The unbroken generator and the orbit -/

/-- The generator `T₃ + Y` of the electric charge. -/
def chargeGen : ElectroweakAlgebra := (Pi.single 2 1, 1)

theorem vacuum_zero (v : ℝ) : vacuum v 0 = 0 := rfl

theorem vacuum_one (v : ℝ) : vacuum v 1 = ((v / √2 : ℝ) : ℂ) := rfl

theorem ewRep_vacuum_zero (v : ℝ) (X : ElectroweakAlgebra) :
    ewRep X (vacuum v) 0 = ((v / √2 / 2 : ℝ) : ℂ) * (X.1 1 + I * X.1 0) := by
  have h : ewRep X (vacuum v) 0 = (ewMatrix X *ᵥ (vacuum v).ofLp) 0 :=
    congrFun (ofLp_ewRep X _) 0
  rw [h, ewMatrix_eq]
  simp [mulVec, dotProduct, Fin.sum_univ_two, vacuum_zero, vacuum_one]
  linear_combination (-(X.1 1 : ℂ) * v / (√2) / 2) * I_sq

theorem ewRep_vacuum_one (v : ℝ) (X : ElectroweakAlgebra) :
    ewRep X (vacuum v) 1 = ((v / √2 / 2 : ℝ) : ℂ) * (I * (X.2 - X.1 2)) := by
  have h : ewRep X (vacuum v) 1 = (ewMatrix X *ᵥ (vacuum v).ofLp) 1 :=
    congrFun (ofLp_ewRep X _) 1
  rw [h, ewMatrix_eq]
  simp [mulVec, dotProduct, Fin.sum_univ_two, vacuum_zero, vacuum_one]
  ring

/-- `|ρ(a, b) φ₀|² = v²/8 (a₁² + a₂² + (b - a₃)²)`. -/
theorem norm_sq_ewRep_vacuum (v : ℝ) (X : ElectroweakAlgebra) :
    ‖ewRep X (vacuum v)‖ ^ 2 = v ^ 2 / 8 * (X.1 0 ^ 2 + X.1 1 ^ 2 + (X.2 - X.1 2) ^ 2) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h4 : (v / √2 / 2) ^ 2 = v ^ 2 / 8 := by
    rw [div_pow, div_pow, h2]
    ring
  have h0 : normSq ((X.1 1 : ℂ) + I * X.1 0) = X.1 0 ^ 2 + X.1 1 ^ 2 := by
    rw [mul_comm I, normSq_add_mul_I]
    ring
  have h1 : normSq (I * ((X.2 : ℂ) - X.1 2)) = (X.2 - X.1 2) ^ 2 := by
    rw [normSq_mul, normSq_I, one_mul, ← ofReal_sub, normSq_ofReal, sq]
  rw [norm_sq_doublet, ewRep_vacuum_zero, ewRep_vacuum_one, normSq_mul, normSq_mul,
    normSq_ofReal, h0, h1, ← sq, h4]
  ring

/-- **The unbroken generators** are the multiples of `T₃ + Y`. -/
theorem ewRep_vacuum_eq_zero_iff (hv : v ≠ 0) (X : ElectroweakAlgebra) :
    ewRep X (vacuum v) = 0 ↔ ∃ c : ℝ, X = c • chargeGen := by
  have hv8 : v ^ 2 / 8 ≠ 0 := div_ne_zero (pow_ne_zero 2 hv) (by norm_num)
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_ewRep_vacuum, mul_eq_zero, or_iff_right hv8]
  constructor
  · intro h
    have h0 : X.1 0 = 0 := by
      refine eq_zero_of_pow_eq_zero (n := 2) (le_antisymm ?_ (sq_nonneg _))
      nlinarith [sq_nonneg (X.1 1), sq_nonneg (X.2 - X.1 2)]
    have h1 : X.1 1 = 0 := by
      refine eq_zero_of_pow_eq_zero (n := 2) (le_antisymm ?_ (sq_nonneg _))
      nlinarith [sq_nonneg (X.1 0), sq_nonneg (X.2 - X.1 2)]
    have h2 : X.2 - X.1 2 = 0 := by
      refine eq_zero_of_pow_eq_zero (n := 2) (le_antisymm ?_ (sq_nonneg _))
      nlinarith [sq_nonneg (X.1 0), sq_nonneg (X.1 1)]
    refine ⟨X.2, Prod.ext (funext fun i => ?_) ?_⟩
    · fin_cases i
      · simpa [chargeGen] using h0
      · simpa [chargeGen] using h1
      · simpa [chargeGen] using (sub_eq_zero.1 h2).symm
    · simp [chargeGen]
  · rintro ⟨c, rfl⟩
    simp [chargeGen]

theorem ker_orbitMap_vacuum (hv : v ≠ 0) :
    LinearMap.ker (orbitMap ewRep (vacuum v)) = ℝ ∙ chargeGen := by
  ext X
  rw [LinearMap.mem_ker, orbitMap_apply, ewRep_vacuum_eq_zero_iff hv,
    Submodule.mem_span_singleton]
  exact exists_congr fun c => eq_comm

/-- One generator is unbroken: one gauge boson is massless. -/
theorem finrank_stabilizer (hv : v ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (orbitMap ewRep (vacuum v))) = 1 := by
  rw [ker_orbitMap_vacuum hv, finrank_span_singleton]
  intro h
  exact one_ne_zero (α := ℝ) (congrArg Prod.snd h)

/-- The orbit of the vacuum is three-dimensional, so three gauge bosons are massive. -/
theorem finrank_orbit (hv : v ≠ 0) :
    Module.finrank ℝ (LinearMap.range (orbitMap ewRep (vacuum v))) = 3 := by
  have h := (orbitMap ewRep (vacuum v)).finrank_range_add_finrank_ker
  rw [finrank_stabilizer hv, Module.finrank_prod, Module.finrank_fin_fun,
    Module.finrank_self] at h
  exact Nat.add_right_cancel h

theorem finrank_massive (hv : v ≠ 0) :
    Module.finrank ℝ (LinearMap.range (gaugeMassForm ewRep (vacuum v))) = 3 := by
  rw [finrank_range_gaugeMassForm, finrank_orbit hv]

theorem vacuum_ne_zero (hv : v ≠ 0) : vacuum v ≠ 0 := fun h => by
  have h1 := norm_vacuum_sq v
  rw [h, norm_zero, zero_pow two_ne_zero] at h1
  exact pow_ne_zero 2 hv (by linarith)

/-- The tangent space of the orbit is the orthogonal complement of the vacuum: all directions
along the sphere of vacua. -/
theorem range_orbitMap_vacuum (hv : v ≠ 0) :
    LinearMap.range (orbitMap ewRep (vacuum v)) = (ℝ ∙ vacuum v)ᗮ := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨X, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, orbitMap_apply, inner_ewRep_self]
  · have h4 : Module.finrank ℝ Doublet = 4 := by
      rw [← Module.finrank_mul_finrank ℝ ℂ Doublet, finrank_real_complex,
        finrank_euclideanSpace_fin]
    have h := (ℝ ∙ vacuum v).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (vacuum_ne_zero hv), h4] at h
    rw [finrank_orbit hv]
    lia

/-! ### The masses of the gauge bosons -/

/-- The element of the gauge algebra built from the gauge fields `W`, `B` and the couplings. -/
def coupled (g g' : ℝ) (W : Fin 3 → ℝ) (B : ℝ) : ElectroweakAlgebra := (g • W, g' * B)

/-- The mass `g v/2` of the `W` bosons. -/
noncomputable def wMass (g v : ℝ) : ℝ := g * v / 2

/-- The mass `v √(g² + g'²)/2` of the `Z` boson. -/
noncomputable def zMass (g g' v : ℝ) : ℝ := v * √(g ^ 2 + g' ^ 2) / 2

/-- The cosine of the Weinberg angle. -/
noncomputable def cosWeinberg (g g' : ℝ) : ℝ := g / √(g ^ 2 + g' ^ 2)

/-- The sine of the Weinberg angle. -/
noncomputable def sinWeinberg (g g' : ℝ) : ℝ := g' / √(g ^ 2 + g' ^ 2)

/-- The `Z` field `cos θ_W W³ - sin θ_W B`. -/
noncomputable def zField (g g' W₃ B : ℝ) : ℝ := cosWeinberg g g' * W₃ - sinWeinberg g g' * B

/-- The photon field `sin θ_W W³ + cos θ_W B`. -/
noncomputable def photonField (g g' W₃ B : ℝ) : ℝ := sinWeinberg g g' * W₃ + cosWeinberg g g' * B

/-- The elementary charge `e = g sin θ_W`. -/
noncomputable def elementaryCharge (g g' : ℝ) : ℝ := g * sinWeinberg g g'

private theorem sqrt_couplings_ne_zero (h : g ^ 2 + g' ^ 2 ≠ 0) : √(g ^ 2 + g' ^ 2) ≠ 0 := by
  rw [Ne, Real.sqrt_eq_zero (add_nonneg (sq_nonneg g) (sq_nonneg g'))]
  exact h

/-- The Weinberg angle is an angle: `cos² θ_W + sin² θ_W = 1`. -/
theorem cos_sq_add_sin_sq_weinberg (h : g ^ 2 + g' ^ 2 ≠ 0) :
    cosWeinberg g g' ^ 2 + sinWeinberg g g' ^ 2 = 1 := by
  rw [cosWeinberg, sinWeinberg, div_pow, div_pow, ← add_div,
    Real.sq_sqrt (add_nonneg (sq_nonneg g) (sq_nonneg g')), div_self h]

/-- The change to `Z` and the photon field is a rotation, so their kinetic terms keep the standard
normalization. -/
theorem zField_sq_add_photonField_sq (h : g ^ 2 + g' ^ 2 ≠ 0) (W₃ B : ℝ) :
    zField g g' W₃ B ^ 2 + photonField g g' W₃ B ^ 2 = W₃ ^ 2 + B ^ 2 := by
  rw [zField, photonField]
  linear_combination (W₃ ^ 2 + B ^ 2) * cos_sq_add_sin_sq_weinberg h

/-- `m_W = m_Z cos θ_W`. -/
theorem wMass_eq_zMass_mul_cos (g g' v : ℝ) : wMass g v = zMass g g' v * cosWeinberg g g' := by
  rcases eq_or_ne (g ^ 2 + g' ^ 2) 0 with h | h
  · have hg : g = 0 := by
      refine eq_zero_of_pow_eq_zero (n := 2) (le_antisymm ?_ (sq_nonneg _))
      nlinarith [sq_nonneg g']
    rw [wMass, cosWeinberg, hg, zero_mul, zero_div, zero_div, mul_zero]
  · have h' := sqrt_couplings_ne_zero h
    rw [wMass, zMass, cosWeinberg]
    field_simp

/-- **The `ρ` parameter** `m_W²/(m_Z² cos² θ_W)` equals one for a Higgs doublet. -/
theorem rho_parameter (hg : g ≠ 0) (hv : v ≠ 0) (g' : ℝ) :
    wMass g v ^ 2 / (zMass g g' v ^ 2 * cosWeinberg g g' ^ 2) = 1 := by
  rw [← mul_pow, ← wMass_eq_zMass_mul_cos, div_self]
  exact pow_ne_zero 2 (div_ne_zero (mul_ne_zero hg hv) two_ne_zero)

private theorem zMass_mul_zField_sq (g g' v W₃ B : ℝ) :
    zMass g g' v ^ 2 * zField g g' W₃ B ^ 2 = v ^ 2 / 4 * (g * W₃ - g' * B) ^ 2 := by
  have key : √(g ^ 2 + g' ^ 2) * zField g g' W₃ B = g * W₃ - g' * B := by
    rcases eq_or_ne (g ^ 2 + g' ^ 2) 0 with h | h
    · have hg : g = 0 := by
        refine eq_zero_of_pow_eq_zero (n := 2) (le_antisymm ?_ (sq_nonneg _))
        nlinarith [sq_nonneg g']
      have hg' : g' = 0 := by
        refine eq_zero_of_pow_eq_zero (n := 2) (le_antisymm ?_ (sq_nonneg _))
        nlinarith [sq_nonneg g]
      rw [h, Real.sqrt_zero, hg, hg', zero_mul, zero_mul, zero_mul, sub_zero]
    · have h' := sqrt_couplings_ne_zero h
      rw [zField, cosWeinberg, sinWeinberg]
      field_simp
  rw [← key, zMass]
  ring

/-- **The masses of the gauge bosons**: the term `|D_μ φ₀|²` of the constant vacuum field is
`m_W² (W¹² + W²²)/2 + m_Z² Z²/2`; the photon field does not appear. -/
theorem norm_sq_ewRep_vacuum_coupled (g g' v : ℝ) (W : Fin 3 → ℝ) (B : ℝ) :
    ‖ewRep (coupled g g' W B) (vacuum v)‖ ^ 2
      = 1 / 2 * (wMass g v ^ 2 * (W 0 ^ 2 + W 1 ^ 2)
          + zMass g g' v ^ 2 * zField g g' (W 2) B ^ 2) := by
  rw [norm_sq_ewRep_vacuum, zMass_mul_zField_sq, wMass]
  simp only [coupled, Pi.smul_apply, smul_eq_mul]
  ring

/-- The same summed over the Lorentz index: the mass term of the Lagrangian density. -/
theorem higgsKinetic_vacuum (g g' v : ℝ) (W : Fin 4 → Fin 3 → ℝ) (B : Fin 4 → ℝ) :
    ∑ μ, metricSign μ * ‖ewRep (coupled g g' (W μ) (B μ)) (vacuum v)‖ ^ 2
      = 1 / 2 * ∑ μ, metricSign μ * (wMass g v ^ 2 * (W μ 0 ^ 2 + W μ 1 ^ 2)
          + zMass g g' v ^ 2 * zField g g' (W μ 2) (B μ) ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [norm_sq_ewRep_vacuum_coupled]
  ring

/-- **The photon couples to the electric charge** `t₃ + y` with strength `e = g sin θ_W`: the
neutral part of the covariant derivative on a field of isospin `t₃` and hypercharge `y`. -/
theorem neutral_coupling (h : g ^ 2 + g' ^ 2 ≠ 0) (t₃ y W₃ B : ℝ) :
    g * W₃ * t₃ + g' * B * y
      = elementaryCharge g g' * (t₃ + y) * photonField g g' W₃ B
        + (g * cosWeinberg g g' * t₃ - g' * sinWeinberg g g' * y) * zField g g' W₃ B := by
  have h' := sqrt_couplings_ne_zero h
  have hs : √(g ^ 2 + g' ^ 2) ^ 2 = g ^ 2 + g' ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg g) (sq_nonneg g'))
  rw [elementaryCharge, photonField, zField, cosWeinberg, sinWeinberg]
  field_simp
  rw [hs]
  ring

/-- `e = g sin θ_W = g' cos θ_W`. -/
theorem elementaryCharge_eq (g g' : ℝ) : elementaryCharge g g' = g' * cosWeinberg g g' := by
  rw [elementaryCharge, sinWeinberg, cosWeinberg]
  ring

/-! ### The Higgs boson -/

/-- The Hessian at the vacuum: `8 λ ⟪φ₀, u⟫ ⟪φ₀, w⟫`. -/
theorem hessian_vacuum (lam v : ℝ) (u w : Doublet) :
    fderiv ℝ (fderiv ℝ (higgsPotential lam v)) (vacuum v) u w
      = 8 * lam * ⟪vacuum v, u⟫_ℝ * ⟪vacuum v, w⟫_ℝ := by
  rw [hessian_higgsPotential, norm_vacuum_sq, sub_self, mul_zero, zero_mul, zero_add]

/-- **The Goldstone directions**: the kernel of the Hessian at the vacuum is the tangent space of
the orbit. -/
theorem ker_hessian_vacuum (hlam : lam ≠ 0) (hv : v ≠ 0) :
    LinearMap.ker (fderiv ℝ (fderiv ℝ (higgsPotential lam v)) (vacuum v)).toLinearMap
      = LinearMap.range (orbitMap ewRep (vacuum v)) := by
  refine le_antisymm (fun u hu => ?_) (range_orbitMap_le_ker_hessian _ _
    (contDiff_higgsPotential lam v) (fun X φ => fderiv_higgsPotential_ewRep lam v X φ)
    (fderiv_higgsPotential_of_norm (norm_vacuum_sq v)))
  rw [range_orbitMap_vacuum hv, Submodule.mem_orthogonal_singleton_iff_inner_right]
  have h : fderiv ℝ (fderiv ℝ (higgsPotential lam v)) (vacuum v) u (vacuum v) = 0 :=
    DFunLike.congr_fun hu (vacuum v)
  rw [hessian_vacuum, real_inner_self_eq_norm_sq, norm_vacuum_sq] at h
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_right
    (div_ne_zero (pow_ne_zero 2 hv) two_ne_zero))).resolve_left
    (mul_ne_zero (by norm_num) hlam)

/-- **The Higgs boson**: along `(0, (v + h)/√2)`, where `h` has the standard kinetic term
`(∂h)²/2`, the potential is `m_H² h²/2 + λ v h³ + λ h⁴/4` with `m_H² = 2 λ v²`. -/
theorem higgsPotential_vacuum_add (lam v h : ℝ) :
    higgsPotential lam v (vacuum (v + h))
      = (2 * lam * v ^ 2) * h ^ 2 / 2 + lam * v * h ^ 3 + lam * h ^ 4 / 4 := by
  rw [higgsPotential, norm_vacuum_sq]
  ring

/-- **Unitary gauge**: every value of the Higgs field is an `SU(2)` transform of
`(0, (v + h)/√2)` with `v + h ≥ 0`. -/
theorem exists_unitary_gauge (v : ℝ) (φ : Doublet) :
    ∃ U ∈ specialUnitary 2, ∃ h : ℝ, 0 ≤ v + h ∧
      φ.ofLp = (U : CMatrix 2) *ᵥ (vacuum (v + h)).ofLp := by
  obtain ⟨U, hU, hφ⟩ := exists_specialUnitary_mulVec φ
  have h2 : √2 ≠ 0 := Real.sqrt_ne_zero'.2 two_pos
  have hv : v + (√2 * ‖φ‖ - v) = √2 * ‖φ‖ := by ring
  refine ⟨U, hU, √2 * ‖φ‖ - v, ?_, ?_⟩
  · rw [hv]
    positivity
  · have hvac : (vacuum (v + (√2 * ‖φ‖ - v))).ofLp = ![0, (‖φ‖ : ℂ)] := by
      rw [hv, vacuum, mul_div_cancel_left₀ _ h2]
    rw [hvac]
    exact hφ

/-! ### Fermion masses -/

/-- The Yukawa coupling `y (L† φ) e` of a left-handed doublet `L` and a right-handed singlet
`e`, without its Hermitian conjugate. -/
def leptonYukawa (y : ℝ) (L : Fin 2 → ℂ) (e : ℂ) (φ : Fin 2 → ℂ) : ℂ :=
  y * (conj (L 0) * φ 0 + conj (L 1) * φ 1) * e

/-- The coupling `y (Q† φ̃) u` with `φ̃ = i σ₂ φ* = (φ₂*, -φ₁*)`, which gives the up quarks their
mass. -/
def upYukawa (y : ℝ) (Q : Fin 2 → ℂ) (u : ℂ) (φ : Fin 2 → ℂ) : ℂ :=
  y * (conj (Q 0) * conj (φ 1) + conj (Q 1) * -conj (φ 0)) * u

/-- At `(0, (v + h)/√2)` the lower member of the doublet gets a Dirac mass term with
`m = y v/√2`, coupled to the Higgs boson with strength `m/v`; the upper one, the neutrino, gets
none. -/
theorem leptonYukawa_vacuum_add (y v h : ℝ) (L : Fin 2 → ℂ) (e : ℂ) :
    leptonYukawa y L e (vacuum (v + h)).ofLp
      = ((y * v / √2 + y / √2 * h : ℝ) : ℂ) * (conj (L 1) * e) := by
  rw [leptonYukawa, vacuum_zero, vacuum_one]
  push_cast
  ring

/-- The up quark, the upper member, gets the mass `y v/√2`. -/
theorem upYukawa_vacuum_add (y v h : ℝ) (Q : Fin 2 → ℂ) (u : ℂ) :
    upYukawa y Q u (vacuum (v + h)).ofLp
      = ((y * v / √2 + y / √2 * h : ℝ) : ℂ) * (conj (Q 0) * u) := by
  rw [upYukawa, vacuum_zero, vacuum_one, conj_ofReal, map_zero]
  push_cast
  ring

end PhysicsMath.ParticlePhysics.Electroweak
