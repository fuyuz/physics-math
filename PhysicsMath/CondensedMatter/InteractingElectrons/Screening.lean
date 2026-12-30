module

public import PhysicsMath.CondensedMatter.ElectronResponse.LindhardFunction
public import PhysicsMath.PlasmaPhysics.Screening.Basic

/-!
# Screening in the electron gas

If the electrons respond to the total potential as free electrons do, the static dielectric
function of the gas is

`ε(q) = 1 + (4πg/q²) χ(q)`

with Lindhard's function `χ` and `g = e²/4π`. For long wavelengths `q² (ε(q) - 1) → k_TF²` with
the **Thomas–Fermi wave number** `k_TF² = 4πg m k_F/(π²ħ²)`, and `1/ε(q) → 0`: a charge is
screened completely. The linearized equation of Thomas and Fermi, `-Δφ + k_TF² φ = 4πQ δ`, is
solved by `φ = Q e^{-k_TF r}/r`.

## Physical assumptions
- **The self-consistent (random phase) approximation**: the electrons respond to the total
  potential, their own included, like free electrons (Lindhard). This is an input, an
  approximation.
- For `φ = Q e^{-k_TF r}/r`: the equation of Thomas and Fermi, linearized, is the long-wavelength
  form of the same approximation.

## Main definitions
- `staticDielectric g ħ m k_F q`, `thomasFermiSq g ħ m k_F = k_TF²`

## Main results
- `tendsto_sq_mul_staticDielectric`, `tendsto_inv_staticDielectric`
- `thomasFermi_potential_eq`, `laplacian_thomasFermi_potential`,
  `tendsto_flux_thomasFermi_potential`

## References
- L. H. Thomas, *The calculation of atomic fields*, Proc. Camb. Philos. Soc. 23, 542 (1927)
- E. Fermi, *Eine statistische Methode zur Bestimmung einiger Eigenschaften des Atoms und ihre
  Anwendung auf die Theorie des periodischen Systems der Elemente*, Z. Phys. 48, 73 (1928)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.InteractingElectrons

open Filter Set
open PhysicsMath.CondensedMatter.ElectronResponse PhysicsMath.CondensedMatter.Electrons
open PhysicsMath.Mathematics PhysicsMath.PlasmaPhysics
open PhysicsMath.Electromagnetism.Electrostatics
open scoped Real Topology

variable {g ħ m kF Q : ℝ}

/-- The **static dielectric function** `1 + (4πg/q²) χ(q)`. -/
noncomputable def staticDielectric (g ħ m kF q : ℝ) : ℝ :=
  1 + 4 * π * g / q ^ 2 * lindhard₃ ħ m kF q

/-- The square of the Thomas–Fermi wave number, `4πg m k_F/(π²ħ²)`. -/
noncomputable def thomasFermiSq (g ħ m kF : ℝ) : ℝ := 4 * π * g * (m * kF / (π ^ 2 * ħ ^ 2))

theorem thomasFermiSq_pos (hg : 0 < g) (hħ : 0 < ħ) (hm : 0 < m) (hkF : 0 < kF) :
    0 < thomasFermiSq g ħ m kF := by
  unfold thomasFermiSq
  positivity

private theorem tendsto_lindhard₃_value (ħ m : ℝ) (hkF : 0 < kF) :
    Tendsto (lindhard₃ ħ m kF) (𝓝[>] 0) (𝓝 (m * kF / (π ^ 2 * ħ ^ 2))) := by
  have h := (tendsto_lindhardF_zero.comp (show Tendsto (fun q : ℝ => q / (2 * kF)) (𝓝[>] 0)
    (𝓝[≠] 0) from ?_)).const_mul (m * kF / (π ^ 2 * ħ ^ 2))
  · rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (lindhard₃_eq_lindhardF ħ m hkF hq).symm
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have c : Tendsto (fun q : ℝ => q / (2 * kF)) (𝓝 0) (𝓝 (0 / (2 * kF))) :=
        (continuous_id.div_const _).tendsto 0
      rw [zero_div] at c
      exact c.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
      exact (div_pos hq (by positivity)).ne'

/-- **For long wavelengths** `q² (ε(q) - 1) → k_TF²`. -/
theorem tendsto_sq_mul_staticDielectric (g ħ m : ℝ) (hkF : 0 < kF) :
    Tendsto (fun q => q ^ 2 * (staticDielectric g ħ m kF q - 1)) (𝓝[>] 0)
      (𝓝 (thomasFermiSq g ħ m kF)) := by
  refine ((tendsto_lindhard₃_value ħ m hkF).const_mul (4 * π * g)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
  rw [staticDielectric, add_sub_cancel_left]
  have := hq.ne'
  field_simp

/-- **A charge is screened completely**: `1/ε(q) → 0` for long wavelengths. -/
theorem tendsto_inv_staticDielectric (hg : 0 < g) (hħ : 0 < ħ) (hm : 0 < m) (hkF : 0 < kF) :
    Tendsto (fun q => (staticDielectric g ħ m kF q)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have kpos := thomasFermiSq_pos hg hħ hm hkF
  have num : Tendsto (fun q : ℝ => q ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have c : Tendsto (fun q : ℝ => q ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at c
    exact c.mono_left nhdsWithin_le_nhds
  have den := num.add (tendsto_sq_mul_staticDielectric g ħ m hkF)
  rw [zero_add] at den
  have h := num.div den kpos.ne'
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
  have e : q ^ 2 + q ^ 2 * (staticDielectric g ħ m kF q - 1)
      = q ^ 2 * staticDielectric g ħ m kF q := by ring
  rw [Pi.div_apply, e, div_mul_eq_div_div, div_self (pow_ne_zero 2 hq.ne'), one_div]

/-! ### The screened potential -/

/-- The library's screened potential of the charge `4πQ` with the length `1/k` is
`Q e^{-k r}/r`. -/
theorem thomasFermi_potential_eq (Q k : ℝ) (x : Space) :
    debyePotential (4 * π * Q) k⁻¹ x = Q * Real.exp (-(k * radius x)) / radius x := by
  have := Real.pi_ne_zero
  rw [debyePotential, div_inv_eq_mul, neg_mul, mul_comm (radius x)]
  field_simp

/-- `Δφ = k_TF² φ` away from the charge. -/
theorem laplacian_thomasFermi_potential (Q : ℝ) {k2 : ℝ} (hk : 0 ≤ k2) {x : Space}
    (hx : x ≠ 0) :
    laplacian (debyePotential (4 * π * Q) (√k2)⁻¹) x
      = k2 * debyePotential (4 * π * Q) (√k2)⁻¹ x := by
  rw [laplacian_debyePotential _ _ hx, inv_pow, Real.sq_sqrt hk, div_inv_eq_mul, mul_comm]

/-- The charge at the origin is `4πQ`, as the flux of `-∇φ` through small spheres. -/
theorem tendsto_flux_thomasFermi_potential (Q k : ℝ) :
    Tendsto (PlasmaPhysics.sphereFlux (negGrad (debyePotential (4 * π * Q) k⁻¹))) (𝓝[>] 0)
      (𝓝 (4 * π * Q)) :=
  tendsto_sphereFlux_debyePotential _ _

end PhysicsMath.CondensedMatter.InteractingElectrons
