module

public import PhysicsMath.Mathematics.RadialLaplacianPointwise
public import PhysicsMath.QuantumMechanics.ManyElectrons.ThomasFermi

/-!
# The equation of Thomas and Fermi

The minimum of the energy of `ThomasFermi.lean` has `(5/3) c ρ^{2/3} = V`, where `V` is the
potential that an electron feels, and `ΔV = 4πρ` away from the nucleus. With
`V = (Z/r) φ(r/b)` and `b = (3π)^{2/3}/(2^{7/3} Z^{1/3})` this is the **universal equation**
`φ''(x) = φ(x)^{3/2}/√x`, which `ScreeningFunction.lean` studies.

## Physical assumptions
- Those of `ThomasFermi.lean` (**the approximation of Thomas and Fermi**). The relation
  `(5/3) c ρ^{2/3} = V` between density and potential and Poisson's equation are hypotheses of
  `thomasFermi_equation`; that a minimizer of `ℰ` satisfies them is not proven here.
- Spherical symmetry.

## Main definitions
- `thomasFermiLength Z`

## Main results
- `thomasFermi_equation`

## References
- L. H. Thomas, *The calculation of atomic fields*, Proc. Camb. Philos. Soc. 23, 542 (1927)
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §70
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyElectrons

open PhysicsMath.Mathematics
open scoped Real Topology

/-! ### From Poisson's equation to the universal equation -/

/-- The length `b = (3π)^{2/3}/(2^{7/3} Z^{1/3}) ≈ 0.885 Z^{-1/3}` of the atom. -/
noncomputable def thomasFermiLength (Z : ℝ) : ℝ :=
  (3 * π) ^ (2 / 3 : ℝ) / (2 ^ (7 / 3 : ℝ) * Z ^ (1 / 3 : ℝ))

theorem thomasFermiLength_pos {Z : ℝ} (hZ : 0 < Z) : 0 < thomasFermiLength Z := by
  unfold thomasFermiLength
  positivity

private theorem thomasFermiLength_rpow {Z : ℝ} (hZ : 0 < Z) :
    thomasFermiLength Z ^ (3 / 2 : ℝ) = 3 * π / (2 ^ (7 / 2 : ℝ) * √Z) := by
  rw [thomasFermiLength, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow (x := 2 ^ (7 / 3 : ℝ)) (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 3 * π), ← Real.rpow_mul zero_le_two,
    ← Real.rpow_mul hZ.le, Real.sqrt_eq_rpow]
  norm_num

/-- The density with `(5/3) c ρ^{2/3} = V` is `(2V)^{3/2}/(3π²)`. -/
private theorem density_of_potential {ρ V : ℝ} (hρ : 0 ≤ ρ)
    (h : 5 / 3 * thomasFermiCoefficient * ρ ^ (2 / 3 : ℝ) = V) :
    ρ = (2 * V) ^ (3 / 2 : ℝ) / (3 * π ^ 2) := by
  have π0 := Real.pi_pos
  have e : 2 * V = (3 * π ^ 2 * ρ) ^ (2 / 3 : ℝ) := by
    rw [← h, thomasFermiCoefficient, Real.mul_rpow (by positivity) hρ]
    ring
  rw [e, ← Real.rpow_mul (by positivity)]
  norm_num

/-- The Laplacian of the potential `(Z/r) φ(r/b)` of a screened nucleus. -/
private theorem laplacian_screened {Z b : ℝ} (b0 : 0 < b) {φ φ' : ℝ → ℝ} {φ'' : ℝ}
    {y : Fin 3 → ℝ} (hy : y ≠ 0) (hφ : ∀ x, 0 < x → HasDerivAt φ (φ' x) x)
    (hφ' : HasDerivAt φ' φ'' (radius y / b)) :
    laplacian (fun z => Z / radius z * φ (radius z / b)) y = Z / (b ^ 2 * radius y) * φ'' := by
  have r0 : 0 < radius y := radius_pos hy
  set r := radius y with hr
  set u : ℝ → ℝ := fun s => Z / s * φ (s / b) with hu
  set u' : ℝ → ℝ := fun s => -Z / s ^ 2 * φ (s / b) + Z / s * (φ' (s / b) / b) with hu'
  have dq : ∀ s : ℝ, HasDerivAt (fun s => s / b) (1 / b) s := fun s =>
    (hasDerivAt_id s).div_const b
  have dinv : ∀ s : ℝ, s ≠ 0 → HasDerivAt (fun s => Z / s) (-Z / s ^ 2) s := fun s hs => by
    refine ((hasDerivAt_const s Z).div (hasDerivAt_id s) hs).congr_deriv ?_
    simp only [id]
    ring
  have d1 : ∀ s, 0 < s → HasDerivAt u (u' s) s := fun s s0 => by
    have h := (dinv s s0.ne').mul ((hφ _ (div_pos s0 b0)).comp s (dq s))
    refine h.congr_deriv ?_
    simp only [hu', Function.comp_apply]
    ring
  have dinv2 : HasDerivAt (fun s => -Z / s ^ 2) (2 * Z / r ^ 3) r := by
    refine ((hasDerivAt_const r (-Z)).div (hasDerivAt_pow 2 r)
      (pow_ne_zero 2 r0.ne')).congr_deriv ?_
    have := r0.ne'
    push_cast
    field_simp
    ring
  have d2 : HasDerivAt u' (2 * Z / r ^ 3 * φ (r / b) + -Z / r ^ 2 * (φ' (r / b) / b)
      + (-Z / r ^ 2 * (φ' (r / b) / b) + Z / r * (φ'' / b ^ 2))) r := by
    have h1 := dinv2.mul ((hφ _ (div_pos r0 b0)).comp r (dq r))
    have h2 := (dinv r r0.ne').mul ((hφ'.comp r (dq r)).div_const b)
    refine (h1.add h2).congr_deriv ?_
    simp only [Function.comp_apply]
    ring
  have lap : laplacian (fun z => u (radius z)) y = Z / (b ^ 2 * r) * φ'' := by
    rw [laplacian_comp_radius (u := u) (u' := u') hy
      ((eventually_gt_nhds r0).mono fun s hs => d1 s hs) d2, ← hr]
    have := r0.ne'
    have := b0.ne'
    simp only [hu']
    push_cast
    field_simp
    ring
  change laplacian (fun z => u (radius z)) y = _
  rw [lap]

/-- The density that goes with the value `φ x` of the screening function at `r = b x`. -/
private theorem density_of_screening {Z x r ρ Φ : ℝ} (hZ : 0 < Z) (x0 : 0 < x) (r0 : 0 < r)
    (rx : r = thomasFermiLength Z * x) (hρ : 0 ≤ ρ) (hpos : 0 ≤ Φ)
    (hV : 5 / 3 * thomasFermiCoefficient * ρ ^ (2 / 3 : ℝ) = Z / r * Φ) :
    4 * π * ρ = Z / (thomasFermiLength Z ^ 2 * r) * (Φ ^ (3 / 2 : ℝ) / √x) := by
  set b := thomasFermiLength Z with hb
  have b0 : 0 < b := thomasFermiLength_pos hZ
  have π0 := Real.pi_pos
  rw [density_of_potential hρ hV]
  have e : 2 * (Z / r * Φ) = 2 * Z * Φ / r := by ring
  have s2 : (2 : ℝ) ^ (7 / 2 : ℝ) = 8 * (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (7 / 2 : ℝ) = (3 : ℕ) + 1 / 2 by norm_num, Real.rpow_add two_pos,
      Real.rpow_natCast]
    norm_num
  have h32 : ∀ a : ℝ, 0 < a → a ^ (3 / 2 : ℝ) = a * √a := fun a a0 => by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add a0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have bb : b * √b = 3 * π / (8 * √2 * √Z) := by
    rw [← h32 b b0, hb, thomasFermiLength_rpow hZ, s2, ← Real.sqrt_eq_rpow]
  have num : (2 * Z * Φ) ^ (3 / 2 : ℝ)
      = 2 * √2 * (Z * √Z) * Φ ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hpos, Real.mul_rpow zero_le_two hZ.le, h32 2 two_pos,
      h32 Z hZ]
  rw [e, Real.div_rpow (by positivity) r0.le, num, h32 r r0, rx, Real.sqrt_mul b0.le]
  have sb : √b ≠ 0 := (Real.sqrt_pos.2 b0).ne'
  have sx : √x ≠ 0 := (Real.sqrt_pos.2 x0).ne'
  have sZ : √Z ≠ 0 := (Real.sqrt_pos.2 hZ).ne'
  have s2' : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have b' : √b = 3 * π / (8 * √2 * √Z) / b := by
    rw [← bb]
    field_simp
  rw [b']
  have sq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have sqZ : √Z ^ 2 = Z := Real.sq_sqrt hZ.le
  have := b0.ne'
  have := x0.ne'
  field_simp
  have b3 : b ^ 3 = 9 * π ^ 2 / (128 * Z) := by
    rw [show b ^ 3 = (b * √b) ^ 2 by rw [mul_pow, Real.sq_sqrt b0.le]; ring, bb,
      div_pow, mul_pow, mul_pow, mul_pow, sq2, sqZ]
    ring
  rw [sq2, sqZ, b3]
  field_simp
  ring

/-- **The equation of Thomas and Fermi**: for the potential `V = (Z/r) φ(r/b)` and the density
with `(5/3) c ρ^{2/3} = V`, Poisson's equation `ΔV = 4πρ` at a point `y` is
`φ'' = φ^{3/2}/√x` at `x = |y|/b`. -/
theorem thomasFermi_equation {Z : ℝ} (hZ : 0 < Z) {φ φ' : ℝ → ℝ} {φ'' : ℝ} {y : Fin 3 → ℝ}
    (hy : y ≠ 0) (hφ : ∀ x, 0 < x → HasDerivAt φ (φ' x) x)
    (hφ' : HasDerivAt φ' φ'' (radius y / thomasFermiLength Z))
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hV : 5 / 3 * thomasFermiCoefficient * ρ ^ (2 / 3 : ℝ)
      = Z / radius y * φ (radius y / thomasFermiLength Z)) :
    laplacian (fun z => Z / radius z * φ (radius z / thomasFermiLength Z)) y = 4 * π * ρ
      ↔ φ'' = φ (radius y / thomasFermiLength Z) ^ (3 / 2 : ℝ)
        / √(radius y / thomasFermiLength Z) := by
  set b := thomasFermiLength Z with hb
  have b0 : 0 < b := thomasFermiLength_pos hZ
  have r0 : 0 < radius y := radius_pos hy
  set r := radius y with hr
  have hpos : 0 ≤ φ (r / b) := by
    refine nonneg_of_mul_nonneg_right (a := Z / r) (hV ▸ ?_) (div_pos hZ r0)
    have := thomasFermiCoefficient_pos
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hρ _)
  have rx : r = b * (r / b) := by
    have := b0.ne'
    field_simp
  rw [laplacian_screened b0 hy hφ hφ', density_of_screening hZ (div_pos r0 b0) r0 rx hρ hpos hV,
    ← hr]
  have c0 : Z / (b ^ 2 * r) ≠ 0 := (div_pos hZ (mul_pos (pow_pos b0 2) r0)).ne'
  exact ⟨fun h => mul_left_cancel₀ c0 h, fun h => by rw [h]⟩

end PhysicsMath.QuantumMechanics.ManyElectrons
