module

public import PhysicsMath.Mathematics.ComplexRadialIntegrals
public import PhysicsMath.Mathematics.FeynmanParameters
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Kinematics

/-!
# The loop integral of the vertex: the integral over the energy

An electron of mass `m` goes from the momentum `p` to `p' = p + q` and exchanges, in between, a
vector particle of mass `M` with itself. The integral over the momentum `k` of the loop is

`∫ d³k ∫ dk⁰ N(k) [1/(D₁ D₂ D₃(M)) - 1/(D₁ D₂ D₃(Λ))]`,

with `D₁ = k² - m² + iε`, `D₂ = (k+q)² - m² + iε`, `D₃(M) = (k-p)² - M² + iε` and a numerator `N`
that is a polynomial of degree at most two in `k`. The integral over `ℝ⁴` does not converge
absolutely, not even at fixed `ε > 0`: near the light cone the integrand does not decay enough,
and the quadratic part of the numerator diverges logarithmically. The definition used here is:

* **the integral over `k⁰` first, then the integral over the space `ℝ³`**, each of which converges
  absolutely;
* the subtraction of the same integrand with a heavy mass `Λ` in the place of `M`
  (Pauli and Villars).

Without the subtraction the iterated integral of the quadratic part would even break Lorentz
invariance by a finite amount: `∫ d³l (|l|² E⁻⁵ - E⁻³) = -4π/3` with `E² = |l|² + Δ`, whatever
`Δ` is, so that it cancels in the difference of two masses (this remark is not used in the
proofs and is not proven here).

This file carries out the integral over `k⁰`: Feynman's parameters combine the three
denominators into one, `ℓ² - Δ + iε` with `ℓ = k + y q - z p`.

## Physical assumptions
None beyond the choice of the integral: it is an input that describes the interaction, see
`Vertex.lean`.

## Conventions
`ħ = c = 1`, signature `(+, -, -, -)`. `p` and `p'` are on the mass shell with positive energy,
`p = fourMomentum m 𝐩`. The Feynman parameters are `x = 1 - y - z`, `y`, `z`.

## Main definitions
- `quadraticNumerator c b a k = c + b_α k^α + a_αβ k^α k^β`
- `loopIntegral N p p' m M Λ ε`
- `feynmanMass m M q² y z = -x y q² + (1-z)² m² + z M²`
- `energyIntegrated`: the result of the integral over `k⁰`

## Main results
- `integrable_loopIntegrand_energy`, `integral_loopIntegrand_energy`

## References
- W. Pauli, F. Villars, *On the Invariant Regularization in Relativistic Quantum Theory*,
  Rev. Mod. Phys. 21, 434 (1949)
- R. P. Feynman, *Space-Time Approach to Quantum Electrodynamics*, Phys. Rev. 76, 769 (1949)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.RadiativeCorrections

open MeasureTheory Complex Set PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped Real

/-! ### Four-vectors and the numerator -/

/-- The four-vector with time component `t` and space components `l`. -/
def timeSpace (t : ℝ) (l : Momentum) : FourVector := ![t, l 0, l 1, l 2]

theorem fourMomentum_eq_timeSpace (m : ℝ) (p : Momentum) :
    fourMomentum m p = timeSpace (particleEnergy m p) p := rfl

theorem minkowski_timeSpace_self (t : ℝ) (l : Momentum) :
    minkowski (timeSpace t l) (timeSpace t l) = t ^ 2 - ‖l‖ ^ 2 := by
  rw [minkowski_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [timeSpace, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- A polynomial of degree at most two in the components `k^α`. -/
def quadraticNumerator (c : ℂ) (b : Fin 4 → ℂ) (a : Fin 4 → Fin 4 → ℂ) (k : FourVector) : ℂ :=
  c + ∑ α, b α * k α + ∑ α, ∑ β, a α β * k α * k β

/-- The linear coefficients after a shift of the variable by `k₀`. -/
def shiftedLinear (b : Fin 4 → ℂ) (a : Fin 4 → Fin 4 → ℂ) (k₀ : FourVector) : Fin 4 → ℂ :=
  fun α => b α + ∑ β, (a α β + a β α) * k₀ β

theorem quadraticNumerator_add (c : ℂ) (b : Fin 4 → ℂ) (a : Fin 4 → Fin 4 → ℂ)
    (k k₀ : FourVector) :
    quadraticNumerator c b a (k + k₀)
      = quadraticNumerator (quadraticNumerator c b a k₀) (shiftedLinear b a k₀) a k := by
  simp only [quadraticNumerator, shiftedLinear, Fin.sum_univ_four, Pi.add_apply, ofReal_add]
  ring

/-- The part of the numerator that does not contain `k⁰`. -/
def spatialPart (c : ℂ) (b : Fin 4 → ℂ) (a : Fin 4 → Fin 4 → ℂ) (l : Momentum) : ℂ :=
  c + ∑ i : Fin 3, b i.succ * l i + ∑ i : Fin 3, ∑ j : Fin 3, a i.succ j.succ * l i * l j

theorem quadraticNumerator_timeSpace (c : ℂ) (b : Fin 4 → ℂ) (a : Fin 4 → Fin 4 → ℂ) (t : ℝ)
    (l : Momentum) :
    quadraticNumerator c b a (timeSpace t l)
      = spatialPart c b a l + (b 0 + ∑ i : Fin 3, (a 0 i.succ + a i.succ 0) * l i) * t
        + a 0 0 * t ^ 2 := by
  have h1 : (Fin.succ 0 : Fin 4) = 1 := rfl
  have h2 : (Fin.succ 1 : Fin 4) = 2 := rfl
  have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
  simp only [quadraticNumerator, spatialPart, timeSpace, Fin.sum_univ_four, Fin.sum_univ_three,
    h1, h2, h3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ### The denominators -/

/-- The denominator `k² - M² + iε` of a propagator. -/
noncomputable def propagatorDenom (M ε : ℝ) (k : FourVector) : ℂ :=
  ((minkowski k k - M ^ 2 : ℝ) : ℂ) + ε * I

theorem propagatorDenom_im (M ε : ℝ) (k : FourVector) : (propagatorDenom M ε k).im = ε := by
  rw [propagatorDenom, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]

/-- **The integrand of the loop**, with the subtraction of Pauli and Villars:
`N(k) [1/(D₁D₂D₃(M)) - 1/(D₁D₂D₃(Λ))]`. -/
noncomputable def loopIntegrand (N : FourVector → ℂ) (p p' : FourVector) (m M Λ ε : ℝ)
    (k : FourVector) : ℂ :=
  N k * ((propagatorDenom m ε k * propagatorDenom m ε (k + (p' - p))
      * propagatorDenom M ε (k - p))⁻¹
    - (propagatorDenom m ε k * propagatorDenom m ε (k + (p' - p))
      * propagatorDenom Λ ε (k - p))⁻¹)

/-- **The loop integral**: first over the energy `k⁰`, then over the space part of `k`. -/
noncomputable def loopIntegral (N : FourVector → ℂ) (p p' : FourVector) (m M Λ ε : ℝ) : ℂ :=
  ∫ k : Momentum, ∫ t : ℝ, loopIntegrand N p p' m M Λ ε (timeSpace t k)

/-- `Δ = -x y q² + (1-z)² m² + z M²` with `x = 1 - y - z`. -/
def feynmanMass (m M q2 y z : ℝ) : ℝ :=
  -((1 - y - z) * y * q2) + (1 - z) ^ 2 * m ^ 2 + z * M ^ 2

theorem feynmanMass_nonneg (m M : ℝ) {q2 : ℝ} (hq : q2 ≤ 0) {y z : ℝ}
    (h : (y, z) ∈ unitTriangle) : 0 ≤ feynmanMass m M q2 y z := by
  obtain ⟨hy, hz, hyz⟩ := h
  dsimp only at hy hz hyz
  have h1 : 0 ≤ (1 - y - z) * y := mul_nonneg (by linarith) hy
  have h2 := mul_nonpos_of_nonneg_of_nonpos h1 hq
  have h3 := mul_nonneg (sq_nonneg (1 - z)) (sq_nonneg m)
  have h4 := mul_nonneg hz (sq_nonneg M)
  unfold feynmanMass
  linarith

/-- The momentum transfer between two momenta on the same mass shell is spacelike or zero. -/
theorem minkowski_sub_fourMomentum_nonpos (m : ℝ) (p p' : Momentum) :
    minkowski (fourMomentum m p' - fourMomentum m p) (fourMomentum m p' - fourMomentum m p)
      ≤ 0 := by
  have h : m ^ 2 ≤ minkowski (fourMomentum m p') (fourMomentum m p) := by
    rw [minkowski_fourMomentum]
    have h1 := real_inner_le_norm p' p
    have h2 : m ^ 2 + ‖p'‖ * ‖p‖ ≤ particleEnergy m p' * particleEnergy m p := by
      have hp : particleEnergy m p ^ 2 = m ^ 2 + ‖p‖ ^ 2 := by
        rw [particleEnergy, shellEnergy_sq, add_comm]
      have hp' : particleEnergy m p' ^ 2 = m ^ 2 + ‖p'‖ ^ 2 := by
        rw [particleEnergy, shellEnergy_sq, add_comm]
      refine (sq_le_sq₀ (by positivity)
        (mul_nonneg (particleEnergy_nonneg _ _) (particleEnergy_nonneg _ _))).1 ?_
      rw [mul_pow, hp, hp']
      nlinarith [mul_nonneg (sq_nonneg m) (sq_nonneg (‖p'‖ - ‖p‖))]
    linarith
  have hs := minkowski_fourMomentum_self m p
  have hs' := minkowski_fourMomentum_self m p'
  have hc := minkowski_comm (fourMomentum m p) (fourMomentum m p')
  simp only [map_sub, LinearMap.sub_apply]
  linarith

/-- **The combined denominator**: for `p² = p'² = m²` and `q = p' - p`,
`x D₁ + y D₂ + z D₃ = ℓ² - Δ + iε` with `ℓ = k + y q - z p`. -/
theorem combined_propagatorDenom {m : ℝ} {p p' : FourVector} (hp : minkowski p p = m ^ 2)
    (hp' : minkowski p' p' = m ^ 2) (M ε y z : ℝ) (k : FourVector) :
    (1 - y - z) * propagatorDenom m ε k + y * propagatorDenom m ε (k + (p' - p))
        + z * propagatorDenom M ε (k - p)
      = ((minkowski (k + y • (p' - p) - z • p) (k + y • (p' - p) - z • p)
          - feynmanMass m M (minkowski (p' - p) (p' - p)) y z : ℝ) : ℂ) + ε * I := by
  have key : (1 - y - z) * (minkowski k k - m ^ 2)
      + y * (minkowski (k + (p' - p)) (k + (p' - p)) - m ^ 2)
      + z * (minkowski (k - p) (k - p) - M ^ 2)
      = minkowski (k + y • (p' - p) - z • p) (k + y • (p' - p) - z • p)
        - feynmanMass m M (minkowski (p' - p) (p' - p)) y z := by
    have c1 := minkowski_comm p k
    have c2 := minkowski_comm p' k
    have c3 := minkowski_comm p' p
    simp only [feynmanMass, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, c1, c2, c3, hp, hp']
    ring
  simp only [propagatorDenom, ← key]
  push_cast
  ring

/-! ### The integral over the energy -/

/-- `s = |l|² + Δ - iε`. -/
noncomputable def shellShift (Δ ε : ℝ) (l : Momentum) : ℂ := ((‖l‖ ^ 2 + Δ : ℝ) : ℂ) - ε * I

/-- The result of the integral over `k⁰` at the Feynman parameters `y`, `z`, as a function of
`l = 𝐤 + y 𝐪 - z 𝐩`, for the numerator with the coefficients `c`, `b`, `a` taken after the
shift of `k` by `z p - y q`. -/
noncomputable def energyIntegrated (c : ℂ) (b : Fin 4 → ℂ) (a : Fin 4 → Fin 4 → ℂ)
    (Δ₁ Δ₂ ε : ℝ) (l : Momentum) : ℂ :=
  -(3 * π * I / 8) * (spatialPart c b a l
      * (shellShift Δ₁ ε l ^ (-(5 / 2) : ℂ) - shellShift Δ₂ ε l ^ (-(5 / 2) : ℂ)))
    + π * I / 8 * a 0 0
      * (shellShift Δ₁ ε l ^ (-(3 / 2) : ℂ) - shellShift Δ₂ ε l ^ (-(3 / 2) : ℂ))

/-- The shift `z p - y q` of the momentum of the loop. -/
def loopShift (p p' : FourVector) (y z : ℝ) : FourVector := z • p - y • (p' - p)

/-- `l = 𝐤 + y 𝐪 - z 𝐩`. -/
def spaceShifted (p p' : Momentum) (y z : ℝ) (k : Momentum) : Momentum :=
  k + (y • (p' - p) - z • p)

/-- `k = ℓ + (z p - y q)` with `ℓ = (k⁰ + y q⁰ - z p⁰, 𝐤 + y 𝐪 - z 𝐩)`. -/
theorem timeSpace_eq_add_loopShift (m : ℝ) (p p' : Momentum) (y z t : ℝ) (k : Momentum) :
    timeSpace t k
      = timeSpace (t + (y * (particleEnergy m p' - particleEnergy m p) - z * particleEnergy m p))
          (spaceShifted p p' y z k)
        + loopShift (fourMomentum m p) (fourMomentum m p') y z := by
  funext α
  fin_cases α <;>
    simp [timeSpace, loopShift, spaceShifted, fourMomentum] <;> ring

section energy

variable (c : ℂ) (b : Fin 4 → ℂ) (a : Fin 4 → Fin 4 → ℂ) (m M Λ : ℝ) {ε : ℝ}
  (p p' : Momentum)

/-- `q² = (p' - p)²`. -/
local notation "q²" => minkowski (fourMomentum m p' - fourMomentum m p)
  (fourMomentum m p' - fourMomentum m p)

/-- The product of the numerator with the third power of the combined denominator, integrated
over `k⁰`, is absolutely integrable over `k⁰` and the parameters. -/
private theorem integrable_combined (hε : 0 < ε) (k : Momentum) (M' : ℝ) :
    Integrable (fun w : ℝ × ℝ × ℝ => quadraticNumerator c b a (timeSpace w.1 k)
      * ((((w.1 + (w.2.1 * (particleEnergy m p' - particleEnergy m p)
            - w.2.2 * particleEnergy m p) : ℝ) : ℂ) ^ 2
          - shellShift (feynmanMass m M' q² w.2.1 w.2.2) ε
              (spaceShifted p p' w.2.1 w.2.2 k))⁻¹) ^ 3)
      (volume.prod (volume.restrict unitTriangle)) := by
  set τ : ℝ × ℝ → ℝ := fun r =>
    r.1 * (particleEnergy m p' - particleEnergy m p) - r.2 * particleEnergy m p with hτ
  set u : ℝ × ℝ → ℝ := fun r =>
    ‖spaceShifted p p' r.1 r.2 k‖ ^ 2 + feynmanMass m M' q² r.1 r.2 with hu
  have hτc : Continuous τ := by fun_prop
  have huc : Continuous u := by
    rw [hu]
    unfold spaceShifted feynmanMass
    fun_prop
  obtain ⟨C, hC⟩ := isCompact_unitTriangle.exists_bound_of_continuousOn hτc.continuousOn
  obtain ⟨B, hB⟩ := isCompact_unitTriangle.exists_bound_of_continuousOn huc.continuousOn
  set K : ℝ := max ((2 * max B 0 + 2) / ε) 2 * (2 + 2 * C ^ 2) with hK
  set A : ℝ := ‖spatialPart c b a k‖ + ‖b 0 + ∑ i : Fin 3, (a 0 i.succ + a i.succ 0) * k i‖
    + ‖a 0 0‖ with hA
  have hmeas : Continuous fun w : ℝ × ℝ × ℝ => quadraticNumerator c b a (timeSpace w.1 k)
      * ((((w.1 + τ w.2 : ℝ) : ℂ) ^ 2 - ((u w.2 : ℂ) - ε * I))⁻¹) ^ 3 := by
    refine Continuous.mul ?_ (Continuous.pow (Continuous.inv₀ (by fun_prop) fun w h => ?_) 3)
    · simp only [quadraticNumerator_timeSpace]
      fun_prop
    · have := congrArg Complex.im h
      simp only [sub_im, ← ofReal_pow, ofReal_im, mul_I_im, ofReal_re, zero_sub, zero_im] at this
      linarith
  have hbound : Integrable (fun w : ℝ × ℝ × ℝ => A * K ^ 3 * (1 + w.1 ^ 2)⁻¹ * 1)
      (volume.prod (volume.restrict unitTriangle)) :=
    (integrable_inv_one_add_sq.const_mul _).mul_prod (integrable_const 1)
  refine hbound.mono' hmeas.aestronglyMeasurable ?_
  have hae : ∀ᵐ w : ℝ × ℝ × ℝ ∂volume.prod (volume.restrict unitTriangle),
      w.2 ∈ unitTriangle :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_unitTriangle)
  filter_upwards [hae] with w hw
  obtain ⟨t, r⟩ := w
  dsimp only at hw ⊢
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hD : 1 + t ^ 2 ≤ K * ‖((t + τ r : ℝ) : ℂ) ^ 2 - ((u r : ℂ) - ε * I)‖ := by
    have h2 := one_add_sq_norm_le_mul (v := t) (w := τ r) (hC r hw)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h2
    have h3 := one_add_sq_le_mul_norm_sq_sub (t := t + τ r) (u := u r) (B := max B 0)
      ((le_abs_self _).trans ((hB r hw).trans (le_max_left _ _))) (le_max_right _ _) hε
    calc 1 + t ^ 2 ≤ (2 + 2 * C ^ 2) * (1 + (t + τ r) ^ 2) := h2
      _ ≤ (2 + 2 * C ^ 2) * (max ((2 * max B 0 + 2) / ε) 2
            * ‖((t + τ r : ℝ) : ℂ) ^ 2 - ((u r : ℂ) - ε * I)‖) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by rw [hK]; ring
  have hK0 : 0 < K := mul_pos (two_pos.trans_le (le_max_right _ _)) (by positivity)
  have hN : ‖quadraticNumerator c b a (timeSpace t k)‖ ≤ A * (1 + t ^ 2) := by
    rw [quadraticNumerator_timeSpace]
    have ht : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs, hA, add_mul,
      add_mul]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact le_mul_of_one_le_right (norm_nonneg _) (by nlinarith)
    · exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  have hz : ‖(((t + τ r : ℝ) : ℂ) ^ 2 - ((u r : ℂ) - ε * I))⁻¹‖ ≤ K * (1 + t ^ 2)⁻¹ := by
    have h2 : 0 < ‖((t + τ r : ℝ) : ℂ) ^ 2 - ((u r : ℂ) - ε * I)‖ :=
      pos_of_mul_pos_right (h1.trans_le hD) hK0.le
    rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ h1, inv_mul_le_iff₀ h2, mul_comm]
    exact hD
  have hA0 : 0 ≤ A := by positivity
  rw [norm_mul, norm_pow, mul_one]
  calc _ ≤ A * (1 + t ^ 2) * (K * (1 + t ^ 2)⁻¹) ^ 3 :=
        mul_le_mul hN (pow_le_pow_left₀ (norm_nonneg _) hz 3) (by positivity)
          (mul_nonneg hA0 h1.le)
    _ = A * K ^ 3 * ((1 + t ^ 2)⁻¹) ^ 2 := by
        field_simp
    _ ≤ A * K ^ 3 * (1 + t ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA0 (pow_nonneg hK0.le 3))
        exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by nlinarith))
          two_ne_zero

/-- The integrand as an integral over Feynman's parameters. -/
private theorem loopIntegrand_eq (hε : 0 < ε) (k : Momentum) (t : ℝ) :
    loopIntegrand (quadraticNumerator c b a) (fourMomentum m p) (fourMomentum m p') m M Λ ε
        (timeSpace t k)
      = 2 * ∫ r in unitTriangle,
        (quadraticNumerator c b a (timeSpace t k)
            * ((((t + (r.1 * (particleEnergy m p' - particleEnergy m p)
                  - r.2 * particleEnergy m p) : ℝ) : ℂ) ^ 2
                - shellShift (feynmanMass m M q² r.1 r.2) ε
                    (spaceShifted p p' r.1 r.2 k))⁻¹) ^ 3
          - quadraticNumerator c b a (timeSpace t k)
            * ((((t + (r.1 * (particleEnergy m p' - particleEnergy m p)
                  - r.2 * particleEnergy m p) : ℝ) : ℂ) ^ 2
                - shellShift (feynmanMass m Λ q² r.1 r.2) ε
                    (spaceShifted p p' r.1 r.2 k))⁻¹) ^ 3) := by
  have hne : ∀ M' : ℝ, ∀ r : ℝ × ℝ, ((t + (r.1 * (particleEnergy m p' - particleEnergy m p)
      - r.2 * particleEnergy m p) : ℝ) : ℂ) ^ 2 - shellShift (feynmanMass m M' q² r.1 r.2) ε
        (spaceShifted p p' r.1 r.2 k) ≠ 0 := by
    intro M' r h
    have := congrArg Complex.im h
    simp only [shellShift, sub_im, ← ofReal_pow, ofReal_im, mul_I_im, ofReal_re, zero_sub,
      zero_im] at this
    linarith
  have hc : ∀ M' : ℝ, Continuous fun r : ℝ × ℝ =>
      ((((t + (r.1 * (particleEnergy m p' - particleEnergy m p)
          - r.2 * particleEnergy m p) : ℝ) : ℂ) ^ 2
        - shellShift (feynmanMass m M' q² r.1 r.2) ε (spaceShifted p p' r.1 r.2 k))⁻¹) ^ 3 := by
    intro M'
    refine Continuous.pow (Continuous.inv₀ ?_ (hne M')) 3
    unfold shellShift spaceShifted feynmanMass
    fun_prop
  have hi : ∀ M' : ℝ, IntegrableOn (fun r : ℝ × ℝ =>
      ((((t + (r.1 * (particleEnergy m p' - particleEnergy m p)
          - r.2 * particleEnergy m p) : ℝ) : ℂ) ^ 2
        - shellShift (feynmanMass m M' q² r.1 r.2) ε (spaceShifted p p' r.1 r.2 k))⁻¹) ^ 3)
      unitTriangle := fun M' => (hc M').continuousOn.integrableOn_compact isCompact_unitTriangle
  -- Feynman's parameters for one mass
  have feyn : ∀ M' : ℝ,
      (propagatorDenom m ε (timeSpace t k)
        * propagatorDenom m ε (timeSpace t k + (fourMomentum m p' - fourMomentum m p))
        * propagatorDenom M' ε (timeSpace t k - fourMomentum m p))⁻¹
      = 2 * ∫ r in unitTriangle,
        ((((t + (r.1 * (particleEnergy m p' - particleEnergy m p)
            - r.2 * particleEnergy m p) : ℝ) : ℂ) ^ 2
          - shellShift (feynmanMass m M' q² r.1 r.2) ε (spaceShifted p p' r.1 r.2 k))⁻¹) ^ 3 := by
    intro M'
    rw [inv_mul_mul_eq_integral_triangle (by rwa [propagatorDenom_im])
      (by rwa [propagatorDenom_im]) (by rwa [propagatorDenom_im]), setIntegral_unitTriangle (hi M')]
    congr 1
    refine intervalIntegral.integral_congr fun z _ => ?_
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only
    rw [combined_propagatorDenom (minkowski_fourMomentum_self m p)
      (minkowski_fourMomentum_self m p')]
    have hk : timeSpace t k + y • (fourMomentum m p' - fourMomentum m p) - z • fourMomentum m p
        = timeSpace (t + (y * (particleEnergy m p' - particleEnergy m p)
          - z * particleEnergy m p)) (spaceShifted p p' y z k) := by
      nth_rewrite 1 [timeSpace_eq_add_loopShift m p p' y z t k]
      rw [loopShift]
      abel
    rw [hk, minkowski_timeSpace_self, shellShift]
    congr 3
    push_cast
    ring
  rw [loopIntegrand, feyn M, feyn Λ, ← mul_sub, mul_left_comm, ← integral_sub (hi M) (hi Λ),
    ← integral_const_mul]
  simp only [mul_sub]

/-- The integrand is absolutely integrable over the energy `k⁰`. -/
theorem integrable_loopIntegrand_energy (hε : 0 < ε) (k : Momentum) :
    Integrable fun t : ℝ => loopIntegrand (quadraticNumerator c b a) (fourMomentum m p)
      (fourMomentum m p') m M Λ ε (timeSpace t k) := by
  have h := ((integrable_combined c b a m p p' hε k M).sub
    (integrable_combined c b a m p p' hε k Λ)).integral_prod_left
  refine (h.const_mul 2).congr (ae_of_all _ fun t => ?_)
  exact (loopIntegrand_eq c b a m M Λ p p' hε k t).symm

/-- **The integral over the energy**: an integral over Feynman's parameters of explicit powers
of `s = |l|² + Δ - iε`. -/
theorem integral_loopIntegrand_energy (hε : 0 < ε) (k : Momentum) :
    ∫ t : ℝ, loopIntegrand (quadraticNumerator c b a) (fourMomentum m p) (fourMomentum m p')
        m M Λ ε (timeSpace t k)
      = 2 * ∫ r in unitTriangle, energyIntegrated
        (quadraticNumerator c b a (loopShift (fourMomentum m p) (fourMomentum m p') r.1 r.2))
        (shiftedLinear b a (loopShift (fourMomentum m p) (fourMomentum m p') r.1 r.2)) a
        (feynmanMass m M q² r.1 r.2) (feynmanMass m Λ q² r.1 r.2) ε
        (spaceShifted p p' r.1 r.2 k) := by
  have hM := integrable_combined c b a m p p' hε k M
  have hΛ := integrable_combined c b a m p p' hε k Λ
  rw [integral_congr_ae (ae_of_all _ fun t => loopIntegrand_eq c b a m M Λ p p' hε k t),
    integral_const_mul, integral_integral_swap
      (f := fun (t : ℝ) (r : ℝ × ℝ) => _) (hM.sub hΛ)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hM.prod_left_ae, hΛ.prod_left_ae] with r h1 h2
  set τ : ℝ := r.1 * (particleEnergy m p' - particleEnergy m p) - r.2 * particleEnergy m p
    with hτ
  set l : Momentum := spaceShifted p p' r.1 r.2 k with hl
  set k₀ : FourVector := loopShift (fourMomentum m p) (fourMomentum m p') r.1 r.2 with hk₀
  -- shift of the energy
  have shift : ∀ s : ℂ, ∫ t : ℝ, quadraticNumerator c b a (timeSpace t k)
        * (((((t + τ : ℝ)) : ℂ) ^ 2 - s)⁻¹) ^ 3
      = ∫ t : ℝ, quadraticNumerator c b a (timeSpace t l + k₀)
        * (((t : ℂ) ^ 2 - s)⁻¹) ^ 3 := by
    intro s
    rw [← integral_add_right_eq_self (fun t : ℝ => quadraticNumerator c b a (timeSpace t l + k₀)
      * (((t : ℂ) ^ 2 - s)⁻¹) ^ 3) τ]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have e : timeSpace t k = timeSpace (t + τ) l + k₀ :=
      timeSpace_eq_add_loopShift m p p' r.1 r.2 t k
    simp only [e]
  have him : ∀ Δ : ℝ, (shellShift Δ ε l).im < 0 := fun Δ => by
    rw [shellShift, sub_im, ofReal_im, mul_I_im, ofReal_re, zero_sub]
    exact neg_neg_of_pos hε
  have value : ∀ Δ : ℝ, ∫ t : ℝ, quadraticNumerator c b a (timeSpace t l + k₀)
        * (((t : ℂ) ^ 2 - shellShift Δ ε l)⁻¹) ^ 3
      = -(3 * π * I / 8) * spatialPart (quadraticNumerator c b a k₀) (shiftedLinear b a k₀) a l
          * shellShift Δ ε l ^ (-(5 / 2) : ℂ)
        + π * I / 8 * a 0 0 * shellShift Δ ε l ^ (-(3 / 2) : ℂ) := by
    intro Δ
    simp only [quadraticNumerator_add, quadraticNumerator_timeSpace (quadraticNumerator c b a k₀)]
    exact integral_quadratic_mul_inv_sq_sub_pow_three (him Δ) _ _ _
  rw [integral_sub h1 h2, shift, shift, value, value, energyIntegrated]
  ring

end energy

end PhysicsMath.ParticlePhysics.RadiativeCorrections
