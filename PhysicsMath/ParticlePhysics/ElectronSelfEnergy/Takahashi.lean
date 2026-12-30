module

public import Mathlib.Algebra.Polynomial.Roots
public import PhysicsMath.ParticlePhysics.ElectronSelfEnergy.Loop
public import PhysicsMath.ParticlePhysics.RadiativeCorrections.Vertex

/-!
# The Ward–Takahashi identity for one loop

The vertex of one loop is defined here as a matrix `V^μ` for **arbitrary** four-momenta `p` of the
incoming and `p + q` of the outgoing electron,

`V^μ = -i e² ∫ d⁴k/(2π)⁴ γ^ν (k̸ + q̸ + m) γ^μ (k̸ + m) γ_ν [1/(D₁D₂D₃(M)) - 1/(D₁D₂D₃(Λ))]`,

with the conventions of `RadiativeCorrections/Vertex.lean`; between the spinors of two momenta on
the mass shell it is the vertex of that file. Takahashi's identity says that its contraction with
the momentum transfer is the difference of the self-energies of `Loop.lean`:

`q_μ V^μ = Σ(p) - Σ(p + q)` in the limit `ε → 0+`,

that is, `q_μ Γ^μ = S⁻¹(p + q) - S⁻¹(p)` for `Γ^μ = γ^μ + V^μ` and
`S⁻¹(p) = p̸ - m - Σ(p)`. It rests on the identity of the numerators
`(k̸' + m) q̸ (k̸ + m) = (k'² - m²)(k̸ + m) - (k² - m²)(k̸' + m)`, `k' = k + q`. The numerators have
`m²` and the denominators `m² - iε`; the difference is `iε` times a convergent integral, which
vanishes in the limit **for all `p`, `q`**.

## Physical assumptions
Those of `Vertex.lean` and `Loop.lean`; no postulate is added.

## Main definitions
- `vertexOperator γ e m M Λ ε p q μ = V^μ`
- `inversePropagator γ α m M Λ p = S⁻¹(p)` (the limit `ε → 0+`)

## Main results
- `slash_mul_slash_mul_slash`: the identity of the numerators
- `integrable_vertexOperator_energy`, `integrable_vertexOperator_space`: absolute convergence
- `diracBar_vertexOperator`: `ū' V^μ u` is `vertexCorrection`
- `tendsto_takahashi`: `q_μ V^μ - (Σ(p) - Σ(p+q)) → 0` for all `p`, `q`
- `tendsto_takahashi_of_below`: `q_μ Γ^μ → S⁻¹(p+q) - S⁻¹(p)` below the threshold

## References
- J. C. Ward, *An Identity in Quantum Electrodynamics*, Phys. Rev. 78, 182 (1950)
- Y. Takahashi, *On the generalized Ward identity*, Nuovo Cimento 6, 371 (1957)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §7.1
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ElectronSelfEnergy

open Matrix Complex MeasureTheory Set Filter PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.RadiativeCorrections
  PhysicsMath.ParticlePhysics.VacuumPolarization
open scoped Real Topology

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-! ### The identity of the numerators -/

/-- **`(k̸' + m) q̸ (k̸ + m) = (k'² - m²)(k̸ + m) - (k² - m²)(k̸' + m)`** with `k' = k + q`. -/
theorem slash_mul_slash_mul_slash (h : IsClifford γ) (m : ℝ) (q k : FourVector) :
    (slash γ (k + q) + (m : ℂ) • 1) * slash γ q * (slash γ k + (m : ℂ) • 1)
      = ((minkowski (k + q) (k + q) - m ^ 2 : ℝ) : ℂ) • (slash γ k + (m : ℂ) • 1)
        - ((minkowski k k - m ^ 2 : ℝ) : ℂ) • (slash γ (k + q) + (m : ℂ) • 1) := by
  have hadd : slash γ (k + q) = slash γ k + slash γ q := by
    simp only [slash, Pi.add_apply, mul_add, ofReal_add, add_smul, Finset.sum_add_distrib]
  have hq : slash γ q = slash γ (k + q) - slash γ k := by rw [hadd, add_sub_cancel_left]
  have hk := h.slash_mul_self k
  have hk' := h.slash_mul_self (k + q)
  set A := slash γ (k + q) with hA
  set B := slash γ k with hB
  rw [hq]
  have e : (A + (m : ℂ) • 1) * (A - B) * (B + (m : ℂ) • 1)
      = A * A * B + (m : ℂ) • (A * A) - A * (B * B) - (m : ℂ) ^ 2 • B + (m : ℂ) ^ 2 • A
        - (m : ℂ) • (B * B) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    module
  rw [e, hk, hk']
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  push_cast
  module

/-! ### The vertex for arbitrary momenta -/

/-- `1/(D₁D₂D₃(M)) - 1/(D₁D₂D₃(Λ))` with `D₂ = (k+q)² - m² + iε`,
`D₃ = (k-p)² - M² + iε`. -/
noncomputable def vertexDenominators (m M Λ ε : ℝ) (p q k : FourVector) : ℂ :=
  (propagatorDenom m ε k * propagatorDenom m ε (k + q) * propagatorDenom M ε (k - p))⁻¹
    - (propagatorDenom m ε k * propagatorDenom m ε (k + q) * propagatorDenom Λ ε (k - p))⁻¹

/-- **The vertex of one loop** `V^μ` as a matrix, for arbitrary momenta `p` and `p + q`: first
the integral over `k⁰`, then over space. -/
noncomputable def vertexOperator (γ : Fin 4 → Matrix n n ℂ) (e m M Λ ε : ℝ) (p q : FourVector)
    (μ : Fin 4) : Matrix n n ℂ :=
  Matrix.of fun i j => -(I * (e : ℂ) ^ 2 / (2 * π) ^ 4)
    * ∫ k : Momentum, ∫ t : ℝ, vertexDenominators m M Λ ε p q (timeSpace t k)
      * vertexMatrix γ m q (timeSpace t k) μ i j

/-- `Δ = (1-z) m² + z M² - y q² - z p² + (y q - z p)²`, the mass in the combined denominator. -/
def vertexDelta (m M : ℝ) (p q : FourVector) (y z : ℝ) : ℝ :=
  (1 - z) * m ^ 2 + z * M ^ 2 - y * minkowski q q - z * minkowski p p
    + minkowski (y • q - z • p) (y • q - z • p)

private theorem vertexDelta_eq (m M : ℝ) (p q : FourVector) (y z : ℝ) :
    vertexDelta m M p q y z
      = (m ^ 2 + z * (M ^ 2 - m ^ 2 - minkowski p p) + z ^ 2 * minkowski p p)
        + (-minkowski q q - 2 * z * minkowski p q) * y + minkowski q q * y ^ 2 := by
  have c := minkowski_comm q p
  simp only [vertexDelta, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, c]
  ring

private theorem continuous_vertexDelta (m M : ℝ) (p q : FourVector) :
    Continuous fun r : ℝ × ℝ => vertexDelta m M p q r.1 r.2 := by
  simp only [vertexDelta_eq]
  fun_prop

/-- The combined denominator of the three propagators, for arbitrary momenta. -/
private theorem combined_vertex_denom (m M ε y z t : ℝ) (p q : FourVector) (k : Momentum) :
    (1 - y - z) * propagatorDenom m ε (timeSpace t k)
        + y * propagatorDenom m ε (timeSpace t k + q)
        + z * propagatorDenom M ε (timeSpace t k - p)
      = (((t + (y * q 0 - z * p 0) : ℝ)) : ℂ) ^ 2
        - shellShift (vertexDelta m M p q y z) ε (k + (y • spaceOf q - z • spaceOf p)) := by
  have e : timeSpace t k + (y • q - z • p)
      = timeSpace (t + (y * q 0 - z * p 0)) (k + (y • spaceOf q - z • spaceOf p)) := by
    funext α
    fin_cases α <;> simp [timeSpace, spaceOf]
  have key : (1 - y - z) * (minkowski (timeSpace t k) (timeSpace t k) - m ^ 2)
      + y * (minkowski (timeSpace t k + q) (timeSpace t k + q) - m ^ 2)
      + z * (minkowski (timeSpace t k - p) (timeSpace t k - p) - M ^ 2)
      = (t + (y * q 0 - z * p 0)) ^ 2
        - (‖k + (y • spaceOf q - z • spaceOf p)‖ ^ 2 + vertexDelta m M p q y z) := by
    have h1 : (t + (y * q 0 - z * p 0)) ^ 2 - ‖k + (y • spaceOf q - z • spaceOf p)‖ ^ 2
        = minkowski (timeSpace t k + (y • q - z • p)) (timeSpace t k + (y • q - z • p)) := by
      rw [e, minkowski_timeSpace_self]
    have c1 := minkowski_comm q (timeSpace t k)
    have c2 := minkowski_comm p (timeSpace t k)
    have c3 := minkowski_comm q p
    rw [← sub_sub, h1]
    simp only [vertexDelta, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, c1, c2, c3]
    ring
  have keyC := congrArg (fun r : ℝ => (r : ℂ)) key
  simp only [propagatorDenom, shellShift]
  push_cast at keyC ⊢
  linear_combination keyC

/-! ### The integrals with a quadratic numerator -/

section quadratic

variable (c : ℂ) (b : Fin 4 → ℂ) (a : Fin 4 → Fin 4 → ℂ) (m : ℝ) {ε : ℝ} (p q : FourVector)

private theorem exists_norm_quadraticNumerator_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k : FourVector,
      ‖quadraticNumerator c b a k‖ ≤ A * (1 + ‖k‖) ^ 2 := by
  refine ⟨‖c‖ + ∑ α, ‖b α‖ + ∑ α, ∑ β, ‖a α β‖, by positivity, fun k => ?_⟩
  have h1 : (1 : ℝ) ≤ (1 + ‖k‖) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have hk : ∀ α, ‖(k α : ℂ)‖ ≤ ‖k‖ := fun α => by
    rw [norm_real]
    exact norm_le_pi_norm k α
  have h2 : ‖k‖ ≤ (1 + ‖k‖) ^ 2 := by nlinarith [norm_nonneg k]
  have h3 : ‖k‖ * ‖k‖ ≤ (1 + ‖k‖) ^ 2 := by nlinarith [norm_nonneg k]
  rw [quadraticNumerator, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
  refine norm_add₃_le.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact le_mul_of_one_le_right (norm_nonneg _) h1
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hk α).trans h2) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul (hk α) (hk β) (norm_nonneg _)
      (norm_nonneg _)).trans h3) (norm_nonneg _)

/-- The numerator times the third power of the combined denominator, over `k⁰` and Feynman's
parameters. -/
private theorem integrable_vertex_combined (hε : 0 < ε) (k : Momentum) (M' : ℝ) :
    Integrable (fun w : ℝ × ℝ × ℝ => quadraticNumerator c b a (timeSpace w.1 k)
      * ((((w.1 + (w.2.1 * q 0 - w.2.2 * p 0) : ℝ) : ℂ) ^ 2
          - shellShift (vertexDelta m M' p q w.2.1 w.2.2) ε
              (k + (w.2.1 • spaceOf q - w.2.2 • spaceOf p)))⁻¹) ^ 3)
      (volume.prod (volume.restrict unitTriangle)) := by
  set τ : ℝ × ℝ → ℝ := fun r => r.1 * q 0 - r.2 * p 0 with hτ
  set u : ℝ × ℝ → ℝ := fun r =>
    ‖k + (r.1 • spaceOf q - r.2 • spaceOf p)‖ ^ 2 + vertexDelta m M' p q r.1 r.2 with hu
  have hτc : Continuous τ := by fun_prop
  have huc : Continuous u :=
    Continuous.add (by fun_prop) (continuous_vertexDelta m M' p q)
  obtain ⟨C, hC⟩ := isCompact_unitTriangle.exists_bound_of_continuousOn hτc.continuousOn
  obtain ⟨B, hB⟩ := isCompact_unitTriangle.exists_bound_of_continuousOn huc.continuousOn
  set K : ℝ := max ((2 * B + 2) / ε) 2 * (2 + 2 * C ^ 2) with hK
  set A : ℝ := ‖spatialPart c b a k‖ + ‖b 0 + ∑ i : Fin 3, (a 0 i.succ + a i.succ 0) * k i‖
    + ‖a 0 0‖ with hA
  have hmeas : Continuous fun w : ℝ × ℝ × ℝ => quadraticNumerator c b a (timeSpace w.1 k)
      * ((((w.1 + τ w.2 : ℝ) : ℂ) ^ 2 - ((u w.2 : ℂ) - ε * I))⁻¹) ^ 3 := by
    refine Continuous.mul ?_ (Continuous.pow (Continuous.inv₀ (by fun_prop) fun w h => ?_) 3)
    · have e : (fun w : ℝ × ℝ × ℝ => quadraticNumerator c b a (timeSpace w.1 k))
          = fun w => spatialPart c b a k
            + (b 0 + ∑ i : Fin 3, (a 0 i.succ + a i.succ 0) * k i) * w.1 + a 0 0 * w.1 ^ 2 :=
        funext fun w => quadraticNumerator_timeSpace _ _ _ _ _
      rw [e]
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
    have h3 := one_add_sq_le_mul_norm_sq_sub (t := t + τ r) (u := u r)
      ((le_abs_self _).trans (hB r hw)) hε
    calc 1 + t ^ 2 ≤ (2 + 2 * C ^ 2) * (1 + (t + τ r) ^ 2) := h2
      _ ≤ (2 + 2 * C ^ 2) * (max ((2 * B + 2) / ε) 2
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

private theorem vertex_integrand_eq (hε : 0 < ε) (M' : ℝ) (k : Momentum) (t : ℝ) :
    quadraticNumerator c b a (timeSpace t k)
        * (propagatorDenom m ε (timeSpace t k) * propagatorDenom m ε (timeSpace t k + q)
          * propagatorDenom M' ε (timeSpace t k - p))⁻¹
      = 2 * ∫ r in unitTriangle, quadraticNumerator c b a (timeSpace t k)
        * ((((t + (r.1 * q 0 - r.2 * p 0) : ℝ) : ℂ) ^ 2
            - shellShift (vertexDelta m M' p q r.1 r.2) ε
                (k + (r.1 • spaceOf q - r.2 • spaceOf p)))⁻¹) ^ 3 := by
  have hne : ∀ r : ℝ × ℝ, ((t + (r.1 * q 0 - r.2 * p 0) : ℝ) : ℂ) ^ 2
      - shellShift (vertexDelta m M' p q r.1 r.2) ε
          (k + (r.1 • spaceOf q - r.2 • spaceOf p)) ≠ 0 := by
    intro r h
    have := congrArg Complex.im h
    simp only [shellShift, sub_im, ← ofReal_pow, ofReal_im, mul_I_im, ofReal_re, zero_sub,
      zero_im] at this
    linarith
  have hc : Continuous fun r : ℝ × ℝ => ((((t + (r.1 * q 0 - r.2 * p 0) : ℝ) : ℂ) ^ 2
      - shellShift (vertexDelta m M' p q r.1 r.2) ε
          (k + (r.1 • spaceOf q - r.2 • spaceOf p)))⁻¹) ^ 3 := by
    refine Continuous.pow (Continuous.inv₀ ?_ hne) 3
    have := continuous_vertexDelta m M' p q
    unfold shellShift
    fun_prop
  have hi : IntegrableOn (fun r : ℝ × ℝ => ((((t + (r.1 * q 0 - r.2 * p 0) : ℝ) : ℂ) ^ 2
      - shellShift (vertexDelta m M' p q r.1 r.2) ε
          (k + (r.1 • spaceOf q - r.2 • spaceOf p)))⁻¹) ^ 3) unitTriangle :=
    hc.continuousOn.integrableOn_compact isCompact_unitTriangle
  have hD : ∀ (M : ℝ) (v : FourVector), 0 < (propagatorDenom M ε v).im := fun M v => by
    rw [propagatorDenom_im]
    exact hε
  rw [integral_const_mul, inv_mul_mul_eq_integral_triangle (hD _ _) (hD _ _) (hD _ _),
    setIntegral_unitTriangle hi, mul_left_comm]
  congr 2
  refine intervalIntegral.integral_congr fun z _ => ?_
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [combined_vertex_denom]

private theorem integrable_vertex_energy_mass (hε : 0 < ε) (M' : ℝ) (k : Momentum) :
    Integrable fun t : ℝ => quadraticNumerator c b a (timeSpace t k)
      * (propagatorDenom m ε (timeSpace t k) * propagatorDenom m ε (timeSpace t k + q)
        * propagatorDenom M' ε (timeSpace t k - p))⁻¹ :=
  ((integrable_vertex_combined c b a m p q hε k M').integral_prod_left.const_mul 2).congr
    (ae_of_all _ fun t => (vertex_integrand_eq c b a m p q hε M' k t).symm)

/-- The result of the integral over `k⁰` at the Feynman parameters `r`, as a function of the
shifted momentum `l`. -/
private noncomputable def vertexSummand (M Λ ε : ℝ) (r : ℝ × ℝ) (l : Momentum) : ℂ :=
  -(3 * π * I / 8) * (quadraticNumerator c b a (timeSpace (-(r.1 * q 0 - r.2 * p 0))
        (l - (r.1 • spaceOf q - r.2 • spaceOf p)))
      * (shellShift (vertexDelta m M p q r.1 r.2) ε l ^ (-(5 / 2) : ℂ)
        - shellShift (vertexDelta m Λ p q r.1 r.2) ε l ^ (-(5 / 2) : ℂ)))
    + π * I / 8 * a 0 0 * (shellShift (vertexDelta m M p q r.1 r.2) ε l ^ (-(3 / 2) : ℂ)
      - shellShift (vertexDelta m Λ p q r.1 r.2) ε l ^ (-(3 / 2) : ℂ))

private theorem vertex_energy (hε : 0 < ε) (M' : ℝ) (k : Momentum) :
    ∫ t : ℝ, quadraticNumerator c b a (timeSpace t k)
        * (propagatorDenom m ε (timeSpace t k) * propagatorDenom m ε (timeSpace t k + q)
          * propagatorDenom M' ε (timeSpace t k - p))⁻¹
      = 2 * ∫ r in unitTriangle,
        (-(3 * π * I / 8) * quadraticNumerator c b a (timeSpace (-(r.1 * q 0 - r.2 * p 0)) k)
            * shellShift (vertexDelta m M' p q r.1 r.2) ε
                (k + (r.1 • spaceOf q - r.2 • spaceOf p)) ^ (-(5 / 2) : ℂ)
          + π * I / 8 * a 0 0 * shellShift (vertexDelta m M' p q r.1 r.2) ε
                (k + (r.1 • spaceOf q - r.2 • spaceOf p)) ^ (-(3 / 2) : ℂ)) := by
  have hi := integrable_vertex_combined c b a m p q hε k M'
  rw [integral_congr_ae (ae_of_all _ fun t => vertex_integrand_eq c b a m p q hε M' k t),
    integral_const_mul, integral_integral_swap hi]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only
  set τ : ℝ := r.1 * q 0 - r.2 * p 0 with hτ
  set s : ℂ := shellShift (vertexDelta m M' p q r.1 r.2) ε
    (k + (r.1 • spaceOf q - r.2 • spaceOf p)) with hs
  have him : s.im < 0 := by
    rw [hs, shellShift, sub_im, ofReal_im, mul_I_im, ofReal_re, zero_sub]
    exact neg_neg_of_pos hε
  set c₁ : ℂ := (b 0 + ∑ i : Fin 3, (a 0 i.succ + a i.succ 0) * k i) - 2 * a 0 0 * τ with hc₁
  have hshift : ∫ t : ℝ, quadraticNumerator c b a (timeSpace t k)
        * (((((t + τ : ℝ)) : ℂ) ^ 2 - s)⁻¹) ^ 3
      = ∫ t : ℝ, (quadraticNumerator c b a (timeSpace (-τ) k) + c₁ * t + a 0 0 * t ^ 2)
        * ((((t : ℂ)) ^ 2 - s)⁻¹) ^ 3 := by
    rw [← integral_add_right_eq_self (fun t : ℝ =>
      (quadraticNumerator c b a (timeSpace (-τ) k) + c₁ * t + a 0 0 * t ^ 2)
        * ((((t : ℂ)) ^ 2 - s)⁻¹) ^ 3) τ]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [quadraticNumerator_timeSpace, hc₁]
    push_cast
    ring
  rw [hshift, integral_quadratic_mul_inv_sq_sub_pow_three him]

private theorem continuous_vertex_cpow (hε : 0 < ε) (M' : ℝ) (e : ℂ) :
    Continuous fun w : (ℝ × ℝ) × Momentum =>
      shellShift (vertexDelta m M' p q w.1.1 w.1.2) ε w.2 ^ e := by
  refine Continuous.cpow ?_ continuous_const fun w => ofReal_sub_mul_I_mem_slitPlane _ hε
  have h := (continuous_vertexDelta m M' p q).comp (continuous_fst (Y := Momentum))
  simp only [Function.comp_def] at h
  unfold shellShift
  fun_prop

/-- The summands are integrable over Feynman's parameters and space. -/
private theorem integrable_vertexSummand (M Λ : ℝ) (hε : 0 < ε) :
    Integrable (fun w : (ℝ × ℝ) × Momentum => vertexSummand c b a m p q M Λ ε w.1 w.2)
      ((volume.restrict unitTriangle).prod volume) := by
  have hΔ : ∀ M' : ℝ, ∃ B, ∀ r ∈ unitTriangle, ‖vertexDelta m M' p q r.1 r.2‖ ≤ B := fun M' =>
    isCompact_unitTriangle.exists_bound_of_continuousOn
      (continuous_vertexDelta m M' p q).continuousOn
  obtain ⟨B₁, hB₁⟩ := hΔ M
  obtain ⟨B₂, hB₂⟩ := hΔ Λ
  set B : ℝ := max B₁ B₂ with hB
  obtain ⟨C₅, hC₅, h₅⟩ := exists_norm_shifted_cpow_sub_le B (e := -(5 / 2)) hε (by norm_num)
  obtain ⟨C₃, hC₃, h₃⟩ := exists_norm_shifted_cpow_sub_le B (e := -(3 / 2)) hε (by norm_num)
  obtain ⟨A, hA, hN⟩ := exists_norm_quadraticNumerator_le c b a
  set v : ℝ × ℝ → FourVector := fun r => timeSpace (-(r.1 * q 0 - r.2 * p 0))
    (-(r.1 • spaceOf q - r.2 • spaceOf p)) with hv
  have hvc : Continuous v := by
    refine continuous_pi fun α => ?_
    fin_cases α <;> simp [hv, timeSpace] <;> fun_prop
  obtain ⟨V, hV⟩ := isCompact_unitTriangle.exists_bound_of_continuousOn hvc.continuousOn
  have hnum : ∀ r ∈ unitTriangle, ∀ l : Momentum,
      ‖quadraticNumerator c b a (timeSpace (-(r.1 * q 0 - r.2 * p 0))
        (l - (r.1 • spaceOf q - r.2 • spaceOf p)))‖
        ≤ A * (2 * (1 + |V|) ^ 2 + 2) * (1 + ‖l‖ ^ 2) := by
    intro r hr l
    set k₀ := timeSpace (-(r.1 * q 0 - r.2 * p 0)) (l - (r.1 • spaceOf q - r.2 • spaceOf p))
      with hk₀
    have hsplit : k₀ = v r + timeSpace 0 l := by
      funext α
      fin_cases α <;> simp [hk₀, hv, timeSpace, sub_eq_add_neg, add_comm]
    have hl : ‖timeSpace 0 l‖ ≤ ‖l‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun α => ?_
      fin_cases α
      exacts [by simp [timeSpace], PiLp.norm_apply_le l 0, PiLp.norm_apply_le l 1,
        PiLp.norm_apply_le l 2]
    have hk : ‖k₀‖ ≤ |V| + ‖l‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add ((hV r hr).trans (le_abs_self _)) hl)
    refine (hN k₀).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA
    have h1 : (1 + ‖k₀‖) ^ 2 ≤ (1 + |V| + ‖l‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 := add_sq_le (a := 1 + |V|) (b := ‖l‖)
    nlinarith [sq_nonneg (1 + |V|), sq_nonneg ‖l‖]
  set A₁ : ℝ := A * (2 * (1 + |V|) ^ 2 + 2) with hA₁
  have hA₁0 : 0 ≤ A₁ := mul_nonneg hA (by positivity)
  set D : ℝ := ‖-(3 * π * I / 8)‖ * (A₁ * (C₅ * (2 * B)))
    + ‖π * I / 8 * a 0 0‖ * (C₃ * (2 * B)) with hD
  have hbound : Integrable (fun w : (ℝ × ℝ) × Momentum =>
      1 * (D * (1 + ‖w.2‖ ^ 2) ^ (-(5 : ℝ) / 2)))
      ((volume.restrict unitTriangle).prod volume) :=
    (integrable_const 1).mul_prod
      ((integrable_rpow_neg_one_add_norm_sq (E := Momentum) (μ := volume) (r := 5)
        (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul _)
  have hmeas : Continuous fun w : (ℝ × ℝ) × Momentum =>
      vertexSummand c b a m p q M Λ ε w.1 w.2 := by
    have hn : Continuous fun w : (ℝ × ℝ) × Momentum =>
        quadraticNumerator c b a (timeSpace (-(w.1.1 * q 0 - w.1.2 * p 0))
          (w.2 - (w.1.1 • spaceOf q - w.1.2 • spaceOf p))) := by
      have e : (fun w : (ℝ × ℝ) × Momentum =>
          timeSpace (-(w.1.1 * q 0 - w.1.2 * p 0))
            (w.2 - (w.1.1 • spaceOf q - w.1.2 • spaceOf p)))
          = fun w => v w.1 + timeSpace 0 w.2 := by
        funext w α
        fin_cases α <;> simp [hv, timeSpace, sub_eq_add_neg, add_comm]
      have h0 : Continuous fun l : Momentum => timeSpace 0 l := by
        refine continuous_pi fun α => ?_
        fin_cases α <;> simp [timeSpace] <;> fun_prop
      have hk : Continuous fun w : (ℝ × ℝ) × Momentum => v w.1 + timeSpace 0 w.2 :=
        (hvc.comp continuous_fst).add (h0.comp continuous_snd)
      rw [← e] at hk
      have hq : Continuous (quadraticNumerator c b a) := by
        unfold quadraticNumerator
        fun_prop
      exact hq.comp hk
    unfold vertexSummand
    exact (continuous_const.mul (hn.mul ((continuous_vertex_cpow m p q hε M _).sub
      (continuous_vertex_cpow m p q hε Λ _)))).add (continuous_const.mul
        ((continuous_vertex_cpow m p q hε M _).sub (continuous_vertex_cpow m p q hε Λ _)))
  refine hbound.mono' hmeas.aestronglyMeasurable ?_
  have hae : ∀ᵐ w : (ℝ × ℝ) × Momentum ∂(volume.restrict unitTriangle).prod volume,
      w.1 ∈ unitTriangle :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_unitTriangle)
  filter_upwards [hae] with w hw
  obtain ⟨r, l⟩ := w
  dsimp only at hw ⊢
  have h1 : (0 : ℝ) < 1 + ‖l‖ ^ 2 := by positivity
  have ha : |vertexDelta m M p q r.1 r.2| ≤ B := (hB₁ r hw).trans (le_max_left _ _)
  have hb : |vertexDelta m Λ p q r.1 r.2| ≤ B := (hB₂ r hw).trans (le_max_right _ _)
  have hab : |vertexDelta m M p q r.1 r.2 - vertexDelta m Λ p q r.1 r.2| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans ha
  have c5 : ((-(5 / 2) : ℝ) : ℂ) = -(5 / 2) := by push_cast; ring
  have c3 : ((-(3 / 2) : ℝ) : ℂ) = -(3 / 2) := by push_cast; ring
  have d5 := h₅ _ _ ha hb ‖l‖
  have d3 := h₃ _ _ ha hb ‖l‖
  rw [c5] at d5
  rw [c3] at d3
  have d5' := d5.trans (mul_le_mul_of_nonneg_left hab (mul_nonneg hC₅ (Real.rpow_nonneg h1.le _)))
  have d3' := d3.trans (mul_le_mul_of_nonneg_left hab (mul_nonneg hC₃ (Real.rpow_nonneg h1.le _)))
  have hp : (1 + ‖l‖ ^ 2) * (1 + ‖l‖ ^ 2) ^ (-(5 / 2) - 1 : ℝ)
      = (1 + ‖l‖ ^ 2) ^ (-(5 : ℝ) / 2) := by
    nth_rewrite 1 [← Real.rpow_one (1 + ‖l‖ ^ 2)]
    rw [← Real.rpow_add h1]
    norm_num
  have hp' : (1 + ‖l‖ ^ 2) ^ (-(3 / 2) - 1 : ℝ) = (1 + ‖l‖ ^ 2) ^ (-(5 : ℝ) / 2) := by
    norm_num
  rw [one_mul, vertexSummand, hD, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, mul_assoc ‖-(3 * π * I / 8)‖, norm_mul (quadraticNumerator _ _ _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (mul_le_mul (hnum r hw l) d5' (norm_nonneg _) (mul_nonneg hA₁0 h1.le)).trans_eq ?_
    rw [← hp]
    ring
  · rw [norm_mul, mul_assoc ‖π * I / 8 * a 0 0‖]
    refine mul_le_mul_of_nonneg_left (d3'.trans_eq ?_) (norm_nonneg _)
    rw [hp']
    ring

private theorem vertex_difference_energy (M Λ : ℝ) (hε : 0 < ε) (k : Momentum) :
    ∫ t : ℝ, quadraticNumerator c b a (timeSpace t k)
        * vertexDenominators m M Λ ε p q (timeSpace t k)
      = 2 * ∫ r in unitTriangle, vertexSummand c b a m p q M Λ ε r
          (k + (r.1 • spaceOf q - r.2 • spaceOf p)) := by
  have hint : ∀ M' : ℝ, IntegrableOn (fun r : ℝ × ℝ =>
      -(3 * π * I / 8) * quadraticNumerator c b a (timeSpace (-(r.1 * q 0 - r.2 * p 0)) k)
          * shellShift (vertexDelta m M' p q r.1 r.2) ε
              (k + (r.1 • spaceOf q - r.2 • spaceOf p)) ^ (-(5 / 2) : ℂ)
        + π * I / 8 * a 0 0 * shellShift (vertexDelta m M' p q r.1 r.2) ε
              (k + (r.1 • spaceOf q - r.2 • spaceOf p)) ^ (-(3 / 2) : ℂ)) unitTriangle := by
    intro M'
    refine ContinuousOn.integrableOn_compact isCompact_unitTriangle (Continuous.continuousOn ?_)
    have hs : ∀ e : ℂ, Continuous fun r : ℝ × ℝ => shellShift (vertexDelta m M' p q r.1 r.2) ε
        (k + (r.1 • spaceOf q - r.2 • spaceOf p)) ^ e := fun e => by
      refine Continuous.cpow ?_ continuous_const fun r => ofReal_sub_mul_I_mem_slitPlane _ hε
      have h := continuous_vertexDelta m M' p q
      unfold shellShift
      fun_prop
    have hn : Continuous fun r : ℝ × ℝ =>
        quadraticNumerator c b a (timeSpace (-(r.1 * q 0 - r.2 * p 0)) k) := by
      simp only [quadraticNumerator_timeSpace]
      fun_prop
    exact ((continuous_const.mul hn).mul (hs _)).add (continuous_const.mul (hs _))
  simp only [vertexDenominators, mul_sub]
  rw [integral_sub (integrable_vertex_energy_mass c b a m p q hε M k)
      (integrable_vertex_energy_mass c b a m p q hε Λ k), vertex_energy c b a m p q hε M k,
    vertex_energy c b a m p q hε Λ k, ← mul_sub, ← integral_sub (hint M) (hint Λ)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only [vertexSummand, add_sub_cancel_right]
  ring

private theorem integrable_vertexShifted (M Λ : ℝ) (hε : 0 < ε) :
    Integrable (fun w : (ℝ × ℝ) × Momentum => vertexSummand c b a m p q M Λ ε w.1
        (w.2 + (w.1.1 • spaceOf q - w.1.2 • spaceOf p)))
      ((volume.restrict unitTriangle).prod volume) := by
  have hmp : MeasurePreserving (fun w : (ℝ × ℝ) × Momentum =>
        (w.1, w.2 + (w.1.1 • spaceOf q - w.1.2 • spaceOf p)))
      ((volume.restrict unitTriangle).prod volume)
      ((volume.restrict unitTriangle).prod volume) :=
    (MeasurePreserving.id _).skew_product
      (g := fun (r : ℝ × ℝ) (l : Momentum) => l + (r.1 • spaceOf q - r.2 • spaceOf p))
      (by fun_prop) (ae_of_all _ fun r => (measurePreserving_add_right volume _).map_eq)
  exact hmp.integrable_comp_of_integrable (integrable_vertexSummand c b a m p q M Λ hε)

private theorem integrable_vertex_space (M Λ : ℝ) (hε : 0 < ε) :
    Integrable fun k : Momentum => ∫ t : ℝ, quadraticNumerator c b a (timeSpace t k)
      * vertexDenominators m M Λ ε p q (timeSpace t k) := by
  refine ((integrable_vertexShifted c b a m p q M Λ hε).integral_prod_right.const_mul 2).congr
    (ae_of_all _ fun k => ?_)
  exact (vertex_difference_energy c b a m p q M Λ hε k).symm

private theorem integrable_vertex_time (M Λ : ℝ) (hε : 0 < ε) (k : Momentum) :
    Integrable fun t : ℝ => quadraticNumerator c b a (timeSpace t k)
      * vertexDenominators m M Λ ε p q (timeSpace t k) := by
  simp only [vertexDenominators, mul_sub]
  exact (integrable_vertex_energy_mass c b a m p q hε M k).sub
    (integrable_vertex_energy_mass c b a m p q hε Λ k)

end quadratic

/-- **The integral with a constant numerator**, `-iπ² ∫ (1/(Δ_M - iε) - 1/(Δ_Λ - iε))`. -/
private theorem vertex_constant_integral (m M Λ : ℝ) {ε : ℝ} (hε : 0 < ε) (p q : FourVector) :
    ∫ k : Momentum, ∫ t : ℝ, vertexDenominators m M Λ ε p q (timeSpace t k)
      = -(I * π ^ 2) * ∫ r in unitTriangle,
        (((vertexDelta m M p q r.1 r.2 : ℂ) - ε * I)⁻¹
          - ((vertexDelta m Λ p q r.1 r.2 : ℂ) - ε * I)⁻¹) := by
  have h1 : ∀ k : FourVector, quadraticNumerator 1 0 0 k = 1 := fun k => by
    simp [quadraticNumerator]
  have hE := fun k => vertex_difference_energy 1 0 0 m p q M Λ hε k
  have hS := integrable_vertexShifted 1 0 0 m p q M Λ hε
  simp only [h1, one_mul] at hE
  rw [integral_congr_ae (ae_of_all _ hE), integral_const_mul,
    ← integral_integral_swap (μ := volume.restrict unitTriangle) (ν := volume) hS,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only
  rw [integral_add_right_eq_self (vertexSummand 1 0 0 m p q M Λ ε r)]
  have hi : ∀ M' : ℝ, Integrable fun l : Momentum =>
      shellShift (vertexDelta m M' p q r.1 r.2) ε l ^ (-(5 / 2) : ℂ) := by
    intro M'
    obtain ⟨C, _, h⟩ := exists_norm_shifted_cpow_le |vertexDelta m M' p q r.1 r.2|
      (e := -(5 / 2)) hε (by norm_num)
    have h52 : ((-(5 / 2) : ℝ) : ℂ) = -(5 / 2) := by push_cast; ring
    refine ((integrable_rpow_neg_one_add_norm_sq (E := Momentum) (μ := volume) (r := 5)
      (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul C).mono' ?_
      (ae_of_all _ fun l => ?_)
    · refine (Continuous.cpow ?_ continuous_const
        fun l => ofReal_sub_mul_I_mem_slitPlane _ hε).aestronglyMeasurable
      fun_prop
    · have := h _ le_rfl ‖l‖
      rw [h52] at this
      rwa [neg_div]
  have hf : ∀ l : Momentum, vertexSummand 1 0 0 m p q M Λ ε r l
      = -(3 * π * I / 8) * (shellShift (vertexDelta m M p q r.1 r.2) ε l ^ (-(5 / 2) : ℂ)
        - shellShift (vertexDelta m Λ p q r.1 r.2) ε l ^ (-(5 / 2) : ℂ)) := fun l => by
    simp [vertexSummand, h1]
  have hv : ∀ M' : ℝ, ∫ l : Momentum,
      shellShift (vertexDelta m M' p q r.1 r.2) ε l ^ (-(5 / 2) : ℂ)
      = 4 * π / 3 * ((vertexDelta m M' p q r.1 r.2 : ℂ) - ε * I)⁻¹ := fun M' =>
    integral_cpow_neg_five_halves_sub_mul_I _ hε
  rw [integral_congr_ae (ae_of_all _ hf), integral_const_mul, integral_sub (hi M) (hi Λ),
    hv, hv]
  ring

/-- `Δ` vanishes only on a set of measure zero. -/
private theorem ae_vertexDelta_ne_zero {m : ℝ} (hm : m ≠ 0) (M : ℝ) (p q : FourVector) :
    ∀ᵐ r : ℝ × ℝ, vertexDelta m M p q r.1 r.2 ≠ 0 := by
  have hmeas : MeasurableSet {r : ℝ × ℝ | vertexDelta m M p q r.1 r.2 ≠ 0} :=
    (measurableSet_eq_fun (continuous_vertexDelta m M p q).measurable measurable_const).compl
  have hswap : ∀ᵐ w : ℝ × ℝ, vertexDelta m M p q w.2 w.1 ≠ 0 := by
    have hmeas' : MeasurableSet {w : ℝ × ℝ | vertexDelta m M p q w.2 w.1 ≠ 0} :=
      measurable_swap hmeas
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hmeas']
    set A : Polynomial ℝ := Polynomial.C (minkowski p p) * Polynomial.X ^ 2
      + Polynomial.C (M ^ 2 - m ^ 2 - minkowski p p) * Polynomial.X + Polynomial.C (m ^ 2) with hA
    have hA0 : A ≠ 0 := fun h => by
      have := congrArg (Polynomial.eval 0) h
      simp [hA, hm] at this
    have hfin := Polynomial.finite_setOfPred_isRoot hA0
    filter_upwards [(hfin.countable.ae_notMem volume)] with z hz
    set B : Polynomial ℝ := Polynomial.C (minkowski q q) * Polynomial.X ^ 2
      + Polynomial.C (-minkowski q q - 2 * z * minkowski p q) * Polynomial.X
      + Polynomial.C (A.eval z) with hB
    have hB0 : B ≠ 0 := fun h => by
      have := congrArg (Polynomial.eval 0) h
      simp [hB] at this
      exact hz this
    filter_upwards [(Polynomial.finite_setOfPred_isRoot hB0).countable.ae_notMem volume] with y hy h
    apply hy
    simp only [Polynomial.IsRoot.def, hB, hA, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [vertexDelta_eq] at h
    linear_combination h
  rw [Measure.volume_eq_prod] at hswap ⊢
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hswap

/-- `ε` times the integral with a constant numerator vanishes in the limit. -/
private theorem tendsto_mul_vertex_constant_integral {m : ℝ} (hm : m ≠ 0) (M Λ : ℝ)
    (p q : FourVector) :
    Tendsto (fun ε : ℝ => (ε : ℂ)
      * ∫ k : Momentum, ∫ t : ℝ, vertexDenominators m M Λ ε p q (timeSpace t k))
      (𝓝[>] 0) (𝓝 0) := by
  have one : ∀ M' : ℝ, Tendsto (fun ε : ℝ => ∫ r in unitTriangle,
      (ε : ℂ) * ((vertexDelta m M' p q r.1 r.2 : ℂ) - ε * I)⁻¹) (𝓝[>] 0)
      (𝓝 (∫ _ in unitTriangle, (0 : ℂ))) := by
    intro M'
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (integrable_const 1) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine (Continuous.mul continuous_const (Continuous.inv₀
        ((continuous_ofReal.comp (continuous_vertexDelta m M' p q)).sub continuous_const)
        fun r => slitPlane_ne_zero (ofReal_sub_mul_I_mem_slitPlane _ hε))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine ae_of_all _ fun r => ?_
      have h1 : ε ≤ ‖(vertexDelta m M' p q r.1 r.2 : ℂ) - ε * I‖ := by
        have := abs_im_le_norm ((vertexDelta m M' p q r.1 r.2 : ℂ) - ε * I)
        simpa [abs_of_pos (show 0 < ε from hε)] using this
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (le_of_lt hε), ← div_eq_mul_inv]
      exact div_le_one_of_le₀ h1 (norm_nonneg _)
    · filter_upwards [ae_restrict_of_ae (ae_vertexDelta_ne_zero hm M' p q)] with r hr
      have h0 : Tendsto (fun ε : ℝ => (vertexDelta m M' p q r.1 r.2 : ℂ) - ε * I) (𝓝[>] 0)
          (𝓝 (vertexDelta m M' p q r.1 r.2 : ℂ)) := by
        have : Continuous fun ε : ℝ => (vertexDelta m M' p q r.1 r.2 : ℂ) - ε * I := by
          fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have h1 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h1.mul (h0.inv₀ (ofReal_ne_zero.2 hr))
  have h := ((one M).sub (one Λ)).const_mul (-(I * π ^ 2))
  simp only [integral_zero, sub_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hi : ∀ M' : ℝ, IntegrableOn (fun r : ℝ × ℝ =>
      ((vertexDelta m M' p q r.1 r.2 : ℂ) - ε * I)⁻¹) unitTriangle := fun M' =>
    ContinuousOn.integrableOn_compact isCompact_unitTriangle (Continuous.inv₀
      ((continuous_ofReal.comp (continuous_vertexDelta m M' p q)).sub continuous_const)
      fun r => slitPlane_ne_zero (ofReal_sub_mul_I_mem_slitPlane _ hε)).continuousOn
  rw [vertex_constant_integral m M Λ hε, integral_const_mul, integral_const_mul,
    integral_sub (hi M) (hi Λ)]
  ring

/-! ### The vertex -/

/-- Each entry of the numerator of the vertex is a polynomial of degree two in `k`. -/
private theorem exists_vertexMatrix_eq_quadratic (γ : Fin 4 → Matrix n n ℂ) (m : ℝ)
    (q : FourVector) (μ : Fin 4) (i j : n) :
    ∃ (c : ℂ) (b : Fin 4 → ℂ) (a : Fin 4 → Fin 4 → ℂ), ∀ k,
      vertexMatrix γ m q k μ i j = quadraticNumerator c b a k := by
  set A : Fin 4 → Matrix n n ℂ := fun α => (metricSign α : ℂ) • γ α with hA
  set B : Matrix n n ℂ := slash γ q + (m : ℂ) • 1 with hB
  set C : Matrix n n ℂ := (m : ℂ) • 1 with hC
  have hs : ∀ k, slash γ k = ∑ α, (k α : ℂ) • A α := fun k => by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hA, smul_smul, ofReal_mul, mul_comm]
  have hadd : ∀ k, slash γ (k + q) = slash γ k + slash γ q := fun k => by
    simp only [slash, Pi.add_apply, mul_add, ofReal_add, add_smul, Finset.sum_add_distrib]
  refine ⟨gammaContract γ (B * γ μ * C) i j,
    fun α => gammaContract γ (A α * γ μ * C) i j + gammaContract γ (B * γ μ * A α) i j,
    fun α β => gammaContract γ (A α * γ μ * A β) i j, fun k => ?_⟩
  have e : (slash γ (k + q) + (m : ℂ) • 1) * γ μ * (slash γ k + (m : ℂ) • 1)
      = (∑ α, (k α : ℂ) • A α + B) * γ μ * (∑ β, (k β : ℂ) • A β + C) := by
    rw [hadd, hs, hB, hC, add_assoc]
  rw [vertexMatrix, e, quadraticNumerator]
  simp only [Fin.sum_univ_four, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    gammaContract_add, gammaContract_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **The integral over the energy converges absolutely**, for all momenta. -/
theorem integrable_vertexOperator_energy (γ : Fin 4 → Matrix n n ℂ) (m M Λ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (p q : FourVector) (μ : Fin 4) (k : Momentum) (i j : n) :
    Integrable fun t : ℝ => vertexDenominators m M Λ ε p q (timeSpace t k)
      * vertexMatrix γ m q (timeSpace t k) μ i j := by
  obtain ⟨c, b, a, h⟩ := exists_vertexMatrix_eq_quadratic γ m q μ i j
  simp only [h, mul_comm (vertexDenominators _ _ _ _ _ _ _)]
  exact integrable_vertex_time c b a m p q M Λ hε k

/-- **The integral over space converges absolutely**, for all momenta. -/
theorem integrable_vertexOperator_space (γ : Fin 4 → Matrix n n ℂ) (m M Λ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (p q : FourVector) (μ : Fin 4) (i j : n) :
    Integrable fun k : Momentum => ∫ t : ℝ, vertexDenominators m M Λ ε p q (timeSpace t k)
      * vertexMatrix γ m q (timeSpace t k) μ i j := by
  obtain ⟨c, b, a, h⟩ := exists_vertexMatrix_eq_quadratic γ m q μ i j
  simp only [h, mul_comm (vertexDenominators _ _ _ _ _ _ _)]
  exact integrable_vertex_space c b a m p q M Λ hε

/-- A finite combination of the entries of the vertex is the integral of the combination. -/
private theorem sum_vertexOperator {ι : Type*} [Fintype ι] (w : ι → ℂ) (μ : ι → Fin 4)
    (i j : ι → n) (e m M Λ : ℝ) {ε : ℝ} (hε : 0 < ε) (p q : FourVector) :
    ∑ x, w x * vertexOperator γ e m M Λ ε p q (μ x) (i x) (j x)
      = -(I * (e : ℂ) ^ 2 / (2 * π) ^ 4)
        * ∫ k : Momentum, ∫ t : ℝ, ∑ x, w x
          * (vertexDenominators m M Λ ε p q (timeSpace t k)
            * vertexMatrix γ m q (timeSpace t k) (μ x) (i x) (j x)) := by
  have h1 : ∀ k : Momentum, ∫ t : ℝ, ∑ x, w x
        * (vertexDenominators m M Λ ε p q (timeSpace t k)
          * vertexMatrix γ m q (timeSpace t k) (μ x) (i x) (j x))
      = ∑ x, w x * ∫ t : ℝ, vertexDenominators m M Λ ε p q (timeSpace t k)
        * vertexMatrix γ m q (timeSpace t k) (μ x) (i x) (j x) := fun k => by
    rw [integral_finsetSum _ fun x _ =>
      (integrable_vertexOperator_energy γ m M Λ hε p q (μ x) k (i x) (j x)).const_mul (w x)]
    simp only [integral_const_mul]
  rw [integral_congr_ae (ae_of_all _ h1), integral_finsetSum _ fun x _ =>
    (integrable_vertexOperator_space γ m M Λ hε p q (μ x) (i x) (j x)).const_mul (w x),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [vertexOperator, Matrix.of_apply, integral_const_mul]
  ring

/-- **Between two spinors on the mass shell the matrix `V^μ` is the vertex** of
`RadiativeCorrections/Vertex.lean`. -/
theorem diracBar_vertexOperator (e m M Λ : ℝ) {ε : ℝ} (hε : 0 < ε) (p p' : Momentum)
    (u' u : n → ℂ) (μ : Fin 4) :
    diracBar γ u' (vertexOperator γ e m M Λ ε (fourMomentum m p)
        (fourMomentum m p' - fourMomentum m p) μ) u
      = vertexCorrection γ e m M Λ ε p p' u' u μ := by
  set w : n × n → ℂ := fun x => (∑ l, star (u' l) * γ 0 l x.1) * u x.2 with hw
  have hb : ∀ X : Matrix n n ℂ, diracBar γ u' X u = ∑ x : n × n, w x * X x.1 x.2 := by
    intro X
    rw [diracBar, ← mulVec_mulVec, dotProduct_mulVec, Fintype.sum_prod_type]
    simp only [dotProduct, mulVec, vecMul, hw, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hb, sum_vertexOperator w (fun _ => μ) Prod.fst Prod.snd e m M Λ hε, vertexCorrection,
    loopIntegral]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun k => integral_congr_ae (ae_of_all _ fun t => ?_))
  simp only [RadiativeCorrections.loopIntegrand, oneLoopAmplitude, hb, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [vertexDenominators]
  ring

/-! ### Takahashi's identity -/

/-- The contraction of the integrand of the vertex with `q`: the two integrands of the
self-energy, and a term of order `ε`. -/
private theorem contracted_vertex_integrand (h : IsClifford γ) (m M Λ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (p q k : FourVector) (i j : n) :
    ∑ μ, ((metricSign μ * q μ : ℝ) : ℂ)
        * (vertexDenominators m M Λ ε p q k * vertexMatrix γ m q k μ i j)
      = selfEnergyIntegrand γ m M Λ ε p k i j
        - selfEnergyIntegrand γ m M Λ ε (p + q) (k + q) i j
        + -2 * I * slash γ q i j * ((ε : ℂ) * vertexDenominators m M Λ ε p q k) := by
  have hsum : ∑ μ, ((metricSign μ * q μ : ℝ) : ℂ) • vertexMatrix γ m q k μ
      = gammaContract γ ((slash γ (k + q) + (m : ℂ) • 1) * slash γ q
        * (slash γ k + (m : ℂ) • 1)) := by
    have e : (slash γ (k + q) + (m : ℂ) • 1) * slash γ q * (slash γ k + (m : ℂ) • 1)
        = ∑ μ, ((metricSign μ * q μ : ℝ) : ℂ)
          • ((slash γ (k + q) + (m : ℂ) • 1) * γ μ * (slash γ k + (m : ℂ) • 1)) := by
      rw [show slash γ q = ∑ μ, ((metricSign μ * q μ : ℝ) : ℂ) • γ μ from rfl, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [e]
    simp only [vertexMatrix, Fin.sum_univ_four, gammaContract_add, gammaContract_smul]
  have hlin : ∑ μ, ((metricSign μ * q μ : ℝ) : ℂ) * vertexMatrix γ m q k μ i j
      = ((minkowski (k + q) (k + q) - m ^ 2 : ℝ) : ℂ)
          * gammaContract γ (slash γ k + (m : ℂ) • 1) i j
        - ((minkowski k k - m ^ 2 : ℝ) : ℂ)
          * gammaContract γ (slash γ (k + q) + (m : ℂ) • 1) i j := by
    have := congrFun (congrFun hsum i) j
    rw [Matrix.sum_apply, slash_mul_slash_mul_slash h, sub_eq_add_neg, ← neg_smul,
      gammaContract_add, gammaContract_smul, gammaContract_smul, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply] at this
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    rw [this]
    ring
  have hdiff : gammaContract γ (slash γ (k + q) + (m : ℂ) • 1) i j
      - gammaContract γ (slash γ k + (m : ℂ) • 1) i j = -2 * slash γ q i j := by
    have hadd : slash γ (k + q) = slash γ k + slash γ q := by
      simp only [slash, Pi.add_apply, mul_add, ofReal_add, add_smul, Finset.sum_add_distrib]
    rw [hadd, add_right_comm, gammaContract_add _ (slash γ q), gammaContract_slash h q,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel_left]
  have h0 : ∀ (M : ℝ) (v : FourVector), propagatorDenom M ε v ≠ 0 := fun M v h => by
    have := congrArg Complex.im h
    rw [propagatorDenom_im, zero_im] at this
    exact hε.ne' this
  have e3 : ∀ M' : ℝ, k + q - (p + q) = k - p := fun _ => by abel
  have e1 : ((minkowski k k - m ^ 2 : ℝ) : ℂ) = propagatorDenom m ε k - ε * I := by
    rw [propagatorDenom, add_sub_cancel_right]
  have e2 : ((minkowski (k + q) (k + q) - m ^ 2 : ℝ) : ℂ)
      = propagatorDenom m ε (k + q) - ε * I := by
    rw [propagatorDenom, add_sub_cancel_right]
  have hs : ∑ μ, ((metricSign μ * q μ : ℝ) : ℂ)
        * (vertexDenominators m M Λ ε p q k * vertexMatrix γ m q k μ i j)
      = vertexDenominators m M Λ ε p q k
        * ∑ μ, ((metricSign μ * q μ : ℝ) : ℂ) * vertexMatrix γ m q k μ i j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => mul_left_comm _ _ _
  rw [hs, hlin, e1, e2, selfEnergyIntegrand, selfEnergyIntegrand, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul, selfEnergyDenominators, selfEnergyDenominators,
    e3 0, vertexDenominators]
  have a1 := h0 m k
  have a2 := h0 m (k + q)
  have a3 := h0 M (k - p)
  have a4 := h0 Λ (k - p)
  set N := gammaContract γ (slash γ k + (m : ℂ) • 1) i j
  set N' := gammaContract γ (slash γ (k + q) + (m : ℂ) • 1) i j
  have hN' : N' = N + -2 * slash γ q i j := by linear_combination hdiff
  rw [hN']
  field_simp
  ring

/-- The integral of the integrand of the self-energy does not change if the momentum of the loop
is shifted. -/
private theorem integral_shift (f : FourVector → ℂ) (q : FourVector) :
    ∫ k : Momentum, ∫ t : ℝ, f (timeSpace t k + q) = ∫ k : Momentum, ∫ t : ℝ, f (timeSpace t k) := by
  have e : ∀ (t : ℝ) (k : Momentum),
      timeSpace t k + q = timeSpace (t + q 0) (k + spaceOf q) := fun t k => by
    funext α
    fin_cases α <;> simp [timeSpace, spaceOf]
  have h : ∀ k : Momentum, ∫ t : ℝ, f (timeSpace t k + q)
      = ∫ t : ℝ, f (timeSpace t (k + spaceOf q)) := fun k => by
    simp only [e]
    exact integral_add_right_eq_self (fun t => f (timeSpace t (k + spaceOf q))) (q 0)
  simp only [h]
  exact integral_add_right_eq_self (fun k => ∫ t : ℝ, f (timeSpace t k)) (spaceOf q)

/-- The contracted vertex at finite `ε`. -/
private theorem contracted_vertexOperator (h : IsClifford γ) (e m M Λ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (p q : FourVector) (i j : n) :
    ∑ μ, ((metricSign μ * q μ : ℝ) : ℂ) * vertexOperator γ e m M Λ ε p q μ i j
      = selfEnergy γ e m M Λ ε p i j - selfEnergy γ e m M Λ ε (p + q) i j
        + -(I * (e : ℂ) ^ 2 / (2 * π) ^ 4) * (-2 * I * slash γ q i j
          * ((ε : ℂ) * ∫ k : Momentum, ∫ t : ℝ,
            vertexDenominators m M Λ ε p q (timeSpace t k))) := by
  set f : FourVector → ℂ := fun k => selfEnergyIntegrand γ m M Λ ε p k i j with hf
  set g : FourVector → ℂ := fun k => selfEnergyIntegrand γ m M Λ ε (p + q) k i j with hg
  set d : FourVector → ℂ := fun k => vertexDenominators m M Λ ε p q k with hd
  have hft : ∀ k : Momentum, Integrable fun t => f (timeSpace t k) := fun k =>
    integrable_selfEnergy_energy h m M Λ hε p k i j
  have hfs : Integrable fun k : Momentum => ∫ t : ℝ, f (timeSpace t k) :=
    integrable_selfEnergy_space h m M Λ hε p i j
  have eq : ∀ (t : ℝ) (k : Momentum),
      timeSpace t k + q = timeSpace (t + q 0) (k + spaceOf q) := fun t k => by
    funext α
    fin_cases α <;> simp [timeSpace, spaceOf]
  have hgt : ∀ k : Momentum, Integrable fun t => g (timeSpace t k + q) := fun k => by
    simp only [eq]
    exact (integrable_selfEnergy_energy h m M Λ hε (p + q) (k + spaceOf q) i j).comp_add_right
      (q 0)
  have hgs : Integrable fun k : Momentum => ∫ t : ℝ, g (timeSpace t k + q) := by
    have e1 : ∀ k : Momentum, ∫ t : ℝ, g (timeSpace t k + q)
        = ∫ t : ℝ, g (timeSpace t (k + spaceOf q)) := fun k => by
      simp only [eq]
      exact integral_add_right_eq_self (fun t => g (timeSpace t (k + spaceOf q))) (q 0)
    simp only [e1]
    exact (integrable_selfEnergy_space h m M Λ hε (p + q) i j).comp_add_right (spaceOf q)
  have hone : ∀ k : FourVector, quadraticNumerator 1 0 0 k = 1 := fun k => by
    simp [quadraticNumerator]
  have hdt : ∀ k : Momentum, Integrable fun t => d (timeSpace t k) := fun k => by
    have := integrable_vertex_time 1 0 0 m p q M Λ hε k
    simpa only [hone, one_mul] using this
  have hds : Integrable fun k : Momentum => ∫ t : ℝ, d (timeSpace t k) := by
    have := integrable_vertex_space 1 0 0 m p q M Λ hε
    simpa only [hone, one_mul] using this
  set c : ℂ := -2 * I * slash γ q i j * (ε : ℂ) with hc
  have pt : ∀ (k : Momentum) (t : ℝ), ∑ μ, ((metricSign μ * q μ : ℝ) : ℂ)
        * (d (timeSpace t k) * vertexMatrix γ m q (timeSpace t k) μ i j)
      = f (timeSpace t k) - g (timeSpace t k + q) + c * d (timeSpace t k) := fun k t => by
    have := contracted_vertex_integrand h m M Λ hε p q (timeSpace t k) i j
    rw [this, hc]
    ring
  have inner : ∀ k : Momentum, ∫ t : ℝ, ∑ μ, ((metricSign μ * q μ : ℝ) : ℂ)
        * (d (timeSpace t k) * vertexMatrix γ m q (timeSpace t k) μ i j)
      = (∫ t : ℝ, f (timeSpace t k)) - (∫ t : ℝ, g (timeSpace t k + q))
        + c * ∫ t : ℝ, d (timeSpace t k) := fun k => by
    have h1 : Integrable fun t => f (timeSpace t k) - g (timeSpace t k + q) :=
      (hft k).sub (hgt k)
    have h2 : Integrable fun t => c * d (timeSpace t k) := (hdt k).const_mul c
    rw [integral_congr_ae (ae_of_all _ (pt k)), integral_add h1 h2,
      integral_sub (hft k) (hgt k), integral_const_mul]
  have h1 : Integrable fun k : Momentum =>
      (∫ t : ℝ, f (timeSpace t k)) - ∫ t : ℝ, g (timeSpace t k + q) := hfs.sub hgs
  have h2 : Integrable fun k : Momentum => c * ∫ t : ℝ, d (timeSpace t k) := hds.const_mul c
  have hmain := sum_vertexOperator (γ := γ) (fun μ => ((metricSign μ * q μ : ℝ) : ℂ))
    (fun μ => μ) (fun _ => i) (fun _ => j) e m M Λ hε p q
  rw [hmain, integral_congr_ae (ae_of_all _ inner), integral_add h1 h2, integral_sub hfs hgs,
    integral_const_mul, integral_shift g q]
  simp only [selfEnergy, Matrix.of_apply, hc, hf, hg, hd]
  ring

/-- **Takahashi's identity for one loop**, for all four-momenta `p` and `q`: the contraction of
the vertex with `q` differs from `Σ(p) - Σ(p + q)` by a term that vanishes for `ε → 0+`. -/
theorem tendsto_takahashi (h : IsClifford γ) (e : ℝ) {m : ℝ} (hm : m ≠ 0) (M Λ : ℝ)
    (p q : FourVector) (i j : n) :
    Tendsto (fun ε => (∑ μ, ((metricSign μ * q μ : ℝ) : ℂ)
        * vertexOperator γ e m M Λ ε p q μ i j)
      - (selfEnergy γ e m M Λ ε p i j - selfEnergy γ e m M Λ ε (p + q) i j))
      (𝓝[>] 0) (𝓝 0) := by
  have lim := ((tendsto_mul_vertex_constant_integral hm M Λ p q).const_mul
    (-2 * I * slash γ q i j)).const_mul (-(I * (e : ℂ) ^ 2 / (2 * π) ^ 4))
  rw [mul_zero, mul_zero] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [contracted_vertexOperator h e m M Λ hε, add_sub_cancel_left]

/-- **The inverse propagator** `S⁻¹(p) = p̸ - m - Σ(p)`, in the limit `ε → 0+`. -/
noncomputable def inversePropagator (γ : Fin 4 → Matrix n n ℂ) (α m M Λ : ℝ) (p : FourVector) :
    Matrix n n ℂ :=
  slash γ p - (m : ℂ) • 1 - selfEnergyLimit γ α m M Λ p

/-- **`q_μ Γ^μ = S⁻¹(p + q) - S⁻¹(p)`** with `Γ^μ = γ^μ + V^μ`, for `ε → 0+`, if `p` and
`p + q` are below the threshold or on the mass shell. -/
theorem tendsto_takahashi_of_below (h : IsClifford γ) (e : ℝ) {m M Λ : ℝ} (hm : 0 < m)
    (hM : 0 ≤ M) (hΛ : M ≤ Λ) {p q : FourVector}
    (hp : minkowski p p < (m + M) ^ 2 ∨ minkowski p p = m ^ 2)
    (hpq : minkowski (p + q) (p + q) < (m + M) ^ 2 ∨ minkowski (p + q) (p + q) = m ^ 2)
    (i j : n) :
    Tendsto (fun ε => ∑ μ, ((metricSign μ * q μ : ℝ) : ℂ)
        * (γ μ i j + vertexOperator γ e m M Λ ε p q μ i j)) (𝓝[>] 0)
      (𝓝 (inversePropagator γ (e ^ 2 / (4 * π)) m M Λ (p + q) i j
        - inversePropagator γ (e ^ 2 / (4 * π)) m M Λ p i j)) := by
  have h1 := (tendsto_takahashi h e hm.ne' M Λ p q i j).add
    ((tendsto_selfEnergy_apply h e hm hM hΛ hp i j).sub
      (tendsto_selfEnergy_apply h e hm hM hΛ hpq i j))
  have h2 := h1.const_add (slash γ q i j)
  have hs : slash γ q i j = ∑ μ, ((metricSign μ * q μ : ℝ) : ℂ) * γ μ i j := by
    simp [slash, Matrix.sum_apply, Matrix.smul_apply]
  have hadd : slash γ (p + q) = slash γ p + slash γ q := by
    simp only [slash, Pi.add_apply, mul_add, ofReal_add, add_smul, Finset.sum_add_distrib]
  have value : slash γ q i j + (0 + (selfEnergyLimit γ (e ^ 2 / (4 * π)) m M Λ p i j
        - selfEnergyLimit γ (e ^ 2 / (4 * π)) m M Λ (p + q) i j))
      = inversePropagator γ (e ^ 2 / (4 * π)) m M Λ (p + q) i j
        - inversePropagator γ (e ^ 2 / (4 * π)) m M Λ p i j := by
    simp only [inversePropagator, hadd, Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [value] at h2
  refine h2.congr fun ε => ?_
  simp only [mul_add, Finset.sum_add_distrib, ← hs, sub_add_cancel]

end PhysicsMath.ParticlePhysics.ElectronSelfEnergy
