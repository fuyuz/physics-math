module

public import Mathlib.Algebra.Polynomial.Roots
public import PhysicsMath.ParticlePhysics.ElectronSelfEnergy.Loop
public import PhysicsMath.ParticlePhysics.ElectronSelfEnergy.VertexIntegrals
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
- `vertexOperator γ e m M Λ ε p q μ = V^μ`, defined in `VertexDenominators.lean`
- `inversePropagator γ α m M Λ p = S⁻¹(p)` (the limit `ε → 0+`)

## Main results
- `slash_mul_slash_mul_slash` (`VertexDenominators.lean`): the identity of the numerators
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
    ∫ k : Momentum, ∫ t : ℝ, f (timeSpace t k + q)
      = ∫ k : Momentum, ∫ t : ℝ, f (timeSpace t k) := by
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
