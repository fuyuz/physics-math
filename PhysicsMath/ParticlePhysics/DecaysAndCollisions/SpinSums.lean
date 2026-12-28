module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.ParticlePhysics.DiracEquation.PlaneWaves

/-!
# Sums over the spins

The amplitudes of the plane waves of momentum `p` form a two dimensional space. For any two of
them that are orthogonal and normalized to `u† u = 2 p⁰`, the sum of `u ū` over both is
`p̸ + M`, with `ū = u†γ⁰`. The particle solves `(p̸ - M) u = 0`; the antiparticle solves
`(p̸ + M) v = 0`, which is the same condition with the mass `-M`, so one theorem gives
`∑ u ū = p̸ + M` and `∑ v v̄ = p̸ - M`. The square of a product of two spinors, summed over the
spins, is then a trace.

## Physical assumptions
The free Dirac equation. The normalization `u† u = 2E` is that of the states in the rule for
rates, `Postulates.lean`.

## Main definitions
- `IsSpinorPair γ M p u`: two solutions of `(p̸ - M) u = 0` with `u_s† u_t = 2 p⁰ δ_st`
- `spinSum γ u`: `∑_s u_s ū_s`
- `diracBar γ u Γ v`: the number `ū Γ v`
- `diracAdjoint γ Γ`: `γ⁰ Γ† γ⁰`

## Main results
- `exists_isSpinorPair`: such pairs exist, also for massless particles
- `IsSpinorPair.spinSum_eq`: **`∑ u ū = p̸ + M`**
- `sum_diracBar_mul_star`: `∑ (ū Γ₁ v) (ū Γ₂ v)* = tr (Γ₁ (∑ v v̄) γ⁰Γ₂†γ⁰ (∑ u ū))`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §3.3, §5.1
- J. D. Bjorken, S. D. Drell, *Relativistic Quantum Mechanics*, Ch. 7
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
open scoped ComplexConjugate ComplexOrder

variable {m : Type*} [Fintype m] [DecidableEq m] {γ : Fin 4 → Matrix m m ℂ} {M : ℝ}
  {p : FourVector} {u v : Fin 2 → m → ℂ}

/-- Two solutions of `(p̸ - M) u = 0`, orthogonal and normalized to `u† u = 2 p⁰`. For the
antiparticle, `(p̸ + M) v = 0`, take the mass `-M`. -/
structure IsSpinorPair (γ : Fin 4 → Matrix m m ℂ) (M : ℝ) (p : FourVector)
    (u : Fin 2 → m → ℂ) : Prop where
  /-- Both solve the Dirac equation in momentum space. -/
  solves : ∀ s, slash γ p *ᵥ u s = (M : ℂ) • u s
  /-- `u_s† u_t = 2 p⁰ δ_st`. -/
  inner_eq : ∀ s t, star (u s) ⬝ᵥ u t = if s = t then ((2 * p 0 : ℝ) : ℂ) else 0

/-- The sum `∑_s u_s ū_s` over the two spin states. -/
def spinSum (γ : Fin 4 → Matrix m m ℂ) (u : Fin 2 → m → ℂ) : Matrix m m ℂ :=
  ∑ s, vecMulVec (u s) (star (u s)) * γ 0

/-- The number `ū Γ v = u† γ⁰ Γ v`. -/
def diracBar (γ : Fin 4 → Matrix m m ℂ) (u : m → ℂ) (Γ : Matrix m m ℂ) (v : m → ℂ) : ℂ :=
  star u ⬝ᵥ (γ 0 * Γ) *ᵥ v

/-- The Dirac adjoint `γ⁰ Γ† γ⁰` of a matrix, so that `(ū Γ v)* = v̄ (γ⁰Γ†γ⁰) u`. -/
def diracAdjoint (γ : Fin 4 → Matrix m m ℂ) (Γ : Matrix m m ℂ) : Matrix m m ℂ :=
  γ 0 * Γᴴ * γ 0

/-- **The square of `ū Γ v`, summed over both spins, is a trace.** -/
theorem sum_diracBar_mul_star (h : IsGammaFamily γ) (u v : Fin 2 → m → ℂ)
    (Γ₁ Γ₂ : Matrix m m ℂ) :
    ∑ s, ∑ t, diracBar γ (u s) Γ₁ (v t) * conj (diracBar γ (u s) Γ₂ (v t))
      = (Γ₁ * spinSum γ v * diracAdjoint γ Γ₂ * spinSum γ u).trace := by
  have h0 := h.conjTranspose_gamma_zero
  have key : ∀ a b : m → ℂ, diracBar γ a Γ₁ b * conj (diracBar γ a Γ₂ b)
      = (Γ₁ * (vecMulVec b (star b) * γ 0) * diracAdjoint γ Γ₂
        * (vecMulVec a (star a) * γ 0)).trace := by
    intro a b
    have e : γ 0 * diracAdjoint γ Γ₂ = Γ₂ᴴ * γ 0 := by
      rw [diracAdjoint, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.gamma_zero_mul_self,
        Matrix.one_mul]
    have hc : conj (diracBar γ a Γ₂ b) = (star b ᵥ* (Γ₂ᴴ * γ 0)) ⬝ᵥ a := by
      rw [starRingEnd_apply, diracBar, star_dotProduct, star_star, star_mulVec,
        conjTranspose_mul, h0]
    have hb : diracBar γ a Γ₁ b = (star a ᵥ* γ 0) ⬝ᵥ (Γ₁ *ᵥ b) := by
      rw [diracBar, ← mulVec_mulVec, dotProduct_mulVec]
    have h1 : Γ₁ * (vecMulVec b (star b) * γ 0) * diracAdjoint γ Γ₂
        = vecMulVec (Γ₁ *ᵥ b) (star b ᵥ* (Γ₂ᴴ * γ 0)) := by
      rw [vecMulVec_mul, mul_vecMulVec, vecMulVec_mul, vecMul_vecMul, e]
    rw [h1, vecMulVec_mul a, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, hc, hb,
      smul_eq_mul, mul_comm, dotProduct_comm (Γ₁ *ᵥ b)]
  simp only [key, spinSum, Matrix.mul_sum, Matrix.sum_mul, trace_sum]

omit [DecidableEq m] in
private theorem spinSum_eq_mul :
    spinSum γ u = (∑ s, vecMulVec (u s) (star (u s))) * γ 0 := by
  rw [spinSum, Matrix.sum_mul]

omit [Fintype m] [DecidableEq m] in
/-- The unit vector of time, `γ⁰ = slash γ timeUnit`. -/
private theorem slash_timeUnit : slash γ (Pi.single 0 1) = γ 0 := by
  rw [slash, Finset.sum_eq_single 0 (fun ν _ hν => by
    rw [Pi.single_eq_of_ne hν, mul_zero, ofReal_zero, zero_smul]) (by simp), Pi.single_eq_same]
  simp [metricSign]

/-- `p̸† = γ⁰ p̸ γ⁰`. -/
theorem conjTranspose_slash (h : IsGammaFamily γ) (p : FourVector) :
    (slash γ p)ᴴ = γ 0 * slash γ p * γ 0 := by
  have key : ∀ μ, (γ μ)ᴴ = γ 0 * γ μ * γ 0 := by
    intro μ
    have h1 := h.conjTranspose_zero_mul μ
    rw [conjTranspose_mul, h.conjTranspose_gamma_zero] at h1
    rw [← h1, Matrix.mul_assoc, h.gamma_zero_mul_self, Matrix.mul_one]
  rw [slash, conjTranspose_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [conjTranspose_smul, Complex.star_def, conj_ofReal, key, Matrix.mul_smul, Matrix.smul_mul]

/-- `(p̸ + M) γ⁰` is Hermitian. -/
private theorem conjTranspose_projector (h : IsGammaFamily γ) (M : ℝ) (p : FourVector) :
    ((slash γ p + (M : ℂ) • 1) * γ 0)ᴴ = (slash γ p + (M : ℂ) • 1) * γ 0 := by
  rw [conjTranspose_mul, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
    Complex.star_def, conj_ofReal, h.conjTranspose_gamma_zero, conjTranspose_slash h,
    Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.gamma_zero_mul_self,
    Matrix.one_mul, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.one_mul]

/-- On a solution `(p̸ + M) γ⁰ u = 2 p⁰ u`. -/
private theorem projector_mulVec (h : IsClifford γ) {w : m → ℂ}
    (hw : slash γ p *ᵥ w = (M : ℂ) • w) :
    ((slash γ p + (M : ℂ) • 1) * γ 0) *ᵥ w = ((2 * p 0 : ℝ) : ℂ) • w := by
  have h1 := congrArg (fun X => X *ᵥ w) (h.slash_mul_slash_add p (Pi.single 0 1))
  have h2 : minkowski p (Pi.single 0 1) = p 0 := by
    rw [minkowski_apply]
    simp
  simp only [slash_timeUnit, h2, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, hw,
    mulVec_smul] at h1
  rw [← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, h1]

/-- **The sum over the spins**: `∑_s u_s ū_s = p̸ + M` for a pair of solutions of
`(p̸ - M) u = 0` on the mass shell, of positive energy (or with `p = 0`, where both sides
vanish). -/
theorem IsSpinorPair.spinSum_eq (h : IsGammaFamily γ) (hcard : Fintype.card m = 4)
    (hs : minkowski p p = M ^ 2) (h0 : 0 < p 0 ∨ p = 0) (hu : IsSpinorPair γ M p u) :
    spinSum γ u = slash γ p + (M : ℂ) • 1 := by
  rcases h0 with h0 | h0
  swap
  · have hM : M = 0 := by
      rw [h0, map_zero] at hs
      exact (pow_eq_zero_iff two_ne_zero).1 hs.symm
    have hz : ∀ s, u s = 0 := fun s => by
      have h1 := hu.inner_eq s s
      rw [ite_eq_left rfl, h0, Pi.zero_apply, mul_zero, ofReal_zero] at h1
      exact dotProduct_star_self_eq_zero.1 h1
    have hsl : slash γ (0 : FourVector) = 0 := by simp [slash]
    rw [spinSum, Finset.sum_eq_zero fun s _ => by rw [hz, zero_vecMulVec, Matrix.zero_mul], h0,
      hsl, hM, ofReal_zero, zero_smul, add_zero]
  have hp : p ≠ 0 := fun e => by
    rw [e] at h0
    exact lt_irrefl _ h0
  set c : ℂ := ((2 * p 0 : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := ofReal_ne_zero.2 (mul_ne_zero two_ne_zero h0.ne')
  set Q : Matrix m m ℂ := c⁻¹ • ((slash γ p + (M : ℂ) • 1) * γ 0) with hQ
  set P : Matrix m m ℂ := c⁻¹ • ∑ s, vecMulVec (u s) (star (u s)) with hP
  have hQH : Qᴴ = Q := by
    rw [hQ, conjTranspose_smul, conjTranspose_projector h, star_inv₀, hc, Complex.star_def,
      conj_ofReal]
  have hPH : Pᴴ = P := by
    rw [hP, conjTranspose_smul, conjTranspose_sum, star_inv₀, hc, Complex.star_def,
      conj_ofReal]
    simp only [conjTranspose_vecMulVec, star_star]
  have hPu : ∀ t, P *ᵥ u t = u t := by
    intro t
    have h1 : (∑ s, vecMulVec (u s) (star (u s))) *ᵥ u t = c • u t := by
      rw [sum_mulVec, Finset.sum_eq_single t (fun s _ hs => by
        rw [vecMulVec_mulVec, hu.inner_eq, ite_eq_right hs, MulOpposite.op_zero, zero_smul])
        (by simp), vecMulVec_mulVec, hu.inner_eq, ite_eq_left rfl, op_smul_eq_smul]
    rw [hP, smul_mulVec, h1, inv_smul_smul₀ hc0]
  have hQu : ∀ t, Q *ᵥ u t = u t := by
    intro t
    rw [hQ, smul_mulVec, projector_mulVec h.toIsClifford (hu.solves t), inv_smul_smul₀ hc0]
  have hQP : Q * P = P := by
    have : Q * ∑ s, vecMulVec (u s) (star (u s)) = ∑ s, vecMulVec (u s) (star (u s)) := by
      rw [Matrix.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [mul_vecMulVec, hQu]
    rw [hP, Matrix.mul_smul, this]
  -- the two solutions span the space of all solutions
  have hmem : ∀ s, u s ∈ amplitudes γ M p := fun s => (mem_amplitudes _).2 (hu.solves s)
  have hli : LinearIndependent ℂ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    have h1 := congrArg (fun w => star (u t) ⬝ᵥ w) hg
    simp only [dotProduct_sum, dotProduct_smul, hu.inner_eq, dotProduct_zero, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
    exact (mul_eq_zero.1 h1).resolve_right hc0
  have hspan : Submodule.span ℂ (Set.range u) = amplitudes γ M p := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨s, rfl⟩
      exact hmem s
    · rw [finrank_span_eq_card hli, Fintype.card_fin,
        finrank_amplitudes_eq_two h.toIsClifford hcard hp hs]
  have hrange : ∀ w, Q *ᵥ w ∈ amplitudes γ M p := by
    intro w
    have h1 : (slash γ p - (M : ℂ) • 1) * (slash γ p + (M : ℂ) • 1) = 0 := by
      rw [sub_mul, mul_add, mul_add, h.slash_mul_self, hs]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
        pow_two, ofReal_mul]
      module
    rw [amplitudes, LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hQ, Matrix.mul_smul,
      ← Matrix.mul_assoc, h1, Matrix.zero_mul, smul_zero, zero_mulVec]
  have hPQ : P * Q = Q := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    set w : m → ℂ := Pi.single i 1
    rw [← mulVec_mulVec]
    have h1 := hrange w
    rw [← hspan] at h1
    refine Submodule.span_induction (p := fun x _ => P *ᵥ x = x) ?_ (mulVec_zero _)
      (fun x y _ _ hx hy => by rw [mulVec_add, hx, hy])
      (fun a x _ hx => by rw [mulVec_smul, hx]) h1
    rintro _ ⟨s, rfl⟩
    exact hPu s
  have hPQ' : P = Q := by
    have h1 := congrArg conjTranspose hPQ
    rw [conjTranspose_mul, hPH, hQH, hQP] at h1
    exact h1
  have h2 : ∑ s, vecMulVec (u s) (star (u s)) = (slash γ p + (M : ℂ) • 1) * γ 0 :=
    smul_right_injective _ (inv_ne_zero hc0) hPQ'
  rw [spinSum_eq_mul, h2, Matrix.mul_assoc, h.gamma_zero_mul_self, Matrix.mul_one]

/-- **The two spin states exist**: on the mass shell, for positive energy (and trivially for
`p = 0`) there are two orthogonal solutions with `u† u = 2 p⁰`. -/
theorem exists_isSpinorPair (h : IsClifford γ) (hcard : Fintype.card m = 4)
    (hs : minkowski p p = M ^ 2) (h0 : 0 < p 0 ∨ p = 0) : ∃ u, IsSpinorPair γ M p u := by
  rcases h0 with h0 | h0
  swap
  · refine ⟨0, ⟨fun s => by simp, fun s t => ?_⟩⟩
    simp [h0]
  have hp : p ≠ 0 := fun e => by
    rw [e] at h0
    exact lt_irrefl _ h0
  set e := (WithLp.linearEquiv 2 ℂ (m → ℂ)).symm
  set K : Submodule ℂ (EuclideanSpace ℂ m) := (amplitudes γ M p).map (e : (m → ℂ) →ₗ[ℂ] _)
    with hK
  have hrank : Module.finrank ℂ K = 2 := by
    rw [hK, LinearEquiv.finrank_map_eq]
    exact finrank_amplitudes_eq_two h hcard hp hs
  set b := (stdOrthonormalBasis ℂ K).reindex (finCongr hrank)
  set c : ℂ := ((√(2 * p 0) : ℝ) : ℂ) with hc
  refine ⟨fun s => c • WithLp.ofLp (b s : EuclideanSpace ℂ m), ⟨fun s => ?_, fun s t => ?_⟩⟩
  · have hmem : WithLp.ofLp (b s : EuclideanSpace ℂ m) ∈ amplitudes γ M p := by
      obtain ⟨w, hw, hwe⟩ := Submodule.mem_map.1 (b s).2
      have : WithLp.ofLp (b s : EuclideanSpace ℂ m) = w := by
        rw [← hwe]
        rfl
      rwa [this]
    rw [mem_amplitudes] at hmem
    rw [mulVec_smul, hmem, smul_comm]
  · have h1 : inner ℂ (b s : EuclideanSpace ℂ m) (b t : EuclideanSpace ℂ m)
        = if s = t then (1 : ℂ) else 0 := by
      rw [← Submodule.coe_inner]
      exact orthonormal_iff_ite.1 b.orthonormal s t
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    have hcc : c * c = ((2 * p 0 : ℝ) : ℂ) := by
      rw [hc, ← ofReal_mul, Real.mul_self_sqrt (by positivity)]
    rw [star_smul, smul_dotProduct, dotProduct_smul, h1, smul_smul, hc, Complex.star_def,
      conj_ofReal, ← hc, hcc]
    split_ifs <;> simp

/-- **A product of two currents**, `∑_α η_αα (ū₁ Γ^α u₂)(ū₃ Δ^α u₄)`, squared and summed over
all four spins, is the contraction of two traces. -/
theorem sum_normSq_current_mul_current (h : IsGammaFamily γ) (u₁ u₂ u₃ u₄ : Fin 2 → m → ℂ)
    (Γ Δ : Fin 4 → Matrix m m ℂ) :
    ((∑ a, ∑ b, ∑ c, ∑ d, normSq (∑ α, (metricSign α : ℂ) * diracBar γ (u₁ a) (Γ α) (u₂ b)
        * diracBar γ (u₃ c) (Δ α) (u₄ d)) : ℝ) : ℂ)
      = ∑ α, ∑ β, ((metricSign α * metricSign β : ℝ) : ℂ)
        * (Γ α * spinSum γ u₂ * diracAdjoint γ (Γ β) * spinSum γ u₁).trace
        * (Δ α * spinSum γ u₄ * diracAdjoint γ (Δ β) * spinSum γ u₃).trace := by
  have hsq : ∀ f : Fin 4 → ℂ, ((normSq (∑ α, f α) : ℝ) : ℂ) = ∑ α, ∑ β, f α * conj (f β) := by
    intro f
    rw [← mul_conj, map_sum, Finset.sum_mul_sum]
  have swap : ∀ f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ,
      ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := fun f => by
    simp only [Fin.sum_univ_two]
    ring
  simp only [ofReal_sum, hsq, map_mul, conj_ofReal, ← sum_diracBar_mul_star h, ofReal_mul]
  simp only [Finset.mul_sum]
  simp only [Finset.sum_mul]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))
    (t := (Finset.univ : Finset (Fin 4)))]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [swap]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
