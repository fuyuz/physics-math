module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhysicsMath.QuantumMechanics.ManyBody.Support
public import PhysicsMath.QuantumMechanics.Metrology.Composition

/-!
# Precision with many probes: separable and entangled states

`N` probes, or groups of probes, carry the parameter through the generator `G = ∑ G_β`, a sum of
observables of the single parts. If `G_β` differs from a number by at most `r_β`, then every state
has `F ≤ 4 (∑ r_β)²`, but every state that is separable between the parts, a mixture of products,
has `F ≤ 4 ∑ r_β²`. For probes of width one, `r = 1/2`, these are `N²` and `N`: the Heisenberg
limit and the shot noise limit (Giovannetti, Lloyd and Maccone; Pezzé and Smerzi). So `F > N`
proves entanglement. For mixtures of products of blocks of at most `k` probes `F ≤ k N`.

## Physical assumptions
Those of `Metrology/QuantumFisher`; the parameter enters by the rotation with a generator that is a
sum over the parts, so the parts do not interact while it is encoded.

## Main definitions
- `ProbeSpace Q`: the Hilbert space of parts `β` with basis states `Q β`
- `siteOp β A`: the operator `A` of the part `β`
- `prodState φ`, `IsSeparable ρ`
- `generator A`: `∑ β, A_β`

## Main results
- `variance_generator_prodState`: `Var G = ∑ Var G_β` in a product state
- `IsSeparable.quantumFisher_le`, `quantumFisher_le_sq_sum`
- `quantumFisher_blocks_le`: `F ≤ k N`

## Not covered
Probes with infinitely many levels, generators with interactions between the parts.

## References
- V. Giovannetti, S. Lloyd, L. Maccone, *Quantum-Enhanced Measurements: Beating the Standard
  Quantum Limit*, Science 306, 1330 (2004)
- V. Giovannetti, S. Lloyd, L. Maccone, *Quantum Metrology*, Phys. Rev. Lett. 96, 010401 (2006)
- L. Pezzé, A. Smerzi, *Entanglement, Nonlinear Dynamics, and the Heisenberg Limit*,
  Phys. Rev. Lett. 102, 100401 (2009)
-/

@[expose] public section

open Finset Matrix InnerProductSpace
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace PhysicsMath.QuantumMechanics.Metrology

open Foundations Mathematics ManyBody MixedStates MixedStates.DensityOperator Channels

variable {B : Type*} [Fintype B] [DecidableEq B] {Q : B → Type*} [∀ β, Fintype (Q β)]
  [∀ β, DecidableEq (Q β)]

/-- The Hilbert space of the parts `β` with the basis states `Q β`. -/
abbrev ProbeSpace (Q : B → Type*) := EuclideanSpace ℂ (Config Q)

/-- The operator `A` of the part `β`, with nothing done to the other parts. -/
noncomputable def siteOp (β : B) :
    Op (EuclideanSpace ℂ (Q β)) →⋆ₐ[ℂ] Op (ProbeSpace Q) :=
  (toEuclideanCLM (𝕜 := ℂ)).toStarAlgHom.comp
    ((onSite β).comp (toEuclideanCLM (𝕜 := ℂ)).symm.toStarAlgHom)

/-- The product of the vectors `φ β` of the parts. -/
noncomputable def prodVec (φ : ∀ β, EuclideanSpace ℂ (Q β)) : ProbeSpace Q :=
  WithLp.toLp 2 fun s => ∏ β, φ β (s β)

omit [∀ β, DecidableEq (Q β)] in
/-- `⟨⊗ φ, ⊗ ψ⟩ = ∏ ⟨φ_β, ψ_β⟩`. -/
theorem inner_prodVec (φ ψ : ∀ β, EuclideanSpace ℂ (Q β)) :
    ⟪prodVec φ, prodVec ψ⟫_ℂ = ∏ β, ⟪φ β, ψ β⟫_ℂ := by
  simp only [prodVec, PiLp.inner_apply, RCLike.inner_apply, map_prod, ← prod_mul_distrib]
  rw [Fintype.prod_sum]

omit [∀ β, DecidableEq (Q β)] in
theorem norm_prodVec {φ : ∀ β, EuclideanSpace ℂ (Q β)} (h : ∀ β, ‖φ β‖ = 1) :
    ‖prodVec φ‖ = 1 := by
  have h1 : ⟪prodVec φ, prodVec φ⟫_ℂ = 1 := by
    rw [inner_prodVec]
    exact prod_eq_one fun β _ => by rw [inner_self_eq_norm_sq_to_K, h β]; simp
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h1]
  simp

/-- The **product state** of the states `φ β` of the parts. -/
noncomputable def prodState (φ : ∀ β, State (EuclideanSpace ℂ (Q β))) : State (ProbeSpace Q) :=
  ⟨prodVec fun β => (φ β).vec, norm_prodVec fun β => (φ β).norm_vec⟩

omit [∀ β, Fintype (Q β)] [∀ β, DecidableEq (Q β)] in
/-- The product vector is additive in each factor. -/
theorem prodVec_update_add (φ : ∀ β, EuclideanSpace ℂ (Q β)) (β : B)
    (a b : EuclideanSpace ℂ (Q β)) :
    prodVec (Function.update φ β (a + b))
      = prodVec (Function.update φ β a) + prodVec (Function.update φ β b) := by
  ext s
  have h : ∀ c : EuclideanSpace ℂ (Q β), ∏ γ, Function.update φ β c γ (s γ)
      = c (s β) * ∏ γ ∈ univ.erase β, φ γ (s γ) := fun c => by
    rw [← mul_prod_erase univ _ (mem_univ β), Function.update_self]
    exact congrArg _ (prod_congr rfl fun γ hγ => by
      rw [Function.update_of_ne (mem_erase.mp hγ).1])
  simp only [prodVec, PiLp.add_apply, PiLp.toLp_apply]
  rw [h, h, h, PiLp.add_apply, add_mul]

omit [∀ β, Fintype (Q β)] [∀ β, DecidableEq (Q β)] in
/-- A product is linear in each factor. -/
theorem prodVec_update_smul (φ : ∀ β, EuclideanSpace ℂ (Q β)) (β : B) (c : ℂ)
    (v : EuclideanSpace ℂ (Q β)) :
    prodVec (Function.update φ β (c • v)) = c • prodVec (Function.update φ β v) := by
  ext s
  simp only [prodVec, PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply]
  have h : ∀ w : EuclideanSpace ℂ (Q β), ∏ γ, Function.update φ β w γ (s γ)
      = w (s β) * ∏ γ ∈ univ.erase β, φ γ (s γ) := fun w => by
    rw [← mul_prod_erase univ _ (mem_univ β), Function.update_self]
    exact congrArg _ (prod_congr rfl fun γ hγ => by
      rw [Function.update_of_ne (mem_erase.mp hγ).1])
  rw [h, h, PiLp.smul_apply, smul_eq_mul, mul_assoc]

/-- The action of an operator of one part on an arbitrary amplitude. -/
theorem onSite_mulVec_apply (β : B) (a : Matrix (Q β) (Q β) ℂ) (v : Config Q → ℂ)
    (s : Config Q) :
    (onSite β a *ᵥ v) s = ∑ q, a (s β) q * v (Function.update s β q) := by
  simp only [mulVec, dotProduct]
  symm
  refine sum_bij_ne_zero (fun q _ _ => Function.update s β q) (fun _ _ _ => mem_univ _)
    (fun q _ _ q' _ _ h1 => Function.update_injective s β h1) (fun t _ ht => ?_) fun q _ _ => ?_
  · have h1 : ∀ y, y ≠ β → s y = t y := by
      by_contra hc
      exact ht (by rw [onSite_apply, ite_eq_right hc, zero_mul])
    have h2 : Function.update s β (t β) = t := by
      funext y
      rcases eq_or_ne y β with rfl | hy
      · rw [Function.update_self]
      · rw [Function.update_of_ne hy, h1 y hy]
    refine ⟨t β, mem_univ _, ?_, h2⟩
    rw [onSite_apply, ite_eq_left h1] at ht
    rwa [h2]
  · rw [onSite_apply, ite_eq_left fun y hy => (Function.update_of_ne hy _ _).symm,
      Function.update_self]

/-- An operator of one part acts on one factor of a product. -/
theorem siteOp_prodVec (β : B) (A : Op (EuclideanSpace ℂ (Q β)))
    (φ : ∀ β, EuclideanSpace ℂ (Q β)) :
    siteOp β A (prodVec φ) = prodVec (Function.update φ β (A (φ β))) := by
  obtain ⟨a, rfl⟩ : ∃ a, A = toEuclideanCLM (𝕜 := ℂ) a :=
    ⟨(toEuclideanCLM (𝕜 := ℂ)).symm A, ((toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply A).symm⟩
  have h : siteOp β (toEuclideanCLM (𝕜 := ℂ) a)
      = toEuclideanCLM (𝕜 := ℂ) (onSite (Q := Q) β a) := by
    simp [siteOp]
  rw [h]
  refine PiLp.ext fun s => ?_
  set R := ∏ γ ∈ univ.erase β, φ γ (s γ) with hR
  have hprod : ∀ w : EuclideanSpace ℂ (Q β), prodVec (Function.update φ β w) s = w (s β) * R := by
    intro w
    change ∏ γ, Function.update φ β w γ (s γ) = _
    rw [← mul_prod_erase univ _ (mem_univ β), Function.update_self]
    exact congrArg _ (prod_congr rfl fun γ hγ => by
      rw [Function.update_of_ne (mem_erase.mp hγ).1])
  have hs : ∀ q : Q β, prodVec φ (Function.update s β q) = φ β q * R := by
    intro q
    change ∏ γ, φ γ (Function.update s β q γ) = _
    rw [← mul_prod_erase univ _ (mem_univ β), Function.update_self]
    exact congrArg _ (prod_congr rfl fun γ hγ => by
      rw [Function.update_of_ne (mem_erase.mp hγ).1])
  rw [ofLp_toEuclideanCLM, hprod, ofLp_toEuclideanCLM, onSite_mulVec_apply]
  change _ = (∑ q, a (s β) q * φ β q) * R
  rw [sum_mul]
  exact sum_congr rfl fun q _ => by rw [hs, mul_assoc]

/-! ### The generator and its variance in product states -/

/-- The generator `∑ β, A_β` of the observables of the parts. -/
noncomputable def generator (A : ∀ β, Observable (EuclideanSpace ℂ (Q β))) :
    Observable (ProbeSpace Q) :=
  ∑ β, ⟨siteOp β (A β : Op (EuclideanSpace ℂ (Q β))), (A β).2.map (siteOp β)⟩

theorem coe_generator (A : ∀ β, Observable (EuclideanSpace ℂ (Q β))) :
    (generator A : Op (ProbeSpace Q)) = ∑ β, siteOp β (A β : Op (EuclideanSpace ℂ (Q β))) := by
  simp [generator]

/-- The mean square distance from a number `c` is the variance plus `(⟨A⟩ - c)²`. -/
theorem norm_sq_sub_smul_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Observable H) (ψ : State H) (c : ℝ) :
    ‖(A : Op H) ψ.vec - (c : ℂ) • ψ.vec‖ ^ 2
      = variance (A : Op H) ψ.vec + (Foundations.expectation (A : Op H) ψ.vec - c) ^ 2 := by
  have h : ∀ d : ℝ, ‖(A : Op H) ψ.vec - (d : ℂ) • ψ.vec‖ ^ 2
      = ‖(A : Op H) ψ.vec‖ ^ 2 - 2 * d * Foundations.expectation (A : Op H) ψ.vec + d ^ 2 := by
    intro d
    have h1 : (⟪(A : Op H) ψ.vec, (d : ℂ) • ψ.vec⟫_ℂ).re
        = d * Foundations.expectation (A : Op H) ψ.vec := by
      have h2 : ⟪(A : Op H) ψ.vec, ψ.vec⟫_ℂ = ⟪ψ.vec, (A : Op H) ψ.vec⟫_ℂ :=
        A.2.isSymmetric _ _
      rw [inner_smul_right, h2, Complex.re_ofReal_mul]
      rfl
    rw [@norm_sub_sq ℂ, RCLike.re_to_complex, h1, norm_smul, ψ.norm_vec, Complex.norm_real,
      mul_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [variance, h, h]
  ring

/-- **In a product state the variances of the parts add up.** -/
theorem variance_generator_prodState (A : ∀ β, Observable (EuclideanSpace ℂ (Q β)))
    (φ : ∀ β, State (EuclideanSpace ℂ (Q β))) :
    Foundations.expectation (generator A : Op (ProbeSpace Q)) (prodState φ).vec
        = ∑ β, Foundations.expectation (A β : Op (EuclideanSpace ℂ (Q β))) (φ β).vec ∧
      variance (generator A : Op (ProbeSpace Q)) (prodState φ).vec
        = ∑ β, variance (A β : Op (EuclideanSpace ℂ (Q β))) (φ β).vec := by
  set v := fun β => (φ β).vec with hv
  set m := fun β => Foundations.expectation (A β : Op (EuclideanSpace ℂ (Q β))) (v β) with hm
  set u := fun β => (A β : Op (EuclideanSpace ℂ (Q β))) (v β) - (m β : ℂ) • v β with hu
  have horth : ∀ β, ⟪v β, u β⟫_ℂ = 0 := by
    intro β
    simp only [hu]
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      inner_apply_eq_expectation, (φ β).norm_vec]
    simp [hm, hv]
  have hself : ∀ β, ⟪v β, v β⟫_ℂ = 1 := fun β => by
    rw [inner_self_eq_norm_sq_to_K, (φ β).norm_vec]
    simp
  set w := fun β => prodVec (Function.update v β (u β)) with hw
  have hw0 : ∀ β, ⟪prodVec v, w β⟫_ℂ = 0 := fun β => by
    rw [hw, inner_prodVec]
    exact prod_eq_zero (mem_univ β) (by rw [Function.update_self, horth])
  have hww : ∀ β γ, β ≠ γ → ⟪w β, w γ⟫_ℂ = 0 := fun β γ h => by
    rw [hw, inner_prodVec]
    refine prod_eq_zero (mem_univ γ) ?_
    rw [Function.update_self, Function.update_of_ne h.symm, horth]
  have hwn : ∀ β, ‖w β‖ = ‖u β‖ := fun β => by
    have h1 : ⟪w β, w β⟫_ℂ = ⟪u β, u β⟫_ℂ := by
      rw [hw, inner_prodVec, prod_eq_single β]
      · rw [Function.update_self]
      · intro γ _ h
        rw [Function.update_of_ne h, hself]
      · exact fun h => absurd (mem_univ β) h
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h1, ← norm_eq_sqrt_re_inner]
  have hG : (generator A : Op (ProbeSpace Q)) (prodVec v)
      = ((∑ β, m β : ℝ) : ℂ) • prodVec v + ∑ β, w β := by
    rw [coe_generator, _root_.sum_apply, Complex.ofReal_sum, sum_smul, ← sum_add_distrib]
    refine sum_congr rfl fun β _ => ?_
    have h1 : (A β : Op (EuclideanSpace ℂ (Q β))) (v β) = (m β : ℂ) • v β + u β := by
      simp only [hu]
      abel
    rw [siteOp_prodVec, h1, prodVec_update_add, prodVec_update_smul, Function.update_eq_self]
  have hψ : ⟪prodVec v, prodVec v⟫_ℂ = 1 := by
    rw [inner_prodVec]
    exact prod_eq_one fun β _ => hself β
  have hmean : Foundations.expectation (generator A : Op (ProbeSpace Q)) (prodState φ).vec
      = ∑ β, m β := by
    change (⟪prodVec v, (generator A : Op (ProbeSpace Q)) (prodVec v)⟫_ℂ).re = _
    rw [hG, inner_add_right, inner_smul_right, hψ, mul_one, inner_sum,
      sum_eq_zero fun β _ => hw0 β, add_zero, Complex.ofReal_re]
  refine ⟨hmean, ?_⟩
  have h1 : (generator A : Op (ProbeSpace Q)) (prodState φ).vec
      - ((∑ β, m β : ℝ) : ℂ) • (prodState φ).vec = ∑ β, w β := by
    change (generator A : Op (ProbeSpace Q)) (prodVec v) - _ • prodVec v = _
    rw [hG, add_sub_cancel_left]
  have h2 : ‖∑ β, w β‖ ^ 2 = ∑ β, ‖w β‖ ^ 2 := by
    have h3 : ⟪∑ β, w β, ∑ β, w β⟫_ℂ = ∑ β, ⟪w β, w β⟫_ℂ := by
      rw [sum_inner]
      refine sum_congr rfl fun β _ => ?_
      rw [inner_sum]
      exact sum_eq_single β (fun γ _ h => hww β γ h.symm) fun h => absurd (mem_univ β) h
    have h4 := congrArg Complex.re h3
    rw [Complex.re_sum] at h4
    simp only [← RCLike.re_to_complex, inner_self_eq_norm_sq] at h4
    exact h4
  rw [variance, hmean, h1, h2]
  exact sum_congr rfl fun β _ => by rw [hwn]; rfl

/-! ### Bounds on the quantum Fisher information -/

/-- A state is **separable** between the parts if it is a mixture of products of pure states of the
parts. A mixture of products of mixed states is of this form after its factors are decomposed
into pure states; that step is not proved here. -/
def IsSeparable (ρ : DensityOperator (ProbeSpace Q)) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1)
    (φ : Fin n → ∀ β, State (EuclideanSpace ℂ (Q β))),
    ρ = DensityOperator.mix p hp hsum fun k => ofState (prodState (φ k))

omit [∀ β, DecidableEq (Q β)] in
/-- The product state is separable. -/
theorem isSeparable_prodState (φ : ∀ β, State (EuclideanSpace ℂ (Q β))) :
    IsSeparable (ofState (prodState φ)) := by
  refine ⟨1, fun _ => 1, fun _ => zero_le_one, by simp, fun _ => φ, DensityOperator.ext ?_⟩
  simp [DensityOperator.mix]

/-- **Separable states**: `F ≤ 4 ∑ r_β²`, if the observable of the part `β` differs from a number
by at most `r β`. -/
theorem IsSeparable.quantumFisher_le {ρ : DensityOperator (ProbeSpace Q)} (h : IsSeparable ρ)
    (A : ∀ β, Observable (EuclideanSpace ℂ (Q β))) {c r : B → ℝ}
    (hr : ∀ β v, ‖(A β : Op (EuclideanSpace ℂ (Q β))) v - (c β : ℂ) • v‖ ≤ r β * ‖v‖) :
    quantumFisher ρ (rotationDeriv ρ (generator A : Op (ProbeSpace Q)))
      ≤ 4 * ∑ β, r β ^ 2 := by
  obtain ⟨n, p, hp, hsum, φ, rfl⟩ := h
  set G : Op (ProbeSpace Q) := (generator A : Op (ProbeSpace Q)) with hG
  have hD : rotationDeriv (DensityOperator.mix p hp hsum fun k => ofState (prodState (φ k))) G
      = ∑ k, (p k : ℂ) • rotationDeriv (ofState (prodState (φ k))) G := by
    simp only [rotationDeriv, DensityOperator.mix, mul_sum, sum_mul, mul_smul_comm,
      smul_mul_assoc, ← sum_sub_distrib, ← smul_sub, smul_sum, smul_comm (-Complex.I)]
  rw [hD]
  refine (quantumFisher_mix_le fun k => isTangent_rotationDeriv _ (generator A)).trans ?_
  have hk : ∀ k, quantumFisher (ofState (prodState (φ k)))
      (rotationDeriv (ofState (prodState (φ k))) G) ≤ 4 * ∑ β, r β ^ 2 := by
    intro k
    rw [hG, quantumFisher_ofState, (variance_generator_prodState A (φ k)).2]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun β _ => ?_) zero_le_four
    have h1 := norm_sq_sub_smul_eq (A β) (φ k β) (c β)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hr β (φ k β).vec) 2
    rw [(φ k β).norm_vec, mul_one, h1] at h2
    linarith [sq_nonneg (Foundations.expectation (A β : Op (EuclideanSpace ℂ (Q β)))
      (φ k β).vec - c β)]
  refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hk k) (hp k)).trans_eq ?_
  rw [← sum_mul, hsum, one_mul]

/-- The generator of all parts differs from a number by at most `∑ r_β`. -/
theorem norm_generator_sub_smul_le (A : ∀ β, Observable (EuclideanSpace ℂ (Q β))) {c r : B → ℝ}
    (hr : ∀ β v, ‖(A β : Op (EuclideanSpace ℂ (Q β))) v - (c β : ℂ) • v‖ ≤ r β * ‖v‖)
    (v : ProbeSpace Q) :
    ‖(generator A : Op (ProbeSpace Q)) v - ((∑ β, c β : ℝ) : ℂ) • v‖ ≤ (∑ β, r β) * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hr0 : ∀ β, 0 ≤ r β := by
    intro β
    obtain ⟨s, -⟩ : ∃ s : Config Q, v s ≠ 0 := by
      by_contra h
      exact hv (PiLp.ext fun s => not_not.mp fun hs => h ⟨s, hs⟩)
    have h := (norm_nonneg _).trans (hr β (EuclideanSpace.single (s β) 1))
    rwa [PiLp.norm_single, norm_one, mul_one] at h
  have h : (generator A : Op (ProbeSpace Q)) v - ((∑ β, c β : ℝ) : ℂ) • v
      = ∑ β, siteOp β ((A β : Op (EuclideanSpace ℂ (Q β))) - (c β : ℂ) • 1) v := by
    simp only [coe_generator, map_sub, map_smul, map_one, _root_.sum_apply, _root_.sub_apply,
      _root_.smul_apply, one_apply_eq_self, sum_sub_distrib, Complex.ofReal_sum, sum_smul]
  rw [h, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun β _ => ?_)
  refine (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (NonUnitalStarAlgHom.norm_apply_le (siteOp β) _).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (hr0 β) fun w => ?_
  simpa using hr β w

/-- **Every state**: `F ≤ 4 (∑ r_β)²`. -/
theorem quantumFisher_le_sq_sum (ρ : DensityOperator (ProbeSpace Q))
    (A : ∀ β, Observable (EuclideanSpace ℂ (Q β))) {c r : B → ℝ}
    (hr : ∀ β v, ‖(A β : Op (EuclideanSpace ℂ (Q β))) v - (c β : ℂ) • v‖ ≤ r β * ‖v‖) :
    quantumFisher ρ (rotationDeriv ρ (generator A : Op (ProbeSpace Q)))
      ≤ 4 * (∑ β, r β) ^ 2 :=
  quantumFisher_rotationDeriv_le_norm ρ (generator A)
    (norm_generator_sub_smul_le A hr)

/-- **Blocks of at most `k` probes**: the part `β` consists of `n β ≤ k` probes, each with an
observable of width one. A state that is a mixture of products over the blocks has `F ≤ k N`,
where `N = ∑ n β` is the number of probes. -/
theorem quantumFisher_blocks_le {κ : Type*} [Fintype κ] [DecidableEq κ] {n : B → ℕ} {k : ℕ}
    (hk : ∀ β, n β ≤ k)
    (g : ∀ β, Fin (n β) → Observable (EuclideanSpace ℂ κ)) {c : ∀ β, Fin (n β) → ℝ}
    (hg : ∀ β i v, ‖(g β i : Op (EuclideanSpace ℂ κ)) v - (c β i : ℂ) • v‖ ≤ 1 / 2 * ‖v‖)
    {ρ : DensityOperator (ProbeSpace fun β => Config fun _ : Fin (n β) => κ)}
    (h : IsSeparable ρ) :
    quantumFisher ρ (rotationDeriv ρ (generator (fun β => generator (g β)) :
        Op (ProbeSpace fun β => Config fun _ : Fin (n β) => κ))) ≤ k * ∑ β, (n β : ℝ) := by
  have hA : ∀ β (v : ProbeSpace fun _ : Fin (n β) => κ),
      ‖(generator (g β) : Op (ProbeSpace fun _ : Fin (n β) => κ)) v
          - ((∑ i, c β i : ℝ) : ℂ) • v‖ ≤ (n β / 2 : ℝ) * ‖v‖ := by
    intro β v
    have h1 := norm_generator_sub_smul_le (g β) (r := fun _ => 1 / 2) (hg β) v
    rwa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div] at h1
  refine (h.quantumFisher_le _ hA).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun β _ => ?_
  have h1 : (n β : ℝ) ≤ k := by exact_mod_cast hk β
  have h2 : 4 * ((n β : ℝ) / 2) ^ 2 = n β * n β := by ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)

end PhysicsMath.QuantumMechanics.Metrology
