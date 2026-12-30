module

public import PhysicsMath.ClassicalMechanics.HamiltonJacobi.Basic
public import PhysicsMath.ClassicalMechanics.Hamiltonian.NaturalLagrangian

/-!
# Solutions of the equation of Hamilton and Jacobi for a particle in a potential

For `H = |p|²/2m + V(q)` the equation is `∂_t S + |∇S|²/2m + V = 0` and the paths of a solution
obey `m q' = ∇S`. The principal functions of the free particle and of the harmonic oscillator
are solutions. For a time-independent `S = W - E t` the equation is `|∇W|² = 2m(E - V)`, the
equation of the rays of an optical medium, and the paths cross the surfaces of constant `W` at
right angles.

## Physical assumptions
- Hamilton's equations.
- The potential is an input that describes the system.

## Main results
- `isHamiltonJacobiSolution_iff`: the equation for a particle in a potential
- `momentumDeriv_natural`: the velocity is `∇S/m`
- `isHamiltonJacobiSolution_free`, `isHamiltonJacobiSolution_oscillator`
- `isHamiltonJacobiSolution_stationary`: `S = W - E t` with `|∇W|² = 2m(E - V)`
- `inner_velocity_eq_zero`: the paths are orthogonal to the surfaces of constant `W`

## References
- W. R. Hamilton, *On a general method in dynamics*, Phil. Trans. R. Soc. Lond. **124**, 247
  (1834)
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §47
-/

@[expose] public section

open Real Set
open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics

open Newtonian Lagrangian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (P : ConservativeSystem E) (hV : ContDiffOn ℝ 2 P.potential P.domain)

/-- The Hamiltonian `|p|²/2m + V(q)` of a particle in a potential. -/
noncomputable def particleHamiltonian : Hamiltonian E := (naturalInverseMomentum P hV).hamiltonian

theorem particleHamiltonian_apply (t : ℝ) (q : E) (p : StrongDual ℝ E) :
    (particleHamiltonian P hV).toFun t q p = ‖p‖ ^ 2 / (2 * P.mass) + P.potential q :=
  hamiltonian_natural P hV t q p

/-- The velocity `∂H/∂p` is `p/m`. -/
theorem momentumDeriv_natural (t : ℝ) (q : E) (p : StrongDual ℝ E) :
    (evalDual E).symm ((particleHamiltonian P hV).momentumDeriv t q p)
      = P.mass⁻¹ • rieszInverse p := by
  refine (evalDual E).symm_apply_eq.2 (ContinuousLinearMap.ext fun k => ?_)
  have n : (fun k => (particleHamiltonian P hV).toFun t q k)
      = fun k => ‖rieszInverse k‖ ^ 2 / (2 * P.mass) + P.potential q := funext fun k => by
    rw [particleHamiltonian_apply, norm_rieszInverse]
  have d := (((rieszInverse (E := E)).hasFDerivAt (x := p)).norm_sq.mul_const
    (2 * P.mass)⁻¹).add_const (P.potential q)
  simp only [← div_eq_mul_inv] at d
  rw [Hamiltonian.momentumDeriv, n, d.fderiv, evalDual_apply, map_smul, _root_.smul_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_rieszInverse,
    ← inner_rieszInverse k, real_inner_comm, inner_rieszInverse]
  have := P.mass_pos.ne'
  rw [smul_eq_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

/-- The equation of Hamilton and Jacobi for a particle: `∂_t S + |∇S|²/2m + V = 0`, where `G` is
the gradient of `S`. -/
theorem isHamiltonJacobiSolution_iff {U : Set (ℝ × E)} {S : ℝ → E → ℝ} {G : ℝ → E → E}
    (hU : IsOpen U) (hS : ContDiffOn ℝ 2 (fun z : ℝ × E => S z.1 z.2) U)
    (hUd : ∀ t q, (t, q) ∈ U → q ∈ P.domain)
    (hG : ∀ t q, (t, q) ∈ U → HasFDerivAt (S t) (innerSL ℝ (G t q)) q) :
    IsHamiltonJacobiSolution (particleHamiltonian P hV) U S
      ↔ ∀ t q, (t, q) ∈ U →
        deriv (fun s => S s q) t + ‖G t q‖ ^ 2 / (2 * P.mass) + P.potential q = 0 := by
  have e : ∀ t q, (t, q) ∈ U →
      (particleHamiltonian P hV).toFun t q (fderiv ℝ (S t) q)
        = ‖G t q‖ ^ 2 / (2 * P.mass) + P.potential q := fun t q h => by
    rw [particleHamiltonian_apply, (hG t q h).fderiv, innerSL_apply_norm]
  constructor
  · intro h t q hz
    rw [add_assoc, ← e t q hz]
    exact h.equation t q hz
  · intro h
    refine ⟨hU, hS, fun t q hz => hUd t q hz, fun t q hz => ?_⟩
    rw [e t q hz, ← add_assoc]
    exact h t q hz

/-- The paths of a solution obey `m q' = ∇S`, and they are motions. -/
theorem isHamiltonSolutionOn_of_gradient {U : Set (ℝ × E)} {S : ℝ → E → ℝ} {G : ℝ → E → E}
    (h : IsHamiltonJacobiSolution (particleHamiltonian P hV) U S)
    (hG : ∀ t q, (t, q) ∈ U → HasFDerivAt (S t) (innerSL ℝ (G t q)) q) {I : Set ℝ} {q : ℝ → E}
    (hq : ∀ t ∈ I, (t, q t) ∈ U ∧ HasDerivAt q (P.mass⁻¹ • G t (q t)) t) :
    IsHamiltonSolutionOn (particleHamiltonian P hV) I
      fun t => (q t, innerSL ℝ (G t (q t))) := by
  have m := h.isHamiltonSolutionOn (I := I) (q := q) fun t ht => by
    obtain ⟨hz, d⟩ := hq t ht
    refine ⟨hz, ?_⟩
    rw [momentumDeriv_natural, (hG _ _ hz).fderiv, rieszInverse_innerSL]
    exact d
  intro t ht
  have e := (hG _ _ (hq t ht).1).fderiv
  obtain ⟨dom, d⟩ := m t ht
  simp only [e] at dom d
  refine ⟨dom, d.congr_of_eventuallyEq ?_⟩
  have near : ∀ᶠ s in nhds t, (s, q s) ∈ U :=
    (continuousAt_id.prodMk (hq t ht).2.continuousAt).preimage_mem_nhds
      (h.isOpen.mem_nhds (hq t ht).1)
  exact near.mono fun s hs => by simp only [(hG _ _ hs).fderiv]

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_norm_sub_sq (c q : E) :
    HasFDerivAt (fun y => ‖y - c‖ ^ 2) (innerSL ℝ ((2 : ℝ) • (q - c))) q := by
  refine ((hasFDerivAt_id q).sub_const c).norm_sq.congr_fderiv
    (ContinuousLinearMap.ext fun w => ?_)
  simp

/-- **The principal function of the free particle**, `S = m|q - q₀|²/(2t)`, for `t > 0`. -/
theorem isHamiltonJacobiSolution_free (m : ℝ) (hm : 0 < m) (q₀ : E) :
    IsHamiltonJacobiSolution
      (particleHamiltonian (ConservativeSystem.ofDifferentiable m hm (fun _ : E => 0)
        (differentiable_const 0)) contDiffOn_const)
      {z : ℝ × E | 0 < z.1} (fun t q => m * ‖q - q₀‖ ^ 2 / (2 * t)) := by
  refine (isHamiltonJacobiSolution_iff _ _ (G := fun t q => (m / t) • (q - q₀))
    (isOpen_lt continuous_const continuous_fst) ?_ (fun _ _ _ => mem_univ _)
    fun t q ht => ?_).2 fun t q ht => ?_
  · refine ContDiffOn.div (contDiffOn_const.mul ?_) (contDiffOn_const.mul contDiff_fst.contDiffOn)
      fun z hz => mul_ne_zero two_ne_zero (ne_of_gt hz)
    exact ((contDiff_snd.sub contDiff_const).norm_sq ℝ).contDiffOn
  · have t0 : t ≠ 0 := ne_of_gt ht
    refine (((hasFDerivAt_norm_sub_sq q₀ q).const_mul m).mul_const (2 * t)⁻¹).congr_fderiv
      (ContinuousLinearMap.ext fun w => ?_)
    simp only [_root_.smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    field_simp
  · have t0 : t ≠ 0 := ne_of_gt ht
    have d : HasDerivAt (fun s => m * ‖q - q₀‖ ^ 2 / (2 * s))
        (-(m * ‖q - q₀‖ ^ 2 / (2 * t ^ 2))) t := by
      refine ((hasDerivAt_const t (m * ‖q - q₀‖ ^ 2)).div ((hasDerivAt_id t).const_mul 2)
        (mul_ne_zero two_ne_zero t0)).congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    change deriv (fun s => m * ‖q - q₀‖ ^ 2 / (2 * s)) t
      + ‖(m / t) • (q - q₀)‖ ^ 2 / (2 * m) + 0 = 0
    rw [d.deriv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have := hm.ne'
    field_simp
    ring

/-- **The principal function of the harmonic oscillator**,
`S = mω((|q|² + |q₀|²) cos ωt - 2⟨q, q₀⟩)/(2 sin ωt)`, where `sin ωt ≠ 0`. -/
theorem isHamiltonJacobiSolution_oscillator (m ω : ℝ) (hm : 0 < m) (q₀ : E) :
    IsHamiltonJacobiSolution
      (particleHamiltonian (ConservativeSystem.ofDifferentiable m hm
        (fun q : E => m * ω ^ 2 * ‖q‖ ^ 2 / 2)
        ((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const 2 |>.differentiable
          (n := 2) two_ne_zero))
        (((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const 2).contDiffOn))
      {z : ℝ × E | sin (ω * z.1) ≠ 0}
      (fun t q => m * ω * ((‖q‖ ^ 2 + ‖q₀‖ ^ 2) * cos (ω * t) - 2 * ⟪q, q₀⟫_ℝ)
        / (2 * sin (ω * t))) := by
  refine (isHamiltonJacobiSolution_iff _ _
    (G := fun t q => (m * ω / sin (ω * t)) • (cos (ω * t) • q - q₀))
    (isOpen_ne_fun (by fun_prop) continuous_const) ?_ (fun _ _ _ => mem_univ _)
    fun t q ht => ?_).2 fun t q ht => ?_
  · have ct : ContDiff ℝ 2 fun z : ℝ × E => ω * z.1 := contDiff_const.mul contDiff_fst
    refine ContDiffOn.div (ContDiff.contDiffOn ?_) (contDiff_const.mul ct.sin).contDiffOn
      fun z hz => mul_ne_zero two_ne_zero hz
    exact contDiff_const.mul (((((contDiff_snd.norm_sq ℝ).add contDiff_const).mul ct.cos)).sub
      (contDiff_const.mul (contDiff_snd.inner ℝ contDiff_const)))
  · have s0 : sin (ω * t) ≠ 0 := ht
    have n := (hasFDerivAt_id q).norm_sq
    have i := (hasFDerivAt_id q).inner ℝ (hasFDerivAt_const q₀ q)
    refine ((((n.add_const (‖q₀‖ ^ 2)).mul_const (cos (ω * t))).sub
      (i.const_mul 2)).const_mul (m * ω) |>.mul_const (2 * sin (ω * t))⁻¹).congr_fderiv
      (ContinuousLinearMap.ext fun w => ?_)
    simp only [id_eq, ContinuousLinearMap.comp_id, _root_.smul_apply, _root_.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply, fderivInnerCLM_apply, innerSL_apply_apply,
      inner_zero_right, zero_add, inner_smul_left, inner_sub_left, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, RCLike.conj_to_real, real_inner_comm q₀ w]
    field_simp
  · have s0 : sin (ω * t) ≠ 0 := ht
    have l : HasDerivAt (fun s => ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have d := (((l.cos.const_mul (‖q‖ ^ 2 + ‖q₀‖ ^ 2)).sub_const (2 * ⟪q, q₀⟫_ℝ)).const_mul
      (m * ω)).div (l.sin.const_mul 2) (mul_ne_zero two_ne_zero s0)
    have n : ‖cos (ω * t) • q - q₀‖ ^ 2
        = cos (ω * t) ^ 2 * ‖q‖ ^ 2 - 2 * cos (ω * t) * ⟪q, q₀⟫_ℝ + ‖q₀‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left]
      ring
    change deriv (fun s => m * ω * ((‖q‖ ^ 2 + ‖q₀‖ ^ 2) * cos (ω * s) - 2 * ⟪q, q₀⟫_ℝ)
        / (2 * sin (ω * s))) t + ‖(m * ω / sin (ω * t)) • (cos (ω * t) • q - q₀)‖ ^ 2 / (2 * m)
        + m * ω ^ 2 * ‖q‖ ^ 2 / 2 = 0
    rw [HasDerivAt.deriv (f := fun s => m * ω * ((‖q‖ ^ 2 + ‖q₀‖ ^ 2) * cos (ω * s)
        - 2 * ⟪q, q₀⟫_ℝ) / (2 * sin (ω * s))) d,
      show ‖(m * ω / sin (ω * t)) • (cos (ω * t) • q - q₀)‖ ^ 2
          = (m * ω / sin (ω * t)) ^ 2 * ‖cos (ω * t) • q - q₀‖ ^ 2 by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs], n]
    have := hm.ne'
    have c := sin_sq_add_cos_sq (ω * t)
    field_simp
    linear_combination (-(m * ω ^ 2 * ‖q₀‖ ^ 2)) * c

/-- **The time-independent equation**: if `|∇W|² = 2m(E - V)`, then `S = W - E t` solves the
equation of Hamilton and Jacobi. -/
theorem isHamiltonJacobiSolution_stationary {Ω : Set E} {W : E → ℝ} {G : E → E} {e : ℝ}
    (hΩ : IsOpen Ω) (hΩd : Ω ⊆ P.domain) (hW : ContDiffOn ℝ 2 W Ω)
    (hG : ∀ q ∈ Ω, HasFDerivAt W (innerSL ℝ (G q)) q)
    (eik : ∀ q ∈ Ω, ‖G q‖ ^ 2 = 2 * P.mass * (e - P.potential q)) :
    IsHamiltonJacobiSolution (particleHamiltonian P hV) (univ ×ˢ Ω) fun t q => W q - e * t := by
  refine (isHamiltonJacobiSolution_iff P hV (G := fun _ q => G q) (isOpen_univ.prod hΩ)
    ((hW.comp (contDiff_snd.contDiffOn (s := univ ×ˢ Ω)) fun z hz => hz.2).sub
      (contDiff_const.mul contDiff_fst).contDiffOn)
    (fun _ q h => hΩd h.2) (fun _ q h => (hG q h.2).sub_const _)).2 fun t q h => ?_
  have d : HasDerivAt (fun s => W q - e * s) (-e) t := by
    simpa using ((hasDerivAt_id t).const_mul e).const_sub (W q)
  have := P.mass_pos.ne'
  rw [d.deriv, eik q h.2]
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
/-- **The paths cross the surfaces of constant `W` at right angles**: a velocity `∇W/m` is
orthogonal to every tangent vector `w` of the level surface, that is, with `∂_w W = 0`. -/
theorem inner_velocity_eq_zero {W : E → ℝ} {G q w : E} {m : ℝ}
    (hG : HasFDerivAt W (innerSL ℝ G) q) (hw : fderiv ℝ W q w = 0) : ⟪m⁻¹ • G, w⟫_ℝ = 0 := by
  rw [hG.fderiv, innerSL_apply_apply] at hw
  rw [real_inner_smul_left, hw, mul_zero]

end PhysicsMath.ClassicalMechanics
