module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PhysicsMath.Mathematics.HeatKernel
public import PhysicsMath.Mathematics.LorentzianFourier

/-!
# Neutron scattering on a diffusing atom

An atom jumps with the rate `1/τ` from its site of a lattice to one of `n` neighbouring sites
`r + l`, each with the same probability (Chudley and Elliott). The probabilities of the sites obey

`∂ₜP(r) = (1/nτ) ∑_l (P(r - l) - P(r))`.

The intermediate scattering function of the atom, `I(Q,t) = ∑_r P(r,t) e^{iQ·r}`, then obeys
`I' = -Γ(Q) I` with `Γ(Q) = (1/nτ) ∑_l (1 - e^{iQ·l})`, so for neighbours that come in pairs `±l`
the quasi-elastic line is a Lorentzian of the half width `Γ(Q) ≥ 0`. On the cubic lattice with the
spacing `a`, `Γ/|Q|² → a²/6τ` for `Q → 0`: the diffusion constant. For free diffusion, `Γ = DQ²`
for every `Q`.

## Physical assumptions (inputs and approximations)
- The motion of the atom is a random jump process, the jumps take no time, and the neutron sees it
  classically: the correlation of the positions is that of the probabilities (approximations).
- Free diffusion is described by the diffusion equation.
No new postulate.

## Main definitions
- `SolvesJumpEquation τ l P`: the master equation, in `ℓ¹`
- `jumpSolution τ l`: the solution that starts at the origin
- `jumpScattering x Q P t`: `I(Q,t)`
- `jumpRate τ x l Q`: the half width `Γ(Q)`

## Main results
- `solvesJumpEquation_jumpSolution`, `SolvesJumpEquation.eq_jumpSolution`
- `jumpSolution_nonneg`, `tsum_jumpSolution`: the solution is a probability
- `jumpScattering_eq`: **`I(Q,t) = e^{-Γ(Q) t}`**
- `complexJumpRate_eq_ofReal`, `jumpLine`: **the line is a Lorentzian**
- `tendsto_cubicJumpRate_div`: the diffusion constant
- `integral_heatKernel_phase`, `hasDerivAt_heatKernel_prod`: **free diffusion**, `Γ = DQ²`

## Not covered
Correlated jumps, lattices with several sites per cell, the coherent scattering of many atoms.

## References
- C. T. Chudley and R. J. Elliott, *Neutron Scattering from a Liquid on a Jump Diffusion Model*,
  Proc. Phys. Soc. **77**, 353 (1961), doi 10.1088/0370-1328/77/2/319
- L. Van Hove, *Correlations in Space and Time and Born Approximation Scattering in Systems of
  Interacting Particles*, Phys. Rev. **95**, 249 (1954), doi 10.1103/PhysRev.95.249
-/

@[expose] public section

open MeasureTheory Filter Set NormedSpace PhysicsMath.Mathematics
open scoped Topology Matrix

namespace PhysicsMath.CondensedMatter.NeutronScattering

variable {G : Type*} [AddCommGroup G]

/-- Summable families on the sites, with the norm `∑_r |ψ(r)|`. -/
abbrev SiteDistribution (G : Type*) := lp (fun _ : G => ℝ) 1

omit [AddCommGroup G] in
private theorem summable_norm_site (ψ : SiteDistribution G) : Summable fun r => ‖ψ r‖ := by
  have h := (lp.memℓp ψ).summable (p := 1) (by norm_num)
  simpa using h

omit [AddCommGroup G] in
private theorem norm_site (ψ : SiteDistribution G) : ‖ψ‖ = ∑' r, ‖ψ r‖ := by
  rw [lp.norm_eq_tsum_rpow (p := 1) (by norm_num)]
  simp

/-- A displaced distribution is still summable. -/
theorem memℓp_shift (a : G) (ψ : SiteDistribution G) :
    Memℓp (fun r => ψ (r - a)) 1 := by
  refine memℓp_gen (((Equiv.subRight a).summable_iff.2 (summable_norm_site ψ)).congr fun r => ?_)
  simp

/-- The displacement `ψ(r) ↦ ψ(r - a)` of a distribution by `a`. -/
noncomputable def siteShift (a : G) : SiteDistribution G →L[ℝ] SiteDistribution G :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ⟨fun r => ψ (r - a), memℓp_shift a ψ⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun ψ => by
      rw [one_mul, norm_site, norm_site]
      exact ((Equiv.subRight a).tsum_eq fun r => ‖ψ r‖).le

@[simp] theorem siteShift_apply (a : G) (ψ : SiteDistribution G) (r : G) :
    siteShift a ψ r = ψ (r - a) := rfl

variable {n : ℕ} (τ : ℝ) (l : Fin n → G)

/-- The sum of the displacements by the `n` jumps, divided by `n`. -/
noncomputable def jumpAverage : SiteDistribution G →L[ℝ] SiteDistribution G :=
  (n : ℝ)⁻¹ • ∑ i, siteShift (l i)

/-- The generator `(1/nτ) ∑_l (shift by l - 1)` of the jump process. -/
noncomputable def jumpGenerator : SiteDistribution G →L[ℝ] SiteDistribution G :=
  τ⁻¹ • (jumpAverage l - 1)

/-- The generator is that of the master equation. -/
theorem jumpGenerator_apply [NeZero n] (ψ : SiteDistribution G) (r : G) :
    jumpGenerator τ l ψ r = (n * τ)⁻¹ * ∑ i, (ψ (r - l i) - ψ r) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  simp only [jumpGenerator, jumpAverage, smul_apply, sub_apply, one_apply_eq_self,
    FunLike.coe_sum, Finset.sum_apply, siteShift_apply, smul_eq_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv]
  field_simp

/-- **The master equation** of the jump process. -/
def SolvesJumpEquation (P : ℝ → SiteDistribution G) : Prop :=
  ∀ t, HasDerivAt P (jumpGenerator τ l (P t)) t

variable [DecidableEq G]

/-- The solution that starts at the origin, `e^{tL} δ₀`. -/
noncomputable def jumpSolution (t : ℝ) : SiteDistribution G :=
  exp (t • jumpGenerator τ l) (lp.single 1 0 1)

theorem jumpSolution_zero : jumpSolution τ l 0 = lp.single 1 (0 : G) (1 : ℝ) := by
  rw [jumpSolution, zero_smul, exp_zero, one_apply_eq_self]

/-- The solution exists. -/
theorem solvesJumpEquation_jumpSolution : SolvesJumpEquation τ l (jumpSolution τ l) := by
  intro t
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (jumpGenerator τ l) t).clm_apply
    (hasDerivAt_const t (lp.single 1 (0 : G) (1 : ℝ)))
  simp only [map_zero, add_zero] at h
  exact h

/-- The solution is unique. -/
theorem SolvesJumpEquation.eq_jumpSolution {τ : ℝ} {l : Fin n → G}
    {P : ℝ → SiteDistribution G} (hP : SolvesJumpEquation τ l P)
    (h0 : P 0 = lp.single 1 0 1) : P = jumpSolution τ l := by
  let : NormedAlgebra ℚ (SiteDistribution G →L[ℝ] SiteDistribution G) :=
    .restrictScalars ℚ ℝ _
  set L := jumpGenerator τ l with hL
  have h : ∀ t, HasDerivAt (fun s => exp (s • -L) (P s)) 0 t := by
    intro t
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-L) t).clm_apply (hP t)
    rw [← hL, mul_apply_eq_comp, neg_apply, map_neg, neg_add_cancel] at h
    exact h
  funext t
  have hc := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv)
    t 0
  rw [zero_smul, exp_zero, one_apply_eq_self, h0] at hc
  have hinv : exp (t • L) * exp (t • -L) = 1 := by
    have hc : Commute (t • L) (t • -L) := ((Commute.refl L).neg_right.smul_left t).smul_right t
    rw [← exp_add_of_commute hc, smul_neg, add_neg_cancel, exp_zero]
  have h2 := congrArg (⇑(exp (t • L))) hc
  rwa [← mul_apply_eq_comp, hinv, one_apply_eq_self] at h2

private theorem pow_jumpAverage_single_nonneg (k : ℕ) (r : G) :
    0 ≤ (jumpAverage l ^ k) (lp.single 1 0 1) r := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero, one_apply_eq_self, lp.single_apply, Pi.single_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    simp only [jumpAverage, smul_apply, FunLike.coe_sum, Finset.sum_apply, siteShift_apply,
      smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ => ih _)

/-- The probabilities are not negative. -/
theorem jumpSolution_nonneg {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) (r : G) :
    0 ≤ jumpSolution τ l t r := by
  let : NormedAlgebra ℚ (SiteDistribution G →L[ℝ] SiteDistribution G) :=
    .restrictScalars ℚ ℝ _
  set A := jumpAverage l with hA
  have hsplit : t • jumpGenerator τ l = (t / τ) • A + algebraMap ℝ _ (-(t / τ)) := by
    rw [jumpGenerator, Algebra.algebraMap_eq_smul_one, neg_smul, ← sub_eq_add_neg, ← smul_sub,
      smul_smul, div_eq_mul_inv]
  have hc : Commute ((t / τ) • A) (algebraMap ℝ (SiteDistribution G →L[ℝ] SiteDistribution G)
      (-(t / τ))) := (Algebra.commutes _ _).symm
  rw [jumpSolution, hsplit, exp_add_of_commute hc, ← algebraMap_exp_comm,
    ← Algebra.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    smul_apply, FunLike.coe_smul, Pi.smul_apply, ← Real.exp_eq_exp_ℝ, smul_eq_mul]
  refine mul_nonneg (Real.exp_pos _).le ?_
  have h := ((exp_series_hasSum_exp' (𝕂 := ℝ) ((t / τ) • A)).mapL
    ((lp.evalCLM ℝ (fun _ : G => ℝ) 1 r).comp
      (ContinuousLinearMap.apply ℝ (SiteDistribution G) (lp.single 1 0 1))))
  refine h.nonneg fun k => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_pow,
    map_smul, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (mul_nonneg (pow_nonneg (div_nonneg ht hτ.le) _) (pow_jumpAverage_single_nonneg l k r))

omit [DecidableEq G]

/-! ### The intermediate scattering function -/

variable (x : G →+ (Fin 3 → ℝ)) (Q : Fin 3 → ℝ)

/-- The phase `e^{iQ·x(r)}` of the site `r`. -/
noncomputable def sitePhase (r : G) : ℂ := Complex.exp ((Q ⬝ᵥ x r : ℝ) * Complex.I)

private theorem summable_phase (ψ : SiteDistribution G) :
    Summable fun r => ψ r • sitePhase x Q r :=
  Summable.of_norm <| (summable_norm_site ψ).congr fun r => by
    rw [norm_smul, sitePhase, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- `ψ ↦ ∑_r ψ(r) e^{iQ·r}` as a continuous linear map. -/
noncomputable def phaseSum : SiteDistribution G →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ∑' r, ψ r • sitePhase x Q r
      map_add' := fun ψ φ => by
        simp only [FunLike.coe_add, Pi.add_apply, add_smul]
        exact (summable_phase x Q ψ).tsum_add (summable_phase x Q φ)
      map_smul' := fun c ψ => by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (summable_phase x Q ψ).tsum_const_smul c }
    1 fun ψ => by
      have h : ∀ r, ‖ψ r • sitePhase x Q r‖ = ‖ψ r‖ := fun r => by
        rw [norm_smul, sitePhase, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [one_mul, norm_site]
      exact (norm_tsum_le_tsum_norm ((summable_norm_site ψ).congr fun r => (h r).symm)).trans_eq
        (tsum_congr h)

/-- **The intermediate scattering function** `I(Q,t) = ∑_r P(r,t) e^{iQ·r}`. -/
noncomputable def jumpScattering (P : ℝ → SiteDistribution G) (t : ℝ) : ℂ :=
  ∑' r, P t r • sitePhase x Q r

/-- The complex rate `(1/nτ) ∑_l (1 - e^{iQ·l})`. -/
noncomputable def complexJumpRate : ℂ :=
  (n * τ : ℝ)⁻¹ * ∑ i, (1 - sitePhase x Q (l i))

/-- **The half width** `Γ(Q) = (1/nτ) ∑_l (1 - cos Q·l)` of the quasi-elastic line. -/
noncomputable def jumpRate : ℝ := (n * τ)⁻¹ * ∑ i, (1 - Real.cos (Q ⬝ᵥ x (l i)))

private theorem phaseSum_shift (a : G) (ψ : SiteDistribution G) :
    phaseSum x Q (siteShift a ψ) = sitePhase x Q a * phaseSum x Q ψ := by
  change ∑' r, ψ (r - a) • sitePhase x Q r = sitePhase x Q a * ∑' r, ψ r • sitePhase x Q r
  rw [← (Equiv.addRight a).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun r => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, sitePhase, map_add, dotProduct_add,
    Complex.ofReal_add, add_mul, Complex.exp_add, mul_smul_comm]
  rw [mul_comm (Complex.exp _)]

private theorem phaseSum_generator [NeZero n] (ψ : SiteDistribution G) :
    phaseSum x Q (jumpGenerator τ l ψ) = -complexJumpRate τ l x Q * phaseSum x Q ψ := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  simp only [jumpGenerator, jumpAverage, smul_apply, sub_apply, one_apply_eq_self,
    FunLike.coe_sum, Finset.sum_apply, map_smul, map_sub, map_sum, phaseSum_shift, complexJumpRate,
    ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Complex.real_smul]
  push_cast
  rw [mul_inv]
  field_simp
  ring

/-- `I(Q,t)` of a solution of the master equation obeys `I' = -Γ(Q) I`. -/
theorem SolvesJumpEquation.hasDerivAt_jumpScattering [NeZero n] {τ : ℝ} {l : Fin n → G}
    {P : ℝ → SiteDistribution G} (hP : SolvesJumpEquation τ l P) (t : ℝ) :
    HasDerivAt (jumpScattering x Q P) (-complexJumpRate τ l x Q * jumpScattering x Q P t) t := by
  have h := (phaseSum x Q).hasFDerivAt.comp_hasDerivAt t (hP t)
  rw [phaseSum_generator] at h
  exact h

/-- **The intermediate scattering function** of an atom that starts at the origin is
`e^{-Γ(Q) t}`. -/
theorem jumpScattering_eq [DecidableEq G] [NeZero n] {τ : ℝ} {l : Fin n → G}
    {P : ℝ → SiteDistribution G} (hP : SolvesJumpEquation τ l P) (h0 : P 0 = lp.single 1 0 1)
    (t : ℝ) : jumpScattering x Q P t = Complex.exp (-complexJumpRate τ l x Q * t) := by
  set c := complexJumpRate τ l x Q with hc
  have h : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => Complex.exp (c * s) * jumpScattering x Q P s) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => Complex.exp (c * s)) (Complex.exp (c * s) * c) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.const_mul c).cexp
    refine (h1.mul (hP.hasDerivAt_jumpScattering x Q s)).congr_deriv ?_
    rw [← hc]
    ring
  have hs := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv)
    t 0
  have hI : jumpScattering x Q P 0 = 1 := by
    rw [jumpScattering, h0, tsum_eq_single 0 fun r hr => by
      rw [lp.single_apply_ne 1 (0 : G) _ hr, zero_smul]]
    rw [lp.single_apply_self, one_smul, sitePhase, map_zero, dotProduct_zero,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hI] at hs
  have hne := Complex.exp_ne_zero (c * t)
  rw [neg_mul, Complex.exp_neg]
  exact eq_inv_of_mul_eq_one_right hs

/-- The probabilities add up to one. -/
theorem tsum_jumpSolution [DecidableEq G] [NeZero n] (t : ℝ) :
    ∑' r, jumpSolution τ l t r = 1 := by
  have h := jumpScattering_eq (0 : G →+ (Fin 3 → ℝ)) 0 (solvesJumpEquation_jumpSolution τ l)
    (jumpSolution_zero τ l) t
  simp only [jumpScattering, complexJumpRate, sitePhase, zero_dotProduct, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, sub_self, Finset.sum_const_zero, mul_zero, neg_zero,
    Complex.real_smul, mul_one] at h
  exact_mod_cast h

/-- For jumps that come in pairs `±l` the rate is real, `Γ(Q) = (1/nτ) ∑_l (1 - cos Q·l)`. -/
theorem complexJumpRate_eq_ofReal {σ : Equiv.Perm (Fin n)} (hσ : ∀ i, x (l (σ i)) = -x (l i)) :
    complexJumpRate τ l x Q = jumpRate τ l x Q := by
  have hs : ∑ i, Real.sin (Q ⬝ᵥ x (l i)) = 0 := by
    have h := Equiv.sum_comp σ fun i => Real.sin (Q ⬝ᵥ x (l i))
    simp only [hσ, dotProduct_neg, Real.sin_neg, Finset.sum_neg_distrib] at h
    linarith
  have h : ∑ i, (1 - sitePhase x Q (l i))
      = ((∑ i, (1 - Real.cos (Q ⬝ᵥ x (l i))) : ℝ) : ℂ)
        - ((∑ i, Real.sin (Q ⬝ᵥ x (l i)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sitePhase, Complex.exp_mul_I]
    ring
  rw [complexJumpRate, jumpRate, h, hs, Complex.ofReal_zero, zero_mul, sub_zero]
  push_cast
  rfl

theorem jumpRate_nonneg {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ jumpRate τ l x Q :=
  mul_nonneg (inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) hτ))
    (Finset.sum_nonneg fun _ _ => sub_nonneg.2 (Real.cos_le_one _))

/-- **The quasi-elastic line is a Lorentzian**: the Fourier transform of `e^{-Γ|t|}`, which is
`I(Q,|t|)`, is `2Γ/(Γ² + ω²)`. -/
theorem jumpLine [DecidableEq G] [NeZero n] {τ : ℝ} {l : Fin n → G}
    {P : ℝ → SiteDistribution G} (hP : SolvesJumpEquation τ l P) (h0 : P 0 = lp.single 1 0 1)
    {σ : Equiv.Perm (Fin n)} (hσ : ∀ i, x (l (σ i)) = -x (l i)) (hΓ : 0 < jumpRate τ l x Q)
    (ω : ℝ) :
    ∫ t : ℝ, jumpScattering x Q P |t| * Complex.exp ((ω * t : ℝ) * Complex.I)
      = (2 * jumpRate τ l x Q / (jumpRate τ l x Q ^ 2 + ω ^ 2) : ℝ) := by
  set Γ := jumpRate τ l x Q with hΓdef
  set f : ℝ → ℝ := fun t => Real.exp (-(Γ * |t|)) with hf
  have hfi : Integrable f := by
    refine Integrable.of_integral_ne_zero ?_
    have h := integral_exp_neg_mul_abs_mul_cos hΓ 0
    simp only [zero_mul, Real.cos_zero, mul_one] at h
    rw [h]
    exact (div_pos (mul_pos two_pos hΓ) (add_pos_of_pos_of_nonneg (pow_pos hΓ 2)
      (sq_nonneg _))).ne'
  have hb : ∀ g : ℝ → ℝ, Continuous g → (∀ t, |g t| ≤ 1) → Integrable fun t => f t * g t :=
    fun g hg h1 => hfi.mul_bdd (c := 1) hg.aestronglyMeasurable (ae_of_all _ h1)
  have hc := hb (fun t => Real.cos (ω * t)) (by fun_prop) fun t => Real.abs_cos_le_one _
  have hs := hb (fun t => Real.sin (ω * t)) (by fun_prop) fun t => Real.abs_sin_le_one _
  have hs0 : ∫ t, f t * Real.sin (ω * t) = 0 := by
    have h := integral_neg_eq_self (fun t => f t * Real.sin (ω * t)) volume
    simp only [hf, abs_neg, mul_neg, Real.sin_neg, integral_neg] at h
    simp only [hf]
    linarith
  have h : ∀ t : ℝ, jumpScattering x Q P |t| * Complex.exp ((ω * t : ℝ) * Complex.I)
      = ((f t * Real.cos (ω * t) : ℝ) : ℂ)
        + ((f t * Real.sin (ω * t) : ℝ) : ℂ) * Complex.I := by
    intro t
    rw [jumpScattering_eq x Q hP h0, complexJumpRate_eq_ofReal τ l x Q hσ, ← hΓdef,
      Complex.exp_mul_I ((ω * t : ℝ) : ℂ), hf]
    push_cast
    ring_nf
  simp only [h]
  rw [integral_add hc.ofReal (hs.ofReal.mul_const _), integral_mul_const,
    integral_complex_ofReal, integral_complex_ofReal, hs0, Complex.ofReal_zero, zero_mul,
    add_zero, integral_exp_neg_mul_abs_mul_cos hΓ]

/-! ### The cubic lattice -/

/-- The six neighbours `±eᵢ` of a site of the cubic lattice `ℤ³`. -/
def cubicJump : Fin 6 → Fin 3 → ℤ :=
  ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, -Pi.single 0 1, -Pi.single 1 1,
    -Pi.single 2 1]

/-- The position `a r` of the site `r` of the cubic lattice with the spacing `a`. -/
def cubicPosition (a : ℝ) : (Fin 3 → ℤ) →+ (Fin 3 → ℝ) where
  toFun r i := a * r i
  map_zero' := by
    funext i
    simp
  map_add' r s := by
    funext i
    simp [mul_add]

/-- The neighbours of the cubic lattice come in pairs. -/
theorem cubicPosition_cubicJump_neg (a : ℝ) (i : Fin 6) :
    cubicPosition a (cubicJump ((finRotate 6 ^ 3) i)) = -cubicPosition a (cubicJump i) := by
  have h : ∀ i : Fin 6, cubicJump ((finRotate 6 ^ 3) i) = -cubicJump i := by
    intro i
    have h3 : ∀ j : Fin 6, (finRotate 6 ^ 3) j = j + 3 := by decide
    rw [h3]
    fin_cases i <;> simp [cubicJump, show (3 : Fin 6) + 3 = 0 from rfl,
      show (4 : Fin 6) + 3 = 1 from rfl, show (5 : Fin 6) + 3 = 2 from rfl]
  rw [h, map_neg]

/-- The half width on the cubic lattice. -/
theorem cubicJumpRate_eq (τ a : ℝ) (Q : Fin 3 → ℝ) :
    jumpRate τ cubicJump (cubicPosition a) Q = (3 * τ)⁻¹ * ∑ i, (1 - Real.cos (a * Q i)) := by
  have h : ∀ j : Fin 3, Q ⬝ᵥ cubicPosition a (Pi.single j 1) = a * Q j := by
    intro j
    have e : cubicPosition a (Pi.single j 1) = Pi.single j a := by
      funext i
      change a * ((Pi.single j 1 : Fin 3 → ℤ) i : ℝ) = (Pi.single j a : Fin 3 → ℝ) i
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij]
    rw [e, dotProduct_single, mul_comm]
  simp only [jumpRate, cubicJump, Fin.sum_univ_six, Fin.sum_univ_three, Matrix.cons_val, map_neg,
    dotProduct_neg, Real.cos_neg, h, Nat.cast_ofNat]
  ring

/-- **The diffusion constant** of the jumps on a cubic lattice: `Γ(Q)/|Q|² → a²/6τ` for
`Q → 0`. -/
theorem tendsto_cubicJumpRate_div (τ a : ℝ) :
    Tendsto (fun Q => jumpRate τ cubicJump (cubicPosition a) Q / (Q ⬝ᵥ Q)) (𝓝[≠] 0)
      (𝓝 (a ^ 2 / (6 * τ))) := by
  set C : ℝ := |(3 * τ)⁻¹| * (a ^ 4 * (5 / 96)) with hC
  have hq : Tendsto (fun Q : Fin 3 → ℝ => Q ⬝ᵥ Q) (𝓝[≠] 0) (𝓝 0) := by
    have h : Continuous fun Q : Fin 3 → ℝ => Q ⬝ᵥ Q := by
      unfold dotProduct
      fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ Q : Fin 3 → ℝ in 𝓝[≠] 0, ∀ i, |a * Q i| ≤ 1 := by
    refine nhdsWithin_le_nhds (eventually_all.2 fun i => ?_)
    have h : Tendsto (fun Q : Fin 3 → ℝ => |a * Q i|) (𝓝 0) (𝓝 |a * 0|) :=
      (((continuous_apply i).tendsto 0).const_mul a).abs
    rw [mul_zero, abs_zero] at h
    exact h.eventually_le_const one_pos
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (a := fun Q => C * (Q ⬝ᵥ Q)) ?_ (by simpa using hq.const_mul C)
  filter_upwards [hsmall, self_mem_nhdsWithin] with Q hQ hQ0
  have hpos : 0 < Q ⬝ᵥ Q :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (Q i))
      fun h => hQ0 (dotProduct_self_eq_zero.1 h.symm)
  have hb : ∀ i, |1 - Real.cos (a * Q i) - (a * Q i) ^ 2 / 2| ≤ a ^ 4 * (5 / 96) * Q i ^ 4 := by
    intro i
    have h := Real.cos_bound (hQ i)
    rw [← abs_neg]
    refine le_of_eq_of_le (by congr 1; ring) (h.trans_eq ?_)
    rw [pow_abs, abs_of_nonneg (Even.pow_nonneg (by decide) _)]
    ring
  have h4 : ∑ i, Q i ^ 4 ≤ (Q ⬝ᵥ Q) ^ 2 := by
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => Q i ^ 2)
      fun i _ => sq_nonneg _
    simp only [dotProduct, ← sq]
    simpa only [← pow_mul] using h
  have e : jumpRate τ cubicJump (cubicPosition a) Q / (Q ⬝ᵥ Q) - a ^ 2 / (6 * τ)
      = (3 * τ)⁻¹ * (∑ i, (1 - Real.cos (a * Q i) - (a * Q i) ^ 2 / 2)) / (Q ⬝ᵥ Q) := by
    have h : ∑ i, (1 - Real.cos (a * Q i) - (a * Q i) ^ 2 / 2)
        = (∑ i, (1 - Real.cos (a * Q i))) - a ^ 2 / 2 * (Q ⬝ᵥ Q) := by
      rw [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [cubicJumpRate_eq, h]
    have := hpos.ne'
    field_simp
    ring
  rw [e, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hpos, div_le_iff₀ hpos, hC,
    mul_assoc, mul_assoc, ← sq]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |∑ i, (1 - Real.cos (a * Q i) - (a * Q i) ^ 2 / 2)|
      ≤ ∑ i, a ^ 4 * (5 / 96) * Q i ^ 4 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hb i)
    _ ≤ a ^ 4 * (5 / 96) * (Q ⬝ᵥ Q) ^ 2 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left h4 (mul_nonneg (Even.pow_nonneg (by decide) _)
          (by norm_num))

/-! ### Free diffusion -/

/-- The density `∏ᵢ p(xᵢ, t)` of a freely diffusing particle that starts at the origin solves the
diffusion equation `∂ₜρ = DΔρ`; here `Δρ` is the sum of the second derivatives of the factors. -/
theorem hasDerivAt_heatKernel_prod {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (y : Fin 3 → ℝ) :
    HasDerivAt (fun s => ∏ i, heatKernel D s (y i))
      (D * ∑ i, heatKernelDeriv₂ D t (y i) * ∏ j ∈ Finset.univ.erase i, heatKernel D t (y j))
      t := by
  refine (HasDerivAt.fun_finsetProd (u := Finset.univ)
    fun i _ => hasDerivAt_heatKernel_time hD ht (y i)).congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  ring

/-- **Free diffusion**: `I(Q,t) = e^{-DQ²t}`, so `Γ(Q) = DQ²` for every `Q`. -/
theorem integral_heatKernel_phase {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (Q : Fin 3 → ℝ) :
    ∫ y : Fin 3 → ℝ, ((∏ i, heatKernel D t (y i) : ℝ) : ℂ)
        * Complex.exp ((Q ⬝ᵥ y : ℝ) * Complex.I)
      = Real.exp (-(D * (Q ⬝ᵥ Q) * t)) := by
  have hDt : 0 < 2 * D * t := mul_pos (mul_pos two_pos hD) ht
  set v := (2 * D * t).toNNReal with hv
  have hv0 : v ≠ 0 := (Real.toNNReal_pos.2 hDt).ne'
  have hvr : ((v : ℝ) : ℂ) = 2 * D * t := by
    rw [hv, Real.coe_toNNReal _ hDt.le]
    push_cast
    rfl
  have h1 : ∀ q : ℝ, ∫ y : ℝ, (heatKernel D t y : ℂ) * Complex.exp ((q * y : ℝ) * Complex.I)
      = Real.exp (-(D * q ^ 2 * t)) := by
    intro q
    have h := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := v) q
    rw [MeasureTheory.charFun_apply_real,
      ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv0] at h
    have e : ∀ y : ℝ, (heatKernel D t y : ℂ) * Complex.exp ((q * y : ℝ) * Complex.I)
        = ProbabilityTheory.gaussianPDFReal 0 v y • Complex.exp (q * y * Complex.I) := by
      intro y
      rw [heatKernel_eq_gaussianPDFReal (mul_pos hD ht).le, ← hv, Complex.real_smul,
        Complex.ofReal_mul]
    simp only [e]
    rw [h, Complex.ofReal_exp]
    congr 1
    rw [hvr]
    push_cast
    ring
  have h2 : ∀ y : Fin 3 → ℝ, ((∏ i, heatKernel D t (y i) : ℝ) : ℂ)
        * Complex.exp ((Q ⬝ᵥ y : ℝ) * Complex.I)
      = ∏ i, (heatKernel D t (y i) : ℂ) * Complex.exp ((Q i * y i : ℝ) * Complex.I) := by
    intro y
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, Complex.ofReal_prod, dotProduct,
      Complex.ofReal_sum, Finset.sum_mul]
  simp only [h2]
  rw [integral_fintype_prod_volume_eq_prod
    (fun (i : Fin 3) (y : ℝ) => (heatKernel D t y : ℂ) * Complex.exp ((Q i * y : ℝ) * Complex.I))]
  simp only [h1]
  rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  congr 3
  exact Finset.sum_congr rfl fun i _ => by ring

end PhysicsMath.CondensedMatter.NeutronScattering
