module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import PhysicsMath.ParticlePhysics.ChiralSymmetry.NonlinearModel
public import PhysicsMath.ParticlePhysics.ChiralSymmetry.PionQuartic

/-!
# Weinberg's scattering of pions at low energy

The quartic term `(π·∂π)²/(2f²) - m²(π²)²/(8f²)` of the nonlinear sigma model gives for momenta
with `p_a + p_b + p_c + p_d = 0` the amplitude
`δ_ab δ_cd A(s) + δ_ac δ_bd A(t) + δ_ad δ_bc A(u)` with `A(s) = (s - m²)/f²`.
The amplitude of the field `π (1 + α π²/f²)` is the same on the mass shell. At threshold the
amplitudes of isospin 0 and 2 are `7m²/f²` and `-2m²/f²`, and the scattering lengths
`a = T/(32πm)` are `7m/(32πf²)` and `-m/(16πf²)`.

**Signs.** Here a positive amplitude and a positive scattering length mean attraction. The
scattering length of `QuantumMechanics/PotentialScattering` has the opposite sign.

## Physical assumptions
The Lagrangian of `NonlinearModel.lean` is an input. **Tree level** is an approximation: the
amplitude is computed by the rule of `QuarticAmplitude.lean`. The normalization `a = T/(32πm)`
of the scattering length of identical particles is an input.

## Main definitions
- `weinbergQuartic f m`: the quartic term; `redefinitionQuartic α f m`: its change under a change
  of the field
- `pipiAmplitude f m p a`, `weinbergA f m s`
- `redefinedPion α f p`, `redefinedPionDeriv α f p dp`
- `scatteringLength m T`

## Main results
- `pipiAmplitude_eq`: **Weinberg's amplitude**
- `sigmaLagrangian_redefined`, `quarticAmplitude_redefinitionQuartic`: the amplitude does not
  depend on the choice of the field
- `mandelstam_sum`, `adler_zero`, `pipiAmplitude_smul_of_massless`
- `sum_isospinSum_mul`: the channels of isospin 0, 1 and 2
- `isospin_amplitudes_threshold`, `scatteringLength_zero`, `scatteringLength_two`,
  `two_mul_scatteringLength_zero_add`

## Not covered
Loops and unitarity corrections.

## References
- S. Weinberg, *Pion Scattering Lengths*, Phys. Rev. Lett. 17, 616 (1966)
- S. L. Adler, *Consistency Conditions on the Strong Interactions Implied by a Partially Conserved
  Axial-Vector Current*, Phys. Rev. 137, B1022 (1965)
- S. Coleman, J. Wess, B. Zumino, *Structure of Phenomenological Lagrangians. I*,
  Phys. Rev. 177, 2239 (1969)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ChiralSymmetry

open Complex Filter Asymptotics Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped Topology Real

/-- The jet of real fields. -/
def realJet (p : Fin 3 → ℝ) (dp : Fin 4 → Fin 3 → ℝ) : FieldJet 3 :=
  (fun a => p a, fun μ a => dp μ a)

/-! ### The amplitude -/

/-- The quartic term `(π·∂π)²/(2f²) - m²(π²)²/(8f²)`. -/
noncomputable def weinbergQuartic (f m : ℝ) : (Fin 4 → FieldJet 3) →ₘₗ[ℂ] ℂ :=
  ((2 * f ^ 2 : ℂ)⁻¹) • pionDerivCurrent + (-(m ^ 2 / (8 * f ^ 2)) : ℂ) • pionQuartic

/-- The quartic form is the quartic part of the Lagrangian. -/
theorem weinbergQuartic_diagonal (f m : ℝ) (p : Fin 3 → ℝ) (dp : Fin 4 → Fin 3 → ℝ) :
    weinbergQuartic f m (fun _ => realJet p dp) = quarticLagrangian f m p dp := by
  rw [weinbergQuartic, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    pionDerivCurrent_diagonal, pionQuartic_diagonal, quarticLagrangian, minkowski_eq_sum]
  simp only [realJet, pionCurrent, smul_eq_mul, Fin.sum_univ_three, Fin.sum_univ_four]
  push_cast
  ring

/-- **The tree amplitude** of two pions of isospins `a_0, a_1` going into two of isospins
`a_2, a_3`, with all momenta `p` incoming. -/
noncomputable def pipiAmplitude (f m : ℝ) (p : Fin 4 → FourVector) (a : Fin 4 → Fin 3) : ℂ :=
  quarticAmplitude (weinbergQuartic f m) (pionWaves p a)

/-- `A(s) = (s - m²)/f²`. -/
noncomputable def weinbergA (f m s : ℝ) : ℝ := (s - m ^ 2) / f ^ 2

private theorem minkowski_add_add_of_sum_eq_zero {q r u v : FourVector} (h : q + r + u + v = 0) :
    minkowski (q + r) (u + v) = -minkowski (q + r) (q + r) := by
  have e : u + v = -(q + r) := eq_neg_of_add_eq_zero_right (by rw [← h]; abel)
  rw [e, map_neg]

/-- **Weinberg's amplitude**: for momenta with `p_0 + p_1 + p_2 + p_3 = 0`, on the mass shell or
not, `δ_ab δ_cd A(s) + δ_ac δ_bd A(t) + δ_ad δ_bc A(u)` with `A(s) = (s - m²)/f²`. -/
theorem pipiAmplitude_eq (f m : ℝ) {p : Fin 4 → FourVector} (hp : p 0 + p 1 + p 2 + p 3 = 0)
    (a : Fin 4 → Fin 3) :
    pipiAmplitude f m p a = isospinSum a (weinbergA f m (mandelstamS p))
      (weinbergA f m (mandelstamT p)) (weinbergA f m (mandelstamU p)) := by
  have hs := minkowski_add_add_of_sum_eq_zero hp
  have ht := minkowski_add_add_of_sum_eq_zero (q := p 0) (r := p 2) (u := p 1) (v := p 3)
    (by rw [← hp]; abel)
  have hu := minkowski_add_add_of_sum_eq_zero (q := p 0) (r := p 3) (u := p 1) (v := p 2)
    (by rw [← hp]; abel)
  rw [pipiAmplitude, weinbergQuartic, quarticAmplitude_add, quarticAmplitude_smul,
    quarticAmplitude_smul, quarticAmplitude_pionDerivCurrent, quarticAmplitude_pionQuartic,
    mul_isospinSum, mul_isospinSum, isospinSum_add, hs, ht, hu]
  simp only [weinbergA, mandelstamS, mandelstamT, mandelstamU]
  push_cast
  congr 1 <;> ring

/-! ### The kinematics -/

/-- `s + t + u = 4m²` for four momenta on the mass shell with vanishing sum. -/
theorem mandelstam_sum {m : ℝ} {p : Fin 4 → FourVector} (hp : p 0 + p 1 + p 2 + p 3 = 0)
    (hm : ∀ n, minkowski (p n) (p n) = m ^ 2) :
    mandelstamS p + mandelstamT p + mandelstamU p = 4 * m ^ 2 := by
  have e : p 3 = -(p 0 + p 1 + p 2) := eq_neg_of_add_eq_zero_right hp
  have h3 := hm 3
  rw [e] at h3
  simp only [map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply, hm 0, hm 1,
    hm 2, minkowski_comm (p 1) (p 0), minkowski_comm (p 2) (p 0),
    minkowski_comm (p 2) (p 1)] at h3
  simp only [mandelstamS, mandelstamT, mandelstamU, e, map_add, map_neg, LinearMap.add_apply,
    LinearMap.neg_apply, neg_add_rev, hm 0, hm 1, hm 2, minkowski_comm (p 1) (p 0),
    minkowski_comm (p 2) (p 0), minkowski_comm (p 2) (p 1)]
  linear_combination h3

/-- **Adler's zero**: if the momentum of one pion vanishes, so that it is off the mass shell, and
the others are on the mass shell, the amplitude vanishes. -/
theorem adler_zero (f m : ℝ) {p : Fin 4 → FourVector} (hp : p 0 + p 1 + p 2 + p 3 = 0)
    {n : Fin 4} (hn : p n = 0) (hm : ∀ k ≠ n, minkowski (p k) (p k) = m ^ 2)
    (a : Fin 4 → Fin 3) : pipiAmplitude f m p a = 0 := by
  have key : ∀ {q r u v : FourVector}, q + r + u + v = 0 → q = 0 →
      minkowski u u = m ^ 2 → minkowski v v = m ^ 2 → minkowski r r = m ^ 2 →
      minkowski (q + r) (q + r) = m ^ 2 ∧ minkowski (q + u) (q + u) = m ^ 2
        ∧ minkowski (q + v) (q + v) = m ^ 2 := by
    intro q r u v _ hq hu hv hr
    simp [hq, hr, hu, hv]
  have h : mandelstamS p = m ^ 2 ∧ mandelstamT p = m ^ 2 ∧ mandelstamU p = m ^ 2 := by
    unfold mandelstamS mandelstamT mandelstamU
    fin_cases n
    · exact key hp hn (hm 2 (by decide)) (hm 3 (by decide)) (hm 1 (by decide))
    · have k := key (q := p 1) (r := p 0) (u := p 3) (v := p 2) (by rw [← hp]; abel) hn
        (hm 3 (by decide)) (hm 2 (by decide)) (hm 0 (by decide))
      rw [add_comm (p 1) (p 0)] at k
      refine ⟨k.1, ?_, ?_⟩
      · rw [show p 0 + p 2 = -(p 1 + p 3) from eq_neg_of_add_eq_zero_left (by rw [← hp]; abel)]
        simpa only [map_neg, LinearMap.neg_apply, neg_neg] using k.2.1
      · rw [show p 0 + p 3 = -(p 1 + p 2) from eq_neg_of_add_eq_zero_left (by rw [← hp]; abel)]
        simpa only [map_neg, LinearMap.neg_apply, neg_neg] using k.2.2
    · have k := key (q := p 2) (r := p 3) (u := p 0) (v := p 1) (by rw [← hp]; abel) hn
        (hm 0 (by decide)) (hm 1 (by decide)) (hm 3 (by decide))
      refine ⟨?_, ?_, ?_⟩
      · rw [show p 0 + p 1 = -(p 2 + p 3) from eq_neg_of_add_eq_zero_left (by rw [← hp]; abel)]
        simpa only [map_neg, LinearMap.neg_apply, neg_neg] using k.1
      · rw [add_comm (p 0)]
        exact k.2.1
      · rw [show p 0 + p 3 = -(p 2 + p 1) from eq_neg_of_add_eq_zero_left (by rw [← hp]; abel)]
        simpa only [map_neg, LinearMap.neg_apply, neg_neg] using k.2.2
    · have k := key (q := p 3) (r := p 2) (u := p 1) (v := p 0) (by rw [← hp]; abel) hn
        (hm 1 (by decide)) (hm 0 (by decide)) (hm 2 (by decide))
      refine ⟨?_, ?_, ?_⟩
      · rw [show p 0 + p 1 = -(p 3 + p 2) from eq_neg_of_add_eq_zero_left (by rw [← hp]; abel)]
        simpa only [map_neg, LinearMap.neg_apply, neg_neg] using k.1
      · rw [show p 0 + p 2 = -(p 3 + p 1) from eq_neg_of_add_eq_zero_left (by rw [← hp]; abel)]
        simpa only [map_neg, LinearMap.neg_apply, neg_neg] using k.2.1
      · rw [add_comm (p 0)]
        exact k.2.2
  rw [pipiAmplitude_eq f m hp, h.1, h.2.1, h.2.2, weinbergA, sub_self, zero_div, ofReal_zero]
  simp [isospinSum]

/-- **Massless pions do not interact at low energy**: for `m = 0` the amplitude is quadratic in
the momenta. -/
theorem pipiAmplitude_smul_of_massless (f ε : ℝ) {p : Fin 4 → FourVector}
    (hp : p 0 + p 1 + p 2 + p 3 = 0) (a : Fin 4 → Fin 3) :
    pipiAmplitude f 0 (ε • p) a = (ε : ℂ) ^ 2 * pipiAmplitude f 0 p a := by
  have hp' : (ε • p) 0 + (ε • p) 1 + (ε • p) 2 + (ε • p) 3 = 0 := by
    simp only [Pi.smul_apply, ← smul_add, hp, smul_zero]
  have h : ∀ q r : Fin 4,
      weinbergA f 0 (minkowski ((ε • p) q + (ε • p) r) ((ε • p) q + (ε • p) r))
        = ε ^ 2 * weinbergA f 0 (minkowski (p q + p r) (p q + p r)) := by
    intro q r
    simp only [weinbergA, Pi.smul_apply, ← smul_add, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [pipiAmplitude_eq f 0 hp', pipiAmplitude_eq f 0 hp, mul_isospinSum]
  simp only [mandelstamS, mandelstamT, mandelstamU, h, ofReal_mul, ofReal_pow]

/-! ### The choice of the field -/

/-- The new field `π (1 + α π²/f²)`. -/
noncomputable def redefinedPion (α f : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a => p a * (1 + α * (∑ b, p b ^ 2) / f ^ 2)

/-- The derivatives of the new field. -/
noncomputable def redefinedPionDeriv (α f : ℝ) (p : Fin 3 → ℝ) (dp : Fin 4 → Fin 3 → ℝ) :
    Fin 4 → Fin 3 → ℝ :=
  fun μ a => dp μ a * (1 + α * (∑ b, p b ^ 2) / f ^ 2)
    + p a * (α * (2 * ∑ b, p b * dp μ b) / f ^ 2)

/-- `redefinedPionDeriv` is the derivative of the new field. -/
theorem partialDeriv_redefinedPion (α f : ℝ) {φ : FourVector → Fin 3 → ℝ} {x : FourVector}
    (hφ : DifferentiableAt ℝ φ x) (μ : Fin 4) (a : Fin 3) :
    partialDeriv μ (fun y => redefinedPion α f (φ y) a) x
      = redefinedPionDeriv α f (φ x) (fun ν => partialDeriv ν φ x) μ a := by
  have ha : ∀ a, HasFDerivAt (fun y => φ y a)
      ((ContinuousLinearMap.proj a).comp (fderiv ℝ φ x)) x := fun a =>
    hasFDerivAt_pi'.1 hφ.hasFDerivAt a
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun b _ => (ha b).pow 2
  have h : HasFDerivAt (fun y => φ y a * (1 + α * (∑ b, φ y b ^ 2) * (f ^ 2)⁻¹)) _ x :=
    (ha a).mul (((hsum.const_mul α).mul_const (f ^ 2)⁻¹).const_add 1)
  have e : (fun y => redefinedPion α f (φ y) a)
      = fun y => φ y a * (1 + α * (∑ b, φ y b ^ 2) * (f ^ 2)⁻¹) := by
    funext y
    rw [redefinedPion, div_eq_mul_inv]
  unfold partialDeriv
  rw [e, h.fderiv]
  simp only [redefinedPionDeriv, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul,
    Fin.sum_univ_three]
  ring

/-- The change of the quartic term: `(α/f²)(∂π_a·∂(π_a π²) - m²(π²)²)`. -/
noncomputable def redefinitionQuartic (α f m : ℝ) : (Fin 4 → FieldJet 3) →ₘₗ[ℂ] ℂ :=
  ((α / f ^ 2 : ℝ) : ℂ) • (pionKinetic + (2 : ℂ) • pionDerivCurrent
    + (-(m ^ 2) : ℂ) • pionQuartic)

/-- The same change for real fields. -/
noncomputable def redefinitionShift (α f m : ℝ) (p : Fin 3 → ℝ) (dp : Fin 4 → Fin 3 → ℝ) : ℝ :=
  α / f ^ 2 * ((∑ a, p a ^ 2) * (∑ a, minkowski (fun μ => dp μ a) (fun μ => dp μ a))
    + 2 * minkowski (pionCurrent p dp) (pionCurrent p dp) - m ^ 2 * (∑ a, p a ^ 2) ^ 2)

theorem redefinitionQuartic_diagonal (α f m : ℝ) (p : Fin 3 → ℝ) (dp : Fin 4 → Fin 3 → ℝ) :
    redefinitionQuartic α f m (fun _ => realJet p dp) = redefinitionShift α f m p dp := by
  rw [redefinitionQuartic, _root_.smul_apply, _root_.add_apply, _root_.add_apply,
    _root_.smul_apply, _root_.smul_apply, pionKinetic_diagonal, pionDerivCurrent_diagonal,
    pionQuartic_diagonal, redefinitionShift]
  simp only [realJet, pionCurrent, smul_eq_mul, minkowski_eq_sum, Fin.sum_univ_three,
    Fin.sum_univ_four]
  push_cast
  ring

/-- **The quartic term of the new field**: the Lagrangian of `π (1 + α π²/f²)` differs from the
old one, to fourth order, by `redefinitionShift`. -/
theorem sigmaLagrangian_redefined {f : ℝ} (hf : 0 < f) (α m : ℝ) (p : Fin 3 → ℝ)
    (dp : Fin 4 → Fin 3 → ℝ) :
    (fun ε : ℝ => sigmaLagrangian f m (redefinedPion α f (ε • p))
          (redefinedPionDeriv α f (ε • p) (ε • dp))
        - (f ^ 2 * m ^ 2 + ε ^ 2 * quadraticLagrangian m p dp
          + ε ^ 4 * (quarticLagrangian f m p dp + redefinitionShift α f m p dp)))
      =O[𝓝 0] fun ε => ε ^ 6 := by
  set δ : Fin 3 → ℝ := fun a => α * (∑ b, p b ^ 2) / f ^ 2 * p a with hδ
  set δd : Fin 4 → Fin 3 → ℝ := fun μ a => α * (∑ b, p b ^ 2) / f ^ 2 * dp μ a
    + α * (2 * ∑ b, p b * dp μ b) / f ^ 2 * p a with hδd
  have hsq : ∀ ε : ℝ, ∑ b, (ε • p) b ^ 2 = ε ^ 2 * ∑ b, p b ^ 2 := fun ε => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have hp : ∀ ε : ℝ, redefinedPion α f (ε • p) = ε • (p + ε ^ 2 • δ) := by
    intro ε
    funext a
    rw [redefinedPion, hsq]
    simp only [hδ, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hdp : ∀ ε : ℝ, redefinedPionDeriv α f (ε • p) (ε • dp) = ε • (dp + ε ^ 2 • δd) := by
    intro ε
    funext μ a
    have h : ∑ b, (ε • p) b * (ε • dp) μ b = ε ^ 2 * ∑ b, p b * dp μ b := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [redefinedPionDeriv, hsq, h]
    simp only [hδd, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have h2 : ∀ ε : ℝ, quadraticLagrangian m (p + ε ^ 2 • δ) (dp + ε ^ 2 • δd)
      = quadraticLagrangian m p dp + ε ^ 2 * redefinitionShift α f m p dp
        + ε ^ 4 * quadraticLagrangian m δ δd := by
    intro ε
    simp only [quadraticLagrangian, redefinitionShift, pionCurrent, minkowski_eq_sum, hδ, hδd,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.sum_univ_three, Fin.sum_univ_four]
    ring
  have hrem := sigmaLagrangian_expansion_of_continuousAt hf m
    (p := fun ε => p + ε ^ 2 • δ) (dp := fun ε => dp + ε ^ 2 • δd)
    (by fun_prop) (by fun_prop)
  have h6 : (fun ε : ℝ => ε ^ 6 * quadraticLagrangian m δ δd) =O[𝓝 0] fun ε => ε ^ 6 := by
    simp only [mul_comm _ (quadraticLagrangian m δ δd)]
    exact (isBigO_refl _ _).const_mul_left _
  have h4 : (fun ε : ℝ => ε ^ 4 * (quarticLagrangian f m (p + ε ^ 2 • δ) (dp + ε ^ 2 • δd)
      - quarticLagrangian f m p dp)) =O[𝓝 0] fun ε => ε ^ 6 := by
    set F : ℝ → ℝ := fun τ => quarticLagrangian f m (p + τ • δ) (dp + τ • δd) with hF
    have hFd : DifferentiableAt ℝ F 0 := by
      simp only [hF, quarticLagrangian, pionCurrent, minkowski_eq_sum, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, Fin.sum_univ_four]
      fun_prop
    have hsq0 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝 0) (𝓝 0) :=
      (continuous_pow 2).tendsto' 0 0 (zero_pow two_ne_zero)
    have h := (isBigO_refl (fun ε : ℝ => ε ^ 4) (𝓝 0)).mul
      (hFd.isBigO_sub.comp_tendsto hsq0)
    refine h.congr (fun ε => ?_) (fun ε => ?_)
    · simp only [hF, Function.comp_apply, zero_smul, add_zero]
    · simp only [Function.comp_apply, sub_zero]
      ring
  refine ((hrem.add h6).add h4).congr_left fun ε => ?_
  rw [hp, hdp, h2]
  ring

/-- **The amplitude does not depend on the choice of the field**: the change of the quartic term
has no amplitude on the mass shell. -/
theorem quarticAmplitude_redefinitionQuartic (α f m : ℝ) {p : Fin 4 → FourVector}
    (hp : p 0 + p 1 + p 2 + p 3 = 0) (hm : ∀ n, minkowski (p n) (p n) = m ^ 2)
    (a : Fin 4 → Fin 3) :
    quarticAmplitude (redefinitionQuartic α f m) (pionWaves p a) = 0 := by
  have key : ∀ i j k l : Fin 4, p i + p j + p k + p l = 0 →
      -4 * (minkowski (p i) (p j) + minkowski (p k) (p l))
        + 2 * (-2 * minkowski (p i + p j) (p k + p l)) + -(m ^ 2) * 8 = 0 := by
    intro i j k l h
    have hc := minkowski_add_add_of_sum_eq_zero h
    have h' := minkowski_add_add_of_sum_eq_zero (q := p k) (r := p l) (u := p i) (v := p j)
      (by rw [← h]; abel)
    rw [minkowski_comm, hc, neg_inj] at h'
    have e : ∀ q r : Fin 4, minkowski (p q + p r) (p q + p r)
        = 2 * m ^ 2 + 2 * minkowski (p q) (p r) := by
      intro q r
      simp only [map_add, LinearMap.add_apply, hm, minkowski_comm (p r) (p q)]
      ring
    rw [hc]
    rw [e, e] at h'
    rw [e]
    linear_combination (2 : ℝ) * h'
  have h1 := key 0 1 2 3 hp
  have h2 := key 0 2 1 3 (by rw [← hp]; abel)
  have h3 := key 0 3 1 2 (by rw [← hp]; abel)
  rw [redefinitionQuartic, quarticAmplitude_smul, quarticAmplitude_add, quarticAmplitude_add,
    quarticAmplitude_smul, quarticAmplitude_smul, quarticAmplitude_pionKinetic,
    quarticAmplitude_pionDerivCurrent, quarticAmplitude_pionQuartic, mul_isospinSum,
    mul_isospinSum, isospinSum_add, isospinSum_add]
  have c1 := congrArg ofReal h1
  have c2 := congrArg ofReal h2
  have c3 := congrArg ofReal h3
  push_cast at c1 c2 c3
  rw [c1, c2, c3]
  simp [isospinSum]

/-! ### Isospin -/

/-- **The channels of isospin**: the amplitude as a matrix on the states `v_ab` of two pions. -/
theorem sum_isospinSum_mul (A B C : ℂ) (v : Fin 3 → Fin 3 → ℂ) (c d : Fin 3) :
    ∑ a, ∑ b, isospinSum ![a, b, c, d] A B C * v a b
      = A * (∑ a, v a a) * (if c = d then 1 else 0) + B * v c d + C * v d c := by
  simp only [isospinSum, isospinDelta, cons_val]
  fin_cases c <;> fin_cases d <;> simp [Fin.sum_univ_three] <;> ring

/-- Isospin 0: the state `δ_ab` has the amplitude `3A + B + C`. -/
theorem isospin_zero (A B C : ℂ) (c d : Fin 3) :
    ∑ a, ∑ b, isospinSum ![a, b, c, d] A B C * (if a = b then 1 else 0)
      = (3 * A + B + C) * (if c = d then 1 else 0) := by
  rw [sum_isospinSum_mul _ _ _ fun a b => if a = b then 1 else 0]
  rcases eq_or_ne c d with rfl | h
  · simp
    ring
  · simp [h, h.symm]

/-- Isospin 1: an antisymmetric state has the amplitude `B - C`. -/
theorem isospin_one (A B C : ℂ) {v : Fin 3 → Fin 3 → ℂ} (hv : ∀ a b, v b a = -v a b)
    (c d : Fin 3) : ∑ a, ∑ b, isospinSum ![a, b, c, d] A B C * v a b = (B - C) * v c d := by
  have h : ∀ a, v a a = 0 := fun a => CharZero.eq_neg_self_iff.1 (hv a a)
  rw [sum_isospinSum_mul, Finset.sum_eq_zero fun a _ => h a, hv c d]
  ring

/-- Isospin 2: a symmetric traceless state has the amplitude `B + C`. -/
theorem isospin_two (A B C : ℂ) {v : Fin 3 → Fin 3 → ℂ} (hv : ∀ a b, v b a = v a b)
    (ht : ∑ a, v a a = 0) (c d : Fin 3) :
    ∑ a, ∑ b, isospinSum ![a, b, c, d] A B C * v a b = (B + C) * v c d := by
  rw [sum_isospinSum_mul, ht, hv c d]
  ring

/-! ### The threshold -/

/-- Two pions at rest before and after the collision; all momenta incoming. -/
def thresholdMomenta (m : ℝ) : Fin 4 → FourVector :=
  ![Pi.single 0 m, Pi.single 0 m, -Pi.single 0 m, -Pi.single 0 m]

/-- The momenta of the threshold are on the mass shell, conserve momentum, and have `s = 4m²`,
`t = u = 0`. -/
theorem thresholdMomenta_spec (m : ℝ) :
    (thresholdMomenta m 0 + thresholdMomenta m 1 + thresholdMomenta m 2 + thresholdMomenta m 3 = 0)
      ∧ (∀ n, minkowski (thresholdMomenta m n) (thresholdMomenta m n) = m ^ 2)
      ∧ mandelstamS (thresholdMomenta m) = 4 * m ^ 2
      ∧ mandelstamT (thresholdMomenta m) = 0 ∧ mandelstamU (thresholdMomenta m) = 0 := by
  have h : minkowski (Pi.single 0 m) (Pi.single 0 m) = m ^ 2 := by
    rw [minkowski_apply]
    simp [pow_two]
  refine ⟨?_, fun n => ?_, ?_, ?_, ?_⟩
  · simp only [thresholdMomenta, cons_val]
    abel
  · fin_cases n <;> simp [thresholdMomenta, h]
  all_goals simp only [mandelstamS, mandelstamT, mandelstamU, thresholdMomenta, cons_val,
    add_neg_cancel, map_zero]
  simp only [map_add, LinearMap.add_apply, h]
  ring

/-- **The amplitudes at threshold**: `T⁰ = 3A(s) + A(t) + A(u) = 7m²/f²`,
`T¹ = A(t) - A(u) = 0` and `T² = A(t) + A(u) = -2m²/f²`. -/
theorem isospin_amplitudes_threshold (f m : ℝ) :
    3 * weinbergA f m (4 * m ^ 2) + weinbergA f m 0 + weinbergA f m 0 = 7 * m ^ 2 / f ^ 2
      ∧ weinbergA f m 0 - weinbergA f m 0 = 0
      ∧ weinbergA f m 0 + weinbergA f m 0 = -(2 * m ^ 2) / f ^ 2 := by
  refine ⟨?_, sub_self _, ?_⟩ <;> simp only [weinbergA] <;> ring

/-- The scattering of two pions at rest in the state of isospin 0: the amplitude is `7m²/f²`. -/
theorem pipiAmplitude_threshold_zero (f m : ℝ) (c d : Fin 3) :
    ∑ a, ∑ b, pipiAmplitude f m (thresholdMomenta m) ![a, b, c, d] * (if a = b then 1 else 0)
      = (7 * m ^ 2 / f ^ 2 : ℝ) * (if c = d then 1 else 0) := by
  obtain ⟨hp, -, hs, ht, hu⟩ := thresholdMomenta_spec m
  simp only [pipiAmplitude_eq f m hp]
  rw [isospin_zero, hs, ht, hu, ← (isospin_amplitudes_threshold f m).1]
  push_cast
  ring

/-- The same in a state of isospin 2: the amplitude is `-2m²/f²`. -/
theorem pipiAmplitude_threshold_two (f m : ℝ) {v : Fin 3 → Fin 3 → ℂ}
    (hv : ∀ a b, v b a = v a b) (ht : ∑ a, v a a = 0) (c d : Fin 3) :
    ∑ a, ∑ b, pipiAmplitude f m (thresholdMomenta m) ![a, b, c, d] * v a b
      = (-(2 * m ^ 2) / f ^ 2 : ℝ) * v c d := by
  obtain ⟨hp, -, -, hT, hU⟩ := thresholdMomenta_spec m
  simp only [pipiAmplitude_eq f m hp]
  rw [isospin_two _ _ _ hv ht, hT, hU, ← (isospin_amplitudes_threshold f m).2.2]
  push_cast
  ring

/-- The scattering length `a = T/(32πm)` of two particles of mass `m`; positive for attraction. -/
noncomputable def scatteringLength (m T : ℝ) : ℝ := T / (32 * π * m)

/-- `a₀ = 7m/(32πf²)`. -/
theorem scatteringLength_zero {m : ℝ} (hm : m ≠ 0) (f : ℝ) :
    scatteringLength m (7 * m ^ 2 / f ^ 2) = 7 * m / (32 * π * f ^ 2) := by
  rw [scatteringLength]
  field_simp

/-- `a₂ = -m/(16πf²)`. -/
theorem scatteringLength_two {m : ℝ} (hm : m ≠ 0) (f : ℝ) :
    scatteringLength m (-(2 * m ^ 2) / f ^ 2) = -m / (16 * π * f ^ 2) := by
  rw [scatteringLength]
  field_simp
  ring

/-- `2a₀ + 7a₂ = 0`. -/
theorem two_mul_scatteringLength_zero_add (m f : ℝ) :
    2 * scatteringLength m (7 * m ^ 2 / f ^ 2)
      + 7 * scatteringLength m (-(2 * m ^ 2) / f ^ 2) = 0 := by
  simp only [scatteringLength]
  ring

end PhysicsMath.ParticlePhysics.ChiralSymmetry
