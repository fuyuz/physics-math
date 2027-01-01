module

public import PhysicsMath.CondensedMatter.FermiLiquids.Stability

/-!
# The collisionless kinetic equation of a Fermi liquid

At frequencies far above the collision rate the displacement `u` of the Fermi surface obeys

`∂u/∂t + v_F n·∇ (u + ⟨F(n·n') u(n')⟩) = 0`.

For a plane wave `u(n) e^{i(k·x - ωt)}` with `k = k a` this is `(s - n·a) u = (n·a) ⟨F u⟩`, where
`s = ω/(k v_F)`. If the surface is stable against deformations (Pomeranchuk), every solution has a
real `s`: **a stable liquid has no growing collisionless wave**, for any summable Landau
parameters. The dispersion relations for `F₀` and `F₁` are in `DispersionRelations.lean`.

## Physical assumptions
- Those of `Stability.lean`.
- **Landau's collisionless kinetic equation**, linearized (`IsKineticSolution`), an input: the
  quasiparticles move with the velocity `v_F n` in the potential that the others give them.

## Main definitions
- `IsKineticSolution F v_F a w`: a wave that depends on the coordinate along `a`
- `IsCollisionlessMode F s a u`

## Main results
- `isKineticSolution_planeWave_iff`
- `IsCollisionlessMode.im_eq_zero`: stability of the equilibrium implies real frequencies
- `im_eq_zero_of_isKineticSolution`: **no plane wave grows or decays**

## Not covered
The initial value problem: solutions with `s` in `[-1, 1]` are singular (Case and van Kampen) and
their superpositions are damped, as in `PlasmaPhysics/LandauDamping/`. Collisions.

## References
- L. D. Landau, *Oscillations in a Fermi liquid*, Sov. Phys. JETP **5**, 101 (1957)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.FermiLiquids

open Real MeasureTheory Set Matrix Filter
open PhysicsMath.Mathematics
open scoped Real Topology ComplexConjugate

/-- A **solution of the collisionless kinetic equation** that depends on the coordinate `ξ` along
the unit vector `a`: `∂w/∂t + v_F (n·a) ∂(w + ⟨F w⟩)/∂ξ = 0` in every direction `n`. -/
def IsKineticSolution (F : ℝ → ℝ) (vF : ℝ) (a : Space3) (w : ℝ → ℝ → Space3 → ℂ) : Prop :=
  ∀ t ξ, ∀ n : Space3, n ⬝ᵥ n = 1 → ∃ wt wξ : ℂ,
    HasDerivAt (fun t => w t ξ n) wt t ∧
    HasDerivAt (fun ξ => w t ξ n + interaction F (w t ξ) n) wξ ξ ∧
    wt + vF * (n ⬝ᵥ a : ℝ) * wξ = 0

/-- A **collisionless mode** with the phase velocity `s v_F` along `a`:
`(s - n·a) u(n) = (n·a) ⟨F(n·n') u(n')⟩`, with `u ≠ 0`. -/
structure IsCollisionlessMode (F : ℝ → ℝ) (s : ℂ) (a : Space3) (u : Space3 → ℂ) : Prop where
  /-- The displacement depends continuously on the direction. -/
  continuous : Continuous u
  /-- It does not vanish everywhere. -/
  ne_zero : ∃ n : Space3, n ⬝ᵥ n = 1 ∧ u n ≠ 0
  /-- The kinetic equation for a plane wave. -/
  equation : ∀ n : Space3, n ⬝ᵥ n = 1 →
    (s - (n ⬝ᵥ a : ℝ)) * u n = (n ⬝ᵥ a : ℝ) * interaction F u n

theorem interaction_mul_const (F : ℝ → ℝ) (u : Space3 → ℂ) (e : ℂ) (n : Space3) :
    interaction F (fun m => u m * e) n = interaction F u n * e := by
  simp only [interaction, sphereAverage, ← smul_mul_assoc]
  rw [integral_mul_const, smul_mul_assoc]

/-- The plane wave `u(n) e^{i(kξ - ωt)}`, `ω` complex, solves the kinetic equation iff `u` obeys the
equation of a mode with `s = ω/(k v_F)`. -/
theorem isKineticSolution_planeWave_iff (F : ℝ → ℝ) {vF k : ℝ} (hv : vF ≠ 0) (hk : k ≠ 0)
    (ω : ℂ) (a : Space3) (u : Space3 → ℂ) :
    IsKineticSolution F vF a
        (fun t ξ n => u n * Complex.exp (Complex.I * (k * ξ - ω * t)))
      ↔ ∀ n : Space3, n ⬝ᵥ n = 1 →
        (ω / (k * vF) - (n ⬝ᵥ a : ℝ)) * u n
          = (n ⬝ᵥ a : ℝ) * interaction F u n := by
  have hv' : (vF : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
  have dt : ∀ (z : ℂ) (t ξ : ℝ), HasDerivAt
      (fun t : ℝ => z * Complex.exp (Complex.I * (k * ξ - ω * t)))
      (z * Complex.exp (Complex.I * (k * ξ - ω * t)) * (-(Complex.I * ω))) t := by
    intro z t ξ
    have h := ((((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (ω : ℂ)).const_sub
      ((k : ℂ) * ξ)).const_mul Complex.I).cexp.const_mul z
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at h
    exact h.congr_deriv (by ring)
  have dx : ∀ (z : ℂ) (t ξ : ℝ), HasDerivAt
      (fun ξ : ℝ => z * Complex.exp (Complex.I * (k * ξ - ω * t)))
      (z * Complex.exp (Complex.I * (k * ξ - ω * t)) * (Complex.I * k)) ξ := by
    intro z t ξ
    have h := ((((Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul (k : ℂ)).sub_const
      ((ω : ℂ) * t)).const_mul Complex.I).cexp.const_mul z
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at h
    exact h.congr_deriv (by ring)
  have hsum : ∀ (t ξ : ℝ) (n : Space3),
      u n * Complex.exp (Complex.I * (k * ξ - ω * t))
        + interaction F (fun m => u m * Complex.exp (Complex.I * (k * ξ - ω * t))) n
      = (u n + interaction F u n) * Complex.exp (Complex.I * (k * ξ - ω * t)) := by
    intro t ξ n
    rw [interaction_mul_const, add_mul]
  have key : ∀ (t ξ : ℝ) (n : Space3),
      u n * Complex.exp (Complex.I * (k * ξ - ω * t)) * (-(Complex.I * ω))
        + vF * (n ⬝ᵥ a : ℝ) * ((u n + interaction F u n)
          * Complex.exp (Complex.I * (k * ξ - ω * t)) * (Complex.I * k))
      = -(Complex.I * k * vF * Complex.exp (Complex.I * (k * ξ - ω * t)))
        * ((ω / (k * vF) - (n ⬝ᵥ a : ℝ)) * u n
          - (n ⬝ᵥ a : ℝ) * interaction F u n) := by
    intro t ξ n
    field_simp
    ring
  constructor
  · intro h n hn
    obtain ⟨wt, wξ, h1, h2, h3⟩ := h 0 0 n hn
    simp only [hsum] at h2
    rw [h1.unique (dt _ 0 0), h2.unique (dx _ 0 0), key] at h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (neg_ne_zero.2
      (mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hk') hv')
        (Complex.exp_ne_zero _))))
  · intro h t ξ n hn
    refine ⟨_, _, dt (u n) t ξ, ?_, (key t ξ n).trans (by rw [h n hn, sub_self, mul_zero])⟩
    simp only [hsum]
    exact dx _ t ξ

/-! ### Stability implies real frequencies -/

/-- The interaction is a symmetric operator. -/
theorem integral_mul_interaction_comm {G : ℝ → ℝ} (hG : Continuous G) {f g : Space3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ n, f n * interaction G g n ∂sphereMeasure 3
      = ∫ n, g n * interaction G f n ∂sphereMeasure 3 := by
  have hint : Integrable (Function.uncurry fun n m : Space3 => f n * (G (n ⬝ᵥ m) * g m))
      ((sphereMeasure 3).prod (sphereMeasure 3)) := by
    have hcont : Continuous fun p : Space3 × Space3 => f p.1 * (G (p.1 ⬝ᵥ p.2) * g p.2) :=
      (hf.comp continuous_fst).mul
        ((hG.comp (continuous_fst.dotProduct continuous_snd)).mul (hg.comp continuous_snd))
    have hS := isCompact_setOf_dotProduct_self_eq_one (d := 3)
    have h := hcont.continuousOn.integrableOn_compact
      (μ := (sphereMeasure 3).prod (sphereMeasure 3)) (hS.prod hS)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem] at h
    have h1 := ae_dotProduct_self_eq_one (d := 3)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_snd.ae h1] with p hp1 hp2 using ⟨hp1, hp2⟩
  have e : ∀ f g : Space3 → ℝ, ∫ n, f n * interaction G g n ∂sphereMeasure 3
      = (4 * π)⁻¹ * ∫ n, ∫ m, f n * (G (n ⬝ᵥ m) * g m) ∂sphereMeasure 3 ∂sphereMeasure 3 := by
    intro f g
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun n => ?_)
    simp only [interaction, sphereAverage, smul_eq_mul]
    rw [integral_const_mul]
    ring
  rw [e, e, integral_integral_swap hint]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun n => integral_congr_ae (ae_of_all _ fun m => ?_))
  dsimp only
  rw [dotProduct_comm m n]
  ring

/-- **A stable Fermi liquid has no growing or damped collisionless wave**: under Pomeranchuk's
conditions the phase velocity of every mode is real. -/
theorem IsCollisionlessMode.im_eq_zero {c : ℕ → ℝ} (hc : Summable fun l => |c l|)
    (hstab : ∀ l : ℕ, -(2 * (l : ℝ) + 1) < c l) {s : ℂ} {a : Space3} {u : Space3 → ℂ}
    (h : IsCollisionlessMode (legendreKernel c) s a u) : s.im = 0 := by
  obtain ⟨G', hG', hG'F, hK'⟩ := exists_continuous_interaction_eq (E := ℝ)
    (continuous_legendreKernel_on hc)
  set ur : Space3 → ℝ := fun n => (u n).re with hur
  set ui : Space3 → ℝ := fun n => (u n).im with hui
  have hurc : Continuous ur := Complex.continuous_re.comp h.continuous
  have huic : Continuous ui := Complex.continuous_im.comp h.continuous
  have parts : ∀ n : Space3, n ⬝ᵥ n = 1 →
      (interaction (legendreKernel c) u n).re = interaction G' ur n ∧
      (interaction (legendreKernel c) u n).im = interaction G' ui n := by
    intro n hn
    have e : interaction (legendreKernel c) u n = interaction G' u n := by
      refine sphereAverage_congr fun m hm => ?_
      rw [hG'F (show n ⬝ᵥ m ∈ Icc (-1 : ℝ) 1 from dotProduct_mem_Icc_of_unit hn hm)]
    have hi := integrable_interaction_integrand hG' h.continuous n
    have hre := integral_re hi
    have him := integral_im hi
    simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.smul_re, Complex.smul_im]
      at hre him
    rw [e]
    simp only [interaction, sphereAverage, Complex.smul_re, Complex.smul_im, ur, ui]
    exact ⟨by rw [hre], by rw [him]⟩
  set Kr := interaction G' ur with hKr
  set Ki := interaction G' ui with hKi
  have hKrc : Continuous Kr := continuous_interaction hG' hurc
  have hKic : Continuous Ki := continuous_interaction hG' huic
  have hform : ∀ v : Space3 → ℝ, fermiForm (legendreKernel c) v
      = sphereAverage fun n => v n * (v n + interaction G' v n) := fun v =>
    sphereAverage_congr fun n hn => by rw [hK' v n hn]
  -- the norm of `u` in the metric of the energy is positive
  set P : ℝ := fermiForm (legendreKernel c) ur + fermiForm (legendreKernel c) ui with hP
  have hP0 : 0 < P := by
    obtain ⟨n, hn, h0⟩ := h.ne_zero
    have hnn : ∀ v : Space3 → ℝ, Continuous v → 0 ≤ fermiForm (legendreKernel c) v := by
      intro v hv
      by_cases hv0 : ∃ n : Space3, n ⬝ᵥ n = 1 ∧ v n ≠ 0
      · exact ((pomeranchuk hc).2 hstab v hv hv0).le
      push Not at hv0
      refine le_of_eq (Eq.symm ?_)
      have : fermiForm (legendreKernel c) v = sphereAverage fun _ : Space3 => (0 : ℝ) :=
        sphereAverage_congr fun n hn => by rw [hv0 n hn, zero_mul]
      rw [this, sphereAverage_const]
    have h2 : ur n ≠ 0 ∨ ui n ≠ 0 := by
      by_contra h3
      push Not at h3
      exact h0 (Complex.ext h3.1 h3.2)
    rcases h2 with h2 | h2
    · exact add_pos_of_pos_of_nonneg ((pomeranchuk hc).2 hstab ur hurc ⟨n, hn, h2⟩)
        (hnn ui huic)
    · exact add_pos_of_nonneg_of_pos (hnn ur hurc)
        ((pomeranchuk hc).2 hstab ui huic ⟨n, hn, h2⟩)
  set Q : ℝ := sphereAverage fun n => (n ⬝ᵥ a) * ((ur n + Kr n) ^ 2 + (ui n + Ki n) ^ 2)
    with hQ
  -- multiply the equation by the conjugate of `u + Ku` and average
  have key : s * (P : ℂ) = (Q : ℂ) := by
    have hint : ∀ f : Space3 → ℝ, Continuous f → Integrable f (sphereMeasure 3) := fun f hf =>
      integrable_sphereMeasure_of_continuous hf
    set A : Space3 → ℝ := fun n => ur n * (ur n + Kr n) + ui n * (ui n + Ki n) with hA
    set B : Space3 → ℝ := fun n => ui n * Kr n - ur n * Ki n with hB
    have hAc : Continuous A :=
      (hurc.mul (hurc.add hKrc)).add (huic.mul (huic.add hKic))
    have hBc : Continuous B := (huic.mul hKrc).sub (hurc.mul hKic)
    have hAavg : (sphereAverage A) = P := by
      rw [hP, hform, hform]
      simp only [sphereAverage, hA, smul_eq_mul]
      rw [integral_add (f := fun n => ur n * (ur n + Kr n))
        (g := fun n => ui n * (ui n + Ki n)) (hint _ (hurc.mul (hurc.add hKrc)))
        (hint _ (huic.mul (huic.add hKic))), mul_add]
    have hBavg : ∫ n, B n ∂sphereMeasure 3 = 0 := by
      rw [hB, integral_sub (f := fun n => ui n * Kr n) (g := fun n => ur n * Ki n)
        (hint _ (huic.mul hKrc)) (hint _ (hurc.mul hKic)), sub_eq_zero]
      exact integral_mul_interaction_comm hG' huic hurc
    have e : ∀ᵐ n ∂sphereMeasure 3, s * ((A n : ℂ) + Complex.I * (B n : ℂ))
        = (((n ⬝ᵥ a) * ((ur n + Kr n) ^ 2 + (ui n + Ki n) ^ 2) : ℝ) : ℂ) := by
      filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
      obtain ⟨hre, him⟩ := parts n hn
      set w := u n + interaction (legendreKernel c) u n with hw
      have hwre : w.re = ur n + Kr n := by rw [hw, Complex.add_re, hre]
      have hwim : w.im = ui n + Ki n := by rw [hw, Complex.add_im, him]
      have heq : s * u n = (n ⬝ᵥ a : ℝ) * w := by
        rw [hw]
        linear_combination h.equation n hn
      have h1 : u n * conj w = (A n : ℂ) + Complex.I * (B n : ℂ) := by
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
            Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, hwre, hwim, hA, hur,
            hui]
          ring
        · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_im,
            Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, hwre, hwim, hB, hur,
            hui]
          ring
      rw [← h1, ← mul_assoc, heq, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul,
        Complex.normSq_apply, hwre, hwim]
      congr 1
      ring
    have h1 := integral_congr_ae e
    have hAi : Integrable (fun n => (A n : ℂ)) (sphereMeasure 3) := (hint _ hAc).ofReal
    have hBi : Integrable (fun n => Complex.I * (B n : ℂ)) (sphereMeasure 3) :=
      (hint _ hBc).ofReal.const_mul _
    rw [integral_const_mul, integral_add hAi hBi, integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal, integral_complex_ofReal, hBavg, Complex.ofReal_zero, mul_zero,
      add_zero] at h1
    rw [← hAavg, hQ]
    simp only [sphereAverage, smul_eq_mul, Complex.ofReal_mul]
    linear_combination (((4 * π)⁻¹ : ℝ) : ℂ) * h1
  have h2 := congrArg Complex.im key
  rw [Complex.im_mul_ofReal, Complex.ofReal_im] at h2
  exact (mul_eq_zero.1 h2).resolve_right hP0.ne'

/-- **No plane wave grows or decays** in a stable Fermi liquid: if `u(n) e^{i(kξ - ωt)}` solves the
kinetic equation, then `ω` is real. -/
theorem im_eq_zero_of_isKineticSolution {c : ℕ → ℝ} (hc : Summable fun l => |c l|)
    (hstab : ∀ l : ℕ, -(2 * (l : ℝ) + 1) < c l) {vF k : ℝ} (hv : vF ≠ 0) (hk : k ≠ 0) {ω : ℂ}
    {a : Space3} {u : Space3 → ℂ} (hu : Continuous u) (hne : ∃ n : Space3, n ⬝ᵥ n = 1 ∧ u n ≠ 0)
    (h : IsKineticSolution (legendreKernel c) vF a
      (fun t ξ n => u n * Complex.exp (Complex.I * (k * ξ - ω * t)))) : ω.im = 0 := by
  have h' : (ω / ((k * vF : ℝ) : ℂ)).im = 0 := by
    push_cast
    exact IsCollisionlessMode.im_eq_zero hc hstab
      ⟨hu, hne, (isKineticSolution_planeWave_iff _ hv hk ω a u).1 h⟩
  rw [Complex.div_ofReal_im] at h'
  exact (div_eq_zero_iff.1 h').resolve_right (mul_ne_zero hk hv)

end PhysicsMath.CondensedMatter.FermiLiquids
