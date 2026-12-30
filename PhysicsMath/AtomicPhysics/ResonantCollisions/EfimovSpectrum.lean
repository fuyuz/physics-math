module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import PhysicsMath.AtomicPhysics.ResonantCollisions.EfimovExponent
public import PhysicsMath.AtomicPhysics.ResonantCollisions.EfimovRadial
public import PhysicsMath.Mathematics.InverseSquareForm
public import PhysicsMath.Mathematics.MacdonaldImaginary

/-!
# The Efimov effect: infinitely many bound states in a geometric series

The hyperradial function `f` of `EfimovExponent.lean` solves `f'' + f'/R + (s₀²/R²) f = -E f`, so
`g = √R f` obeys

`-g'' - ((s₀² + 1/4)/R²) g = E g`:

an attraction `-c/R²` with `c` above the critical value `1/4`.

* For every `N` and `R₀ > 0` the energy is negative on an `N`-dimensional space of functions that
  live beyond `R₀`. So whatever happens at short distances, the operator has infinitely many
  eigenvalues below `0` by the principle of minimum and maximum (this principle and the operator
  are not formalized here). For `c ≤ 1/4` the form is never negative.
* The solutions that decay are the multiples of `√R K_{is₀}(κR)`, `E = -κ²`. Near zero they
  oscillate in `ln R`, so a condition at short distances is needed:
  `g/√R - c cos(s₀ ln R + θ) → 0`. The angle `θ` is the three-body parameter. The energies with such
  a state are exactly `E₀ e^{2πn/s₀}`, `n ∈ ℤ`: with every state there is one whose energy is
  smaller by the factor `e^{2π/s₀}` and whose size is larger by `e^{π/s₀}` (Efimov). The energies
  accumulate at `0` and have no lower bound (Thomas's collapse): without the condition there is a
  decaying solution for every `E < 0`, so the contact interaction alone does not define the
  energies. In a real system the range of the forces cuts off the lowest states.

## Physical assumptions
- The hyperradial equation of `EfimovExponent.lean` (three identical bosons, `a = ±∞`, total angular
  momentum zero).
- Input: the condition at short distances with its angle `θ`; it summarizes the forces at distances
  of their range (an idealization of zero range).

## Not covered
The self-adjoint operator and the principle of minimum and maximum; finite scattering length;
short-range potentials (the first proof of the effect is Jafaev's); unequal masses; losses.

The radial equation, the sign of its quadratic form and its decaying solutions are in
`EfimovRadial.lean`; this file selects the energies.

## Main definitions
- `IsEfimovState`

## Main results
- `exists_efimov_energies`: **the geometric series**
- `IsEfimovState.rescale`, `efimov_energies_accumulate`, `efimov_energies_unbounded`

## References
- V. Efimov, *Energy levels arising from resonant two-body forces in a three-body system*,
  Phys. Lett. B **33**, 563 (1970)
- L. H. Thomas, *The Interaction Between a Neutron and a Proton and the Structure of H³*,
  Phys. Rev. **47**, 903 (1935)
- D. R. Jafaev, *On the theory of the discrete spectrum of the three-particle Schrödinger
  operator*, Math. USSR-Sb. **23**, 535 (1974) (not covered)
- T. Kraemer et al., *Evidence for Efimov quantum states in an ultracold gas of caesium atoms*,
  Nature **440**, 315 (2006)
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace PhysicsMath.AtomicPhysics.ResonantCollisions

open Mathematics

variable {s E κ θ c R : ℝ} {g : ℝ → ℝ}

/-! ### The geometric series -/

/-- **A bound state** with the condition at short distances: a solution of negative energy that
vanishes at infinity and behaves like `c √R cos(s ln R + θ)` near zero. -/
structure IsEfimovState (s θ c E : ℝ) (g : ℝ → ℝ) : Prop extends IsRadialSolution s E g where
  /-- The energy is negative. -/
  energy_neg : E < 0
  /-- The state is bound. -/
  decays : Tendsto g atTop (𝓝 0)
  /-- The condition at short distances. -/
  short : Tendsto (fun R => g R / √R - c * cos (s * log R + θ)) (𝓝[>] 0) (𝓝 0)

/-- A combination of `cos(st)` and `sin(st)` that vanishes at `-∞` vanishes. -/
private theorem eq_zero_of_tendsto_trig (hs : 0 < s) {P Q : ℝ}
    (h : Tendsto (fun R => P * cos (s * log R) + Q * sin (s * log R)) (𝓝[>] 0) (𝓝 0)) :
    P = 0 ∧ Q = 0 := by
  have at_seq : ∀ u : ℝ, P * cos u + Q * sin u = 0 := by
    intro u
    set R : ℕ → ℝ := fun n => exp ((u - n * (2 * π)) / s) with hR
    have hR0 : Tendsto R atTop (𝓝[>] 0) := by
      refine tendsto_exp_atBot_nhdsGT.comp (Tendsto.atBot_div_const hs ?_)
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (2 * π)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const two_pi_pos
      exact tendsto_atBot_add_const_left _ u (tendsto_neg_atTop_atBot.comp h1)
    have e : ∀ n, P * cos (s * log (R n)) + Q * sin (s * log (R n)) = P * cos u + Q * sin u := by
      intro n
      have h1 : s * log (R n) = u - n * (2 * π) := by
        rw [hR, log_exp, mul_div_cancel₀ _ hs.ne']
      rw [h1, cos_sub_nat_mul_two_pi, sin_sub_nat_mul_two_pi]
    have h2 := h.comp hR0
    simp only [Function.comp_def, e] at h2
    exact tendsto_nhds_unique tendsto_const_nhds h2
  have h1 := at_seq 0
  have h2 := at_seq (π / 2)
  simp only [cos_zero, sin_zero, cos_pi_div_two, sin_pi_div_two] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- For a fixed `s > 0`, the phase of the oscillation of `K_{is}` near zero. -/
private theorem exists_phase (hs : 0 < s) : ∃ r φ : ℝ, 0 < r ∧
    Tendsto (fun x => macdonaldIm s x - r * cos (s * log x - φ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a, b, hab, h⟩ := exists_macdonaldIm_asymptotic hs
  set z : ℂ := ⟨a, b⟩ with hz
  have hz0 : z ≠ 0 := by
    intro h0
    rcases hab with ha | hb
    · exact ha (congrArg Complex.re h0)
    · exact hb (congrArg Complex.im h0)
  refine ⟨‖z‖, z.arg, norm_pos_iff.2 hz0, h.congr fun x => ?_⟩
  have ha : ‖z‖ * cos z.arg = a := Complex.norm_mul_cos_arg z
  have hb : ‖z‖ * sin z.arg = b := Complex.norm_mul_sin_arg z
  rw [cos_sub, ← ha, ← hb]
  ring

/-- **A bound state of energy `-κ²` exists exactly if `sin(s ln κ - φ - θ) = 0`**, where `φ` is
the phase of `K_{is}`. -/
private theorem exists_state_iff (hs : 0 < s) (hc : c ≠ 0) {φ r : ℝ} (hr : 0 < r)
    (hφ : Tendsto (fun x => macdonaldIm s x - r * cos (s * log x - φ)) (𝓝[>] 0) (𝓝 0))
    (hκ : 0 < κ) :
    (∃ g, IsEfimovState s θ c (-κ ^ 2) g) ↔ sin (s * log κ - φ - θ) = 0 := by
  set ψ := s * log κ - φ with hψ
  have hmul : Tendsto (fun R => κ * R) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun R : ℝ => κ * R) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul κ
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with R hR using mul_pos hκ hR
  -- the behaviour of a multiple of the decaying solution near zero
  have short : ∀ μ : ℝ, ∀ g : ℝ → ℝ, (∀ R, 0 < R → g R = μ * macdonaldWave s κ R) →
      Tendsto (fun R => (g R / √R - c * cos (s * log R + θ))
        - ((μ * r * cos ψ - c * cos θ) * cos (s * log R)
          + (-(μ * r * sin ψ) + c * sin θ) * sin (s * log R))) (𝓝[>] 0) (𝓝 0) := by
    intro μ g hg
    have h := (hφ.comp hmul).const_mul μ
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with R hR
    have hR0 : (0 : ℝ) < R := hR
    have h1 : s * log (κ * R) - φ = s * log R + ψ := by
      rw [log_mul hκ.ne' hR0.ne', hψ]
      ring
    have h2 := (sqrt_pos.2 hR0).ne'
    simp only [Function.comp_apply]
    rw [hg R hR0, macdonaldWave, h1, cos_add, cos_add]
    field_simp
    ring
  have split : sin (ψ - θ) = sin ψ * cos θ - cos ψ * sin θ := sin_sub _ _
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨μ, hμ⟩ := hg.toIsRadialSolution.eq_smul_macdonaldWave hs hκ hg.decays
    have h := hg.short.sub (short μ g hμ)
    rw [sub_zero] at h
    have h' : Tendsto (fun R => (μ * r * cos ψ - c * cos θ) * cos (s * log R)
        + (-(μ * r * sin ψ) + c * sin θ) * sin (s * log R)) (𝓝[>] 0) (𝓝 0) :=
      h.congr fun R => by ring
    obtain ⟨p, q⟩ := eq_zero_of_tendsto_trig hs h'
    have : c * sin (ψ - θ) = 0 := by
      rw [split]
      linear_combination (-sin ψ) * p - cos ψ * q
    exact (mul_eq_zero.1 this).resolve_left hc
  · intro h
    rw [split] at h
    set μ := c * (cos ψ * cos θ + sin ψ * sin θ) / r with hμ
    have p : μ * r * cos ψ - c * cos θ = 0 := by
      rw [hμ, div_mul_cancel₀ _ hr.ne']
      linear_combination (-(c * sin ψ)) * h + (c * cos θ) * cos_sq_add_sin_sq ψ
    have q : -(μ * r * sin ψ) + c * sin θ = 0 := by
      rw [hμ, div_mul_cancel₀ _ hr.ne']
      linear_combination (-(c * cos ψ)) * h - (c * sin θ) * cos_sq_add_sin_sq ψ
    have sol := (isRadialSolution_macdonaldWave s hκ).const_mul μ
    have dec := (tendsto_macdonaldWave_atTop s hκ).const_mul μ
    rw [mul_zero] at dec
    refine ⟨fun R => μ * macdonaldWave s κ R, sol, neg_neg_of_pos (pow_pos hκ 2), dec, ?_⟩
    refine (short μ _ fun _ _ => rfl).congr fun R => ?_
    rw [p, q]
    ring

/-- **The energies of the bound states form a geometric series**: there is `E₀ < 0` such that a
bound state with the energy `E` exists exactly if `E = E₀ e^{2πn/s}` with an integer `n`. -/
theorem exists_efimov_energies (hs : 0 < s) (θ : ℝ) (hc : c ≠ 0) :
    ∃ E₀ < 0, ∀ E, (∃ g, IsEfimovState s θ c E g) ↔ ∃ n : ℤ, E = E₀ * exp (2 * π * n / s) := by
  obtain ⟨r, φ, hr, hφ⟩ := exists_phase hs
  refine ⟨-exp (2 * (φ + θ) / s), neg_neg_of_pos (exp_pos _), fun E => ?_⟩
  have value : ∀ n : ℤ, -exp (2 * (φ + θ) / s) * exp (2 * π * n / s)
      = -exp ((φ + θ + n * π) / s) ^ 2 := by
    intro n
    rw [neg_mul, ← exp_add, sq, ← exp_add]
    congr 2
    ring
  have phase : ∀ κ : ℝ, 0 < κ → (sin (s * log κ - φ - θ) = 0
      ↔ ∃ n : ℤ, κ = exp ((φ + θ + n * π) / s)) := by
    intro κ hκ
    rw [sin_eq_zero_iff]
    refine exists_congr fun n => ?_
    constructor
    · intro h
      have : log κ = (φ + θ + n * π) / s := by
        rw [eq_div_iff hs.ne']
        linarith
      rw [← this, exp_log hκ]
    · intro h
      rw [h, log_exp, mul_div_cancel₀ _ hs.ne']
      ring
  constructor
  · rintro ⟨g, hg⟩
    have hE := hg.energy_neg
    set κ := √(-E) with hκdef
    have hκ : 0 < κ := sqrt_pos.2 (neg_pos.2 hE)
    have hE' : E = -κ ^ 2 := by
      rw [hκdef, sq_sqrt (neg_pos.2 hE).le, neg_neg]
    obtain ⟨n, hn⟩ := (phase κ hκ).1 ((exists_state_iff hs hc hr hφ hκ).1 ⟨g, hE' ▸ hg⟩)
    exact ⟨n, by rw [value, ← hn, hE']⟩
  · rintro ⟨n, rfl⟩
    rw [value]
    exact (exists_state_iff hs hc hr hφ (exp_pos _)).2
      ((phase _ (exp_pos _)).2 ⟨n, rfl⟩)

/-- **The discrete scaling symmetry**: with a state of energy `E` there is one of energy
`E e^{-2π/s}`, larger in size by the factor `λ = e^{π/s}`. -/
theorem IsEfimovState.rescale (hs : 0 < s) (h : IsEfimovState s θ c E g) :
    IsEfimovState s θ c (E / exp (π / s) ^ 2)
      fun R => -√(exp (π / s)) * g (R / exp (π / s)) := by
  set l := exp (π / s) with hl
  have l0 : 0 < l := exp_pos _
  have d : ∀ R, 0 < R → HasDerivAt (fun R => -√l * g (R / l))
      (-√l * (deriv g (R / l) * (1 / l))) R := fun R hR =>
    (((h.hasDerivAt _ (div_pos hR l0)).comp R ((hasDerivAt_id R).div_const l))).const_mul _
  have sol : IsRadialSolution s (E / l ^ 2) fun R => -√l * g (R / l) := by
    refine isRadialSolution_of_hasDerivAt d fun R hR => ?_
    have h1 := ((((h.equation _ (div_pos hR l0)).comp R
      ((hasDerivAt_id R).div_const l))).mul_const (1 / l)).const_mul (-√l)
    refine h1.congr_deriv ?_
    have := l0.ne'
    have := hR.ne'
    field_simp
  refine ⟨sol, div_neg_of_neg_of_pos h.energy_neg (pow_pos l0 2), ?_, ?_⟩
  · have := (h.decays.comp (tendsto_id.atTop_div_const l0)).const_mul (-√l)
    rwa [mul_zero] at this
  · have hdiv : Tendsto (fun R => R / l) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun R : ℝ => R / l) (𝓝 0) (𝓝 0) := by
          simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).div_const l
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with R hR using div_pos hR l0
    have h1 := (h.short.comp hdiv).neg
    rw [neg_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with R hR
    have hR0 : (0 : ℝ) < R := hR
    have e : s * log (R / l) + θ = s * log R + θ - π := by
      rw [log_div hR0.ne' l0.ne', hl, log_exp, mul_sub, mul_div_cancel₀ _ hs.ne']
      ring
    have h2 := (sqrt_pos.2 hR0).ne'
    have h3 := (sqrt_pos.2 l0).ne'
    have h4 : √l ^ 2 = l := sq_sqrt l0.le
    simp only [Function.comp_apply]
    rw [e, cos_sub_pi, sqrt_div hR0.le]
    field_simp
    ring

/-- **The energies accumulate at zero** (Efimov). -/
theorem efimov_energies_accumulate (hs : 0 < s) (θ : ℝ) (hc : c ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ E g, IsEfimovState s θ c E g ∧ -ε < E := by
  obtain ⟨E₀, h0, h⟩ := exists_efimov_energies (c := c) hs θ hc
  have lim : Tendsto (fun n : ℕ => E₀ * exp (2 * π * ((-n : ℤ) : ℝ) / s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * -(2 * π / s)) atTop atBot :=
      tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg
        (neg_lt_zero.2 (div_pos two_pi_pos hs))
    have h2 := (tendsto_exp_atBot.comp h1).const_mul E₀
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply, Int.cast_neg, Int.cast_natCast]
    ring_nf
  obtain ⟨n, hn⟩ := (lim.eventually (Ioi_mem_nhds (neg_neg_of_pos hε))).exists
  obtain ⟨g, hg⟩ := (h _).2 ⟨-n, rfl⟩
  exact ⟨_, g, hg, hn⟩

/-- **The energies have no lower bound** (Thomas). -/
theorem efimov_energies_unbounded (hs : 0 < s) (θ : ℝ) (hc : c ≠ 0) (M : ℝ) :
    ∃ E g, IsEfimovState s θ c E g ∧ E < M := by
  obtain ⟨E₀, h0, h⟩ := exists_efimov_energies (c := c) hs θ hc
  have lim : Tendsto (fun n : ℕ => E₀ * exp (2 * π * ((n : ℤ) : ℝ) / s)) atTop atBot := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (2 * π / s)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos two_pi_pos hs)
    refine ((tendsto_exp_atTop.comp h1).const_mul_atTop_of_neg h0).congr fun n => ?_
    simp only [Function.comp_apply, Int.cast_natCast]
    ring_nf
  obtain ⟨n, hn⟩ := (lim.eventually_lt_atBot M).exists
  obtain ⟨g, hg⟩ := (h _).2 ⟨n, rfl⟩
  exact ⟨_, g, hg, hn⟩

/-- **Without a condition at short distances every negative energy has a normalizable state**: the
contact interaction alone does not determine the energies. -/
theorem exists_normalizable_solution (hs : 0 < s) (hE : E < 0) :
    ∃ g, IsRadialSolution s E g ∧ Tendsto g atTop (𝓝 0) ∧
      IntegrableOn (fun R => g R ^ 2) (Ioi 0) ∧ ∃ R, 0 < R ∧ g R ≠ 0 := by
  set κ := √(-E) with hκdef
  have hκ : 0 < κ := sqrt_pos.2 (neg_pos.2 hE)
  have hE' : E = -κ ^ 2 := by
    rw [hκdef, sq_sqrt (neg_pos.2 hE).le, neg_neg]
  refine ⟨macdonaldWave s κ, hE' ▸ isRadialSolution_macdonaldWave s hκ,
    tendsto_macdonaldWave_atTop s hκ, integrableOn_sq_macdonaldWave hs hκ, ?_⟩
  have := (tendsto_id.const_mul_atTop hκ).eventually (eventually_macdonaldIm_pos hs)
  obtain ⟨R, h1, h2⟩ := (this.and (eventually_gt_atTop 0)).exists
  exact ⟨R, h2, (mul_pos (sqrt_pos.2 h2) h1).ne'⟩

end PhysicsMath.AtomicPhysics.ResonantCollisions
