module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.CondensedMatter.Superconductivity.FluxQuantization
public import PhysicsMath.CondensedMatter.Superconductivity.OneDimensional
public import PhysicsMath.Mathematics.SecondDerivativeBound
public import PhysicsMath.CondensedMatter.Superconductivity.Josephson.ShortLink

/-!
# The Josephson effect

Two superconductors separated by a weak link of length `L`.

* **From Ginzburg–Landau.** If in the link `ψ'' = 0`, with `ψ = √n₁ e^{iθ₁}` and `√n₂ e^{iθ₂}` at
  the ends, the current is `I_c sin(θ₂ - θ₁)` with `I_c = qħ√(n₁n₂)/(mL)`. Neglecting the terms
  `αψ + β|ψ|²ψ` is the limit `L ≪ ξ`: for every solution of the full one-dimensional equation the
  current differs from `I_c sin(θ₂ - θ₁)` by at most a constant times `L` (while `I_c ∝ 1/L`).
* **Two coupled condensates** (Feynman's model): `iħψ₁' = E₁ψ₁ + Kψ₂`, `iħψ₂' = E₂ψ₂ + Kψ₁`.
  The density `|ψ₁|²` changes at the rate `(2K/ħ)|ψ₁||ψ₂| sin(φ₂ - φ₁)`, and at an instant at which
  the densities are equal `d(φ₂ - φ₁)/dt = (E₁ - E₂)/ħ`.
* **Two junctions in a loop** enclosing the flux `Φ`: the largest total current is
  `2 I_c |cos(qΦ/(2ħ))|`.

## Physical assumptions
- The first Ginzburg–Landau equation, which follows from stationarity of the free energy, for fields
  that depend on one coordinate (`glOperator_oneDim`). It is asked for on the link only. The
  reduction to one dimension and the boundary values at the electrodes describe the junction; the
  current is computed for the given `ψ`, the field it produces is neglected.
- Feynman's two-state equations describe the system (`IsCoupledCondensates`); they are an input,
  not derived here. The energies are constant and the coupling `K` is real.
- With `E₁ - E₂ = qV`, equal densities at one instant do **not** stay equal in these equations
  (`energy_eq_of_norm_eq`): in a real junction a battery keeps the densities fixed, which the two
  equations do not describe. The alternating current of frequency `qV/h` is therefore an
  approximation: `periodic_current_of_voltage` takes `dδ/dt = qV/ħ` at all times as its hypothesis.
- For two junctions, the current-phase relation `I_c sin δ` with the gauge invariant phase `δ`
  (`weakLink_current_gauge`), equal junctions, and the self-inductance of the loop neglected.

## Main results
- `weakLink_current`, `weakLink_current_gauge`, `abs_current_sub_le`
- `IsCoupledCondensates.hasDerivAt_normSq`, `.hasDerivAt_phase_sub`, `.energy_eq_of_norm_eq`
- `periodic_current_of_voltage`
- `isGreatest_squidCurrent`

## Files
The short weak link is in `Josephson/ShortLink.lean`; this file has two coupled condensates and the
loop with two junctions.

## References
- B. D. Josephson, *Possible new effects in superconductive tunnelling*, Phys. Lett. 1 (1962) 251
- R. P. Feynman, R. B. Leighton, M. Sands, *The Feynman Lectures on Physics*, vol. III, ch. 21
- M. Tinkham, *Introduction to Superconductivity*, ch. 6
-/

@[expose] public section

open Filter Set PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff ComplexConjugate Real Topology

namespace PhysicsMath.CondensedMatter.Superconductivity

variable {M : Material} {ψ ψ' ψ'' : ℝ → ℂ} {n₁ n₂ θ₁ θ₂ L : ℝ}

/-! ### Two coupled condensates -/

/-- **Feynman's model** of a junction: two condensates with amplitudes `ψ₁`, `ψ₂`, energies `E₁`,
`E₂` and coupling `K`, obeying the Schrödinger equation of a two-state system. A description of
the system, used as an input. -/
structure IsCoupledCondensates (ħ E₁ E₂ K : ℝ) (ψ₁ ψ₂ : ℝ → ℂ) : Prop where
  ħ_pos : 0 < ħ
  /-- `iħψ₁' = E₁ψ₁ + Kψ₂`. -/
  first : ∀ t, HasDerivAt ψ₁ (-(Complex.I / ħ) * (E₁ * ψ₁ t + K * ψ₂ t)) t
  /-- `iħψ₂' = E₂ψ₂ + Kψ₁`. -/
  second : ∀ t, HasDerivAt ψ₂ (-(Complex.I / ħ) * (E₂ * ψ₂ t + K * ψ₁ t)) t

/-- The equations have solutions: the symmetric state `ψ₁ = ψ₂ = e^{-i(E+K)t/ħ}`. -/
theorem isCoupledCondensates_symmetric {ħ : ℝ} (hħ : 0 < ħ) (E K : ℝ) :
    IsCoupledCondensates ħ E E K (fun t => Complex.exp (-(Complex.I / ħ) * (E + K) * t))
      (fun t => Complex.exp (-(Complex.I / ħ) * (E + K) * t)) := by
  have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-(Complex.I / ħ) * (E + K) * t))
      (-(Complex.I / ħ) * (E * Complex.exp (-(Complex.I / ħ) * (E + K) * t)
        + K * Complex.exp (-(Complex.I / ħ) * (E + K) * t))) t := by
    intro t
    have h := ((hasDerivAt_id t).ofReal_comp.const_mul (-(Complex.I / ħ) * (E + K))).cexp
    refine h.congr_deriv ?_
    simp only [id_eq, Complex.ofReal_one]
    ring
  exact ⟨hħ, h, h⟩

namespace IsCoupledCondensates

variable {ħ E₁ E₂ K : ℝ} {ψ₁ ψ₂ : ℝ → ℂ}

theorem symm (h : IsCoupledCondensates ħ E₁ E₂ K ψ₁ ψ₂) :
    IsCoupledCondensates ħ E₂ E₁ K ψ₂ ψ₁ :=
  ⟨h.ħ_pos, h.second, h.first⟩

/-- **The current through the junction**: `d|ψ₁|²/dt = (2K/ħ) Im(ψ̄₁ψ₂)`. -/
theorem hasDerivAt_normSq (h : IsCoupledCondensates ħ E₁ E₂ K ψ₁ ψ₂) (t : ℝ) :
    HasDerivAt (fun s => ‖ψ₁ s‖ ^ 2) (2 * K / ħ * (conj (ψ₁ t) * ψ₂ t).im) t := by
  refine (h.first t).norm_sq.congr_deriv ?_
  have hħ := h.ħ_pos.ne'
  simp only [Complex.inner, neg_mul, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.add_re, Complex.add_im, Complex.div_ofReal_re,
    Complex.div_ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  field_simp
  ring

/-- With phases, `d|ψ₁|²/dt = (2K/ħ) |ψ₁||ψ₂| sin(φ₂ - φ₁)`. -/
theorem hasDerivAt_normSq_sin (h : IsCoupledCondensates ħ E₁ E₂ K ψ₁ ψ₂) {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : ∀ t, ψ₁ t = ‖ψ₁ t‖ * Complex.exp (φ₁ t * Complex.I))
    (h₂ : ∀ t, ψ₂ t = ‖ψ₂ t‖ * Complex.exp (φ₂ t * Complex.I)) (t : ℝ) :
    HasDerivAt (fun s => ‖ψ₁ s‖ ^ 2)
      (2 * K / ħ * (‖ψ₁ t‖ * ‖ψ₂ t‖ * Real.sin (φ₂ t - φ₁ t))) t := by
  refine (h.hasDerivAt_normSq t).congr_deriv (congrArg (2 * K / ħ * ·) ?_)
  have hp : ∀ (r s a b : ℝ), (conj ((r : ℂ) * Complex.exp (a * Complex.I))
      * ((s : ℂ) * Complex.exp (b * Complex.I))).im = r * s * Real.sin (b - a) := by
    intro r s a b
    rw [Real.sin_sub]
    simp only [map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  conv_lhs => rw [h₁ t, h₂ t]
  exact hp _ _ _ _

/-- The rate of the phase of the first condensate:
`dφ₁/dt = -(E₁ + K (|ψ₂|/|ψ₁|) cos(φ₂ - φ₁))/ħ`. -/
theorem deriv_phase (h : IsCoupledCondensates ħ E₁ E₂ K ψ₁ ψ₂) {φ₁ φ₂ : ℝ → ℝ} {t d : ℝ}
    (h₁ : ∀ s, ψ₁ s = ‖ψ₁ s‖ * Complex.exp (φ₁ s * Complex.I))
    (h₂ : ψ₂ t = ‖ψ₂ t‖ * Complex.exp (φ₂ t * Complex.I)) (h0 : ψ₁ t ≠ 0)
    (hd : HasDerivAt φ₁ d t) : d = -(E₁ + K * (‖ψ₂ t‖ / ‖ψ₁ t‖) * Real.cos (φ₂ t - φ₁ t)) / ħ := by
  have hr : DifferentiableAt ℝ (fun s => ‖ψ₁ s‖) t :=
    (h.first t).differentiableAt.norm ℝ h0
  set r' := deriv (fun s => ‖ψ₁ s‖) t with hr'
  have h3 : HasDerivAt ψ₁ (r' * Complex.exp (φ₁ t * Complex.I)
      + ‖ψ₁ t‖ * (Complex.exp (φ₁ t * Complex.I) * (d * Complex.I))) t := by
    have h3 := hr.hasDerivAt.ofReal_comp.mul (hd.ofReal_comp.mul_const Complex.I).cexp
    have he : ψ₁ = (fun s => ((‖ψ₁ s‖ : ℝ) : ℂ)) * fun s => Complex.exp (φ₁ s * Complex.I) := by
      funext s
      rw [Pi.mul_apply, ← h₁]
    rw [← he] at h3
    exact h3
  have h4 := (h.first t).unique h3
  have hn : ‖ψ₁ t‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hh := h.ħ_pos.ne'
  set e₁ := Complex.exp (φ₁ t * Complex.I) with he1
  have he : e₁ ≠ 0 := Complex.exp_ne_zero _
  have hrel : Complex.exp (φ₂ t * Complex.I)
      = e₁ * Complex.exp ((φ₂ t - φ₁ t : ℝ) * Complex.I) := by
    rw [he1, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h5 : -(Complex.I / ħ) * (E₁ * ‖ψ₁ t‖
        + K * (‖ψ₂ t‖ * Complex.exp ((φ₂ t - φ₁ t : ℝ) * Complex.I)))
      = r' + ‖ψ₁ t‖ * (d * Complex.I) := by
    refine mul_left_cancel₀ he ?_
    have h6 : ψ₁ t = ‖ψ₁ t‖ * e₁ := h₁ t
    have h7 : ψ₂ t = ‖ψ₂ t‖ * (e₁ * Complex.exp ((φ₂ t - φ₁ t : ℝ) * Complex.I)) := by
      rw [← hrel]
      exact h₂
    linear_combination h4 + (Complex.I / ħ * E₁) * h6 + (Complex.I / ħ * K) * h7
  have h8 := congrArg Complex.im h5
  simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.add_re,
    Complex.add_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, mul_zero, zero_div, sub_zero, add_zero, zero_add,
    mul_one, one_div] at h8
  field_simp at h8 ⊢
  linear_combination -h8

/-- **The second Josephson relation**: at an instant at which the densities are equal,
`d(φ₂ - φ₁)/dt = (E₁ - E₂)/ħ`. -/
theorem hasDerivAt_phase_sub (h : IsCoupledCondensates ħ E₁ E₂ K ψ₁ ψ₂) {φ₁ φ₂ : ℝ → ℝ} {t : ℝ}
    (h₁ : ∀ s, ψ₁ s = ‖ψ₁ s‖ * Complex.exp (φ₁ s * Complex.I))
    (h₂ : ∀ s, ψ₂ s = ‖ψ₂ s‖ * Complex.exp (φ₂ s * Complex.I)) (hd₁ : DifferentiableAt ℝ φ₁ t)
    (hd₂ : DifferentiableAt ℝ φ₂ t) (heq : ‖ψ₁ t‖ = ‖ψ₂ t‖) (h0 : ψ₁ t ≠ 0) :
    HasDerivAt (fun s => φ₂ s - φ₁ s) ((E₁ - E₂) / ħ) t := by
  have h0' : ψ₂ t ≠ 0 := norm_ne_zero_iff.1 (heq ▸ norm_ne_zero_iff.2 h0)
  have e₁ := h.deriv_phase h₁ (h₂ t) h0 hd₁.hasDerivAt
  have e₂ := h.symm.deriv_phase h₂ (h₁ t) h0' hd₂.hasDerivAt
  refine (hd₂.hasDerivAt.sub hd₁.hasDerivAt).congr_deriv ?_
  have hn : ‖ψ₂ t‖ ≠ 0 := norm_ne_zero_iff.2 h0'
  have hcos : Real.cos (φ₁ t - φ₂ t) = Real.cos (φ₂ t - φ₁ t) := by
    rw [← Real.cos_neg, neg_sub]
  rw [e₁, e₂, heq, div_self hn, hcos]
  ring

/-- **Equal densities do not persist** in the two-state model: if `|ψ₁| = |ψ₂| ≠ 0` on an open set
of times and `K ≠ 0`, then `E₁ = E₂`. -/
theorem energy_eq_of_norm_eq (h : IsCoupledCondensates ħ E₁ E₂ K ψ₁ ψ₂) (hK : K ≠ 0) {s : Set ℝ}
    (hs : IsOpen s) (heq : ∀ t ∈ s, ‖ψ₁ t‖ = ‖ψ₂ t‖) {t : ℝ} (ht : t ∈ s) (h0 : ψ₁ t ≠ 0) :
    E₁ = E₂ := by
  have hħ := h.ħ_pos.ne'
  set w : ℝ → ℂ := fun t => conj (ψ₁ t) * ψ₂ t with hw
  have him : ∀ u ∈ s, (w u).im = 0 := by
    intro u hu
    have h1 := h.hasDerivAt_normSq u
    have h2 := h.symm.hasDerivAt_normSq u
    have h3 : (fun v => ‖ψ₁ v‖ ^ 2) =ᶠ[𝓝 u] fun v => ‖ψ₂ v‖ ^ 2 := by
      filter_upwards [hs.mem_nhds hu] with v hv
      rw [heq v hv]
    have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
    have h5 : (conj (ψ₂ u) * ψ₁ u).im = -(w u).im := by
      simp only [hw, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [h5] at h4
    have h6 : 4 * K / ħ * (w u).im = 0 := by
      simp only [hw] at h4 ⊢
      linear_combination h4
    exact (mul_eq_zero.1 h6).resolve_left (div_ne_zero (mul_ne_zero four_ne_zero hK) hħ)
  have hwd : HasDerivAt w (Complex.I / ħ * ((E₁ - E₂) * w t
      + K * ((‖ψ₂ t‖ ^ 2 : ℝ) - (‖ψ₁ t‖ ^ 2 : ℝ)))) t := by
    have hc : HasDerivAt (fun y => conj (ψ₁ y))
        (conj (-(Complex.I / ħ) * (E₁ * ψ₁ t + K * ψ₂ t))) t :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t (h.first t)
    refine (hc.mul (h.second t)).congr_deriv ?_
    simp only [hw, map_mul, map_neg, map_add, map_div₀, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have hzero : (fun u => (w u).im) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [hs.mem_nhds ht] with u hu
    exact him u hu
  have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hwd
  have h2 := h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero)
  rw [heq t ht, sub_self, mul_zero, add_zero, Complex.imCLM_apply] at h2
  have h3 : (Complex.I / ħ * ((E₁ - E₂) * w t)).im = (E₁ - E₂) / ħ * (w t).re := by
    simp only [Complex.mul_im, Complex.mul_re, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [h3] at h2
  have hre : (w t).re ≠ 0 := by
    intro hr
    have hw0 : w t = 0 := Complex.ext hr (him t ht)
    have h2' : ψ₂ t ≠ 0 := norm_ne_zero_iff.1 (heq t ht ▸ norm_ne_zero_iff.2 h0)
    exact mul_ne_zero ((map_ne_zero _).2 h0) h2' hw0
  have h4 := (mul_eq_zero.1 h2).resolve_right hre
  rw [div_eq_zero_iff, or_iff_left hħ, sub_eq_zero] at h4
  exact h4

end IsCoupledCondensates

/-- **The alternating current**: if the phase difference grows at the rate `qV/ħ`, the current
`I_c sin δ` has the period `2πħ/(qV)`, the frequency `qV/h`. -/
theorem periodic_current_of_voltage {ħ q V Ic : ℝ} {δ : ℝ → ℝ} (hħ : ħ ≠ 0)
    (h : ∀ t, HasDerivAt δ (q * V / ħ) t) :
    (∀ t, δ t = δ 0 + q * V / ħ * t) ∧
      Function.Periodic (fun t => Ic * Real.sin (δ t)) (2 * π * ħ / (q * V)) := by
  have hlin : ∀ t, δ t = δ 0 + q * V / ħ * t := by
    intro t
    have hd : ∀ s, HasDerivAt (fun s => δ s - q * V / ħ * s) 0 s := fun s => by
      have h' := (h s).sub ((hasDerivAt_id s).const_mul (q * V / ħ))
      rw [mul_one, sub_self] at h'
      exact h'
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
      t 0
    rw [mul_zero, sub_zero, sub_eq_iff_eq_add] at this
    exact this
  refine ⟨hlin, fun t => ?_⟩
  rcases eq_or_ne (q * V) 0 with h0 | h0
  · simp only [h0, div_zero, add_zero]
  have he : δ (t + 2 * π * ħ / (q * V)) = δ t + 2 * π := by
    rw [hlin, hlin t, mul_add, ← add_assoc]
    have hq := left_ne_zero_of_mul h0
    have hV := right_ne_zero_of_mul h0
    field_simp
  simp only [he, Real.sin_add_two_pi]

/-! ### Two junctions in a loop -/

/-- **The interference of two junctions.** With gauge invariant phase differences `δa`, `δb`
across the two junctions, both counted from the same electrode to the other, and
`δa - δb = 2πn - qΦ/ħ` from the loop, the total current `I_c (sin δa + sin δb)` is
`2 I_c cos(qΦ/(2ħ)) sin(δa + qΦ/(2ħ))`. -/
theorem squidCurrent_eq {ħ q Φ Ic δa δb : ℝ} {n : ℤ} (h : δa - δb = 2 * π * n - q * Φ / ħ) :
    Ic * Real.sin δa + Ic * Real.sin δb
      = 2 * Ic * Real.cos (q * Φ / (2 * ħ)) * Real.sin (δa + q * Φ / (2 * ħ)) := by
  have hhalf : q * Φ / (2 * ħ) = q * Φ / ħ / 2 := by ring
  rw [hhalf]
  set c := q * Φ / ħ / 2 with hc
  have h2 : q * Φ / ħ = 2 * c := by
    rw [hc]
    ring
  have hb : δb = (δa + c) + c - n * (2 * π) := by
    rw [h2] at h
    linear_combination -h
  have ha : δa = (δa + c) - c := by ring
  rw [hb, Real.sin_sub_int_mul_two_pi, Real.sin_add]
  conv_lhs => arg 1; arg 2; arg 1; rw [ha]
  rw [Real.sin_sub]
  ring

/-- **The largest current through two junctions** is `2 |I_c| |cos(qΦ/(2ħ))|`. -/
theorem isGreatest_squidCurrent (ħ q Φ Ic : ℝ) (n : ℤ) :
    IsGreatest (range fun δa => Ic * Real.sin δa
        + Ic * Real.sin (δa - (2 * π * n - q * Φ / ħ)))
      (2 * |Ic| * |Real.cos (q * Φ / (2 * ħ))|) := by
  have he : ∀ δa, Ic * Real.sin δa + Ic * Real.sin (δa - (2 * π * n - q * Φ / ħ))
      = 2 * Ic * Real.cos (q * Φ / (2 * ħ)) * Real.sin (δa + q * Φ / (2 * ħ)) := fun δa =>
    squidCurrent_eq (n := n) (by ring)
  have habs : |2 * Ic * Real.cos (q * Φ / (2 * ħ))|
      = 2 * |Ic| * |Real.cos (q * Φ / (2 * ħ))| := by
    rw [abs_mul, abs_mul, abs_two]
  constructor
  · rcases le_total 0 (2 * Ic * Real.cos (q * Φ / (2 * ħ))) with h | h
    · refine ⟨π / 2 - q * Φ / (2 * ħ), ?_⟩
      simp only [he]
      rw [sub_add_cancel, Real.sin_pi_div_two, mul_one, ← habs, abs_of_nonneg h]
    · refine ⟨-(π / 2) - q * Φ / (2 * ħ), ?_⟩
      simp only [he]
      rw [sub_add_cancel, Real.sin_neg, Real.sin_pi_div_two, mul_neg_one, ← habs,
        abs_of_nonpos h]
  · refine forall_mem_range.2 fun δa => ?_
    rw [he, ← habs]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- **A loop with two junctions** and no supercurrent in its arms: with `δa` the phase difference
along the first junction and `δb` against the direction of the loop along the second,
`δa - δb = 2πn - qΦ/ħ` with `Φ = ∮ A·dl`. -/
theorem exists_int_phase_sub_of_loop {ψ : Space → ℂ} {A : Space → Space} {γ : ℝ → Space}
    {a b c d : ℝ} (hψ : ContDiff ℝ 1 ψ) (hA : Continuous A) (hγ : ContDiff ℝ 1 γ)
    (hloop : γ 0 = γ 1) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ψ (γ t) ≠ 0) (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 1)
    (hj : ∀ t ∈ Icc 0 a ∪ Icc b c ∪ Icc d 1, supercurrent M ψ A (γ t) = 0) :
    ∃ n : ℤ, phaseDifference M ψ A γ a b - -phaseDifference M ψ A γ c d
      = 2 * π * n - M.q * circulation A γ 0 1 / M.ħ := by
  obtain ⟨n, hn⟩ := phaseDifference_add hψ hA hγ hloop h0 ha hab hbc hcd hd hj
  refine ⟨n, ?_⟩
  rw [sub_neg_eq_add, hn, div_mul_eq_mul_div]

end PhysicsMath.CondensedMatter.Superconductivity
