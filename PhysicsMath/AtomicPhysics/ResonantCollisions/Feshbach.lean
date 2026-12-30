module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import PhysicsMath.AtomicPhysics.ResonantCollisions.ContactInteraction

/-!
# Feshbach resonances: a magnetic field sets the strength of the interaction

Two atoms whose internal state can change: besides the open channel `u(r)` there is one bound state
of a closed channel, with the amplitude `c` and the energy `ν`, coupled to the open channel at
contact (units `ħ²/m = 1`):

`-u'' = E u`, `u'(0) = -u(0)/a_bg + g c`, `E c = ν c + g u(0)`.

The coupling is symmetric. Then `k cot δ = -1/a_bg + g²/(E - ν)`, at zero energy
`1/a = 1/a_bg + g²/ν`, and if the magnetic field `B` shifts the closed channel, `ν = μ(B - B₁)`,

`a(B) = a_bg (1 - Δ/(B - B₀))`, `Δ = g² a_bg/μ`, `B₀ = B₁ - Δ`:

`|a| → ∞` at `B₀` and `a = 0` at `B₀ + Δ`. Near the resonance, on the side with `a → +∞`, there is a
bound state with `κ a → 1`: its energy approaches `-1/a²`, that of a contact interaction, whatever
`g` and `a_bg` are (**universality**).

## Physical assumptions
- Input: the two-channel model with one bound state of the closed channel and a coupling of zero
  range, with `g` real; the linear dependence of `ν` on the magnetic field.

## Not covered
The atomic origin of the channels, a finite range of the coupling, inelastic losses, the
many-body problem at the resonance, two atoms in a trap.

## Main definitions
- `IsFeshbachSolution`, `IsChannelDomain`, `scatteringLength`

## Main results
- `channel_symmetric`: `⟨φ, Hψ⟩ = ⟨Hφ, ψ⟩`
- `isFeshbachPhase_iff`: `k cot δ`
- `exists_zeroEnergy_iff`, `scatteringLength_field`: **the resonance formula**
- `exists_universal_bound_state`: **universality**

## References
- H. Feshbach, *Unified theory of nuclear reactions*, Ann. Phys. **5**, 357 (1958)
- A. J. Moerdijk, B. J. Verhaar, A. Axelsson, *Resonances in ultracold collisions of ⁶Li, ⁷Li,
  and ²³Na*, Phys. Rev. A **51**, 4852 (1995)
- C. Chin, R. Grimm, P. Julienne, E. Tiesinga, *Feshbach resonances in ultracold gases*,
  Rev. Mod. Phys. **82**, 1225 (2010)
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace PhysicsMath.AtomicPhysics.ResonantCollisions

variable {abg g ν μ E k δ a B B₁ : ℝ}

/-! ### The symmetry of the coupling -/

/-- A state `(u, c)` of the two channels in the domain of the Hamiltonian: `u` and `u''` are square
integrable on `(0, ∞)`, `u` and `u'` vanish at infinity, and the condition at contact holds. -/
structure IsChannelDomain (abg g : ℝ) (u u' u'' : ℝ → ℂ) (c : ℂ) : Prop where
  /-- `u'` is the derivative of `u`. -/
  hasDerivAt : ∀ r ∈ Ici (0 : ℝ), HasDerivAt u (u' r) r
  /-- `u''` is the derivative of `u'`. -/
  hasDerivAt' : ∀ r ∈ Ici (0 : ℝ), HasDerivAt u' (u'' r) r
  /-- `u` is square integrable. -/
  memLp : MemLp u 2 (volume.restrict (Ioi 0))
  /-- `u''` is square integrable. -/
  memLp'' : MemLp u'' 2 (volume.restrict (Ioi 0))
  /-- `u` vanishes at infinity. -/
  tendsto : Tendsto u atTop (𝓝 0)
  /-- `u'` vanishes at infinity. -/
  tendsto' : Tendsto u' atTop (𝓝 0)
  /-- The condition at contact. -/
  contact : u' 0 = -u 0 / abg + g * c

/-- The domain contains states that are not zero, `u = e^{-r}` with the matching amplitude. -/
theorem isChannelDomain_exp (hg : g ≠ 0) :
    IsChannelDomain abg g (fun r => (exp (-r) : ℂ)) (fun r => -(exp (-r) : ℂ))
      (fun r => (exp (-r) : ℂ)) ((abg⁻¹ - 1) / g) := by
  have d : ∀ r : ℝ, HasDerivAt (fun r => (exp (-r) : ℂ)) (-(exp (-r) : ℂ)) r := fun r => by
    have h := (hasDerivAt_neg r).exp
    rw [mul_neg_one] at h
    simpa using h.ofReal_comp
  have m : MemLp (fun r => (exp (-r) : ℂ)) 2 (volume.restrict (Ioi 0)) := by
    refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 ?_
    refine (exp_neg_integrableOn_Ioi 0 two_pos).congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le, sq, ← exp_add]
    ring_nf
  have t : Tendsto (fun r => (exp (-r) : ℂ)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp tendsto_exp_neg_atTop_nhds_zero
    rwa [Complex.ofReal_zero] at h
  refine ⟨fun r _ => d r, fun r _ => ?_, m, m, t, by simpa using t.neg, ?_⟩
  · have h := (d r).neg
    rwa [neg_neg] at h
  · have hgc : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg
    rw [neg_zero, exp_zero, Complex.ofReal_one, mul_div_cancel₀ _ hgc]
    push_cast
    ring

/-- **The coupling at contact is symmetric**: with `H(u, c) = (-u'', ν c + g u(0))` one has
`⟨φ, Hψ⟩ = ⟨Hφ, ψ⟩`. -/
theorem channel_symmetric {u u' u'' v v' v'' : ℝ → ℂ} {c d : ℂ}
    (hu : IsChannelDomain abg g u u' u'' c) (hv : IsChannelDomain abg g v v' v'' d) :
    (∫ r in Ioi 0, conj (u r) * -v'' r) + conj c * (ν * d + g * v 0)
      = (∫ r in Ioi 0, conj (-u'' r) * v r) + conj (ν * c + g * u 0) * d := by
  have i1 : IntegrableOn (fun r => conj (u r) * v'' r) (Ioi 0) :=
    MemLp.integrable_mul hu.memLp.star hv.memLp''
  have i2 : IntegrableOn (fun r => conj (u'' r) * v r) (Ioi 0) :=
    MemLp.integrable_mul hu.memLp''.star hv.memLp
  -- Green's identity
  have d : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun r => conj (u r) * v' r - conj (u' r) * v r)
      (conj (u r) * v'' r - conj (u'' r) * v r) r := by
    intro r hr
    have h1 : HasDerivAt (fun r => conj (u r)) (conj (u' r)) r := (hu.hasDerivAt r hr).star
    have h2 : HasDerivAt (fun r => conj (u' r)) (conj (u'' r)) r := (hu.hasDerivAt' r hr).star
    refine ((h1.mul (hv.hasDerivAt' r hr)).sub (h2.mul (hv.hasDerivAt r hr))).congr_deriv ?_
    ring
  have lim : Tendsto (fun r => conj (u r) * v' r - conj (u' r) * v r) atTop (𝓝 0) := by
    have c1 := (Complex.continuous_conj.tendsto 0).comp hu.tendsto
    have c2 := (Complex.continuous_conj.tendsto 0).comp hu.tendsto'
    simpa using (c1.mul hv.tendsto').sub (c2.mul hv.tendsto)
  have green := integral_Ioi_of_hasDerivAt_of_tendsto' d (i1.sub i2) lim
  rw [integral_sub i1 i2, hv.contact, hu.contact] at green
  have e1 : ∫ r in Ioi 0, conj (u r) * -v'' r = -∫ r in Ioi 0, conj (u r) * v'' r := by
    simp only [mul_neg, integral_neg]
  have e2 : ∫ r in Ioi 0, conj (-u'' r) * v r = -∫ r in Ioi 0, conj (u'' r) * v r := by
    simp only [map_neg, neg_mul, integral_neg]
  rw [e1, e2]
  simp only [map_add, map_mul, map_div₀, map_neg, Complex.conj_ofReal] at green ⊢
  linear_combination -green

/-! ### Stationary states -/

/-- A stationary state of the two channels with the energy `E`. As for `IsContactSolution`, the
equation is asked for all real `r`. -/
structure IsFeshbachSolution (abg g ν E : ℝ) (u : ℝ → ℝ) (c : ℝ) : Prop where
  /-- `u` is differentiable. -/
  hasDerivAt : ∀ r, HasDerivAt u (deriv u r) r
  /-- The equation of the open channel. -/
  equation : ∀ r, HasDerivAt (deriv u) (-E * u r) r
  /-- The condition at contact. -/
  contact : deriv u 0 = -u 0 / abg + g * c
  /-- The equation of the closed channel. -/
  closed : E * c = ν * c + g * u 0

/-- A scattering state with the phase shift `δ`. -/
def IsFeshbachPhase (abg g ν k δ : ℝ) : Prop :=
  ∃ A c : ℝ, A ≠ 0 ∧ IsFeshbachSolution abg g ν (k ^ 2) (fun r => A * sin (k * r + δ)) c

/-- **`k cot δ = -1/a_bg + g²/(E - ν)`** with `E = k²`. -/
theorem isFeshbachPhase_iff (hν : k ^ 2 ≠ ν) :
    IsFeshbachPhase abg g ν k δ ↔ k * cos δ = sin δ * (-1 / abg + g ^ 2 / (k ^ 2 - ν)) := by
  have hE : k ^ 2 - ν ≠ 0 := sub_ne_zero.2 hν
  have d : ∀ A r, HasDerivAt (fun r => A * sin (k * r + δ)) (A * k * cos (k * r + δ)) r := by
    intro A r
    have h : HasDerivAt (fun r => k * r + δ) k r := by
      simpa using ((hasDerivAt_id r).const_mul k).add_const δ
    exact (h.sin.const_mul A).congr_deriv (by ring)
  have d' : ∀ A r, HasDerivAt (fun r => A * k * cos (k * r + δ))
      (-k ^ 2 * (A * sin (k * r + δ))) r := by
    intro A r
    have h : HasDerivAt (fun r => k * r + δ) k r := by
      simpa using ((hasDerivAt_id r).const_mul k).add_const δ
    exact (h.cos.const_mul (A * k)).congr_deriv (by ring)
  have dv : ∀ A, deriv (fun r => A * sin (k * r + δ)) = fun r => A * k * cos (k * r + δ) :=
    fun A => funext fun r => (d A r).deriv
  constructor
  · rintro ⟨A, c, hA, h⟩
    have h1 := h.contact
    have h2 := h.closed
    rw [dv] at h1
    simp only [mul_zero, zero_add] at h1 h2
    have hc : c = g * (A * sin δ) / (k ^ 2 - ν) := by
      rw [eq_div_iff hE]
      linear_combination h2
    refine mul_left_cancel₀ hA ?_
    rw [← mul_assoc, h1, hc]
    ring
  · intro h
    refine ⟨1, g * (1 * sin δ) / (k ^ 2 - ν), one_ne_zero, fun r => ?_, fun r => ?_, ?_, ?_⟩
    · rw [dv]
      exact d 1 r
    · rw [dv]
      exact d' 1 r
    · rw [dv]
      simp only [mul_zero, zero_add, one_mul]
      rw [h]
      ring
    · simp only [mul_zero, zero_add]
      field_simp
      ring

/-! ### Zero energy and the magnetic field -/

/-- The scattering length `a_bg ν/(ν + g² a_bg)`. -/
noncomputable def scatteringLength (abg g ν : ℝ) : ℝ :=
  abg * ν / (ν + g ^ 2 * abg)

/-- **At zero energy** there is a state `u = r - a` exactly if `a` is the scattering length, that
is `1/a = 1/a_bg + g²/ν`. -/
theorem exists_zeroEnergy_iff (habg : abg ≠ 0) (hν : ν ≠ 0) (hres : ν + g ^ 2 * abg ≠ 0) :
    (∃ c, IsFeshbachSolution abg g ν 0 (fun r => r - a) c) ↔ a = scatteringLength abg g ν := by
  have dv : deriv (fun r : ℝ => r - a) = fun _ => 1 :=
    funext fun r => ((hasDerivAt_id r).sub_const a).deriv
  have key : ∀ c, (0 * c = ν * c + g * (0 - a) ↔ c = g * a / ν) := by
    intro c
    rw [eq_div_iff hν]
    constructor <;> intro h <;> linear_combination -h
  have fin : (1 = -(0 - a) / abg + g * (g * a / ν)) ↔ a = scatteringLength abg g ν := by
    have e : -(0 - a) / abg + g * (g * a / ν) = a * (ν + g ^ 2 * abg) / (abg * ν) := by
      field_simp
      ring
    rw [e, eq_div_iff (mul_ne_zero habg hν), one_mul, scatteringLength, eq_div_iff hres]
    exact eq_comm
  constructor
  · rintro ⟨c, h⟩
    have h1 := h.contact
    have h2 := h.closed
    rw [dv] at h1
    rw [(key c).1 h2] at h1
    exact fin.1 h1
  · intro h
    refine ⟨g * a / ν, fun r => ?_, fun r => ?_, ?_, (key _).2 rfl⟩
    · rw [dv]
      exact (hasDerivAt_id r).sub_const a
    · rw [dv]
      simpa using hasDerivAt_const r (1 : ℝ)
    · rw [dv]
      exact fin.2 h

/-- The inverse scattering length is `1/a_bg + g²/ν`. -/
theorem inv_scatteringLength (habg : abg ≠ 0) (hν : ν ≠ 0) :
    (scatteringLength abg g ν)⁻¹ = abg⁻¹ + g ^ 2 / ν := by
  rw [scatteringLength, inv_div]
  field_simp

/-- **The resonance formula** `a(B) = a_bg (1 - Δ/(B - B₀))` with `Δ = g² a_bg/μ` and
`B₀ = B₁ - Δ`. -/
theorem scatteringLength_field (hμ : μ ≠ 0) (hB : B ≠ B₁ - g ^ 2 * abg / μ) :
    scatteringLength abg g (μ * (B - B₁))
      = abg * (1 - (g ^ 2 * abg / μ) / (B - (B₁ - g ^ 2 * abg / μ))) := by
  set Δ := g ^ 2 * abg / μ with hΔ
  have hg : g ^ 2 * abg = μ * Δ := by
    rw [hΔ]
    field_simp
  have h0 : B - (B₁ - Δ) ≠ 0 := sub_ne_zero.2 hB
  have h1 : μ * (B - B₁) + g ^ 2 * abg = μ * (B - (B₁ - Δ)) := by
    rw [hg]
    ring
  rw [scatteringLength, h1]
  field_simp
  ring

/-- The scattering length vanishes at `B = B₀ + Δ = B₁`. -/
theorem scatteringLength_field_zero : scatteringLength abg g (μ * (B₁ - B₁)) = 0 := by
  simp [scatteringLength]

/-- **`|a|` diverges at the resonance**. -/
theorem tendsto_abs_scatteringLength (habg : abg ≠ 0) (hg : g ≠ 0) :
    Tendsto (fun ν => |scatteringLength abg g ν|) (𝓝[≠] (-(g ^ 2 * abg))) atTop := by
  have hr : g ^ 2 * abg ≠ 0 := mul_ne_zero (pow_ne_zero 2 hg) habg
  have num : Tendsto (fun ν => |abg * ν|) (𝓝[≠] (-(g ^ 2 * abg)))
      (𝓝 |abg * -(g ^ 2 * abg)|) :=
    ((continuous_const.mul continuous_id).abs.tendsto _).mono_left nhdsWithin_le_nhds
  have den : Tendsto (fun ν => |ν + g ^ 2 * abg|) (𝓝[≠] (-(g ^ 2 * abg))) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := ((continuous_add_const (g ^ 2 * abg)).abs.tendsto (-(g ^ 2 * abg)))
      rw [neg_add_cancel, abs_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact abs_pos.2 fun h => hx (eq_neg_of_add_eq_zero_left h)
  have h := Tendsto.pos_mul_atTop (abs_pos.2 (mul_ne_zero habg (neg_ne_zero.2 hr))) num
    den.inv_tendsto_nhdsGT_zero
  refine h.congr fun x => ?_
  simp only [scatteringLength, div_eq_mul_inv, Pi.inv_apply, abs_mul, abs_inv]

/-! ### The bound state near the resonance -/

/-- A bound state of energy `-κ²`, `u = e^{-κr}`, if `κ = 1/a_bg + g²/(κ² + ν)`. -/
theorem isFeshbachSolution_exp {κ : ℝ} (hν : κ ^ 2 + ν ≠ 0)
    (hκ : κ = abg⁻¹ + g ^ 2 / (κ ^ 2 + ν)) :
    IsFeshbachSolution abg g ν (-κ ^ 2) (fun r => exp (-(κ * r))) (-g / (κ ^ 2 + ν)) := by
  have d : ∀ r, HasDerivAt (fun r => exp (-(κ * r))) (-κ * exp (-(κ * r))) r := by
    intro r
    have h : HasDerivAt (fun r => -(κ * r)) (-κ) r := by
      have := ((hasDerivAt_id r).const_mul κ).neg
      rw [mul_one] at this
      exact this
    exact h.exp.congr_deriv (by ring)
  have dv : deriv (fun r => exp (-(κ * r))) = fun r => -κ * exp (-(κ * r)) :=
    funext fun r => (d r).deriv
  refine ⟨fun r => ?_, fun r => ?_, ?_, ?_⟩
  · rw [dv]
    exact d r
  · rw [dv]
    exact ((d r).const_mul (-κ)).congr_deriv (by ring)
  · rw [dv]
    simp only [mul_zero, neg_zero, exp_zero, mul_one]
    have e : -1 / abg + g * (-g / (κ ^ 2 + ν)) = -(abg⁻¹ + g ^ 2 / (κ ^ 2 + ν)) := by
      ring
    rw [e, ← hκ]
  · simp only [mul_zero, neg_zero, exp_zero, mul_one]
    field_simp
    ring

/-- **Universality**: as `ν` approaches the resonance from below, the scattering length tends to
`+∞` and there is a bound state `e^{-κr}` with `κ a → 1`, whatever `g` and `a_bg` are. -/
theorem exists_universal_bound_state (habg : abg ≠ 0) (hg : g ≠ 0) :
    ∃ κ : ℝ → ℝ, (∀ᶠ ν in 𝓝[<] (-(g ^ 2 * abg)), 0 < scatteringLength abg g ν ∧ 0 < κ ν ∧
        IsFeshbachSolution abg g ν (-κ ν ^ 2) (fun r => exp (-(κ ν * r)))
          (-g / (κ ν ^ 2 + ν))) ∧
      Tendsto (fun ν => κ ν * scatteringLength abg g ν) (𝓝[<] (-(g ^ 2 * abg))) (𝓝 1) := by
  set ν₀ := -(g ^ 2 * abg) with hν₀
  have hν₀0 : ν₀ ≠ 0 := neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 hg) habg)
  -- the scattering length is positive just below the resonance
  have pos : ∀ᶠ ν in 𝓝[<] ν₀, 0 < scatteringLength abg g ν ∧ ν ≠ 0 := by
    have near : ∀ᶠ ν in 𝓝[<] ν₀, 0 < ν * ν₀ := by
      have h : Tendsto (fun ν => ν * ν₀) (𝓝 ν₀) (𝓝 (ν₀ * ν₀)) :=
        (continuous_mul_const ν₀).tendsto _
      exact (h.mono_left nhdsWithin_le_nhds).eventually_const_lt (mul_self_pos.2 hν₀0)
    filter_upwards [near, self_mem_nhdsWithin] with ν h1 h2
    have hν : ν ≠ 0 := left_ne_zero_of_mul h1.ne'
    have h3 : ν + g ^ 2 * abg < 0 := by
      have : ν < ν₀ := h2
      linarith
    have h4 : ν * abg < 0 := by
      have e : ν * ν₀ = -(g ^ 2 * (ν * abg)) := by
        rw [hν₀]
        ring
      rw [e, neg_pos] at h1
      exact neg_of_mul_neg_right h1 (sq_nonneg g)
    refine ⟨div_pos_of_neg_of_neg (by linarith [mul_comm ν abg]) h3, hν⟩
  -- the solution of `κ = 1/a_bg + g²/(κ² + ν)` in `(0, 2/a)`
  have small : Tendsto (fun ν => 2 / scatteringLength abg g ν) (𝓝[<] ν₀) (𝓝 0) := by
    have h : Tendsto (fun ν => 2 * ((ν + g ^ 2 * abg) / (abg * ν))) (𝓝 ν₀) (𝓝 0) := by
      have h1 : ContinuousAt (fun ν => 2 * ((ν + g ^ 2 * abg) / (abg * ν))) ν₀ :=
        continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop)
          (mul_ne_zero habg hν₀0))
      have e : 2 * ((ν₀ + g ^ 2 * abg) / (abg * ν₀)) = 0 := by
        rw [show ν₀ + g ^ 2 * abg = 0 by rw [hν₀]; ring, zero_div, mul_zero]
      have h2 := h1.tendsto
      rwa [e] at h2
    refine (h.mono_left nhdsWithin_le_nhds).congr fun ν => ?_
    rw [scatteringLength, div_div_eq_mul_div, mul_div_assoc]
  have sign : ∀ᶠ ν in 𝓝[<] ν₀, ∀ t ∈ Icc 0 (2 / scatteringLength abg g ν),
      0 < ν * (t ^ 2 + ν) := by
    have h : Tendsto (fun ν => ν ^ 2 - |ν| * (2 / scatteringLength abg g ν) ^ 2) (𝓝[<] ν₀)
        (𝓝 (ν₀ ^ 2 - |ν₀| * 0 ^ 2)) := by
      have c1 : Tendsto (fun ν : ℝ => ν ^ 2) (𝓝[<] ν₀) (𝓝 (ν₀ ^ 2)) :=
        ((continuous_pow 2).tendsto _).mono_left nhdsWithin_le_nhds
      have c2 : Tendsto (fun ν : ℝ => |ν|) (𝓝[<] ν₀) (𝓝 |ν₀|) :=
        (continuous_abs.tendsto _).mono_left nhdsWithin_le_nhds
      exact c1.sub (c2.mul (small.pow 2))
    have h0 : 0 < ν₀ ^ 2 - |ν₀| * 0 ^ 2 := by
      rw [zero_pow two_ne_zero, mul_zero, sub_zero]
      exact pow_two_pos_of_ne_zero hν₀0
    filter_upwards [h.eventually_const_lt h0] with ν hν t ht
    have h1 : t ^ 2 ≤ (2 / scatteringLength abg g ν) ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg ν)
    have h3 : -(|ν| * t ^ 2) ≤ ν * t ^ 2 := by
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_abs_le ν) (sq_nonneg t)
    linear_combination hν + h2 + h3
  have root : ∀ᶠ ν in 𝓝[<] ν₀, ∃ t, t ∈ Ioo 0 (2 / scatteringLength abg g ν) ∧
      t = abg⁻¹ + g ^ 2 / (t ^ 2 + ν) := by
    filter_upwards [pos, sign] with ν ⟨ha, hν⟩ hs
    set a := scatteringLength abg g ν with haν
    set K := 2 / a with hK
    have hK0 : 0 < K := div_pos two_pos ha
    have ne : ∀ t ∈ Icc 0 K, t ^ 2 + ν ≠ 0 := fun t ht =>
      right_ne_zero_of_mul (hs t ht).ne'
    have inv : a⁻¹ = abg⁻¹ + g ^ 2 / ν := inv_scatteringLength habg hν
    set G := fun t : ℝ => t - abg⁻¹ - g ^ 2 / (t ^ 2 + ν) with hG
    have cont : ContinuousOn G (Icc 0 K) := by
      refine (continuousOn_id.sub continuousOn_const).sub ?_
      exact continuousOn_const.div (by fun_prop) ne
    have G0 : G 0 < 0 := by
      have e : G 0 = -a⁻¹ := by
        rw [inv]
        simp only [hG]
        ring
      rw [e]
      exact neg_neg_of_pos (inv_pos.2 ha)
    have GK : 0 < G K := by
      have h1 := hs K ⟨hK0.le, le_rfl⟩
      have h2 := ne K ⟨hK0.le, le_rfl⟩
      have e : G K = a⁻¹ + g ^ 2 * K ^ 2 / (ν * (K ^ 2 + ν)) := by
        have e1 : abg⁻¹ = a⁻¹ - g ^ 2 / ν := by
          rw [inv]
          ring
        have e2 : K = 2 * a⁻¹ := by rw [hK, div_eq_mul_inv]
        have e3 : g ^ 2 * K ^ 2 / (ν * (K ^ 2 + ν))
            = g ^ 2 / ν - g ^ 2 / (K ^ 2 + ν) := by
          field_simp
          ring
        simp only [hG]
        rw [e1, e3]
        linear_combination e2
      rw [e]
      exact add_pos_of_pos_of_nonneg (inv_pos.2 ha)
        (div_nonneg (mul_nonneg (sq_nonneg g) (sq_nonneg K)) h1.le)
    obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo hK0.le cont ⟨G0, GK⟩
    refine ⟨t, ht, ?_⟩
    simp only [hG] at h0
    linarith
  choose! κ hκ using fun ν (h : ∃ t, t ∈ Ioo 0 (2 / scatteringLength abg g ν) ∧
    t = abg⁻¹ + g ^ 2 / (t ^ 2 + ν)) => h
  have good : ∀ᶠ ν in 𝓝[<] ν₀, κ ν ∈ Ioo 0 (2 / scatteringLength abg g ν) ∧
      κ ν = abg⁻¹ + g ^ 2 / (κ ν ^ 2 + ν) := root.mono fun ν h => hκ ν h
  refine ⟨κ, ?_, ?_⟩
  · filter_upwards [good, pos, sign] with ν h ⟨ha, _⟩ hs
    have ne : κ ν ^ 2 + ν ≠ 0 :=
      right_ne_zero_of_mul (hs _ ⟨h.1.1.le, h.1.2.le⟩).ne'
    exact ⟨ha, h.1.1, isFeshbachSolution_exp ne h.2⟩
  · have κ0 : Tendsto κ (𝓝[<] ν₀) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
        (good.mono fun ν h => h.1.1.le) (good.mono fun ν h => h.1.2.le)
    have lim : Tendsto (fun ν => 1 + g ^ 2 * κ ν / (ν * (κ ν ^ 2 + ν))) (𝓝[<] ν₀) (𝓝 1) := by
      have c : Tendsto (fun ν : ℝ => ν) (𝓝[<] ν₀) (𝓝 ν₀) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have h := ((κ0.const_mul (g ^ 2)).div (c.mul ((κ0.pow 2).add c)) (by
        rw [zero_pow two_ne_zero, zero_add]
        exact mul_ne_zero hν₀0 hν₀0)).const_add 1
      rw [mul_zero, zero_div, add_zero] at h
      exact h
    have h := lim.inv₀ one_ne_zero
    rw [inv_one] at h
    refine h.congr' ?_
    filter_upwards [good, pos, sign] with ν h ⟨ha, hν⟩ hs
    have h1 := hs _ ⟨h.1.1.le, h.1.2.le⟩
    have ne : κ ν ^ 2 + ν ≠ 0 := right_ne_zero_of_mul h1.ne'
    have inv := inv_scatteringLength (g := g) habg hν
    set a := scatteringLength abg g ν
    have key : κ ν * (1 + g ^ 2 * κ ν / (ν * (κ ν ^ 2 + ν))) = a⁻¹ := by
      have e : κ ν * (1 + g ^ 2 * κ ν / (ν * (κ ν ^ 2 + ν)))
          = κ ν - g ^ 2 / (κ ν ^ 2 + ν) + g ^ 2 / ν := by
        field_simp
        ring
      rw [e, inv]
      linear_combination h.2
    have h2 : 1 + g ^ 2 * κ ν / (ν * (κ ν ^ 2 + ν)) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at key
      exact (inv_pos.2 ha).ne key
    refine inv_eq_of_mul_eq_one_right ?_
    calc (1 + g ^ 2 * κ ν / (ν * (κ ν ^ 2 + ν))) * (κ ν * a)
        = κ ν * (1 + g ^ 2 * κ ν / (ν * (κ ν ^ 2 + ν))) * a := by ring
      _ = 1 := by rw [key, inv_mul_cancel₀ ha.ne']

end PhysicsMath.AtomicPhysics.ResonantCollisions
