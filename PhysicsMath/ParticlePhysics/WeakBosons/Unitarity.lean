module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import PhysicsMath.Mathematics.UnitarityCircle
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.NeutrinoElectron

/-!
# The limit of unitarity for Fermi's theory

In the expansion in partial waves `M(s, θ) = 16π ∑_l (2l+1) a_l P_l(cos θ)` the `S` matrix on the
channels of one partial wave is `1 + 2i a` with a matrix `a`. It is unitary, so that the element
between two different channels satisfies `|2 a_fi| ≤ 1`, and `|a_fi| ≤ ½`. The amplitude of
`ν_μ e⁻ → μ⁻ ν_e` for left handed electrons is isotropic in Fermi's theory, `|M| = 4√2 G s`, so
that `|a_fi| = G s/(2√2 π)`: the theory fails above `s = √2 π/G`. With the exchange of the W boson
the partial wave is `a₀ = (g²/(16π)) log(1 + s/m_W²)`, which grows only like a logarithm.

## Physical assumptions
The conservation of probability: the `S` matrix on the channels of the lowest partial wave is
unitary (channels that are not listed by name can be included in the finite type of channels);
that the modulus of the amplitude of lowest order is the modulus of the element of `a` between the
initial and the final channel (the phase of the amplitude does not matter); the free Dirac
equation and Fermi's coupling of `DecaysAndCollisions/`; the exchange of the W boson, with the
sign of the propagator of `wPropagator`.

For elastic scattering, where the two channels are the same, the condition is `|1 + 2i a| ≤ 1`,
stated as `IsElasticUnitary`. It does not apply to `ν_μ e⁻ → μ⁻ ν_e`, and no theorem of this
library uses it beyond its consequences `IsElasticUnitary.bounds`.

## Main definitions
- `IsSWave M a`: `a` is the lowest partial wave of the amplitude `M(cos θ)`
- `IsElasticUnitary a`
- `wExchangeAmplitude`

## Main results
- `sum_normSq_muonAmplitude_cm`: `∑ |amplitude|² = (4√2 G s)²`
- `isSWave_fermi_iff`, `fermi_unitarity_bound`: **`s ≤ √2 π/G`**
- `exists_fermi_unitary`: below this energy the hypotheses can be satisfied
- `sum_normSq_wExchange_cm`, `isSWave_wExchange_iff`: **`a₀ = (g²/(16π)) log(1 + s/m_W²)`**

## Not covered
The higher partial waves; the growth of the logarithm beyond the bound at exponentially large
energies, which belongs to the higher orders.

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*
- J. M. Cornwall, D. N. Levin, G. Tiktopoulos, *Derivation of gauge invariance from high-energy
  unitarity bounds on the S matrix*, Phys. Rev. D **10**, 1145 (1974)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.WeakBosons

open Matrix Complex MeasureTheory Real PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.Electroweak
open scoped RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- `a` is the partial wave `l = 0` of the amplitude `M(z)`, `z = cos θ`:
`a = ∫_{-1}^{1} M(z) dz/(32π)`, the integral existing. -/
structure IsSWave (M : ℝ → ℝ) (a : ℝ) : Prop where
  /-- The amplitude can be integrated over the angles. -/
  integrable : IntervalIntegrable M volume (-1) 1
  /-- The coefficient of `16π P_0` in the expansion. -/
  eq : a = (∫ z in (-1 : ℝ)..1, M z) / (32 * π)

/-- **The conservation of probability** for a partial wave of elastic scattering,
`|1 + 2i a| ≤ 1`: the modulus of the diagonal element of the unitary `S` matrix is at most one. -/
def IsElasticUnitary (a : ℂ) : Prop := ‖1 + 2 * I * a‖ ≤ 1

/-- The consequences: `|a| ≤ 1`, `|Re a| ≤ ½` and `|a|² ≤ Im a`. -/
theorem IsElasticUnitary.bounds {a : ℂ} (h : IsElasticUnitary a) :
    ‖a‖ ≤ 1 ∧ |a.re| ≤ 1 / 2 ∧ ‖a‖ ^ 2 ≤ a.im :=
  ⟨Mathematics.norm_le_one_of_norm_one_add_le h, Mathematics.abs_re_le_half_of_norm_one_add_le h,
    Mathematics.norm_sq_le_im_of_norm_one_add_le h⟩

/-- A constant amplitude `A` has `a₀ = A/(16π)`. -/
theorem isSWave_const_iff (A a : ℝ) : IsSWave (fun _ => A) a ↔ a = A / (16 * π) := by
  have h : (∫ _ in (-1 : ℝ)..1, A) / (32 * π) = A / (16 * π) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have := pi_ne_zero
    field_simp
    ring
  exact ⟨fun ha => ha.eq.trans h, fun ha => ⟨intervalIntegrable_const, ha.trans h.symm⟩⟩

/-! ### Fermi's theory -/

/-- **The amplitude of Fermi's theory**: summed over all spins, the square of the amplitude of
`ν_μ e⁻ → μ⁻ ν_e` in the centre of momentum frame is `(4√2 G s)²`. Only left handed particles
take part, so that this is the square of the one amplitude of fixed helicities. -/
theorem sum_normSq_muonAmplitude_cm (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (G : ℝ)
    {s : ℝ} (hs : 0 ≤ s) {k p : Momentum} (hk : ‖k‖ = √s / 2) (hp : ‖p‖ = √s / 2)
    {uμ uνe : Momentum → Fin 2 → n → ℂ} {uν ue : Fin 2 → n → ℂ}
    (hμ : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (uμ p))
    (hν : IsSpinorPair γ 0 (fourMomentum 0 k) uν)
    (hνe : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (uνe q))
    (he : IsSpinorPair γ 0 (fourMomentum 0 (-k)) ue) :
    ∑ a, ∑ b, ∑ c, ∑ d, normSq (muonAmplitude γ G (uμ p a) (uν b) (uνe (-p) c) (ue d))
      = (4 * √2 * G * s) ^ 2 := by
  have h1 := chargedSquare_eq h hcard G k p hμ hν hνe he
  rw [chargedSquare, hk, hp, div_pow, sq_sqrt hs] at h1
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
  rw [mul_pow, mul_pow, mul_pow, h2]
  linear_combination (2 : ℝ) * h1

/-- **The partial wave of Fermi's theory**: `a₀ = G s/(2√2 π)`. -/
theorem isSWave_fermi_iff (G s a : ℝ) :
    IsSWave (fun _ => 4 * √2 * G * s) a ↔ a = G * s / (2 * √2 * π) := by
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
  have : (√2 : ℝ) ≠ 0 := (sqrt_pos.2 two_pos).ne'
  have := pi_ne_zero
  rw [isSWave_const_iff, show 4 * √2 * G * s / (16 * π) = G * s / (2 * √2 * π) by
    field_simp
    rw [h2]
    ring]

/-- **Fermi's theory breaks down**: let `1 + 2ia` be unitary on the channels of the lowest partial
wave, and let the amplitude of lowest order give the modulus of the element between two different
channels `i` (`ν_μ e⁻`) and `f` (`μ⁻ ν_e`). Then `s ≤ √2 π/G`. -/
theorem fermi_unitarity_bound {G s : ℝ} (hG : 0 < G) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : Matrix ι ι ℂ} (hS : 1 + (2 * I) • a ∈ unitaryGroup ι ℂ) {f i : ι} (hfi : f ≠ i)
    (ha : IsSWave (fun _ => 4 * √2 * G * s) ‖a f i‖) : s ≤ √2 * π / G := by
  have h1 := Mathematics.norm_le_half_of_unitary hS hfi
  rw [(isSWave_fermi_iff G s _).1 ha] at h1
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
  have h0 : (0 : ℝ) < 2 * √2 * π := by positivity
  rw [div_le_iff₀ h0] at h1
  rw [le_div_iff₀ hG]
  linear_combination h1

/-- **The hypotheses can be satisfied** up to the bound: for `0 ≤ s ≤ √2 π/G` there is a unitary
matrix of two channels with the partial wave of Fermi's theory. -/
theorem exists_fermi_unitary {G s : ℝ} (hG : 0 < G) (hs : 0 ≤ s) (h : s ≤ √2 * π / G) :
    ∃ a : Matrix (Fin 2) (Fin 2) ℂ, 1 + (2 * I) • a ∈ unitaryGroup (Fin 2) ℂ
      ∧ IsSWave (fun _ => 4 * √2 * G * s) ‖a 1 0‖ := by
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
  have h0 : (0 : ℝ) < 2 * √2 * π := by positivity
  have ht : G * s / (2 * √2 * π) ≤ 1 / 2 := by
    rw [le_div_iff₀ hG] at h
    rw [div_le_iff₀ h0]
    linear_combination h
  obtain ⟨a, ha, hn⟩ := Mathematics.exists_unitary_norm_eq
    (div_nonneg (mul_nonneg hG.le hs) h0.le) ht
  exact ⟨a, ha, (isSWave_fermi_iff G s _).2 hn⟩

/-! ### With the W boson -/

/-- The amplitude with the exchange of a W boson of mass `m` and coupling `g`,
`g² s/(m² - t)` with `t = -s (1 - cos θ)/2`. -/
noncomputable def wExchangeAmplitude (g m s z : ℝ) : ℝ := g ^ 2 * s / (m ^ 2 + s * (1 - z) / 2)

/-- At energies far below the mass of the boson it is Fermi's amplitude `4√2 G s`, times the
propagator `m²/(m² - t)`. -/
theorem wExchangeAmplitude_eq_fermi {g v : ℝ} (hg : g ≠ 0) (hv : v ≠ 0) (s z : ℝ) :
    wExchangeAmplitude g (wMass g v) s z = 4 * √2 * fermiCouplingOfW g v * s
      * (wMass g v ^ 2 / (wMass g v ^ 2 + s * (1 - z) / 2)) := by
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
  have hm : wMass g v ≠ 0 := div_ne_zero (mul_ne_zero hg hv) two_ne_zero
  have h1 : 4 * √2 * fermiCouplingOfW g v * wMass g v ^ 2 = g ^ 2 := by
    rw [fermiCouplingOfW]
    field_simp
    rw [h2]
    ring
  rw [wExchangeAmplitude, ← h1]
  ring

/-- The square of the amplitude with the propagator of the W boson, summed over all spins, is the
square of `wExchangeAmplitude` with `g² = 4√2 G m²`. -/
theorem sum_normSq_wExchange_cm (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    {g G m s : ℝ} (hg : g ^ 2 = 4 * √2 * G * m ^ 2) (hs : 0 < s) {k p : Momentum}
    (hk : ‖k‖ = √s / 2) (hp : ‖p‖ = √s / 2)
    {uμ uνe : Momentum → Fin 2 → n → ℂ} {uν ue : Fin 2 → n → ℂ}
    (hμ : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (uμ p))
    (hν : IsSpinorPair γ 0 (fourMomentum 0 k) uν)
    (hνe : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (uνe q))
    (he : IsSpinorPair γ 0 (fourMomentum 0 (-k)) ue) :
    wPropagator m k p ^ 2
        * ∑ a, ∑ b, ∑ c, ∑ d, normSq (muonAmplitude γ G (uμ p a) (uν b) (uνe (-p) c) (ue d))
      = wExchangeAmplitude g m s (⟪k, p⟫ / (‖k‖ * ‖p‖)) ^ 2 := by
  have hw : 0 < √s / 2 := div_pos (sqrt_pos.2 hs) two_pos
  have hsq : ‖k‖ * ‖p‖ = s / 4 := by
    rw [hk, hp]
    linear_combination (1 / 4 : ℝ) * sq_sqrt hs.le
  have ht : m ^ 2 - minkowski (fourMomentum 0 k - fourMomentum 0 p)
        (fourMomentum 0 k - fourMomentum 0 p)
      = m ^ 2 + s * (1 - ⟪k, p⟫ / (‖k‖ * ‖p‖)) / 2 := by
    rw [minkowski_transfer, hsq]
    have := hs.ne'
    field_simp
    ring
  rw [sum_normSq_muonAmplitude_cm h hcard G hs.le hk hp hμ hν hνe he, wPropagator, ht,
    wExchangeAmplitude, hg]
  ring

/-- **The partial wave with the W boson** grows only like a logarithm:
`a₀ = (g²/(16π)) log(1 + s/m²)`. -/
theorem isSWave_wExchange_iff (g : ℝ) {m s : ℝ} (hm : m ≠ 0) (hs : 0 ≤ s) (a : ℝ) :
    IsSWave (wExchangeAmplitude g m s) a ↔ a = g ^ 2 / (16 * π) * Real.log (1 + s / m ^ 2) := by
  have hm2 : 0 < m ^ 2 := pow_two_pos_of_ne_zero hm
  have hpos : ∀ z ∈ Set.uIcc (-1 : ℝ) 1, 0 < m ^ 2 + s * (1 - z) / 2 := by
    intro z hz
    rw [Set.uIcc_of_le (by norm_num)] at hz
    exact add_pos_of_pos_of_nonneg hm2
      (div_nonneg (mul_nonneg hs (sub_nonneg.2 hz.2)) two_pos.le)
  have hi : IntervalIntegrable (wExchangeAmplitude g m s) volume (-1) 1 :=
    (continuousOn_const.div (by fun_prop) fun z hz => (hpos z hz).ne').intervalIntegrable
  have hd : ∀ z ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt
      (fun z => -(2 * g ^ 2) * Real.log (m ^ 2 + s * (1 - z) / 2))
      (wExchangeAmplitude g m s z) z := by
    intro z hz
    have h1 : HasDerivAt (fun z => m ^ 2 + s * (1 - z) / 2) (-(s / 2)) z := by
      have h2 := ((((hasDerivAt_id' z).const_sub 1).const_mul s).div_const 2).const_add (m ^ 2)
      exact h2.congr_deriv (by ring)
    refine ((h1.log (hpos z hz).ne').const_mul (-(2 * g ^ 2))).congr_deriv ?_
    rw [wExchangeAmplitude]
    have := (hpos z hz).ne'
    field_simp
  have hval : (∫ z in (-1 : ℝ)..1, wExchangeAmplitude g m s z) / (32 * π)
      = g ^ 2 / (16 * π) * Real.log (1 + s / m ^ 2) := by
    have e1 : m ^ 2 + s * (1 - 1) / 2 = m ^ 2 := by ring
    have e2 : m ^ 2 + s * (1 - -1) / 2 = m ^ 2 * (1 + s / m ^ 2) := by
      field_simp
      ring
    have h1 : (1 + s / m ^ 2) ≠ 0 :=
      (add_pos_of_pos_of_nonneg one_pos (div_nonneg hs hm2.le)).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, e1, e2, Real.log_mul hm2.ne' h1]
    have := pi_ne_zero
    field_simp
    ring
  exact ⟨fun ha => ha.eq.trans hval, fun ha => ⟨hi, ha.trans hval.symm⟩⟩

end PhysicsMath.ParticlePhysics.WeakBosons
