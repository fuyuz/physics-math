module

public import PhysicsMath.NuclearPhysics.DoubleBeta.EffectiveMass
public import PhysicsMath.ParticlePhysics.DiracEquation.Chirality
public import PhysicsMath.ParticlePhysics.DiracEquation.Representations

/-!
# Double beta decay without neutrinos: only the Majorana mass survives

In the double beta decay without neutrinos one neutron emits a neutrino which another neutron
absorbs, and only two electrons leave the nucleus (Furry). Both vertices are those of the weak
interaction and emit an electron, so the propagator `(q̸ + m)/(q² - m²)` of a Majorana neutrino
stands between two projectors on the **same** chirality,

`P_L (q̸ + m) P_L = m P_L`.

So the momentum term drops out, and with the mixing `U_ei` the amplitude is proportional to
`∑ U_ei² m_i/(q² - m_i²)`. It vanishes if all neutrinos are massless, and two states of equal mass
with `U_e1² = -U_e2²`, which make up one Dirac neutrino, cancel. For momenta large compared with the
masses it is `∑ U_ei² m_i/q²`, whose modulus is the effective mass of `EffectiveMass.lean` over
`|q²|`.

## Physical assumptions
- **Input that describes a model**: the neutrinos are Majorana particles with the propagator
  `(q̸ + m_i)/(q² - m_i²)` (without the factor `i`), both vertices are left-handed, and the electron
  neutrino is `∑ U_ei ν_i`. After the charge conjugation at the second vertex, the propagator
  stands between two left-handed projectors; this step of the Wick contraction is part of the input.
- No other mechanism of the decay.

## Main definitions
- `neutrinoExchange γ U m q`

## Main results
- `chiral_propagator_chiral`: `P_L (q̸ + m) P_L = m P_L`
- `neutrinoExchange_eq`
- `neutrinoExchange_eq_zero_of_massless`, `neutrinoExchange_dirac_pair`
- `tendsto_mul_exchange_coefficient`

## Not covered
The integral over the momentum of the neutrino and the nuclear matrix elements, the Wick
contraction of the quantized fields, right-handed currents and other mechanisms.

## References
- W. H. Furry, *On Transition Probabilities in Double Beta-Disintegration*, Phys. Rev. **56**,
  1184 (1939), doi 10.1103/PhysRev.56.1184
- W. Rodejohann, *Neutrino-less double beta decay and particle physics*, Int. J. Mod. Phys. E
  **20**, 1833 (2011), doi 10.1142/S0218301311020186
-/

@[expose] public section

open Matrix Finset Filter PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.SpaceTime.Minkowski
open scoped Topology

namespace PhysicsMath.NuclearPhysics

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] {γ : Fin 4 → Matrix n n ℂ}

/-- The sum over the exchanged neutrinos `∑ U_i² P_L (q̸ + m_i) P_L/(q² - m_i²)`. -/
noncomputable def neutrinoExchange (γ : Fin 4 → Matrix n n ℂ) (U : ι → ℂ) (m : ι → ℝ)
    (q : FourVector) : Matrix n n ℂ :=
  ∑ i, (U i ^ 2 / ((minkowski q q - m i ^ 2 : ℝ) : ℂ))
    • (chiralMinus γ * (slash γ q + (m i : ℂ) • 1) * chiralMinus γ)

omit [Fintype ι] in
/-- **Between two left-handed projectors only the mass survives.** -/
theorem chiral_propagator_chiral (h : IsClifford γ) (q : FourVector) (m : ℝ) :
    chiralMinus γ * (slash γ q + (m : ℂ) • 1) * chiralMinus γ = (m : ℂ) • chiralMinus γ := by
  have h5 := h.gamma5_mul_self
  have h0 : chiralMinus γ * chiralPlus γ = 0 := by
    simp only [chiralMinus, chiralPlus, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h5]
    module
  have h1 : chiralMinus γ * chiralMinus γ = chiralMinus γ := by
    simp only [chiralMinus, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, h5]
    module
  have h2 : slash γ q * chiralMinus γ = chiralPlus γ * slash γ q := by
    simp only [slash, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      h.gamma_mul_chiralMinus]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h0,
    Matrix.zero_mul, zero_add, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h1]

/-- **The amplitude is proportional to `∑ U_i² m_i/(q² - m_i²)`.** -/
theorem neutrinoExchange_eq (h : IsClifford γ) (U : ι → ℂ) (m : ι → ℝ) (q : FourVector) :
    neutrinoExchange γ U m q
      = (∑ i, U i ^ 2 * m i / ((minkowski q q - m i ^ 2 : ℝ) : ℂ)) • chiralMinus γ := by
  rw [neutrinoExchange, sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [chiral_propagator_chiral h, smul_smul, div_mul_eq_mul_div]

/-- Massless neutrinos give no decay without neutrinos. -/
theorem neutrinoExchange_eq_zero_of_massless (h : IsClifford γ) (U : ι → ℂ) {m : ι → ℝ}
    (hm : ∀ i, m i = 0) (q : FourVector) : neutrinoExchange γ U m q = 0 := by
  simp [neutrinoExchange_eq h, hm]

/-- **A Dirac neutrino does not contribute**: two Majorana states of equal mass with
`U_1² = -U_2²` cancel. -/
theorem neutrinoExchange_dirac_pair (h : IsClifford γ) {U : Fin 2 → ℂ} {m : Fin 2 → ℝ}
    (hU : U 0 ^ 2 = -U 1 ^ 2) (hm : m 0 = m 1) (q : FourVector) :
    neutrinoExchange γ U m q = 0 := by
  rw [neutrinoExchange_eq h, Fin.sum_univ_two, hU, hm, neg_mul, neg_div, neg_add_cancel,
    zero_smul]

/-- **For large momenta the effective mass appears**: `q² ∑ U_i² m_i/(q² - m_i²) → ∑ U_i² m_i`
for spacelike `q² → -∞`. -/
theorem tendsto_mul_exchange_coefficient (U : ι → ℂ) (m : ι → ℝ) :
    Tendsto (fun x : ℝ => (x : ℂ) * ∑ i, U i ^ 2 * m i / ((x - m i ^ 2 : ℝ) : ℂ)) atBot
      (𝓝 (∑ i, U i ^ 2 * m i)) := by
  have h : ∀ i, Tendsto (fun x : ℝ => (x : ℂ) * (U i ^ 2 * m i / ((x - m i ^ 2 : ℝ) : ℂ))) atBot
      (𝓝 (U i ^ 2 * m i)) := by
    intro i
    have h1 : Tendsto (fun x : ℝ => (1 - m i ^ 2 * x⁻¹)⁻¹) atBot (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atBot_zero.const_mul (m i ^ 2))
      rw [mul_zero, sub_zero] at this
      simpa using this.inv₀ one_ne_zero
    have h2 := (Complex.continuous_ofReal.tendsto _).comp h1
    have h3 := h2.const_mul (U i ^ 2 * m i)
    rw [Complex.ofReal_one, mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_lt_atBot 0] with x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne
    have hxm : (x : ℂ) - (m i : ℂ) ^ 2 ≠ 0 := by
      have : x - m i ^ 2 ≠ 0 := (sub_neg.2 (hx.trans_le (sq_nonneg _))).ne
      exact_mod_cast this
    rw [Function.comp_apply]
    push_cast
    field_simp
  simpa only [mul_sum] using tendsto_finsetSum univ fun i _ => h i

/-- The assumptions can be met: the chiral representation. -/
example (U : Fin 3 → ℂ) (m : Fin 3 → ℝ) (q : FourVector) :
    neutrinoExchange weylGamma U m q
      = (∑ i, U i ^ 2 * m i / ((minkowski q q - m i ^ 2 : ℝ) : ℂ)) • chiralMinus weylGamma :=
  neutrinoExchange_eq isGammaFamily_weylGamma.toIsClifford U m q

end PhysicsMath.NuclearPhysics
