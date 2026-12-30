module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import PhysicsMath.StatisticalMechanics.QuantumTransport.Chain

/-!
# The resonant level

A site of energy `ε` sits between two half-infinite chains with the hopping `J` and is joined to
them by the hoppings `J_L` and `J_R`. A stationary state of the energy `E` solves

`-(τ n ψ (n+1) + τ (n-1) ψ (n-1)) + e n ψ n = E ψ n`,

with the hopping `τ n` on the bond between `n` and `n + 1`, here `J_L` on the bond `(-1, 0)`,
`J_R` on the bond `(0, 1)` and `J` elsewhere. In the band, `E = -2J cos k` with `0 < k < π`, there
is exactly one scattering solution with a wave of amplitude `1` coming in from the left, and with
`γ_i = J_i² sin k / J` the transmission is the formula of **Breit and Wigner**,

`|t|² = 4 γ_L γ_R / ((E - ε + (J_L² + J_R²) cos k / J)² + (γ_L + γ_R)²)`.

The transmission is at most `4 γ_L γ_R/(γ_L + γ_R)²`. It is complete exactly at resonance for
`J_L² = J_R²`, however weak the coupling.

## Physical assumptions
The stationary Schrödinger equation of the tight-binding chain; the hoppings and the site energy
describe the system.

Not covered: energies outside the band, bound states, waves from the right, more than one level,
interactions (Coulomb blockade).

## Main definitions
- `IsBondChainSolution τ e E ψ`, `IsResonantScattering`, `resonanceWidth`, `resonanceDetuning`

## Main results
- `isBondChainSolution_const`: for a constant hopping this is `IsChainSolution`
- `exists_isResonantScattering`, `isResonantScattering_unique`
- `normSq_add_normSq_resonant`: `|r|² + |t|² = 1`
- `normSq_transmission_resonant`: the formula of Breit and Wigner
- `normSq_transmission_resonant_le`, `normSq_transmission_resonant_eq_one_iff`
- `exists_resonance`: there is a resonance if `|ε J| < 2J² - J_L² - J_R²`

## References
- G. Breit, E. Wigner, *Capture of Slow Neutrons*, Phys. Rev. **49**, 519 (1936)
-/

@[expose] public section

open Complex
open scoped Real

namespace PhysicsMath.StatisticalMechanics.QuantumTransport

/-- The stationary Schrödinger equation of a chain with the hopping `τ n` on the bond between the
sites `n` and `n + 1` and the site energies `e n`. -/
def IsBondChainSolution (τ e : ℤ → ℝ) (E : ℝ) (ψ : ℤ → ℂ) : Prop :=
  ∀ n, -((τ n : ℂ) * ψ (n + 1) + (τ (n - 1) : ℂ) * ψ (n - 1)) + (e n : ℂ) * ψ n = (E : ℂ) * ψ n

/-- For a constant hopping this is the equation of `IsChainSolution`. -/
theorem isBondChainSolution_const (J : ℝ) (e : ℤ → ℝ) (E : ℝ) (ψ : ℤ → ℂ) :
    IsBondChainSolution (fun _ => J) e E ψ ↔ IsChainSolution J e E ψ := by
  refine forall_congr' fun n => ?_
  rw [← mul_add, neg_mul]

/-- The hoppings of the resonant level: `J_L` and `J_R` on the two bonds of the site `0`. -/
def resonantHopping (J JL JR : ℝ) (n : ℤ) : ℝ := if n = -1 then JL else if n = 0 then JR else J

/-- The site energies of the resonant level: `ε` at the site `0`. -/
def resonantEnergy (ε : ℝ) (n : ℤ) : ℝ := if n = 0 then ε else 0

/-- A wave comes in from the left with amplitude `1`, is reflected with `r` by the level and
transmitted with `t`. -/
def IsResonantScattering (J JL JR ε k : ℝ) (ψ : ℤ → ℂ) (r t : ℂ) : Prop :=
  IsBondChainSolution (resonantHopping J JL JR) (resonantEnergy ε) (chainEnergy J k) ψ
    ∧ HasAmplitudes k 1 ψ 1 r t 0

/-- The **width** `γ = J_i² sin k / J` that the coupling to one chain gives to the level. -/
noncomputable def resonanceWidth (J Ji k : ℝ) : ℝ := Ji ^ 2 * Real.sin k / J

/-- The **detuning** `E - ε + (J_L² + J_R²) cos k / J` of the energy from the level, which the
coupling shifts. -/
noncomputable def resonanceDetuning (J JL JR ε k : ℝ) : ℝ :=
  chainEnergy J k - ε + (JL ^ 2 + JR ^ 2) / J * Real.cos k

variable {J JL JR ε k : ℝ} {ψ φ : ℤ → ℂ} {r t r₂ t₂ : ℂ}

/-- The denominator `ε - E - (J_L² + J_R²) e^{ik}/J` of the amplitudes. -/
private noncomputable def denominator (J JL JR ε k : ℝ) : ℂ :=
  -(resonanceDetuning J JL JR ε k : ℂ)
    - (resonanceWidth J JL k + resonanceWidth J JR k : ℝ) * I

/-- The amplitude at the level. -/
private noncomputable def levelAmplitude (J JL JR ε k : ℝ) : ℂ :=
  -(2 * JL * Real.sin k * I) / denominator J JL JR ε k

private theorem wave_one (k : ℝ) : chainWave k 1 = Real.cos k + Real.sin k * I := by
  rw [chainWave, Int.cast_one, mul_one, exp_mul_I, ofReal_cos, ofReal_sin]

private theorem wave_neg_one (k : ℝ) : chainWave (-k) 1 = Real.cos k - Real.sin k * I := by
  rw [wave_one, Real.cos_neg, Real.sin_neg, ofReal_neg, neg_mul, ← sub_eq_add_neg]

private theorem energy_eq (J k : ℝ) :
    (chainEnergy J k : ℂ) = -(J : ℂ) * (chainWave k 1 + chainWave (-k) 1) := by
  rw [wave_one, wave_neg_one, chainEnergy]
  push_cast
  ring

/-- The waves solve the equation of the free chain. -/
private theorem free_wave (J k : ℝ) (A B : ℂ) (n : ℤ) :
    -((J : ℂ) * (A * chainWave k (n + 1) + B * chainWave (-k) (n + 1))
        + (J : ℂ) * (A * chainWave k (n - 1) + B * chainWave (-k) (n - 1)))
      = (chainEnergy J k : ℂ) * (A * chainWave k n + B * chainWave (-k) n) := by
  have hm : ∀ q : ℝ, chainWave q (n - 1) = chainWave q n * chainWave (-q) 1 := fun q => by
    rw [sub_eq_add_neg, chainWave_add, chainWave_neg q 1]
  have inv : chainWave k 1 * chainWave (-k) 1 = 1 := by
    rw [chainWave_neg, ← chainWave_add, add_neg_cancel, chainWave_zero]
  simp only [chainWave_add, hm, neg_neg, energy_eq]
  ring

private theorem width_sum_ne_zero (hJ : J ≠ 0) (hL : JL ≠ 0) (hk : k ∈ Set.Ioo 0 π) :
    resonanceWidth J JL k + resonanceWidth J JR k ≠ 0 := by
  have e : resonanceWidth J JL k + resonanceWidth J JR k
      = (JL ^ 2 + JR ^ 2) * Real.sin k / J := by
    rw [resonanceWidth, resonanceWidth]
    ring
  have h : 0 < JL ^ 2 + JR ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero hL) (sq_nonneg _)
  rw [e]
  exact div_ne_zero (mul_ne_zero h.ne' (Real.sin_pos_of_mem_Ioo hk).ne') hJ

private theorem denominator_ne_zero (hJ : J ≠ 0) (hL : JL ≠ 0) (hk : k ∈ Set.Ioo 0 π) :
    denominator J JL JR ε k ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [denominator, sub_im, neg_im, ofReal_im, neg_zero, mul_I_im, ofReal_re, zero_sub,
    zero_im, neg_eq_zero] at him
  exact width_sum_ne_zero hJ hL hk him

/-- The denominator in terms of the waves. -/
private theorem denominator_eq (hJ : J ≠ 0) :
    (J : ℂ) * denominator J JL JR ε k
      = (J : ℂ) * ((ε : ℂ) - chainEnergy J k) - ((JL : ℂ) ^ 2 + (JR : ℂ) ^ 2) * chainWave k 1 := by
  have hJ' : (J : ℂ) ≠ 0 := ofReal_ne_zero.2 hJ
  rw [denominator, resonanceDetuning, resonanceWidth, resonanceWidth, wave_one]
  push_cast
  field_simp
  ring

/-- The equations at the sites `-1`, `0` and `1` determine the amplitudes. -/
private theorem amplitudes_of_isResonantScattering (hJ : J ≠ 0) (hL : JL ≠ 0)
    (hk : k ∈ Set.Ioo 0 π) (h : IsResonantScattering J JL JR ε k ψ r t) :
    ψ 0 = levelAmplitude J JL JR ε k ∧ r = JL * levelAmplitude J JL JR ε k / J - 1
      ∧ t = JR * levelAmplitude J JL JR ε k / J := by
  obtain ⟨hsol, hamp⟩ := h
  have hJ' : (J : ℂ) ≠ 0 := ofReal_ne_zero.2 hJ
  have left : ∀ n : ℤ, n ≤ -1 → ψ n = 1 * chainWave k n + r * chainWave (-k) n := hamp.left
  have right : ∀ n : ℤ, 1 ≤ n → ψ n = t * chainWave k n + 0 * chainWave (-k) n := hamp.right
  -- the site `-1`
  have eL : (JL : ℂ) * ψ 0 = J * (1 + r) := by
    have e := hsol (-1)
    have f := free_wave J k 1 r (-1)
    norm_num [resonantHopping, resonantEnergy] at e f
    rw [left (-1) le_rfl, left (-2) (by norm_num), one_mul] at e
    linear_combination f - e
  -- the site `1`
  have eR : (JR : ℂ) * ψ 0 = J * t := by
    have e := hsol 1
    have f := free_wave J k t 0 1
    norm_num [resonantHopping, resonantEnergy] at e f
    rw [right 1 le_rfl, right 2 (by norm_num), zero_mul, add_zero, zero_mul, add_zero] at e
    linear_combination f - e
  -- the level
  have e0 : -((JR : ℂ) * (t * chainWave k 1)
        + (JL : ℂ) * (chainWave (-k) (-1) * r + chainWave k (-1))) + (ε : ℂ) * ψ 0
      = chainEnergy J k * ψ 0 := by
    have e := hsol 0
    norm_num [resonantHopping, resonantEnergy] at e
    rw [right 1 le_rfl, left (-1) le_rfl] at e
    linear_combination e
  have w1 : chainWave k (-1) = chainWave (-k) 1 := (chainWave_neg k 1).symm
  have w2 : chainWave (-k) (-1) = chainWave k 1 := by rw [chainWave_neg, neg_neg]
  rw [w1, w2] at e0
  have c : ψ 0 = levelAmplitude J JL JR ε k := by
    rw [levelAmplitude, eq_div_iff (denominator_ne_zero hJ hL hk)]
    refine mul_left_cancel₀ hJ' ?_
    have d := denominator_eq (JL := JL) (JR := JR) (ε := ε) (k := k) hJ
    have w : chainWave (-k) 1 = chainWave k 1 - 2 * Real.sin k * I := by
      rw [wave_neg_one, wave_one]
      ring
    linear_combination ψ 0 * d + J * e0 - JL * chainWave k 1 * eL - JR * chainWave k 1 * eR
      + J * JL * w
  refine ⟨c, ?_, ?_⟩
  · rw [eq_sub_iff_add_eq, eq_div_iff hJ', ← c]
    linear_combination -eL
  · rw [eq_div_iff hJ', ← c]
    linear_combination -eR

/-- **A scattering solution exists.** -/
theorem exists_isResonantScattering (hJ : J ≠ 0) (hL : JL ≠ 0) (hR : JR ≠ 0)
    (hk : k ∈ Set.Ioo 0 π) :
    ∃ (ψ : ℤ → ℂ) (r t : ℂ), IsResonantScattering J JL JR ε k ψ r t := by
  have hJ' : (J : ℂ) ≠ 0 := ofReal_ne_zero.2 hJ
  have hL' : (JL : ℂ) ≠ 0 := ofReal_ne_zero.2 hL
  have hR' : (JR : ℂ) ≠ 0 := ofReal_ne_zero.2 hR
  set c := levelAmplitude J JL JR ε k with hc
  set r := JL * c / J - 1 with hr
  set t := JR * c / J with ht
  set ψ : ℤ → ℂ := fun n => if n ≤ -1 then 1 * chainWave k n + r * chainWave (-k) n
    else if n = 0 then c else t * chainWave k n + 0 * chainWave (-k) n with hψ
  have left : ∀ n : ℤ, n ≤ -1 → ψ n = 1 * chainWave k n + r * chainWave (-k) n :=
    fun n hn => ite_eq_left hn
  have right : ∀ n : ℤ, 1 ≤ n → ψ n = t * chainWave k n + 0 * chainWave (-k) n := fun n hn => by
    rw [hψ]
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have zero : ψ 0 = c := by simp [hψ]
  -- next to the level the values of the waves continue those at the level
  have contL : (J : ℂ) * (1 * chainWave k 0 + r * chainWave (-k) 0) = JL * c := by
    rw [chainWave_zero, chainWave_zero, hr]
    field_simp
    ring
  have contR : (J : ℂ) * (t * chainWave k 0 + 0 * chainWave (-k) 0) = JR * c := by
    rw [chainWave_zero, chainWave_zero, ht]
    field_simp
    ring
  refine ⟨ψ, r, t, fun n => ?_, left, right⟩
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have f := free_wave J k 1 r n
    have e0 : resonantEnergy ε n = 0 := ite_eq_right hn.ne
    rw [e0, ofReal_zero, zero_mul, add_zero, left n (by omega)]
    rcases eq_or_lt_of_le (show n ≤ -1 by omega) with rfl | h
    · have h0 : resonantHopping J JL JR (-1) = JL := by simp [resonantHopping]
      have h1 : resonantHopping J JL JR (-1 - 1) = J := by simp [resonantHopping]
      rw [h0, h1, show (-1 : ℤ) + 1 = 0 by norm_num, zero, left (-1 - 1) (by norm_num)]
      rw [show (-1 : ℤ) + 1 = 0 by norm_num] at f
      linear_combination f + contL
    · have h0 : resonantHopping J JL JR n = J := by
        rw [resonantHopping, ite_eq_right (by omega), ite_eq_right (by omega)]
      have h1 : resonantHopping J JL JR (n - 1) = J := by
        rw [resonantHopping, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [h0, h1, left (n + 1) (by omega), left (n - 1) (by omega)]
      exact f
  · have h0 : resonantHopping J JL JR 0 = JR := by simp [resonantHopping]
    have h1 : resonantHopping J JL JR (0 - 1) = JL := by simp [resonantHopping]
    have e0 : resonantEnergy ε 0 = ε := ite_eq_left rfl
    rw [h0, h1, e0, zero, zero_add, zero_sub, right 1 le_rfl, left (-1) le_rfl]
    have w1 : chainWave k (-1) = chainWave (-k) 1 := (chainWave_neg k 1).symm
    have w2 : chainWave (-k) (-1) = chainWave k 1 := by rw [chainWave_neg, neg_neg]
    have w : chainWave (-k) 1 = chainWave k 1 - 2 * Real.sin k * I := by
      rw [wave_neg_one, wave_one]
      ring
    have d := denominator_eq (JL := JL) (JR := JR) (ε := ε) (k := k) hJ
    have cd : c * denominator J JL JR ε k = -(2 * JL * Real.sin k * I) := by
      rw [hc, levelAmplitude, div_mul_cancel₀ _ (denominator_ne_zero hJ hL hk)]
    rw [w1, w2, hr, ht]
    field_simp
    linear_combination (J : ℂ) * cd - c * d - J * JL * w
  · have f := free_wave J k t 0 n
    have e0 : resonantEnergy ε n = 0 := ite_eq_right hn.ne'
    rw [e0, ofReal_zero, zero_mul, add_zero, right n (by omega)]
    rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | h
    · have h0 : resonantHopping J JL JR 1 = J := by simp [resonantHopping]
      have h1 : resonantHopping J JL JR (1 - 1) = JR := by simp [resonantHopping]
      rw [h0, h1, show (1 : ℤ) - 1 = 0 by norm_num, zero, right (1 + 1) (by norm_num)]
      rw [show (1 : ℤ) - 1 = 0 by norm_num] at f
      linear_combination f + contR
    · have h0 : resonantHopping J JL JR n = J := by
        rw [resonantHopping, ite_eq_right (by omega), ite_eq_right (by omega)]
      have h1 : resonantHopping J JL JR (n - 1) = J := by
        rw [resonantHopping, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [h0, h1, right (n + 1) (by omega), right (n - 1) (by omega)]
      exact f

/-- **The scattering solution is unique**, with its amplitudes. -/
theorem isResonantScattering_unique (hJ : J ≠ 0) (hL : JL ≠ 0) (hk : k ∈ Set.Ioo 0 π)
    (h : IsResonantScattering J JL JR ε k ψ r t)
    (h₂ : IsResonantScattering J JL JR ε k φ r₂ t₂) : ψ = φ ∧ r = r₂ ∧ t = t₂ := by
  obtain ⟨c, hr, ht⟩ := amplitudes_of_isResonantScattering hJ hL hk h
  obtain ⟨c₂, hr₂, ht₂⟩ := amplitudes_of_isResonantScattering hJ hL hk h₂
  have er : r = r₂ := hr.trans hr₂.symm
  have et : t = t₂ := ht.trans ht₂.symm
  refine ⟨funext fun n => ?_, er, et⟩
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hn' : n ≤ -((1 : ℕ) : ℤ) := by omega
    rw [h.2.left n hn', h₂.2.left n hn', er]
  · exact c.trans c₂.symm
  · have hn' : ((1 : ℕ) : ℤ) ≤ n := by omega
    rw [h.2.right n hn', h₂.2.right n hn', et]

private theorem normSq_denominator :
    normSq (denominator J JL JR ε k) = resonanceDetuning J JL JR ε k ^ 2
      + (resonanceWidth J JL k + resonanceWidth J JR k) ^ 2 := by
  have e : denominator J JL JR ε k = (-resonanceDetuning J JL JR ε k : ℝ)
      + (-(resonanceWidth J JL k + resonanceWidth J JR k) : ℝ) * I := by
    rw [denominator, ofReal_neg, ofReal_neg, neg_mul, ← sub_eq_add_neg]
  rw [e, normSq_add_mul_I, neg_sq, neg_sq]

/-- **The formula of Breit and Wigner**: the transmission of a resonant level. -/
theorem normSq_transmission_resonant (hJ : J ≠ 0) (hL : JL ≠ 0) (hk : k ∈ Set.Ioo 0 π)
    (h : IsResonantScattering J JL JR ε k ψ r t) :
    normSq t = 4 * resonanceWidth J JL k * resonanceWidth J JR k
      / (resonanceDetuning J JL JR ε k ^ 2
        + (resonanceWidth J JL k + resonanceWidth J JR k) ^ 2) := by
  rw [(amplitudes_of_isResonantScattering hJ hL hk h).2.2, levelAmplitude, ← normSq_denominator]
  simp only [map_div₀, map_mul, normSq_neg, normSq_ofReal, normSq_I, mul_one, normSq_ofNat]
  rw [resonanceWidth, resonanceWidth]
  field_simp
  ring

/-- **Reflection and transmission add up to one.** -/
theorem normSq_add_normSq_resonant (hJ : J ≠ 0) (hL : JL ≠ 0) (hk : k ∈ Set.Ioo 0 π)
    (h : IsResonantScattering J JL JR ε k ψ r t) : normSq r + normSq t = 1 := by
  have hD := denominator_ne_zero (JR := JR) (ε := ε) hJ hL hk
  have hJ' : (J : ℂ) ≠ 0 := ofReal_ne_zero.2 hJ
  have er : r = ((resonanceDetuning J JL JR ε k : ℝ)
      + (resonanceWidth J JR k - resonanceWidth J JL k : ℝ) * I)
        / denominator J JL JR ε k := by
    have e : (JL : ℂ) * levelAmplitude J JL JR ε k / J
        = -(2 * (resonanceWidth J JL k : ℝ) * I) / denominator J JL JR ε k := by
      rw [levelAmplitude, resonanceWidth]
      push_cast
      field_simp
    rw [(amplitudes_of_isResonantScattering hJ hL hk h).2.1, e, div_sub_one hD]
    congr 1
    rw [denominator]
    push_cast
    ring
  have D0 : resonanceDetuning J JL JR ε k ^ 2
      + (resonanceWidth J JL k + resonanceWidth J JR k) ^ 2 ≠ 0 := by
    rw [← normSq_denominator]
    exact (normSq_pos.2 hD).ne'
  rw [normSq_transmission_resonant hJ hL hk h, er, map_div₀, normSq_add_mul_I,
    normSq_denominator, ← add_div, div_eq_one_iff_eq D0]
  ring

private theorem width_mul_pos (hJ : J ≠ 0) (hL : JL ≠ 0) (hR : JR ≠ 0)
    (hk : k ∈ Set.Ioo 0 π) : 0 < resonanceWidth J JL k * resonanceWidth J JR k := by
  have e : resonanceWidth J JL k * resonanceWidth J JR k = (JL * JR * Real.sin k / J) ^ 2 := by
    rw [resonanceWidth, resonanceWidth]
    ring
  rw [e]
  exact pow_two_pos_of_ne_zero
    (div_ne_zero (mul_ne_zero (mul_ne_zero hL hR) (Real.sin_pos_of_mem_Ioo hk).ne') hJ)

/-- **The transmission is at most** `4 γ_L γ_R/(γ_L + γ_R)²`, its value at resonance. -/
theorem normSq_transmission_resonant_le (hJ : J ≠ 0) (hL : JL ≠ 0) (hR : JR ≠ 0)
    (hk : k ∈ Set.Ioo 0 π) (h : IsResonantScattering J JL JR ε k ψ r t) :
    normSq t ≤ 4 * resonanceWidth J JL k * resonanceWidth J JR k
      / (resonanceWidth J JL k + resonanceWidth J JR k) ^ 2 := by
  rw [normSq_transmission_resonant hJ hL hk h]
  have p := width_mul_pos hJ hL hR hk
  refine div_le_div_of_nonneg_left (by linarith)
    (pow_two_pos_of_ne_zero (width_sum_ne_zero hJ hL hk)) (le_add_of_nonneg_left (sq_nonneg _))

/-- **Complete transmission** happens exactly at resonance for a symmetric coupling,
`J_L² = J_R²`, however weak it is. -/
theorem normSq_transmission_resonant_eq_one_iff (hJ : J ≠ 0) (hL : JL ≠ 0)
    (hk : k ∈ Set.Ioo 0 π) (h : IsResonantScattering J JL JR ε k ψ r t) :
    normSq t = 1 ↔ resonanceDetuning J JL JR ε k = 0 ∧ JL ^ 2 = JR ^ 2 := by
  have D0 : resonanceDetuning J JL JR ε k ^ 2
      + (resonanceWidth J JL k + resonanceWidth J JR k) ^ 2 ≠ 0 := by
    rw [← normSq_denominator]
    exact (normSq_pos.2 (denominator_ne_zero hJ hL hk)).ne'
  have widths : resonanceWidth J JL k = resonanceWidth J JR k ↔ JL ^ 2 = JR ^ 2 := by
    rw [resonanceWidth, resonanceWidth, div_left_inj₀ hJ,
      mul_left_inj' (Real.sin_pos_of_mem_Ioo hk).ne']
  rw [normSq_transmission_resonant hJ hL hk h, div_eq_one_iff_eq D0, ← widths]
  constructor
  · intro e
    have s : resonanceDetuning J JL JR ε k ^ 2
        + (resonanceWidth J JL k - resonanceWidth J JR k) ^ 2 = 0 := by
      linear_combination -e
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), pow_eq_zero_iff two_ne_zero,
      pow_eq_zero_iff two_ne_zero, sub_eq_zero] at s
    exact s
  · rintro ⟨d, w⟩
    rw [d, w]
    ring

/-- There is an energy of resonance in the band if `|ε J| < 2J² - J_L² - J_R²`, in particular for
a weak coupling and a level inside the band. -/
theorem exists_resonance (h : |ε * J| < 2 * J ^ 2 - (JL ^ 2 + JR ^ 2)) :
    ∃ k ∈ Set.Ioo 0 π, resonanceDetuning J JL JR ε k = 0 := by
  have D : 0 < 2 * J ^ 2 - (JL ^ 2 + JR ^ 2) := (abs_nonneg _).trans_lt h
  have hJ : J ≠ 0 := fun e => by
    rw [e] at D
    nlinarith [sq_nonneg JL, sq_nonneg JR]
  set x := -(ε * J) / (2 * J ^ 2 - (JL ^ 2 + JR ^ 2)) with hx
  have x1 : |x| < 1 := by
    rw [hx, abs_div, abs_neg, abs_of_pos D, div_lt_one D]
    exact h
  obtain ⟨lo, hi⟩ := abs_lt.1 x1
  refine ⟨Real.arccos x, ⟨Real.arccos_pos.2 hi, ?_⟩, ?_⟩
  · refine lt_of_le_of_ne (Real.arccos_le_pi x) fun e => ?_
    exact absurd (Real.arccos_eq_pi.1 e) (not_le.2 lo)
  · have key : x * (2 * J ^ 2 - (JL ^ 2 + JR ^ 2)) = -(ε * J) := div_mul_cancel₀ _ D.ne'
    rw [resonanceDetuning, chainEnergy, Real.cos_arccos lo.le hi.le]
    field_simp
    linear_combination -key

end PhysicsMath.StatisticalMechanics.QuantumTransport
