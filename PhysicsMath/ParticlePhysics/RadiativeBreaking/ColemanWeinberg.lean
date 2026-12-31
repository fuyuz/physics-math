module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Coleman and Weinberg: symmetry breaking by radiative corrections

For fields whose masses are `g_i |φ|`, the potential of a massless scalar field with the
corrections of one loop is `C φ⁴ + ∑ n_i g_i⁴ φ⁴ (ln(g_i² φ²/μ²) - c_i)/(64π²)`. If it is
stationary at `v ≠ 0` it is `B φ⁴ (ln(φ²/v²) - ½)` with `B = ∑ n_i g_i⁴/(64π²)`: the constants
`C`, `μ`, `c_i` drop out. For `B > 0` the point `φ = 0` is a local maximum and the minima are
`±v`, with `V(v) = -B v⁴/2` and `V''(v) = 8 B v²`: **the radiative corrections break the
symmetry** `φ → -φ`. For `B < 0` the potential has no lower bound. For the electrodynamics of a
massless charged scalar field `B = 3 e⁴/(64π²)`, so that `m_S²/m_V² = 3e²/(8π²)`.

## Physical assumptions
The **potential of one loop** (`ZeroPointEnergy.lean` for its origin), masses proportional to the
field, and the two renormalization conditions (no mass term, a stationary point at `v`) are inputs.
In the example of scalar electrodynamics the field content, a complex scalar field and a photon,
is an input, and the loops of the scalar field itself are neglected, of higher order when its
self-coupling is of the order `e⁴`. The result is that of lowest order of perturbation theory.

## Main definitions
- `oneLoopPotential n g c μ A C`, `colemanWeinberg B v`, `loopCoefficient n g`

## Main results
- `deriv_deriv_oneLoopPotential_zero`: the mass term at `φ = 0`
- `oneLoopPotential_eq_colemanWeinberg`
- `colemanWeinberg_neg`, `colemanWeinberg_min`, `colemanWeinberg_eq_min_iff`
- `deriv_deriv_colemanWeinberg`: `m² = 8 B v²`
- `tendsto_colemanWeinberg_atBot`
- `scalar_electrodynamics_mass_ratio`

## Not covered
The improvement by the renormalization group; the dependence on the gauge; finite temperature.

## References
- S. Coleman, E. Weinberg, *Radiative Corrections as the Origin of Spontaneous Symmetry
  Breaking*, Phys. Rev. D **7**, 1888 (1973), doi 10.1103/PhysRevD.7.1888
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.ParticlePhysics.RadiativeBreaking

variable {ι : Type*} [Fintype ι] {n g c : ι → ℝ} {μ A C B v φ : ℝ}

/-- The potential of one loop: a mass term, a quartic term, and the loops of fields with the
masses `g_i |φ|` and `n_i` degrees of freedom (negative for fermions). -/
noncomputable def oneLoopPotential (n g c : ι → ℝ) (μ A C φ : ℝ) : ℝ :=
  A * φ ^ 2 + C * φ ^ 4
    + ∑ i, n i * (g i * φ) ^ 4 / (64 * π ^ 2) * (log ((g i * φ) ^ 2 / μ ^ 2) - c i)

/-- `B = ∑ n_i g_i⁴/(64π²)`. -/
noncomputable def loopCoefficient (n g : ι → ℝ) : ℝ := ∑ i, n i * g i ^ 4 / (64 * π ^ 2)

/-- The potential `B φ⁴ (ln(φ²/v²) - ½)`. -/
noncomputable def colemanWeinberg (B v φ : ℝ) : ℝ := B * φ ^ 4 * (log (φ ^ 2 / v ^ 2) - 1 / 2)

/-! ### The function `φ⁴ ln φ²` -/

private theorem hasDerivAt_quartic_log (x : ℝ) :
    HasDerivAt (fun x => x ^ 4 * log (x ^ 2)) (4 * x ^ 3 * log (x ^ 2) + 2 * x ^ 3) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : 4 * (0 : ℝ) ^ 3 * log (0 ^ 2) + 2 * 0 ^ 3 = 0 := by simp
    rw [h0, hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous fun t : ℝ => t * (t ^ 2 * log (t ^ 2)) :=
      continuous_id.mul (continuous_mul_log.comp (continuous_pow 2))
    have h := (hc.tendsto' 0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine h.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
    have ht' : t ≠ 0 := ht
    simp only [zero_add, smul_eq_mul]
    rw [zero_pow (by norm_num : (4 : ℕ) ≠ 0), zero_mul, sub_zero]
    field_simp
  · refine ((hasDerivAt_pow 4 x).mul
      ((hasDerivAt_pow 2 x).log (pow_ne_zero 2 hx))).congr_deriv ?_
    push_cast
    field_simp

/-- `φ⁴ (β ln φ² + κ)` has the derivative `φ³ (4β ln φ² + 2β + 4κ)`. -/
private theorem hasDerivAt_quartic (A β κ x : ℝ) :
    HasDerivAt (fun x => A * x ^ 2 + (β * (x ^ 4 * log (x ^ 2)) + κ * x ^ 4))
      (2 * A * x + (4 * β * (x ^ 3 * log (x ^ 2)) + (2 * β + 4 * κ) * x ^ 3)) x := by
  refine (((hasDerivAt_pow 2 x).const_mul A).add (((hasDerivAt_quartic_log x).const_mul β).add
    ((hasDerivAt_pow 4 x).const_mul κ))).congr_deriv ?_
  push_cast
  ring

/-- The potential in the form `A φ² + B φ⁴ ln φ² + κ φ⁴`. -/
private theorem exists_oneLoop_form (n g c : ι → ℝ) (hμ : μ ≠ 0) (A C : ℝ) :
    ∃ κ, oneLoopPotential n g c μ A C
      = fun x => A * x ^ 2
        + (loopCoefficient n g * (x ^ 4 * log (x ^ 2)) + κ * x ^ 4) := by
  refine ⟨C + ∑ i, n i * g i ^ 4 / (64 * π ^ 2) * (log (g i ^ 2 / μ ^ 2) - c i),
    funext fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [oneLoopPotential]
  have h : ∀ i, n i * (g i * x) ^ 4 / (64 * π ^ 2) * (log ((g i * x) ^ 2 / μ ^ 2) - c i)
      = n i * g i ^ 4 / (64 * π ^ 2) * (x ^ 4 * log (x ^ 2))
        + n i * g i ^ 4 / (64 * π ^ 2) * (log (g i ^ 2 / μ ^ 2) - c i) * x ^ 4 := fun i => by
    rcases eq_or_ne (g i) 0 with hg | hg
    · simp [hg]
    have hl : log ((g i * x) ^ 2 / μ ^ 2) = log (g i ^ 2 / μ ^ 2) + log (x ^ 2) := by
      rw [← log_mul (div_ne_zero (pow_ne_zero 2 hg) (pow_ne_zero 2 hμ)) (pow_ne_zero 2 hx)]
      congr 1
      ring
    rw [hl]
    ring
  rw [oneLoopPotential, loopCoefficient, Finset.sum_congr rfl fun i _ => h i,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  ring

/-- **The mass term**: the second derivative of the potential at `φ = 0` is `2A`, so that a
massless field has `A = 0`. -/
theorem deriv_deriv_oneLoopPotential_zero (n g c : ι → ℝ) (hμ : μ ≠ 0) (A C : ℝ) :
    deriv (deriv (oneLoopPotential n g c μ A C)) 0 = 2 * A := by
  obtain ⟨κ, h⟩ := exists_oneLoop_form n g c hμ A C
  set β := loopCoefficient n g
  have hd : deriv (oneLoopPotential n g c μ A C) = fun x => 2 * A * x
      + (4 * β * (x ^ 3 * log (x ^ 2)) + (2 * β + 4 * κ) * x ^ 3) := by
    funext x
    rw [h]
    exact (hasDerivAt_quartic A β κ x).deriv
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3 * log (x ^ 2)) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous fun t : ℝ => t ^ 2 * log (t ^ 2) :=
      continuous_mul_log.comp (continuous_pow 2)
    have h := (hc.tendsto' 0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine h.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
    have ht' : t ≠ 0 := ht
    simp only [zero_add, smul_eq_mul]
    rw [zero_pow (by norm_num : (3 : ℕ) ≠ 0), zero_mul, sub_zero]
    field_simp
  rw [hd]
  have h4 := ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * A)).add
    ((h3.const_mul (4 * β)).add ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (2 * β + 4 * κ)))
  refine h4.deriv.trans ?_
  norm_num

/-- **The conditions fix the potential**: without a mass term and with a stationary point at
`v ≠ 0` the potential of one loop is that of Coleman and Weinberg. -/
theorem oneLoopPotential_eq_colemanWeinberg (hμ : μ ≠ 0) (hv : v ≠ 0)
    (h0 : deriv (deriv (oneLoopPotential n g c μ A C)) 0 = 0)
    (h1 : deriv (oneLoopPotential n g c μ A C) v = 0) :
    oneLoopPotential n g c μ A C = colemanWeinberg (loopCoefficient n g) v := by
  rw [deriv_deriv_oneLoopPotential_zero n g c hμ] at h0
  have hA : A = 0 := by linarith
  obtain ⟨κ, h⟩ := exists_oneLoop_form n g c hμ A C
  set β := loopCoefficient n g
  rw [h, (hasDerivAt_quartic A β κ v).deriv, hA] at h1
  have hκ : κ = -(β / 2) - β * log (v ^ 2) := by
    have h2 : v ^ 3 * (4 * β * log (v ^ 2) + 2 * β + 4 * κ) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (pow_ne_zero 3 hv)
    · linarith
  rw [h]
  funext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp [colemanWeinberg, hA]
  rw [colemanWeinberg, log_div (pow_ne_zero 2 hx) (pow_ne_zero 2 hv), hA, hκ]
  ring

/-! ### The shape of the potential -/

@[simp]
theorem colemanWeinberg_zero (B v : ℝ) : colemanWeinberg B v 0 = 0 := by simp [colemanWeinberg]

/-- `V(v) = -B v⁴/2`. -/
theorem colemanWeinberg_vacuum (B : ℝ) (hv : v ≠ 0) :
    colemanWeinberg B v v = -(B * v ^ 4 / 2) := by
  rw [colemanWeinberg, div_self (pow_ne_zero 2 hv), log_one]
  ring

/-- **The point `φ = 0` is a local maximum** for `B > 0`. -/
theorem colemanWeinberg_neg (hB : 0 < B) (hφ : φ ≠ 0) (h : |φ| ≤ |v|) :
    colemanWeinberg B v φ < colemanWeinberg B v 0 := by
  rw [colemanWeinberg_zero]
  have hv : v ≠ 0 := fun hv => hφ (by simpa [hv] using h)
  have h1 : φ ^ 2 / v ^ 2 ≤ 1 := (div_le_one (pow_two_pos_of_ne_zero hv)).2 (sq_le_sq.2 h)
  have h2 := log_nonpos (div_nonneg (sq_nonneg φ) (sq_nonneg v)) h1
  have h3 : 0 < φ ^ 4 := (show Even 4 by decide).pow_pos hφ
  exact mul_neg_of_pos_of_neg (mul_pos hB h3) (by linarith)

private theorem colemanWeinberg_sub_vacuum (B : ℝ) (hv : v ≠ 0) (hφ : φ ≠ 0) :
    colemanWeinberg B v φ - colemanWeinberg B v v
      = B * v ^ 4 / 2 * ((φ ^ 2 / v ^ 2) ^ 2 * log ((φ ^ 2 / v ^ 2) ^ 2)
        - (φ ^ 2 / v ^ 2) ^ 2 + 1) := by
  have h : φ ^ 4 = v ^ 4 * (φ ^ 2 / v ^ 2) ^ 2 := by
    field_simp
  rw [colemanWeinberg_vacuum B hv, colemanWeinberg, log_pow, h]
  push_cast
  ring

private theorem lt_mul_log {u : ℝ} (hu : 0 < u) (h : u ≠ 1) : 0 < u * log u - u + 1 := by
  have h1 := log_lt_sub_one_of_pos (inv_pos.2 hu) (inv_eq_one.not.2 h)
  rw [log_inv] at h1
  have h2 := mul_lt_mul_of_pos_left h1 hu
  rw [mul_sub, mul_inv_cancel₀ hu.ne', mul_one, mul_neg] at h2
  linarith

/-- **The minima are `±v`** for `B > 0`: the potential is nowhere smaller than at `v`, and has
this value only where `|φ| = |v|`. -/
theorem colemanWeinberg_min (hB : 0 < B) (hv : v ≠ 0) (φ : ℝ) :
    colemanWeinberg B v v ≤ colemanWeinberg B v φ
      ∧ (colemanWeinberg B v φ = colemanWeinberg B v v ↔ |φ| = |v|) := by
  have hv4 : 0 < v ^ 4 := (show Even 4 by decide).pow_pos hv
  rcases eq_or_ne φ 0 with rfl | hφ
  · have h : colemanWeinberg B v v < colemanWeinberg B v 0 := by
      rw [colemanWeinberg_vacuum B hv, colemanWeinberg_zero, neg_lt_zero]
      positivity
    refine ⟨h.le, iff_of_false h.ne' fun h' => hv ?_⟩
    rwa [abs_zero, eq_comm, abs_eq_zero] at h'
  set u := (φ ^ 2 / v ^ 2) ^ 2 with hu
  have hu0 : 0 < u := pow_pos (div_pos (pow_two_pos_of_ne_zero hφ) (pow_two_pos_of_ne_zero hv)) 2
  have hsub := colemanWeinberg_sub_vacuum B hv hφ
  rw [← hu] at hsub
  have hK : 0 < B * v ^ 4 / 2 := by positivity
  have hu1 : u = 1 ↔ |φ| = |v| := by
    rw [hu, pow_eq_one_iff_of_nonneg (div_nonneg (sq_nonneg φ) (sq_nonneg v)) two_ne_zero,
      div_eq_one_iff_eq (pow_ne_zero 2 hv), sq_eq_sq_iff_abs_eq_abs]
  rcases eq_or_ne u 1 with h | h
  · rw [h, log_one, mul_zero, zero_sub, neg_add_cancel, mul_zero, sub_eq_zero] at hsub
    exact ⟨hsub.ge, iff_of_true hsub (hu1.1 h)⟩
  · have h1 := mul_pos hK (lt_mul_log hu0 h)
    rw [← hsub, sub_pos] at h1
    exact ⟨h1.le, iff_of_false h1.ne' (hu1.not.1 h)⟩

/-- The derivative `4 B φ³ ln(φ²/v²)`. -/
theorem hasDerivAt_colemanWeinberg (B : ℝ) (hv : v ≠ 0) (φ : ℝ) :
    HasDerivAt (colemanWeinberg B v) (4 * B * φ ^ 3 * log (φ ^ 2 / v ^ 2)) φ := by
  have h : colemanWeinberg B v = fun x => 0 * x ^ 2
      + (B * (x ^ 4 * log (x ^ 2)) + (-(B / 2) - B * log (v ^ 2)) * x ^ 4) := by
    funext x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    rw [colemanWeinberg, log_div (pow_ne_zero 2 hx) (pow_ne_zero 2 hv)]
    ring
  rw [h]
  refine (hasDerivAt_quartic 0 B _ φ).congr_deriv ?_
  rcases eq_or_ne φ 0 with rfl | hx
  · simp
  rw [log_div (pow_ne_zero 2 hx) (pow_ne_zero 2 hv)]
  ring

/-- **The mass of the scalar boson**: `V''(v) = 8 B v²`. -/
theorem deriv_deriv_colemanWeinberg (B : ℝ) (hv : v ≠ 0) :
    deriv (deriv (colemanWeinberg B v)) v = 8 * B * v ^ 2 := by
  have hd : deriv (colemanWeinberg B v) = fun x => 4 * B * x ^ 3 * log (x ^ 2 / v ^ 2) :=
    funext fun x => (hasDerivAt_colemanWeinberg B hv x).deriv
  have hq : v ^ 2 / v ^ 2 = 1 := div_self (pow_ne_zero 2 hv)
  have h := ((hasDerivAt_pow 3 v).const_mul (4 * B)).mul
    (((hasDerivAt_pow 2 v).div_const (v ^ 2)).log (by rw [hq]; exact one_ne_zero))
  rw [hd]
  refine h.deriv.trans ?_
  rw [hq, log_one]
  push_cast
  field_simp
  ring

/-- **For `B < 0` there is no lower bound.** -/
theorem tendsto_colemanWeinberg_atBot (hB : B < 0) (hv : v ≠ 0) :
    Tendsto (colemanWeinberg B v) atTop atBot := by
  have h1 : Tendsto (fun x : ℝ => log (x ^ 2 / v ^ 2) - 1 / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_log_atTop.comp
      ((tendsto_pow_atTop two_ne_zero).atTop_div_const (pow_two_pos_of_ne_zero hv)))
  have h2 : Tendsto (fun x : ℝ => B * x ^ 4) atTop atBot :=
    (tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).const_mul_atTop_of_neg hB
  exact h2.atBot_mul_atTop₀ h1

/-! ### The electrodynamics of a charged scalar field -/

/-- For scalar electrodynamics, three states of polarization of a vector boson of mass `e |φ|`,
`B = 3 e⁴/(64π²)`. -/
theorem loopCoefficient_scalarElectrodynamics (e : ℝ) :
    loopCoefficient ![3] ![e] = 3 * e ^ 4 / (64 * π ^ 2) := by
  simp [loopCoefficient]

/-- **The ratio of the masses**: `m_S²/m_V² = 3 e²/(8π²)`, with `m_S² = V''(v)` and
`m_V = e v`. -/
theorem scalar_electrodynamics_mass_ratio {e : ℝ} (he : e ≠ 0) (hv : v ≠ 0) :
    deriv (deriv (colemanWeinberg (loopCoefficient ![3] ![e]) v)) v / (e * v) ^ 2
      = 3 * e ^ 2 / (8 * π ^ 2) := by
  rw [deriv_deriv_colemanWeinberg _ hv, loopCoefficient_scalarElectrodynamics]
  have := pi_ne_zero
  field_simp
  ring

end PhysicsMath.ParticlePhysics.RadiativeBreaking
