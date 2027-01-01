module

public import PhysicsMath.ClassicalMechanics.Scattering.HyperbolicMotion

/-!
# Every unbound motion is hyperbolic

A motion in the potential `-k/‖x‖` with `k ≠ 0`, positive energy `E` and nonzero angular momentum
is, on every open interval of times, one of the hyperbolic motions of
`Scattering/HyperbolicMotion.lean` with the semi-axis `a = |k|/(2E)`: the position and velocity at
one time determine `e`, `P`, `Q` and the time of closest approach, and solutions of
`m x'' = -k x/‖x‖³` are determined by their position and velocity at one time.

## Physical assumptions
- The principle of stationary action on an open set of times, `IsStationaryOn` (from
  `Lagrangian/Postulates.lean`).

The system itself is an input: a particle of mass `m` in the potential `-k/‖x‖`.

## Main results
- `exists_hyperbola_state`: a state of positive energy and nonzero angular momentum is a state of
  a hyperbolic motion
- `exists_eqOn_hyperbolicPosition`: every unbound orbit is a hyperbolic motion

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §15
-/

@[expose] public section

open Real Set
open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.Scattering

open Newtonian Lagrangian Kepler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sign `σ = -sign k` of the potential energy `-k/‖x‖`: `1` for repulsion (`k < 0`) and `-1`
for attraction. -/
noncomputable def potentialSign (k : ℝ) : ℝ := if k < 0 then 1 else -1

theorem potentialSign_eq (k : ℝ) : potentialSign k = 1 ∨ potentialSign k = -1 := by
  unfold potentialSign
  split_ifs <;> simp

/-- `-σ k = |k|`. -/
theorem neg_potentialSign_mul (k : ℝ) : -potentialSign k * k = |k| := by
  unfold potentialSign
  split_ifs with h
  · rw [abs_of_neg h]
    ring
  · rw [abs_of_nonneg (not_lt.1 h)]
    ring

/-- **From the polar to the parametric form** of a branch of a hyperbola: a point `(α, β)` at the
distance `r > 0` from the focus with `r − σeα = −σa(e² − 1)` is
`(a(e + σ cosh u), a√(e² − 1) sinh u)` for some `u`. -/
private theorem exists_anomaly {a e σ r α β : ℝ} (ha : 0 < a) (he : 1 < e) (hσ : σ = 1 ∨ σ = -1)
    (hr : 0 < r) (horb : r - σ * e * α = -σ * (a * √(e ^ 2 - 1) ^ 2))
    (hαβ : α ^ 2 + β ^ 2 = r ^ 2) :
    ∃ u, α = a * (e + σ * cosh u) ∧ β = a * √(e ^ 2 - 1) * sinh u ∧ r = a * (e * cosh u + σ) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσ1 : |σ| ≤ 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have he2 : 0 < e ^ 2 - 1 := by nlinarith
  set b := √(e ^ 2 - 1) with hb
  have hb2 : b ^ 2 = e ^ 2 - 1 := sq_sqrt he2.le
  have hb0 : 0 < b := sqrt_pos.2 he2
  set cs := σ * (α / a - e) with hcs
  set sn := β / (a * b) with hsn
  have ha' := ha.ne'
  have hb' := hb0.ne'
  have hα' : α = a * (e + σ * cs) := by
    rw [hcs]
    field_simp
    linear_combination (e * a - α) * hσ2
  have hβ' : β = a * b * sn := by
    rw [hsn]
    field_simp
  have hrc : r = a * (e * cs + σ) := by
    linear_combination horb + (σ * e) * hα' + (a * e * cs) * hσ2 - σ * a * hb2
  have hcirc : cs ^ 2 = sn ^ 2 + 1 := by
    have h : (a * (e * cs + σ)) ^ 2 = (a * (e + σ * cs)) ^ 2 + (a * b * sn) ^ 2 := by
      rw [← hrc, ← hα', ← hβ', hαβ]
    have h' : (a * b) ^ 2 * (cs ^ 2 - (sn ^ 2 + 1)) = 0 := by
      linear_combination h + (a ^ 2 * (cs ^ 2 - 1)) * hb2 + (a ^ 2 * (cs ^ 2 - 1)) * hσ2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left (by positivity))
  have hcs0 : 0 < cs := by
    have h1 : 0 < e * cs + σ := by
      have : 0 < a * (e * cs + σ) := hrc ▸ hr
      exact pos_of_mul_pos_right this ha.le
    refine lt_of_not_ge fun hle => ?_
    have h2 : cs ≤ -1 := by nlinarith [sq_nonneg sn]
    have h3 : e * cs ≤ e * (-1) := mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith [le_of_abs_le hσ1]
  have hcu : cosh (arsinh sn) = cs := by
    rw [cosh_arsinh, add_comm, ← hcirc, sqrt_sq hcs0.le]
  refine ⟨arsinh sn, ?_, ?_, ?_⟩
  · rwa [hcu]
  · rwa [sinh_arsinh]
  · rwa [hcu]

/-- The components `(γ, δ/√(e² − 1))` of the velocity on a hyperbola, from the two components of the
eccentricity vector. -/
private theorem velocity_components {m k a e σ ω r α β γ δ D u : ℝ} (hm : 0 < m) (ha : 0 < a)
    (hω : 0 < ω) (he : 1 < e) (hσ : σ = 1 ∨ σ = -1) (h3 : ω ^ 2 * a ^ 3 = -σ * k / m)
    (hD : D = √(e ^ 2 - 1) * a ^ 2 * ω) (hα : α = a * (e + σ * cosh u))
    (hβ : β = a * √(e ^ 2 - 1) * sinh u) (hr : r = a * (e * cosh u + σ))
    (hden : e * cosh u + σ ≠ 0) (hγ : m / k * -(D * γ) - β / r = 0)
    (hδ : m / k * (D * δ) - α / r = -σ * e) :
    γ = a * ω / (e * cosh u + σ) * (σ * sinh u)
      ∧ δ = a * ω / (e * cosh u + σ) * (√(e ^ 2 - 1) * cosh u) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have he2 : 0 < e ^ 2 - 1 := by nlinarith
  set b := √(e ^ 2 - 1) with hb
  have hb2 : b ^ 2 = e ^ 2 - 1 := sq_sqrt he2.le
  have hb0 : 0 < b := sqrt_pos.2 he2
  set cs := cosh u
  set sn := sinh u
  have hm' := hm.ne'
  have hω' := hω.ne'
  have ha' := ha.ne'
  have hb' := hb0.ne'
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hmk : m / k = -σ / (ω ^ 2 * a ^ 3) := by
    have hk3 : k = -σ * m * (ω ^ 2 * a ^ 3) := by
      rw [h3]
      field_simp
      linear_combination (-k) * hσ2
    conv_lhs => rw [hk3]
    field_simp
    linear_combination hσ2
  constructor
  · have h := hγ
    rw [hD, hβ, hr, hmk] at h
    have h' : σ * b * γ / (ω * a) = b * sn / (e * cs + σ) := by
      have e1 : -σ / (ω ^ 2 * a ^ 3) * -(b * a ^ 2 * ω * γ) = σ * b * γ / (ω * a) := by
        field_simp
      have e2 : a * b * sn / (a * (e * cs + σ)) = b * sn / (e * cs + σ) := by
        field_simp
      rw [e1, e2] at h
      linear_combination h
    have h'' : σ * γ = a * ω * sn / (e * cs + σ) := by
      have h4 := congrArg (fun y => y * (ω * a) / b) h'
      have e1 : σ * b * γ / (ω * a) * (ω * a) / b = σ * γ := by field_simp
      have e2 : b * sn / (e * cs + σ) * (ω * a) / b = a * ω * sn / (e * cs + σ) := by field_simp
      simpa only [e1, e2] using h4
    calc γ = σ * (σ * γ) := by linear_combination (-γ) * hσ2
      _ = a * ω / (e * cs + σ) * (σ * sn) := by rw [h'']; ring
  · have h := hδ
    rw [hD, hα, hr, hmk] at h
    have h' : -σ * b * δ / (ω * a) = -(σ * cs * b ^ 2) / (e * cs + σ) := by
      have e1 : -σ / (ω ^ 2 * a ^ 3) * (b * a ^ 2 * ω * δ) = -σ * b * δ / (ω * a) := by
        field_simp
      have e2 : a * (e + σ * cs) / (a * (e * cs + σ)) - σ * e
          = -(σ * cs * b ^ 2) / (e * cs + σ) := by
        rw [eq_div_iff hden, sub_mul, div_mul_eq_mul_div, mul_assoc a (e + σ * cs),
          mul_div_mul_left _ _ ha', mul_div_assoc, div_self hden, mul_one, hb2]
        linear_combination (-e) * hσ2
      rw [e1] at h
      rw [← e2]
      linear_combination h
    have h'' := congrArg (fun y => y * (-σ) * (ω * a) / b) h'
    have e1 : -σ * b * δ / (ω * a) * (-σ) * (ω * a) / b = σ ^ 2 * δ := by field_simp
    have e2 : -(σ * cs * b ^ 2) / (e * cs + σ) * (-σ) * (ω * a) / b
        = σ ^ 2 * (a * ω / (e * cs + σ) * (b * cs)) := by field_simp
    simp only [e1, e2, hσ2, one_mul] at h''
    exact h''

/-- An orbit with positive energy that is not radial has the eccentricity `e > 1`. -/
private theorem one_lt_norm_eccentricityVector {m k : ℝ} (hm : 0 < m) (hk : k ≠ 0) {x v : E}
    (hx : x ≠ 0) (hE : 0 < energy m k x v) (hD : 0 < arealSq x v) :
    1 < ‖eccentricityVector m k x v‖ := by
  have hecc := norm_eccentricityVector_sq (m := m) (v := v) hk hx
  rw [angularMomentumNorm_sq] at hecc
  have h : 0 < 2 * energy m k x v * (m ^ 2 * arealSq x v) / (m * k ^ 2) :=
    div_pos (mul_pos (by linarith) (mul_pos (pow_pos hm 2) hD)) (mul_pos hm (by positivity))
  have h1 : 1 ^ 2 < ‖eccentricityVector m k x v‖ ^ 2 := by rw [hecc]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1

/-- The semi-latus rectum `ℓ²/(m|k|)` is `a (e² - 1)` with `a = |k|/(2E)`. -/
private theorem mass_mul_arealSq_eq {m k : ℝ} (hm : 0 < m) (hk : k ≠ 0) {x v : E} (hx : x ≠ 0)
    (hE : energy m k x v ≠ 0) :
    m * arealSq x v
      = |k| / (2 * energy m k x v) * (‖eccentricityVector m k x v‖ ^ 2 - 1) * |k| := by
  have hecc := norm_eccentricityVector_sq (m := m) (v := v) hk hx
  rw [angularMomentumNorm_sq] at hecc
  have hm' := hm.ne'
  have hk' := (abs_pos.2 hk).ne'
  rw [hecc, ← sq_abs k]
  field_simp
  ring

/-- `√D = b a² ω` if `D = a b² |k|/m` and `ω² a³ = |k|/m`. -/
private theorem sqrt_eq_mul_frequency {m k a b ω D : ℝ} (hm : m ≠ 0) (hb : 0 ≤ b) (hω : 0 ≤ ω)
    (hD : m * D = a * b ^ 2 * |k|) (h3 : ω ^ 2 * a ^ 3 = |k| / m) :
    √D = b * a ^ 2 * ω := by
  have h : D = (b * a ^ 2 * ω) ^ 2 := by
    have h' : D = a * b ^ 2 * |k| / m := by
      rw [← hD]
      field_simp
    rw [h']
    linear_combination (-(a * b ^ 2)) * h3
  rw [h, sqrt_sq (by positivity)]

/-- The components of the eccentricity vector in an orthonormal basis `P`, `Q` of the plane of the
orbit, from those of the position and the velocity. -/
private theorem inner_eccentricityVector_basis (m k : ℝ) {x v P Q : E} (hP : ‖P‖ = 1)
    (hQ : ‖Q‖ = 1) (hPQ : ⟪P, Q⟫_ℝ = 0) {α β γ δ Δ : ℝ} (hx : x = α • P + β • Q)
    (hv : v = γ • P + δ • Q) (hΔ : Δ = α * δ - β * γ) :
    ⟪eccentricityVector m k x v, P⟫_ℝ = m / k * (Δ * δ) - α / ‖x‖ ∧
      ⟪eccentricityVector m k x v, Q⟫_ℝ = m / k * -(Δ * γ) - β / ‖x‖ := by
  have hcomb : ‖v‖ ^ 2 • x - ⟪x, v⟫_ℝ • v = (Δ * δ) • P + (-(Δ * γ)) • Q := by
    rw [hΔ, hx, hv]
    exact Mathematics.norm_sq_smul_sub_inner_smul hP hQ hPQ α β γ δ
  have hQP : ⟪Q, P⟫_ℝ = 0 := by rw [real_inner_comm, hPQ]
  have hev : eccentricityVector m k x v
      = (m / k * (Δ * δ) - ‖x‖⁻¹ * α) • P + (m / k * -(Δ * γ) - ‖x‖⁻¹ * β) • Q := by
    rw [eccentricityVector, hcomb]
    have hx' : ‖x‖⁻¹ • x = ‖x‖⁻¹ • (α • P + β • Q) := congrArg (‖x‖⁻¹ • ·) hx
    rw [hx']
    module
  rw [hev]
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hP, hQ, hPQ, hQP]
  constructor <;> ring

/-- **Matching a hyperbola to initial conditions**: a state of positive energy with nonzero angular
momentum is the state of a hyperbolic motion at the time `t₁`. -/
theorem exists_hyperbola_state {m k : ℝ} (hm : 0 < m) (hk : k ≠ 0) {x v : E} (hx : x ≠ 0)
    (hE : 0 < energy m k x v) (hℓ : angularMomentumNorm m x v ≠ 0) (t₁ : ℝ) :
    ∃ (e ω t₀ : ℝ) (P Q : E),
      IsHyperbolaData (|k| / (2 * energy m k x v)) e (potentialSign k) ω P Q
      ∧ ω ^ 2 * (|k| / (2 * energy m k x v)) ^ 3 = -potentialSign k * k / m
      ∧ hyperbolicPosition (|k| / (2 * energy m k x v)) e (potentialSign k) ω t₀ P Q t₁ = x
      ∧ hyperbolicVelocity (|k| / (2 * energy m k x v)) e (potentialSign k) ω t₀ P Q t₁ = v := by
  set σ := potentialSign k with hσdef
  have hσ : σ = 1 ∨ σ = -1 := potentialSign_eq k
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσ1 : |σ| ≤ 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσk : -σ * k = |k| := neg_potentialSign_mul k
  have hkσ : k = -σ * |k| := by
    rw [← hσk]
    linear_combination (-k) * hσ2
  set a := |k| / (2 * energy m k x v) with ha
  set ev := eccentricityVector m k x v with hev
  set e := ‖ev‖ with he
  set D := arealSq x v with hDdef
  have hD : 0 < D := by
    refine (arealSq_nonneg x v).lt_of_ne fun h => hℓ ?_
    rw [angularMomentumNorm, ← h, sqrt_zero, mul_zero]
  have hk0 : 0 < |k| := abs_pos.2 hk
  have ha0 : 0 < a := div_pos hk0 (by linarith)
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have he1 : 1 < e := one_lt_norm_eccentricityVector hm hk hx hE hD
  have he0 : e ≠ 0 := by positivity
  -- the direction of the point nearest to the centre
  set P := (-σ * e⁻¹) • ev with hPdef
  have hP : ‖P‖ = 1 := by
    rw [hPdef, norm_smul, ← he, Real.norm_eq_abs, abs_mul, abs_neg, abs_inv,
      abs_of_nonneg (show 0 ≤ e from norm_nonneg _)]
    have : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    rw [this, one_mul, inv_mul_cancel₀ he0]
  have hevP : ev = (-σ * e) • P := by
    rw [hPdef, smul_smul]
    have : -σ * e * (-σ * e⁻¹) = 1 := by
      field_simp
      linear_combination hσ2
    rw [this, one_smul]
  have hPc : P = (-σ * e⁻¹ * (m / k * ‖v‖ ^ 2 - ‖x‖⁻¹)) • x
      + (σ * e⁻¹ * (m / k * ⟪x, v⟫_ℝ)) • v := by
    rw [hPdef, hev, eccentricityVector]
    module
  obtain ⟨Q, hQ, hPQ, hxdec, hvdec⟩ := exists_orbit_basis hD hP hPc
  set c := -σ * e⁻¹ * (m / k * ‖v‖ ^ 2 - ‖x‖⁻¹) with hc
  set d := σ * e⁻¹ * (m / k * ⟪x, v⟫_ℝ) with hd
  rw [← hDdef] at hxdec hvdec
  set α := ⟪x, P⟫_ℝ with hα
  set β := -d * √D with hβ
  set γ := ⟪v, P⟫_ℝ with hγ
  set δ := c * √D with hδ
  set ω := √(|k| / (m * a ^ 3)) with hω
  have hω0 : 0 < ω := sqrt_pos.2 (div_pos hk0 (mul_pos hm (pow_pos ha0 3)))
  have h3 : ω ^ 2 * a ^ 3 = -σ * k / m := by
    rw [hσk, hω, sq_sqrt (div_pos hk0 (mul_pos hm (pow_pos ha0 3))).le]
    have := ha0.ne'
    field_simp
  have hdata : IsHyperbolaData a e σ ω P Q := ⟨ha0, he1, hσ, hω0, hP, hQ, hPQ⟩
  set b := √(e ^ 2 - 1) with hb
  have hb2 : b ^ 2 = e ^ 2 - 1 := hdata.sq_sqrt_sq_sub_one
  have hb0 : 0 < b := hdata.sqrt_sq_sub_one_pos
  -- the semi-latus rectum is `a (e² - 1)`
  have hmD : m * D = a * b ^ 2 * |k| := by
    rw [hb2]
    exact mass_mul_arealSq_eq hm hk hx hE.ne'
  have horb : ‖x‖ - σ * e * α = -σ * (a * b ^ 2) := by
    have h := orbit_eq (m := m) (v := v) hk hx
    rw [← hev, hevP, real_inner_smul_left, real_inner_comm x P, ← hα, angularMomentumNorm_sq,
      ← hDdef] at h
    have h' : m ^ 2 * D / (m * k) = -σ * (a * b ^ 2) := by
      have h1 : m ^ 2 * D / (m * k) = m * D / k := by
        have := hm.ne'
        field_simp
      rw [h1, div_eq_iff hk, hmD]
      linear_combination (a * b ^ 2) * hσk.symm
    rw [h'] at h
    linear_combination h
  have hαβ : α ^ 2 + β ^ 2 = ‖x‖ ^ 2 := by
    have h := hdata.inner_comb α β α β
    rw [← hxdec, real_inner_self_eq_norm_sq] at h
    linear_combination -h
  obtain ⟨u, hα', hβ', hrc⟩ := exists_anomaly ha0 he1 hσ hr horb hαβ
  rw [← hb] at hβ'
  set t₀ := t₁ - (e * sinh u + σ * u) / ω with ht₀
  have huA : hyperbolicAnomaly e σ (ω * (t₁ - t₀)) = u := by
    refine hyperbolicAnomaly_eq he1 hσ1 ?_
    rw [ht₀, sub_sub_cancel, mul_div_cancel₀ _ hω0.ne']
  -- the components of the velocity
  have hsD : √D = b * a ^ 2 * ω :=
    sqrt_eq_mul_frequency hm.ne' hb0.le hω0.le hmD (by rw [h3, hσk])
  have hΔ : √D = α * δ - β * γ := by
    have h1 : c * α + d * γ = 1 := by
      have h : ⟪P, P⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hP, one_pow]
      conv_lhs at h => arg 2; rw [hPc]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h
      exact h
    rw [hδ, hβ]
    linear_combination -(√D) * h1
  obtain ⟨hevP', hevQ⟩ := inner_eccentricityVector_basis m k hP hQ hPQ hxdec hvdec hΔ
  rw [← hev, hevP, real_inner_smul_left] at hevP' hevQ
  rw [real_inner_self_eq_norm_sq, hP, one_pow, mul_one] at hevP'
  rw [hPQ, mul_zero] at hevQ
  obtain ⟨hγ'', hδ''⟩ := velocity_components (D := √D) hm ha0 hω0 he1 hσ h3 hsD hα' hβ' hrc
    (hdata.denom_pos u).ne' hevQ.symm hevP'.symm
  refine ⟨e, ω, t₀, P, Q, hdata, h3, ?_, ?_⟩
  · rw [hyperbolicPosition, huA, ← hb, ← hα', ← hβ', ← hxdec]
  · rw [hyperbolicVelocity, huA, ← hb]
    conv_rhs => rw [hvdec, hγ'', hδ'']
    module

variable [CompleteSpace E] {m k : ℝ} {hm : 0 < m} {x : ℝ → E} {s : Set ℝ} {t₁ : ℝ}

/-- **Every unbound orbit is hyperbolic**: a stationary path with positive energy `E` and nonzero
angular momentum at one time `t₁` of an open interval `s` agrees on `s` with a hyperbolic motion
with the semi-axis `a = |k|/(2E)` and `ω² a³ = -σ k/m = |k|/m`. -/
theorem exists_eqOn_hyperbolicPosition (hk : k ≠ 0)
    (hx : IsStationaryOn (keplerLagrangian E m k hm) s x) (hs : IsPreconnected s) (h₁ : t₁ ∈ s)
    (hE : 0 < energy m k (x t₁) (deriv x t₁))
    (hℓ : angularMomentumNorm m (x t₁) (deriv x t₁) ≠ 0) :
    ∃ (e ω t₀ : ℝ) (P Q : E),
      IsHyperbolaData (|k| / (2 * energy m k (x t₁) (deriv x t₁))) e (potentialSign k) ω P Q
      ∧ ω ^ 2 * (|k| / (2 * energy m k (x t₁) (deriv x t₁))) ^ 3 = -potentialSign k * k / m
      ∧ EqOn x (hyperbolicPosition (|k| / (2 * energy m k (x t₁) (deriv x t₁))) e
          (potentialSign k) ω t₀ P Q) s := by
  set a := |k| / (2 * energy m k (x t₁) (deriv x t₁)) with ha
  set σ := potentialSign k with hσ
  obtain ⟨e, ω, t₀, P, Q, hdata, h3, hpos, hvel⟩ :=
    exists_hyperbola_state hm hk (newton_kepler hx h₁).1 hE hℓ t₁
  rw [← ha, ← hσ] at hdata h3 hpos hvel
  refine ⟨e, ω, t₀, P, Q, hdata, h3, ?_⟩
  have h := Mathematics.eqOn_of_hasDerivAt_contDiffOn (U := {y : E × E | y.1 ≠ 0})
    (f := fun y => (y.2, -((k / m) / ‖y.1‖ ^ 3) • y.1))
    (isOpen_ne.preimage continuous_fst) (contDiffOn_inverseSquare (k / m))
    (y := fun t => (x t, deriv x t))
    (z := fun t => (hyperbolicPosition a e σ ω t₀ P Q t, hyperbolicVelocity a e σ ω t₀ P Q t))
    hx.isOpen hs (fun t ht => ?_) (fun t _ => ?_) h₁ (by simp only [hpos, hvel])
  · exact fun t ht => congrArg Prod.fst (h ht)
  · obtain ⟨h0, hd, hdd, hacc⟩ := newton_kepler hx ht
    refine ⟨h0, hd.prodMk (hdd.congr_deriv ?_)⟩
    rw [hacc, div_div]
  · refine ⟨hdata.hyperbolicPosition_ne_zero t, (hdata.hasDerivAt_hyperbolicPosition t).prodMk
      ((hdata.hasDerivAt_hyperbolicVelocity t).congr_deriv ?_)⟩
    have h : σ * ω ^ 2 * a ^ 3 = -(k / m) := by
      rw [mul_assoc, h3]
      linear_combination (-k / m) * hdata.sigma_sq
    rw [h, neg_div]

end PhysicsMath.ClassicalMechanics.Scattering
