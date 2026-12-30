module

public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The diamagnetism of a dilute gas in Landau levels

A charged particle in the plane in a field `B` has the energies `ħω(n + ½)`, `ω = eB/m`, with
`eB/h` states per area and level (`QuantumHall/TorusLevels.lean`). The partition function per area
is therefore the classical one `mT/(2πħ²)` times `x/sinh x` with `x = ħω/2T`, and the moment per
particle of a dilute gas is

`M = T ∂ log Z/∂B = -μ* (coth x - 1/x)`, `μ* = eħ/2m`.

It points against the field (**diamagnetism**), the susceptibility of `n` particles per area is
`χ = -nμ*²/(3T)`, and it vanishes for `ħ → 0`, in agreement with Bohr and van Leeuwen.

## Physical assumptions
Non-interacting particles without spin in a uniform field, in the energy levels of
`QuantumHall/`, with their degeneracy `eB/h` per area; a dilute gas (Boltzmann's statistics), for
which `log Z` gives the free energy per particle.

## Main results
- `landauPartition_eq`: `Z = Z_cl · x/sinh x`
- `hasDerivAt_log_landauPartition`: the moment per particle
- `diluteMoment_neg`
- `tendsto_diluteMoment_div`: **`χ = -nμ*²/(3T)`**
- `tendsto_diluteMoment_hbar`: no magnetism for `ħ → 0`

## References
- L. Landau, *Diamagnetismus der Metalle*, Z. Phys. **64**, 629 (1930)
-/

@[expose] public section

open Real Filter Set MeasureTheory
open scoped Topology

namespace PhysicsMath.CondensedMatter.OrbitalMagnetism

variable {e m ħ T B : ℝ}

/-- The partition function per area of one particle in Landau levels: `eB/(2πħ)` states per area
in every level `ħω(n + ½)`. -/
noncomputable def landauPartition (e m ħ T B : ℝ) : ℝ :=
  e * B / (2 * π * ħ) * ∑' n : ℕ, exp (-(ħ * (e * B / m) * (n + 1 / 2)) / T)

/-- The partition function per area without field, `∫ e^{-p²/2mT} d²p/h² = mT/(2πħ²)`. -/
noncomputable def classicalPlanePartition (m ħ T : ℝ) : ℝ :=
  (∫ p : ℝ × ℝ, exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * m * T))) / (2 * π * ħ) ^ 2

theorem classicalPlanePartition_eq (hm : 0 < m) (hT : 0 < T) (ħ : ℝ) :
    classicalPlanePartition m ħ T = m * T / (2 * π * ħ ^ 2) := by
  have e : (fun p : ℝ × ℝ => exp (-(p.1 ^ 2 + p.2 ^ 2) / (2 * m * T)))
      = fun p => exp (-(1 / (2 * m * T)) * p.1 ^ 2) * exp (-(1 / (2 * m * T)) * p.2 ^ 2) := by
    funext p
    rw [← exp_add]
    congr 1
    ring
  have v : π / (1 / (2 * m * T)) = 2 * π * m * T := by
    rw [div_div_eq_mul_div, div_one]
    ring
  rw [classicalPlanePartition, e, Measure.volume_eq_prod,
    integral_prod_mul (fun x => exp (-(1 / (2 * m * T)) * x ^ 2))
      (fun x => exp (-(1 / (2 * m * T)) * x ^ 2)), integral_gaussian, v,
    mul_self_sqrt (by positivity)]
  rcases eq_or_ne ħ 0 with rfl | hħ
  · simp
  have := pi_ne_zero
  field_simp

private theorem hasSum_levels {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => exp (-(2 * x * (n + 1 / 2)))) (2 * sinh x)⁻¹ := by
  have r1 : exp (-(2 * x)) < 1 := exp_lt_one_iff.2 (by linarith)
  have h := (hasSum_geometric_of_lt_one (exp_pos _).le r1).mul_left (exp (-x))
  have value : exp (-x) * (1 - exp (-(2 * x)))⁻¹ = (2 * sinh x)⁻¹ := by
    have s : 2 * sinh x = exp x - exp (-x) := by
      rw [sinh_eq]
      ring
    have e1 : exp (-(2 * x)) = exp (-x) * exp (-x) := by
      rw [← exp_add]
      congr 1
      ring
    have e2 : exp x * exp (-x) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    have d : 1 - exp (-(2 * x)) = exp (-x) * (exp x - exp (-x)) := by
      rw [e1, mul_sub, mul_comm (exp (-x)) (exp x), e2]
    rw [s, d, mul_inv, mul_inv_cancel_left₀ (exp_pos _).ne']
  rw [value] at h
  refine h.congr_fun fun n => ?_
  rw [← exp_natCast_mul, ← exp_add]
  congr 1
  ring

/-- **The partition function in the field** is the classical one times `x/sinh x`,
`x = ħω/2T`. -/
theorem landauPartition_eq (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ) (hT : 0 < T) (hB : 0 < B) :
    landauPartition e m ħ T B
      = classicalPlanePartition m ħ T
        * (ħ * e * B / (2 * m * T) / sinh (ħ * e * B / (2 * m * T))) := by
  set x := ħ * e * B / (2 * m * T) with hx
  have x0 : 0 < x := by positivity
  have levels : ∀ n : ℕ, exp (-(ħ * (e * B / m) * (n + 1 / 2)) / T)
      = exp (-(2 * x * (n + 1 / 2))) := by
    intro n
    congr 1
    rw [hx]
    field_simp
  have s : sinh x ≠ 0 := (sinh_pos_iff.2 x0).ne'
  have eB : e * B = 2 * m * T * x / ħ := by
    rw [hx]
    field_simp
  simp only [landauPartition, levels]
  rw [(hasSum_levels x0).tsum_eq, classicalPlanePartition_eq hm hT, eB]
  have := pi_ne_zero
  have := hħ.ne'
  field_simp

/-- The moment per particle `-μ* (coth x - 1/x)` with `x = ħeB/2mT` and `μ* = eħ/2m`. -/
noncomputable def diluteMoment (e m ħ T B : ℝ) : ℝ :=
  -(e * ħ / (2 * m)) * (cosh (ħ * e * B / (2 * m * T)) / sinh (ħ * e * B / (2 * m * T))
    - (ħ * e * B / (2 * m * T))⁻¹)

/-- **The moment per particle** is `T ∂ log Z/∂B`. -/
theorem hasDerivAt_log_landauPartition (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ) (hT : 0 < T)
    (hB : 0 < B) :
    HasDerivAt (fun B => T * log (landauPartition e m ħ T B)) (diluteMoment e m ħ T B) B := by
  set c := ħ * e / (2 * m * T) with hc
  have c0 : 0 < c := by positivity
  have x : ∀ B, ħ * e * B / (2 * m * T) = c * B := fun B => by
    rw [hc]
    ring
  have s : sinh (c * B) ≠ 0 := (sinh_pos_iff.2 (mul_pos c0 hB)).ne'
  have Z0 : 0 < classicalPlanePartition m ħ T := by
    rw [classicalPlanePartition_eq hm hT]
    positivity
  have rep : (fun B => T * log (landauPartition e m ħ T B))
      =ᶠ[𝓝 B] fun B => T * (log (classicalPlanePartition m ħ T)
        + (log (c * B) - log (sinh (c * B)))) := by
    filter_upwards [Ioi_mem_nhds hB] with b (hb : 0 < b)
    have sb : sinh (c * b) ≠ 0 := (sinh_pos_iff.2 (mul_pos c0 hb)).ne'
    have cb : c * b ≠ 0 := (mul_pos c0 hb).ne'
    rw [landauPartition_eq he hm hħ hT hb, x, log_mul Z0.ne' (div_ne_zero cb sb),
      log_div cb sb]
  have lin : HasDerivAt (fun B => c * B) c B := by
    simpa using (hasDerivAt_id B).const_mul c
  have d := (((lin.log (mul_pos c0 hB).ne').sub (lin.sinh.log s)).const_add
    (log (classicalPlanePartition m ħ T))).const_mul T
  refine (d.congr_of_eventuallyEq rep).congr_deriv ?_
  rw [diluteMoment, x]
  have := hB.ne'
  have := c0.ne'
  have mT : e * ħ / (2 * m) = T * c := by
    rw [hc]
    field_simp
  rw [mT]
  field_simp
  ring

private theorem sinh_lt_mul_cosh {x : ℝ} (hx : 0 < x) : sinh x < x * cosh x := by
  have d : ∀ t, HasDerivAt (fun t => t * cosh t - sinh t) (t * sinh t) t := by
    intro t
    exact (((hasDerivAt_id t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)).congr_deriv
      (by simp only [id_eq]; ring)
  have mono : StrictMonoOn (fun t => t * cosh t - sinh t) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(d t).deriv]
    exact mul_pos ht (sinh_pos_iff.2 ht)
  have h := mono self_mem_Ici (mem_Ici.2 hx.le) hx
  simp only [zero_mul, sinh_zero, sub_zero] at h
  exact sub_pos.1 h

/-- **Diamagnetism**: the moment points against the field. -/
theorem diluteMoment_neg (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ) (hT : 0 < T) (hB : 0 < B) :
    diluteMoment e m ħ T B < 0 := by
  have x0 : 0 < ħ * e * B / (2 * m * T) := by positivity
  rw [diluteMoment, neg_mul, neg_lt_zero]
  refine mul_pos (by positivity) (sub_pos.2 ?_)
  rw [inv_eq_one_div, div_lt_div_iff₀ x0 (sinh_pos_iff.2 x0), one_mul]
  exact (sinh_lt_mul_cosh x0).trans_eq (mul_comm _ _)

/-- `(coth x - 1/x)/x → 1/3`. -/
private theorem tendsto_coth_sub_inv_div :
    Tendsto (fun x => (cosh x / sinh x - x⁻¹) / x) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  set f := fun x => x * cosh x - sinh x with hf
  set g := fun x => x ^ 2 * sinh x with hg
  have df : ∀ t, HasDerivAt f (t * sinh t) t := fun t =>
    (((hasDerivAt_id t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)).congr_deriv
      (by simp only [id_eq]; ring)
  have dg : ∀ t, HasDerivAt g (t * (2 * sinh t + t * cosh t)) t := fun t =>
    ((hasDerivAt_pow 2 t).mul (hasDerivAt_sinh t)).congr_deriv (by push_cast; ring)
  -- `sinh t / t → 1`
  have slope : Tendsto (fun t => sinh t / t) (𝓝[>] 0) (𝓝 1) := by
    have h := (hasDerivAt_sinh 0).tendsto_slope_zero_right
    rw [cosh_zero] at h
    refine h.congr fun t => ?_
    rw [zero_add, sinh_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]
  have ratio : Tendsto (fun t => t * sinh t / (t * (2 * sinh t + t * cosh t))) (𝓝[>] 0)
      (𝓝 (1 / 3)) := by
    have c : Tendsto cosh (𝓝[>] 0) (𝓝 1) := by
      have := (continuous_cosh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [cosh_zero] at this
    have h := slope.div ((slope.const_mul 2).add c) (by norm_num)
    have value : (1 : ℝ) / (2 * 1 + 1) = 1 / 3 := by norm_num
    rw [value] at h
    refine h.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => ?_)
    have := ht.ne'
    simp only [Pi.div_apply]
    field_simp
  have zero : ∀ F : ℝ → ℝ, Continuous F → F 0 = 0 → Tendsto F (𝓝[>] 0) (𝓝 0) := by
    intro F hF h0
    have := (hF.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [h0] at this
  have lim : Tendsto (fun x => f x / g x) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    refine HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall df) (Eventually.of_forall dg)
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => ?_)
      (zero f (by fun_prop) (by simp [hf])) (zero g (by fun_prop) (by simp [hg])) ratio
    have s := sinh_pos_iff.2 ht
    have c := cosh_pos t
    exact (mul_pos ht (add_pos (by positivity) (mul_pos ht c))).ne'
  refine lim.congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) => ?_)
  have := hx.ne'
  have := (sinh_pos_iff.2 hx).ne'
  simp only [hf, hg]
  field_simp

/-- **The susceptibility** of `n` particles per area: `n M/B → -nμ*²/(3T)` for `B → 0`. -/
theorem tendsto_diluteMoment_div (he : 0 < e) (hm : 0 < m) (hħ : 0 < ħ) (hT : 0 < T) (n : ℝ) :
    Tendsto (fun B => n * diluteMoment e m ħ T B / B) (𝓝[>] 0)
      (𝓝 (-(n * (e * ħ / (2 * m)) ^ 2 / (3 * T)))) := by
  set c := ħ * e / (2 * m * T) with hc
  have c0 : 0 < c := by positivity
  have x : ∀ B, ħ * e * B / (2 * m * T) = c * B := fun B => by
    rw [hc]
    ring
  have scale : Tendsto (fun B => c * B) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun B hB =>
      mem_Ioi.2 (mul_pos c0 hB)⟩
    have h : Continuous fun B => c * B := by fun_prop
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [mul_zero] at this
  have h := (tendsto_coth_sub_inv_div.comp scale).const_mul (-(n * (e * ħ / (2 * m)) * c))
  have value : -(n * (e * ħ / (2 * m)) * c) * (1 / 3)
      = -(n * (e * ħ / (2 * m)) ^ 2 / (3 * T)) := by
    rw [hc]
    field_simp
  rw [value] at h
  refine h.congr' (eventually_mem_nhdsWithin.mono fun B (hB : 0 < B) => ?_)
  have := hB.ne'
  have := c0.ne'
  simp only [Function.comp_apply, diluteMoment, x]
  field_simp

/-- **Classical physics has no magnetism**: `M → 0` for `ħ → 0`. -/
theorem tendsto_diluteMoment_hbar (he : 0 < e) (hm : 0 < m) (hT : 0 < T) (hB : 0 < B) :
    Tendsto (fun ħ => diluteMoment e m ħ T B) (𝓝[>] 0) (𝓝 0) := by
  have lim : Tendsto (fun ħ : ℝ => e * ħ / (2 * m)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun ħ : ℝ => e * ħ / (2 * m) := by fun_prop
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [mul_zero, zero_div] at this
  refine squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun ħ (hħ : 0 < ħ) => ?_) lim
  have neg := diluteMoment_neg he hm hħ hT hB
  -- `coth x - 1/x ≤ 1`
  have x0 : 0 < ħ * e * B / (2 * m * T) := by positivity
  set x := ħ * e * B / (2 * m * T) with hx
  have le : cosh x / sinh x - x⁻¹ ≤ 1 := by
    have s := sinh_pos_iff.2 x0
    have key : x * cosh x ≤ (x + 1) * sinh x := by
      have h1 : cosh x - sinh x = exp (-x) := cosh_sub_sinh x
      have h2 : x ≤ sinh x := self_le_sinh_iff.2 x0.le
      have h3 : x * exp (-x) ≤ x :=
        mul_le_of_le_one_right x0.le (exp_le_one_iff.2 (neg_nonpos.2 x0.le))
      rw [← h1] at h3
      linarith
    have e : cosh x / sinh x - x⁻¹ = (x * cosh x - sinh x) / (x * sinh x) := by
      field_simp
    rw [e, div_le_one (mul_pos x0 s)]
    linarith
  have nn : 0 ≤ cosh x / sinh x - x⁻¹ := by
    have mu : 0 < e * ħ / (2 * m) := by positivity
    rw [diluteMoment, ← hx, neg_mul, neg_lt_zero] at neg
    exact (pos_of_mul_pos_right neg mu.le).le
  rw [diluteMoment, ← hx, neg_mul, norm_neg, norm_of_nonneg (mul_nonneg (by positivity) nn)]
  exact mul_le_of_le_one_right (by positivity) le

end PhysicsMath.CondensedMatter.OrbitalMagnetism
