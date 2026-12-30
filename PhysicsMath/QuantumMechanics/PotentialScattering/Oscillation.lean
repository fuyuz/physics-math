module

public import PhysicsMath.QuantumMechanics.PotentialScattering.BoundStates
public import PhysicsMath.QuantumMechanics.PotentialScattering.ContinuousPhase

/-!
# The oscillation theorem for the s-wave

The number of bound s-states of a potential of finite range is the number of zeros in `(0, ∞)` of
the regular solution of zero energy. Both are counted by Prüfer's angle of `(u', u)`.

## Physical assumptions
Those of `RegularSolution.lean`.

## Main definitions
- `ShortRangePotential.slopeAngle P e`: Prüfer's angle of `(u', u)` at the energy `e`

## Main results
- `ncard_zeros_eq`: the zeros inside the range are counted by the angle
- `ncard_isBoundState`: **the number of bound s-states** is the number of zeros

## Not covered
Higher angular momenta, and the number of zeros of the excited states.

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §21
- H. Prüfer, *Neue Herleitung der Sturm-Liouvilleschen Reihenentwicklung stetiger Funktionen*,
  Math. Ann. **95**, 499 (1926)
-/

@[expose] public section

open Set Real Filter
open scoped Topology

namespace PhysicsMath.QuantumMechanics.PotentialScattering

open Mathematics

namespace ShortRangePotential

variable (P : ShortRangePotential)

/-- **Prüfer's angle** of the point `(u', u)` for the regular solution of energy `e`. It has its
physical meaning inside the range. -/
noncomputable def slopeAngle (e : ℝ) : ℝ → ℝ :=
  prueferAngle (fun r => P.extension r - e) 1 (P.inside e) (P.dinside e)

theorem continuous_q' (e : ℝ) : Continuous fun r => P.extension r - e :=
  P.continuous_extension.sub continuous_const

theorem range_mem_Icc : P.range ∈ Icc 0 P.range := ⟨P.range_pos.le, le_rfl⟩

theorem hasDerivAt_slopeAngle (e r : ℝ) :
    HasDerivAt (P.slopeAngle e)
      (1 * cos (P.slopeAngle e r) ^ 2 + (e - P.extension r) * sin (P.slopeAngle e r) ^ 2) r := by
  obtain ⟨hs, h0, h1⟩ := P.inside_spec e
  refine (hasDerivAt_prueferAngle hs (P.continuous_q' e) h1 one_pos r).congr_deriv ?_
  rw [rate_eq_cos_sin hs (P.continuous_q' e) h0 h1 one_pos r, inv_one]
  simp only [slopeAngle]
  ring

/-- The angle describes the solution: `u = ρ sin φ`, `u' = ρ cos φ` with `ρ > 0`. -/
theorem exists_polar_slopeAngle (e : ℝ) {r : ℝ} (hr : r ∈ Icc 0 P.range) :
    ∃ ρ > 0, P.u e r = ρ * sin (P.slopeAngle e r) ∧ P.du e r = ρ * cos (P.slopeAngle e r) := by
  obtain ⟨hs, h0, h1⟩ := P.inside_spec e
  have a := sin_prueferAngle_mul hs (P.continuous_q' e) h0 h1 one_pos r
  have b := sin_cos_prueferAngle_pos hs (P.continuous_q' e) h0 h1 one_pos r
  rw [one_mul] at a b
  rw [(P.u_eq_inside _ hr).1, (P.u_eq_inside _ hr).2, slopeAngle]
  set θ := prueferAngle (fun r => P.extension r - e) 1 (P.inside e) (P.dinside e) r
  refine ⟨_, b, ?_, ?_⟩
  · linear_combination -P.inside e r * sin_sq_add_cos_sq θ - cos θ * a
  · linear_combination -P.dinside e r * sin_sq_add_cos_sq θ + sin θ * a

/-- A positive angle that crosses the multiples of `π` upwards counts the zeros of `u`. -/
private theorem count_zeros {e : ℝ} {f f' : ℝ → ℝ} (hf : ∀ r, HasDerivAt f (f' r) r)
    (hpos : ∀ r ∈ Icc 0 P.range, sin (f r) = 0 → 0 < f' r) (h0 : f 0 = 0)
    (hz : ∀ r ∈ Icc 0 P.range, sin (f r) = 0 ↔ P.u e r = 0) :
    0 < f P.range ∧ {r | r ∈ Ioc 0 P.range ∧ P.u e r = 0}.Finite
      ∧ {r | r ∈ Ioc 0 P.range ∧ P.u e r = 0}.ncard = ⌊f P.range / π⌋₊ := by
  have E : {r | r ∈ Ioc 0 P.range ∧ sin (f r) = 0}
      = {r | r ∈ Ioc 0 P.range ∧ P.u e r = 0} := by
    ext r
    exact and_congr_right fun hr => hz r (Ioc_subset_Icc_self hr)
  rw [← E]
  exact ncard_sin_eq_zero hf hpos h0 P.range_pos

/-- **The zeros of the regular solution inside the range** are counted by the angle. -/
theorem ncard_zeros_eq (e : ℝ) :
    0 < P.slopeAngle e P.range ∧ {r | r ∈ Ioc 0 P.range ∧ P.u e r = 0}.Finite
      ∧ {r | r ∈ Ioc 0 P.range ∧ P.u e r = 0}.ncard = ⌊P.slopeAngle e P.range / π⌋₊ := by
  refine P.count_zeros (P.hasDerivAt_slopeAngle e) (fun r _ h => ?_)
    intervalIntegral.integral_same fun r hr => ?_
  · have h1 := sin_sq_add_cos_sq (P.slopeAngle e r)
    rw [h, zero_pow two_ne_zero, zero_add] at h1
    rw [h, h1]
    norm_num
  · obtain ⟨ρ, hρ, hu, -⟩ := P.exists_polar_slopeAngle e hr
    rw [hu, mul_eq_zero, or_iff_right hρ.ne']

/-- The angle of `ContinuousPhase.lean` counts the same zeros. -/
theorem floor_angle_eq {k : ℝ} (hk : 0 < k) :
    ⌊P.angle k P.range / π⌋₊ = ⌊P.slopeAngle (k ^ 2) P.range / π⌋₊ := by
  rw [← (P.ncard_zeros_eq (k ^ 2)).2.2]
  refine ((P.count_zeros (P.hasDerivAt_angle hk) (fun r _ h => ?_) (P.angle_zero k)
    fun r hr => ?_).2.2).symm
  · have h1 := sin_sq_add_cos_sq (P.angle k r)
    rw [h, zero_pow two_ne_zero, zero_add] at h1
    rw [h, h1]
    simpa using hk
  · obtain ⟨ρ, hρ, hu, -⟩ := P.exists_polar_angle hk hr
    rw [hu, mul_eq_zero, or_iff_right hρ.ne']

/-! ### The number of zeros of the zero-energy solution -/

/-- The number `⌊φ₀/π⌋` of zeros inside, and the position `t ∈ [0, π)` of the angle at the edge
in its half turn. -/
theorem zero_energy_data :
    ∃ (N : ℕ) (t ρ : ℝ), 0 < ρ ∧ t ∈ Ico 0 π ∧ P.slopeAngle 0 P.range = N * π + t
      ∧ P.u 0 P.range = ρ * ((-1) ^ N * sin t) ∧ P.du 0 P.range = ρ * ((-1) ^ N * cos t)
      ∧ {r | r ∈ Ioc 0 P.range ∧ P.u 0 r = 0}.ncard = N := by
  have hpos := (P.ncard_zeros_eq 0).1
  obtain ⟨ρ, hρ, hu, hv⟩ := P.exists_polar_slopeAngle 0 P.range_mem_Icc
  set φ := P.slopeAngle 0 P.range with hφ
  set N := ⌊φ / π⌋₊ with hN
  have h1 : (N : ℝ) * π ≤ φ :=
    (le_div_iff₀ pi_pos).1 (Nat.floor_le (div_nonneg hpos.le pi_pos.le))
  have h2 : φ < (N + 1) * π := (div_lt_iff₀ pi_pos).1 (Nat.lt_floor_add_one _)
  have e : φ = N * π + (φ - N * π) := by ring
  refine ⟨N, φ - N * π, ρ, hρ, ⟨sub_nonneg.2 h1, by linarith⟩, e, ?_, ?_, ?_⟩
  · rw [hu]
    conv_lhs => rw [e, add_comm, sin_add_nat_mul_pi]
  · rw [hv]
    conv_lhs => rw [e, add_comm, cos_add_nat_mul_pi]
  · exact (P.ncard_zeros_eq 0).2.2

/-- The zeros outside the range: there is one if `u₀(a)` and `u₀'(a)` have opposite signs. -/
private theorem zeros_outside :
    {r | P.range < r ∧ P.u 0 r = 0}
      = if P.u 0 P.range * P.du 0 P.range < 0
        then {P.range - P.u 0 P.range / P.du 0 P.range} else ∅ := by
  set x := P.u 0 P.range with hx
  set y := P.du 0 P.range with hy
  have key : ∀ r, P.range < r → (P.u 0 r = 0 ↔ x + y * (r - P.range) = 0) := fun r hr => by
    rw [(P.u_zero_outside hr.le).1]
  split_ifs with h
  · have hy0 : y ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h
      exact lt_irrefl _ h
    have hq : x / y < 0 := by
      have e : x / y = x * y / y ^ 2 := by field_simp
      rw [e]
      exact div_neg_of_neg_of_pos h (pow_two_pos_of_ne_zero hy0)
    ext r
    rw [mem_singleton_iff]
    refine ⟨fun ⟨hr, h0⟩ => ?_, fun hr => ?_⟩
    · rw [key r hr] at h0
      field_simp
      linear_combination h0
    · have hr' : P.range < r := by
        rw [hr]
        linarith
      refine ⟨hr', (key r hr').2 ?_⟩
      rw [hr]
      field_simp
      ring
  · refine eq_empty_of_forall_notMem fun r ⟨hr, h0⟩ => ?_
    rw [key r hr] at h0
    have hd := sub_pos.2 hr
    have ex : x = -(y * (r - P.range)) := by linear_combination h0
    have h1 : x * y = -(y ^ 2 * (r - P.range)) := by rw [ex]; ring
    have h2 : y = 0 := by
      by_contra h2
      exact h (h1 ▸ neg_neg_of_pos (mul_pos (pow_two_pos_of_ne_zero h2) hd))
    have h3 : x = 0 := by rw [ex, h2, zero_mul, neg_zero]
    exact (P.u_du_ne_zero 0 P.range).elim (fun h => h h3) fun h => h h2

private theorem ncard_zeros_total :
    {r | 0 < r ∧ P.u 0 r = 0}.Finite ∧
      {r | 0 < r ∧ P.u 0 r = 0}.ncard = {r | r ∈ Ioc 0 P.range ∧ P.u 0 r = 0}.ncard
        + if P.u 0 P.range * P.du 0 P.range < 0 then 1 else 0 := by
  have E : {r | 0 < r ∧ P.u 0 r = 0}
      = {r | r ∈ Ioc 0 P.range ∧ P.u 0 r = 0} ∪ {r | P.range < r ∧ P.u 0 r = 0} := by
    ext r
    refine ⟨fun ⟨h0, h⟩ => ?_, ?_⟩
    · rcases le_or_gt r P.range with hr | hr
      · exact Or.inl ⟨⟨h0, hr⟩, h⟩
      · exact Or.inr ⟨hr, h⟩
    · rintro (⟨hr, h⟩ | ⟨hr, h⟩)
      · exact ⟨hr.1, h⟩
      · exact ⟨P.range_pos.trans hr, h⟩
  have hd : Disjoint {r | r ∈ Ioc 0 P.range ∧ P.u 0 r = 0} {r | P.range < r ∧ P.u 0 r = 0} :=
    disjoint_left.2 fun r h h' => not_lt.2 h.1.2 h'.1
  have hf : {r | P.range < r ∧ P.u 0 r = 0}.Finite
      ∧ {r | P.range < r ∧ P.u 0 r = 0}.ncard
        = if P.u 0 P.range * P.du 0 P.range < 0 then 1 else 0 := by
    rw [zeros_outside]
    split_ifs <;> simp
  have hi := (P.ncard_zeros_eq 0).2.1
  rw [E, ncard_union_eq hd hi hf.1, hf.2]
  exact ⟨hi.union hf.1, rfl⟩

theorem ncard_zeros_eq_add {N : ℕ} {t ρ : ℝ} (hρ : 0 < ρ) (ht : t ∈ Ico 0 π)
    (hu : P.u 0 P.range = ρ * ((-1) ^ N * sin t)) (hv : P.du 0 P.range = ρ * ((-1) ^ N * cos t))
    (hN : {r | r ∈ Ioc 0 P.range ∧ P.u 0 r = 0}.ncard = N) :
    {r | 0 < r ∧ P.u 0 r = 0}.ncard = N + if π / 2 < t then 1 else 0 := by
  have hsign : P.u 0 P.range * P.du 0 P.range = ρ ^ 2 * (sin t * cos t) := by
    have h1 : ((-1 : ℝ) ^ N) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [hu, hv]
    linear_combination ρ ^ 2 * sin t * cos t * h1
  rw [P.ncard_zeros_total.2, hN, hsign]
  congr 1
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hle
    rw [not_lt] at hle
    have h1 := sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2.le
    have h2 := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], hle⟩
    exact not_le.2 h (mul_nonneg (sq_nonneg ρ) (mul_nonneg h1 h2))
  · have h1 := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos] : 0 < t) ht.2
    have h2 := cos_neg_of_pi_div_two_lt_of_lt h (by linarith [ht.2, pi_pos])
    exact mul_neg_of_pos_of_neg (pow_pos hρ 2) (mul_neg_of_pos_of_neg h1 h2)

/-! ### Bound states -/

/-- The angle at the edge depends continuously on the energy. -/
theorem continuous_slopeAngle : Continuous fun e => P.slopeAngle e P.range := by
  have hjoint : Continuous fun p : ℝ × ℝ => (P.u p.1 (max 0 (min p.2 P.range)),
      P.du p.1 (max 0 (min p.2 P.range))) :=
    P.continuousOn_u_du.comp_continuous
      (f := fun p : ℝ × ℝ => (p.1, max 0 (min p.2 P.range))) (by fun_prop)
      fun p => ⟨mem_univ _, le_max_left _ _, max_le P.range_pos.le (min_le_right _ _)⟩
  set G : ℝ → ℝ → ℝ := fun e r =>
    (P.du e (max 0 (min r P.range)) ^ 2 - (P.extension r - e)
        * P.u e (max 0 (min r P.range)) ^ 2)
      / (P.u e (max 0 (min r P.range)) ^ 2 + P.du e (max 0 (min r P.range)) ^ 2) with hG
  have hGc : Continuous (Function.uncurry G) := by
    have h1 : Continuous fun p : ℝ × ℝ => P.u p.1 (max 0 (min p.2 P.range)) := hjoint.fst
    have h2 : Continuous fun p : ℝ × ℝ => P.du p.1 (max 0 (min p.2 P.range)) := hjoint.snd
    have h3 : Continuous fun p : ℝ × ℝ => P.extension p.2 :=
      P.continuous_extension.comp continuous_snd
    refine ((h2.pow 2).sub ((h3.sub continuous_fst).mul (h1.pow 2))).div
      ((h1.pow 2).add (h2.pow 2)) fun p => ?_
    rcases P.u_du_ne_zero p.1 (max 0 (min p.2 P.range)) with h | h
    · exact (add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero h) (sq_nonneg _)).ne'
    · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero h)).ne'
  have E : (fun e => P.slopeAngle e P.range) = fun e => ∫ r in (0 : ℝ)..P.range, G e r := by
    funext e
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le P.range_pos.le] at hr
    simp only [hG, prueferRate, min_eq_left hr.2, max_eq_right hr.1,
      (P.u_eq_inside _ hr).1, (P.u_eq_inside _ hr).2, one_mul, one_pow]
  rw [E]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGc 0 P.range

private theorem isBoundState_iff_angle {κ : ℝ} (hκ : 0 < κ) :
    P.IsBoundState κ ↔ ∃ j : ℕ, P.slopeAngle (-κ ^ 2) P.range = j * π + π / 2 + arctan κ := by
  obtain ⟨ρ, hρ, hu, hv⟩ := P.exists_polar_slopeAngle (-κ ^ 2) P.range_mem_Icc
  have hpos := (P.ncard_zeros_eq (-κ ^ 2)).1
  set φ := P.slopeAngle (-κ ^ 2) P.range with hφ
  have hc : cos (arctan κ) ≠ 0 := (cos_arctan_pos κ).ne'
  have hs : sin (arctan κ) = κ * cos (arctan κ) := by
    have := tan_arctan κ
    rwa [tan_eq_sin_div_cos, div_eq_iff hc] at this
  have key : P.IsBoundState κ ↔ sin (φ - π / 2 - arctan κ) = 0 := by
    have e : sin (φ - π / 2 - arctan κ) = -((cos φ + κ * sin φ) * cos (arctan κ)) := by
      rw [show φ - π / 2 - arctan κ = (φ - arctan κ) - π / 2 by ring, sin_sub_pi_div_two,
        cos_sub, hs]
      ring
    rw [IsBoundState, and_iff_right hκ, e, neg_eq_zero, mul_eq_zero, or_iff_left hc, hu, hv]
    constructor
    · intro h
      refine (mul_eq_zero.1 (show ρ * (cos φ + κ * sin φ) = 0 by
        linear_combination h)).resolve_left hρ.ne'
    · intro h
      linear_combination ρ * h
  rw [key, sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have h1 : -1 < (n : ℝ) := by
      have h2 := arctan_lt_pi_div_two κ
      have h3 : (-1 : ℝ) * π < n * π := by linarith
      exact lt_of_mul_lt_mul_right h3 pi_pos.le
    have h4 : 0 ≤ n := by
      have : -1 < n := by exact_mod_cast h1
      lia
    lift n to ℕ using h4
    refine ⟨n, ?_⟩
    push_cast at hn
    linear_combination -hn
  · rintro ⟨j, hj⟩
    exact ⟨j, by push_cast; linear_combination -hj⟩

/-- **The oscillation theorem**: the number of bound s-states is the number of zeros of the
regular solution of zero energy in `(0, ∞)`. -/
theorem ncard_isBoundState :
    {κ | P.IsBoundState κ}.Finite
      ∧ {κ | P.IsBoundState κ}.ncard = {r | 0 < r ∧ P.u 0 r = 0}.ncard := by
  obtain ⟨N, t, ρ, hρ, ht, hφ, hu, hv, hN⟩ := P.zero_energy_data
  set n := {r | 0 < r ∧ P.u 0 r = 0}.ncard with hn
  -- the levels below the angle of zero energy
  have hlev : ∀ j : ℕ, j * π + π / 2 < P.slopeAngle 0 P.range ↔ j < n := by
    have en : n = N + if π / 2 < t then 1 else 0 := P.ncard_zeros_eq_add hρ ht hu hv hN
    intro j
    rw [hφ, en]
    have mono : ∀ a b : ℕ, a + 1 ≤ b → (a : ℝ) * π + π ≤ b * π := fun a b h => by
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
      nlinarith [pi_pos]
    have hπ := pi_pos
    constructor
    · intro h
      by_contra hj
      rw [not_lt] at hj
      split_ifs at hj with h'
      · have := mono N j hj
        linarith [ht.2]
      · rcases hj.eq_or_lt with h1 | h1
        · rw [add_zero] at h1
          subst h1
          linarith
        · have := mono N j (by lia)
          linarith [ht.2]
    · intro h
      split_ifs at h with h'
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h1 | h1
        · have := mono j N h1
          linarith [ht.1]
        · subst h1
          linarith
      · have := mono j N (by lia)
        linarith [ht.1]
  -- monotonicity and continuity of the angle in the decay constant
  set F : ℝ → ℝ := fun κ => P.slopeAngle (-κ ^ 2) P.range with hF
  have anti : ∀ κ₁ κ₂, 0 ≤ κ₁ → κ₁ ≤ κ₂ → F κ₂ ≤ F κ₁ := fun κ₁ κ₂ h1 h2 => by
    have hsq : κ₁ ^ 2 ≤ κ₂ ^ 2 := pow_le_pow_left₀ h1 h2 2
    exact le_of_angle_equations (b := 0) (c := P.range) (P.hasDerivAt_slopeAngle (-κ₂ ^ 2))
      (P.hasDerivAt_slopeAngle (-κ₁ ^ 2)) (continuous_const.sub P.continuous_extension)
      (fun r _ => sub_le_sub_right (neg_le_neg hsq) _) (by simp [slopeAngle, prueferAngle])
      P.range P.range_mem_Icc
  have hFc : Continuous F := P.continuous_slopeAngle.comp (continuous_pow 2).neg
  have F0 : F 0 = P.slopeAngle 0 P.range := by simp [hF]
  -- beyond the depth of the potential the angle stays below `π/2`
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 P.range) P.continuous_extension.continuousOn
  have high : ∀ κ, |M| + 1 ≤ κ → F κ ≤ π / 2 := fun κ hκ => by
    have half : ∀ r : ℝ, HasDerivAt (fun _ => π / 2)
        (1 * cos (π / 2) ^ 2 + 0 * sin (π / 2) ^ 2) r := fun r => by
      simpa using hasDerivAt_const r (π / 2)
    refine le_of_angle_equations (b := 0) (c := P.range) (β₂ := fun _ => 0)
      (P.hasDerivAt_slopeAngle (-κ ^ 2)) half (continuous_const.sub P.continuous_extension)
      (fun r hr => ?_) ?_ P.range P.range_mem_Icc
    · have h1 : |P.extension r| ≤ M := hM r (Ioo_subset_Icc_self hr)
      have h2 := (abs_le.1 h1).1
      have h3 := le_abs_self M
      have h4 : κ ≤ κ ^ 2 := le_self_pow₀ (by linarith [abs_nonneg M]) two_ne_zero
      linarith
    · simp only [slopeAngle, prueferAngle, intervalIntegral.integral_same]
      positivity
  -- one bound state for each level
  have ex : ∀ j : Fin n, ∃ κ, 0 < κ ∧ F κ = (j : ℕ) * π + π / 2 + arctan κ := by
    intro j
    set K := |M| + 1
    have hK : 0 < K := by positivity
    set g : ℝ → ℝ := fun κ => F κ - ((j : ℕ) * π + π / 2 + arctan κ) with hg
    have hgc : Continuous g := hFc.sub (continuous_const.add continuous_arctan)
    have g0 : 0 < g 0 := by
      simp only [hg, F0, arctan_zero, add_zero, sub_pos]
      exact (hlev _).2 j.2
    have gK : g K < 0 := by
      have h1 := high K le_rfl
      have h2 : 0 < arctan K := arctan_zero ▸ arctan_strictMono hK
      have h3 : 0 ≤ ((j : ℕ) : ℝ) * π := mul_nonneg (Nat.cast_nonneg _) pi_pos.le
      simp only [hg]
      linarith
    obtain ⟨κ, hκ, h0⟩ := intermediate_value_Ioo' hK.le hgc.continuousOn ⟨gK, g0⟩
    exact ⟨κ, hκ.1, sub_eq_zero.1 h0⟩
  choose κ hκ0 hκ using ex
  have inj : Function.Injective κ := fun i j h => by
    have h1 := (hκ i).symm.trans ((congrArg F h).trans (hκ j))
    rw [h] at h1
    have h2 : ((i : ℕ) : ℝ) = (j : ℕ) := mul_right_cancel₀ pi_pos.ne' (by linarith)
    exact Fin.ext (Nat.cast_injective h2)
  have E : {κ | P.IsBoundState κ} = Set.range κ := by
    ext x
    constructor
    · intro hx
      have hx0 : 0 < x := hx.1
      obtain ⟨j, hj⟩ := (P.isBoundState_iff_angle hx0).1 hx
      have hjn : j < n := by
        refine (hlev j).1 ?_
        rw [← F0]
        refine lt_of_lt_of_le ?_ (anti 0 x le_rfl hx0.le)
        have h1 : 0 < arctan x := arctan_zero ▸ arctan_strictMono hx0
        change _ < P.slopeAngle (-x ^ 2) P.range
        linarith
      refine ⟨⟨j, hjn⟩, ?_⟩
      have h1 : F (κ ⟨j, hjn⟩) = j * π + π / 2 + arctan (κ ⟨j, hjn⟩) := hκ _
      have h2 : F x = j * π + π / 2 + arctan x := hj
      rcases lt_trichotomy (κ ⟨j, hjn⟩) x with h | h | h
      · have := anti _ _ (hκ0 _).le h.le
        have := arctan_strictMono h
        linarith
      · exact h
      · have := anti _ _ hx0.le h.le
        have := arctan_strictMono h
        linarith
    · rintro ⟨j, rfl⟩
      exact (P.isBoundState_iff_angle (hκ0 j)).2 ⟨j, hκ j⟩
  rw [E]
  refine ⟨Set.finite_range _, ?_⟩
  rw [ncard_range_of_injective inj, Nat.card_eq_fintype_card, Fintype.card_fin]

end ShortRangePotential

end PhysicsMath.QuantumMechanics.PotentialScattering
