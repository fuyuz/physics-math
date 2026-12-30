module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import PhysicsMath.Electromagnetism.Magnetostatics.ThinWire

/-!
# Coils: Helmholtz pairs and solenoids

Superpositions of circular loops. For two loops of the same current at the distance `d` the second
derivative of the field in the middle vanishes exactly if `d` equals the radius `a` (Helmholtz);
then the first three derivatives vanish and `B = (4/5)^(3/2) I/a`. A coil of `n` turns per length
and the length `2l` has on its axis a field that tends to `n I` for `l → ∞`. For the infinitely
long coil `B = n I` inside and `0` outside.

## Physical assumptions
- Thin circular loops and the field of Biot and Savart for them, `ThinWire.lean`.
- **The finite coil is a continuous winding**: `n ds` loops in the length `ds`. This is an
  approximation and an input.
- **The long coil**: the field is along the axis and depends only on the distance from it. This
  symmetry is an input; the current sheet `n I` on the cylinder is the source.

Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `pairField I a d z`, `solenoidField n I a l z`: the field on the axis
- `IsLongCoilField a K B`

## Main results
- `iteratedDeriv_two_pairField_eq_zero_iff`, `iteratedDeriv_helmholtz`, `helmholtz_center`
- `solenoidField_eq`, `tendsto_solenoidField`
- `IsLongCoilField.eq`, `isLongCoilField_step`

Not covered: the field off the axis, the pitch of the winding.

## References
- J. D. Jackson, *Classical Electrodynamics*
-/

@[expose] public section

open MeasureTheory Filter Set Matrix PhysicsMath.Mathematics
open PhysicsMath.Electromagnetism.Electrostatics
open scoped Real Topology

namespace PhysicsMath.Electromagnetism.Magnetostatics

variable {I a d l n z : ℝ}

/-! ### Two coaxial loops -/

/-- The field on the axis of two loops of radius `a` with the same current `I`, at the heights
`d/2` and `-d/2`. -/
noncomputable def pairField (I a d z : ℝ) : ℝ :=
  loopField I (coil a (d / 2)) (2 * π) ![0, 0, z] 2
    + loopField I (coil a (-(d / 2))) (2 * π) ![0, 0, z] 2

theorem pairField_eq (I a d : ℝ) : pairField I a d = fun z =>
    I * a ^ 2 / 2 * ((√(a ^ 2 + (z - d / 2) ^ 2))⁻¹ ^ 3
      + (√(a ^ 2 + (z + d / 2) ^ 2))⁻¹ ^ 3) := by
  funext z
  simp only [pairField, loopField_coil_axis, Matrix.cons_val, sub_neg_eq_add]
  ring

private theorem iteratedDeriv_pairField (I d : ℝ) (ha : a ≠ 0) :
    let w := fun u : ℝ => (√(a ^ 2 + u ^ 2))⁻¹
    let f := fun (g : ℝ → ℝ) (z : ℝ) => I * a ^ 2 / 2 * (g (z - d / 2) + g (z + d / 2))
    iteratedDeriv 1 (pairField I a d) = f (fun u => -3 * u * w u ^ 5) ∧
      iteratedDeriv 2 (pairField I a d) = f (fun u => (12 * u ^ 2 - 3 * a ^ 2) * w u ^ 7) ∧
      iteratedDeriv 3 (pairField I a d)
        = f (fun u => u * (45 * a ^ 2 - 60 * u ^ 2) * w u ^ 9) := by
  intro w f
  have hc : 0 < a ^ 2 := by positivity
  have hw : ∀ (m : ℕ) (u : ℝ), HasDerivAt (fun u => w u ^ m) (-(m * u * w u ^ (m + 2))) u :=
    fun m u => hasDerivAt_inv_sqrt_add_sq_pow hc m u
  have hf : ∀ g g' : ℝ → ℝ, (∀ u, HasDerivAt g (g' u) u) → deriv (f g) = f g' := by
    intro g g' hg
    funext z
    exact ((((hg _).comp_sub_const z (d / 2)).add ((hg _).comp_add_const z (d / 2))).const_mul
      _).deriv
  have hsq : ∀ u, w u ^ 2 * (a ^ 2 + u ^ 2) = 1 := fun u => by
    have hp : 0 < a ^ 2 + u ^ 2 := add_pos_of_pos_of_nonneg hc (sq_nonneg u)
    simp only [w]
    rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have h0 : pairField I a d = f (fun u => w u ^ 3) := pairField_eq I a d
  have h1 : deriv (f fun u => w u ^ 3) = f (fun u => -3 * u * w u ^ 5) := by
    refine hf (fun u => w u ^ 3) (fun u => -3 * u * w u ^ 5) fun u => ?_
    refine (hw 3 u).congr_deriv ?_
    push_cast
    ring
  have h2 : deriv (f fun u => -3 * u * w u ^ 5)
      = f (fun u => (12 * u ^ 2 - 3 * a ^ 2) * w u ^ 7) := by
    refine hf (fun u => -3 * u * w u ^ 5) (fun u => (12 * u ^ 2 - 3 * a ^ 2) * w u ^ 7) fun u => ?_
    refine (((hasDerivAt_id' u).const_mul (-3)).mul (hw 5 u)).congr_deriv ?_
    push_cast
    linear_combination (3 * w u ^ 5) * hsq u
  have h3 : deriv (f fun u => (12 * u ^ 2 - 3 * a ^ 2) * w u ^ 7)
      = f (fun u => u * (45 * a ^ 2 - 60 * u ^ 2) * w u ^ 9) := by
    refine hf (fun u => (12 * u ^ 2 - 3 * a ^ 2) * w u ^ 7)
      (fun u => u * (45 * a ^ 2 - 60 * u ^ 2) * w u ^ 9) fun u => ?_
    refine ((((hasDerivAt_pow 2 u).const_mul 12).sub_const (3 * a ^ 2)).mul
      (hw 7 u)).congr_deriv ?_
    push_cast
    linear_combination (-24 * u * w u ^ 7) * hsq u
  have e1 : iteratedDeriv 1 (pairField I a d) = f (fun u => -3 * u * w u ^ 5) := by
    rw [iteratedDeriv_one, h0, h1]
  have e2 : iteratedDeriv 2 (pairField I a d)
      = f (fun u => (12 * u ^ 2 - 3 * a ^ 2) * w u ^ 7) := by
    rw [iteratedDeriv_succ, e1, h2]
  exact ⟨e1, e2, by rw [iteratedDeriv_succ, e2, h3]⟩

/-- The second derivative of the field in the middle vanishes exactly if the distance of the two
loops equals their radius: **Helmholtz's arrangement**. -/
theorem iteratedDeriv_two_pairField_eq_zero_iff (hI : I ≠ 0) (ha : 0 < a) (hd : 0 ≤ d) :
    iteratedDeriv 2 (pairField I a d) 0 = 0 ↔ d = a := by
  have hw : 0 < (√(a ^ 2 + (d / 2) ^ 2))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  rw [(iteratedDeriv_pairField I d ha.ne').2.1]
  simp only [zero_sub, zero_add, neg_sq]
  have e : ∀ X W : ℝ, I * a ^ 2 / 2 * (X * W + X * W) = (I * a ^ 2 * W) * X := fun X W => by ring
  rw [e, mul_eq_zero, or_iff_right (mul_ne_zero (mul_ne_zero hI (by positivity))
    (pow_ne_zero _ hw.ne'))]
  constructor
  · intro h
    have h2 : d ^ 2 = a ^ 2 := by linear_combination h / 3
    exact (sq_eq_sq₀ hd ha.le).1 h2
  · rintro rfl
    ring

/-- In the middle of a Helmholtz pair the first three derivatives of the field vanish. -/
theorem iteratedDeriv_helmholtz (I : ℝ) (ha : a ≠ 0) {k : ℕ} (hk : k ∈ Finset.Icc 1 3) :
    iteratedDeriv k (pairField I a a) 0 = 0 := by
  obtain ⟨h1, h2, h3⟩ := iteratedDeriv_pairField I a ha
  obtain ⟨hk1, hk3⟩ := Finset.mem_Icc.1 hk
  interval_cases k
  · rw [h1]
    simp only [zero_sub, zero_add, neg_sq]
    ring
  · rw [h2]
    simp only [zero_sub, zero_add, neg_sq]
    ring
  · rw [h3]
    simp only [zero_sub, zero_add, neg_sq]
    ring

/-- The field in the middle of a Helmholtz pair is `(4/5)^(3/2) I/a`. -/
theorem helmholtz_center (I : ℝ) (ha : 0 < a) : pairField I a a 0 = √(4 / 5) ^ 3 * I / a := by
  have h : √(a ^ 2 + (a / 2) ^ 2) = a / √(4 / 5) := by
    have h4 : √(4 / 5 : ℝ) ^ 2 = 4 / 5 := Real.sq_sqrt (by norm_num)
    have h5 : (0 : ℝ) < √(4 / 5) := Real.sqrt_pos.2 (by norm_num)
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow a (√(4 / 5)), h4]
    ring
  simp only [pairField_eq, zero_sub, zero_add, neg_sq, h, inv_div]
  have := ha.ne'
  field_simp
  ring

/-! ### The finite solenoid -/

/-- The field on the axis of a coil of radius `a` between the heights `-l` and `l` with `n` turns
per length, as a continuous winding. -/
noncomputable def solenoidField (n I a l z : ℝ) : ℝ :=
  ∫ s in -l..l, n * loopField I (coil a s) (2 * π) ![0, 0, z] 2

/-- The field on the axis of a finite solenoid. -/
theorem solenoidField_eq (n I l z : ℝ) (ha : a ≠ 0) :
    solenoidField n I a l z = n * I / 2
      * ((z + l) / √(a ^ 2 + (z + l) ^ 2) - (z - l) / √(a ^ 2 + (z - l) ^ 2)) := by
  have hc : 0 < a ^ 2 := by positivity
  simp only [solenoidField, loopField_coil_axis, Matrix.cons_val]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun u => (√(a ^ 2 + u ^ 2))⁻¹ ^ 3) z,
    sub_neg_eq_add, intervalIntegral_inv_sqrt_add_sq_cube hc]
  simp only [← div_eq_mul_inv]
  field_simp

/-- **The long solenoid**: on the axis the field tends to `n I`. -/
theorem tendsto_solenoidField (n I z : ℝ) (ha : a ≠ 0) :
    Tendsto (fun l => solenoidField n I a l z) atTop (𝓝 (n * I)) := by
  have h1 := (tendsto_mul_inv_sqrt_add_sq_atTop (a ^ 2)).comp
    (tendsto_atTop_add_const_left atTop z tendsto_id)
  have h2 := (tendsto_mul_inv_sqrt_add_sq_atBot (a ^ 2)).comp
    (tendsto_atBot_add_const_left atTop z
      (tendsto_neg_atTop_atBot : Tendsto (Neg.neg : ℝ → ℝ) atTop atBot))
  have h := (h1.sub h2).const_mul (n * I / 2)
  rw [show n * I / 2 * (1 - -1) = n * I by ring] at h
  refine h.congr fun l => ?_
  rw [solenoidField_eq n I l z ha]
  simp only [Function.comp_apply, id_eq, ← sub_eq_add_neg, ← div_eq_mul_inv]

/-! ### The infinitely long coil -/

/-- The field along the `z`-axis whose strength `b` depends on the square of the distance from the
axis. -/
def axialField (b : ℝ → ℝ) (x : Space) : Space :=
  ![0, 0, b (x 0 ^ 2 + x 1 ^ 2)]

/-- A field `axialField b` of a long coil of radius `a` with the surface current `K` around the
axis: away from the cylinder `∇ × B = 0` (and `∇ · B = 0`, which holds for every such field), `b`
vanishes far away, it is continuous on the axis, and at the cylinder it jumps by `K` from the
outside to the inside. -/
structure IsLongCoilField (a K : ℝ) (b : ℝ → ℝ) : Prop where
  /-- The profile is differentiable away from the sheet. -/
  differentiable : ∀ s, s ≠ a ^ 2 → DifferentiableAt ℝ b s
  /-- Ampère's law off the sheet, where there is no current. -/
  curl_free : ∀ x : Space, x 0 ^ 2 + x 1 ^ 2 ≠ a ^ 2 → curl (axialField b) x = 0
  /-- The field is continuous on the axis. -/
  axis : ContinuousAt b 0
  /-- There is no field far from the coil. -/
  far : Tendsto b atTop (𝓝 0)
  /-- Ampère's condition at the current sheet. -/
  jump : ∃ bin bout : ℝ, Tendsto b (𝓝[<] (a ^ 2)) (𝓝 bin) ∧
    Tendsto b (𝓝[>] (a ^ 2)) (𝓝 bout) ∧ bin - bout = K

private theorem hasFDerivAt_axialField {b : ℝ → ℝ} {x : Space}
    (hb : DifferentiableAt ℝ b (x 0 ^ 2 + x 1 ^ 2)) :
    HasFDerivAt (fun y : Space => b (y 0 ^ 2 + y 1 ^ 2))
      (deriv b (x 0 ^ 2 + x 1 ^ 2) •
        ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
          + (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)) x := by
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x).pow 2).add
    ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x).pow 2)
  refine (hb.hasDerivAt.comp_hasFDerivAt x h).congr_fderiv ?_
  simp

theorem curl_axialField {b : ℝ → ℝ} {x : Space}
    (hb : DifferentiableAt ℝ b (x 0 ^ 2 + x 1 ^ 2)) :
    curl (axialField b) x = ![2 * x 1 * deriv b (x 0 ^ 2 + x 1 ^ 2),
      -(2 * x 0 * deriv b (x 0 ^ 2 + x 1 ^ 2)), 0] := by
  have h2 : ∀ m : Fin 3, partialDeriv m (fun y => axialField b y 2) x
      = deriv b (x 0 ^ 2 + x 1 ^ 2) * ![2 * x 0, 2 * x 1, 0] m := fun m => by
    have h : HasFDerivAt (fun y => axialField b y 2) _ x := hasFDerivAt_axialField hb
    rw [partialDeriv, h.fderiv]
    fin_cases m <;> simp
  have h0 : (fun y : Space => axialField b y 0) = fun _ => 0 := rfl
  have h1 : (fun y : Space => axialField b y 1) = fun _ => 0 := rfl
  funext i
  fin_cases i <;>
    simp only [curl, h0, h1, h2, partialDeriv_const, Fin.reduceFinMk, Matrix.cons_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, zero_sub, sub_self] <;> ring

/-- `∇ · B = 0` for every axial field. -/
theorem divergence_axialField (b : ℝ → ℝ) {x : Space}
    (hb : DifferentiableAt ℝ b (x 0 ^ 2 + x 1 ^ 2)) : divergence (axialField b) x = 0 := by
  have h0 : (fun y : Space => axialField b y 0) = fun _ => 0 := rfl
  have h1 : (fun y : Space => axialField b y 1) = fun _ => 0 := rfl
  have h2 : partialDeriv 2 (fun y => axialField b y 2) x = 0 := by
    have h : HasFDerivAt (fun y => axialField b y 2) _ x := hasFDerivAt_axialField hb
    rw [partialDeriv, h.fderiv]
    simp
  rw [divergence, Fin.sum_univ_three, h0, h1, h2, partialDeriv_const, partialDeriv_const,
    add_zero, add_zero]

/-- **The long coil**: every such field is `K` inside and `0` outside. -/
theorem IsLongCoilField.eq {a K : ℝ} {b : ℝ → ℝ} (h : IsLongCoilField a K b) (ha : a ≠ 0) :
    (∀ s, 0 ≤ s → s < a ^ 2 → b s = K) ∧ (∀ s, a ^ 2 < s → b s = 0) := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hd : ∀ s, 0 < s → s ≠ a ^ 2 → deriv b s = 0 := by
    intro s hs hsa
    have hx : (![√s, 0, 0] : Space) 0 ^ 2 + (![√s, 0, 0] : Space) 1 ^ 2 = s := by
      simp [Real.sq_sqrt hs.le]
    have hc := congrFun (h.curl_free ![√s, 0, 0] (by rwa [hx])) 1
    rw [curl_axialField (by rw [hx]; exact h.differentiable s hsa), hx] at hc
    simpa [(Real.sqrt_pos.2 hs).ne'] using hc
  obtain ⟨bin, bout, hin, hout, hK⟩ := h.jump
  -- outside
  have hout' : ∀ s, a ^ 2 < s → b s = bout ∧ b s = 0 := by
    have hconst : ∀ s t, a ^ 2 < s → a ^ 2 < t → b s = b t := by
      intro s t hs ht
      exact (convex_Ioi (a ^ 2)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (fun u hu => (h.differentiable u (ne_of_gt hu)).differentiableWithinAt)
        (fun u hu => by
          rw [fderivWithin_of_isOpen isOpen_Ioi hu, ← toSpanSingleton_deriv,
            hd u (ha2.trans hu) (ne_of_gt hu), ContinuousLinearMap.toSpanSingleton_zero]) hs ht
    intro s hs
    have hev : ∀ᶠ t in atTop, b t = b s := by
      filter_upwards [eventually_gt_atTop (a ^ 2)] with t ht using hconst t s ht hs
    have hev' : ∀ᶠ t in 𝓝[>] (a ^ 2), b t = b s := by
      filter_upwards [self_mem_nhdsWithin] with t ht using hconst t s ht hs
    exact ⟨tendsto_nhds_unique (tendsto_nhds_of_eventually_eq hev') hout,
      tendsto_nhds_unique (tendsto_nhds_of_eventually_eq hev) h.far⟩
  have hbout : bout = 0 := by
    have h1 := hout' (a ^ 2 + 1) (lt_add_one _)
    exact h1.1.symm.trans h1.2
  -- inside
  have hpos : ∀ s t, s ∈ Ioo 0 (a ^ 2) → t ∈ Ioo 0 (a ^ 2) → b s = b t := by
    intro s t hs ht
    exact (convex_Ioo 0 (a ^ 2)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun u hu => (h.differentiable u (ne_of_lt hu.2)).differentiableWithinAt)
      (fun u hu => by
        rw [fderivWithin_of_isOpen isOpen_Ioo hu, ← toSpanSingleton_deriv,
          hd u hu.1 (ne_of_lt hu.2), ContinuousLinearMap.toSpanSingleton_zero]) hs ht
  have hmid : a ^ 2 / 2 ∈ Ioo 0 (a ^ 2) := ⟨half_pos ha2, half_lt_self ha2⟩
  have hIoo : ∀ s ∈ Ioo 0 (a ^ 2), b s = bin := by
    intro s hs
    have hev : ∀ᶠ t in 𝓝[<] (a ^ 2), b t = b s := by
      filter_upwards [Ioo_mem_nhdsLT ha2] with t ht using hpos t s ht hs
    exact tendsto_nhds_unique (tendsto_nhds_of_eventually_eq hev) hin
  have hb0 : b 0 = bin := by
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), b t = bin := by
      filter_upwards [Ioo_mem_nhdsGT ha2] with t ht using hIoo t ht
    exact tendsto_nhds_unique (h.axis.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_nhds_of_eventually_eq hev)
  have hbin : bin = K := by rw [← hK, hbout, sub_zero]
  refine ⟨fun s h0s hs => ?_, fun s hs => (hout' s hs).2⟩
  rcases h0s.eq_or_lt with h1 | h1
  · rw [← h1, hb0, hbin]
  · rw [hIoo s ⟨h1, hs⟩, hbin]

/-- There is a field of the long coil: `n I` inside and `0` outside. -/
theorem isLongCoilField_step (n I : ℝ) (ha : a ≠ 0) :
    IsLongCoilField a (n * I) fun s => if s < a ^ 2 then n * I else 0 := by
  have ha2 : 0 < a ^ 2 := by positivity
  set b : ℝ → ℝ := fun s => if s < a ^ 2 then n * I else 0 with hb
  have hin : ∀ s < a ^ 2, b s = n * I := fun s hs => ite_eq_left hs
  have hout : ∀ s, a ^ 2 < s → b s = 0 := fun s hs => ite_eq_right (not_lt.2 hs.le)
  have hev : ∀ s, s ≠ a ^ 2 → ∃ c : ℝ, b =ᶠ[𝓝 s] fun _ => c := by
    intro s hs
    rcases lt_or_gt_of_ne hs with h | h
    · exact ⟨n * I, by filter_upwards [Iio_mem_nhds h] with t ht using hin t ht⟩
    · exact ⟨0, by filter_upwards [Ioi_mem_nhds h] with t ht using hout t ht⟩
  have hdiff : ∀ s, s ≠ a ^ 2 → DifferentiableAt ℝ b s := fun s hs => by
    obtain ⟨c, hc⟩ := hev s hs
    exact (differentiableAt_const c).congr_of_eventuallyEq hc
  refine ⟨hdiff, fun x hx => ?_, (hdiff 0 ha2.ne).continuousAt, ?_, n * I, 0, ?_, ?_,
    sub_zero _⟩
  · obtain ⟨c, hc⟩ := hev _ hx
    have hd : deriv b (x 0 ^ 2 + x 1 ^ 2) = 0 := by rw [hc.deriv_eq, deriv_const]
    rw [curl_axialField (hdiff _ hx), hd]
    funext i
    fin_cases i <;> simp
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop (a ^ 2)] with t ht using hout t ht
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using hin t ht
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using hout t ht

end PhysicsMath.Electromagnetism.Magnetostatics
