module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import PhysicsMath.Mathematics.ImplicitDerivative

/-!
# The effect of Doppler for sound

A source moves along `x_s(τ)` and a receiver along `x_r(t)`, both slower than sound. A signal that
is sent at the time `τ` arrives at the time `T` with `c (T - τ) = |x_r(T) - x_s(τ)|`. There is
exactly one such time, it grows with `τ`, every time of reception is reached, and
`dT/dτ = (c - n·v_s)/(c - n·v_r)` with the direction `n` from the source to the receiver. The
received frequency is the sent one divided by `dT/dτ`. It depends on both velocities with respect
to the medium, not only on their difference, unlike for light in vacuum.

## Physical assumptions
- Signals travel with the constant speed `c` in a medium at rest (the rays of the linear wave
  equation; this file does not derive them from it).
- Source and receiver are points that do not disturb the medium.

## Main definitions
- `arrivalTime c xs xr τ`

## Main results
- `arrivalTime_spec`, `arrivalTime_eq_iff`, `strictMono_arrivalTime`, `surjective_arrivalTime`
- `hasDerivAt_arrivalTime`, `receivedFrequency`
- `receivedFrequency_line`, `doppler_not_function_of_relative_velocity`

## Not covered
Supersonic motion (see `MachCone.lean`), a wind, the change of the amplitude.

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §68
-/

@[expose] public section

open Set Filter Asymptotics PhysicsMath.Mathematics
open scoped Topology NNReal RealInnerProductSpace

namespace PhysicsMath.FluidDynamics.Sound

variable {E : Type*} [NormedAddCommGroup E]

/-- The time `T` at which the signal sent at the time `τ` arrives:
`c (T - τ) = |x_r(T) - x_s(τ)|`. It is unique if the receiver is slower than the signal
(`arrivalTime_eq_iff`). -/
noncomputable def arrivalTime (c : ℝ) (xs xr : ℝ → E) (τ : ℝ) : ℝ :=
  Classical.epsilon fun T => c * (T - τ) = ‖xr T - xs τ‖

/-- A continuous function that grows at least with a positive slope has exactly one zero. -/
private theorem existsUnique_zero {f : ℝ → ℝ} {m : ℝ} (hm : 0 < m) (hf : Continuous f)
    (h : ∀ a b, a ≤ b → m * (b - a) ≤ f b - f a) : ∃! x, f x = 0 := by
  have hmono : StrictMono f := fun a b hab => by
    have := h a b hab.le
    nlinarith [mul_pos hm (sub_pos.2 hab)]
  set R := |f 0| / m with hR
  have hR0 : 0 ≤ R := by positivity
  have hmR : m * R = |f 0| := by
    rw [hR]
    field_simp
  have h1 : 0 ≤ f R := by
    have := h 0 R hR0
    rw [sub_zero, hmR] at this
    linarith [neg_abs_le (f 0)]
  have h2 : f (-R) ≤ 0 := by
    have := h (-R) 0 (neg_nonpos.2 hR0)
    rw [zero_sub, neg_neg, hmR] at this
    linarith [le_abs_self (f 0)]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hf.continuousOn ⟨h2, h1⟩
  exact ⟨x, hx, fun y hy => hmono.injective (hy.trans hx.symm)⟩

private theorem norm_sub_norm_le_lipschitz {K : ℝ≥0} {x : ℝ → E} (hx : LipschitzWith K x)
    (w : E) (a b : ℝ) : |‖x a - w‖ - ‖x b - w‖| ≤ K * |a - b| := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  simpa only [dist_eq_norm, Real.norm_eq_abs] using hx.dist_le_mul a b

private theorem norm_sub_norm_le_lipschitz' {K : ℝ≥0} {x : ℝ → E} (hx : LipschitzWith K x)
    (w : E) (a b : ℝ) : |‖w - x a‖ - ‖w - x b‖| ≤ K * |a - b| := by
  simpa only [norm_sub_rev w] using norm_sub_norm_le_lipschitz hx w a b

section

variable {c : ℝ} {xs xr : ℝ → E} {Ks Kr : ℝ≥0}

/-- The signal arrives at exactly one time. -/
theorem existsUnique_arrival (hr : LipschitzWith Kr xr) (hrc : (Kr : ℝ) < c) (τ : ℝ) :
    ∃! T, c * (T - τ) = ‖xr T - xs τ‖ := by
  have hrcont := hr.continuous
  have h := existsUnique_zero (f := fun T => c * (T - τ) - ‖xr T - xs τ‖)
    (sub_pos.2 hrc) (by fun_prop) fun a b hab => by
      have h1 := (le_abs_self _).trans (norm_sub_norm_le_lipschitz hr (xs τ) b a)
      rw [abs_of_nonneg (sub_nonneg.2 hab)] at h1
      nlinarith
  simpa only [sub_eq_zero] using h

theorem arrivalTime_spec (hr : LipschitzWith Kr xr) (hrc : (Kr : ℝ) < c) (τ : ℝ) :
    c * (arrivalTime c xs xr τ - τ) = ‖xr (arrivalTime c xs xr τ) - xs τ‖ :=
  Classical.epsilon_spec (existsUnique_arrival hr hrc τ).exists

theorem arrivalTime_eq_iff (hr : LipschitzWith Kr xr) (hrc : (Kr : ℝ) < c) {τ T : ℝ} :
    arrivalTime c xs xr τ = T ↔ c * (T - τ) = ‖xr T - xs τ‖ :=
  ⟨fun h => h ▸ arrivalTime_spec hr hrc τ,
    fun h => (existsUnique_arrival hr hrc τ).unique (arrivalTime_spec hr hrc τ) h⟩

/-- **The arrival time grows with the time of emission**: signals do not overtake each other. -/
theorem strictMono_arrivalTime (hs : LipschitzWith Ks xs) (hr : LipschitzWith Kr xr)
    (hsc : (Ks : ℝ) < c) (hrc : (Kr : ℝ) < c) : StrictMono (arrivalTime c xs xr) := by
  intro a b hab
  set Ta := arrivalTime c xs xr a with hTa
  set Tb := arrivalTime c xs xr b with hTb
  have ha : c * (Ta - a) = ‖xr Ta - xs a‖ := arrivalTime_spec hr hrc a
  have hb : c * (Tb - b) = ‖xr Tb - xs b‖ := arrivalTime_spec hr hrc b
  by_contra hle
  rw [not_lt] at hle
  have h1 := (le_abs_self _).trans (norm_sub_norm_le_lipschitz' hs (xr Ta) a b)
  rw [abs_sub_comm a b, abs_of_pos (sub_pos.2 hab)] at h1
  have h2 := (le_abs_self _).trans (norm_sub_norm_le_lipschitz hr (xs b) Ta Tb)
  rw [abs_of_nonneg (sub_nonneg.2 hle)] at h2
  nlinarith [mul_pos (sub_pos.2 hsc) (sub_pos.2 hab),
    mul_nonneg (sub_pos.2 hrc).le (sub_nonneg.2 hle)]

/-- The arrival time is a Lipschitz function of the time of emission. -/
theorem lipschitz_arrivalTime (hs : LipschitzWith Ks xs) (hr : LipschitzWith Kr xr)
    (hsc : (Ks : ℝ) < c) (hrc : (Kr : ℝ) < c) (a b : ℝ) :
    |arrivalTime c xs xr b - arrivalTime c xs xr a| ≤ (c + Ks) / (c - Kr) * |b - a| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm b]
    exact this b a (le_of_not_ge hab)
  have hmono := (strictMono_arrivalTime hs hr hsc hrc).monotone hab
  set Ta := arrivalTime c xs xr a
  set Tb := arrivalTime c xs xr b
  have ha : c * (Ta - a) = ‖xr Ta - xs a‖ := arrivalTime_spec hr hrc a
  have hb : c * (Tb - b) = ‖xr Tb - xs b‖ := arrivalTime_spec hr hrc b
  have h1 := (le_abs_self _).trans (norm_sub_norm_le_lipschitz' hs (xr Ta) b a)
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at h1
  have h2 := (le_abs_self _).trans (norm_sub_norm_le_lipschitz hr (xs b) Tb Ta)
  rw [abs_of_nonneg (sub_nonneg.2 hmono)] at h2
  rw [abs_of_nonneg (sub_nonneg.2 hmono), abs_of_nonneg (sub_nonneg.2 hab), div_mul_eq_mul_div,
    le_div_iff₀ (sub_pos.2 hrc)]
  nlinarith

/-- Every time of reception has a time of emission. -/
theorem surjective_arrivalTime (hs : LipschitzWith Ks xs) (hr : LipschitzWith Kr xr)
    (hsc : (Ks : ℝ) < c) (hrc : (Kr : ℝ) < c) : Function.Surjective (arrivalTime c xs xr) := by
  intro T
  have hscont := hs.continuous
  obtain ⟨σ, hσ, -⟩ := existsUnique_zero (f := fun σ => c * (T + σ) - ‖xr T - xs (-σ)‖)
    (sub_pos.2 hsc) (by fun_prop) fun a b hab => by
      have h1 := (le_abs_self _).trans (norm_sub_norm_le_lipschitz' hs (xr T) (-b) (-a))
      rw [neg_sub_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)] at h1
      nlinarith
  refine ⟨-σ, (arrivalTime_eq_iff hr hrc).2 ?_⟩
  rw [sub_neg_eq_add]
  exact sub_eq_zero.1 hσ

variable [InnerProductSpace ℝ E]

/-- **The rate of the arrival**: `dT/dτ = (c - n·v_s)/(c - n·v_r)`, with the unit vector `n`
from the point of emission to the point of reception. -/
theorem hasDerivAt_arrivalTime (hs : LipschitzWith Ks xs) (hr : LipschitzWith Kr xr)
    (hsc : (Ks : ℝ) < c) (hrc : (Kr : ℝ) < c) {τ : ℝ} {vs vr : E} (hvs : HasDerivAt xs vs τ)
    (hvr : HasDerivAt xr vr (arrivalTime c xs xr τ))
    (hne : xr (arrivalTime c xs xr τ) ≠ xs τ) :
    let d := xr (arrivalTime c xs xr τ) - xs τ
    let n := ‖d‖⁻¹ • d
    HasDerivAt (arrivalTime c xs xr) ((c - ⟪n, vs⟫) / (c - ⟪n, vr⟫)) τ := by
  intro d n
  set T := arrivalTime c xs xr τ with hT
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd0
  set D : ℝ × ℝ →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight vr
      - (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight vs with hD
  have hdiff : HasFDerivAt (fun q : ℝ × ℝ => xr q.2 - xs q.1) D (τ, T) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => xr q.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight vr) (τ, T) := by
      refine (hvr.hasFDerivAt.comp (τ, T) hasFDerivAt_snd).congr_fderiv ?_
      ext <;> simp
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => xs q.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight vs) (τ, T) := by
      refine (hvs.hasFDerivAt.comp (τ, T) hasFDerivAt_fst).congr_fderiv ?_
      ext <;> simp
    exact h1.sub h2
  have hnorm : HasFDerivAt (fun q : ℝ × ℝ => ‖xr q.2 - xs q.1‖) ((innerSL ℝ n).comp D)
      (τ, T) := by
    have h := hdiff.norm_sq.sqrt (pow_ne_zero 2 (by exact hdn))
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv ?_
    ext <;>
    · simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, n, real_inner_smul_left]
      field_simp
      exact mul_div_cancel_right₀ _ hdn
  have hG : HasFDerivAt (fun q : ℝ × ℝ => c * (q.2 - q.1) - ‖xr q.2 - xs q.1‖)
      (c • (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)
        - (innerSL ℝ n).comp D) (τ, T) :=
    ((hasFDerivAt_snd.sub hasFDerivAt_fst).const_mul c).sub hnorm
  have hn : ‖n‖ = 1 := norm_smul_inv_norm hd0
  have hpos : 0 < c - ⟪n, vr⟫ := by
    have h1 := real_inner_le_norm n vr
    rw [hn, one_mul] at h1
    exact sub_pos.2 ((h1.trans (hvr.le_of_lipschitz hr)).trans_lt hrc)
  have hL1 : (c • (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)
      - (innerSL ℝ n).comp D) (0, 1) = c - ⟪n, vr⟫ := by
    simp [hD]
  have hO : (fun a => arrivalTime c xs xr a - arrivalTime c xs xr τ) =O[𝓝 τ] fun a => a - τ :=
    IsBigO.of_bound ((c + Ks) / (c - Kr)) (Eventually.of_forall fun a => by
      simpa only [Real.norm_eq_abs] using lipschitz_arrivalTime hs hr hsc hrc τ a)
  have h := hasFDerivAt_of_implicit (Y := arrivalTime c xs xr) hG hO
    (Eventually.of_forall fun a => sub_eq_zero.2 (arrivalTime_spec hr hrc a))
    (hL1.trans_ne hpos.ne')
  refine h.hasDerivAt.congr_deriv ?_
  rw [smul_apply, hL1]
  simp [hD]
  field_simp
  ring

/-- **The received frequency.** A source sends the phase `φ(τ)`, with the angular frequency
`Ω = φ'` at the time of emission `e t`; the receiver sees the phase `φ(e t)`, with the angular
frequency `Ω (c - n·v_r)/(c - n·v_s)`. Here `e` is the time of emission as a function of the time
of reception, the inverse of `arrivalTime`. -/
theorem receivedFrequency (hs : LipschitzWith Ks xs) (hr : LipschitzWith Kr xr)
    (hsc : (Ks : ℝ) < c) (hrc : (Kr : ℝ) < c) {e φ : ℝ → ℝ}
    (he : ∀ t, arrivalTime c xs xr (e t) = t) {t Ω : ℝ} {vs vr : E}
    (hvs : HasDerivAt xs vs (e t)) (hvr : HasDerivAt xr vr t) (hφ : HasDerivAt φ Ω (e t))
    (hne : xr t ≠ xs (e t)) :
    let d := xr t - xs (e t)
    let n := ‖d‖⁻¹ • d
    HasDerivAt (fun t => φ (e t)) (Ω * ((c - ⟪n, vr⟫) / (c - ⟪n, vs⟫))) t := by
  intro d n
  have hmono := strictMono_arrivalTime hs hr hsc hrc
  have hinv : ∀ a, e (arrivalTime c xs xr a) = a := fun a => hmono.injective (he _)
  have hemono : Monotone e := fun a b hab =>
    hmono.le_iff_le.1 (by rwa [he, he])
  have hecont : Continuous e :=
    hemono.continuous_of_surjective fun a => ⟨_, hinv a⟩
  have h := hasDerivAt_arrivalTime hs hr hsc hrc (τ := e t) hvs (by rwa [he t]) (by rwa [he t])
  dsimp only at h
  rw [he t] at h
  have hn : ‖n‖ = 1 := norm_smul_inv_norm (sub_ne_zero.2 hne)
  have hpos : ∀ {v : E} {K : ℝ≥0}, ‖v‖ ≤ K → (K : ℝ) < c → 0 < c - ⟪n, v⟫ := by
    intro v K hv hK
    have h1 := real_inner_le_norm n v
    rw [hn, one_mul] at h1
    exact sub_pos.2 ((h1.trans hv).trans_lt hK)
  have h1 := hpos (hvs.le_of_lipschitz hs) hsc
  have h2 := hpos (hvr.le_of_lipschitz hr) hrc
  have hde : HasDerivAt e ((c - ⟪n, vs⟫) / (c - ⟪n, vr⟫))⁻¹ t :=
    h.of_local_left_inverse hecont.continuousAt (div_ne_zero h1.ne' h2.ne')
      (Eventually.of_forall he)
  refine (hφ.comp t hde).congr_deriv ?_
  rw [inv_div]

end

/-! ### On a line -/

private theorem lipschitz_uniform (L v : ℝ) : LipschitzWith ‖v‖₊ fun t : ℝ => L + v * t := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs, add_sub_add_left_eq_sub,
    ← mul_sub, abs_mul]

/-- **The effect of Doppler on a line.** A source at `v_s τ` and a receiver ahead of it at
`L + v_r t`: a tone with the angular frequency `Ω` is received with `Ω (c - v_r)/(c - v_s)`. -/
theorem receivedFrequency_line {c vs vr L t Ω : ℝ} (hs : |vs| < c) (hr : |vr| < c)
    (hahead : vs * t < L + vr * t) :
    let e : ℝ → ℝ := fun t => ((c - vr) * t - L) / (c - vs)
    vs * e t < L + vr * t ∧ arrivalTime c (fun τ => vs * τ) (fun t => L + vr * t) (e t) = t ∧
      HasDerivAt (fun t => Ω * e t) (Ω * ((c - vr) / (c - vs))) t := by
  intro e
  have hcs : 0 < c - vs := sub_pos.2 ((le_abs_self _).trans_lt hs)
  have hcr : 0 < c - vr := sub_pos.2 ((le_abs_self _).trans_lt hr)
  have hdist : L + vr * t - vs * e t = c * (L + vr * t - vs * t) / (c - vs) := by
    simp only [e]
    field_simp
    ring
  have hpos : vs * e t < L + vr * t := by
    rw [← sub_pos, hdist]
    have hc : 0 < c := (abs_nonneg _).trans_lt hs
    exact div_pos (mul_pos hc (sub_pos.2 hahead)) hcs
  refine ⟨hpos, ?_, ?_⟩
  · refine (arrivalTime_eq_iff (lipschitz_uniform L vr) (by simpa using hr)).2 ?_
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hpos), hdist]
    simp only [e]
    field_simp
    ring
  · have h := (((hasDerivAt_id' t).const_mul (c - vr)).sub_const L).div_const (c - vs)
    rw [mul_one] at h
    exact h.const_mul Ω

/-- **The frequency is not a function of the relative velocity**: a receiver that moves away with
`c/2` and a source that moves towards the receiver with `c/2` have the same relative velocity but
change the frequency by different factors (`1/2` and `2`). -/
theorem doppler_not_function_of_relative_velocity {c : ℝ} (hc : 0 < c) :
    ¬ ∃ g : ℝ → ℝ, ∀ vs vr : ℝ, |vs| < c → |vr| < c → (c - vr) / (c - vs) = g (vr - vs) := by
  rintro ⟨g, hg⟩
  have h2 : |c / 2| < c := by
    rw [abs_of_pos (half_pos hc)]
    exact half_lt_self hc
  have h0 : |(0 : ℝ)| < c := by simpa using hc
  have a := hg 0 (c / 2) h0 h2
  have b := hg (-(c / 2)) 0 (by rwa [abs_neg]) h0
  simp only [zero_sub, neg_neg, sub_zero] at a b
  rw [← a, sub_neg_eq_add] at b
  field_simp at b
  nlinarith

end PhysicsMath.FluidDynamics.Sound
