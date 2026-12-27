module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.Compact
public import PhysicsMath.Optics.Interfaces.PlaneWave

/-!
# Fermat's principle

Light of speed `1/n₁` goes from the point `(0, 0, -h₁)` of the first medium to the point
`(d, 0, h₂)` of the second along two straight segments that meet at a point `(s, w, 0)` of the
interface. The path of least time exists, is unique, lies in the plane of incidence and obeys
Snell's law.

## Physical assumptions
- Fermat's principle is not a postulate: this file only studies the minimum of the travel time.
  That the path of least time obeys the same law as the wave fronts of `Refraction.lean` is the
  content of the comparison. The speed `1/n` is that of plane waves, `phase_translate`.
- The paths are two straight segments.

## Main results
- `exists_forall_travelTime_lt`: there is exactly one fastest crossing point
- `travelTime_lt_iff_snell`: it is the point where `n₁ sin θ₁ = n₂ sin θ₂`
- `travelTime_le_space`: a crossing point outside the plane of incidence takes longer

## References
- M. Born, E. Wolf, *Principles of Optics*, §3.3.2
-/

@[expose] public section

open Filter

namespace PhysicsMath.Optics.Interfaces

/-- The travel time through the point `(s, w, 0)` of the interface. -/
noncomputable def travelTime (M₁ M₂ : Medium) (h₁ h₂ d s w : ℝ) : ℝ :=
  M₁.index * √(s ^ 2 + w ^ 2 + h₁ ^ 2) + M₂.index * √((d - s) ^ 2 + w ^ 2 + h₂ ^ 2)

variable {M₁ M₂ : Medium} {h₁ h₂ d s w : ℝ}

/-- Leaving the plane of incidence costs time. -/
theorem travelTime_le_space (h : w ≠ 0) :
    travelTime M₁ M₂ h₁ h₂ d s 0 < travelTime M₁ M₂ h₁ h₂ d s w := by
  have hw : 0 < w ^ 2 := lt_of_le_of_ne (sq_nonneg w) (pow_ne_zero 2 h).symm
  refine add_lt_add (mul_lt_mul_of_pos_left ?_ M₁.index_pos)
    (mul_lt_mul_of_pos_left ?_ M₂.index_pos)
  · exact Real.sqrt_lt_sqrt (by positivity) (by simpa using hw)
  · exact Real.sqrt_lt_sqrt (by positivity) (by simpa using hw)

theorem hasDerivAt_sqrt_sq_add {h : ℝ} (hh : h ≠ 0) (s : ℝ) :
    HasDerivAt (fun x => √(x ^ 2 + h ^ 2)) (s / √(s ^ 2 + h ^ 2)) s := by
  have hpos : 0 < s ^ 2 + h ^ 2 := by positivity
  refine (((hasDerivAt_pow 2 s).add_const (h ^ 2)).sqrt hpos.ne').congr_deriv ?_
  have := (Real.sqrt_pos.2 hpos).ne'
  push_cast
  field_simp

theorem strictMono_div_sqrt {h : ℝ} (hh : h ≠ 0) :
    StrictMono fun s : ℝ => s / √(s ^ 2 + h ^ 2) := by
  have hpos : ∀ s : ℝ, 0 < s ^ 2 + h ^ 2 := fun s => by positivity
  refine strictMono_of_deriv_pos fun s => ?_
  have hr := Real.sqrt_pos.2 (hpos s)
  have hd := (hasDerivAt_id s).div (hasDerivAt_sqrt_sq_add hh s) hr.ne'
  change 0 < deriv (id / fun x => √(x ^ 2 + h ^ 2)) s
  rw [hd.deriv]
  refine div_pos ?_ (pow_pos hr 2)
  have h2 : s * (s / √(s ^ 2 + h ^ 2)) = s ^ 2 / √(s ^ 2 + h ^ 2) := by ring
  rw [id, one_mul, h2, sub_pos, div_lt_iff₀ hr, Real.mul_self_sqrt (hpos s).le]
  exact lt_add_of_pos_right _ (by positivity)

/-- The derivative of the travel time with respect to the crossing point. -/
noncomputable def travelTimeDeriv (M₁ M₂ : Medium) (h₁ h₂ d s : ℝ) : ℝ :=
  M₁.index * (s / √(s ^ 2 + h₁ ^ 2)) - M₂.index * ((d - s) / √((d - s) ^ 2 + h₂ ^ 2))

theorem hasDerivAt_travelTime (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) (s : ℝ) :
    HasDerivAt (fun x => travelTime M₁ M₂ h₁ h₂ d x 0) (travelTimeDeriv M₁ M₂ h₁ h₂ d s) s := by
  have h := ((hasDerivAt_sqrt_sq_add hh₁ s).const_mul M₁.index).add
    (((hasDerivAt_sqrt_sq_add hh₂ (d - s)).comp s ((hasDerivAt_id s).const_sub d)).const_mul
      M₂.index)
  have hf : (fun x => travelTime M₁ M₂ h₁ h₂ d x 0)
      = fun x => M₁.index * √(x ^ 2 + h₁ ^ 2) + M₂.index * √((d - x) ^ 2 + h₂ ^ 2) := by
    funext x
    simp [travelTime]
  rw [hf]
  refine h.congr_deriv ?_
  rw [travelTimeDeriv]
  ring

theorem strictMono_travelTimeDeriv (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    StrictMono (travelTimeDeriv M₁ M₂ h₁ h₂ d) := by
  intro x y hxy
  have h1 := mul_lt_mul_of_pos_left (strictMono_div_sqrt hh₁ hxy) M₁.index_pos
  have h2 := mul_lt_mul_of_pos_left
    (strictMono_div_sqrt hh₂ (show d - y < d - x by linarith)) M₂.index_pos
  exact sub_lt_sub h1 h2

/-- A crossing point where the derivative vanishes is faster than every other one. -/
theorem travelTime_lt_of_deriv_eq_zero (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (h0 : travelTimeDeriv M₁ M₂ h₁ h₂ d s = 0) {x : ℝ} (hx : x ≠ s) :
    travelTime M₁ M₂ h₁ h₂ d s 0 < travelTime M₁ M₂ h₁ h₂ d x 0 := by
  have hd := hasDerivAt_travelTime (M₁ := M₁) (M₂ := M₂) (d := d) hh₁ hh₂
  have hc : Continuous fun x => travelTime M₁ M₂ h₁ h₂ d x 0 :=
    continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hmono := strictMono_travelTimeDeriv (M₁ := M₁) (M₂ := M₂) (d := d) hh₁ hh₂
  rcases lt_or_gt_of_ne hx with h | h
  · obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope _ _ h hc.continuousOn fun y _ => hd y
    have h1 := h0 ▸ hmono hc'.2
    rw [he, div_neg_iff] at h1
    rcases h1 with ⟨-, h2⟩ | ⟨h2, -⟩
    · linarith
    · linarith
  · obtain ⟨c, hc', he⟩ := exists_hasDerivAt_eq_slope _ _ h hc.continuousOn fun y _ => hd y
    have h1 := h0 ▸ hmono hc'.1
    rw [he] at h1
    have h2 := (div_pos_iff_of_pos_right (sub_pos.2 h)).1 h1
    linarith

/-- There is a crossing point that satisfies Snell's law. -/
theorem exists_travelTimeDeriv_eq_zero (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    ∃ s, travelTimeDeriv M₁ M₂ h₁ h₂ d s = 0 := by
  have hd := hasDerivAt_travelTime (M₁ := M₁) (M₂ := M₂) (d := d) hh₁ hh₂
  have hc : Continuous fun x => travelTime M₁ M₂ h₁ h₂ d x 0 :=
    continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hlim : Tendsto (fun x => travelTime M₁ M₂ h₁ h₂ d x 0) (cocompact ℝ) atTop := by
    refine tendsto_atTop_mono (fun x => ?_) (tendsto_norm_cocompact_atTop.const_mul_atTop
      M₁.index_pos)
    have h1 : ‖x‖ ≤ √(x ^ 2 + 0 ^ 2 + h₁ ^ 2) := by
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg h₁])
    exact (mul_le_mul_of_nonneg_left h1 M₁.index_pos.le).trans
      (le_add_of_nonneg_right (mul_nonneg M₂.index_pos.le (Real.sqrt_nonneg _)))
  obtain ⟨s, hs⟩ := hc.exists_forall_le hlim
  exact ⟨s, (IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall hs) (hd s))⟩

/-- **The path of least time obeys Snell's law**: a crossing point `s` is faster than all others
exactly if `n₁ sin θ₁ = n₂ sin θ₂`, where `sin θ₁ = s/√(s² + h₁²)` and
`sin θ₂ = (d - s)/√((d - s)² + h₂²)`. -/
theorem travelTime_lt_iff_snell (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    (∀ x ≠ s, travelTime M₁ M₂ h₁ h₂ d s 0 < travelTime M₁ M₂ h₁ h₂ d x 0) ↔
      M₁.index * (s / √(s ^ 2 + h₁ ^ 2))
        = M₂.index * ((d - s) / √((d - s) ^ 2 + h₂ ^ 2)) := by
  rw [← sub_eq_zero]
  change _ ↔ travelTimeDeriv M₁ M₂ h₁ h₂ d s = 0
  refine ⟨fun h => ?_, fun h x hx => travelTime_lt_of_deriv_eq_zero hh₁ hh₂ h hx⟩
  have hmin : IsLocalMin (fun x => travelTime M₁ M₂ h₁ h₂ d x 0) s := by
    refine Eventually.of_forall fun x => ?_
    rcases eq_or_ne x s with rfl | hx
    · exact le_rfl
    · exact (h x hx).le
  exact hmin.hasDerivAt_eq_zero (hasDerivAt_travelTime hh₁ hh₂ s)

/-- There is exactly one fastest crossing point. -/
theorem exists_forall_travelTime_lt (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    ∃! s, ∀ x ≠ s, travelTime M₁ M₂ h₁ h₂ d s 0 < travelTime M₁ M₂ h₁ h₂ d x 0 := by
  obtain ⟨s, hs⟩ := exists_travelTimeDeriv_eq_zero (M₁ := M₁) (M₂ := M₂) (d := d) hh₁ hh₂
  refine ⟨s, fun x hx => travelTime_lt_of_deriv_eq_zero hh₁ hh₂ hs hx, fun y hy => ?_⟩
  by_contra h
  exact lt_asymm (hy s (Ne.symm h)) (travelTime_lt_of_deriv_eq_zero hh₁ hh₂ hs h)

end PhysicsMath.Optics.Interfaces
