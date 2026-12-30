module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Relativity.BlackHoles.Rotating.Metric

/-!
# The horizons of Kerr's metric

`Δ = r² - 2 M r + a²` has a zero exactly for `a² ≤ M²`, at `r_± = M ± √(M² - a²)`. In the
coordinates `(v, r, u, φ)` of `Metric.lean`, which are regular there, a causal vector `w` towards
the future satisfies `2 w^r P ≤ Δ P²/Σ` with `P = w^v - a (1 - u²) w^φ`. So where `Δ ≤ 0` the
radius cannot increase, and nothing comes out from `r ≤ r_+`. The surfaces `Δ = 0` are null, with
the generator `∂_v + Ω_H ∂_φ`, where `Ω_H = a/(r_h² + a²) = a/(2 M r_h)`.

The direction towards the future is that of the null vector `-∂_r`: `g(w, -∂_r) = P ≥ 0`, and
where `P = 0` (then a causal `w` is a multiple of `∂_r`) it points inwards, `w^r < 0`.

## Physical assumptions
- Signals move on causal curves: matter and light do not move faster than light.

## Inputs
The metric and the time orientation, by which the region `Δ < 0` is a black hole and not a white
hole. No field equation is used.

## Main definitions
- `kerrRPlus`, `kerrRMinus`, `kerrOmegaH`
- `IsFutureCausalKerr`, `IsFutureCausalKerrOn`

## Main results
- `exists_kerrDelta_eq_zero_iff`, `exists_pos_kerr_horizon_iff`, `kerrDelta_eq_mul`
- `kerr_norm`
- `IsFutureCausalKerr.radial_neg_of_delta_neg`: between `r_-` and `r_+` the radius decreases
- `IsFutureCausalKerrOn.radius_le_of_nonpos`: **nothing comes out**
- `kerrMatrix_mulVec_generator`: the horizon is a null surface

## Not covered
The event horizon as a property of the whole spacetime, and the inner horizon as a Cauchy horizon.

## References
- R. H. Boyer, R. W. Lindquist, *Maximal Analytic Extension of the Kerr Metric*, J. Math. Phys. 8,
  265 (1967), doi 10.1063/1.1705193
- B. Carter, *Global Structure of the Kerr Family of Gravitational Fields*, Phys. Rev. 174, 1559
  (1968), doi 10.1103/PhysRev.174.1559
-/

@[expose] public section

open scoped Matrix Topology
open Set

namespace PhysicsMath.Relativity.BlackHoles

/-- The radius `r_+ = M + √(M² - a²)` of the outer horizon. -/
noncomputable def kerrRPlus (M a : ℝ) : ℝ := M + √(M ^ 2 - a ^ 2)

/-- The radius `r_- = M - √(M² - a²)` of the inner horizon. -/
noncomputable def kerrRMinus (M a : ℝ) : ℝ := M - √(M ^ 2 - a ^ 2)

/-- The **angular velocity of the horizon** at the radius `r_h`, `Ω_H = a/(r_h² + a²)`, in units of
`1/length`. -/
noncomputable def kerrOmegaH (a rh : ℝ) : ℝ := a / (rh ^ 2 + a ^ 2)

variable {M a r rh u : ℝ}

theorem kerrDelta_eq_mul (h : a ^ 2 ≤ M ^ 2) (r : ℝ) :
    kerrDelta M a r = (r - kerrRPlus M a) * (r - kerrRMinus M a) := by
  unfold kerrDelta kerrRPlus kerrRMinus
  linear_combination Real.sq_sqrt (sub_nonneg.2 h)

theorem kerrDelta_kerrRPlus (h : a ^ 2 ≤ M ^ 2) : kerrDelta M a (kerrRPlus M a) = 0 := by
  rw [kerrDelta_eq_mul h, sub_self, zero_mul]

theorem kerrDelta_kerrRMinus (h : a ^ 2 ≤ M ^ 2) : kerrDelta M a (kerrRMinus M a) = 0 := by
  rw [kerrDelta_eq_mul h, sub_self, mul_zero]

theorem kerrRMinus_le_kerrRPlus (M a : ℝ) : kerrRMinus M a ≤ kerrRPlus M a := by
  unfold kerrRMinus kerrRPlus
  linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]

theorem kerrRPlus_pos (hM : 0 < M) : 0 < kerrRPlus M a :=
  add_pos_of_pos_of_nonneg hM (Real.sqrt_nonneg _)

/-- **A horizon exists exactly for `a² ≤ M²`**. -/
theorem exists_kerrDelta_eq_zero_iff (M a : ℝ) : (∃ r, kerrDelta M a r = 0) ↔ a ^ 2 ≤ M ^ 2 := by
  refine ⟨fun ⟨r, hr⟩ => ?_, fun h => ⟨_, kerrDelta_kerrRPlus h⟩⟩
  unfold kerrDelta at hr
  nlinarith [sq_nonneg (r - M)]

/-- A horizon at a positive radius exists exactly for `|a| ≤ M`, `0 < M`. -/
theorem exists_pos_kerr_horizon_iff (M a : ℝ) :
    (∃ r, 0 < r ∧ kerrDelta M a r = 0) ↔ a ^ 2 ≤ M ^ 2 ∧ 0 < M := by
  constructor
  · rintro ⟨r, hr, h0⟩
    refine ⟨(exists_kerrDelta_eq_zero_iff M a).1 ⟨r, h0⟩, ?_⟩
    unfold kerrDelta at h0
    by_contra hM
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hM) hr.le, sq_nonneg a, pow_pos hr 2]
  · exact fun ⟨h, hM⟩ => ⟨_, kerrRPlus_pos hM, kerrDelta_kerrRPlus h⟩

/-- On a horizon `r_h² + a² = 2 M r_h`, so `Ω_H = a/(2 M r_h)`. -/
theorem kerrOmegaH_eq_of_delta_eq_zero (h : kerrDelta M a rh = 0) :
    kerrOmegaH a rh = a / (2 * M * rh) := by
  unfold kerrDelta at h
  rw [kerrOmegaH]
  congr 1
  linarith

/-! ### Causal curves -/

/-- **The norm of a vector** in terms of `P = w^v - a (1 - u²) w^φ`:
`g(w, w) = Δ P²/Σ - 2 P w^r - (1 - u²) Σ (w^φ - a P/Σ)² - Σ (w^u)²/(1 - u²)`. -/
theorem kerr_norm (hS : kerrSigma a r u ≠ 0) (hu : 1 - u ^ 2 ≠ 0) (w : Fin 4 → ℝ) :
    w ⬝ᵥ (kerrMatrix M a r u *ᵥ w)
      = kerrDelta M a r * (w 0 - a * (1 - u ^ 2) * w 3) ^ 2 / kerrSigma a r u
        - 2 * (w 0 - a * (1 - u ^ 2) * w 3) * w 1
        - (1 - u ^ 2) * kerrSigma a r u
          * (w 3 - a * (w 0 - a * (1 - u ^ 2) * w 3) / kerrSigma a r u) ^ 2
        - kerrSigma a r u * w 2 ^ 2 / (1 - u ^ 2) := by
  simp [kerrMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  field_simp
  simp only [kerrSigma, kerrDelta]
  ring

/-- The vector `w` at the point `y` is **causal and future directed**: `g(w, w) ≥ 0`,
`P = w^v - a (1 - u²) w^φ ≥ 0`, and `w^r < 0` where `P = 0`. -/
def IsFutureCausalKerr (M a : ℝ) (y w : Fin 4 → ℝ) : Prop :=
  0 ≤ w ⬝ᵥ (kerrMatrix M a (y 1) (y 2) *ᵥ w) ∧ 0 ≤ w 0 - a * (1 - y 2 ^ 2) * w 3 ∧
    (w 0 - a * (1 - y 2 ^ 2) * w 3 = 0 → w 1 < 0)

namespace IsFutureCausalKerr

variable {y w : Fin 4 → ℝ}

/-- The radial velocity is at most `Δ P/(2 Σ)`. -/
theorem radial_le (h : IsFutureCausalKerr M a y w) (hy : y ∈ kerrDomain a) :
    w 1 ≤ kerrDelta M a (y 1) * (w 0 - a * (1 - y 2 ^ 2) * w 3)
      / (2 * kerrSigma a (y 1) (y 2)) := by
  obtain ⟨hS, hu⟩ := ne_zero_of_mem_kerrDomain hy
  have hS0 : 0 < kerrSigma a (y 1) (y 2) := hy.1
  have hs : 0 < 1 - y 2 ^ 2 := sub_pos.2 hy.2
  set P := w 0 - a * (1 - y 2 ^ 2) * w 3 with hP
  rcases h.2.1.eq_or_lt with h0 | h0
  · rw [← hP] at h0
    rw [← h0, mul_zero, zero_div]
    exact (h.2.2 h0.symm).le
  · have h1 := h.1
    rw [kerr_norm hS hu, ← hP] at h1
    have h2 : 0 ≤ (1 - y 2 ^ 2) * kerrSigma a (y 1) (y 2)
        * (w 3 - a * P / kerrSigma a (y 1) (y 2)) ^ 2
        + kerrSigma a (y 1) (y 2) * w 2 ^ 2 / (1 - y 2 ^ 2) := by positivity
    have h3 : 2 * P * w 1 ≤ kerrDelta M a (y 1) * P ^ 2 / kerrSigma a (y 1) (y 2) := by
      linarith
    refine le_of_mul_le_mul_left ?_ (mul_pos two_pos h0)
    refine h3.trans_eq ?_
    rw [← hP]
    field_simp

/-- Where `Δ ≤ 0` the radius cannot increase. -/
theorem radial_nonpos (h : IsFutureCausalKerr M a y w) (hy : y ∈ kerrDomain a)
    (hD : kerrDelta M a (y 1) ≤ 0) : w 1 ≤ 0 :=
  (h.radial_le hy).trans <| div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hD h.2.1) (mul_pos two_pos hy.1).le

/-- **Where `Δ < 0`, that is between `r_-` and `r_+`, the radius decreases.** -/
theorem radial_neg_of_delta_neg (h : IsFutureCausalKerr M a y w) (hy : y ∈ kerrDomain a)
    (hD : kerrDelta M a (y 1) < 0) : w 1 < 0 := by
  rcases h.2.1.eq_or_lt with h0 | h0
  · exact h.2.2 h0.symm
  · exact (h.radial_le hy).trans_lt <| div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hD h0)
      (mul_pos two_pos hy.1)

end IsFutureCausalKerr

/-- The curve `x` with velocity `v` is **causal and future directed** on `s`: it stays in the
chart, `v` is its velocity, and the velocity is causal and future directed. -/
def IsFutureCausalKerrOn (M a : ℝ) (x v : ℝ → Fin 4 → ℝ) (s : Set ℝ) : Prop :=
  ∀ l ∈ s, x l ∈ kerrDomain a ∧ HasDerivAt x (v l) l ∧ IsFutureCausalKerr M a (x l) (v l)

/-- The ingoing light rays `v, u, φ` constant, `r = r₀ - l`, are causal curves towards the
future. -/
theorem isFutureCausalKerrOn_ingoing (M a : ℝ) (y : Fin 4 → ℝ) {s : Set ℝ}
    (hs : ∀ l ∈ s, y - l • Pi.single 1 1 ∈ kerrDomain a) :
    IsFutureCausalKerrOn M a (fun l => y - l • Pi.single 1 1) (fun _ => -Pi.single 1 1) s := by
  refine fun l hl => ⟨hs l hl, ?_, ?_⟩
  · have h := ((hasDerivAt_id' l).smul_const (Pi.single (M := fun _ : Fin 4 => ℝ) 1 1)).const_sub y
    simpa using h
  · simp [IsFutureCausalKerr, kerrMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_four]

namespace IsFutureCausalKerrOn

variable {x v : ℝ → Fin 4 → ℝ} {l₁ l₂ l : ℝ}

private theorem hasDerivAt_coord {s : Set ℝ} (h : IsFutureCausalKerrOn M a x v s) (hl : l ∈ s)
    (i : Fin 4) : HasDerivAt (fun m => x m i) (v l i) l :=
  hasDerivAt_pi.1 (h l hl).2.1 i

/-- **Nothing comes out**: a causal curve towards the future with continuous velocity that starts
at or below a radius `r_h` with `Δ(r_h) ≤ 0` stays at or below `r_h`. -/
theorem radius_le_of_nonpos (h : IsFutureCausalKerrOn M a x v (Icc l₁ l₂))
    (hv : ContinuousOn v (Icc l₁ l₂)) (hD : kerrDelta M a rh ≤ 0) (h0 : x l₁ 1 ≤ rh)
    (hl : l ∈ Icc l₁ l₂) : x l 1 ≤ rh := by
  by_contra hn
  rw [not_le] at hn
  have hsub : Icc l₁ l ⊆ Icc l₁ l₂ := Icc_subset_Icc_right hl.2
  have hx : ∀ i, ContinuousOn (fun m => x m i) (Icc l₁ l) := fun i m hm =>
    (h.hasDerivAt_coord (hsub hm) i).continuousAt.continuousWithinAt
  have hvc : ∀ i, ContinuousOn (fun m => v m i) (Icc l₁ l) := fun i =>
    (continuous_apply i).comp_continuousOn (hv.mono hsub)
  -- the last parameter value before `l` at which the radius is at most `r_h`
  set S : Set ℝ := Icc l₁ l ∩ (fun m => x m 1) ⁻¹' Iic rh with hS
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((hx 1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have hSne : S.Nonempty := ⟨l₁, left_mem_Icc.2 hl.1, h0⟩
  set b := sSup S with hb
  have hbS : b ∈ S := hSc.sSup_mem hSne
  have hbl : b ≤ l := hbS.1.2
  have habove : ∀ m ∈ Ioc b l, rh < x m 1 := fun m hm => by
    by_contra hm'
    exact absurd (le_csSup hSc.bddAbove ⟨⟨hbS.1.1.trans hm.1.le, hm.2⟩, not_lt.1 hm'⟩)
      (not_le.2 hm.1)
  -- `Δ ≤ (r - r_h) (r + r_h - 2M)` bounds the radial velocity by a multiple of `r - r_h`
  have hk : ContinuousOn (fun m => (x m 1 + rh - 2 * M) * (v m 0 - a * (1 - x m 2 ^ 2) * v m 3)
      / (2 * kerrSigma a (x m 1) (x m 2))) (Icc l₁ l) := by
    refine ContinuousOn.div ?_ ?_ fun m hm => (mul_pos two_pos (h m (hsub hm)).1.1).ne'
    · exact (((hx 1).add continuousOn_const).sub continuousOn_const).mul
        ((hvc 0).sub ((continuousOn_const.mul (continuousOn_const.sub ((hx 2).pow 2))).mul
          (hvc 3)))
    · exact continuousOn_const.mul (((hx 1).pow 2).add (continuousOn_const.mul ((hx 2).pow 2)))
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hk).bddAbove
  set w : ℝ → ℝ := fun m => (x m 1 - rh) * Real.exp (-K * m) with hw
  have hsub' : Icc b l ⊆ Icc l₁ l := Icc_subset_Icc_left hbS.1.1
  have hwd : ∀ m ∈ Icc b l, HasDerivAt w
      ((v m 1 - K * (x m 1 - rh)) * Real.exp (-K * m)) m := fun m hm => by
    refine (((h.hasDerivAt_coord (hsub (hsub' hm)) 1).sub_const rh).fun_mul
      ((hasDerivAt_id' m).const_mul (-K)).exp).congr_deriv ?_
    ring
  have hanti : AntitoneOn w (Icc b l) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun m hm => (hwd m hm).continuousAt.continuousWithinAt)
      (fun m hm => (hwd m (interior_subset hm)).hasDerivWithinAt) fun m hm => ?_
    rw [interior_Icc] at hm
    have hm' := Ioo_subset_Icc_self hm
    refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (Real.exp_pos _).le
    have hmem := h m (hsub (hsub' hm'))
    have hr : 0 ≤ x m 1 - rh := sub_nonneg.2 (habove m (Ioo_subset_Ioc_self hm)).le
    have hΔ : kerrDelta M a (x m 1) ≤ (x m 1 - rh) * (x m 1 + rh - 2 * M) := by
      unfold kerrDelta at hD ⊢
      linear_combination hD
    have hKm := hK ⟨m, hsub' hm', rfl⟩
    refine (hmem.2.2.radial_le hmem.1).trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hΔ hmem.2.2.2.1)
      (mul_pos two_pos hmem.1.1).le).trans ?_
    rw [mul_assoc, mul_div_assoc, mul_comm K]
    exact mul_le_mul_of_nonneg_left hKm hr
  have hfin := hanti (left_mem_Icc.2 hbl) (right_mem_Icc.2 hbl) hbl
  have hwb : w b ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hbS.2) (Real.exp_pos _).le
  exact absurd (hfin.trans hwb) (not_le.2 (mul_pos (sub_pos.2 hn) (Real.exp_pos _)))

end IsFutureCausalKerrOn

/-! ### The horizon as a null surface -/

/-- Where `Σ` does not vanish, `r² + a²` does not either. -/
theorem sq_add_sq_ne_zero_of_kerrSigma_ne_zero (hS : kerrSigma a r u ≠ 0) : r ^ 2 + a ^ 2 ≠ 0 := by
  refine fun h => hS ?_
  obtain ⟨hr, ha⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg r) (sq_nonneg a)).1 h
  simp [kerrSigma, hr, ha]

/-- On a horizon `Δ(r_h) = 0`, the vector `χ = ∂_v + Ω_H ∂_φ` has `g(χ, ·) = -Σ/(r_h² + a²) dr`:
it is null, tangent to the surface `r = r_h` and orthogonal to all its tangent vectors. So the
surface is null, with the generator `χ`. -/
theorem kerrMatrix_mulVec_generator (hD : kerrDelta M a rh = 0) (hS : kerrSigma a rh u ≠ 0) :
    kerrMatrix M a rh u *ᵥ ![1, 0, 0, kerrOmegaH a rh]
      = Pi.single 1 (-kerrSigma a rh u / (rh ^ 2 + a ^ 2)) := by
  have hr := sq_add_sq_ne_zero_of_kerrSigma_ne_zero hS
  have hM : 2 * M * rh = rh ^ 2 + a ^ 2 := by
    unfold kerrDelta at hD
    linarith
  have hM' : 2 * M * a * rh * (1 - u ^ 2) = a * (1 - u ^ 2) * (rh ^ 2 + a ^ 2) := by
    rw [← hM]
    ring
  ext i
  fin_cases i <;>
    simp [kerrMatrix, kerrOmegaH, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hD, hM, hM'] <;>
    field_simp <;> simp only [kerrSigma] <;> ring

/-- The generator `∂_v + Ω_H ∂_φ` of a horizon is null. -/
theorem kerr_generator_null (hD : kerrDelta M a rh = 0) (hS : kerrSigma a rh u ≠ 0) :
    ![1, 0, 0, kerrOmegaH a rh] ⬝ᵥ (kerrMatrix M a rh u *ᵥ ![1, 0, 0, kerrOmegaH a rh]) = 0 := by
  rw [kerrMatrix_mulVec_generator hD hS]
  simp

end PhysicsMath.Relativity.BlackHoles
