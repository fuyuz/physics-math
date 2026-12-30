module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Relativity.BlackHoles.Rotating.HorizonGeometry
public import PhysicsMath.Relativity.BlackHoles.Thermodynamics.Temperature

/-!
# The mechanics of rotating black holes and the irreducible mass

A black hole of the Kerr family is given by the mass `M = G m/c²` (a length) and the angular
momentum `J = G j/c³ = M a` (a length squared). Its **irreducible mass** is defined by
`M_ir² = M r_+/2 = (M² + √(M⁴ - J²))/2`, so that the area of the horizon is `16 π M_ir²` and
`M² = M_ir² + J²/(4 M_ir²)`.

A change of the hole with `δM ≥ Ω_H δJ` does not decrease `M_ir`: the area does not decrease. So at
most the fraction `1 - 1/√2` of the mass can be extracted. The changes of the mass obey
`dM = κ dA/(8π) + Ω_H dJ`, and `M = κ A/(4π) + 2 Ω_H J`.

## Physical assumptions
- The states of the hole are the Kerr solutions. That a process moves it along this family with
  `δM ≥ Ω_H δJ` (matter with a causal momentum that enters the horizon, see `Penrose.lean`) is an
  input, an approximation of test matter on a fixed background.
- Where a temperature is mentioned, the Hawking temperature `ħ c κ/(2π)` of
  `Thermodynamics/Temperature.lean` is an input; it is not derived here.

## Main definitions
- `kerrIrreducibleSq`, `kerrAreaOfSpin`

## Main results
- `kerr_mass_sq_eq`, `kerrAreaOfSpin_eq_horizonArea`
- `hasDerivAt_kerrIrreducibleSq`, `monotoneOn_kerrIrreducibleSq`: **the area does not decrease**
- `kerr_extracted_energy_le`: at most `29.3 %` of the mass can be extracted
- `kerr_first_law`, `kerr_smarr`, `kerrSurfaceGravity_eq_zero_iff`

## Not covered
The area theorem for general spacetimes, the third law.

## References
- D. Christodoulou, *Reversible and Irreversible Transformations in Black-Hole Physics*, Phys.
  Rev. Lett. 25, 1596 (1970), doi 10.1103/PhysRevLett.25.1596
- L. Smarr, *Mass Formula for Kerr Black Holes*, Phys. Rev. Lett. 30, 71 (1973),
  doi 10.1103/PhysRevLett.30.71
- J. M. Bardeen, B. Carter, S. W. Hawking, *The four laws of black hole mechanics*, Commun. Math.
  Phys. 31, 161 (1973), doi 10.1007/BF01645742
-/

@[expose] public section

open Set

namespace PhysicsMath.Relativity.BlackHoles

/-- The square `M_ir² = (M² + √(M⁴ - J²))/2` of the **irreducible mass** of the hole with mass
length `M` and angular momentum `J = M a`. -/
noncomputable def kerrIrreducibleSq (M J : ℝ) : ℝ := (M ^ 2 + √(M ^ 4 - J ^ 2)) / 2

/-- The area `16 π M_ir²` of the horizon as a function of `M` and `J`. -/
noncomputable def kerrAreaOfSpin (M J : ℝ) : ℝ := 16 * Real.pi * kerrIrreducibleSq M J

variable {M J a : ℝ}

private theorem sqrt_spin (hM : 0 ≤ M) :
    √(M ^ 4 - (M * a) ^ 2) = M * √(M ^ 2 - a ^ 2) := by
  rw [show M ^ 4 - (M * a) ^ 2 = M ^ 2 * (M ^ 2 - a ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]

/-- `M_ir² = M r_+/2`. -/
theorem kerrIrreducibleSq_eq (hM : 0 ≤ M) :
    kerrIrreducibleSq M (M * a) = M * kerrRPlus M a / 2 := by
  rw [kerrIrreducibleSq, sqrt_spin hM, kerrRPlus]
  ring

/-- `16 π M_ir²` is the area of the horizon computed from the metric. -/
theorem kerrAreaOfSpin_eq_horizonArea (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    kerrAreaOfSpin M (M * a) = kerrHorizonArea M a (kerrRPlus M a) := by
  rw [kerrHorizonArea_eq_mass (kerrDelta_kerrRPlus h), kerrAreaOfSpin,
    kerrIrreducibleSq_eq hM.le]
  ring

theorem sq_div_two_le_kerrIrreducibleSq (M J : ℝ) : M ^ 2 / 2 ≤ kerrIrreducibleSq M J := by
  unfold kerrIrreducibleSq
  linarith [Real.sqrt_nonneg (M ^ 4 - J ^ 2)]

theorem kerrIrreducibleSq_le_sq (M J : ℝ) : kerrIrreducibleSq M J ≤ M ^ 2 := by
  have h : √(M ^ 4 - J ^ 2) ≤ M ^ 2 :=
    Real.sqrt_le_iff.2 ⟨sq_nonneg M, by nlinarith [sq_nonneg J]⟩
  unfold kerrIrreducibleSq
  linarith

/-- **Christodoulou's formula** `M² = M_ir² + J²/(4 M_ir²)`. -/
theorem kerr_mass_sq_eq (hM : M ≠ 0) (h : J ^ 2 ≤ M ^ 4) :
    M ^ 2 = kerrIrreducibleSq M J + J ^ 2 / (4 * kerrIrreducibleSq M J) := by
  have hx : 0 < kerrIrreducibleSq M J :=
    lt_of_lt_of_le (by positivity) (sq_div_two_le_kerrIrreducibleSq M J)
  have hs := Real.sq_sqrt (sub_nonneg.2 h)
  field_simp
  unfold kerrIrreducibleSq
  linear_combination -hs

/-- **At most `1 - 1/√2 = 29.3 %` of the mass can be extracted**: a change from `(M₁, J₁)` to
`(M₂, J₂)` that does not decrease the irreducible mass lowers the mass at most by this fraction. -/
theorem kerr_extracted_energy_le {M₁ J₁ M₂ J₂ : ℝ} (h₂ : 0 ≤ M₂)
    (h : kerrIrreducibleSq M₁ J₁ ≤ kerrIrreducibleSq M₂ J₂) :
    M₁ - M₂ ≤ (1 - 1 / √2) * M₁ := by
  have h' : M₁ ^ 2 / 2 ≤ M₂ ^ 2 :=
    (sq_div_two_le_kerrIrreducibleSq M₁ J₁).trans (h.trans (kerrIrreducibleSq_le_sq M₂ J₂))
  have h2 : (0 : ℝ) < √2 := by positivity
  have h3 : M₁ / √2 ≤ M₂ := by
    refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq ?_ h₂)
    rwa [div_pow, Real.sq_sqrt (by norm_num)]
  have e : (1 - 1 / √2) * M₁ = M₁ - M₁ / √2 := by ring
  rw [e]
  linarith

/-- The bound is reached: an extremal hole `J = M²` has the irreducible mass of a hole without
rotation of mass `M/√2`. -/
theorem kerrIrreducibleSq_extremal (M : ℝ) :
    kerrIrreducibleSq (M / √2) 0 = kerrIrreducibleSq M (M ^ 2) := by
  have h : (M / √2) ^ 2 = M ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  have h4 : (M / √2) ^ 4 - 0 ^ 2 = (M ^ 2 / 2) ^ 2 := by
    rw [← h]
    ring
  have e : M ^ 4 - (M ^ 2) ^ 2 = 0 := by ring
  rw [kerrIrreducibleSq, kerrIrreducibleSq, h4, e, Real.sqrt_zero,
    Real.sqrt_sq (by positivity), h]
  ring

/-! ### Changes of the hole -/

variable {m j : ℝ → ℝ} {m' j' t : ℝ}

/-- The change of the irreducible mass:
`d(M_ir²) = (2 M M_ir²/√(M⁴ - J²)) (dM - Ω_H dJ)` with `Ω_H = J/(4 M M_ir²)`. -/
theorem hasDerivAt_kerrIrreducibleSq (hm : HasDerivAt m m' t) (hj : HasDerivAt j j' t)
    (h : j t ^ 2 < m t ^ 4) :
    HasDerivAt (fun s => kerrIrreducibleSq (m s) (j s))
      (2 * m t * kerrIrreducibleSq (m t) (j t) / √(m t ^ 4 - j t ^ 2)
        * (m' - j t / (4 * m t * kerrIrreducibleSq (m t) (j t)) * j')) t := by
  have hD : 0 < m t ^ 4 - j t ^ 2 := sub_pos.2 h
  have hM : m t ≠ 0 := fun h0 => by
    rw [h0] at h
    nlinarith [sq_nonneg (j t)]
  have hx : 0 < kerrIrreducibleSq (m t) (j t) :=
    lt_of_lt_of_le (by positivity) (sq_div_two_le_kerrIrreducibleSq _ _)
  refine (((hm.fun_pow 2).fun_add (((hm.fun_pow 4).fun_sub (hj.fun_pow 2)).sqrt
    hD.ne')).div_const 2).congr_deriv ?_
  have hs := (Real.sqrt_pos.2 hD).ne'
  have e : √(m t ^ 4 - j t ^ 2) = 2 * kerrIrreducibleSq (m t) (j t) - m t ^ 2 := by
    rw [kerrIrreducibleSq]
    ring
  generalize kerrIrreducibleSq (m t) (j t) = x at hx e ⊢
  rw [e] at hs ⊢
  push_cast
  field_simp
  ring

/-- `Ω_H = J/(4 M M_ir²)` is the angular velocity `a/(r_+² + a²)` of the horizon. -/
theorem kerrOmegaH_eq_spin (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    kerrOmegaH a (kerrRPlus M a) = M * a / (4 * M * kerrIrreducibleSq M (M * a)) := by
  rw [kerrOmegaH_eq_of_delta_eq_zero (kerrDelta_kerrRPlus h), kerrIrreducibleSq_eq hM.le]
  have := (kerrRPlus_pos (a := a) hM).ne'
  field_simp
  ring

/-- **The area does not decrease** along a family of holes with `dM ≥ Ω_H dJ`. -/
theorem monotoneOn_kerrIrreducibleSq {m' j' : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hmc : ContinuousOn m (Icc t₁ t₂)) (hjc : ContinuousOn j (Icc t₁ t₂))
    (hm : ∀ s ∈ Ioo t₁ t₂, HasDerivAt m (m' s) s) (hj : ∀ s ∈ Ioo t₁ t₂, HasDerivAt j (j' s) s)
    (hM : ∀ s ∈ Ioo t₁ t₂, 0 < m s) (h : ∀ s ∈ Ioo t₁ t₂, j s ^ 2 < m s ^ 4)
    (hflux : ∀ s ∈ Ioo t₁ t₂, j s / (4 * m s * kerrIrreducibleSq (m s) (j s)) * j' s ≤ m' s) :
    MonotoneOn (fun s => kerrIrreducibleSq (m s) (j s)) (Icc t₁ t₂) := by
  have hd := fun s (hs : s ∈ Ioo t₁ t₂) =>
    hasDerivAt_kerrIrreducibleSq (hm s hs) (hj s hs) (h s hs)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) ?_
    (fun s hs => (hd s (by rwa [interior_Icc] at hs)).hasDerivWithinAt) fun s hs => ?_
  · unfold kerrIrreducibleSq
    exact ((hmc.pow 2).add ((hmc.pow 4).sub (hjc.pow 2)).sqrt).div_const 2
  · rw [interior_Icc] at hs
    have hx : 0 ≤ kerrIrreducibleSq (m s) (j s) :=
      le_trans (by positivity) (sq_div_two_le_kerrIrreducibleSq _ _)
    have hM' := (hM s hs).le
    exact mul_nonneg (by positivity) (sub_nonneg.2 (hflux s hs))

/-! ### The laws of mechanics -/

/-- `κ = √(M² - a²)/(2 M r_+)` is positive for `|a| < M`, and vanishes exactly for `|a| = M`. -/
theorem kerrSurfaceGravity_eq_zero_iff (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    kerrSurfaceGravity M a (kerrRPlus M a) = 0 ↔ |a| = M := by
  have hr := kerrRPlus_pos (a := a) hM
  rw [kerrSurfaceGravity_kerrRPlus h, div_eq_zero_iff, Real.sqrt_eq_zero (sub_nonneg.2 h),
    or_iff_left (by positivity), sub_eq_zero, eq_comm, sq_eq_sq_iff_abs_eq_abs, abs_of_pos hM]

/-- **Smarr's formula** `M = κ A/(4π) + 2 Ω_H J`. -/
theorem kerr_smarr (hM : 0 < M) (h : a ^ 2 ≤ M ^ 2) :
    M = kerrSurfaceGravity M a (kerrRPlus M a) * kerrHorizonArea M a (kerrRPlus M a)
          / (4 * Real.pi)
        + 2 * kerrOmegaH a (kerrRPlus M a) * (M * a) := by
  have hr := (kerrRPlus_pos (a := a) hM).ne'
  have hD := kerrDelta_kerrRPlus h
  rw [kerrHorizonArea_eq_mass hD, kerrOmegaH_eq_of_delta_eq_zero hD,
    kerrSurfaceGravity]
  unfold kerrDelta at hD
  have e : kerrRPlus M a ^ 2 + a ^ 2 = 2 * M * kerrRPlus M a := by linarith
  rw [e]
  field_simp
  linear_combination -8 * hD

/-- **The first law** `dM = κ dA/(8π) + Ω_H dJ` for differentiable changes of a hole with
`J² < M⁴`; here `a = J/M` and `A` is the area of the outer horizon computed from the metric. -/
theorem kerr_first_law (hm : HasDerivAt m m' t) (hj : HasDerivAt j j' t)
    (hM : 0 < m t) (h : j t ^ 2 < m t ^ 4) :
    ∃ A' : ℝ,
      HasDerivAt (fun s => kerrHorizonArea (m s) (j s / m s) (kerrRPlus (m s) (j s / m s))) A' t ∧
      m' = kerrSurfaceGravity (m t) (j t / m t) (kerrRPlus (m t) (j t / m t)) / (8 * Real.pi) * A'
        + kerrOmegaH (j t / m t) (kerrRPlus (m t) (j t / m t)) * j' := by
  have hsub : ∀ {M J : ℝ}, 0 < M → J ^ 2 < M ^ 4 → (J / M) ^ 2 < M ^ 2 := fun hM h => by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    exact h.trans_eq (by ring)
  have hev : ∀ᶠ s in nhds t, 0 < m s ∧ j s ^ 2 < m s ^ 4 :=
    (hm.continuousAt.eventually (lt_mem_nhds hM)).and
      ((hj.continuousAt.pow 2).eventually_lt (hm.continuousAt.pow 4) h)
  have hd := (hasDerivAt_kerrIrreducibleSq hm hj h).const_mul (16 * Real.pi)
  refine ⟨_, hd.congr_of_eventuallyEq (hev.mono fun s hs => ?_), ?_⟩
  · dsimp only
    rw [← kerrAreaOfSpin_eq_horizonArea hs.1 (hsub hs.1 hs.2).le, mul_div_cancel₀ _ hs.1.ne',
      kerrAreaOfSpin]
  have ha := hsub hM h
  have e : m t * (j t / m t) = j t := mul_div_cancel₀ _ hM.ne'
  have hr := kerrRPlus_pos (a := j t / m t) hM
  have hx : kerrIrreducibleSq (m t) (j t) = m t * kerrRPlus (m t) (j t / m t) / 2 := by
    rw [← kerrIrreducibleSq_eq hM.le, e]
  have hsq : √(m t ^ 4 - j t ^ 2) = m t * √(m t ^ 2 - (j t / m t) ^ 2) := by
    rw [← sqrt_spin hM.le, e]
  have hs := Real.sqrt_pos.2 (sub_pos.2 ha)
  rw [kerrSurfaceGravity_kerrRPlus ha.le, kerrOmegaH_eq_spin hM ha.le, e, hsq, hx]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- Without rotation the surface gravity is Schwarzschild's `1/(4 M) = 1/(2 r_s)`, and the Hawking
temperature is that of `Thermodynamics/Temperature.lean`. -/
theorem kerr_hawkingTemperature_zero (ħ c : ℝ) (hM : 0 < M) :
    hawkingTemperature ħ c (kerrSurfaceGravity M 0 (kerrRPlus M 0))
      = hawkingTemperature ħ c (surfaceGravity (2 * M) 0) := by
  have h : kerrRPlus M 0 = 2 * M := by
    have e : M ^ 2 - 0 ^ 2 = M ^ 2 := by ring
    rw [kerrRPlus, e, Real.sqrt_sq hM.le]
    ring
  congr 1
  rw [h, kerrSurfaceGravity, surfaceGravity]
  field_simp
  ring

end PhysicsMath.Relativity.BlackHoles
