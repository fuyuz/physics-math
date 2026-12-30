module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.StatisticalMechanics.RenormalizationGroup.Scaling

/-!
# The critical exponents of Landau's mean-field theory

Landau's free energy of a magnet near the critical point is the minimum
`f(τ, h) = min_m (τ m² + m⁴ - h m)` over the magnetization `m`. It is exactly homogeneous,
`f(b² τ, b³ h) = b⁴ f(τ, h)`, so that the scaling laws apply with `y_t = 2`, `y_h = 3`, `d = 4`:
`α = 0`, `β = 1/2`, `γ = 1`, `δ = 3`. The correlation length is not part of this theory; the
mean-field value `ν = 1/2` satisfies `d ν = 2 - α` for `d = 4` only.

The exponents of the two-dimensional Ising model (Onsager, Yang) are `α = 0` (a logarithm),
`β = 1/8`, `γ = 7/4`, `δ = 15`. They satisfy the same relations. The library proves the
divergence of the second derivative of the free energy at the critical point
(`IsingModel/Onsager/Regularity.lean`), but none of these numbers.

## Physical assumptions
Landau's form of the free energy is an input that describes the system; it is the approximation
that neglects the fluctuations.

## Main definitions
- `landauFreeEnergy τ h`

## Main results
- `isHomogeneous_landauFreeEnergy`
- `landau_alpha`, `landau_beta`, `landau_gamma`, `landau_delta`
- `landau_exponent_relations`, `onsager_exponent_relations`

## Not covered
The susceptibility below `T_c`, and that Landau's theory is a limit of a model (Curie–Weiss).

## References
- B. Widom, *Equation of state in the neighborhood of the critical point*, J. Chem. Phys. 43,
  3898 (1965)
-/

@[expose] public section

open Real Set Filter Asymptotics PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.RenormalizationGroup

/-- Landau's free energy: the minimum over `m` of `τ m² + m⁴ - h m`. -/
noncomputable def landauFreeEnergy (τ h : ℝ) : ℝ := ⨅ m : ℝ, τ * m ^ 2 + m ^ 4 - h * m

private theorem bddBelow_landau (τ h : ℝ) :
    BddBelow (range fun m : ℝ => τ * m ^ 2 + m ^ 4 - h * m) := by
  refine ⟨-(h ^ 2 / 4) - (|τ| + 1) ^ 2, forall_mem_range.2 fun m => ?_⟩
  have h1 := sq_nonneg (m ^ 2 - (|τ| + 1))
  have h2 := sq_nonneg (m - h / 2)
  have h3 := mul_le_mul_of_nonneg_right (neg_abs_le τ) (sq_nonneg m)
  have h4 := mul_nonneg (abs_nonneg τ) (sq_nonneg m)
  linarith [sq_nonneg m]

private theorem landau_le (τ h m : ℝ) : landauFreeEnergy τ h ≤ τ * m ^ 2 + m ^ 4 - h * m :=
  ciInf_le (bddBelow_landau τ h) m

/-- `f(b² τ, b³ h) = b⁴ f(τ, h)`. -/
theorem isHomogeneous_landauFreeEnergy : IsHomogeneousOfDegree landauFreeEnergy 2 3 4 := by
  intro b hb τ h
  simp only [rpow_ofNat]
  rw [landauFreeEnergy, landauFreeEnergy, Real.mul_iInf_of_nonneg (pow_nonneg hb.le 4),
    ← Equiv.iInf_comp (Equiv.mulLeft₀ b hb.ne')]
  refine iInf_congr fun m => ?_
  rw [Equiv.mulLeft₀_apply]
  ring

/-- A function that differs from a linear one by `O((y - x)²)` has that derivative. -/
private theorem hasDerivWithinAt_of_abs_le_sq {F : ℝ → ℝ} {U : Set ℝ} {x c C : ℝ}
    (h : ∀ y ∈ U, |F y - F x - (y - x) * c| ≤ C * (y - x) ^ 2) : HasDerivWithinAt F c U x := by
  refine hasDerivWithinAt_iff_isLittleO.2 (IsBigO.trans_isLittleO (g := fun y => (y - x) ^ 2)
    (.of_bound C ?_) ?_)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (sq_nonneg (y - x)), smul_eq_mul]
    exact h y hy
  · refine ((isLittleO_pow_sub_sub x one_lt_two).mono nhdsWithin_le_nhds).congr_left fun y => ?_
    rw [norm_eq_abs, sq_abs]

/-! ### Below the critical temperature -/

private theorem landau_neg_one_bounds {h : ℝ} (hh : 0 ≤ h) :
    |landauFreeEnergy (-1) h - (-(1 / 4) - h * √(1 / 2))| ≤ h ^ 2 / 2 := by
  set m₀ := √(1 / 2) with hm
  have h2 : m₀ ^ 2 = 1 / 2 := sq_sqrt (by norm_num)
  have h0 : 0 ≤ m₀ := sqrt_nonneg _
  have h4 : m₀ ^ 4 = 1 / 4 := by rw [show m₀ ^ 4 = (m₀ ^ 2) ^ 2 by ring, h2]; norm_num
  have hup : landauFreeEnergy (-1) h ≤ -(1 / 4) - h * m₀ := by
    refine (landau_le _ _ m₀).trans_eq ?_
    rw [h2, h4]
    ring
  have hlow : -(1 / 4) - h * m₀ - h ^ 2 / 2 ≤ landauFreeEnergy (-1) h := by
    refine le_ciInf fun m => ?_
    have e : -1 * m ^ 2 + m ^ 4 = (m ^ 2 - m₀ ^ 2) ^ 2 - 1 / 4 := by rw [h2]; ring
    rw [e]
    rcases le_or_gt 0 m with hm0 | hm0
    · have h1 : (m - m₀) ^ 2 * m₀ ^ 2 ≤ (m - m₀) ^ 2 * (m + m₀) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (by linarith) 2) (sq_nonneg _)
      have h3 : (m ^ 2 - m₀ ^ 2) ^ 2 = (m - m₀) ^ 2 * (m + m₀) ^ 2 := by ring
      rw [h2] at h1 h3 ⊢
      linarith [sq_nonneg (m - m₀ - h)]
    · have h1 := mul_nonpos_of_nonneg_of_nonpos hh hm0.le
      have h3 := mul_nonneg hh h0
      linarith [sq_nonneg (m ^ 2 - m₀ ^ 2), sq_nonneg h]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg h]

private theorem landau_neg_one_zero : landauFreeEnergy (-1) 0 = -(1 / 4) := by
  have h := landau_neg_one_bounds le_rfl
  rw [zero_mul, sub_zero, zero_pow two_ne_zero, zero_div, abs_le, neg_zero] at h
  linarith [h.1, h.2]

/-- **The spontaneous magnetization** at `τ = -1`: the derivative of the free energy from positive
fields is `-√(1/2)`, the minimizer with the sign of the free energy. -/
theorem hasDerivWithinAt_landau_neg_one :
    HasDerivWithinAt (landauFreeEnergy (-1)) (-√(1 / 2)) (Ici 0) 0 := by
  refine hasDerivWithinAt_of_abs_le_sq (C := 1 / 2) fun h hh => ?_
  refine le_of_eq_of_le (congrArg abs ?_) ((landau_neg_one_bounds hh).trans_eq (by ring))
  rw [landau_neg_one_zero]
  ring

/-- **`α = 0`**: below `T_c` the free energy is `τ^{2 - α}` with `2 - α = 2`. Above `T_c` it
vanishes at zero field. -/
theorem landau_alpha : HasCriticalExponent (fun t => landauFreeEnergy (t * -1) 0) 2 := by
  have h := freeEnergy_exponent (s := -1) isHomogeneous_landauFreeEnergy two_ne_zero
    (by rw [landau_neg_one_zero]; norm_num)
  norm_num at h ⊢
  exact h

/-- **`β = 1/2`** for the spontaneous magnetization `M`. -/
theorem landau_beta {M : ℝ → ℝ}
    (hM : ∀ t, 0 < t → HasDerivWithinAt (landauFreeEnergy (t * -1)) (M t) (Ici 0) 0) :
    HasCriticalExponent M (1 / 2) := by
  have h := magnetization_exponent (s := -1) isHomogeneous_landauFreeEnergy two_ne_zero
    hasDerivWithinAt_landau_neg_one (by simp) hM
  norm_num at h ⊢
  exact h

/-! ### Above the critical temperature -/

private theorem strictMono_landau_field : StrictMono fun u : ℝ => 2 * u + 4 * u ^ 3 :=
  fun a b hab => by
    have h := (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)) hab
    dsimp only at h ⊢
    linarith

/-- The equation `2m + 4m³ = h` has a solution for every field. -/
theorem surjective_landau_field : Function.Surjective fun u : ℝ => 2 * u + 4 * u ^ 3 := by
  have hcont : Continuous fun u : ℝ => 2 * u + 4 * u ^ 3 := by fun_prop
  refine hcont.surjective (tendsto_atTop_mono' _ ?_ tendsto_id)
    (tendsto_atBot_mono' _ ?_ tendsto_id)
  · filter_upwards [eventually_ge_atTop 0] with u hu
    have := pow_nonneg hu 3
    dsimp only [id]
    linarith
  · filter_upwards [eventually_le_atBot 0] with u hu
    have := Odd.pow_nonpos (n := 3) (by decide) hu
    dsimp only [id]
    linarith

/-- The magnetization at `τ = 1` in the field `h`, the solution of `2m + 4m³ = h`. -/
noncomputable def landauMagnetization (h : ℝ) : ℝ := Function.surjInv surjective_landau_field h

theorem landauMagnetization_spec (h : ℝ) :
    2 * landauMagnetization h + 4 * landauMagnetization h ^ 3 = h :=
  Function.surjInv_eq surjective_landau_field h

private theorem abs_landauMagnetization_sub_le (h h' : ℝ) :
    |landauMagnetization h' - landauMagnetization h| ≤ |h' - h| / 2 := by
  wlog hle : h ≤ h'
  · rw [abs_sub_comm, abs_sub_comm h']
    exact this h' h (le_of_not_ge hle)
  set a := landauMagnetization h with ha
  set b := landauMagnetization h' with hb
  have h1 := landauMagnetization_spec h
  have h2 := landauMagnetization_spec h'
  rw [← ha] at h1
  rw [← hb] at h2
  have hab : a ≤ b := strictMono_landau_field.le_iff_le.1 (by rw [h1, h2]; exact hle)
  have h3 := (Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).monotone hab
  rw [abs_of_nonneg (sub_nonneg.2 hab), abs_of_nonneg (sub_nonneg.2 hle)]
  linarith

private theorem landau_one_eq (h : ℝ) :
    landauFreeEnergy 1 h = 1 * landauMagnetization h ^ 2 + landauMagnetization h ^ 4
      - h * landauMagnetization h := by
  refine le_antisymm (landau_le _ _ _) (le_ciInf fun u => ?_)
  set m := landauMagnetization h with hm
  have h1 := landauMagnetization_spec h
  rw [← hm] at h1
  rw [← h1]
  have h2 : 0 ≤ (u - m) ^ 2 * (1 + 2 * m ^ 2 + (u + m) ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- At `τ = 1` the derivative of the free energy with respect to the field is minus the
magnetization. -/
theorem hasDerivAt_landau_one (h : ℝ) :
    HasDerivAt (landauFreeEnergy 1) (-landauMagnetization h) h := by
  rw [← hasDerivWithinAt_univ]
  refine hasDerivWithinAt_of_abs_le_sq (C := 1 / 2) fun k _ => ?_
  have hup : landauFreeEnergy 1 k ≤ landauFreeEnergy 1 h - (k - h) * landauMagnetization h := by
    refine (landau_le 1 k (landauMagnetization h)).trans_eq ?_
    rw [landau_one_eq h]
    ring
  have hlow : landauFreeEnergy 1 h - (k - h) * landauMagnetization k ≤ landauFreeEnergy 1 k := by
    have := landau_le 1 h (landauMagnetization k)
    rw [landau_one_eq k]
    linarith
  have hlip := mul_le_mul_of_nonneg_left (abs_landauMagnetization_sub_le h k) (abs_nonneg (k - h))
  rw [← abs_mul, ← mul_div_assoc, ← sq, sq_abs] at hlip
  have := le_abs_self ((k - h) * (landauMagnetization k - landauMagnetization h))
  have := sq_nonneg (k - h)
  rw [abs_le]
  constructor <;> linarith

/-- The susceptibility at zero field, `dm/dh = 1/2`. -/
theorem hasDerivAt_landauMagnetization_zero : HasDerivAt landauMagnetization (1 / 2) 0 := by
  have h0 : landauMagnetization 0 = 0 := by
    have h := landauMagnetization_spec 0
    exact strictMono_landau_field.injective (by simpa using h)
  rw [← hasDerivWithinAt_univ]
  refine hasDerivWithinAt_of_abs_le_sq (C := 1 / 2) fun h _ => ?_
  have h1 := abs_landauMagnetization_sub_le 0 h
  rw [h0, sub_zero, sub_zero] at h1
  have h2 := landauMagnetization_spec h
  set m := landauMagnetization h
  have e : m - 0 - (h - 0) * (1 / 2) = -(2 * m ^ 3) := by linarith
  rw [h0, e, abs_neg, abs_mul, abs_two, abs_pow, sub_zero]
  have h3 : |m| ^ 3 ≤ (|h| / 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
  have h4 : 0 ≤ |m| := abs_nonneg m
  rcases le_or_gt |h| 2 with hb | hb
  · have h5 : |h| ^ 3 ≤ 2 * h ^ 2 := by
      rw [pow_succ, sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right hb (sq_nonneg h)
    linarith
  · have h6 : 4 * |m| ^ 3 ≤ |h| := by
      have hsame : |2 * m + 4 * m ^ 3| = |2 * m| + |4 * m ^ 3| := by
        rcases le_total 0 m with hm | hm
        · have := pow_nonneg hm 3
          exact (abs_add_eq_add_abs_iff _ _).2 (Or.inl ⟨by linarith, by linarith⟩)
        · have := Odd.pow_nonpos (n := 3) (by decide) hm
          exact (abs_add_eq_add_abs_iff _ _).2 (Or.inr ⟨by linarith, by linarith⟩)
      rw [h2, abs_mul 4, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hsame
      linarith [abs_nonneg (2 * m)]
    have h7 : 2 * |h| ≤ h ^ 2 := by
      rw [← sq_abs h, sq]
      exact mul_le_mul_of_nonneg_right hb.le (abs_nonneg h)
    linarith

/-- **`γ = 1`** above the critical temperature, for the derivative `M` of the free energy with
respect to the field and its derivative `X` at zero field. -/
theorem landau_gamma {M : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    (hM : ∀ t, 0 < t → ∀ h ∈ Ici (0 : ℝ),
      HasDerivWithinAt (landauFreeEnergy (t * 1)) (M t h) (Ici 0) h)
    (hX : ∀ t, 0 < t → HasDerivWithinAt (M t) (X t) (Ici 0) 0) : HasCriticalExponent X (-1) := by
  have h := susceptibility_exponent (s := 1) isHomogeneous_landauFreeEnergy two_ne_zero
    (m := fun h => -landauMagnetization h)
    (fun h _ => (hasDerivAt_landau_one h).hasDerivWithinAt)
    hasDerivAt_landauMagnetization_zero.neg.hasDerivWithinAt (by norm_num) hM hX
  norm_num at h ⊢
  exact h

/-! ### The critical isotherm -/

/-- **`δ = 3`**: at `T_c` the magnetization `M` behaves like `h^{1/3}`. -/
theorem landau_delta {M : ℝ → ℝ}
    (hM : ∀ h, 0 < h → HasDerivAt (landauFreeEnergy 0) (M h) h) :
    HasCriticalExponent M (1 / 3) := by
  have hf := isHomogeneous_landauFreeEnergy
  have hneg : landauFreeEnergy 0 1 < 0 :=
    (landau_le 0 1 (1 / 2)).trans_lt (by norm_num)
  have h1 : HasDerivAt (landauFreeEnergy 0) (4 / 3 * landauFreeEnergy 0 1) 1 := by
    have h := (hasDerivAt_rpow_const (x := (1 : ℝ)) (p := 4 / 3) (Or.inl one_ne_zero)).mul_const
      (landauFreeEnergy 0 1)
    rw [one_rpow, mul_one] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds zero_lt_one] with y hy
    simpa using hf.apply_zero_mul three_ne_zero hy 1
  have h := isotherm_exponent hf three_ne_zero h1 (by linarith) hM
  norm_num at h ⊢
  exact h

/-- **The exponents of mean-field theory** `α = 0`, `β = 1/2`, `γ = 1`, `δ = 3`, `ν = 1/2`
satisfy `α + 2β + γ = 2`, `γ = β (δ - 1)` and, for `d = 4`, `d ν = 2 - α`. -/
theorem landau_exponent_relations :
    (0 : ℝ) + 2 * (1 / 2) + 1 = 2 ∧ (1 : ℝ) = 1 / 2 * (3 - 1) ∧ (4 : ℝ) * (1 / 2) = 2 - 0 := by
  norm_num

/-- **The exponents of the two-dimensional Ising model** `α = 0`, `β = 1/8`, `γ = 7/4`, `δ = 15`,
`ν = 1` satisfy the same relations, with `d = 2`. These numbers are not derived here. -/
theorem onsager_exponent_relations :
    (0 : ℝ) + 2 * (1 / 8) + 7 / 4 = 2 ∧ (7 / 4 : ℝ) = 1 / 8 * (15 - 1)
      ∧ (2 : ℝ) * 1 = 2 - 0 := by
  norm_num

end PhysicsMath.StatisticalMechanics.RenormalizationGroup
