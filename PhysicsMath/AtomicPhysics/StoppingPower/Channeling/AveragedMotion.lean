module

public import PhysicsMath.AtomicPhysics.StoppingPower.Channeling.RowPotential
public import PhysicsMath.Mathematics.FirstExit

/-!
# Motion in the averaged potential of a row: channeling

An ion of mass `M` moves across a row of atoms in Lindhard's averaged potential
`U(ρ) = (κ/d) log(1 + A²/ρ²)`: `M x'' = -∇U(‖x‖)`, where `x` is the transverse position, a vector
of a plane (or a number, if the motion stays in a plane that contains the row and on one side of
it).
The transverse energy `M‖x'‖²/2 + U(‖x‖)` is conserved, and so an ion with little transverse energy
cannot come close to the row. With the speed `v`, the small angle `ψ` to the row (transverse speed
`v sin ψ`), the energy `E = Mv²/2` and **Lindhard's angle** `ψ₁ = √(2κ/(Ed))`, an ion that starts
at the distance `ρ₀` stays farther than `ρ_c` if

`sin² ψ < ψ₁² (½ log(1 + A²/ρ_c²) - ½ log(1 + A²/ρ₀²))`.

An ion that runs straight towards the row with more transverse energy does come closer.

## Physical input
Newton's second law for the transverse motion in the potential averaged along the row (the
continuum approximation, justified in `Continuum.lean`). No postulate is added.

## Main definitions
- `meanForce κ d A x`: minus the gradient of the averaged potential
- `IsChannelMotion κ d A M I x v`: the transverse motion during the times `I`
- `transverseEnergy`, `lindhardAngle`

## Main results
- `hasFDerivAt_lindhardPotential_norm`
- `exists_isChannelMotion`: motions exist for all times
- `IsChannelMotion.transverseEnergy_eq`, `IsChannelMotion.lt_norm`
- `IsChannelMotion.lt_norm_of_lindhardAngle`: **Lindhard's critical angle**
- `IsChannelMotion.exists_le_of_energy`, `exists_isChannelMotion_le`: the converse

## Not covered
Vibrations of the atoms, scattering by the electrons, dechanneling, the neighbouring rows and the
planes of a crystal, quantum effects.

## References
- J. Lindhard, *Influence of crystal lattice on motion of energetic charged particles*, Mat. Fys.
  Medd. Dan. Vid. Selsk. **34**, no. 14 (1965)
- D. S. Gemmell, *Channeling and related effects in the motion of charged particles through
  crystals*, Rev. Mod. Phys. **46**, 129 (1974)
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology NNReal RealInnerProductSpace

namespace PhysicsMath.AtomicPhysics.StoppingPower

variable {κ d A M a ρ ρc V ψ τ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The force of the averaged potential, `(2κA²/(d ρ²(ρ² + A²))) x` with `ρ = ‖x‖`. -/
noncomputable def meanForce (κ d A : ℝ) (x : E) : E :=
  (2 * κ * A ^ 2 / (d * (‖x‖ ^ 2 * (‖x‖ ^ 2 + A ^ 2)))) • x

/-- The same force with distances from the row below `a` counted as `a`; it is the average of
`clampedRowForce` (`periodAverage_clampedRowForce`). -/
noncomputable def clampedMeanForce (κ d A a : ℝ) (x : E) : E :=
  (2 * κ * A ^ 2 / (d * (max ‖x‖ a ^ 2 * (max ‖x‖ a ^ 2 + A ^ 2)))) • x

theorem clampedMeanForce_of_le {x : E} (h : a ≤ ‖x‖) :
    clampedMeanForce κ d A a x = meanForce κ d A x := by
  rw [clampedMeanForce, meanForce, max_eq_left h]

/-- The derivative of the potential along a path. -/
private theorem hasDerivAt_lindhardPotential {x : ℝ → E} {v : E} {t : ℝ} (hx : HasDerivAt x v t)
    (h0 : x t ≠ 0) (κ d A : ℝ) :
    HasDerivAt (fun t => lindhardPotential κ d A ‖x t‖) (-⟪meanForce κ d A (x t), v⟫) t := by
  have hs : 0 < ‖x t‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
  have h1 : 0 < 1 + A ^ 2 / ‖x t‖ ^ 2 :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg _) hs.le)
  have h := (((hasDerivAt_const t (A ^ 2)).div hx.norm_sq hs.ne').const_add 1).log h1.ne'
  refine (h.const_mul (κ / d)).congr_deriv ?_
  have h2 : ‖x t‖ ^ 2 + A ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hs (sq_nonneg A)).ne'
  have := hs.ne'
  have := (norm_pos_iff.2 h0).ne'
  simp only [Pi.div_apply, meanForce, real_inner_smul_left]
  field_simp
  ring

/-- **The force is minus the gradient of the averaged potential**. -/
theorem hasFDerivAt_lindhardPotential_norm {x : E} (hx : x ≠ 0) (κ d A : ℝ) :
    HasFDerivAt (fun y : E => lindhardPotential κ d A ‖y‖)
      (-(innerSL ℝ (meanForce κ d A x))) x := by
  have hs : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  have h1 : 0 < 1 + A ^ 2 / ‖x‖ ^ 2 :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg _) hs.le)
  have hf : HasDerivAt (fun s : ℝ => κ / d * log (1 + A ^ 2 / s))
      (-(2 * κ * A ^ 2 / (d * (‖x‖ ^ 2 * (‖x‖ ^ 2 + A ^ 2)))) / 2) (‖x‖ ^ 2) := by
    have h := (((hasDerivAt_const (‖x‖ ^ 2) (A ^ 2)).div (hasDerivAt_id' _) hs.ne').const_add
      1).log h1.ne'
    refine (h.const_mul (κ / d)).congr_deriv ?_
    have h2 : ‖x‖ ^ 2 + A ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg hs (sq_nonneg A)).ne'
    have := (norm_pos_iff.2 hx).ne'
    simp only [Pi.div_apply]
    field_simp
    ring
  refine (hf.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv ?_
  rw [meanForce, map_smulₛₗ, RCLike.conj_to_real, ← neg_smul,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  rw [Nat.cast_ofNat]
  ring

/-- The transverse position `x` and velocity `v` of an ion of mass `M` in the averaged potential,
during the times `I`. -/
structure IsChannelMotion (κ d A M : ℝ) (I : Set ℝ) (x v : ℝ → E) : Prop where
  /-- The ion is off the row. -/
  ne_zero : ∀ t ∈ I, x t ≠ 0
  /-- `v` is the velocity. -/
  hasDerivAt_position : ∀ t ∈ I, HasDerivAt x (v t) t
  /-- Newton's second law `M v' = -∇U`. -/
  hasDerivAt_velocity : ∀ t ∈ I, HasDerivAt v (M⁻¹ • meanForce κ d A (x t)) t

/-- The energy of the transverse motion. -/
noncomputable def transverseEnergy (κ d A M : ℝ) (x v : ℝ → E) (t : ℝ) : ℝ :=
  M / 2 * ‖v t‖ ^ 2 + lindhardPotential κ d A ‖x t‖

/-- The averaged potential falls with the distance. -/
theorem strictAntiOn_lindhardPotential (hκ : 0 < κ) (hd : 0 < d) (hA : A ≠ 0) :
    StrictAntiOn (lindhardPotential κ d A) (Ioi 0) := by
  intro r (hr : 0 < r) s _ hrs
  refine mul_lt_mul_of_pos_left (log_lt_log ?_ ?_) (div_pos hκ hd)
  · exact add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact add_lt_add_right (div_lt_div_of_pos_left (pow_two_pos_of_ne_zero hA) (pow_pos hr 2)
      (pow_lt_pow_left₀ hrs hr.le two_ne_zero)) 1

namespace IsChannelMotion

variable {x v : ℝ → E}

theorem mono {I J : Set ℝ} (h : IsChannelMotion κ d A M I x v) (hJ : J ⊆ I) :
    IsChannelMotion κ d A M J x v :=
  ⟨fun t ht => h.ne_zero t (hJ ht), fun t ht => h.hasDerivAt_position t (hJ ht),
    fun t ht => h.hasDerivAt_velocity t (hJ ht)⟩

/-- **The transverse energy is conserved**. -/
theorem transverseEnergy_eq (h : IsChannelMotion κ d A M (Icc 0 τ) x v) (hM : M ≠ 0) {t : ℝ}
    (ht : t ∈ Icc 0 τ) :
    transverseEnergy κ d A M x v t = transverseEnergy κ d A M x v 0 := by
  have hD : ∀ s ∈ Icc 0 τ, HasDerivAt (transverseEnergy κ d A M x v) 0 s := by
    intro s hs
    have h1 := (h.hasDerivAt_velocity s hs).norm_sq.const_mul (M / 2)
    have h2 := hasDerivAt_lindhardPotential (h.hasDerivAt_position s hs) (h.ne_zero s hs) κ d A
    refine (h1.add h2).congr_deriv ?_
    rw [real_inner_smul_right, real_inner_comm]
    field_simp
    ring
  exact constant_of_has_deriv_right_zero
    (fun s hs => (hD s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hD s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht

/-- **An ion with little transverse energy stays away from the row**: if the energy is below
`U(ρ_c)`, the distance stays above `ρ_c`. -/
theorem lt_norm (h : IsChannelMotion κ d A M (Icc 0 τ) x v) (hκ : 0 < κ) (hd : 0 < d)
    (hA : A ≠ 0) (hM : 0 < M) (hρc : 0 < ρc)
    (hE : transverseEnergy κ d A M x v 0 < lindhardPotential κ d A ρc) {t : ℝ}
    (ht : t ∈ Icc 0 τ) : ρc < ‖x t‖ := by
  have h1 : lindhardPotential κ d A ‖x t‖ < lindhardPotential κ d A ρc := by
    refine lt_of_le_of_lt ?_ hE
    rw [← h.transverseEnergy_eq hM.ne' ht, transverseEnergy]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (sq_nonneg _))
  exact ((strictAntiOn_lindhardPotential hκ hd hA).lt_iff_gt
    (norm_pos_iff.2 (h.ne_zero t ht)) hρc).1 h1

end IsChannelMotion

/-- Lindhard's critical angle `ψ₁ = √(2κ/(E d))` of an ion of energy `E`. -/
noncomputable def lindhardAngle (κ d E : ℝ) : ℝ := √(2 * κ / (E * d))

/-- The condition on the angle says that the transverse energy is below `U(ρ_c)`: here `u` is the
transverse speed `V sin ψ` and `ρ₀` the distance from the row at the start. -/
theorem energy_lt_of_lindhardAngle {ρ₀ u : ℝ} (hκ : 0 < κ) (hd : 0 < d) (hM : 0 < M)
    (hV : V ≠ 0) (hu : u = V * sin ψ)
    (hψ : sin ψ ^ 2 < lindhardAngle κ d (M * V ^ 2 / 2) ^ 2
      * (log (1 + A ^ 2 / ρc ^ 2) / 2 - log (1 + A ^ 2 / ρ₀ ^ 2) / 2)) :
    M / 2 * u ^ 2 + lindhardPotential κ d A ρ₀ < lindhardPotential κ d A ρc := by
  have hE : 0 < M * V ^ 2 / 2 := by
    have := pow_two_pos_of_ne_zero hV
    positivity
  rw [lindhardAngle, sq_sqrt (by positivity)] at hψ
  have h1 := mul_lt_mul_of_pos_left hψ hE
  have e : M * V ^ 2 / 2 * (2 * κ / (M * V ^ 2 / 2 * d)
        * (log (1 + A ^ 2 / ρc ^ 2) / 2 - log (1 + A ^ 2 / ρ₀ ^ 2) / 2))
      = lindhardPotential κ d A ρc - lindhardPotential κ d A ρ₀ := by
    rw [lindhardPotential, lindhardPotential]
    have := hM.ne'
    have := hV
    have := hd.ne'
    field_simp
  rw [e] at h1
  have e2 : M / 2 * u ^ 2 = M * V ^ 2 / 2 * sin ψ ^ 2 := by
    rw [hu]
    ring
  rw [e2]
  linarith

/-- **Lindhard's critical angle**: an ion of speed `V` that enters at the distance `‖x 0‖` under
the angle `ψ` to the row stays farther than `ρ_c` from it, if
`sin² ψ < ψ₁² (½ log(1 + A²/ρ_c²) - ½ log(1 + A²/‖x 0‖²))`. -/
theorem IsChannelMotion.lt_norm_of_lindhardAngle {x v : ℝ → E}
    (h : IsChannelMotion κ d A M (Icc 0 τ) x v) (hκ : 0 < κ) (hd : 0 < d) (hA : A ≠ 0)
    (hM : 0 < M) (hρc : 0 < ρc) (hV : V ≠ 0) (hv : ‖v 0‖ = V * sin ψ)
    (hψ : sin ψ ^ 2 < lindhardAngle κ d (M * V ^ 2 / 2) ^ 2
      * (log (1 + A ^ 2 / ρc ^ 2) / 2 - log (1 + A ^ 2 / ‖x 0‖ ^ 2) / 2))
    {t : ℝ} (ht : t ∈ Icc 0 τ) : ρc < ‖x t‖ :=
  h.lt_norm hκ hd hA hM hρc (energy_lt_of_lindhardAngle hκ hd hM hV hv hψ) ht

private theorem lipschitzWith_clampedMeanForce (hκ : 0 ≤ κ) (hd : 0 < d) (ha : 0 < a) (A : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (clampedMeanForce (E := E) κ d A a) := by
  set φ : ℝ → ℝ := fun r => 2 * κ * A ^ 2 / (d * (r ^ 2 * (r ^ 2 + A ^ 2))) with hφ
  have hden : ∀ r : ℝ, 0 < r → 0 < d * (r ^ 2 * (r ^ 2 + A ^ 2)) := fun r hr =>
    mul_pos hd (mul_pos (pow_pos hr 2) (add_pos_of_pos_of_nonneg (pow_pos hr 2) (sq_nonneg A)))
  have hN : 0 ≤ 2 * κ * A ^ 2 := mul_nonneg (mul_nonneg zero_le_two hκ) (sq_nonneg A)
  have hφ0 : ∀ r, 0 < r → 0 ≤ φ r := fun r hr => div_nonneg hN (hden r hr).le
  have hanti : ∀ r s : ℝ, 0 < r → r ≤ s → φ s ≤ φ r := fun r s hr hrs => by
    have h2 := pow_le_pow_left₀ hr.le hrs 2
    exact div_le_div_of_nonneg_left hN (hden r hr) (mul_le_mul_of_nonneg_left
      (mul_le_mul h2 (add_le_add h2 le_rfl) (by positivity) (sq_nonneg _)) hd.le)
  refine ⟨(5 * φ a).toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [coe_toNNReal _ (mul_nonneg (by norm_num) (hφ0 a ha)), dist_eq_norm, dist_eq_norm]
  wlog hxy : max ‖x‖ a ≤ max ‖y‖ a generalizing x y
  · rw [norm_sub_rev, norm_sub_rev x]
    exact this y x (le_of_not_ge hxy)
  set r := max ‖x‖ a with hr
  set s := max ‖y‖ a with hs
  have hr0 : 0 < r := ha.trans_le (le_max_right _ _)
  have hs0 : 0 < s := hr0.trans_le hxy
  -- `φ` falls at most like the fourth power
  have hdiff : φ r - φ s ≤ φ r * (4 * (s - r) / r) := by
    set q := r / s with hq
    have hq0 : 0 ≤ q := div_nonneg hr0.le hs0.le
    have hq1 : q ≤ 1 := (div_le_one hs0).2 hxy
    have h1 : φ r * q ^ 4 ≤ φ s := by
      have e : φ r * q ^ 4 = 2 * κ * A ^ 2 / (d * (s ^ 2 * (s ^ 2 * (r ^ 2 + A ^ 2) / r ^ 2))) := by
        simp only [hφ, hq]
        have := hr0.ne'
        have := hs0.ne'
        have := hd.ne'
        have : r ^ 2 + A ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (pow_pos hr0 2) (sq_nonneg A)).ne'
        field_simp
      rw [e]
      refine div_le_div_of_nonneg_left hN (hden s hs0) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hd.le)
      rw [le_div_iff₀ (pow_pos hr0 2)]
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le hxy 2) (sq_nonneg A)
      linarith
    have h2 : 1 - q ^ 4 ≤ 4 * (1 - q) := by
      have h3 : 0 ≤ (1 - q) ^ 2 * (q ^ 2 + 2 * q + 3) := by positivity
      have e : (1 - q) ^ 2 * (q ^ 2 + 2 * q + 3) = 4 * (1 - q) - (1 - q ^ 4) := by ring
      linarith
    have h4 : 1 - q ≤ (s - r) / r := by
      have e : (s - r) / r - (1 - q) = (s - r) ^ 2 / (r * s) := by
        rw [hq]
        have := hr0.ne'
        have := hs0.ne'
        field_simp
      have := div_nonneg (sq_nonneg (s - r)) (mul_pos hr0 hs0).le
      linarith
    have h5 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h4 zero_le_four))
      (hφ0 r hr0)
    rw [mul_div_assoc']  at h5
    linarith
  have hxr : ‖x‖ ≤ r := le_max_left _ _
  have hsr : s - r ≤ ‖x - y‖ := by
    have h := abs_max_sub_max_le_abs ‖y‖ ‖x‖ a
    rw [← hs, ← hr] at h
    rw [norm_sub_rev]
    exact (le_abs_self _).trans (h.trans (abs_norm_sub_norm_le y x))
  have e : clampedMeanForce κ d A a x - clampedMeanForce κ d A a y
      = φ s • (x - y) + (φ r - φ s) • x := by
    rw [clampedMeanForce, clampedMeanForce, ← hr, ← hs]
    simp only [hφ]
    module
  have h0 : 0 ≤ φ r - φ s := sub_nonneg.2 (hanti r s hr0 hxy)
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_of_nonneg (hφ0 s hs0), norm_of_nonneg h0]
  have h1 : φ s ≤ φ a := hanti a s ha (le_max_right _ _)
  have h2 : (φ r - φ s) * ‖x‖ ≤ 4 * φ a * ‖x - y‖ := by
    have h3 : (φ r - φ s) * ‖x‖ ≤ φ r * (4 * (s - r) / r) * r :=
      mul_le_mul hdiff hxr (norm_nonneg _) (h0.trans hdiff)
    have e2 : φ r * (4 * (s - r) / r) * r = 4 * φ r * (s - r) := by
      have := hr0.ne'
      field_simp
    rw [e2] at h3
    exact h3.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hanti a r ha (le_max_right _ _)) zero_le_four) hsr
      (sub_nonneg.2 hxy) (mul_nonneg zero_le_four (hφ0 a ha)))
  refine (add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2).trans_eq ?_
  ring

/-- **The motion exists** for all later times and all initial data off the row. -/
theorem exists_isChannelMotion [CompleteSpace E] (hκ : 0 < κ) (hd : 0 < d) (hA : A ≠ 0)
    (hM : 0 < M) {x₀ : E} (hx₀ : x₀ ≠ 0) (u₀ : E) :
    ∃ x v : ℝ → E, x 0 = x₀ ∧ v 0 = u₀ ∧ IsChannelMotion κ d A M (Ici 0) x v := by
  have hn : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  set H := M / 2 * ‖u₀‖ ^ 2 + lindhardPotential κ d A ‖x₀‖ with hH
  -- a distance that the ion cannot reach
  set a := min (‖x₀‖ / 2) (|A| * exp (-(H * d / (2 * κ) + 1))) with had
  have ha : 0 < a := lt_min (half_pos hn) (mul_pos (abs_pos.2 hA) (exp_pos _))
  have hHa : H < lindhardPotential κ d A a := by
    have h1 : H * d / (2 * κ) + 1 ≤ log (|A| / a) := by
      have h2 : exp (H * d / (2 * κ) + 1) ≤ |A| / a := by
        rw [le_div_iff₀ ha]
        refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (exp_pos _).le).trans_eq ?_
        rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      have h3 := log_le_log (exp_pos _) h2
      rwa [log_exp] at h3
    have h4 : 2 * log (|A| / a) ≤ log (1 + A ^ 2 / a ^ 2) := by
      have e : 2 * log (|A| / a) = log (A ^ 2 / a ^ 2) := by
        rw [← sq_abs A, ← div_pow, log_pow, Nat.cast_ofNat]
      rw [e]
      exact log_le_log (div_pos (pow_two_pos_of_ne_zero hA) (pow_pos ha 2))
        (le_add_of_nonneg_left zero_le_one)
    have h5 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left h1 zero_le_two).trans h4) (div_pos hκ hd).le
    have e : κ / d * (2 * (H * d / (2 * κ) + 1)) = H + 2 * κ / d := by
      have := hκ.ne'
      have := hd.ne'
      field_simp
    rw [e] at h5
    have := div_pos (mul_pos two_pos hκ) hd
    exact lt_of_lt_of_le (by linarith) h5
  obtain ⟨K, hK⟩ := lipschitzWith_clampedMeanForce (E := E) hκ.le hd ha A
  obtain ⟨x, v, hx0, hv0, hx, hv⟩ := exists_second_order_solution
    (g := fun _ y => M⁻¹ • clampedMeanForce κ d A a y) (K := ‖M⁻¹‖₊ * K)
    ((hK.continuous.comp continuous_snd).const_smul M⁻¹)
    (fun _ => (lipschitzWith_smul M⁻¹).comp hK) x₀ u₀
  have hfar : ∀ τ, ∀ t ∈ Icc 0 τ, a < ‖x t‖ := by
    intro τ
    refine forall_lt_of_forall_le_imp
      (fun s _ => (hx s).continuousAt.norm.continuousWithinAt)
      (by rw [hx0]; exact (min_le_left _ _).trans_lt (half_lt_self hn)) fun t ht hs => ?_
    have hm : IsChannelMotion κ d A M (Icc 0 t) x v :=
      ⟨fun s h => norm_pos_iff.1 (ha.trans_le (hs s h)), fun s _ => hx s, fun s h => by
        have h1 := hv s
        rwa [clampedMeanForce_of_le (hs s h)] at h1⟩
    refine hm.lt_norm hκ hd hA hM ha ?_ ⟨ht.1, le_rfl⟩
    rw [transverseEnergy, hx0, hv0]
    exact hHa
  have hfar' : ∀ t, 0 ≤ t → a < ‖x t‖ := fun t ht => hfar t t ⟨ht, le_rfl⟩
  refine ⟨x, v, hx0, hv0, fun t ht => norm_pos_iff.1 (ha.trans (hfar' t ht)), fun t _ => hx t,
    fun t ht => ?_⟩
  have h1 := hv t
  rwa [clampedMeanForce_of_le (hfar' t ht).le] at h1

/-- **The converse**: an ion that runs straight towards the row, `y 0 = ρ₀` and `y' 0 = -u`, with
a transverse energy above `U(ρ_c)`, comes as close as `ρ_c` after at most the time
`(ρ₀ - ρ_c)/w`, where `M w²/2` is the excess of the energy over `U(ρ_c)`. -/
theorem IsChannelMotion.exists_le_of_energy {y w : ℝ → ℝ} {ρ₀ u : ℝ} (hκ : 0 < κ) (hd : 0 < d)
    (hA : A ≠ 0) (hM : 0 < M) (hρc : 0 < ρc) (hρ : ρc ≤ ρ₀) (hu : 0 < u) (hy0 : y 0 = ρ₀)
    (hw0 : w 0 = -u)
    (hE : lindhardPotential κ d A ρc < M / 2 * u ^ 2 + lindhardPotential κ d A ρ₀)
    (h : IsChannelMotion κ d A M (Icc 0 ((ρ₀ - ρc) / √(2 * (M / 2 * u ^ 2
      + lindhardPotential κ d A ρ₀ - lindhardPotential κ d A ρc) / M))) y w) :
    ∃ t ∈ Icc 0 ((ρ₀ - ρc) / √(2 * (M / 2 * u ^ 2
      + lindhardPotential κ d A ρ₀ - lindhardPotential κ d A ρc) / M)), y t ≤ ρc := by
  set H := M / 2 * u ^ 2 + lindhardPotential κ d A ρ₀ with hH
  set c := √(2 * (H - lindhardPotential κ d A ρc) / M) with hc
  have hc0 : 0 < c := sqrt_pos.2 (div_pos (mul_pos two_pos (sub_pos.2 hE)) hM)
  set τ := (ρ₀ - ρc) / c with hτd
  have hτ : 0 ≤ τ := div_nonneg (sub_nonneg.2 hρ) hc0.le
  by_contra hcon
  have hfar : ∀ t ∈ Icc 0 τ, ρc < y t := fun t ht => not_le.1 fun h' => hcon ⟨t, ht, h'⟩
  have hyd := h.hasDerivAt_position
  have hwc : ContinuousOn w (Icc 0 τ) := fun s hs =>
    (h.hasDerivAt_velocity s hs).continuousAt.continuousWithinAt
  -- the speed stays above `c`
  have hsq : ∀ t ∈ Icc 0 τ, c ^ 2 ≤ w t ^ 2 := by
    intro t ht
    have hU : lindhardPotential κ d A ‖y t‖ ≤ lindhardPotential κ d A ρc := by
      have hyt : ρc < ‖y t‖ := (hfar t ht).trans_le (le_abs_self _)
      exact ((strictAntiOn_lindhardPotential hκ hd hA) hρc (hρc.trans hyt) hyt).le
    have he := h.transverseEnergy_eq hM.ne' ht
    have hρ0 : 0 < ρ₀ := hρc.trans_le hρ
    rw [transverseEnergy, transverseEnergy, hy0, hw0, norm_neg, norm_of_nonneg hu.le,
      norm_of_nonneg hρ0.le, ← hH, Real.norm_eq_abs, sq_abs] at he
    rw [hc, sq_sqrt (div_pos (mul_pos two_pos (sub_pos.2 hE)) hM).le, div_le_iff₀ hM]
    linarith
  have hneg : ∀ t ∈ Icc 0 τ, w t ≤ -c := by
    intro t ht
    have habs : c ≤ |w t| := by
      have := sqrt_le_sqrt (hsq t ht)
      rwa [sqrt_sq hc0.le, sqrt_sq_eq_abs] at this
    rcases le_abs.1 habs with h1 | h1
    · -- the velocity cannot change its sign
      have h0 : (0 : ℝ) ∈ Icc (w 0) (w t) :=
        ⟨by rw [hw0]; exact neg_nonpos.2 hu.le, hc0.le.trans h1⟩
      obtain ⟨s, hs, hws⟩ := intermediate_value_Icc ht.1
        (hwc.mono (Icc_subset_Icc le_rfl ht.2)) h0
      have := hsq s ⟨hs.1, hs.2.trans ht.2⟩
      rw [hws, zero_pow two_ne_zero] at this
      exact absurd this (not_le.2 (pow_pos hc0 2))
    · linarith
  have hend := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc 0 τ)
    (f := y) (C := -c) (fun s hs => (hyd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hyd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [(hyd s (interior_subset hs)).deriv]
      exact hneg s (interior_subset hs))
    0 ⟨le_rfl, hτ⟩ τ ⟨hτ, le_rfl⟩ hτ
  have e : -c * (τ - 0) = ρc - ρ₀ := by
    rw [hτd]
    have := hc0.ne'
    field_simp
    ring
  rw [e, hy0] at hend
  have := hfar τ ⟨hτ, le_rfl⟩
  linarith

/-- The motion of the converse exists: an ion that runs straight towards the row with enough
transverse energy does come as close as `ρ_c`. -/
theorem exists_isChannelMotion_le (hκ : 0 < κ) (hd : 0 < d) (hA : A ≠ 0) (hM : 0 < M)
    (hρc : 0 < ρc) {ρ₀ u : ℝ} (hρ : ρc ≤ ρ₀) (hu : 0 < u)
    (hE : lindhardPotential κ d A ρc < M / 2 * u ^ 2 + lindhardPotential κ d A ρ₀) :
    ∃ y w : ℝ → ℝ, y 0 = ρ₀ ∧ w 0 = -u ∧ IsChannelMotion κ d A M (Ici 0) y w ∧
      ∃ t, 0 ≤ t ∧ y t ≤ ρc := by
  obtain ⟨y, w, hy, hw, h⟩ := exists_isChannelMotion hκ hd hA hM (hρc.trans_le hρ).ne' (-u)
  obtain ⟨t, ht, hyt⟩ := IsChannelMotion.exists_le_of_energy hκ hd hA hM hρc hρ hu hy hw hE
    (h.mono Icc_subset_Ici_self)
  exact ⟨y, w, hy, hw, h, t, ht.1, hyt⟩

end PhysicsMath.AtomicPhysics.StoppingPower
