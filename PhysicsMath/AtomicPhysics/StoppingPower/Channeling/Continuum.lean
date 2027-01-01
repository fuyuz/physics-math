module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.ODE.ExistUnique
public import PhysicsMath.AtomicPhysics.StoppingPower.Channeling.AveragedMotion

/-!
# The continuum approximation for a row of atoms

A fast ion that moves along a row of atoms feels the atoms one after the other. With the
longitudinal position `z = s t` the transverse position obeys `M x'' = F(x, s t)`, where `F` is the
force of all atoms of the row. As `s → ∞`, **with the transverse initial position and velocity,
and so the transverse energy, fixed**, the solutions tend to those of the motion in the averaged
potential on every fixed time interval, with an error of the order `1/s`. So an ion whose
transverse energy is below `U(ρ_c)` stays farther than `ρ_c` from the true row of atoms during
`[0, τ]`, if it is fast enough: channeling, for the true potential of the row.

## Physical input
Newton's second law for the transverse motion; Lindhard's interaction with each atom. The
longitudinal motion `z = s t` is an input: the longitudinal force of the atoms is neglected. No
postulate is added.

## Main definitions
- `IsRowMotion κ d A M s I x u`: the transverse motion in the potential of the atoms

## Main results
- `continuum_approximation`: the motion exists, stays farther than `ρ_c` from the row, and is
  within `C/s` of the averaged motion
- `eventually_lt_norm`, `eventually_lt_norm_of_lindhardAngle`

## Not covered
Vibrations of the atoms, scattering by the electrons, dechanneling (nothing is said for times
that grow with the speed), the change of the longitudinal speed, neighbouring rows.

## References
- J. Lindhard, *Influence of crystal lattice on motion of energetic charged particles*, Mat. Fys.
  Medd. Dan. Vid. Selsk. **34**, no. 14 (1965)
- D. S. Gemmell, *Channeling and related effects in the motion of charged particles through
  crystals*, Rev. Mod. Phys. **46**, 129 (1974)
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology NNReal

namespace PhysicsMath.AtomicPhysics.StoppingPower

variable {κ d A M s ρc V ψ τ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The transverse position `x` and velocity `u` of an ion of mass `M` with longitudinal position
`s t` in the potential of the atoms of the row, during the times `I`. -/
structure IsRowMotion (κ d A M s : ℝ) (I : Set ℝ) (x u : ℝ → E) : Prop where
  /-- The ion is off the row. -/
  ne_zero : ∀ t ∈ I, x t ≠ 0
  /-- `u` is the velocity. -/
  hasDerivAt_position : ∀ t ∈ I, HasDerivAt x (u t) t
  /-- Newton's second law, with the force of all atoms. -/
  hasDerivAt_velocity : ∀ t ∈ I, HasDerivAt u (M⁻¹ • rowForce κ d A (x t) (s * t)) t

/-- A margin: an energy below `U(ρ_c)` is below `U(ρ₁)` for some `ρ₁ > ρ_c`. -/
private theorem exists_margin {H : ℝ} (hρc : 0 < ρc) (hE : H < lindhardPotential κ d A ρc) :
    ∃ ρ₁, ρc < ρ₁ ∧ H < lindhardPotential κ d A ρ₁ := by
  have hc : ContinuousAt (lindhardPotential κ d A) ρc := by
    have h1 : 0 < 1 + A ^ 2 / ρc ^ 2 := by positivity
    exact continuousAt_const.mul ((continuousAt_const.add (continuousAt_const.div
      (continuousAt_id.pow 2) (pow_pos hρc 2).ne')).log h1.ne')
  exact (Filter.Eventually.and (self_mem_nhdsWithin (a := ρc) (s := Ioi ρc))
    ((hc.eventually (lt_mem_nhds hE)).filter_mono nhdsWithin_le_nhds)).exists

/-- The average of the truncated acceleration is the averaged force divided by the mass, away from
the row. -/
private theorem periodAverage_smul_clampedRowForce (hκ : 0 ≤ κ) (hρc : 0 < ρc) (hd : 0 < d)
    (M : ℝ) {y : E} (hy : ρc ≤ ‖y‖) :
    periodAverage (fun x z => M⁻¹ • clampedRowForce κ d A ρc x z) d y
      = M⁻¹ • meanForce κ d A y := by
  have e : periodAverage (fun x z => M⁻¹ • clampedRowForce κ d A ρc x z) d y
      = M⁻¹ • periodAverage (clampedRowForce κ d A ρc) d y := by
    simp only [periodAverage]
    rw [intervalIntegral.integral_smul, smul_comm]
  rw [e, periodAverage_clampedRowForce hκ hρc hd, ← clampedMeanForce_of_le hy, clampedMeanForce]

omit [CompleteSpace E] in
/-- A motion in the true potential agrees with the motion with the truncated force as long as it
stays farther than `ρ_c` from the row. -/
private theorem IsRowMotion.eq_of_clamped {x u x' u' : ℝ → E} {K : ℝ≥0} {τ t : ℝ}
    (h' : IsRowMotion κ d A M s (Icc 0 τ) x' u')
    (hK : ∀ z, LipschitzWith K fun y : E => M⁻¹ • clampedRowForce κ d A ρc y z)
    (hx : ∀ r, HasDerivAt x (u r) r)
    (hu : ∀ r, HasDerivAt u (M⁻¹ • clampedRowForce κ d A ρc (x r) (s * r)) r)
    (h0 : x' 0 = x 0) (h0' : u' 0 = u 0) (ht : t ∈ Icc 0 τ) (hfar : ∀ r ∈ Icc 0 t, ρc ≤ ‖x' r‖) :
    x' t = x t ∧ u' t = u t := by
  have hsub : Icc 0 t ⊆ Icc 0 τ := Icc_subset_Icc le_rfl ht.2
  have huniq := ODE_solution_unique
    (v := fun r (p : E × E) => (p.2, M⁻¹ • clampedRowForce κ d A ρc p.1 (s * r)))
    (K := max 1 (K * 1)) (f := fun r => (x' r, u' r)) (g := fun r => (x r, u r)) (a := 0) (b := t)
    (fun r => LipschitzWith.prod_snd.prodMk ((hK (s * r)).comp LipschitzWith.prod_fst))
    (fun r hr => ((h'.hasDerivAt_position r (hsub hr)).prodMk
      (h'.hasDerivAt_velocity r (hsub hr))).continuousAt.continuousWithinAt)
    (fun r hr => by
      have hr' := Ico_subset_Icc_self hr
      have h1 := h'.hasDerivAt_velocity r (hsub hr')
      rw [← clampedRowForce_of_le (hfar r hr')] at h1
      exact ((h'.hasDerivAt_position r (hsub hr')).prodMk h1).hasDerivWithinAt)
    (fun r _ => ((hx r).prodMk (hu r)).continuousAt.continuousWithinAt)
    (fun r _ => ((hx r).prodMk (hu r)).hasDerivWithinAt)
    (Prod.ext h0 h0')
  exact Prod.ext_iff.1 (huniq ⟨ht.1, le_rfl⟩)

/-- **The continuum approximation**. Let the transverse energy of the data `x₀`, `u₀` be below
`U(ρ_c)`. Then there are `C` and `s₀` such that for every longitudinal speed `s ≥ s₀`: the motion
of the ion in the potential of the atoms exists on `[0, τ]`, it stays farther than `ρ_c` from the
row, and it differs from the motion in the averaged potential by at most `C/s`. -/
theorem continuum_approximation (hκ : 0 < κ) (hd : 0 < d) (hA : 0 < A) (hM : 0 < M)
    (hρc : 0 < ρc) {x₀ u₀ : E}
    (hE : M / 2 * ‖u₀‖ ^ 2 + lindhardPotential κ d A ‖x₀‖ < lindhardPotential κ d A ρc)
    (hτ : 0 ≤ τ) :
    ∃ C s₀ : ℝ, 0 < s₀ ∧ ∀ s, s₀ ≤ s → ∀ y q : ℝ → E,
      IsChannelMotion κ d A M (Icc 0 τ) y q → y 0 = x₀ → q 0 = u₀ →
      (∃ x u : ℝ → E, x 0 = x₀ ∧ u 0 = u₀ ∧ IsRowMotion κ d A M s (Icc 0 τ) x u) ∧
      ∀ x u : ℝ → E, x 0 = x₀ → u 0 = u₀ → IsRowMotion κ d A M s (Icc 0 τ) x u →
        ∀ t ∈ Icc 0 τ, ρc < ‖x t‖ ∧ ‖x t - y t‖ + ‖u t - q t‖ ≤ C / s := by
  obtain ⟨ρ₁, hρ1, hE1⟩ := exists_margin hρc hE
  -- the force with distances below `ρc` counted as `ρc`
  obtain ⟨B₀, hB₀⟩ := norm_clampedRowForce_le (E := E) (A := A) hκ.le hρc hd
  obtain ⟨K₀, hK₀⟩ := lipschitzWith_clampedRowForce (E := E) (A := A) hκ.le hρc hd
  obtain ⟨f, hf⟩ : ∃ f : E → ℝ → E, f = fun x z => M⁻¹ • clampedRowForce κ d A ρc x z :=
    ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B, B = ‖M⁻¹‖ * B₀ := ⟨_, rfl⟩
  obtain ⟨K, hKd⟩ : ∃ K, K = ‖M⁻¹‖₊ * K₀ := ⟨_, rfl⟩
  have hfc : Continuous fun p : E × ℝ => f p.1 p.2 := by
    rw [hf]
    exact (continuous_clampedRowForce hκ.le hρc hd).const_smul M⁻¹
  have hfper : ∀ x, Function.Periodic (f x) d := fun x z => by
    simp only [hf, periodic_clampedRowForce x z]
  have hfB : ∀ x z, ‖f x z‖ ≤ B := fun x z => by
    rw [hf, hBd, norm_smul]
    exact mul_le_mul_of_nonneg_left (hB₀ x z) (norm_nonneg _)
  have hfK : ∀ z, LipschitzWith K fun x => f x z := fun z => by
    rw [hf, hKd]
    exact (lipschitzWith_smul M⁻¹).comp (hK₀ z)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hfB x₀ 0)
  obtain ⟨w, hw⟩ : ∃ w, w = ‖u₀‖ + B * τ := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := hw ▸ add_nonneg (norm_nonneg _) (mul_nonneg hB0 hτ)
  obtain ⟨C, hC⟩ : ∃ C, C = (2 * B * d + 2 * K * w * τ * d) * Real.exp ((1 + K) * τ) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    positivity
  have hgap : 0 < ρ₁ - ρc := sub_pos.2 hρ1
  refine ⟨C, C / (ρ₁ - ρc) + 1, add_pos_of_nonneg_of_pos (div_nonneg hC0 hgap.le) one_pos,
    fun s hs y q hy hy0 hq0 => ?_⟩
  have hs0 : 0 < s :=
    (add_pos_of_nonneg_of_pos (div_nonneg hC0 hgap.le) one_pos).trans_le hs
  have hCs : C / s ≤ ρ₁ - ρc := by
    rw [div_le_iff₀ hs0, mul_comm, ← div_le_iff₀ hgap]
    linarith
  -- the averaged motion stays beyond `ρ₁`
  have hyfar : ∀ t ∈ Icc 0 τ, ρ₁ < ‖y t‖ := fun t ht => by
    refine hy.lt_norm hκ hd hA.ne' hM (hρc.trans hρ1) ?_ ht
    rwa [transverseEnergy, hy0, hq0]
  have hq : ∀ t ∈ Icc 0 τ, HasDerivAt q (periodAverage f d (y t)) t := by
    intro t ht
    rw [hf, periodAverage_smul_clampedRowForce hκ.le hρc hd M (hρ1.trans (hyfar t ht)).le]
    exact hy.hasDerivAt_velocity t ht
  -- the motion with the truncated force
  obtain ⟨x, u, hx0, hu0, hx, hu⟩ := exists_second_order_solution (g := fun t z => f z (s * t))
    (K := K) (hfc.comp (continuous_snd.prodMk (continuous_const.mul continuous_fst)))
    (fun t => hfK (s * t)) x₀ u₀
  have huw : ∀ t ∈ Icc 0 τ, ‖u t‖ ≤ w := by
    intro t ht
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := u) (C := B)
      (fun r _ => (hu r).hasDerivWithinAt) (fun r _ => hfB _ _) t ht
    rw [sub_zero, hu0] at h
    have := norm_le_norm_add_norm_sub' (u t) u₀
    have := mul_le_mul_of_nonneg_left ht.2 hB0
    linarith
  have herr : ∀ t ∈ Icc 0 τ, ‖x t - y t‖ + ‖u t - q t‖ ≤ C / s := by
    intro t ht
    refine (norm_sub_averaged_le hd hs0 hfc hfper hfB hfK (fun r _ => hx r) (fun r _ => hu r)
      hy.hasDerivAt_position hq (hx0.trans hy0.symm) (hu0.trans hq0.symm) huw ht).trans_eq ?_
    rw [hC]
    ring
  have hxfar : ∀ t ∈ Icc 0 τ, ρc < ‖x t‖ := by
    intro t ht
    have h1 : ‖x t - y t‖ ≤ ρ₁ - ρc :=
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (herr t ht)).trans hCs
    have h2 := norm_sub_norm_le (y t) (x t)
    rw [norm_sub_rev] at h2
    have := hyfar t ht
    linarith
  have hu' : ∀ r, HasDerivAt u (M⁻¹ • clampedRowForce κ d A ρc (x r) (s * r)) r := fun r => by
    have h := hu r
    rwa [hf] at h
  refine ⟨⟨x, u, hx0, hu0, fun t ht => norm_pos_iff.1 (hρc.trans (hxfar t ht)), fun t _ => hx t,
    fun t ht => ?_⟩, fun x' u' hx0' hu0' h' => ?_⟩
  · rw [← clampedRowForce_of_le (hxfar t ht).le]
    exact hu' t
  -- every motion in the true potential coincides with it
  have hstart : ρc < ‖x' 0‖ := by
    rw [hx0', ← hx0]
    exact hxfar 0 ⟨le_rfl, hτ⟩
  have key : ∀ t ∈ Icc 0 τ, (∀ r ∈ Icc 0 t, ρc ≤ ‖x' r‖) → x' t = x t ∧ u' t = u t :=
    fun t ht hfar => h'.eq_of_clamped (K := K) (fun z => by
      have h := hfK z
      rwa [hf] at h) hx hu' (hx0'.trans hx0.symm) (hu0'.trans hu0.symm) ht hfar
  have hfar' : ∀ t ∈ Icc 0 τ, ρc < ‖x' t‖ :=
    forall_lt_of_forall_le_imp
      (fun r hr => (h'.hasDerivAt_position r hr).continuousAt.norm.continuousWithinAt) hstart
      fun t ht hfar => by
        rw [(key t ht hfar).1]
        exact hxfar t ht
  intro t ht
  obtain ⟨e1, e2⟩ := key t ht fun r hr => (hfar' r ⟨hr.1, hr.2.trans ht.2⟩).le
  rw [e1, e2]
  exact ⟨hxfar t ht, herr t ht⟩

/-- **Channeling in the true potential of the row**: with the transverse energy below `U(ρ_c)`, an
ion that is fast enough stays farther than `ρ_c` from the atoms of the row during `[0, τ]`. -/
theorem eventually_lt_norm (hκ : 0 < κ) (hd : 0 < d) (hA : 0 < A) (hM : 0 < M) (hρc : 0 < ρc)
    {x₀ u₀ : E} (hx₀ : x₀ ≠ 0)
    (hE : M / 2 * ‖u₀‖ ^ 2 + lindhardPotential κ d A ‖x₀‖ < lindhardPotential κ d A ρc)
    (hτ : 0 ≤ τ) :
    ∀ᶠ s in atTop,
      (∃ x u : ℝ → E, x 0 = x₀ ∧ u 0 = u₀ ∧ IsRowMotion κ d A M s (Icc 0 τ) x u) ∧
      ∀ x u : ℝ → E, x 0 = x₀ → u 0 = u₀ → IsRowMotion κ d A M s (Icc 0 τ) x u →
        ∀ t ∈ Icc 0 τ, ρc < ‖x t‖ := by
  obtain ⟨C, s₀, -, h⟩ := continuum_approximation hκ hd hA hM hρc hE hτ
  obtain ⟨y, q, hy0, hq0, hy⟩ := exists_isChannelMotion hκ hd hA hM hx₀ u₀
  filter_upwards [eventually_ge_atTop s₀] with s hs
  obtain ⟨h1, h2⟩ := h s hs y q (hy.mono Icc_subset_Ici_self) hy0 hq0
  exact ⟨h1, fun x u hx hu hm t ht => (h2 x u hx hu hm t ht).1⟩

/-- The same with Lindhard's critical angle. The condition depends on `V` and `ψ` only through the
transverse speed `V sin ψ`, because `ψ₁²` is proportional to `1/V²`: for all faster ions with the
same transverse speed it is the same condition. -/
theorem eventually_lt_norm_of_lindhardAngle (hκ : 0 < κ) (hd : 0 < d) (hA : 0 < A) (hM : 0 < M)
    (hρc : 0 < ρc) {x₀ u₀ : E} (hx₀ : x₀ ≠ 0) (hV : V ≠ 0) (hu : ‖u₀‖ = V * sin ψ)
    (hψ : sin ψ ^ 2 < lindhardAngle κ d (M * V ^ 2 / 2) ^ 2
      * (log (1 + A ^ 2 / ρc ^ 2) / 2 - log (1 + A ^ 2 / ‖x₀‖ ^ 2) / 2))
    (hτ : 0 ≤ τ) :
    ∀ᶠ s in atTop,
      (∃ x u : ℝ → E, x 0 = x₀ ∧ u 0 = u₀ ∧ IsRowMotion κ d A M s (Icc 0 τ) x u) ∧
      ∀ x u : ℝ → E, x 0 = x₀ → u 0 = u₀ → IsRowMotion κ d A M s (Icc 0 τ) x u →
        ∀ t ∈ Icc 0 τ, ρc < ‖x t‖ :=
  eventually_lt_norm hκ hd hA hM hρc hx₀ (energy_lt_of_lindhardAngle hκ hd hM hV hu hψ) hτ

end PhysicsMath.AtomicPhysics.StoppingPower
