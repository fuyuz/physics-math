module

public import PhysicsMath.Relativity.Cosmology.Perturbations.BianchiMetric

/-!
# A cosmological constant removes the anisotropy: Wald's theorem for Bianchi's type I

In an expanding universe of Bianchi's type I with `Λ > 0` and matter of energy density `ε ≥ 0`,
the mean Hubble rate stays at least `√(Λ/3)`, and the differences of the Hubble rates of the
three directions fall at least as fast as `exp (-3 √(Λ/3) x⁰)`.

## Physical assumptions
- Einstein's equation for a comoving perfect fluid, through `BianchiEquations`.

## Inputs
`Λ > 0`, `κ ≥ 0`, `ε ≥ 0`, expansion at the first time, and scale factors that exist for all
later times. No condition on the pressure is needed here.

## Main results
- `BianchiEquations.sq_hubbleMean`: `3 H² = Λ + κ ε + ∑ (H_i - H_j)²/6`
- `sqrt_le_bianchiHubbleMean`
- `abs_bianchiHubble_sub_le`, `tendsto_bianchiHubble_sub`

## Not covered
The other types of Bianchi, for which Wald's theorem needs the energy conditions.

## References
- R. M. Wald, *Asymptotic behavior of homogeneous cosmological models in the presence of a
  positive cosmological constant*, Phys. Rev. D 28, 2118 (1983)
-/

@[expose] public section

open scoped Topology
open Filter Set

namespace PhysicsMath.Relativity.Cosmology

variable {a : Fin 3 → ScaleFactor} {Λ κ t t₀ : ℝ} {ε p : ℝ → ℝ}

/-- The mean Hubble rate `H = (H₁ + H₂ + H₃)/3`. -/
noncomputable def bianchiHubbleMean (a : Fin 3 → ScaleFactor) (t : ℝ) : ℝ :=
  (∑ i, bianchiHubble a i t) / 3

/-- **The generalised Friedmann equation**: `3 H² = Λ + κ ε + ∑_{i<j} (H_i - H_j)²/6`. -/
theorem BianchiEquations.sq_hubbleMean (h : BianchiEquations a Λ κ ε p t) :
    3 * bianchiHubbleMean a t ^ 2 = Λ + κ * ε t
      + ((bianchiHubble a 0 t - bianchiHubble a 1 t) ^ 2
        + (bianchiHubble a 0 t - bianchiHubble a 2 t) ^ 2
        + (bianchiHubble a 1 t - bianchiHubble a 2 t) ^ 2) / 6 := by
  rw [bianchiHubbleMean, Fin.sum_univ_three]
  linear_combination h.first

private theorem hasDerivAt_bianchiVolume (ht : t ∈ bianchiTimes a) :
    HasDerivAt (bianchiVolume a) (3 * bianchiHubbleMean a t * bianchiVolume a t) t := by
  have n : ∀ i : Fin 3, (a i).toFun t ≠ 0 := fun i => (a i).ne_zero (mem_iInter.1 ht i)
  have e : bianchiVolume a = fun s => (a 0).toFun s * (a 1).toFun s * (a 2).toFun s :=
    funext fun s => Fin.prod_univ_three fun i => (a i).toFun s
  have d := fun i => (a i).hasDerivAt (mem_iInter.1 ht i)
  rw [e]
  refine (((d 0).mul (d 1)).mul (d 2)).congr_deriv ?_
  have ea : ∀ i, deriv (a i).toFun t = bianchiHubble a i t * (a i).toFun t := fun i =>
    (div_mul_cancel₀ _ (n i)).symm
  simp only [Pi.mul_apply, ea, bianchiHubbleMean, Fin.sum_univ_three]
  ring

private theorem continuousOn_bianchiHubbleMean :
    ContinuousOn (bianchiHubbleMean a) (bianchiTimes a) := by
  have h : ∀ i, ContinuousOn (bianchiHubble a i) (bianchiTimes a) := fun i t ht =>
    (hasDerivAt_hubbleRate (a i) (mem_iInter.1 ht i)).continuousAt.continuousWithinAt
  exact (continuousOn_finsetSum _ fun i _ => h i).div_const 3

/-- **The universe goes on expanding**: `H ≥ √(Λ/3)` at all later times. -/
theorem sqrt_le_bianchiHubbleMean (hΛ : 0 < Λ) (hκ : 0 ≤ κ) (hI : Ici t₀ ⊆ bianchiTimes a)
    (h : ∀ t, t₀ ≤ t → BianchiEquations a Λ κ ε p t) (hε : ∀ t, t₀ ≤ t → 0 ≤ ε t)
    (h0 : 0 < bianchiHubbleMean a t₀) (ht : t₀ ≤ t) : √(Λ / 3) ≤ bianchiHubbleMean a t := by
  have hsq : ∀ s, t₀ ≤ s → Λ / 3 ≤ bianchiHubbleMean a s ^ 2 := fun s hs => by
    have e := (h s hs).sq_hubbleMean
    nlinarith [mul_nonneg hκ (hε s hs),
      sq_nonneg (bianchiHubble a 0 s - bianchiHubble a 1 s),
      sq_nonneg (bianchiHubble a 0 s - bianchiHubble a 2 s),
      sq_nonneg (bianchiHubble a 1 s - bianchiHubble a 2 s)]
  have hpos : 0 < bianchiHubbleMean a t := by
    by_contra hn
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht
      (continuousOn_bianchiHubbleMean.mono (Icc_subset_Ici_self.trans hI))
      ⟨not_lt.1 hn, h0.le⟩
    have := hsq s hs.1
    rw [hs0] at this
    linarith
  exact (Real.sqrt_le_left hpos.le).2 (hsq t ht)

/-- **Wald's theorem for Bianchi's type I**: the differences of the Hubble rates fall at least as
fast as `exp (-3 √(Λ/3) x⁰)`. -/
theorem abs_bianchiHubble_sub_le (hΛ : 0 < Λ) (hκ : 0 ≤ κ) (hI : Ici t₀ ⊆ bianchiTimes a)
    (h : ∀ t, t₀ ≤ t → BianchiEquations a Λ κ ε p t) (hε : ∀ t, t₀ ≤ t → 0 ≤ ε t)
    (h0 : 0 < bianchiHubbleMean a t₀) (ht : t₀ ≤ t) (i j : Fin 3) :
    |bianchiHubble a i t - bianchiHubble a j t|
      ≤ |bianchiHubble a i t₀ - bianchiHubble a j t₀|
        * Real.exp (-(3 * √(Λ / 3)) * (t - t₀)) := by
  set c := 3 * √(Λ / 3) with hc
  have hV : ∀ s, t₀ ≤ s → 0 < bianchiVolume a s := fun s hs =>
    Finset.prod_pos fun i _ => (a i).pos s (mem_iInter.1 (hI hs) i)
  -- the volume grows at least like `exp (c x⁰)`
  have hgrow : bianchiVolume a t₀ * Real.exp (c * (t - t₀)) ≤ bianchiVolume a t := by
    have hd : ∀ s, t₀ ≤ s → HasDerivAt (fun s => bianchiVolume a s * Real.exp (-c * s))
        ((3 * bianchiHubbleMean a s - c) * (bianchiVolume a s * Real.exp (-c * s))) s := by
      intro s hs
      refine ((hasDerivAt_bianchiVolume (hI hs)).mul
        ((hasDerivAt_id s).const_mul (-c)).exp).congr_deriv ?_
      simp only [id_eq]
      ring
    have hm : MonotoneOn (fun s => bianchiVolume a s * Real.exp (-c * s)) (Ici t₀) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀)
        (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
      have hs' : t₀ ≤ s := interior_subset (s := Ici t₀) hs
      have := sqrt_le_bianchiHubbleMean hΛ hκ hI h hε h0 hs'
      exact mul_nonneg (by linarith) (mul_nonneg (hV s hs').le (Real.exp_pos _).le)
    have := mul_le_mul_of_nonneg_right (hm self_mem_Ici ht ht) (Real.exp_pos (c * t)).le
    simp only [mul_assoc, ← Real.exp_add] at this
    rw [show -c * t₀ + c * t = c * (t - t₀) by ring, show -c * t + c * t = 0 by ring,
      Real.exp_zero, mul_one] at this
    exact this
  -- `V (H_i - H_j)` is constant
  have hconst : bianchiVolume a t * (bianchiHubble a i t - bianchiHubble a j t)
      = bianchiVolume a t₀ * (bianchiHubble a i t₀ - bianchiHubble a j t₀) := by
    have hd : ∀ s, t₀ ≤ s → HasDerivAt
        (fun s => bianchiVolume a s * (bianchiHubble a i s - bianchiHubble a j s)) 0 s :=
      fun s hs => (h s hs).hasDerivAt_volume_mul_sub (hI hs) i j
    exact constant_of_has_deriv_right_zero
      (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hd s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have habs := congrArg abs hconst
  rw [abs_mul, abs_mul, abs_of_pos (hV t ht), abs_of_pos (hV t₀ le_rfl)] at habs
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  refine le_of_mul_le_mul_left ?_ (hV t₀ le_rfl)
  calc bianchiVolume a t₀ * (|bianchiHubble a i t - bianchiHubble a j t|
          * Real.exp (c * (t - t₀)))
      = (bianchiVolume a t₀ * Real.exp (c * (t - t₀)))
        * |bianchiHubble a i t - bianchiHubble a j t| := by ring
    _ ≤ bianchiVolume a t * |bianchiHubble a i t - bianchiHubble a j t| :=
        mul_le_mul_of_nonneg_right hgrow (abs_nonneg _)
    _ = _ := habs

/-- **The anisotropy tends to zero.** -/
theorem tendsto_bianchiHubble_sub (hΛ : 0 < Λ) (hκ : 0 ≤ κ) (hI : Ici t₀ ⊆ bianchiTimes a)
    (h : ∀ t, t₀ ≤ t → BianchiEquations a Λ κ ε p t) (hε : ∀ t, t₀ ≤ t → 0 ≤ ε t)
    (h0 : 0 < bianchiHubbleMean a t₀) (i j : Fin 3) :
    Tendsto (fun t => bianchiHubble a i t - bianchiHubble a j t) atTop (𝓝 0) := by
  have hc : -(3 * √(Λ / 3)) < 0 := by
    have : 0 < √(Λ / 3) := Real.sqrt_pos.2 (by positivity)
    linarith
  have he : Tendsto (fun t => Real.exp (-(3 * √(Λ / 3)) * (t - t₀))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_atTop_add_const_right _ (-t₀) tendsto_id).const_mul_atTop_of_neg hc)
  have h' := he.const_mul |bianchiHubble a i t₀ - bianchiHubble a j t₀|
  rw [mul_zero] at h'
  refine squeeze_zero_norm' ?_ h'
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact abs_bianchiHubble_sub_le hΛ hκ hI h hε h0 ht i j

end PhysicsMath.Relativity.Cosmology
