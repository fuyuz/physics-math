module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.ScalarLinearODE

/-!
# Pumping: why a laser needs three or four levels

Light of a given intensity drives a transition in both directions at the same rate `W`. So the
upper of two levels never holds half of the atoms: in the steady state `N₂/N = W/(2W + Γ) < 1/2`.
In a three-level laser (ruby) the pump leads from the ground state to a band that empties at once
into the upper laser level, and the laser ends in the ground state: there is inversion exactly for
`W_p > Γ`, more than half of the atoms have to be lifted. In a four-level laser the laser ends in a
level `1` above the ground state, which empties at the rate `γ₁`: in the steady state there is
inversion for every pump `W_p > 0`, if `γ₁ > Γ`.

## Physical assumptions
The rate equations for the populations per volume (`IsTwoLevelPumping`, `IsThreeLevelPumping`,
`IsFourLevelSteadyState`) are inputs: `W` is the rate of the transitions that the pump drives,
`Γ` the decay rate of the upper laser level. The pump band of the three- and four-level schemes is
taken to empty at once, so that its population does not appear.

## Main results
- `IsTwoLevelPumping.tendsto`, `IsTwoLevelPumping.lt_half`: **two levels cannot be inverted**
- `IsThreeLevelPumping.tendsto`, `threeLevel_inversion_iff`
- `IsFourLevelSteadyState.eq`, `IsFourLevelSteadyState.lt_iff`,
  `exists_isFourLevelSteadyState`

## Not covered
The pump band; coherent driving, for which two levels can be inverted for a short time
(`TwoLevel` dynamics of Rabi); optical pumping with spontaneous decay into other states.

## References
- T. H. Maiman, *Stimulated Optical Radiation in Ruby*, Nature 187, 493 (1960)
- A. L. Schawlow, C. H. Townes, *Infrared and Optical Masers*, Phys. Rev. 112, 1940 (1958)
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Optics.Lasers

variable {W Γ γ₁ N t : ℝ} {N₂ : ℝ → ℝ}

/-- A solution of `y' = a - k y` with `k > 0` tends to `a/k`. -/
private theorem tendsto_of_affine {p : ℝ → ℝ} {a k : ℝ} (hk : 0 < k)
    (hp : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p (a - k * p t) (Ici 0) t) :
    Tendsto p atTop (𝓝 (a / k)) := by
  have h : Tendsto (fun t => a / k + (p 0 - a / k) * exp (-(k * t))) atTop
      (𝓝 (a / k + (p 0 - a / k) * 0)) :=
    ((tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)).const_mul
      _).const_add _
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (eq_of_hasDerivWithinAt_affine (mul_div_cancel₀ a hk.ne').symm hp ht).symm

/-! ### Two levels -/

/-- Two levels with `N` atoms per volume, `N₂` of them in the upper one, driven in both directions
at the rate `W`, with decay at the rate `Γ`: `N₂' = W (N₁ - N₂) - Γ N₂` with `N₁ = N - N₂`. -/
def IsTwoLevelPumping (W Γ N : ℝ) (N₂ : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt N₂ (W * ((N - N₂ t) - N₂ t) - Γ * N₂ t) (Ici 0) t

private theorem IsTwoLevelPumping.affine (h : IsTwoLevelPumping W Γ N N₂) :
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt N₂ (W * N - (2 * W + Γ) * N₂ t) (Ici 0) t :=
  fun t ht => (h t ht).congr_deriv (by ring)

/-- The steady state of two levels is below half filling. -/
theorem twoLevel_steadyState_lt_half (hW : 0 ≤ W) (hΓ : 0 < Γ) (hN : 0 < N) :
    W * N / (2 * W + Γ) < N / 2 := by
  rw [div_lt_div_iff₀ (by positivity) two_pos]
  nlinarith [mul_pos hN hΓ]

/-- Every solution tends to `N₂ = W N/(2W + Γ)`. -/
theorem IsTwoLevelPumping.tendsto (h : IsTwoLevelPumping W Γ N N₂) (hW : 0 ≤ W) (hΓ : 0 < Γ) :
    Tendsto N₂ atTop (𝓝 (W * N / (2 * W + Γ))) :=
  tendsto_of_affine (by positivity) h.affine

/-- **Two levels cannot be inverted by the pump**: from below half filling the upper level stays
below half filling. -/
theorem IsTwoLevelPumping.lt_half (h : IsTwoLevelPumping W Γ N N₂) (hW : 0 ≤ W) (hΓ : 0 < Γ)
    (hN : 0 < N) (h0 : N₂ 0 < N / 2) (ht : 0 ≤ t) : N₂ t < N / 2 := by
  have hk : 0 < 2 * W + Γ := by positivity
  have hq := twoLevel_steadyState_lt_half hW hΓ hN
  rw [eq_of_hasDerivWithinAt_affine (mul_div_cancel₀ (W * N) hk.ne').symm h.affine ht]
  set q := W * N / (2 * W + Γ)
  have he1 : exp (-((2 * W + Γ) * t)) ≤ 1 :=
    exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hk.le ht))
  have he0 := exp_pos (-((2 * W + Γ) * t))
  have h1 := mul_pos he0 (sub_pos.2 h0)
  have h2 := mul_nonneg (sub_nonneg.2 he1) (sub_nonneg.2 hq.le)
  rcases eq_or_lt_of_le he1 with he | he
  · rw [he]; linarith
  · nlinarith [mul_pos (sub_pos.2 he) (sub_pos.2 hq)]

/-! ### Three levels -/

/-- Three levels, of which the pump band empties at once into the upper laser level `2`: the pump
lifts atoms from the ground state at the rate `W`, the upper level decays into the ground state at
the rate `Γ`. -/
def IsThreeLevelPumping (W Γ N : ℝ) (N₂ : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt N₂ (W * (N - N₂ t) - Γ * N₂ t) (Ici 0) t

/-- Every solution tends to `N₂ = W N/(W + Γ)`. -/
theorem IsThreeLevelPumping.tendsto (h : IsThreeLevelPumping W Γ N N₂) (hW : 0 ≤ W) (hΓ : 0 < Γ) :
    Tendsto N₂ atTop (𝓝 (W * N / (W + Γ))) :=
  tendsto_of_affine (by positivity) fun t ht => (h t ht).congr_deriv (by ring)

/-- **Three levels**: the steady state has inversion, `N₂ > N₁`, exactly for `W > Γ`. -/
theorem threeLevel_inversion_iff (hW : 0 ≤ W) (hΓ : 0 < Γ) (hN : 0 < N) :
    N - W * N / (W + Γ) < W * N / (W + Γ) ↔ Γ < W := by
  have hk : 0 < W + Γ := by positivity
  have e : W * N / (W + Γ) - (N - W * N / (W + Γ)) = N * (W - Γ) / (W + Γ) := by
    field_simp
    ring
  rw [← sub_pos, e, div_pos_iff_of_pos_right hk, mul_pos_iff_of_pos_left hN, sub_pos]

/-! ### Four levels -/

/-- The steady state of four levels, of which the pump band empties at once: `N₂` atoms in the
upper laser level, `N₁` in the lower one, `N - N₁ - N₂` in the ground state. The pump lifts atoms
from the ground state at the rate `W`, level `2` decays into level `1` at the rate `Γ`, level `1`
into the ground state at the rate `γ₁`. -/
structure IsFourLevelSteadyState (W Γ γ₁ N N₁ N₂ : ℝ) : Prop where
  /-- The upper level: gain from the pump equals the decay. -/
  upper : W * (N - N₁ - N₂) - Γ * N₂ = 0
  /-- The lower level: gain from the upper level equals the decay. -/
  lower : Γ * N₂ - γ₁ * N₁ = 0

variable {N₁ M₂ : ℝ}

/-- The steady state of four levels. -/
theorem IsFourLevelSteadyState.eq (h : IsFourLevelSteadyState W Γ γ₁ N N₁ M₂) (hW : 0 ≤ W)
    (hΓ : 0 < Γ) (hγ : 0 < γ₁) :
    M₂ = W * N / (Γ + W * (1 + Γ / γ₁)) ∧ N₁ = Γ / γ₁ * M₂ := by
  have h1 : N₁ = Γ / γ₁ * M₂ := by
    rw [div_mul_eq_mul_div, eq_div_iff hγ.ne']
    linear_combination -h.lower
  refine ⟨?_, h1⟩
  have hk : 0 < Γ + W * (1 + Γ / γ₁) := by positivity
  rw [eq_div_iff hk.ne']
  have := h.upper
  rw [h1] at this
  linear_combination -this

/-- A steady state exists. -/
theorem exists_isFourLevelSteadyState (N : ℝ) (hW : 0 ≤ W) (hΓ : 0 < Γ) (hγ : 0 < γ₁) :
    ∃ N₁ M₂, IsFourLevelSteadyState W Γ γ₁ N N₁ M₂ := by
  have hk : Γ + W * (1 + Γ / γ₁) ≠ 0 := by
    have : 0 < Γ + W * (1 + Γ / γ₁) := by positivity
    exact this.ne'
  refine ⟨Γ / γ₁ * (W * N / (Γ + W * (1 + Γ / γ₁))), W * N / (Γ + W * (1 + Γ / γ₁)), ?_, ?_⟩
  · have e : W * (N - Γ / γ₁ * (W * N / (Γ + W * (1 + Γ / γ₁)))
        - W * N / (Γ + W * (1 + Γ / γ₁)))
        = W * N - W * (1 + Γ / γ₁) * (W * N / (Γ + W * (1 + Γ / γ₁))) := by ring
    rw [e, sub_sub, ← add_mul, add_comm (W * _), mul_div_cancel₀ _ hk, sub_self]
  · rw [← mul_assoc, mul_div_cancel₀ _ hγ.ne', sub_self]

/-- **Four levels**: for every pump `W > 0` there is inversion, `N₂ > N₁`, exactly if the lower
level empties faster than the upper one, `γ₁ > Γ`. -/
theorem IsFourLevelSteadyState.lt_iff (h : IsFourLevelSteadyState W Γ γ₁ N N₁ M₂) (hW : 0 < W)
    (hΓ : 0 < Γ) (hγ : 0 < γ₁) (hN : 0 < N) : N₁ < M₂ ↔ Γ < γ₁ := by
  obtain ⟨h2, h1⟩ := h.eq hW.le hΓ hγ
  have hpos : 0 < M₂ := by
    rw [h2]
    exact div_pos (mul_pos hW hN) (by positivity)
  rw [h1, mul_lt_iff_lt_one_left hpos, div_lt_one hγ]

end PhysicsMath.Optics.Lasers
