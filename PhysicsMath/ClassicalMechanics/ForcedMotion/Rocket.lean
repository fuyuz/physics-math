module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The rocket

A rocket of mass `m(t)` expels matter with the speed `u` relative to itself in a uniform field of
gravity. The balance of momentum of the rocket and the expelled matter gives `m v' = -u m' - m g`,
hence **Tsiolkovsky's** equation `Δv = u ln(m₀/m) - g t`. Two stages are better than one with the
same masses of fuel and structure.

## Physical assumptions
Balance of momentum; motion on a line (vertical); the exhaust speed `u` is constant; uniform
gravity `g`; no air resistance. Stages are dropped instantaneously and without a push
(an idealization).

## Main definitions
- `IsRocketMotion`

## Main results
- `IsRocketMotion.hasDerivWithinAt_velocity`: `m v' = -u m' - m g`
- `IsRocketMotion.velocity_sub`: `v(t) - v(0) = u ln(m(0)/m(t)) - g t`
- `isRocketMotion_of_rate`: the motion with a constant rate of fuel consumption
- `two_stages_gain_more`: two stages give a larger gain of velocity
-/

@[expose] public section

open Real Set

namespace PhysicsMath.ClassicalMechanics.ForcedMotion

/-- A motion of a rocket with mass `m` and velocity `v` during the times `[0, T]`, with exhaust
speed `u` in the gravity `g`. -/
structure IsRocketMotion (u g T : ℝ) (m v : ℝ → ℝ) : Prop where
  /-- There is always mass left. -/
  mass_pos : ∀ t ∈ Icc 0 T, 0 < m t
  /-- The mass changes smoothly enough to have a rate. -/
  mass_differentiable : DifferentiableOn ℝ m (Icc 0 T)
  /-- **Balance of momentum**: the momentum `m v` of the rocket changes by the momentum which the
  expelled mass `-m'` carries away with the velocity `v - u`, and by the weight. -/
  momentum : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => m s * v s)
    (derivWithin m (Icc 0 T) t * (v t - u) - m t * g) (Icc 0 T) t

variable {u g T : ℝ} {m v : ℝ → ℝ}

/-- **The equation of the rocket** `m v' = -u m' - m g`. -/
theorem IsRocketMotion.hasDerivWithinAt_velocity (h : IsRocketMotion u g T m v) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt v ((-u * derivWithin m (Icc 0 T) t - m t * g) / m t) (Icc 0 T) t := by
  have m0 := (h.mass_pos t ht).ne'
  have d := (h.momentum t ht).div (h.mass_differentiable t ht).hasDerivWithinAt m0
  refine (d.congr_of_mem (fun s hs => ?_) ht).congr_deriv ?_
  · exact (mul_div_cancel_left₀ _ (h.mass_pos s hs).ne').symm
  · field_simp
    ring

/-- **Tsiolkovsky's equation.** -/
theorem IsRocketMotion.velocity_sub (h : IsRocketMotion u g T m v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    v t - v 0 = u * log (m 0 / m t) - g * t := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 (ht.1.trans ht.2)
  have d : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun s => v s + u * log (m s) + g * s) 0 (Icc 0 T) s := fun s hs => by
    have m0 := (h.mass_pos s hs).ne'
    refine (((h.hasDerivWithinAt_velocity hs).add
      (((h.mass_differentiable s hs).hasDerivWithinAt.log m0).const_mul u)).add
      ((hasDerivWithinAt_id s _).const_mul g)).congr_deriv ?_
    field_simp
    ring
  have c := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) d
    (fun _ _ => norm_zero.le) h0 ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at c
  rw [log_div (h.mass_pos 0 h0).ne' (h.mass_pos t ht).ne']
  linear_combination c

/-- The rocket which consumes its mass at the constant rate `r` has such a motion as long as mass
is left. -/
theorem isRocketMotion_of_rate {m₀ r v₀ : ℝ} (hr : 0 ≤ r) (hT : r * T < m₀) :
    IsRocketMotion u g T (fun t => m₀ - r * t)
      (fun t => v₀ + u * log (m₀ / (m₀ - r * t)) - g * t) := by
  have pos : ∀ t ∈ Icc 0 T, 0 < m₀ - r * t := fun t ht =>
    sub_pos.2 ((mul_le_mul_of_nonneg_left ht.2 hr).trans_lt hT)
  have dm : ∀ t : ℝ, HasDerivAt (fun t => m₀ - r * t) (-r) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul r).const_sub m₀
  refine ⟨pos, fun t _ => (dm t).differentiableAt.differentiableWithinAt, fun t ht => ?_⟩
  have T0 : 0 < T ∨ T = 0 := (ht.1.trans ht.2).lt_or_eq.imp_right Eq.symm
  rcases T0 with T0 | T0
  swap
  · subst T0
    rw [Icc_self]
    exact HasFDerivWithinAt.singleton
  have m0 : 0 < m₀ := by simpa using pos 0 (left_mem_Icc.2 T0.le)
  have mt := (pos t ht).ne'
  rw [(dm t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc T0 t ht)]
  have dl : HasDerivAt (fun t => log (m₀ / (m₀ - r * t))) (r / (m₀ - r * t)) t := by
    refine (((hasDerivAt_const t m₀).div (dm t) mt).log (div_ne_zero m0.ne' mt)).congr_deriv ?_
    rw [Pi.div_apply]
    field_simp
    ring
  have dv := ((dl.const_mul u).const_add v₀).sub ((hasDerivAt_id t).const_mul g)
  refine (((dm t).mul dv).congr_deriv ?_).hasDerivWithinAt
  simp only [Pi.sub_apply, id]
  field_simp
  ring

/-- **Two stages are better than one.** A payload `P`, two tanks with structure masses `s₁, s₂` and
fuel masses `f₁, f₂`. The single rocket burns all the fuel and keeps all the structure; the rocket
with two stages drops the structure `s₁` after the fuel `f₁`. With the same total time of burning
the two stages give the larger gain of velocity. -/
theorem two_stages_gain_more {P s₁ s₂ f₁ f₂ T₁ T₂ : ℝ} {m m₁ m₂ v v₁ v₂ : ℝ → ℝ}
    (hu : 0 < u) (hs : 0 < s₁) (hf₁ : 0 ≤ f₁) (hf₂ : 0 < f₂) (hP : 0 < P + s₂)
    (h : IsRocketMotion u g (T₁ + T₂) m v) (h₁ : IsRocketMotion u g T₁ m₁ v₁)
    (h₂ : IsRocketMotion u g T₂ m₂ v₂) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (a : m 0 = P + s₁ + s₂ + f₁ + f₂) (b : m (T₁ + T₂) = P + s₁ + s₂)
    (a₁ : m₁ 0 = P + s₁ + s₂ + f₁ + f₂) (b₁ : m₁ T₁ = P + s₁ + s₂ + f₂)
    (a₂ : m₂ 0 = P + s₂ + f₂) (b₂ : m₂ T₂ = P + s₂) :
    v (T₁ + T₂) - v 0 < (v₁ T₁ - v₁ 0) + (v₂ T₂ - v₂ 0) := by
  rw [h.velocity_sub (right_mem_Icc.2 (add_nonneg hT₁ hT₂)),
    h₁.velocity_sub (right_mem_Icc.2 hT₁), h₂.velocity_sub (right_mem_Icc.2 hT₂), a, b, a₁, b₁,
    a₂, b₂]
  set M := P + s₁ + s₂ + f₁ + f₂ with hM
  have p1 : 0 < P + s₁ + s₂ := by linarith
  have p2 : 0 < P + s₁ + s₂ + f₂ := by linarith
  have p3 : 0 < P + s₂ + f₂ := by linarith
  have pM : 0 < M := by linarith
  have key : M / (P + s₁ + s₂) < M / (P + s₁ + s₂ + f₂) * ((P + s₂ + f₂) / (P + s₂)) := by
    rw [div_mul_div_comm, div_lt_div_iff₀ p1 (mul_pos p2 hP), mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ pM
    nlinarith [mul_pos hs hf₂]
  have l := log_lt_log (div_pos pM p1) key
  rw [log_mul (div_pos pM p2).ne' (div_pos p3 hP).ne'] at l
  linarith [mul_lt_mul_of_pos_left l hu]

end PhysicsMath.ClassicalMechanics.ForcedMotion
