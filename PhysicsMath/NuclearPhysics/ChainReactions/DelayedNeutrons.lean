module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Delayed neutrons

A part `β` of the neutrons of a fission is not emitted at once but by the decay, at the rate `l`,
of fragments. With the number `n` of neutrons, the number `c` of such fragments, the reactivity `ρ`
and the time `Λ` between two generations of neutrons,

`n' = ((ρ - β)/Λ) n + l c`, `c' = (β/Λ) n - l c`.

The growth rates `s` of the exponential solutions are the roots of `ρ = sΛ + sβ/(s + l)`. There is
a positive one exactly if `ρ > 0`. **For `0 < ρ < β` it is smaller than `lρ/(β - ρ)`, however short
`Λ` is**: a reactor below prompt criticality grows on the time scale of the decay of the fragments,
and can be steered. For `ρ > β` it is larger than `(ρ - β)/Λ`.

## Physical assumptions
**Input**: the rate equations above (point kinetics), with one group of fragments that emit delayed
neutrons and constant coefficients. They are a model of a reactor, not a law.

## Main definitions
- `IsPointKinetics ρ β Λ l n c`, `inhour β Λ l s`, `growthRate ρ β Λ l`, `decayRate ρ β Λ l`

## Main results
- `inhour_eq_iff`: the roots of the equation are `growthRate` and `decayRate`
- `IsPointKinetics.eq_modes`: **every solution** is a combination of two exponentials
- `exists_pos_inhour_iff`: a positive growth rate exactly if `ρ > 0`
- `growthRate_lt_of_lt`, `lt_growthRate_of_gt`: below and above prompt criticality
- `IsPointKinetics.abs_le_exp`: below prompt criticality, no solution grows faster than
  `e^(lρt/(β - ρ))`

## Not covered
Several groups of fragments, sources, feedback of the power on the reactivity, the spatial shape of
the neutron flux.
-/

@[expose] public section

namespace PhysicsMath.NuclearPhysics

/-- `n` neutrons and `c` fragments that emit delayed neutrons solve the equations of point kinetics
with the reactivity `ρ`, the delayed part `β`, the generation time `Λ` and the decay rate `l`. -/
structure IsPointKinetics (ρ β Λ l : ℝ) (n c : ℝ → ℝ) : Prop where
  /-- `n' = ((ρ - β)/Λ) n + l c`. -/
  neutrons : ∀ t, HasDerivAt n ((ρ - β) / Λ * n t + l * c t) t
  /-- `c' = (β/Λ) n - l c`. -/
  precursors : ∀ t, HasDerivAt c (β / Λ * n t - l * c t) t

/-- The right side `sΛ + sβ/(s + l)` of the equation for the growth rates. -/
noncomputable def inhour (β Λ l s : ℝ) : ℝ := s * Λ + s * β / (s + l)

/-- The square root in the roots of `Λs² + (β - ρ + lΛ)s - ρl = 0`. -/
noncomputable def rateRoot (ρ β Λ l : ℝ) : ℝ := √((β - ρ + l * Λ) ^ 2 + 4 * Λ * (ρ * l))

/-- The larger growth rate. -/
noncomputable def growthRate (ρ β Λ l : ℝ) : ℝ :=
  (-(β - ρ + l * Λ) + rateRoot ρ β Λ l) / (2 * Λ)

/-- The smaller growth rate, which is negative. -/
noncomputable def decayRate (ρ β Λ l : ℝ) : ℝ :=
  (-(β - ρ + l * Λ) - rateRoot ρ β Λ l) / (2 * Λ)

variable {ρ β Λ l s : ℝ} {n c : ℝ → ℝ}

private theorem sq_rateRoot (hβ : 0 ≤ β) (hΛ : 0 ≤ Λ) (hl : 0 ≤ l) :
    rateRoot ρ β Λ l ^ 2 = (β - ρ + l * Λ) ^ 2 + 4 * Λ * (ρ * l) := by
  refine Real.sq_sqrt ?_
  nlinarith [sq_nonneg (β - ρ - l * Λ), mul_nonneg (mul_nonneg hl hΛ) hβ]

/-- The quadratic polynomial of the rates, factorized. -/
private theorem quadratic_eq (hβ : 0 ≤ β) (hΛ : 0 < Λ) (hl : 0 ≤ l) (s : ℝ) :
    Λ * s ^ 2 + (β - ρ + l * Λ) * s - ρ * l
      = Λ * (s - growthRate ρ β Λ l) * (s - decayRate ρ β Λ l) := by
  have h := sq_rateRoot (ρ := ρ) hβ hΛ.le hl
  rw [growthRate, decayRate]
  have := hΛ.ne'
  field_simp
  linear_combination h

/-- The two rates lie on the two sides of `-l`, so neither is equal to it. -/
private theorem rates_neg_l (hβ : 0 < β) (hΛ : 0 < Λ) (hl : 0 < l) :
    decayRate ρ β Λ l < -l ∧ -l < growthRate ρ β Λ l := by
  have h := quadratic_eq (ρ := ρ) hβ.le hΛ hl.le (-l)
  have h0 : Λ * (-l - growthRate ρ β Λ l) * (-l - decayRate ρ β Λ l) < 0 := by
    have e : Λ * (-l) ^ 2 + (β - ρ + l * Λ) * (-l) - ρ * l = -(β * l) := by ring
    rw [← h, e, neg_lt_zero]
    exact mul_pos hβ hl
  have hle : decayRate ρ β Λ l ≤ growthRate ρ β Λ l := by
    have : 0 ≤ rateRoot ρ β Λ l := Real.sqrt_nonneg _
    unfold growthRate decayRate
    gcongr
    linarith
  rw [mul_assoc] at h0
  have h1 := neg_of_mul_neg_right h0 hΛ.le
  rcases mul_neg_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact absurd hle (by linarith)
  · exact ⟨by linarith, by linarith⟩

/-- **The equation of the growth rates**: for `s ≠ -l`, `ρ = sΛ + sβ/(s + l)` holds exactly for
the two rates. -/
theorem inhour_eq_iff (hβ : 0 ≤ β) (hΛ : 0 < Λ) (hl : 0 ≤ l) (hs : s + l ≠ 0) :
    inhour β Λ l s = ρ ↔ s = growthRate ρ β Λ l ∨ s = decayRate ρ β Λ l := by
  have h : inhour β Λ l s = ρ ↔ Λ * s ^ 2 + (β - ρ + l * Λ) * s - ρ * l = 0 := by
    rw [inhour, ← sub_eq_zero]
    have e : s * Λ + s * β / (s + l) - ρ
        = (Λ * s ^ 2 + (β - ρ + l * Λ) * s - ρ * l) / (s + l) := by
      field_simp
      ring
    rw [e, div_eq_zero_iff, or_iff_left hs]
  rw [h, quadratic_eq hβ hΛ hl, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    or_iff_right hΛ.ne']

/-- The two rates solve the equation. -/
theorem inhour_growthRate (hβ : 0 < β) (hΛ : 0 < Λ) (hl : 0 < l) :
    inhour β Λ l (growthRate ρ β Λ l) = ρ ∧ inhour β Λ l (decayRate ρ β Λ l) = ρ := by
  obtain ⟨h1, h2⟩ := rates_neg_l (ρ := ρ) hβ hΛ hl
  exact ⟨(inhour_eq_iff hβ.le hΛ hl.le (by linarith)).2 (Or.inl rfl),
    (inhour_eq_iff hβ.le hΛ hl.le (by linarith)).2 (Or.inr rfl)⟩

/-- The exponential solution with a growth rate `s`. -/
theorem isPointKinetics_mode (hΛ : Λ ≠ 0) (hs : s + l ≠ 0) (h : inhour β Λ l s = ρ) :
    IsPointKinetics ρ β Λ l (fun t => Real.exp (s * t))
      (fun t => β / (Λ * (s + l)) * Real.exp (s * t)) := by
  have he : ∀ t, HasDerivAt (fun t => Real.exp (s * t)) (Real.exp (s * t) * s) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul s).exp
  refine ⟨fun t => (he t).congr_deriv ?_, fun t => ((he t).const_mul _).congr_deriv ?_⟩
  · rw [← h, inhour]
    field_simp
    ring
  · field_simp
    ring

/-- A combination `(s + l) n + l c` of a solution grows like `e^(st)`. -/
private theorem IsPointKinetics.combination (hk : IsPointKinetics ρ β Λ l n c) (hΛ : Λ ≠ 0)
    (hs : s + l ≠ 0) (h : inhour β Λ l s = ρ) (t : ℝ) :
    (s + l) * n t + l * c t = ((s + l) * n 0 + l * c 0) * Real.exp (s * t) := by
  set y : ℝ → ℝ := fun t => (s + l) * n t + l * c t with hy
  have hd : ∀ t, HasDerivAt (fun t => y t * Real.exp (-(s * t))) 0 t := by
    intro t
    have h1 : HasDerivAt y (s * y t) t := by
      refine (((hk.neutrons t).const_mul (s + l)).add
        ((hk.precursors t).const_mul l)).congr_deriv ?_
      simp only [hy]
      rw [← h, inhour]
      field_simp
      ring
    have h2 : HasDerivAt (fun t => Real.exp (-(s * t))) (Real.exp (-(s * t)) * -s) t := by
      simpa using (((hasDerivAt_id t).const_mul s).neg).exp
    exact (h1.mul h2).congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) t 0
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at hc
  change y t = y 0 * _
  rw [← hc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- **Every solution** of point kinetics is a combination of the two exponentials; here for the
number of neutrons. -/
theorem IsPointKinetics.eq_modes (hk : IsPointKinetics ρ β Λ l n c) (hβ : 0 < β) (hΛ : 0 < Λ)
    (hl : 0 < l) (t : ℝ) :
    n t = (((growthRate ρ β Λ l + l) * n 0 + l * c 0) * Real.exp (growthRate ρ β Λ l * t)
        - ((decayRate ρ β Λ l + l) * n 0 + l * c 0) * Real.exp (decayRate ρ β Λ l * t))
      / (growthRate ρ β Λ l - decayRate ρ β Λ l) := by
  obtain ⟨h1, h2⟩ := rates_neg_l (ρ := ρ) hβ hΛ hl
  obtain ⟨h3, h4⟩ := inhour_growthRate (ρ := ρ) hβ hΛ hl
  have e1 := hk.combination hΛ.ne' (s := growthRate ρ β Λ l) (by linarith) h3 t
  have e2 := hk.combination hΛ.ne' (s := decayRate ρ β Λ l) (by linarith) h4 t
  rw [eq_div_iff (by linarith : growthRate ρ β Λ l - decayRate ρ β Λ l ≠ 0), ← e1, ← e2]
  ring

/-- **A positive growth rate exists exactly if the reactivity is positive.** -/
theorem exists_pos_inhour_iff (hβ : 0 < β) (hΛ : 0 < Λ) (hl : 0 < l) :
    (∃ s, 0 < s ∧ inhour β Λ l s = ρ) ↔ 0 < ρ := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact add_pos (mul_pos hs hΛ) (div_pos (mul_pos hs hβ) (add_pos hs hl))
  · intro hρ
    refine ⟨_, ?_, (inhour_growthRate hβ hΛ hl).1⟩
    have h : (β - ρ + l * Λ) ^ 2 < rateRoot ρ β Λ l ^ 2 := by
      rw [sq_rateRoot hβ.le hΛ.le hl.le]
      exact lt_add_of_pos_right _ (mul_pos (mul_pos four_pos hΛ) (mul_pos hρ hl))
    have h' := abs_lt_of_sq_lt_sq h (Real.sqrt_nonneg _)
    refine div_pos ?_ (mul_pos two_pos hΛ)
    linarith [le_abs_self (β - ρ + l * Λ)]

/-- **Below prompt criticality** (`ρ < β`) every positive growth rate is smaller than
`lρ/(β - ρ)`, whatever the generation time `Λ` is. -/
theorem growthRate_lt_of_lt (hΛ : 0 < Λ) (hl : 0 < l) (hρ : ρ < β) (hs : 0 < s)
    (h : inhour β Λ l s = ρ) : s < l * ρ / (β - ρ) := by
  have hsl : 0 < s + l := add_pos hs hl
  have h1 : s * β / (s + l) < ρ := by
    rw [← h, inhour]
    exact lt_add_of_pos_left _ (mul_pos hs hΛ)
  rw [div_lt_iff₀ hsl] at h1
  rw [lt_div_iff₀ (sub_pos.2 hρ)]
  linarith

/-- **Above prompt criticality** (`ρ > β`) every positive growth rate is larger than
`(ρ - β)/Λ`: it is set by the generation time. -/
theorem lt_growthRate_of_gt (hβ : 0 < β) (hΛ : 0 < Λ) (hl : 0 < l) (hs : 0 < s)
    (h : inhour β Λ l s = ρ) : (ρ - β) / Λ < s := by
  have h1 : s * β / (s + l) < β := by
    rw [div_lt_iff₀ (add_pos hs hl), mul_comm β]
    exact mul_lt_mul_of_pos_right (lt_add_of_pos_right s hl) hβ
  rw [div_lt_iff₀ hΛ, ← h, inhour]
  linarith

/-- **Below prompt criticality no solution grows faster than `e^(lρt/(β - ρ))`**, however short
the generation time is. -/
theorem IsPointKinetics.abs_le_exp (hk : IsPointKinetics ρ β Λ l n c) (hΛ : 0 < Λ) (hl : 0 < l)
    (hρ : 0 < ρ) (hρβ : ρ < β) :
    ∃ C : ℝ, ∀ t, 0 ≤ t → |n t| ≤ C * Real.exp (l * ρ / (β - ρ) * t) := by
  have hβ := hρ.trans hρβ
  set p := growthRate ρ β Λ l with hp
  set m := decayRate ρ β Λ l with hm
  obtain ⟨h1, h2⟩ := rates_neg_l (ρ := ρ) hβ hΛ hl
  rw [← hm] at h1
  rw [← hp] at h2
  set A := (p + l) * n 0 + l * c 0 with hA
  set B := (m + l) * n 0 + l * c 0 with hB
  refine ⟨(|A| + |B|) / (p - m), fun t ht => ?_⟩
  have hpm : 0 < p - m := by linarith
  have hp0 : 0 < p := by
    obtain ⟨s, hs, hsρ⟩ := (exists_pos_inhour_iff hβ hΛ hl).2 hρ
    rcases (inhour_eq_iff hβ.le hΛ hl.le (by positivity)).1 hsρ with h | h <;> linarith
  have hpr : p < l * ρ / (β - ρ) :=
    growthRate_lt_of_lt hΛ hl hρβ hp0 (inhour_growthRate hβ hΛ hl).1
  have he1 : Real.exp (p * t) ≤ Real.exp (l * ρ / (β - ρ) * t) := by gcongr
  have he2 : Real.exp (m * t) ≤ Real.exp (l * ρ / (β - ρ) * t) := by
    gcongr
    linarith
  rw [hk.eq_modes hβ hΛ hl t, ← hp, ← hm, ← hA, ← hB]
  clear_value A B
  rw [abs_div, abs_of_pos hpm, div_mul_eq_mul_div,
    add_mul]
  gcongr
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left he1 (abs_nonneg _)
  · rw [abs_mul, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left he2 (abs_nonneg _)

end PhysicsMath.NuclearPhysics
