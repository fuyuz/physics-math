module

public import PhysicsMath.QuantumMechanics.OneDimension.Scattering

/-!
# Point interactions

A potential `λ ∑_c δ(x - c)` concentrated in finitely many points is expressed as a condition on
the wave function: `ψ` is continuous, solves the free equation elsewhere, and its derivative jumps
at each point by `(2mλ/ħ²) ψ(c)`. This is what integrating the Schrödinger equation across a
narrow and high potential gives; here the condition is the definition of the model.

## Physical assumptions
- The time-independent Schrödinger equation, with the matching condition above for `λδ(x)`.

## Main definitions
- `IsPointState q s g ψ`: `ψ'' = q ψ` away from the finite set `s`, and `[ψ'] = g ψ` on `s`
- `IsPointScattering m ħ l k ψ r t`: scattering by `l δ(x)`

## Main results
- `isPointScattering_iff`: **there is exactly one scattering solution**
- `normSq_pointTransmission`: `T = 1/(1 + (mλ/(ħ²k))²)`, and `|r|² + |t|² = 1`

## Not covered
The self-adjoint operator for a point interaction.

## References
- S. Albeverio, F. Gesztesy, R. Høegh-Krohn, H. Holden, *Solvable Models in Quantum Mechanics*,
  Springer (1988)
-/

@[expose] public section

open Set

namespace PhysicsMath.QuantumMechanics.OneDimension

open Mathematics Complex

/-- `ψ` solves `ψ'' = q ψ` outside the finite set `s`, and its derivative jumps by `g ψ(c)` at
the points `c` of `s`. It follows that `ψ` is continuous (`IsPointState.continuous`). -/
structure IsPointState (q : ℝ) (s : Finset ℝ) (g : ℝ) (ψ : ℝ → ℂ) : Prop where
  /-- The free equation away from the points. -/
  free : ∃ φ : ℝ → ℂ, ∀ x ∉ s, HasDerivAt ψ (φ x) x ∧ HasDerivAt φ (q • ψ x) x
  /-- The jump of the derivative at the points. -/
  jump : ∀ c ∈ s, ∃ dl dr : ℂ, HasDerivWithinAt ψ dl (Iic c) c ∧
    HasDerivWithinAt ψ dr (Ici c) c ∧ dr - dl = g • ψ c

/-- The wave function of a point state is continuous: it has one-sided derivatives at the points
of `s` and is differentiable elsewhere. -/
theorem IsPointState.continuous {q g : ℝ} {s : Finset ℝ} {ψ : ℝ → ℂ}
    (h : IsPointState q s g ψ) : Continuous ψ := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ s
  · obtain ⟨dl, dr, hl, hr, -⟩ := h.jump x hx
    exact continuousAt_iff_continuous_left_right.2
      ⟨hl.continuousWithinAt, hr.continuousWithinAt⟩
  · obtain ⟨φ, hφ⟩ := h.free
    exact (hφ x hx).1.continuousAt

/-- **Scattering by the point interaction `l δ(x)`** of a particle of mass `m` and energy
`ħ²k²/2m`. -/
structure IsPointScattering (m ħ l k : ℝ) (ψ : ℝ → ℂ) (r t : ℂ) : Prop where
  /-- `ψ` is a state of the point interaction. -/
  state : IsPointState (-k ^ 2) {0} (2 * m * l / ħ ^ 2) ψ
  /-- Left: the incoming and the reflected wave. -/
  left_eq : ∀ x ≤ 0, ψ x = exp (I * k * x) + r * exp (-(I * k * x))
  /-- Right: the transmitted wave. -/
  right_eq : ∀ x, 0 ≤ x → ψ x = t * exp (I * k * x)

/-- The transmission amplitude `1/(1 + i mλ/(ħ²k))` of `λδ(x)`. -/
noncomputable def pointTransmission (m ħ l k : ℝ) : ℂ :=
  (1 + I * (m * l / (ħ ^ 2 * k) : ℝ))⁻¹

private theorem one_add_I_mul_ne_zero (a : ℝ) : (1 : ℂ) + I * a ≠ 0 := fun h => by
  simpa using congrArg re h

/-- The derivative of `α e^{ikx} + β e^{-ikx}` at `0`, seen from one side. -/
private theorem hasDerivWithinAt_wave (k : ℝ) (α β : ℂ) {ψ : ℝ → ℂ} {s : Set ℝ}
    (h : ∀ x ∈ s, ψ x = α * exp (I * k * x) + β * exp (-(I * k * x))) (h0 : (0 : ℝ) ∈ s) :
    HasDerivWithinAt ψ (I * k * (α - β)) s 0 := by
  have d := (isSecondOrderSolution_planeWaves k α β).hasDerivAt 0
  simp only [ofReal_zero, mul_zero, neg_zero, exp_zero, mul_one] at d
  exact d.hasDerivWithinAt.congr_of_mem h h0

/-- **Existence and uniqueness** of the scattering solution of `λδ(x)`, with its amplitudes. -/
theorem isPointScattering_iff (m ħ l : ℝ) {k : ℝ} (hk : k ≠ 0) (ψ : ℝ → ℂ) (r t : ℂ) :
    IsPointScattering m ħ l k ψ r t ↔
      t = pointTransmission m ħ l k ∧ r = t - 1 ∧
        ψ = fun x : ℝ => if x ≤ 0 then exp (I * k * x) + r * exp (-(I * k * x))
          else t * exp (I * k * x) := by
  set a : ℝ := m * l / (ħ ^ 2 * k) with ha
  have hg : ((2 * m * l / ħ ^ 2 : ℝ) : ℂ) = 2 * k * a := by
    have : 2 * m * l / ħ ^ 2 = 2 * k * a := by
      rw [ha]
      field_simp
    rw [this]
    push_cast
    ring
  have hIk : I * (k : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hk)
  have ht : t = pointTransmission m ħ l k ↔ t * (1 + I * a) = 1 :=
    ⟨fun h => by
      rw [h, pointTransmission, ← ha, inv_mul_cancel₀ (one_add_I_mul_ne_zero a)],
      fun h => eq_inv_of_mul_eq_one_left h⟩
  -- the jump condition for the two waves
  have jump : r = t - 1 → (I * k * (t - 0) - I * k * (1 - r)
      - (2 * m * l / ħ ^ 2 : ℝ) * t = 2 * (I * k) * (t * (1 + I * a) - 1)) := by
    intro hr
    rw [hg, hr]
    linear_combination (-2 * (k : ℂ) * t * a) * I_sq
  have left : ∀ f : ℝ → ℂ, (∀ x ≤ 0, f x = exp (I * k * x) + r * exp (-(I * k * x))) →
      HasDerivWithinAt f (I * k * (1 - r)) (Iic 0) 0 := fun f hf =>
    hasDerivWithinAt_wave k 1 r (fun x hx => by rw [one_mul]; exact hf x hx) self_mem_Iic
  have right : ∀ f : ℝ → ℂ, (∀ x, 0 ≤ x → f x = t * exp (I * k * x)) →
      HasDerivWithinAt f (I * k * (t - 0)) (Ici 0) 0 := fun f hf =>
    hasDerivWithinAt_wave k t 0 (fun x hx => by rw [zero_mul, add_zero]; exact hf x hx)
      self_mem_Ici
  constructor
  · intro h
    have at0 : 1 + r = t := by
      have h1 := h.left_eq 0 le_rfl
      have h2 := h.right_eq 0 le_rfl
      simp only [ofReal_zero, mul_zero, neg_zero, exp_zero, mul_one] at h1 h2
      exact h1.symm.trans h2
    have hr : r = t - 1 := by linear_combination at0
    obtain ⟨dl, dr, hl, hr', hj⟩ := h.state.jump 0 (Finset.mem_singleton_self 0)
    have el := (uniqueDiffOn_Iic (0 : ℝ) 0 self_mem_Iic).eq_deriv _ hl (left ψ h.left_eq)
    have er := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ hr' (right ψ h.right_eq)
    have h0 : ψ 0 = t := by simpa using h.right_eq 0 le_rfl
    rw [el, er, h0, real_smul] at hj
    have key : 2 * (I * k) * (t * (1 + I * a) - 1) = 0 := by
      rw [← jump hr, hj, sub_self]
    refine ⟨ht.2 (sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left
      (mul_ne_zero two_ne_zero hIk))), hr, funext fun x => ?_⟩
    split_ifs with hx
    · exact h.left_eq x hx
    · exact h.right_eq x (le_of_not_ge hx)
  · rintro ⟨ht', hr, rfl⟩
    have hl : ∀ x ≤ (0 : ℝ), (if x ≤ 0 then exp (I * k * x) + r * exp (-(I * k * x))
        else t * exp (I * k * x)) = exp (I * k * x) + r * exp (-(I * k * x)) :=
      fun x hx => ite_eq_left hx
    have hR : ∀ x : ℝ, 0 ≤ x → (if x ≤ 0 then exp (I * k * x) + r * exp (-(I * k * x))
        else t * exp (I * k * x)) = t * exp (I * k * x) := by
      intro x hx
      split_ifs with h
      · obtain rfl := le_antisymm h hx
        simp [hr]
      · rfl
    refine ⟨⟨?_, fun c hc => ?_⟩, hl, hR⟩
    · set f : ℝ → ℂ := fun x => if x ≤ 0 then exp (I * k * x) + r * exp (-(I * k * x))
        else t * exp (I * k * x) with hf
      set f' : ℝ → ℂ := fun x => if x ≤ 0
        then I * k * (1 * exp (I * k * x) - r * exp (-(I * k * x)))
        else I * k * (t * exp (I * k * x) - 0 * exp (-(I * k * x))) with hf'
      refine ⟨f', fun x hx => ?_⟩
      rw [Finset.mem_singleton] at hx
      have key : ∀ (α β : ℂ) (f f' : ℝ → ℂ), (f =ᶠ[nhds x]
            fun x : ℝ => α * exp (I * k * x) + β * exp (-(I * k * x))) →
          (f' =ᶠ[nhds x]
            fun x : ℝ => I * k * (α * exp (I * k * x) - β * exp (-(I * k * x)))) →
          HasDerivAt f (f' x) x ∧ HasDerivAt f' ((-k ^ 2 : ℝ) • f x) x := by
        intro α β f f' hf hf'
        have w := isSecondOrderSolution_planeWaves k α β
        have w2 := w.hasDerivAt_deriv continuous_const x
        exact ⟨by rw [hf'.eq_of_nhds]; exact (w.hasDerivAt x).congr_of_eventuallyEq hf,
          by rw [hf.eq_of_nhds]; exact w2.congr_of_eventuallyEq hf'⟩
      rcases lt_or_gt_of_ne hx with h | h
      · refine key 1 r f f' ?_ ?_ <;> filter_upwards [Iio_mem_nhds h] with y hy
        · rw [hf]
          simp only [ite_eq_left (le_of_lt hy), one_mul]
        · rw [hf']
          simp only [ite_eq_left (le_of_lt hy)]
      · refine key t 0 f f' ?_ ?_ <;> filter_upwards [Ioi_mem_nhds h] with y hy
        · rw [hf]
          simp only [ite_eq_right (not_le.2 hy), zero_mul, add_zero]
        · rw [hf']
          simp only [ite_eq_right (not_le.2 hy)]
    · rw [Finset.mem_singleton] at hc
      subst hc
      refine ⟨_, _, left _ hl, right _ hR, ?_⟩
      rw [hR 0 le_rfl, real_smul]
      simp only [ofReal_zero, mul_zero, exp_zero, mul_one]
      rw [← sub_eq_zero, jump hr, ht.1 ht', sub_self, mul_zero]

/-- **Transmission through `λδ(x)`**: `T = 1/(1 + (mλ/(ħ²k))²)`, and `|r|² + |t|² = 1`. -/
theorem normSq_pointTransmission (m ħ l k : ℝ) :
    normSq (pointTransmission m ħ l k) = (1 + (m * l / (ħ ^ 2 * k)) ^ 2)⁻¹ ∧
      normSq (pointTransmission m ħ l k - 1) + normSq (pointTransmission m ħ l k) = 1 := by
  set a : ℝ := m * l / (ħ ^ 2 * k) with ha
  have hne := one_add_I_mul_ne_zero a
  have h1 : normSq (1 + I * a) = 1 + a ^ 2 := by
    rw [show (1 : ℂ) + I * a = ((1 : ℝ) : ℂ) + a * I by rw [ofReal_one, mul_comm],
      normSq_add_mul_I, one_pow]
  have h2 : pointTransmission m ħ l k - 1 = -(I * a) * pointTransmission m ħ l k := by
    rw [pointTransmission, ← ha]
    field_simp
    ring
  have ht : normSq (pointTransmission m ħ l k) = (1 + a ^ 2)⁻¹ := by
    rw [pointTransmission, ← ha, normSq_inv, h1]
  refine ⟨ht, ?_⟩
  have : (0 : ℝ) < 1 + a ^ 2 := by positivity
  rw [h2, normSq_mul, normSq_neg, normSq_mul, normSq_I, one_mul, normSq_ofReal, ht, ← sq]
  field_simp
  ring

end PhysicsMath.QuantumMechanics.OneDimension
