module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.AtomicPhysics.IonTraps.PenningTrap

/-!
# The ideal Penning trap

The quadrupole potential with axial frequency `ω_z` and a magnetic field along its axis with the
cyclotron frequency `ω_c`:

`x'' = (ω_z²/2) x + ω_c y'`, `y'' = (ω_z²/2) y - ω_c x'`, `z'' = -ω_z² z`.

The potential pushes the particle away from the axis. The mode frequencies are `ω_z` and
`ω_± = (ω_c ± √(ω_c² - 2ω_z²))/2`, with `ω_+² + ω_-² + ω_z² = ω_c²`, and **all motions are bounded
exactly if `ω_c² > 2ω_z²`**: the magnetic field has to be strong enough.

## Physical assumptions
- Those of `PenningTrap.lean`, with an exactly quadratic potential of axial symmetry about the
  magnetic field.

## Main definitions
- `idealTrapMatrix`, `axialField`, `cyclotronPlus`, `cyclotronMinus`

## Main results
- `trapPolynomial_ideal`: the three frequencies
- `ideal_trap_bounded_iff`: **stability**

## References
- L. S. Brown, G. Gabrielse, *Geonium theory: physics of a single electron or ion in a Penning
  trap*, Rev. Mod. Phys. **58**, 233 (1986)
-/

@[expose] public section

open Matrix Real Complex Set

namespace PhysicsMath.AtomicPhysics.IonTraps

/-- The potential of the ideal trap, `K = ω_z² diag(-1/2, -1/2, 1)`. -/
noncomputable def idealTrapMatrix (wz : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![-(wz ^ 2 / 2), -(wz ^ 2 / 2), wz ^ 2]

/-- The magnetic field along the axis, `c = (0, 0, ω_c)`. -/
def axialField (wc : ℝ) : Fin 3 → ℝ := ![0, 0, wc]

/-- The modified cyclotron frequency `ω_+`. -/
noncomputable def cyclotronPlus (wc wz : ℝ) : ℝ := (wc + √(wc ^ 2 - 2 * wz ^ 2)) / 2

/-- The magnetron frequency `ω_-`. -/
noncomputable def cyclotronMinus (wc wz : ℝ) : ℝ := (wc - √(wc ^ 2 - 2 * wz ^ 2)) / 2

variable {wc wz : ℝ}

theorem idealTrapMatrix_isSymm (wz : ℝ) : (idealTrapMatrix wz).IsSymm :=
  diagonal_transpose _

/-- The potential solves Laplace's equation: `tr K = 0`. -/
theorem trace_idealTrapMatrix (wz : ℝ) : (idealTrapMatrix wz).trace = 0 := by
  rw [idealTrapMatrix, trace_diagonal, Fin.sum_univ_three]
  simp only [cons_val_zero, cons_val_one, cons_val]
  ring

/-- The trap polynomial factorizes. -/
theorem trapPolynomial_ideal (h : 2 * wz ^ 2 ≤ wc ^ 2) (l : ℝ) :
    trapPolynomial (idealTrapMatrix wz) (axialField wc) l
      = (l - wz ^ 2) * (l - cyclotronPlus wc wz ^ 2) * (l - cyclotronMinus wc wz ^ 2) := by
  have s : √(wc ^ 2 - 2 * wz ^ 2) ^ 2 = wc ^ 2 - 2 * wz ^ 2 := sq_sqrt (by linarith)
  have sum : cyclotronPlus wc wz ^ 2 + cyclotronMinus wc wz ^ 2 = wc ^ 2 - wz ^ 2 := by
    unfold cyclotronPlus cyclotronMinus
    linear_combination (1 / 2 : ℝ) * s
  have prod : cyclotronPlus wc wz ^ 2 * cyclotronMinus wc wz ^ 2 = wz ^ 4 / 4 := by
    have e : cyclotronPlus wc wz * cyclotronMinus wc wz = wz ^ 2 / 2 := by
      unfold cyclotronPlus cyclotronMinus
      linear_combination (-(1 / 4) : ℝ) * s
    rw [← mul_pow, e]
    ring
  have poly : trapPolynomial (idealTrapMatrix wz) (axialField wc) l
      = (l - wz ^ 2) * (l ^ 2 - l * (wc ^ 2 - wz ^ 2) + wz ^ 4 / 4) := by
    simp only [trapPolynomial, idealTrapMatrix, axialField, trace_fin_three, dotProduct,
      mulVec, Fin.sum_univ_three, det_fin_three, diagonal_apply, cons_val_zero,
      cons_val_one, cons_val, Fin.reduceEq, ite_true, ite_false]
    ring
  rw [poly]
  linear_combination (l - wz ^ 2) * l * sum - (l - wz ^ 2) * prod

/-- `ω_+² + ω_-² + ω_z² = ω_c²`. -/
theorem cyclotron_sq_add (h : 2 * wz ^ 2 ≤ wc ^ 2) :
    cyclotronPlus wc wz ^ 2 + cyclotronMinus wc wz ^ 2 + wz ^ 2 = wc ^ 2 := by
  have s : √(wc ^ 2 - 2 * wz ^ 2) ^ 2 = wc ^ 2 - 2 * wz ^ 2 := sq_sqrt (by linarith)
  unfold cyclotronPlus cyclotronMinus
  linear_combination (1 / 2 : ℝ) * s

/-! ### Boundedness of all motions -/

/-- The equations of the ideal trap in components. -/
private theorem components {x v : ℝ → Fin 3 → ℝ}
    (h : IsPenningMotion (idealTrapMatrix wz) (axialField wc) x v) (t : ℝ) :
    (∀ i, HasDerivAt (fun t => x t i) (v t i) t) ∧
      HasDerivAt (fun t => v t 0) (wz ^ 2 / 2 * x t 0 + wc * v t 1) t ∧
      HasDerivAt (fun t => v t 1) (wz ^ 2 / 2 * x t 1 - wc * v t 0) t ∧
      HasDerivAt (fun t => v t 2) (-(wz ^ 2 * x t 2)) t := by
  have d := hasDerivAt_pi.1 (h.hasDerivAt_velocity t)
  refine ⟨hasDerivAt_pi.1 (h.hasDerivAt_position t), (d 0).congr_deriv ?_,
    (d 1).congr_deriv ?_, (d 2).congr_deriv ?_⟩ <;>
    simp [idealTrapMatrix, axialField, mulVec, dotProduct, cross_apply, diagonal_apply] <;> ring

/-- The axial motion is bounded: the axial energy is conserved. -/
private theorem axial_bounded (hz : wz ≠ 0) {z u : ℝ → ℝ} (hz1 : ∀ t, HasDerivAt z (u t) t)
    (hu : ∀ t, HasDerivAt u (-(wz ^ 2 * z t)) t) : ∃ C, ∀ t, |z t| ≤ C := by
  set E := fun t => u t ^ 2 + wz ^ 2 * z t ^ 2 with hE
  have d : ∀ t, HasDerivAt E 0 t := fun t => by
    refine (((hu t).pow 2).add (((hz1 t).pow 2).const_mul (wz ^ 2))).congr_deriv ?_
    push_cast
    ring
  have const : ∀ t, E t = E 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) t 0
  refine ⟨√(E 0 / wz ^ 2), fun t => abs_le_sqrt ?_⟩
  rw [le_div_iff₀ (by positivity), ← const t, hE]
  nlinarith [sq_nonneg (u t)]

/-- A solution of `p' = -iω p` has a constant modulus. -/
private theorem norm_eq_of_rotating {p : ℝ → ℂ} {w : ℝ}
    (h : ∀ t, HasDerivAt p (-(I * w) * p t) t) (t : ℝ) : ‖p t‖ = ‖p 0‖ := by
  have d : ∀ t, HasDerivAt (fun t : ℝ => cexp (I * w * t) * p t) 0 t := fun t => by
    have e : HasDerivAt (fun t : ℝ => I * w * t) (I * w) t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul (I * w)
    refine (e.cexp.mul (h t)).congr_deriv ?_
    ring
  have h1 := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv)
    t 0
  have h2 := congrArg (‖·‖) h1
  have e : ∀ t : ℝ, ‖cexp (I * w * t)‖ = 1 := fun t => by
    rw [mul_assoc, ← ofReal_mul, mul_comm I, norm_exp_ofReal_mul_I]
  simpa only [norm_mul, e, one_mul] using h2

/-- The motion in the plane, `u = x + iy`, solves `u'' + iω_c u' - (ω_z²/2) u = 0`. -/
private theorem radial_bounded (h : 2 * wz ^ 2 < wc ^ 2) {u u' : ℝ → ℂ}
    (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' ((wz : ℂ) ^ 2 / 2 * u t - I * wc * u' t) t) :
    ∃ C, ∀ t, ‖u t‖ ≤ C := by
  set a := cyclotronPlus wc wz with ha
  set b := cyclotronMinus wc wz with hb
  have s : √(wc ^ 2 - 2 * wz ^ 2) ^ 2 = wc ^ 2 - 2 * wz ^ 2 := sq_sqrt (by linarith)
  have sum : a + b = wc := by
    rw [ha, hb, cyclotronPlus, cyclotronMinus]
    ring
  have prod : a * b = wz ^ 2 / 2 := by
    rw [ha, hb, cyclotronPlus, cyclotronMinus]
    linear_combination (-(1 / 4) : ℝ) * s
  have ab : a - b ≠ 0 := by
    have e : a - b = √(wc ^ 2 - 2 * wz ^ 2) := by
      rw [ha, hb, cyclotronPlus, cyclotronMinus]
      ring
    rw [e]
    exact (sqrt_pos.2 (by linarith)).ne'
  have sum' : (a : ℂ) + b = wc := by exact_mod_cast sum
  have prod' : (a : ℂ) * b = (wz : ℂ) ^ 2 / 2 := by exact_mod_cast prod
  -- the two rotating amplitudes
  have mode : ∀ p q : ℝ, (p : ℂ) + q = wc → (p : ℂ) * q = (wz : ℂ) ^ 2 / 2 → ∀ t,
      ‖u' t + I * q * u t‖ = ‖u' 0 + I * q * u 0‖ := by
    intro p q h1 h2 t
    refine norm_eq_of_rotating (p := fun t => u' t + I * q * u t) (w := p) (fun t => ?_) t
    refine ((hu' t).add ((hu t).const_mul (I * q))).congr_deriv ?_
    linear_combination (-(u t)) * h2 + (I * u' t) * h1 + (p : ℂ) * q * u t * I_sq
  have m1 := mode a b sum' prod'
  have m2 := mode b a (by rw [add_comm, sum']) (by rw [mul_comm, prod'])
  refine ⟨(‖u' 0 + I * a * u 0‖ + ‖u' 0 + I * b * u 0‖) / |a - b|, fun t => ?_⟩
  rw [le_div_iff₀ (abs_pos.2 ab), ← m1 t, ← m2 t]
  have e : (u' t + I * a * u t) - (u' t + I * b * u t) = I * ((a - b : ℝ) : ℂ) * u t := by
    push_cast
    ring
  have n := congrArg (‖·‖) e
  simp only [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs] at n
  rw [mul_comm, ← n]
  exact norm_sub_le _ _

/-- A solution of `u'' + iω_c u' - (ω_z²/2) u = 0` gives a real motion in the trap. -/
private theorem isPenningMotion_radial {u u' : ℝ → ℂ} (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu' : ∀ t, HasDerivAt u' ((wz : ℂ) ^ 2 / 2 * u t - I * wc * u' t) t) :
    IsPenningMotion (idealTrapMatrix wz) (axialField wc)
      (fun t => ![(u t).re, (u t).im, 0]) fun t => ![(u' t).re, (u' t).im, 0] := by
  have re : ∀ (f : ℝ → ℂ) (f' : ℂ) (t : ℝ), HasDerivAt f f' t →
      HasDerivAt (fun t => (f t).re) f'.re t := fun f f' t h =>
    reCLM.hasFDerivAt.comp_hasDerivAt t h
  have im : ∀ (f : ℝ → ℂ) (f' : ℂ) (t : ℝ), HasDerivAt f f' t →
      HasDerivAt (fun t => (f t).im) f'.im t := fun f f' t h =>
    imCLM.hasFDerivAt.comp_hasDerivAt t h
  have e : ∀ z z' : ℂ, ((wz : ℂ) ^ 2 / 2 * z - I * wc * z').re
        = wz ^ 2 / 2 * z.re + wc * z'.im ∧
      ((wz : ℂ) ^ 2 / 2 * z - I * wc * z').im = wz ^ 2 / 2 * z.im - wc * z'.re := by
    intro z z'
    have h : (wz : ℂ) ^ 2 / 2 = ((wz ^ 2 / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    simp only [h, sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    constructor <;> ring
  refine ⟨fun t => hasDerivAt_pi.2 fun i => ?_, fun t => hasDerivAt_pi.2 fun i => ?_⟩
  · fin_cases i
    · exact re _ _ t (hu t)
    · exact im _ _ t (hu t)
    · exact hasDerivAt_const t (0 : ℝ)
  · fin_cases i
    · refine ((re _ _ t (hu' t)).congr_deriv ?_)
      rw [(e _ _).1]
      simp [idealTrapMatrix, axialField, mulVec, dotProduct, cross_apply,
        diagonal_apply]
      ring
    · refine ((im _ _ t (hu' t)).congr_deriv ?_)
      rw [(e _ _).2]
      simp [idealTrapMatrix, axialField, mulVec, dotProduct, cross_apply,
        diagonal_apply]
      ring
    · refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
      simp [idealTrapMatrix, axialField, mulVec, dotProduct, cross_apply,
        diagonal_apply]

/-- For a weak magnetic field some solution of the radial equation runs away. -/
private theorem exists_radial_unbounded (h : wc ^ 2 ≤ 2 * wz ^ 2) :
    ∃ u u' : ℝ → ℂ, (∀ t, HasDerivAt u (u' t) t) ∧
      (∀ t, HasDerivAt u' ((wz : ℂ) ^ 2 / 2 * u t - I * wc * u' t) t) ∧
      ∀ C, ∃ t, C < ‖u t‖ := by
  set σ := √(wz ^ 2 / 2 - wc ^ 2 / 4) with hσ
  have σ2 : σ ^ 2 = wz ^ 2 / 2 - wc ^ 2 / 4 := sq_sqrt (by linarith)
  set r : ℂ := σ - I * (wc / 2) with hr
  have root : r ^ 2 = (wz : ℂ) ^ 2 / 2 - I * wc * r := by
    have σ2' : (σ : ℂ) ^ 2 = (wz : ℂ) ^ 2 / 2 - (wc : ℂ) ^ 2 / 4 := by exact_mod_cast σ2
    rw [hr]
    linear_combination σ2' - (wc : ℂ) ^ 2 / 4 * I_sq
  have lin : ∀ t : ℝ, HasDerivAt (fun t : ℝ => r * t) r t := fun t => by
    simpa using (hasDerivAt_id t).ofReal_comp.const_mul r
  have ne : ∀ t : ℝ, ‖cexp (r * t)‖ = Real.exp (σ * t) := fun t => by
    rw [norm_exp]
    congr 1
    simp [hr]
  rcases h.lt_or_eq with h | h
  · have σ0 : 0 < σ := sqrt_pos.2 (by linarith)
    refine ⟨fun t => cexp (r * t), fun t => r * cexp (r * t),
      fun t => (lin t).cexp.congr_deriv (mul_comm _ _), fun t => ?_, fun C => ?_⟩
    · refine ((lin t).cexp.const_mul r).congr_deriv ?_
      linear_combination cexp (r * t) * root
    · refine ⟨max C 0 / σ, ?_⟩
      rw [ne, mul_div_cancel₀ _ σ0.ne']
      linarith [add_one_le_exp (max C 0), le_max_left C 0]
  · have σ0 : σ = 0 := by
      rw [hσ, show wz ^ 2 / 2 - wc ^ 2 / 4 = 0 by rw [h]; ring, sqrt_zero]
    have double : 2 * r = -(I * wc) := by
      rw [hr, σ0, ofReal_zero]
      ring
    have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) * cexp (r * t))
        (cexp (r * t) + r * ((t : ℂ) * cexp (r * t))) t := fun t => by
      refine ((hasDerivAt_id t).ofReal_comp.mul (lin t).cexp).congr_deriv ?_
      simp only [id_eq, ofReal_one]
      ring
    refine ⟨fun t => (t : ℂ) * cexp (r * t),
      fun t => cexp (r * t) + r * ((t : ℂ) * cexp (r * t)), d, fun t => ?_, fun C => ?_⟩
    · refine ((lin t).cexp.add ((d t).const_mul r)).congr_deriv ?_
      linear_combination ((t : ℂ) * cexp (r * t)) * root
        + cexp (r * t) * double
    · refine ⟨max C 0 + 1, ?_⟩
      rw [norm_mul, ne, σ0, zero_mul, Real.exp_zero, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith [le_max_left C 0]

/-- **Stability of the ideal Penning trap**: for `ω_z ≠ 0` all motions are bounded exactly if
`ω_c² > 2ω_z²`. -/
theorem ideal_trap_bounded_iff (hz : wz ≠ 0) :
    (∀ x v : ℝ → Fin 3 → ℝ, IsPenningMotion (idealTrapMatrix wz) (axialField wc) x v →
      ∃ C, ∀ t, ‖x t‖ ≤ C) ↔ 2 * wz ^ 2 < wc ^ 2 := by
  constructor
  · intro bounded
    by_contra h
    obtain ⟨u, u', hu, hu', un⟩ := exists_radial_unbounded (not_lt.1 h)
    obtain ⟨C, hC⟩ := bounded _ _ (isPenningMotion_radial hu hu')
    obtain ⟨t, ht⟩ := un (C + C)
    have h0 : |(u t).re| ≤ C := (norm_le_pi_norm ![(u t).re, (u t).im, 0] 0).trans (hC t)
    have h1 : |(u t).im| ≤ C := (norm_le_pi_norm ![(u t).re, (u t).im, 0] 1).trans (hC t)
    linarith [norm_le_abs_re_add_abs_im (u t)]
  · intro h x v m
    have comp := components m
    obtain ⟨Cz, hCz⟩ := axial_bounded hz (z := fun t => x t 2) (u := fun t => v t 2)
      (fun t => (comp t).1 2) fun t => (comp t).2.2.2
    obtain ⟨Cr, hCr⟩ := radial_bounded h (u := fun t => (x t 0 : ℂ) + x t 1 * I)
      (u' := fun t => (v t 0 : ℂ) + v t 1 * I)
      (fun t => ((comp t).1 0).ofReal_comp.add (((comp t).1 1).ofReal_comp.mul_const I))
      fun t => by
        refine ((comp t).2.1.ofReal_comp.add
          ((comp t).2.2.1.ofReal_comp.mul_const I)).congr_deriv ?_
        push_cast
        linear_combination (wc : ℂ) * v t 1 * I_sq
    refine ⟨max Cz Cr, fun t => ?_⟩
    have h0 : 0 ≤ max Cz Cr := le_max_of_le_left ((abs_nonneg _).trans (hCz t))
    refine (pi_norm_le_iff_of_nonneg h0).2 fun i => ?_
    have re : |x t 0| ≤ Cr := by
      have := (abs_re_le_norm _).trans (hCr t)
      simpa using this
    have im : |x t 1| ≤ Cr := by
      have := (abs_im_le_norm _).trans (hCr t)
      simpa using this
    fin_cases i
    · exact re.trans (le_max_right _ _)
    · exact im.trans (le_max_right _ _)
    · exact (hCz t).trans (le_max_left _ _)

end PhysicsMath.AtomicPhysics.IonTraps
