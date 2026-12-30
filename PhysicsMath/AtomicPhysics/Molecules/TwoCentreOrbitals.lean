module

public import PhysicsMath.AtomicPhysics.Molecules.HydrogenDispersion
public import PhysicsMath.Mathematics.ExponentialCoulomb
public import PhysicsMath.Mathematics.TwoCentreIntegral

/-!
# The integrals of two ground states of hydrogen at different protons

For the ground states `ψ_a`, `ψ_b` of the hydrogen atom at two points at the distance `R`, in
atomic units: the integrals that enter the energy of the molecule ion `H₂⁺`.

## Physical assumptions
The states are those of the hydrogen atom of `QuantumMechanics/Hydrogen/`; no postulate is added.

## Main results
- `integral_orbital_mul_orbital`: the overlap `S = e^{-R}(1 + R + R²/3)`
- `integral_orbital_mul_orbital_div`: `K = e^{-R}(1 + R)`
- `integral_sq_orbital_div`: `J = 1/R - e^{-2R}(1 + 1/R)`
- `integral_orbital_mul_cos`: the integral of the cross term of the kinetic energy, `2K - S`

## Not covered
Only the `1s` orbital of nuclear charge `1`; no screened or excited orbitals.

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §81
-/

@[expose] public section

open MeasureTheory Set Real

namespace PhysicsMath.AtomicPhysics.Molecules

open Mathematics

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- The overlap `S = e^{-R}(1 + R + R²/3)`. -/
noncomputable def overlap (R : ℝ) : ℝ := exp (-R) * (1 + R + R ^ 2 / 3)

/-- The exchange integral `K = e^{-R}(1 + R)`. -/
noncomputable def exchangeIntegral (R : ℝ) : ℝ := exp (-R) * (1 + R)

/-- The Coulomb integral `J = 1/R - e^{-2R}(1 + 1/R)`. -/
noncomputable def coulombIntegral (R : ℝ) : ℝ := 1 / R - exp (-(2 * R)) * (1 + 1 / R)

/-! ### Integrals with one centre -/

theorem atomState_sub_sq (a x : E₃) :
    atomState (x - a) ^ 2 = π⁻¹ * exp (-(2 * ‖x - a‖)) := by
  rw [atomState, mul_pow, inv_pow, sq_sqrt pi_pos.le, ← exp_natCast_mul]
  congr 2
  push_cast
  ring

theorem integral_sq_orbital (a : E₃) :
    Integrable (fun x => atomState (x - a) ^ 2) ∧ ∫ x, atomState (x - a) ^ 2 = 1 := by
  have h : ∀ x : E₃, atomState x ^ 2
      = QuantumMechanics.ManyElectrons.hydrogenicOrbital 1 x ^ 2 := fun x => by
    rw [atomState, QuantumMechanics.ManyElectrons.hydrogenicOrbital]
    congr 2
    · rw [one_pow, one_div, sqrt_inv]
    · rw [one_mul]
  have hv := QuantumMechanics.ManyElectrons.integral_sq_hydrogenicOrbital (ζ := 1) one_pos
  simp only [← h] at hv
  have hi : Integrable fun x : E₃ => atomState x ^ 2 := by
    by_contra hc
    rw [integral_undef hc] at hv
    exact zero_ne_one hv
  exact ⟨hi.comp_sub_right a, by rw [integral_sub_right_eq_self fun x => atomState x ^ 2, hv]⟩

theorem integral_sq_orbital_div_own (a : E₃) :
    Integrable (fun x => atomState (x - a) ^ 2 / ‖x - a‖) ∧
      ∫ x, atomState (x - a) ^ 2 / ‖x - a‖ = 1 := by
  have h : ∀ x : E₃, atomState (x - 0) ^ 2 / ‖x‖ = π⁻¹ * (exp (-(2 * ‖x‖)) / ‖x‖) := fun x => by
    rw [atomState_sub_sq, sub_zero, mul_div_assoc]
  simp only [sub_zero] at h
  have hi : Integrable fun x : E₃ => atomState x ^ 2 / ‖x‖ := by
    simp only [h]
    exact (integrable_exp_neg_div_norm two_pos).const_mul _
  have hv : ∫ x : E₃, atomState x ^ 2 / ‖x‖ = 1 := by
    simp only [h]
    rw [integral_const_mul, integral_exp_neg_div_norm two_pos]
    have := pi_ne_zero
    field_simp
    ring
  exact ⟨hi.comp_sub_right a,
    by rw [integral_sub_right_eq_self fun x => atomState x ^ 2 / ‖x‖, hv]⟩

/-! ### Integrals with two centres -/

/-- `∫_R^∞ (c₀ + c₁ u + c₂ u²) e^{-u} du`. -/
private theorem integral_Ioi_quadratic_mul_exp (R c₀ c₁ c₂ : ℝ) :
    ∫ u in Ioi R, (c₀ + c₁ * u + c₂ * u ^ 2) * exp (-u)
      = exp (-R) * (c₀ + c₁ * (R + 1) + c₂ * (R ^ 2 + 2 * R + 2)) := by
  have h := (measurePreserving_add_right volume R).setIntegral_preimage_emb
    (MeasurableEquiv.addRight R).measurableEmbedding
    (fun u => (c₀ + c₁ * u + c₂ * u ^ 2) * exp (-u)) (Ioi R)
  rw [preimage_add_const_Ioi, sub_self] at h
  have e : ∀ t : ℝ, (c₀ + c₁ * (t + R) + c₂ * (t + R) ^ 2) * exp (-(t + R))
      = exp (-R) * ((c₀ + c₁ * R + c₂ * R ^ 2) * (t ^ 0 * exp (-(1 * t)))
        + (c₁ + 2 * c₂ * R) * (t ^ 1 * exp (-(1 * t))) + c₂ * (t ^ 2 * exp (-(1 * t)))) := by
    intro t
    rw [neg_add, exp_add, one_mul]
    ring
  have hi := fun n => integrableOn_pow_mul_exp_neg one_pos n
  have i0 := (hi 0).const_mul (c₀ + c₁ * R + c₂ * R ^ 2)
  have i1 := (hi 1).const_mul (c₁ + 2 * c₂ * R)
  have i2 := (hi 2).const_mul c₂
  have i01 : IntegrableOn (fun t : ℝ => (c₀ + c₁ * R + c₂ * R ^ 2) * (t ^ 0 * exp (-(1 * t)))
      + (c₁ + 2 * c₂ * R) * (t ^ 1 * exp (-(1 * t)))) (Ioi 0) := i0.add i1
  rw [← h]
  simp only [e]
  rw [integral_const_mul, integral_add i01 i2, integral_add i0 i1, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_Ioi_pow_mul_exp_neg one_pos,
    integral_Ioi_pow_mul_exp_neg one_pos, integral_Ioi_pow_mul_exp_neg one_pos]
  norm_num [Nat.factorial]
  ring

private theorem integrableOn_elliptic {R : ℝ} (hR : 0 ≤ R) (n : ℕ) {g : ℝ → ℝ}
    (hg : Continuous g) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 ^ n * exp (-p.1) * g p.2) (Ioi R ×ˢ Ioo (-R) R) := by
  have h1 : IntegrableOn (fun u : ℝ => u ^ n * exp (-u)) (Ioi R) := by
    have h := integrableOn_pow_mul_exp_neg one_pos n
    simp only [one_mul] at h
    exact h.mono_set (Ioi_subset_Ioi hR)
  have h2 : IntegrableOn g (Ioo (-R) R) :=
    (hg.integrableOn_Icc (a := -R) (b := R)).mono_set Ioo_subset_Icc_self
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact h1.mul_prod h2

/-- The two-centre integral for a function with `(u² - v²) F = Σ uⁿ e^{-u} g_n(v)`: the value is
given by the inner integrals. -/
private theorem two_centre_value {a b : E₃} (hab : a ≠ b) {F : ℝ → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F))
    (h0 : ∀ r s, |r - s| ≤ ‖b - a‖ → ‖b - a‖ ≤ r + s → 0 ≤ F r s)
    {g₀ g₁ g₂ : ℝ → ℝ} (hg₀ : Continuous g₀) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (he : ∀ u ∈ Ioi ‖b - a‖, ∀ v ∈ Ioo (-‖b - a‖) ‖b - a‖,
      (u ^ 2 - v ^ 2) * F ((u + v) / 2) ((u - v) / 2)
        = exp (-u) * (g₀ v + u * g₁ v + u ^ 2 * g₂ v))
    {c₀ c₁ c₂ : ℝ}
    (hv : ∀ u : ℝ, ∫ v in (-‖b - a‖)..‖b - a‖, (g₀ v + u * g₁ v + u ^ 2 * g₂ v)
      = c₀ + c₁ * u + c₂ * u ^ 2) :
    Integrable (fun x => F ‖x - a‖ ‖x - b‖) ∧
      ∫ x, F ‖x - a‖ ‖x - b‖ = π / (4 * ‖b - a‖) * (exp (-‖b - a‖)
        * (c₀ + c₁ * (‖b - a‖ + 1) + c₂ * (‖b - a‖ ^ 2 + 2 * ‖b - a‖ + 2))) := by
  set R := ‖b - a‖ with hRdef
  have hR : 0 ≤ R := norm_nonneg _
  have hint : IntegrableOn (fun p : ℝ × ℝ => (p.1 ^ 2 - p.2 ^ 2)
      * F ((p.1 + p.2) / 2) ((p.1 - p.2) / 2)) (Ioi R ×ˢ Ioo (-R) R) := by
    have h := ((integrableOn_elliptic hR 0 hg₀).add (integrableOn_elliptic hR 1 hg₁)).add
      (integrableOn_elliptic hR 2 hg₂)
    refine h.congr_fun (fun p hp => ?_) (measurableSet_Ioi.prod measurableSet_Ioo)
    rw [he _ hp.1 _ hp.2]
    simp only [Pi.add_apply]
    ring
  obtain ⟨hi, hval⟩ := integral_two_centre hab hF h0 hint
  refine ⟨hi, ?_⟩
  rw [hval, ← integral_Ioi_quadratic_mul_exp R c₀ c₁ c₂]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  rw [setIntegral_congr_fun measurableSet_Ioo (he u hu), integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith), hv, mul_comm]

variable {a b : E₃}

theorem atomState_mul (x : E₃) :
    atomState (x - a) * atomState (x - b) = π⁻¹ * exp (-(‖x - a‖ + ‖x - b‖)) := by
  rw [atomState, atomState, neg_add, exp_add]
  have h : (√π)⁻¹ * (√π)⁻¹ = π⁻¹ := by rw [← mul_inv, mul_self_sqrt pi_pos.le]
  rw [← h]
  ring

/-- **The overlap** `∫ ψ_a ψ_b = e^{-R}(1 + R + R²/3)`. -/
theorem integral_orbital_mul_orbital (hab : a ≠ b) :
    Integrable (fun x => atomState (x - a) * atomState (x - b)) ∧
      ∫ x, atomState (x - a) * atomState (x - b) = overlap ‖b - a‖ := by
  have hR : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  set R := ‖b - a‖ with hRdef
  simp only [atomState_mul]
  have h := two_centre_value hab (F := fun r s => π⁻¹ * exp (-(r + s)))
    (by fun_prop) (fun r s _ _ => by positivity)
    (g₀ := fun v => -(π⁻¹ * v ^ 2)) (g₁ := fun _ => 0) (g₂ := fun _ => π⁻¹)
    (by fun_prop) continuous_const continuous_const
    (c₀ := -(π⁻¹ * (2 * R ^ 3 / 3))) (c₁ := 0) (c₂ := π⁻¹ * (2 * R))
    (fun u _ v _ => by
      rw [show (u + v) / 2 + (u - v) / 2 = u by ring]
      ring)
    (fun u => by
      rw [← hRdef]
      have e : ∀ v : ℝ, -(π⁻¹ * v ^ 2) + u * 0 + u ^ 2 * π⁻¹
          = u ^ 2 * π⁻¹ - π⁻¹ * v ^ 2 := fun v => by ring
      simp only [e]
      rw [intervalIntegral.integral_sub (by exact intervalIntegrable_const)
        (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow,
        smul_eq_mul]
      push_cast
      ring)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← hRdef, overlap]
  have := pi_ne_zero
  have := hR.ne'
  field_simp
  ring

/-- **The exchange integral** `∫ ψ_a ψ_b / r_a = e^{-R}(1 + R)`. -/
theorem integral_orbital_mul_orbital_div (hab : a ≠ b) :
    Integrable (fun x => atomState (x - a) * atomState (x - b) / ‖x - a‖) ∧
      ∫ x, atomState (x - a) * atomState (x - b) / ‖x - a‖ = exchangeIntegral ‖b - a‖ := by
  have hR : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  set R := ‖b - a‖ with hRdef
  simp only [atomState_mul]
  have h := two_centre_value hab (F := fun r s => π⁻¹ * exp (-(r + s)) / r)
    (by fun_prop) (fun r s h1 h2 => by
      have : 0 ≤ r := by
        rw [← hRdef] at h1 h2
        have := (abs_le.1 h1).1
        linarith
      positivity)
    (g₀ := fun v => -(2 * π⁻¹ * v)) (g₁ := fun _ => 2 * π⁻¹) (g₂ := fun _ => 0)
    (by fun_prop) continuous_const continuous_const
    (c₀ := 0) (c₁ := 4 * π⁻¹ * R) (c₂ := 0)
    (fun u hu v hv => by
      have : u + v ≠ 0 := by
        have h1 : R < u := hu
        have h2 := hv.1
        rw [← hRdef] at h2
        exact (by linarith : (0 : ℝ) < u + v).ne'
      rw [show (u + v) / 2 + (u - v) / 2 = u by ring]
      field_simp
      ring)
    (fun u => by
      rw [← hRdef]
      have e : ∀ v : ℝ, -(2 * π⁻¹ * v) + u * (2 * π⁻¹) + u ^ 2 * 0
          = u * (2 * π⁻¹) - 2 * π⁻¹ * v := fun v => by ring
      simp only [e]
      rw [intervalIntegral.integral_sub (by exact intervalIntegrable_const)
        (by exact Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
        smul_eq_mul]
      ring)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← hRdef, exchangeIntegral]
  have := pi_ne_zero
  have := hR.ne'
  field_simp
  ring

/-- **The Coulomb integral** `∫ ψ_a² / r_b = 1/R - e^{-2R}(1 + 1/R)`. -/
theorem integral_sq_orbital_div (hab : a ≠ b) :
    Integrable (fun x => atomState (x - a) ^ 2 / ‖x - b‖) ∧
      ∫ x, atomState (x - a) ^ 2 / ‖x - b‖ = coulombIntegral ‖b - a‖ := by
  have hR : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  set R := ‖b - a‖ with hRdef
  simp only [atomState_sub_sq]
  have h := two_centre_value hab (F := fun r s => π⁻¹ * exp (-(2 * r)) / s)
    (by fun_prop) (fun r s h1 h2 => by
      have : 0 ≤ s := by
        rw [← hRdef] at h1 h2
        have := (abs_le.1 h1).2
        linarith
      positivity)
    (g₀ := fun v => 2 * π⁻¹ * (v * exp (-v))) (g₁ := fun v => 2 * π⁻¹ * exp (-v))
    (g₂ := fun _ => 0) (by fun_prop) (by fun_prop) continuous_const
    (c₀ := 2 * π⁻¹ * (-((R + 1) * exp (-R)) + (1 - R) * exp R))
    (c₁ := 2 * π⁻¹ * (exp R - exp (-R))) (c₂ := 0)
    (fun u hu v hv => by
      have : u - v ≠ 0 := by
        have h1 : R < u := hu
        have h2 := hv.2
        rw [← hRdef] at h2
        exact (by linarith : (0 : ℝ) < u - v).ne'
      rw [show 2 * ((u + v) / 2) = u + v by ring, neg_add, exp_add]
      field_simp
      ring)
    (fun u => by
      rw [← hRdef]
      have hd : ∀ v : ℝ, HasDerivAt (fun v => -(2 * π⁻¹ * ((v + 1 + u) * exp (-v))))
          (2 * π⁻¹ * (v * exp (-v)) + u * (2 * π⁻¹ * exp (-v)) + u ^ 2 * 0) v := by
        intro v
        have h := (((((hasDerivAt_id v).add_const 1).add_const u).mul
          (hasDerivAt_neg v).exp).const_mul (2 * π⁻¹)).neg
        refine h.congr_deriv ?_
        simp only [id_eq]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
        (Continuous.intervalIntegrable (by fun_prop) _ _), neg_neg]
      ring)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← hRdef, coulombIntegral]
  have := pi_ne_zero
  have := hR.ne'
  have h1 : exp (-R) * exp R = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h2 : exp (-(2 * R)) = exp (-R) * exp (-R) := by
    rw [← exp_add]
    congr 1
    ring
  rw [h2]
  field_simp
  linear_combination (4 : ℝ) * h1

/-- `∫ ψ_a ψ_b cos θ` for the angle `θ` between `x - a` and `x - b`: it is `2K - S`. -/
theorem integral_orbital_mul_cos (hab : a ≠ b) :
    Integrable (fun x => atomState (x - a) * atomState (x - b)
        * ((‖x - a‖ ^ 2 + ‖x - b‖ ^ 2 - ‖b - a‖ ^ 2) / (2 * ‖x - a‖ * ‖x - b‖))) ∧
      ∫ x, atomState (x - a) * atomState (x - b)
          * ((‖x - a‖ ^ 2 + ‖x - b‖ ^ 2 - ‖b - a‖ ^ 2) / (2 * ‖x - a‖ * ‖x - b‖))
        = 2 * exchangeIntegral ‖b - a‖ - overlap ‖b - a‖ := by
  have hR : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
  set R := ‖b - a‖ with hRdef
  have h := two_centre_value hab
    (F := fun r s => π⁻¹ * exp (-(r + s)) * ((R ^ 2 - (r - s) ^ 2) / (2 * r * s)))
    (by fun_prop) (fun r s h1 h2 => by
      rw [← hRdef] at h1 h2
      have h3 := abs_le.1 h1
      have hr : 0 ≤ r := by linarith [h3.1]
      have hs : 0 ≤ s := by linarith [h3.2]
      have : 0 ≤ R ^ 2 - (r - s) ^ 2 := by
        have := sq_le_sq' h3.1 h3.2
        linarith
      positivity)
    (g₀ := fun v => 2 * π⁻¹ * (R ^ 2 - v ^ 2)) (g₁ := fun _ => 0) (g₂ := fun _ => 0)
    (by fun_prop) continuous_const continuous_const
    (c₀ := 2 * π⁻¹ * (4 * R ^ 3 / 3)) (c₁ := 0) (c₂ := 0)
    (fun u hu v hv => by
      have h1 : R < u := hu
      have h2 := hv.1
      have h3 := hv.2
      rw [← hRdef] at h2 h3
      have : u + v ≠ 0 := (by linarith : (0 : ℝ) < u + v).ne'
      have : u - v ≠ 0 := (by linarith : (0 : ℝ) < u - v).ne'
      rw [show (u + v) / 2 + (u - v) / 2 = u by ring,
        show (u + v) / 2 - (u - v) / 2 = v by ring]
      field_simp
      ring)
    (fun u => by
      rw [← hRdef]
      simp only [mul_zero, add_zero]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, integral_pow, smul_eq_mul]
      push_cast
      ring)
  obtain ⟨hS, vS⟩ := integral_orbital_mul_orbital hab
  have ea : ∀ᵐ x : E₃, x ≠ a := volume.ae_ne a
  have eb : ∀ᵐ x : E₃, x ≠ b := volume.ae_ne b
  have e : (fun x => atomState (x - a) * atomState (x - b)
      * ((‖x - a‖ ^ 2 + ‖x - b‖ ^ 2 - R ^ 2) / (2 * ‖x - a‖ * ‖x - b‖)))
      =ᵐ[volume] fun x => atomState (x - a) * atomState (x - b)
        - π⁻¹ * exp (-(‖x - a‖ + ‖x - b‖))
          * ((R ^ 2 - (‖x - a‖ - ‖x - b‖) ^ 2) / (2 * ‖x - a‖ * ‖x - b‖)) := by
    filter_upwards [ea, eb] with x h1 h2
    have := norm_ne_zero_iff.2 (sub_ne_zero.2 h1)
    have := norm_ne_zero_iff.2 (sub_ne_zero.2 h2)
    rw [atomState_mul]
    field_simp
    ring
  refine ⟨(hS.sub h.1).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_sub hS h.1, vS, h.2, ← hRdef, overlap, exchangeIntegral]
  have := pi_ne_zero
  have := hR.ne'
  field_simp
  ring

end PhysicsMath.AtomicPhysics.Molecules
