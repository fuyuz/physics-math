module

public import PhysicsMath.Electromagnetism.ChargesInFields.Motion

/-!
# Fields with an axis of symmetry

The fields of the potential `A = α(t, r², z) (-y, x, 0)`, with `r² = x² + y²`: `B = ∇ × A` and
`E = -∂_t A`. In them the canonical angular momentum `m (x v_y - y v_x) + q α r²` of a charge is
constant, also while the field changes in time.

## Physical assumptions
- The equations of motion of `Motion.lean`.
- The fields are given, with the potential above (no scalar potential, no component of `A` in the
  meridian planes).

Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `axialPotential α`, `axialMagnetic α`, `axialElectric α`

## Main results
- `IsChargeMotion.canonicalAngularMomentum_const`

## References
- J. D. Jackson, *Classical Electrodynamics*, §12.1
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics

namespace PhysicsMath.Electromagnetism.ChargesInFields

variable {q m : ℝ} {α : ℝ → ℝ → ℝ → ℝ} {x v : ℝ → Space}

/-- The vector potential `α(t, r², z) (-y, x, 0)` about the `z`-axis. -/
def axialPotential (α : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (y : Space) : Space :=
  α t (y 0 ^ 2 + y 1 ^ 2) (y 2) • ![-y 1, y 0, 0]

/-- Its magnetic field `∇ × A`. -/
noncomputable def axialMagnetic (α : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (y : Space) : Space :=
  curl (axialPotential α t) y

/-- Its induced electric field `-∂_t A`. -/
noncomputable def axialElectric (α : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (y : Space) : Space :=
  fun i => -deriv (fun s => axialPotential α s y i) t

private theorem hasDerivAt_comp_three (hα : Differentiable ℝ fun p : ℝ × ℝ × ℝ => α p.1 p.2.1 p.2.2)
    {a b c : ℝ → ℝ} {a' b' c' t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hc : HasDerivAt c c' t) :
    let D := fderiv ℝ (fun p : ℝ × ℝ × ℝ => α p.1 p.2.1 p.2.2) (a t, b t, c t)
    HasDerivAt (fun s => α (a s) (b s) (c s))
      (a' * D (1, 0, 0) + b' * D (0, 1, 0) + c' * D (0, 0, 1)) t := by
  intro D
  have h := (hα (a t, b t, c t)).hasFDerivAt.comp_hasDerivAt t (ha.prodMk (hb.prodMk hc))
  refine h.congr_deriv ?_
  have e : (a', b', c') = a' • ((1, 0, 0) : ℝ × ℝ × ℝ) + b' • (0, 1, 0) + c' • (0, 0, 1) := by
    simp
  rw [e, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [D, smul_eq_mul]

/-- The fields in terms of the derivatives `α_t`, `α_s`, `α_z` of `α(t, s, z)`. -/
theorem axialFields_eq (hα : Differentiable ℝ fun p : ℝ × ℝ × ℝ => α p.1 p.2.1 p.2.2)
    (t : ℝ) (y : Space) :
    let D := fderiv ℝ (fun p : ℝ × ℝ × ℝ => α p.1 p.2.1 p.2.2) (t, y 0 ^ 2 + y 1 ^ 2, y 2)
    let s := y 0 ^ 2 + y 1 ^ 2
    axialElectric α t y = D (1, 0, 0) • ![y 1, -y 0, 0] ∧
      axialMagnetic α t y = ![-(D (0, 0, 1) * y 0), -(D (0, 0, 1) * y 1),
        2 * α t s (y 2) + 2 * s * D (0, 1, 0)] := by
  intro D s
  have hp : ∀ i : Fin 3, HasFDerivAt (fun z : Space => z i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) y := fun i =>
    hasFDerivAt_apply i y
  have hA : HasFDerivAt (fun z : Space => α t (z 0 ^ 2 + z 1 ^ 2) (z 2))
      (D.comp ((0 : Space →L[ℝ] ℝ).prod
        (((2 * y 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0
          + (2 * y 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).prod
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)))) y := by
    have h1 := ((hp 0).pow 2).add ((hp 1).pow 2)
    have h2 := (hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (h1.prodMk (hp 2))
    have h3 := (hα (t, y 0 ^ 2 + y 1 ^ 2, y 2)).hasFDerivAt.comp y h2
    refine h3.congr_fderiv (congrArg (D.comp ·) ?_)
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [ContinuousLinearMap.prod_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one]
  have hd : ∀ m : Fin 3, partialDeriv m (fun z : Space => α t (z 0 ^ 2 + z 1 ^ 2) (z 2)) y
      = ![2 * y 0 * D (0, 1, 0), 2 * y 1 * D (0, 1, 0), D (0, 0, 1)] m := by
    intro m
    have key : ∀ a b : ℝ, D (0, a, b) = a * D (0, 1, 0) + b * D (0, 0, 1) := fun a b => by
      have e : ((0, a, b) : ℝ × ℝ × ℝ) = a • (0, 1, 0) + b • (0, 0, 1) := by simp
      rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [partialDeriv, hA.fderiv, ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearMap.prod_apply, _root_.zero_apply]
    rw [key]
    fin_cases m <;> simp
  refine ⟨funext fun i => ?_, ?_⟩
  · have h := hasDerivAt_comp_three hα (hasDerivAt_id' t) (hasDerivAt_const t s)
      (hasDerivAt_const t (y 2))
    have h' : HasDerivAt (fun u => axialPotential α u y i) (D (1, 0, 0) * ![-y 1, y 0, 0] i) t := by
      refine (h.mul_const (![-y 1, y 0, 0] i)).congr_deriv ?_
      simp only [one_mul, zero_mul, add_zero, D, s]
    rw [axialElectric, h'.deriv]
    fin_cases i <;> simp
  · have hc : ∀ (m k : Fin 3), partialDeriv m (fun z => axialPotential α t z k) y
        = ![2 * y 0 * D (0, 1, 0), 2 * y 1 * D (0, 1, 0), D (0, 0, 1)] m * ![-y 1, y 0, 0] k
          + α t s (y 2) * ![-(if m = 1 then 1 else 0), if m = 0 then 1 else 0, 0] k := by
      intro m k
      have hv : ∃ L : Space →L[ℝ] ℝ, HasFDerivAt (fun z : Space => ![-z 1, z 0, 0] k) L y ∧
          L (Pi.single m 1) = ![-(if m = 1 then 1 else 0), if m = 0 then 1 else 0, 0] k := by
        fin_cases k
        · exact ⟨_, (hp 1).neg, by simp [Pi.single_apply, eq_comm]⟩
        · exact ⟨_, hp 0, by simp [Pi.single_apply, eq_comm]⟩
        · exact ⟨0, hasFDerivAt_const (0 : ℝ) y, by simp⟩
      obtain ⟨L, hL, hLm⟩ := hv
      have h : HasFDerivAt (fun z => axialPotential α t z k) _ y := hA.mul hL
      rw [← hd m, partialDeriv, partialDeriv, h.fderiv, hA.fderiv]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hLm, s]
      ring
    funext i
    rw [axialMagnetic, curl]
    fin_cases i <;>
      simp only [hc, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.reduceEq, ↓reduceIte, s] <;>
      ring

/-- **The canonical angular momentum** `m (x v_y - y v_x) + q α r²` is constant in fields with an
axis of symmetry. -/
theorem IsChargeMotion.canonicalAngularMomentum_const (hm : m ≠ 0)
    (hα : Differentiable ℝ fun p : ℝ × ℝ × ℝ => α p.1 p.2.1 p.2.2)
    (h : IsChargeMotion q m (axialElectric α) (axialMagnetic α) x v) (t : ℝ) :
    let L := fun t => m * (x t 0 * v t 1 - x t 1 * v t 0)
      + q * (α t (x t 0 ^ 2 + x t 1 ^ 2) (x t 2) * (x t 0 ^ 2 + x t 1 ^ 2))
    L t = L 0 := by
  intro L
  have hd : ∀ t, HasDerivAt L 0 t := by
    intro t
    have hx := hasDerivAt_pi.1 (h.position t)
    have hv := hasDerivAt_pi.1 (h.hasDerivAt_velocity hm t)
    have hr := ((hx 0).pow 2).add ((hx 1).pow 2)
    have hα' := hasDerivAt_comp_three hα (hasDerivAt_id' t) hr (hx 2)
    have h1 := (((hx 0).mul (hv 1)).sub ((hx 1).mul (hv 0))).const_mul m
    refine (h1.add ((hα'.mul hr).const_mul q)).congr_deriv ?_
    obtain ⟨hE, hB⟩ := axialFields_eq hα t (x t)
    simp only [hE, hB, Pi.smul_apply, Pi.add_apply, smul_eq_mul, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.pow_apply, Nat.add_one_sub_one, pow_one,
      Nat.cast_ofNat, one_mul]
    field_simp
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

end PhysicsMath.Electromagnetism.ChargesInFields
