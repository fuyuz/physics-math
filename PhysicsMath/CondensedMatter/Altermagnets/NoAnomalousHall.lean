module

public import PhysicsMath.CondensedMatter.ChernInsulators.TwoBand

/-!
# No anomalous Hall effect without spin-orbit coupling

In a collinear magnet without spin-orbit coupling each spin has real hoppings, so the projection
on a band of that spin obeys `P(-k) = U P(k)ᵀ U†` with a unitary `U`. Then its Berry curvature is
odd in `k`. Hence the integral of the curvature over the zone with an even occupation `f(k)`, which
is the intrinsic anomalous Hall conductivity, vanishes, and so does the Chern number. This holds
for altermagnets although their bands are split by the spin; the anomalous Hall effect measured
in such materials needs spin-orbit coupling.

## Physical assumptions
Inputs that describe the system: the projection `P(k)` on the band (or group of bands) of one spin,
with the relation above that expresses the reality of the hoppings; the occupation `f`.

## Main results
- `berryCurvature_neg_of_real`: **the curvature is odd**
- `integral_mul_berryCurvature_eq_zero`: **the curvature integrates to zero with an even
  occupation**
- `chernNumber_eq_zero_of_real`
- `lowerBand_neg_of_real`: the two-band models with `d₁`, `d₃` even and `d₂` odd have the relation

## Not covered
Spin-orbit coupling, noncollinear order, extrinsic (scattering) contributions.

## References
- L. Šmejkal, R. González-Hernández, T. Jungwirth, J. Sinova, *Crystal time-reversal symmetry
  breaking and spontaneous Hall effect in collinear antiferromagnets*, Sci. Adv. **6**, eaaz8809
  (2020)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Altermagnets

open Matrix Complex
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ChernInsulators
open scoped Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ℝ × ℝ → Matrix ι ι ℂ}

omit [DecidableEq ι] in
private theorem matrixDeriv_conj_transpose (A B : Matrix ι ι ℂ) {k : ℝ × ℝ}
    (hP : ∀ i j, DifferentiableAt ℝ (fun q => P q i j) k) (e : ℝ × ℝ) :
    matrixDeriv e (fun q => A * (P q)ᵀ * B) k = A * (matrixDeriv e P k)ᵀ * B := by
  ext i j
  have h : HasFDerivAt (fun q => ∑ b, (∑ a, A i a * P q b a) * B b j)
      (∑ b, B b j • ∑ a, A i a • fderiv ℝ (fun q => P q b a) k) k :=
    HasFDerivAt.fun_sum fun b _ =>
      (HasFDerivAt.fun_sum fun a _ => (hP b a).hasFDerivAt.const_mul (A i a)).mul_const (B b j)
  have e' : (fun q => (A * (P q)ᵀ * B) i j)
      = fun q => ∑ b, (∑ a, A i a * P q b a) * B b j := rfl
  rw [matrixDeriv_apply, e', h.fderiv]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.transpose_apply, matrixDeriv_apply]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

omit [Fintype ι] [DecidableEq ι] in
private theorem matrixDeriv_comp_neg (e k : ℝ × ℝ) :
    matrixDeriv e (fun q => P (-q)) k = -matrixDeriv e P (-k) := by
  ext i j
  have h : fderiv ℝ ((fun q => P q i j) ∘ ContinuousLinearEquiv.neg ℝ) k
      = (fderiv ℝ (fun q => P q i j) (-k)).comp
        (ContinuousLinearEquiv.neg ℝ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)).toContinuousLinearMap :=
    (ContinuousLinearEquiv.neg ℝ).comp_right_fderiv
  rw [matrixDeriv_apply, Matrix.neg_apply, matrixDeriv_apply,
    show (fun q => P (-q) i j) = (fun q => P q i j) ∘ ContinuousLinearEquiv.neg ℝ from rfl, h]
  simp

/-- **The Berry curvature of a band with real hoppings is odd**: `F(-k) = -F(k)`. -/
theorem berryCurvature_neg_of_real (U : unitaryGroup ι ℂ)
    (h : ∀ k, P (-k) = (U : Matrix ι ι ℂ) * (P k)ᵀ * star (U : Matrix ι ι ℂ))
    (hP : ∀ k i j, DifferentiableAt ℝ (fun q => P q i j) k) (k : ℝ × ℝ) :
    berryCurvature P (-k) = -berryCurvature P k := by
  set V : Matrix ι ι ℂ := (U : Matrix ι ι ℂ)
  have hV : star V * V = 1 := Unitary.coe_star_mul_self U
  have der : ∀ e, matrixDeriv e P (-k) = -(V * (matrixDeriv e P k)ᵀ * star V) := by
    intro e
    have h1 := matrixDeriv_comp_neg (P := P) e k
    rw [show (fun q => P (-q)) = fun q => V * (P q)ᵀ * star V from funext h,
      matrixDeriv_conj_transpose V (star V) (hP k)] at h1
    rw [h1, neg_neg]
  have mul : ∀ X Y : Matrix ι ι ℂ, V * X * star V * (V * Y * star V) = V * (X * Y) * star V := by
    intro X Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star V) V, hV, Matrix.one_mul]
  have tr : ∀ X : Matrix ι ι ℂ, (V * X * star V).trace = X.trace := by
    intro X
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  rw [berryCurvature, berryCurvature, projectionCurvature, projectionCurvature, h, der, der]
  simp only [neg_mul_neg, mul, ← Matrix.sub_mul, ← Matrix.mul_sub, tr]
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_sub,
    ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm, ← Matrix.trace_neg,
    ← Matrix.mul_neg, neg_sub]

/-- **The curvature integrates to zero with an even occupation**: over the Brillouin zone
`[0, 2π]²`, for an occupation `f` with `f(-k) = f(k)` and the periods `2π`. -/
theorem integral_mul_berryCurvature_eq_zero (U : unitaryGroup ι ℂ)
    (h : ∀ k, P (-k) = (U : Matrix ι ι ℂ) * (P k)ᵀ * star (U : Matrix ι ι ℂ))
    (hP : IsBand P) {f : ℝ × ℝ → ℂ} (even : ∀ k, f (-k) = f k)
    (p1 : Function.Periodic f (2 * π, 0)) (p2 : Function.Periodic f (0, 2 * π)) :
    ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, f (x, y) * berryCurvature P (x, y) = 0 := by
  have hd : ∀ k i j, DifferentiableAt ℝ (fun q => P q i j) k := fun k i j =>
    (hP.smooth k).differentiableAt two_ne_zero i j
  set g : ℝ × ℝ → ℂ := fun k => f k * berryCurvature P k with hg
  have refl : ∀ x y : ℝ, g (2 * π - x, 2 * π - y) = -g (x, y) := by
    intro x y
    have e : ((2 * π - x, 2 * π - y) : ℝ × ℝ) = -(x, y) + (2 * π, 0) + (0, 2 * π) := by
      ext <;> simp [sub_eq_neg_add]
    have per : ∀ v : ℝ × ℝ, P (v + (2 * π, 0) + (0, 2 * π)) = P v := fun v => by
      rw [hP.periodic_snd, hP.periodic_fst]
    have curv : berryCurvature P (-(x, y) + (2 * π, 0) + (0, 2 * π))
        = berryCurvature P (-(x, y)) := by
      have t : (fun q => P (q + ((2 * π, 0) + (0, 2 * π)))) = P :=
        funext fun q => by rw [← add_assoc, per]
      have d : ∀ e' v, matrixDeriv e' P (v + ((2 * π, 0) + (0, 2 * π))) = matrixDeriv e' P v := by
        intro e' v
        ext i j
        have := fderiv_comp_add_right (𝕜 := ℝ) (f := fun q => P q i j) (x := v)
          ((2 * π, 0) + (0, 2 * π))
        rw [show (fun q => P (q + ((2 * π, 0) + (0, 2 * π))) i j) = fun q => P q i j from
          funext fun q => by rw [congrFun t q]] at this
        rw [matrixDeriv_apply, matrixDeriv_apply, ← this]
      rw [add_assoc]
      simp only [berryCurvature, projectionCurvature, d]
      rw [← add_assoc, per]
    simp only [hg]
    rw [e, curv, p2, p1, even, berryCurvature_neg_of_real U h hd, mul_neg]
  have key : ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, g (x, y)
      = -∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, g (x, y) := by
    have hx := intervalIntegral.integral_comp_sub_left
      (a := 0) (b := 2 * π) (fun x => ∫ y in (0 : ℝ)..2 * π, g (x, y)) (2 * π)
    rw [sub_self, sub_zero] at hx
    conv_lhs => rw [← hx]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hy := intervalIntegral.integral_comp_sub_left
      (a := 0) (b := 2 * π) (fun y => g (2 * π - x, y)) (2 * π)
    rw [sub_self, sub_zero] at hy
    rw [← hy, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun y _ => refl x y
  exact self_eq_neg.1 key

/-- **The Chern number of a band of one spin vanishes.** -/
theorem chernNumber_eq_zero_of_real (U : unitaryGroup ι ℂ)
    (h : ∀ k, P (-k) = (U : Matrix ι ι ℂ) * (P k)ᵀ * star (U : Matrix ι ι ℂ))
    (hP : IsBand P) : chernNumber P = 0 := by
  have e := integral_mul_berryCurvature_eq_zero U h hP (f := fun _ => 1) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  simp only [one_mul] at e
  rw [chernNumber_eq_integral, e, mul_zero]

/-- A two-band model with real hoppings, `d₁` and `d₃` even and `d₂` odd in `k`, has a lower band
with `P(-k) = P(k)ᵀ`. -/
theorem lowerBand_neg_of_real {d : ℝ × ℝ → Fin 3 → ℝ}
    (h : ∀ k, d (-k) = ![d k 0, -d k 1, d k 2]) (k : ℝ × ℝ) :
    lowerBand d (-k) = (lowerBand d k)ᵀ := by
  have hn : dNorm d (-k) = dNorm d k := by
    rw [dNorm, dNorm, h]
    simp [Fin.sum_univ_three]
  have hu : unitVector d (-k) = ![unitVector d k 0, -unitVector d k 1, unitVector d k 2] := by
    funext j
    rw [unitVector, hn, h]
    fin_cases j <;> simp [unitVector, neg_div]
  rw [lowerBand, lowerBand, hu, sigmaDot_eq_of, sigmaDot_eq_of]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [sub_eq_add_neg] <;> ring

end PhysicsMath.CondensedMatter.Altermagnets
