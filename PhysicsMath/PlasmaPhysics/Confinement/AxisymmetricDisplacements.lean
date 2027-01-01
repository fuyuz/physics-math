module

public import PhysicsMath.PlasmaPhysics.Confinement.EnergyPrinciple
public import PhysicsMath.PlasmaPhysics.Confinement.Pinches

/-!
# Axisymmetric displacements of a pinch without axial field

A straight pinch without axial field, `B_θ = r f(r²)`, `p = P(r²)`, and the axisymmetric (`m = 0`)
displacements of it. With `s = r²`, `ξ = (x α - y β, y α + x β, ζ)` where `α`, `β`, `ζ` depend on
`s` and `z`, and `D = ∇·ξ`, the density of the potential energy is
`(γP + s f²) D² - 4 s f² α D - 4 s² f f' α²`, that is a square plus
`4 s α² (P' + γP f²/(γP + s f²))`. The swirl `β` drops out.

## Physical assumptions
Those of the force operator (`EnergyPrinciple.lean`) about the equilibria of `Pinches.lean` with no
axial field.

## Main definitions
- `axisymmetricDisplacement α β ζ`

## Main results
- `vecDiv_axisymmetric`, `energyDensity_axisymmetric`, `energy_square_add`
- `potentialEnergy_axisymmetric_nonneg`: **stability** where `P' + γP f²/(γP + s f²) ≥ 0`

## References
- I. B. Bernstein, E. A. Frieman, M. D. Kruskal, R. M. Kulsrud, *An energy principle for
  hydromagnetic stability problems*, Proc. R. Soc. Lond. A **244**, 17 (1958)
-/

@[expose] public section

open Matrix MeasureTheory PhysicsMath.Mathematics
open scoped ContDiff

namespace PhysicsMath.PlasmaPhysics

/-- An **axisymmetric displacement** `ξ_r = r α`, `ξ_θ = r β`, `ξ_z = ζ`, with `α`, `β`, `ζ`
functions of `s = r²` and `z`. -/
def axisymmetricDisplacement (α β ζ : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * α (radSq x) (x 2) - x 1 * β (radSq x) (x 2),
    x 1 * α (radSq x) (x 2) + x 0 * β (radSq x) (x 2), ζ (radSq x) (x 2)]

variable {α β ζ : ℝ → ℝ → ℝ} {f P : ℝ → ℝ} {γ : ℝ} {x : Fin 3 → ℝ} {n : ℕ∞ω}

private theorem contDiff_profile (h : ContDiff ℝ n (Function.uncurry α)) :
    ContDiff ℝ n fun x : Fin 3 → ℝ => α (radSq x) (x 2) :=
  h.comp (contDiff_radSq.prodMk (contDiff_pi.1 contDiff_id 2))

theorem contDiff_axisymmetricDisplacement (hα : ContDiff ℝ n (Function.uncurry α))
    (hβ : ContDiff ℝ n (Function.uncurry β)) (hζ : ContDiff ℝ n (Function.uncurry ζ)) :
    ContDiff ℝ n (axisymmetricDisplacement α β ζ) := by
  refine contDiff_pi.2 fun i => ?_
  have hx : ∀ i : Fin 3, ContDiff ℝ n fun x : Fin 3 → ℝ => x i := contDiff_pi.1 contDiff_id
  fin_cases i
  · exact ((hx 0).mul (contDiff_profile hα)).sub ((hx 1).mul (contDiff_profile hβ))
  · exact ((hx 1).mul (contDiff_profile hα)).add ((hx 0).mul (contDiff_profile hβ))
  · exact contDiff_profile hζ

private theorem partialDeriv_profile (h : Differentiable ℝ (Function.uncurry α)) (i : Fin 3)
    (x : Fin 3 → ℝ) :
    partialDeriv i (fun y => α (radSq y) (y 2)) x
      = deriv (fun s => α s (x 2)) (radSq x) * ![2 * x 0, 2 * x 1, 0] i
        + deriv (α (radSq x)) (x 2) * ![0, 0, 1] i := by
  set L := fderiv ℝ (Function.uncurry α) (radSq x, x 2) with hL
  have hu := (h (radSq x, x 2)).hasFDerivAt
  have h1 : deriv (fun s => α s (x 2)) (radSq x) = L (1, 0) :=
    (hu.comp_hasDerivAt (f := fun s : ℝ => (s, x 2)) (radSq x)
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).deriv
  have h2 : deriv (α (radSq x)) (x 2) = L (0, 1) :=
    (hu.comp_hasDerivAt (f := fun z : ℝ => (radSq x, z)) (x 2)
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).deriv
  have hs : HasFDerivAt radSq _ x :=
    ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x).pow 2).add
      ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x).pow 2)
  have hc := hu.comp x (hs.prodMk (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x))
  have e : fderiv ℝ (fun y => α (radSq y) (y 2)) x = _ := hc.fderiv
  have key : ∀ a b : ℝ, L (a, b) = a * L (1, 0) + b * L (0, 1) := by
    intro a b
    rw [show (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) by simp, map_add,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [partialDeriv, e, h1, h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ← hL, key]
  fin_cases i <;> simp [mul_comm]

/-- The divergence of an axisymmetric displacement. -/
theorem vecDiv_axisymmetric (hα : Differentiable ℝ (Function.uncurry α))
    (hβ : Differentiable ℝ (Function.uncurry β)) (hζ : Differentiable ℝ (Function.uncurry ζ))
    (x : Fin 3 → ℝ) :
    vecDiv (axisymmetricDisplacement α β ζ) x
      = 2 * α (radSq x) (x 2) + 2 * radSq x * deriv (fun s => α s (x 2)) (radSq x)
        + deriv (ζ (radSq x)) (x 2) := by
  have hc : ∀ {a : ℝ → ℝ → ℝ}, Differentiable ℝ (Function.uncurry a) →
      DifferentiableAt ℝ (fun y => a (radSq y) (y 2)) x := fun ha =>
    (ha _).comp x (((contDiff_radSq (n := 1)).differentiable one_ne_zero x).prodMk
      (differentiableAt_apply 2 x))
  have hx : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : Fin 3 → ℝ => y i) x :=
    fun i => differentiableAt_apply i x
  have h0 : (fun y => axisymmetricDisplacement α β ζ y 0)
      = fun y => y 0 * α (radSq y) (y 2) - y 1 * β (radSq y) (y 2) := rfl
  have h1 : (fun y => axisymmetricDisplacement α β ζ y 1)
      = fun y => y 1 * α (radSq y) (y 2) + y 0 * β (radSq y) (y 2) := rfl
  have h2 : (fun y => axisymmetricDisplacement α β ζ y 2) = fun y => ζ (radSq y) (y 2) := rfl
  have hm : ∀ {a : ℝ → ℝ → ℝ}, Differentiable ℝ (Function.uncurry a) → ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun y => y j * a (radSq y) (y 2)) x :=
    fun ha _ j => (hx j).mul (hc ha)
  have hpm : ∀ {a : ℝ → ℝ → ℝ}, Differentiable ℝ (Function.uncurry a) → ∀ i j : Fin 3,
      partialDeriv i (fun y => y j * a (radSq y) (y 2)) x
        = (if i = j then 1 else 0) * a (radSq x) (x 2)
          + x j * (deriv (fun s => a s (x 2)) (radSq x) * ![2 * x 0, 2 * x 1, 0] i
            + deriv (a (radSq x)) (x 2) * ![0, 0, 1] i) := by
    intro a ha i j
    rw [partialDeriv_mul (f := fun y : Fin 3 → ℝ => y j) (hx j) (hc ha),
      partialDeriv_coordinate, partialDeriv_profile ha]
  rw [vecDiv, Fin.sum_univ_three, h0, h1, h2,
    partialDeriv_sub (hm hα 0 0) (hm hβ 0 1), partialDeriv_add (hm hα 1 1) (hm hβ 1 0),
    hpm hα, hpm hα, hpm hβ, hpm hβ, partialDeriv_profile hζ]
  simp [radSq]
  ring

/-- **The density of the potential energy of an axisymmetric displacement** of a pinch without axial
field. -/
theorem energyDensity_axisymmetric (hf : ContDiff ℝ 1 f) (hP : ContDiff ℝ 1 P)
    (heq : IsStaticEquilibrium (pinchPressure P) (pinchField f fun _ => 0))
    (hα : Differentiable ℝ (Function.uncurry α)) (hβ : Differentiable ℝ (Function.uncurry β))
    (hζ : Differentiable ℝ (Function.uncurry ζ)) (x : Fin 3 → ℝ) {D : ℝ}
    (hD : D = vecDiv (axisymmetricDisplacement α β ζ) x) :
    energyDensity γ (pinchPressure P) (pinchField f fun _ => 0)
        (axisymmetricDisplacement α β ζ) (axisymmetricDisplacement α β ζ) x
      = (γ * P (radSq x) + radSq x * f (radSq x) ^ 2) * D ^ 2
        - 4 * radSq x * f (radSq x) ^ 2 * α (radSq x) (x 2) * D
        - 4 * radSq x ^ 2 * f (radSq x) * deriv f (radSq x) * α (radSq x) (x 2) ^ 2 := by
  have hfd := hf.differentiable one_ne_zero
  have hPd := hP.differentiable one_ne_zero
  set s := radSq x with hs
  -- the equilibrium
  have hbal : deriv P s = -(f s * (f s + s * deriv f s)) := by
    have := (isStaticEquilibrium_pinch_iff hf contDiff_const hP).1 heq s (radSq_nonneg x)
    rw [deriv_const, mul_zero, add_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  -- `ξ × B` does not depend on `β`
  have hcross : (fun y => axisymmetricDisplacement α β ζ y ⨯₃ pinchField f (fun _ => 0) y)
      = fun y => ![-(y 0 * (f (radSq y) * ζ (radSq y) (y 2))),
          -(y 1 * (f (radSq y) * ζ (radSq y) (y 2))),
          radSq y * α (radSq y) (y 2) * f (radSq y)] := by
    funext y i
    fin_cases i <;> simp [axisymmetricDisplacement, pinchField, cross_apply, radSq] <;> ring
  set F : ℝ → ℝ → ℝ := fun s z => f s * ζ s z with hF
  set G : ℝ → ℝ → ℝ := fun s z => s * α s z * f s with hG
  have hFd : Differentiable ℝ (Function.uncurry F) := (hfd.comp differentiable_fst).mul hζ
  have hGd : Differentiable ℝ (Function.uncurry G) :=
    (differentiable_fst.mul hα).mul (hfd.comp differentiable_fst)
  set M := 2 * (deriv (fun s => G s (x 2)) s) + deriv (F s) (x 2) with hM
  have hQ : perturbedField (pinchField f fun _ => 0) (axisymmetricDisplacement α β ζ) x
      = ![x 1 * M, -(x 0 * M), 0] := by
    have hc : ∀ {a : ℝ → ℝ → ℝ}, Differentiable ℝ (Function.uncurry a) →
        DifferentiableAt ℝ (fun y => a (radSq y) (y 2)) x := fun ha =>
      (ha _).comp x (((contDiff_radSq (n := 1)).differentiable one_ne_zero x).prodMk
        (differentiableAt_apply 2 x))
    have hpm : ∀ i j : Fin 3, partialDeriv i (fun y => -(y j * F (radSq y) (y 2))) x
        = -((if i = j then 1 else 0) * F s (x 2)
          + x j * (deriv (fun s => F s (x 2)) s * ![2 * x 0, 2 * x 1, 0] i
            + deriv (F s) (x 2) * ![0, 0, 1] i)) := by
      intro i j
      rw [partialDeriv_neg, partialDeriv_mul (f := fun y : Fin 3 → ℝ => y j)
        (differentiableAt_apply j x) (hc hFd), partialDeriv_coordinate,
        partialDeriv_profile hFd]
    have h0 : (fun y => ![-(y 0 * F (radSq y) (y 2)), -(y 1 * F (radSq y) (y 2)),
        G (radSq y) (y 2)] 0) = fun y => -(y 0 * F (radSq y) (y 2)) := rfl
    have h1 : (fun y => ![-(y 0 * F (radSq y) (y 2)), -(y 1 * F (radSq y) (y 2)),
        G (radSq y) (y 2)] 1) = fun y => -(y 1 * F (radSq y) (y 2)) := rfl
    have h2 : (fun y => ![-(y 0 * F (radSq y) (y 2)), -(y 1 * F (radSq y) (y 2)),
        G (radSq y) (y 2)] 2) = fun y => G (radSq y) (y 2) := rfl
    rw [perturbedField, hcross]
    change vecCurl (fun y => ![-(y 0 * F (radSq y) (y 2)), -(y 1 * F (radSq y) (y 2)),
      G (radSq y) (y 2)]) x = _
    unfold vecCurl
    rw [h0, h1, h2]
    simp only [hpm, partialDeriv_profile hGd, ← hs]
    funext i
    fin_cases i <;> simp [hM] <;> ring
  have hG' : deriv (fun s => G s (x 2)) s
      = α s (x 2) * f s + s * deriv (fun s => α s (x 2)) s * f s + s * α s (x 2) * deriv f s := by
    have ha : DifferentiableAt ℝ (fun s => α s (x 2)) s :=
      (hα (s, x 2)).comp s (differentiableAt_id.prodMk (differentiableAt_const _))
    refine (((hasDerivAt_id' s).mul ha.hasDerivAt).mul (hfd s).hasDerivAt).deriv.trans ?_
    simp only [Pi.mul_apply]
    ring
  have hF' : deriv (F s) (x 2) = f s * deriv (ζ s) (x 2) := by
    rw [hF]
    exact deriv_const_mul_field _
  have hMD : M = f s * D + 2 * s * deriv f s * α s (x 2) := by
    rw [hM, hG', hF', hD, vecDiv_axisymmetric hα hβ hζ, ← hs]
    ring
  have hgrad : vecGrad (pinchPressure P) x = fun i => deriv P s * ![2 * x 0, 2 * x 1, 0] i :=
    funext fun i => partialDeriv_comp_radSq (hPd _) i
  have hj : vecCurl (pinchField f fun _ => 0) x = ![0, 0, 2 * (f s + s * deriv f s)] := by
    rw [vecCurl_pinchField hfd (differentiable_const 0), deriv_const]
    simp only [mul_zero, neg_zero, axialCurrent, ← hs]
  have hs' : s = x 0 ^ 2 + x 1 ^ 2 := rfl
  have h0 : axisymmetricDisplacement α β ζ x 0 = x 0 * α s (x 2) - x 1 * β s (x 2) := rfl
  have h1 : axisymmetricDisplacement α β ζ x 1 = x 1 * α s (x 2) + x 0 * β s (x 2) := rfl
  rw [energyDensity, hQ, hgrad, hj, ← hD]
  simp only [pinchPressure, ← hs, vec3_dotProduct, cross_apply, Matrix.cons_val, h0, h1, hbal, hMD]
  rw [hs']
  ring

/-- The part of the energy density that does not depend on the choice of `∇·ξ`. -/
theorem energy_square_add (hf : ContDiff ℝ 1 f) (hP : ContDiff ℝ 1 P)
    (heq : IsStaticEquilibrium (pinchPressure P) (pinchField f fun _ => 0)) {s : ℝ} (hs : 0 ≤ s)
    (hden : γ * P s + s * f s ^ 2 ≠ 0) (a D : ℝ) :
    (γ * P s + s * f s ^ 2) * D ^ 2 - 4 * s * f s ^ 2 * a * D
        - 4 * s ^ 2 * f s * deriv f s * a ^ 2
      = (γ * P s + s * f s ^ 2) * (D - 2 * s * f s ^ 2 / (γ * P s + s * f s ^ 2) * a) ^ 2
        + 4 * s * a ^ 2 * (deriv P s + γ * P s * f s ^ 2 / (γ * P s + s * f s ^ 2)) := by
  have hbal := (isStaticEquilibrium_pinch_iff hf contDiff_const hP).1 heq s hs
  rw [deriv_const, mul_zero, add_zero] at hbal
  rw [eq_neg_of_add_eq_zero_left hbal]
  field_simp
  ring

/-- **Stability against axisymmetric displacements**: if `P' + γP f²/(γP + s f²) ≥ 0` for all
`s > 0`, no axisymmetric displacement lowers the energy. -/
theorem potentialEnergy_axisymmetric_nonneg (hf : ContDiff ℝ 1 f) (hP : ContDiff ℝ 1 P)
    (heq : IsStaticEquilibrium (pinchPressure P) (pinchField f fun _ => 0)) (hγ : 0 ≤ γ)
    (hP0 : ∀ s, 0 ≤ s → 0 ≤ P s)
    (hcrit : ∀ s, 0 < s → 0 ≤ deriv P s + γ * P s * f s ^ 2 / (γ * P s + s * f s ^ 2))
    (hα : Differentiable ℝ (Function.uncurry α)) (hβ : Differentiable ℝ (Function.uncurry β))
    (hζ : Differentiable ℝ (Function.uncurry ζ)) :
    0 ≤ potentialEnergy γ (pinchPressure P) (pinchField f fun _ => 0)
      (axisymmetricDisplacement α β ζ) := by
  refine div_nonneg (integral_nonneg fun x => ?_) two_pos.le
  rw [energyDensity_axisymmetric hf hP heq hα hβ hζ x rfl, Pi.zero_apply]
  rcases (radSq_nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0]
    simp only [zero_mul, add_zero, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact mul_nonneg (mul_nonneg hγ (hP0 0 le_rfl)) (sq_nonneg _)
  have hnonneg : 0 ≤ γ * P (radSq x) + radSq x * f (radSq x) ^ 2 :=
    add_nonneg (mul_nonneg hγ (hP0 _ hpos.le)) (mul_nonneg hpos.le (sq_nonneg _))
  rcases hnonneg.eq_or_lt with hd | hd
  · -- neither pressure nor field
    have h1 : radSq x * f (radSq x) ^ 2 = 0 :=
      le_antisymm (by linarith [mul_nonneg hγ (hP0 _ hpos.le)])
        (mul_nonneg hpos.le (sq_nonneg _))
    have hf0 : f (radSq x) = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h1).resolve_left hpos.ne')
    rw [← hd, hf0]
    simp
  · rw [energy_square_add hf hP heq hpos.le hd.ne']
    exact add_nonneg (mul_nonneg hd.le (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpos.le) (sq_nonneg _)) (hcrit _ hpos))

end PhysicsMath.PlasmaPhysics
