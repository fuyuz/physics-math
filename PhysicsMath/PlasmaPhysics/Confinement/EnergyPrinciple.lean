module

public import PhysicsMath.PlasmaPhysics.Confinement.Equilibrium

/-!
# The force operator of a static equilibrium and its self-adjointness

A small displacement `ξ` of a static equilibrium changes the field by `B₁ = ∇ × (ξ × B)` and the
pressure by `p₁ = -ξ·∇p - γp ∇·ξ`, and the force per volume on the displaced plasma is
`F(ξ) = (∇ × B₁) × B + (∇ × B) × B₁ - ∇p₁`. This operator is symmetric,
`∫ η·F(ξ) = ∫ ξ·F(η)`, so the linear stability of the equilibrium is decided by the sign of the
energy `W(ξ) = -½ ∫ ξ·F(ξ)`,
`W(ξ) = ½ ∫ (|B₁|² + γp (∇·ξ)² + (ξ·∇p) ∇·ξ + B₁·(j × ξ))` with `j = ∇ × B`.

## Physical assumptions
The force operator is that of ideal magnetohydrodynamics with an adiabatic pressure, linearized
about a static equilibrium (`Linearization.lean` derives it). The displacements have compact
support: the plasma is not moved at the wall that encloses that support.

## Main definitions
- `perturbedField B ξ`, `perturbedPressure γ p ξ`, `mhdForce γ p B ξ`
- `energyDensity γ p B ξ η`, `energyForm γ p B ξ η`, `potentialEnergy γ p B ξ`

## Main results
- `energyDensity_sub_swap`: the antisymmetric part of the density is the divergence of
  `det(j, η, ξ) B`
- `energyForm_comm`
- `integral_dotProduct_mhdForce`: `∫ η·F(ξ) = -energyForm ξ η`
- `mhdForce_selfAdjoint`: **`F` is self-adjoint**
- `integral_dotProduct_mhdForce_self`: `-½ ∫ ξ·F(ξ) = W(ξ)`
- `im_sq_eq_zero_of_normal_mode`: **the exponent of a normal mode is real or imaginary**

## Not covered
- Displacements that move the boundary of the plasma, a vacuum region and surface currents.
- The spectrum of `F`: whether there are normal modes, and the continua.

## References
- I. B. Bernstein, E. A. Frieman, M. D. Kruskal, R. M. Kulsrud, *An energy principle for
  hydromagnetic stability problems*, Proc. R. Soc. Lond. A **244**, 17 (1958)
-/

@[expose] public section

open Matrix MeasureTheory PhysicsMath.Mathematics
open scoped ContDiff

namespace PhysicsMath.PlasmaPhysics

/-- The change `B₁ = ∇ × (ξ × B)` of a frozen-in field under the displacement `ξ`. -/
noncomputable def perturbedField (B ξ : (Fin 3 → ℝ) → Fin 3 → ℝ) : (Fin 3 → ℝ) → Fin 3 → ℝ :=
  vecCurl fun x => ξ x ⨯₃ B x

/-- The change `p₁ = -ξ·∇p - γp ∇·ξ` of the pressure under an adiabatic displacement. -/
noncomputable def perturbedPressure (γ : ℝ) (p : (Fin 3 → ℝ) → ℝ)
    (ξ : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  -(ξ x ⬝ᵥ vecGrad p x) - γ * p x * vecDiv ξ x

/-- The **force operator** `F(ξ) = (∇ × B₁) × B + (∇ × B) × B₁ - ∇p₁`. -/
noncomputable def mhdForce (γ : ℝ) (p : (Fin 3 → ℝ) → ℝ) (B ξ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  vecCurl (perturbedField B ξ) x ⨯₃ B x + vecCurl B x ⨯₃ perturbedField B ξ x
    - vecGrad (perturbedPressure γ p ξ) x

/-- The density `B₁(ξ)·B₁(η) + γp ∇·ξ ∇·η + (ξ·∇p) ∇·η + B₁(ξ)·(j × η)` of the energy. -/
noncomputable def energyDensity (γ : ℝ) (p : (Fin 3 → ℝ) → ℝ) (B ξ η : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  perturbedField B ξ x ⬝ᵥ perturbedField B η x + γ * p x * (vecDiv ξ x * vecDiv η x)
    + (ξ x ⬝ᵥ vecGrad p x) * vecDiv η x + perturbedField B ξ x ⬝ᵥ (vecCurl B x ⨯₃ η x)

/-- The **energy form** `∫ energyDensity`. -/
noncomputable def energyForm (γ : ℝ) (p : (Fin 3 → ℝ) → ℝ) (B ξ η : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    ℝ :=
  ∫ x, energyDensity γ p B ξ η x

/-- The **potential energy** `W(ξ)` of a displacement. It is meant for continuously differentiable
`ξ` with compact support. -/
noncomputable def potentialEnergy (γ : ℝ) (p : (Fin 3 → ℝ) → ℝ)
    (B ξ : (Fin 3 → ℝ) → Fin 3 → ℝ) : ℝ :=
  energyForm γ p B ξ ξ / 2

variable {γ : ℝ} {p : (Fin 3 → ℝ) → ℝ} {B ξ η : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ}

theorem contDiff_perturbedField {n : ℕ∞ω} (hB : ContDiff ℝ (n + 1) B)
    (hξ : ContDiff ℝ (n + 1) ξ) : ContDiff ℝ n (perturbedField B ξ) :=
  contDiff_vecCurl (ContDiff.crossProduct hξ hB)

theorem contDiff_perturbedPressure (hp : ContDiff ℝ 2 p) (hξ : ContDiff ℝ 2 ξ) :
    ContDiff ℝ 1 (perturbedPressure γ p ξ) :=
  (ContDiff.dotProduct_three (hξ.of_le one_le_two) (contDiff_vecGrad (n := 1) hp)).neg.sub
    ((contDiff_const.mul (hp.of_le one_le_two)).mul (contDiff_vecDiv (n := 1) hξ))

theorem continuous_mhdForce (hp : ContDiff ℝ 2 p) (hB : ContDiff ℝ 2 B) (hξ : ContDiff ℝ 2 ξ) :
    Continuous (mhdForce γ p B ξ) := by
  have hQ : ContDiff ℝ 1 (perturbedField B ξ) := contDiff_perturbedField (n := 1) hB hξ
  have h1 := (contDiff_vecCurl (n := 0) hQ).continuous
  have h2 : Continuous (vecCurl B) := (contDiff_vecCurl (n := 1) hB).continuous
  have h3 := (contDiff_vecGrad (n := 0) (contDiff_perturbedPressure (γ := γ) hp hξ)).continuous
  have hc : ∀ {a b : (Fin 3 → ℝ) → Fin 3 → ℝ}, Continuous a → Continuous b →
      Continuous fun x => a x ⨯₃ b x := fun ha hb =>
    (ContDiff.crossProduct (n := 0) (contDiff_zero.2 ha) (contDiff_zero.2 hb)).continuous
  exact ((hc h1 hB.continuous).add (hc h2 hQ.continuous)).sub h3

theorem continuous_energyDensity (hp : ContDiff ℝ 1 p) (hB : ContDiff ℝ 2 B)
    (hξ : ContDiff ℝ 1 ξ) (hη : ContDiff ℝ 1 η) : Continuous (energyDensity γ p B ξ η) := by
  have hQ : ∀ {ξ : (Fin 3 → ℝ) → Fin 3 → ℝ}, ContDiff ℝ 1 ξ →
      ContDiff ℝ 0 (perturbedField B ξ) := fun hξ =>
    contDiff_perturbedField (n := 0) (hB.of_le (by norm_num)) (hξ.of_le (by norm_num))
  have hj : ContDiff ℝ 0 (vecCurl B) := contDiff_vecCurl (hB.of_le (by norm_num))
  have hg : ContDiff ℝ 0 (vecGrad p) := contDiff_vecGrad (hp.of_le (by norm_num))
  have hd : ∀ {ξ : (Fin 3 → ℝ) → Fin 3 → ℝ}, ContDiff ℝ 1 ξ → ContDiff ℝ 0 (vecDiv ξ) :=
    fun hξ => contDiff_vecDiv (hξ.of_le (by norm_num))
  have h0 : (0 : ℕ∞ω) ≤ 1 := by norm_num
  have : ContDiff ℝ 0 (energyDensity γ p B ξ η) :=
    (((ContDiff.dotProduct_three (hQ hξ) (hQ hη)).add
      ((contDiff_const.mul (hp.of_le h0)).mul ((hd hξ).mul (hd hη)))).add
      ((ContDiff.dotProduct_three (hξ.of_le h0) hg).mul (hd hη))).add
      (ContDiff.dotProduct_three (hQ hξ) (ContDiff.crossProduct hj (hη.of_le h0)))
  exact this.continuous

theorem perturbedField_eq_zero_of_notMem_tsupport (hx : x ∉ tsupport ξ) :
    perturbedField B ξ x = 0 :=
  vecCurl_eq_zero_of_notMem_tsupport fun h => hx <|
    closure_mono (show Function.support (fun y => ξ y ⨯₃ B y) ⊆ Function.support ξ from
      fun y hy h0 => Function.mem_support.1 hy <| by rw [h0, map_zero, LinearMap.zero_apply]) h

private theorem energyDensity_eq_zero_left (hx : x ∉ tsupport ξ) :
    energyDensity γ p B ξ η x = 0 := by
  simp only [energyDensity, perturbedField_eq_zero_of_notMem_tsupport hx,
    vecDiv_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hx, zero_dotProduct,
    zero_mul, mul_zero, add_zero]

theorem integrable_energyDensity (hp : ContDiff ℝ 1 p) (hB : ContDiff ℝ 2 B)
    (hξ : ContDiff ℝ 1 ξ) (hη : ContDiff ℝ 1 η) (hξs : HasCompactSupport ξ) :
    Integrable (energyDensity γ p B ξ η) :=
  (continuous_energyDensity hp hB hξ hη).integrable_of_hasCompactSupport <|
    HasCompactSupport.intro hξs fun _ hx => energyDensity_eq_zero_left hx

/-! ### The symmetry of the energy form -/

/-- In an equilibrium the current and the field have commuting derivatives: `(B·∇) j = (j·∇) B`. -/
theorem IsStaticEquilibrium.advect_current (h : IsStaticEquilibrium p B) (hp : ContDiff ℝ 2 p)
    (hB : ContDiff ℝ 2 B) (x : Fin 3 → ℝ) :
    vecAdvect B (vecCurl B) x = vecAdvect (vecCurl B) B x := by
  have hj : ContDiff ℝ 1 (vecCurl B) := contDiff_vecCurl (n := 1) hB
  have he : (fun y => vecCurl B y ⨯₃ B y) = vecGrad p := funext fun y => (h.force_balance y).symm
  have key := vecCurl_cross (x := x) (hj.differentiable one_ne_zero x)
    (hB.differentiable two_ne_zero x)
  rw [he, vecCurl_vecGrad hp, h.div_free, vecDiv_vecCurl hB, zero_smul, zero_smul, sub_zero,
    zero_add] at key
  exact sub_eq_zero.1 key.symm

/-- **The antisymmetric part of the energy density is a divergence**:
`w(ξ, η) - w(η, ξ) = ∇·(det(j, η, ξ) B)`. -/
theorem energyDensity_sub_swap (h : IsStaticEquilibrium p B) (hp : ContDiff ℝ 2 p)
    (hB : ContDiff ℝ 2 B) (hξ : DifferentiableAt ℝ ξ x) (hη : DifferentiableAt ℝ η x) :
    energyDensity γ p B ξ η x - energyDensity γ p B η ξ x
      = vecDiv (fun y => ((vecCurl B y ⨯₃ η y) ⬝ᵥ ξ y) • B y) x := by
  have hj : ContDiff ℝ 1 (vecCurl B) := contDiff_vecCurl (n := 1) hB
  have hjd := hj.differentiable one_ne_zero x
  have hBd : DifferentiableAt ℝ B x := hB.differentiable two_ne_zero x
  have hjη : DifferentiableAt ℝ (fun y => vecCurl B y ⨯₃ η y) x := by
    have hj' := differentiableAt_pi.1 hjd
    have hη' := differentiableAt_pi.1 hη
    refine differentiableAt_pi.2 fun i => ?_
    fin_cases i <;> simp only [cross_apply, Fin.reduceFinMk, Matrix.cons_val] <;>
      exact ((hj' _).mul (hη' _)).sub ((hj' _).mul (hη' _))
  have hτ : DifferentiableAt ℝ (fun y => (vecCurl B y ⨯₃ η y) ⬝ᵥ ξ y) x :=
    DifferentiableAt.fun_sum fun i _ =>
      (differentiableAt_pi.1 hjη i).mul (differentiableAt_pi.1 hξ i)
  -- the fields `B₁`
  have hQ : ∀ {ζ : (Fin 3 → ℝ) → Fin 3 → ℝ}, DifferentiableAt ℝ ζ x →
      perturbedField B ζ x = vecAdvect B ζ x - vecAdvect ζ B x - vecDiv ζ x • B x := by
    intro ζ hζ
    rw [perturbedField, vecCurl_cross hζ hBd, h.div_free, zero_smul, zero_sub]
    abel
  have hgrad : vecGrad p x = vecCurl B x ⨯₃ B x := h.force_balance x
  have hdiv := h.div_free x
  have hcomm := h.advect_current hp hB x
  have h0 := congrFun hcomm 0
  have h1 := congrFun hcomm 1
  have h2 := congrFun hcomm 2
  rw [vecDiv_smul hτ hBd, hdiv, mul_zero, add_zero]
  have hder : vecGrad (fun y => (vecCurl B y ⨯₃ η y) ⬝ᵥ ξ y) x = fun k =>
      ((fun i => partialDeriv k (fun y => vecCurl B y i) x) ⨯₃ η x
          + vecCurl B x ⨯₃ fun i => partialDeriv k (fun y => η y i) x) ⬝ᵥ ξ x
        + (vecCurl B x ⨯₃ η x) ⬝ᵥ fun i => partialDeriv k (fun y => ξ y i) x := by
    funext k
    have hc : ∀ {a : (Fin 3 → ℝ) → Fin 3 → ℝ}, DifferentiableAt ℝ a x →
        partialDeriv k a x = fun i => partialDeriv k (fun y => a y i) x :=
      fun ha => funext fun i => partialDeriv_apply_coord ha k i
    rw [vecGrad, partialDeriv_dotProduct hjη hξ, partialDeriv_crossProduct hjd hη, hc hjd, hc hη,
      hc hξ]
  rw [hder]
  simp only [energyDensity, hQ hξ, hQ hη, hgrad]
  simp only [vecDiv, vecAdvect, Fin.sum_univ_three] at hdiv h0 h1 h2 ⊢
  simp only [cross_apply, vec3_dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val, vecAdvect, Fin.sum_univ_three]
  generalize vecCurl B x = j at h0 h1 h2 ⊢
  linear_combination
    (-((j 1 * η x 2 - j 2 * η x 1) * ξ x 0 + (j 2 * η x 0 - j 0 * η x 2) * ξ x 1
      + (j 0 * η x 1 - j 1 * η x 0) * ξ x 2)) * hdiv
    - (η x 1 * ξ x 2 - η x 2 * ξ x 1) * h0 - (η x 2 * ξ x 0 - η x 0 * ξ x 2) * h1
    - (η x 0 * ξ x 1 - η x 1 * ξ x 0) * h2

/-- **The energy form of an equilibrium is symmetric.** -/
theorem energyForm_comm (h : IsStaticEquilibrium p B) (hp : ContDiff ℝ 2 p)
    (hB : ContDiff ℝ 2 B) (hξ : ContDiff ℝ 1 ξ) (hη : ContDiff ℝ 1 η)
    (hξs : HasCompactSupport ξ) (hηs : HasCompactSupport η) :
    energyForm γ p B ξ η = energyForm γ p B η ξ := by
  have hp1 : ContDiff ℝ 1 p := hp.of_le one_le_two
  have hj : ContDiff ℝ 1 (vecCurl B) := contDiff_vecCurl (n := 1) hB
  set F : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => ((vecCurl B y ⨯₃ η y) ⬝ᵥ ξ y) • B y
  have hF : ContDiff ℝ 1 F :=
    (ContDiff.dotProduct_three (ContDiff.crossProduct hj hη) hξ).smul h.contDiff_field
  have hFs : HasCompactSupport F := hξs.mono fun y hy h0 => hy <| by
    show ((vecCurl B y ⨯₃ η y) ⬝ᵥ ξ y) • B y = 0
    rw [h0, dotProduct_zero, zero_smul]
  refine sub_eq_zero.1 ?_
  rw [energyForm, energyForm, ← integral_sub (integrable_energyDensity hp1 hB hξ hη hξs)
    (integrable_energyDensity hp1 hB hη hξ hηs), ← integral_vecDiv_eq_zero hF hFs]
  exact integral_congr_ae <| ae_of_all _ fun x => energyDensity_sub_swap h hp hB
    (hξ.differentiable one_ne_zero x) (hη.differentiable one_ne_zero x)

/-! ### The force operator -/

/-- **The work of the force**: `∫ η·F(ξ) = -energyForm ξ η`, for `η` with compact support. -/
theorem integral_dotProduct_mhdForce (hp : ContDiff ℝ 2 p) (hB : ContDiff ℝ 2 B)
    (hξ : ContDiff ℝ 2 ξ) (hη : ContDiff ℝ 1 η) (hηs : HasCompactSupport η) :
    ∫ x, η x ⬝ᵥ mhdForce γ p B ξ x = -energyForm γ p B ξ η := by
  set Q := perturbedField B ξ with hQ
  set P := perturbedPressure γ p ξ with hP
  have hQ1 : ContDiff ℝ 1 Q := contDiff_perturbedField (n := 1) hB hξ
  have hP1 : ContDiff ℝ 1 P := contDiff_perturbedPressure hp hξ
  have hB1 : ContDiff ℝ 1 B := hB.of_le one_le_two
  have hj : ContDiff ℝ 1 (vecCurl B) := contDiff_vecCurl (n := 1) hB
  have hbη : ContDiff ℝ 1 fun y => B y ⨯₃ η y := ContDiff.crossProduct hB1 hη
  have hbηs : HasCompactSupport fun y => B y ⨯₃ η y := hηs.mono fun y hy h0 => hy <| by
    show B y ⨯₃ η y = 0
    rw [h0, map_zero]
  have hQη : ContDiff ℝ 0 (perturbedField B η) :=
    contDiff_perturbedField (n := 0) (hB.of_le (by norm_num)) (hη.of_le (by norm_num))
  -- integrability
  have int : ∀ f : (Fin 3 → ℝ) → ℝ, Continuous f → (∀ x, x ∉ tsupport η → f x = 0) →
      Integrable f := fun f hf h0 =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hηs h0)
  have hdot : ∀ {a b : (Fin 3 → ℝ) → Fin 3 → ℝ}, Continuous a → Continuous b →
      Continuous fun x => a x ⬝ᵥ b x := fun ha hb =>
    (ContDiff.dotProduct_three (n := 0) (contDiff_zero.2 ha) (contDiff_zero.2 hb)).continuous
  have hcr : ∀ {a b : (Fin 3 → ℝ) → Fin 3 → ℝ}, Continuous a → Continuous b →
      Continuous fun x => a x ⨯₃ b x := fun ha hb =>
    (ContDiff.crossProduct (n := 0) (contDiff_zero.2 ha) (contDiff_zero.2 hb)).continuous
  have hcQ : Continuous (vecCurl Q) := (contDiff_vecCurl (n := 0) hQ1).continuous
  have i1 : Integrable fun x => η x ⬝ᵥ (vecCurl Q x ⨯₃ B x) :=
    int _ (hdot hη.continuous (hcr hcQ hB.continuous)) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_dotProduct]
  have i2 : Integrable fun x => η x ⬝ᵥ (vecCurl B x ⨯₃ Q x) :=
    int _ (hdot hη.continuous (hcr hj.continuous hQ1.continuous)) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_dotProduct]
  have i3 : Integrable fun x => η x ⬝ᵥ vecGrad P x :=
    int _ (hdot hη.continuous (contDiff_vecGrad (n := 0) hP1).continuous) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_dotProduct]
  have i4 : Integrable fun x => Q x ⬝ᵥ perturbedField B η x :=
    int _ (hdot hQ1.continuous hQη.continuous) fun x hx => by
      rw [perturbedField_eq_zero_of_notMem_tsupport hx, dotProduct_zero]
  have i5 : Integrable fun x => Q x ⬝ᵥ (vecCurl B x ⨯₃ η x) :=
    int _ (hdot hQ1.continuous (hcr hj.continuous hη.continuous)) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, map_zero, dotProduct_zero]
  have i6 : Integrable fun x => vecDiv η x * P x :=
    int _ ((contDiff_vecDiv (n := 0) hη).continuous.mul hP1.continuous) fun x hx => by
      rw [vecDiv_eq_zero_of_notMem_tsupport hx, zero_mul]
  -- the three terms of the force
  have t1 : ∫ x, η x ⬝ᵥ (vecCurl Q x ⨯₃ B x) = -∫ x, Q x ⬝ᵥ perturbedField B η x := by
    have e : ∀ x, η x ⬝ᵥ (vecCurl Q x ⨯₃ B x) = (B x ⨯₃ η x) ⬝ᵥ vecCurl Q x := fun x => by
      rw [triple_product_permutation, dotProduct_comm]
    have hn : (fun y => B y ⨯₃ η y) = (-1 : ℝ) • fun y => η y ⨯₃ B y := by
      funext y
      rw [Pi.smul_apply, neg_one_smul, cross_anticomm]
    have hc : ∀ x, vecCurl (fun y => B y ⨯₃ η y) x = -perturbedField B η x := by
      intro x
      have h : ∀ i j : Fin 3, partialDeriv i (fun y => (B y ⨯₃ η y) j) x
          = -partialDeriv i (fun y => (η y ⨯₃ B y) j) x := by
        intro i j
        rw [← partialDeriv_neg]
        congr 1
        funext y
        rw [← cross_anticomm, Pi.neg_apply]
      funext i
      fin_cases i <;>
        simp only [perturbedField, vecCurl, h, Fin.reduceFinMk, Matrix.cons_val, Pi.neg_apply] <;>
        ring
    simp only [e]
    rw [← integral_dotProduct_vecCurl hQ1 hbη hbηs]
    simp only [hc, dotProduct_neg, integral_neg]
  have t2 : ∫ x, η x ⬝ᵥ (vecCurl B x ⨯₃ Q x) = -∫ x, Q x ⬝ᵥ (vecCurl B x ⨯₃ η x) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show η x ⬝ᵥ (vecCurl B x ⨯₃ Q x) = -(Q x ⬝ᵥ (vecCurl B x ⨯₃ η x))
    rw [triple_product_permutation, triple_product_permutation (Q x), ← dotProduct_neg,
      cross_anticomm]
  have t3 : ∫ x, η x ⬝ᵥ vecGrad P x = -∫ x, vecDiv η x * P x :=
    integral_dotProduct_vecGrad hη hηs hP1
  have e : ∀ x, energyDensity γ p B ξ η x = Q x ⬝ᵥ perturbedField B η x
      + Q x ⬝ᵥ (vecCurl B x ⨯₃ η x) - vecDiv η x * P x := fun x => by
    simp only [energyDensity, hP, perturbedPressure, ← hQ]
    ring
  have i12 : Integrable fun x => η x ⬝ᵥ (vecCurl Q x ⨯₃ B x) + η x ⬝ᵥ (vecCurl B x ⨯₃ Q x) :=
    i1.add i2
  have i45 : Integrable fun x => Q x ⬝ᵥ perturbedField B η x + Q x ⬝ᵥ (vecCurl B x ⨯₃ η x) :=
    i4.add i5
  simp only [mhdForce, ← hQ, ← hP, dotProduct_sub, dotProduct_add, energyForm, e]
  rw [integral_sub i12 i3, integral_add i1 i2, integral_sub i45 i6, integral_add i4 i5, t1, t2, t3]
  ring

/-- **The force operator is self-adjoint**: `∫ η·F(ξ) = ∫ ξ·F(η)`. -/
theorem mhdForce_selfAdjoint (h : IsStaticEquilibrium p B) (hp : ContDiff ℝ 2 p)
    (hB : ContDiff ℝ 2 B) (hξ : ContDiff ℝ 2 ξ) (hη : ContDiff ℝ 2 η)
    (hξs : HasCompactSupport ξ) (hηs : HasCompactSupport η) :
    ∫ x, η x ⬝ᵥ mhdForce γ p B ξ x = ∫ x, ξ x ⬝ᵥ mhdForce γ p B η x := by
  rw [integral_dotProduct_mhdForce hp hB hξ (hη.of_le one_le_two) hηs,
    integral_dotProduct_mhdForce hp hB hη (hξ.of_le one_le_two) hξs,
    energyForm_comm h hp hB (hξ.of_le one_le_two) (hη.of_le one_le_two) hξs hηs]

/-- **The potential energy** is the work done against the force: `W(ξ) = -½ ∫ ξ·F(ξ)`. -/
theorem integral_dotProduct_mhdForce_self (hp : ContDiff ℝ 2 p) (hB : ContDiff ℝ 2 B)
    (hξ : ContDiff ℝ 2 ξ) (hξs : HasCompactSupport ξ) :
    -(∫ x, ξ x ⬝ᵥ mhdForce γ p B ξ x) / 2 = potentialEnergy γ p B ξ := by
  rw [integral_dotProduct_mhdForce hp hB hξ (hξ.of_le one_le_two) hξs, neg_neg, potentialEnergy]

/-! ### Normal modes -/

/-- **A static equilibrium does not oscillate with a growing amplitude**: if `ρ s² ζ = F(ζ)` for a
nonzero complex displacement `ζ = ξ + iη` with compact support, then `s²` is real. Here `a + ib` is
`s²`. -/
theorem im_sq_eq_zero_of_normal_mode (h : IsStaticEquilibrium p B) (hp : ContDiff ℝ 2 p)
    (hB : ContDiff ℝ 2 B) {ρ : (Fin 3 → ℝ) → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ x, 0 < ρ x)
    (hξ : ContDiff ℝ 2 ξ) (hη : ContDiff ℝ 2 η) (hξs : HasCompactSupport ξ)
    (hηs : HasCompactSupport η) (hne : ξ ≠ 0 ∨ η ≠ 0) {a b : ℝ}
    (h1 : ∀ x, mhdForce γ p B ξ x = ρ x • (a • ξ x - b • η x))
    (h2 : ∀ x, mhdForce γ p B η x = ρ x • (b • ξ x + a • η x)) : b = 0 := by
  have hint : ∀ {u v : (Fin 3 → ℝ) → Fin 3 → ℝ}, ContDiff ℝ 2 u → ContDiff ℝ 2 v →
      HasCompactSupport u → Integrable fun x => ρ x * (u x ⬝ᵥ v x) := by
    intro u v hu hv hus
    refine (hρ.mul (ContDiff.dotProduct_three (n := 0) (hu.of_le (by norm_num))
      (hv.of_le (by norm_num))).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hus fun x hx => ?_)
    rw [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hx, zero_dotProduct, mul_zero]
  have hsym := mhdForce_selfAdjoint (γ := γ) h hp hB hξ hη hξs hηs
  have e1 : ∫ x, η x ⬝ᵥ mhdForce γ p B ξ x
      = a * (∫ x, ρ x * (ξ x ⬝ᵥ η x)) - b * ∫ x, ρ x * (η x ⬝ᵥ η x) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((hint hξ hη hξs).const_mul a) ((hint hη hη hηs).const_mul b)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [h1, dotProduct_smul, dotProduct_sub, smul_eq_mul, dotProduct_comm (η x) (ξ x)]
    ring
  have e2 : ∫ x, ξ x ⬝ᵥ mhdForce γ p B η x
      = b * (∫ x, ρ x * (ξ x ⬝ᵥ ξ x)) + a * ∫ x, ρ x * (ξ x ⬝ᵥ η x) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint hξ hξ hξs).const_mul b) ((hint hξ hη hξs).const_mul a)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [h2, dotProduct_smul, dotProduct_add, smul_eq_mul]
    ring
  have hpos : ∀ {u : (Fin 3 → ℝ) → Fin 3 → ℝ}, ContDiff ℝ 2 u → HasCompactSupport u →
      0 ≤ ∫ x, ρ x * (u x ⬝ᵥ u x) ∧ (u ≠ 0 → 0 < ∫ x, ρ x * (u x ⬝ᵥ u x)) := by
    intro u hu hus
    have h0 : ∀ x, 0 ≤ ρ x * (u x ⬝ᵥ u x) := fun x =>
      mul_nonneg (hρ0 x).le (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    refine ⟨integral_nonneg h0, fun hne => ?_⟩
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
    refine integral_pos_of_integrable_nonneg_ne_zero (x := x)
      (hρ.mul (ContDiff.dotProduct_three (n := 0) (hu.of_le (by norm_num))
        (hu.of_le (by norm_num))).continuous) (hint hu hu hus) h0 ?_
    exact mul_ne_zero (hρ0 x).ne' fun h => hx (dotProduct_self_eq_zero.1 h)
  have hb : b * ((∫ x, ρ x * (ξ x ⬝ᵥ ξ x)) + ∫ x, ρ x * (η x ⬝ᵥ η x)) = 0 := by
    rw [e1, e2] at hsym
    linear_combination -hsym
  refine (mul_eq_zero.1 hb).resolve_right (ne_of_gt ?_)
  rcases hne with hne | hne
  · exact add_pos_of_pos_of_nonneg ((hpos hξ hξs).2 hne) (hpos hη hηs).1
  · exact add_pos_of_nonneg_of_pos (hpos hξ hξs).1 ((hpos hη hηs).2 hne)

end PhysicsMath.PlasmaPhysics
