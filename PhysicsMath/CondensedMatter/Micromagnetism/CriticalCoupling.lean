module

public import PhysicsMath.Mathematics.UniformFarField
public import PhysicsMath.CondensedMatter.Micromagnetism.Derrick
public import PhysicsMath.Mathematics.IntegrationByParts

/-!
# Magnetic skyrmions at critical coupling

The energy with exchange, the interaction of Dzyaloshinskii and Moriya and the potential
`(D²/4A)(1 - m_z)²`. With `κ = D/2A` and the covariant derivatives `𝒟ᵢm = ∂ᵢm + κ eᵢ × m` one has
for every field of unit vectors

  `|∇m|² - 2κ m · (∇ × m) + κ²(1 - m_z)² = |𝒟₁m + m × 𝒟₂m|² + 2ρ - 2κ (∇ × m)_z`,

so the energy of a field that equals `e_z` far away is at least `8πAQ`, which may be negative:
`Q = -1` is favoured. For every holomorphic `f` the field with `1/w = iκ z̄/2 + f(z)` solves the
first order equation `𝒟₁m + m × 𝒟₂m = 0`. For `f = 0` it is a skyrmion of radius `2/κ` with
`Q = -1` and the energy `8πA`: exchange `8πA`, chiral energy `-16πA`, potential `16πA`. This field
does not become uniform outside a ball, and the boundary term does not vanish:
`∫ (∇ × m)_z = -8π/κ`. So the bound `8πAQ = -8πA` does not apply to it.

## Physical assumptions
The energy is an input that describes the model; the potential (anisotropy and Zeeman energy tuned
to each other) is the special choice called critical coupling.

Not covered: that any of these fields minimizes the energy, and the behaviour of the bound for
fields that only tend to `e_z` at infinity.

## Main definitions
- `covariantDeriv κ i m x`, `criticalPotential A κ`, `inverseStereographic g`,
  `criticalSkyrmion κ`

## Main results
- `criticalDensity_eq_square_add`
- `criticalEnergy_bound`
- `firstOrder_inverseStereographic`
- `energies_criticalSkyrmion`, `charge_criticalSkyrmion`

## References
- B. Barton-Singer, C. Ross, B. J. Schroers, *Magnetic Skyrmions at Critical Coupling*,
  Commun. Math. Phys. **375**, 2259 (2020)
-/

@[expose] public section

open Real Matrix MeasureTheory Filter Set PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- The covariant derivative `𝒟ᵢm = ∂ᵢm + κ eᵢ × m`. -/
noncomputable def covariantDeriv (κ : ℝ) (i : Fin 2) (m : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  partialDeriv i m x + κ • (Pi.single i.castSucc 1 ⨯₃ m x)

/-- The potential `Aκ² (1 - m_z)²` of critical coupling. -/
def criticalPotential (A κ : ℝ) (v : Fin 3 → ℝ) : ℝ := A * κ ^ 2 * (1 - v 2) ^ 2

/-- The left side `𝒟₁m + m × 𝒟₂m` of the first order equation. -/
noncomputable def firstOrderResidual (κ : ℝ) (m : (Fin 2 → ℝ) → Fin 3 → ℝ) (x : Fin 2 → ℝ) :
    Fin 3 → ℝ :=
  covariantDeriv κ 0 m x + m x ⨯₃ covariantDeriv κ 1 m x

variable {m : (Fin 2 → ℝ) → Fin 3 → ℝ} {A κ : ℝ}

/-- **The identity of critical coupling**, for every differentiable field of unit vectors. -/
theorem criticalDensity_eq_square_add {x : Fin 2 → ℝ} (hm : DifferentiableAt ℝ m x)
    (h1 : ∀ y, m y ⬝ᵥ m y = 1) (κ : ℝ) :
    exchangeDensity m x - 2 * κ * (m x ⬝ᵥ planarCurl m x) + κ ^ 2 * (1 - m x 2) ^ 2
      = firstOrderResidual κ m x ⬝ᵥ firstOrderResidual κ m x + 2 * chargeDensity m x
        - 2 * κ * planarCurl m x 2 := by
  have ha := dotProduct_partialDeriv_eq_zero hm h1 0
  have hb := dotProduct_partialDeriv_eq_zero hm h1 1
  have h2 := h1 x
  have hY : m x ⬝ᵥ covariantDeriv κ 1 m x = 0 := by
    rw [covariantDeriv, dotProduct_add, dotProduct_smul, hb, dot_cross_self, smul_zero, add_zero]
  have hsq := dotProduct_self_add_smul_cross h2 hY (s := 1) (one_pow 2) (covariantDeriv κ 0 m x)
  rw [one_smul] at hsq
  rw [firstOrderResidual, hsq, exchangeDensity, chargeDensity, areaDensity]
  simp only [dotProduct, Fin.sum_univ_three] at ha hb h2
  simp only [covariantDeriv, planarCurl, Fin.castSucc_zero, Fin.castSucc_one, cross_apply,
    dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val,
    Pi.single_eq_same, ne_eq, Fin.reduceEq, not_false_eq_true, Pi.single_eq_of_ne]
  linear_combination (-(κ ^ 2) * (1 - 2 * m x 2)
      - 2 * κ * (partialDeriv 0 m x 1 - partialDeriv 1 m x 0)) * h2
    + (2 * κ * m x 1) * ha + (-2 * κ * m x 0) * hb

/-! ### The bound -/

/-- The curl of a field that is `e_z` outside a ball is integrable, and its integral vanishes. -/
private theorem integral_planarCurl_two (hm : ContDiff ℝ 1 m) {R : ℝ}
    (hR : ∀ x, R ≤ ‖x‖ → m x = ![0, 0, 1]) :
    Integrable (fun x => planarCurl m x 2) ∧ ∫ x, planarCurl m x 2 = 0 := by
  have hcomp : ∀ k : Fin 3, ContDiff ℝ 1 fun x => m x k := fun k => contDiff_pi.1 hm k
  have hcurl : ∀ x, planarCurl m x 2
      = partialDeriv 0 (fun y => m y 1) x - partialDeriv 1 (fun y => m y 0) x := fun x => by
    rw [← partialDeriv_apply_coord (hm.differentiable one_ne_zero x),
      ← partialDeriv_apply_coord (hm.differentiable one_ne_zero x)]
    simp only [planarCurl, cons_val]
  have hci : ∀ (i : Fin 2) (k : Fin 3), k ≠ 2 →
      Integrable (partialDeriv i fun y => m y k) ∧ ∫ x, partialDeriv i (fun y => m y k) x = 0 := by
    intro i k hk
    have hs : HasCompactSupport fun y => m y k :=
      hasCompactSupport_of_forall_lt_norm fun x hx => by
      rw [hR x hx.le]
      fin_cases k <;> simp_all
    exact ⟨(continuous_partialDeriv (hcomp k)).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv hs), integral_partialDeriv_eq_zero (hcomp k) hs i⟩
  simp only [hcurl]
  have h01 := hci 0 1 (by decide)
  have h10 := hci 1 0 (by decide)
  exact ⟨h01.1.sub h10.1, by rw [integral_sub h01.1 h10.1, h01.2, h10.2, sub_zero]⟩

private theorem continuous_firstOrderResidual (hm : ContDiff ℝ 1 m) (κ : ℝ) :
    Continuous (firstOrderResidual κ m) := by
  have h0c := continuous_partialDeriv (i := 0) hm
  have h1c := continuous_partialDeriv (i := 1) hm
  have hmc := hm.continuous
  unfold firstOrderResidual covariantDeriv
  refine continuous_pi fun i => ?_
  fin_cases i <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross_apply, Fin.reduceFinMk,
      cons_val] <;>
    fun_prop

/-- **The energy at critical coupling as a square** (Bogomolny): for `A ≠ 0` the energy of a field
that is `e_z` outside a ball is `A ∫ |𝒟₁m + m × 𝒟₂m|² + 8πAQ`. -/
private theorem skyrmionEnergy_critical_eq (hm : ContDiff ℝ 1 m) (h1 : ∀ x, m x ⬝ᵥ m x = 1)
    {R : ℝ} (hR : ∀ x, R ≤ ‖x‖ → m x = ![0, 0, 1]) (hA0 : A ≠ 0) (κ : ℝ) :
    Integrable (fun x => firstOrderResidual κ m x ⬝ᵥ firstOrderResidual κ m x) ∧
      skyrmionEnergy A (2 * A * κ) (criticalPotential A κ) m
        = A * (∫ x, firstOrderResidual κ m x ⬝ᵥ firstOrderResidual κ m x)
          + 8 * π * A * charge m := by
  have hd : ∀ x, R < ‖x‖ → ∀ i : Fin 2, partialDeriv i m x = 0 := fun _ hx i =>
    partialDeriv_eq_zero_of_forall_le_norm hR hx i
  have hint : ∀ {f : (Fin 2 → ℝ) → ℝ}, Continuous f → (∀ x, R < ‖x‖ → f x = 0) → Integrable f :=
    fun hf h0 => hf.integrable_of_hasCompactSupport (hasCompactSupport_of_forall_lt_norm h0)
  have h0c := continuous_partialDeriv (i := 0) hm
  have h1c := continuous_partialDeriv (i := 1) hm
  have hmc := hm.continuous
  have he : Integrable (exchangeDensity m) := hint (continuous_exchangeDensity hm) fun x hx => by
    simp [exchangeDensity, hd x hx]
  have hρ : Integrable (chargeDensity m) := hint (continuous_chargeDensity hm) fun x hx => by
    simp [chargeDensity, areaDensity, hd x hx]
  have hdm : Integrable (dmDensity (2 * A * κ) m) := by
    refine hint ?_ fun x hx => by simp [dmDensity, planarCurl, hd x hx, dotProduct,
      Fin.sum_univ_three]
    unfold dmDensity planarCurl
    simp only [dotProduct, Fin.sum_univ_three, cons_val]
    fun_prop
  have hV : Integrable fun x => criticalPotential A κ (m x) := by
    refine hint (by unfold criticalPotential; fun_prop) fun x hx => ?_
    rw [hR x hx.le]
    simp [criticalPotential]
  have hc := integral_planarCurl_two hm hR
  set S : (Fin 2 → ℝ) → ℝ := fun x => firstOrderResidual κ m x ⬝ᵥ firstOrderResidual κ m x
    with hS
  have hres := continuous_firstOrderResidual hm κ
  have hSc : Continuous S := by
    rw [hS]
    unfold dotProduct
    fun_prop
  -- the energy density is `A (S + 2ρ - 2κ (∇ × m)_z)`
  have hpt : ∀ x, A * exchangeDensity m x + dmDensity (2 * A * κ) m x
      + criticalPotential A κ (m x)
      = A * S x + 2 * A * chargeDensity m x - 2 * A * κ * planarCurl m x 2 := fun x => by
    have h := criticalDensity_eq_square_add (hm.differentiable one_ne_zero x) h1 κ
    simp only [dmDensity, criticalPotential, hS]
    linear_combination A * h
  have hSi : Integrable S := by
    have e : S = fun x => A⁻¹ * (A * exchangeDensity m x + dmDensity (2 * A * κ) m x
        + criticalPotential A κ (m x) - 2 * A * chargeDensity m x
        + 2 * A * κ * planarCurl m x 2) := by
      funext x
      rw [hpt]
      field_simp
      ring
    rw [e]
    exact ((((he.const_mul A).add hdm).add hV).sub (hρ.const_mul _) |>.add
      (hc.1.const_mul _)).const_mul _
  have hE : skyrmionEnergy A (2 * A * κ) (criticalPotential A κ) m
      = A * (∫ x, S x) + 8 * π * A * charge m := by
    have h1' : Integrable fun x => A * exchangeDensity m x := he.const_mul A
    have h2' : Integrable fun x => A * exchangeDensity m x + dmDensity (2 * A * κ) m x :=
      h1'.add hdm
    have h3' : Integrable fun x => A * S x + 2 * A * chargeDensity m x :=
      (hSi.const_mul A).add (hρ.const_mul _)
    rw [skyrmionEnergy, ← integral_const_mul, ← integral_add h1' hdm, ← integral_add h2' hV]
    simp only [hpt]
    rw [integral_sub h3' (hc.1.const_mul _), integral_add (hSi.const_mul A)
      (hρ.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, hc.2, charge]
    field_simp
    ring
  exact ⟨hSi, hE⟩

/-- **The bound of critical coupling**: a field that equals `e_z` outside a ball has
`8πAQ ≤ E`, with equality exactly if `𝒟₁m + m × 𝒟₂m = 0` everywhere. -/
theorem criticalEnergy_bound (hm : ContDiff ℝ 1 m) (h1 : ∀ x, m x ⬝ᵥ m x = 1)
    {R : ℝ} (hR : ∀ x, R ≤ ‖x‖ → m x = ![0, 0, 1]) (hA : 0 ≤ A) :
    8 * π * A * charge m ≤ skyrmionEnergy A (2 * A * κ) (criticalPotential A κ) m ∧
      (0 < A → (skyrmionEnergy A (2 * A * κ) (criticalPotential A κ) m = 8 * π * A * charge m ↔
        ∀ x, firstOrderResidual κ m x = 0)) := by
  set S : (Fin 2 → ℝ) → ℝ := fun x => firstOrderResidual κ m x ⬝ᵥ firstOrderResidual κ m x
    with hS
  have hSc : Continuous S := by
    have hres := continuous_firstOrderResidual hm κ
    rw [hS]
    unfold dotProduct
    fun_prop
  have hS0 : 0 ≤ S := fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine ⟨?_, fun hA0 => ?_⟩
  · rcases hA.eq_or_lt with rfl | hA0
    · simp [skyrmionEnergy, dmDensity, criticalPotential]
    · rw [(skyrmionEnergy_critical_eq hm h1 hR hA0.ne' κ).2]
      exact le_add_of_nonneg_left (mul_nonneg hA (integral_nonneg hS0))
  · obtain ⟨hSi, hE⟩ := skyrmionEnergy_critical_eq hm h1 hR hA0.ne' κ
    rw [hE, add_eq_right, mul_eq_zero, or_iff_right hA0.ne',
      integral_eq_zero_iff_of_nonneg hS0 hSi]
    constructor
    · intro h x
      have h0 : S = fun _ => 0 := Measure.eq_of_ae_eq h hSc continuous_const
      exact dotProduct_self_eq_zero.1 (congrFun h0 x)
    · intro h
      exact Eventually.of_forall fun x => dotProduct_self_eq_zero.2 (h x)

/-! ### Solutions of the first order equation -/

/-- The unit vector `(2 Re g, -2 Im g, |g|² - 1)/(1 + |g|²)`: the field with `w = 1/g`. -/
noncomputable def inverseStereographic (g : ℂ) : Fin 3 → ℝ :=
  ![stereographic g 0, -stereographic g 1, -stereographic g 2]

/-- The derivative of `inverseStereographic` at `g` in the direction `h`. -/
private noncomputable def inverseDeriv (g h : ℂ) : Fin 3 → ℝ :=
  ![stereographicDeriv g h 0, -stereographicDeriv g h 1, -stereographicDeriv g h 2]

theorem inverseStereographic_dotProduct_self (g : ℂ) :
    inverseStereographic g ⬝ᵥ inverseStereographic g = 1 := by
  have h := stereographic_dotProduct_self g
  simp only [inverseStereographic, dotProduct, Fin.sum_univ_three, cons_val] at h ⊢
  linear_combination h

/-- `inverseStereographic g` is `stereographic g⁻¹`. -/
theorem inverseStereographic_eq {g : ℂ} (hg : g ≠ 0) :
    inverseStereographic g = stereographic g⁻¹ := by
  have h0 : Complex.normSq g ≠ 0 := (Complex.normSq_pos.2 hg).ne'
  have h1 : 1 + Complex.normSq g ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg g)).ne'
  have h2 := mul_inv_cancel₀ h1
  funext i
  fin_cases i <;>
    simp only [inverseStereographic, stereographic, Complex.inv_re, Complex.inv_im, map_inv₀,
      Fin.reduceFinMk, cons_val] <;>
    field_simp
  · linear_combination (-g.re) * h2
  · linear_combination g.im * h2
  · linear_combination (1 - Complex.normSq g) * h2

private theorem inverseDeriv_I_mul (g h : ℂ) :
    inverseDeriv g (Complex.I * h) = inverseStereographic g ⨯₃ inverseDeriv g h := by
  unfold inverseDeriv inverseStereographic
  rw [stereographicDeriv_I_mul]
  funext i
  fin_cases i <;> simp [cross_apply] <;> ring

private theorem inverseDeriv_add (g h k : ℂ) :
    inverseDeriv g (h + k) = inverseDeriv g h + inverseDeriv g k := by
  funext i
  fin_cases i <;>
    simp only [inverseDeriv, stereographicDeriv, Complex.add_re, Complex.add_im, Fin.reduceFinMk,
      cons_val, Pi.add_apply] <;>
    ring

private theorem inverseDeriv_ofReal (g : ℂ) (κ : ℝ) :
    inverseDeriv g κ = κ • inverseDeriv g 1 := by
  funext i
  fin_cases i <;>
    simp only [inverseDeriv, stereographicDeriv, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Fin.reduceFinMk, cons_val, Pi.smul_apply, smul_eq_mul] <;>
    ring

/-- The algebraic identity behind the first order equation. -/
private theorem cross_add_inverseDeriv_I (g : ℂ) :
    ![1, 0, 0] ⨯₃ inverseStereographic g
      + inverseStereographic g ⨯₃ (![0, 1, 0] ⨯₃ inverseStereographic g)
      + inverseDeriv g Complex.I = 0 := by
  have h0 : 1 + Complex.normSq g ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg g)).ne'
  rw [Complex.normSq_apply] at h0
  funext i
  fin_cases i <;>
    simp only [inverseStereographic, inverseDeriv, stereographic, stereographicDeriv,
      Complex.normSq_apply, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, cross_apply,
      Fin.reduceFinMk, cons_val, Pi.add_apply, Pi.zero_apply, zero_mul, one_mul, sub_zero,
      zero_sub] <;>
    field_simp <;>
    ring

private theorem partialDeriv_inverseStereographic {g : (Fin 2 → ℝ) → ℂ}
    {L : (Fin 2 → ℝ) →L[ℝ] ℂ} {x : Fin 2 → ℝ} (hg : HasFDerivAt g L x) (i : Fin 2) :
    partialDeriv i (fun y => inverseStereographic (g y)) x
      = inverseDeriv (g x) (L (Pi.single i 1)) := by
  have hS : DifferentiableAt ℝ (fun y => stereographic (g y)) x :=
    DifferentiableAt.comp (g := stereographic) x
      ((contDiff_stereographic (n := 1)).differentiable one_ne_zero _) hg.differentiableAt
  have hF : DifferentiableAt ℝ (fun y => inverseStereographic (g y)) x := by
    refine differentiableAt_pi.2 fun k => ?_
    fin_cases k <;> simp only [inverseStereographic, Fin.reduceFinMk, cons_val]
    exacts [differentiableAt_pi.1 hS 0, (differentiableAt_pi.1 hS 1).neg,
      (differentiableAt_pi.1 hS 2).neg]
  funext k
  have hk : ∀ k, partialDeriv i (fun y => stereographic (g y) k) x
      = stereographicDeriv (g x) (L (Pi.single i 1)) k := fun k => by
    rw [← partialDeriv_apply_coord hS, partialDeriv_stereographic_comp hg]
  have hneg : ∀ f : (Fin 2 → ℝ) → ℝ, partialDeriv i (fun y => -f y) x = -partialDeriv i f x :=
    fun f => by rw [partialDeriv, fderiv_fun_neg, neg_apply, partialDeriv]
  rw [partialDeriv_apply_coord hF]
  fin_cases k <;>
    simp only [inverseStereographic, inverseDeriv, Fin.reduceFinMk, cons_val, hneg, hk]

/-- `x ↦ iκ z̄/2` as a linear map. -/
private noncomputable def conjCLM (κ : ℝ) : (Fin 2 → ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (κ / 2 * Complex.I)
    + (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight (κ / 2 : ℂ)

private theorem conjCLM_apply (κ : ℝ) (x : Fin 2 → ℝ) :
    conjCLM κ x = κ / 2 * Complex.I * (starRingEnd ℂ) (planeComplex x) := by
  apply Complex.ext <;> simp [conjCLM, planeComplex, mul_comm]

/-- **Solutions of the first order equation**: for `g(x) = iκ z̄/2 + f(z)` with `f` holomorphic
the field `inverseStereographic g` solves `𝒟₁m + m × 𝒟₂m = 0`. -/
theorem firstOrder_inverseStereographic {f : ℂ → ℂ} {f' : ℂ} {x : Fin 2 → ℝ}
    (hf : HasDerivAt f f' (planeComplex x)) (κ : ℝ) :
    firstOrderResidual κ (fun y => inverseStereographic
      (κ / 2 * Complex.I * (starRingEnd ℂ) (planeComplex y) + f (planeComplex y))) x = 0 := by
  set P : (Fin 2 → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)
    + (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight Complex.I
    with hP
  have hPz : ∀ y, P y = planeComplex y := fun y => by
    apply Complex.ext <;> simp [hP, planeComplex]
  set L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ f').restrictScalars ℝ with hL
  have hfL : HasFDerivAt f L (P x) := by
    rw [hPz]
    exact hf.hasFDerivAt.restrictScalars ℝ
  have hg : HasFDerivAt (fun y => κ / 2 * Complex.I * (starRingEnd ℂ) (planeComplex y)
      + f (planeComplex y)) (conjCLM κ + L ∘L P) x := by
    have h := (conjCLM κ).hasFDerivAt.add (hfL.comp x P.hasFDerivAt)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply, Function.comp_apply, conjCLM_apply, hPz]
  have d0 : (conjCLM κ + L ∘L P) (Pi.single 0 1) = κ / 2 * Complex.I + f' := by
    simp [conjCLM, hL, hP]
  have d1 : (conjCLM κ + L ∘L P) (Pi.single 1 1)
      = Complex.I * (κ / 2 * Complex.I + f') + κ := by
    simp [conjCLM, hL, hP]
    linear_combination (-(κ : ℂ) / 2) * Complex.I_sq
  set g : ℂ := κ / 2 * Complex.I * (starRingEnd ℂ) (planeComplex x) + f (planeComplex x)
  have horth : inverseStereographic g ⬝ᵥ inverseDeriv g (κ / 2 * Complex.I + f') = 0 := by
    set h : ℂ := κ / 2 * Complex.I + f'
    have h2 : HasDerivAt (fun t : ℝ => g + t * h) h 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const h).const_add g
    have h3 := hasDerivAt_stereographic h2
    have h4 := dotProduct_eq_zero_of_hasDerivAt_unit h3
      fun t => stereographic_dotProduct_self _
    simp only [Complex.ofReal_zero, zero_mul, add_zero, dotProduct, Fin.sum_univ_three] at h4
    simp only [inverseStereographic, inverseDeriv, dotProduct, Fin.sum_univ_three, cons_val]
    linear_combination h4
  have hmm := cross_cross_of_orthogonal (inverseStereographic_dotProduct_self g) horth
  have e0 : (Pi.single (Fin.castSucc (0 : Fin 2)) 1 : Fin 3 → ℝ) = ![1, 0, 0] := by
    funext k
    fin_cases k <;> simp
  have e1 : (Pi.single (Fin.castSucc (1 : Fin 2)) 1 : Fin 3 → ℝ) = ![0, 1, 0] := by
    funext k
    fin_cases k <;> simp
  have key := cross_add_inverseDeriv_I g
  unfold firstOrderResidual covariantDeriv
  simp only [partialDeriv_inverseStereographic hg, d0, d1, e0, e1]
  rw [show κ / 2 * Complex.I * (starRingEnd ℂ) (planeComplex x) + f (planeComplex x) = g from rfl]
  change _ + κ • (_ ⨯₃ inverseStereographic g)
    + inverseStereographic g ⨯₃ (_ + κ • (_ ⨯₃ inverseStereographic g)) = 0
  rw [inverseDeriv_add g (Complex.I * (κ / 2 * Complex.I + f')) κ, inverseDeriv_I_mul,
    inverseDeriv_ofReal]
  simp only [map_add, map_smul, hmm]
  have h2 : inverseStereographic g ⨯₃ inverseDeriv g 1 = inverseDeriv g Complex.I := by
    rw [← inverseDeriv_I_mul, mul_one]
  rw [h2]
  linear_combination (norm := module) κ • key

/-! ### The skyrmion of radius `2/κ` -/

/-- The solution with `f = 0`. -/
noncomputable def criticalSkyrmion (κ : ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  inverseStereographic (κ / 2 * Complex.I * (starRingEnd ℂ) (planeComplex x))

theorem firstOrder_criticalSkyrmion (κ : ℝ) (x : Fin 2 → ℝ) :
    firstOrderResidual κ (criticalSkyrmion κ) x = 0 := by
  have h := firstOrder_inverseStereographic (hasDerivAt_const (planeComplex x) (0 : ℂ)) κ
  simp only [add_zero] at h
  exact h

/-- The densities of `criticalSkyrmion` are multiples of one radial profile. -/
private theorem densities_criticalSkyrmion (hκ : κ ≠ 0) (x : Fin 2 → ℝ) :
    let p := powerDensity (2 / κ) 1 (radius x)
    exchangeDensity (criticalSkyrmion κ) x = 2 * p ∧
      chargeDensity (criticalSkyrmion κ) x = -p ∧
      criticalSkyrmion κ x ⬝ᵥ planarCurl (criticalSkyrmion κ) x = 2 / κ * p ∧
      (1 - criticalSkyrmion κ x 2) ^ 2 = 4 / κ ^ 2 * p ∧
      planarCurl (criticalSkyrmion κ) x 2 = -(2 / κ) * p := by
  intro p
  set t : ℝ := κ ^ 2 / 4 * (x 0 ^ 2 + x 1 ^ 2) with ht
  have ht0 : 0 ≤ t := by positivity
  have h1t : 1 + t ≠ 0 := by positivity
  have hp : p = κ ^ 2 / (1 + t) ^ 2 := by
    have e : (radius x / (2 / κ)) ^ 2 = t := by
      rw [div_pow, radius_sq, radiusSq, Fin.sum_univ_two, ht]
      field_simp
      ring
    simp only [p, powerDensity, Nat.sub_self, mul_zero, pow_zero, mul_one, Nat.cast_one, one_pow,
      e]
    field_simp
    ring
  set g : ℂ := κ / 2 * Complex.I * (starRingEnd ℂ) (planeComplex x) with hg
  have hgre : g.re = κ / 2 * x 1 := by simp [hg, planeComplex]
  have hgim : g.im = κ / 2 * x 0 := by simp [hg, planeComplex]
  have hN : Complex.normSq g = t := by
    rw [Complex.normSq_apply, hgre, hgim, ht]
    ring
  have hgd : HasFDerivAt (fun y => κ / 2 * Complex.I * (starRingEnd ℂ) (planeComplex y))
      (conjCLM κ) x := by
    refine (conjCLM κ).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact (conjCLM_apply κ y).symm
  have d : ∀ i, partialDeriv i (criticalSkyrmion κ) x
      = inverseDeriv g (conjCLM κ (Pi.single i 1)) :=
    fun i => partialDeriv_inverseStereographic hgd i
  have d0 : conjCLM κ (Pi.single 0 1) = ⟨0, κ / 2⟩ := by
    apply Complex.ext <;> simp [conjCLM]
  have d1 : conjCLM κ (Pi.single 1 1) = ⟨κ / 2, 0⟩ := by
    apply Complex.ext <;> simp [conjCLM]
  have hm : criticalSkyrmion κ x = inverseStereographic g := rfl
  rw [hp]
  simp only [exchangeDensity, chargeDensity, areaDensity, planarCurl, d, d0, d1, hm]
  simp only [inverseStereographic, inverseDeriv, stereographic, stereographicDeriv, hN, hgre,
    hgim, cross_apply, dotProduct, Fin.sum_univ_three, cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> rw [ht] <;> ring

/-- **The charge of the skyrmion of critical coupling is `-1`.** -/
theorem charge_criticalSkyrmion (hκ : 0 < κ) : charge (criticalSkyrmion κ) = -1 := by
  rw [charge, integral_congr_ae (Eventually.of_forall fun x =>
    (densities_criticalSkyrmion hκ.ne' x).2.1), integral_neg,
    integral_powerDensity (div_pos two_pos hκ) one_pos]
  push_cast
  field_simp

/-- **The energies**: exchange `8πA`, chiral `-16πA`, potential `16πA`, in total `8πA`; and the
boundary term `∫ (∇ × m)_z` is `-8π/κ`, not zero. -/
theorem energies_criticalSkyrmion (A : ℝ) (hκ : 0 < κ) :
    A * (∫ x, exchangeDensity (criticalSkyrmion κ) x) = 8 * π * A ∧
      (∫ x, dmDensity (2 * A * κ) (criticalSkyrmion κ) x) = -(16 * π * A) ∧
      (∫ x, criticalPotential A κ (criticalSkyrmion κ x)) = 16 * π * A ∧
      skyrmionEnergy A (2 * A * κ) (criticalPotential A κ) (criticalSkyrmion κ) = 8 * π * A ∧
      ∫ x, planarCurl (criticalSkyrmion κ) x 2 = -(8 * π / κ) := by
  have hI := integral_powerDensity (div_pos two_pos hκ) one_pos
  have hd := fun x => densities_criticalSkyrmion hκ.ne' x
  have h1 : A * (∫ x, exchangeDensity (criticalSkyrmion κ) x) = 8 * π * A := by
    rw [integral_congr_ae (Eventually.of_forall fun x => (hd x).1), integral_const_mul, hI]
    push_cast
    ring
  have h2 : (∫ x, dmDensity (2 * A * κ) (criticalSkyrmion κ) x) = -(16 * π * A) := by
    have e : ∀ x, dmDensity (2 * A * κ) (criticalSkyrmion κ) x
        = -(4 * A) * powerDensity (2 / κ) 1 (radius x) := fun x => by
      rw [dmDensity, (hd x).2.2.1]
      field_simp
      ring
    rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul, hI]
    push_cast
    ring
  have h3 : (∫ x, criticalPotential A κ (criticalSkyrmion κ x)) = 16 * π * A := by
    have e : ∀ x, criticalPotential A κ (criticalSkyrmion κ x)
        = 4 * A * powerDensity (2 / κ) 1 (radius x) := fun x => by
      rw [criticalPotential, (hd x).2.2.2.1]
      have := hκ.ne'
      field_simp
    rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul, hI]
    push_cast
    ring
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · rw [skyrmionEnergy, h1, h2, h3]
    ring
  · rw [integral_congr_ae (Eventually.of_forall fun x => (hd x).2.2.2.2), integral_const_mul, hI]
    push_cast
    field_simp
    ring

end PhysicsMath.CondensedMatter.Micromagnetism
