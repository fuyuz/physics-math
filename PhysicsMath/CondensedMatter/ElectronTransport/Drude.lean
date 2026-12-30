module

public import PhysicsMath.Mathematics.EuclideanCross
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PhysicsMath.CondensedMatter.ElectronTransport.Boltzmann

/-!
# Drude's law from the Boltzmann equation

Carriers of charge `q` with the parabolic band `ε = ħ²k²/2m` in constant fields `E`, `B`:
`ħk̇ = q (E + v × B)`, `v = ħk/m`. For every even distribution `f₀` the current of the stationary
solution of the Boltzmann equation is `j = q n u`, where `n` is the density and `u` the unique
solution of

`m u/τ = q (E + u × B)`,

exactly, for fields of any strength. Hence `E = (m/(nq²τ)) j - (nq)⁻¹ j × B`: the conductivity
without field is `nq²τ/m`, the resistivity along the current does not depend on `B`, and the Hall
coefficient is `1/(nq)`, which does not depend on `m`, `τ` or `f₀`. For electrons `q = -e`.
For alternating fields see `Electromagnetism/Matter/Response.lean`.

## Physical assumptions
Those of `Boltzmann.lean`, with the parabolic band and the equation of motion
`ħk̇ = q (E + v × B)`.

## Main definitions
- `IsLorentzFlow`; the cross product `cross` is defined in `Mathematics/EuclideanCross.lean`

## Main results
- `exists_isLorentzFlow`: the flow of the characteristics exists
- `IsLorentzFlow.measurePreserving`: it preserves `d³k` (Liouville)
- `drude_law`: **`j = q n u`** for the stationary solution
- `drude_field`, `drude_field_inner_current`, `drude_current_zero_field`

## References
- P. Drude, *Zur Elektronentheorie der Metalle*, Ann. Phys. **306**, 566 (1900)
- E. H. Hall, *On a New Action of the Magnet on Electric Currents*, Am. J. Math. **2**, 287 (1879)
- R. G. Chambers, Proc. Phys. Soc. A **65**, 458 (1952)
-/

@[expose] public section

open MeasureTheory Set Filter Real Matrix
open scoped Topology RealInnerProductSpace

namespace PhysicsMath.CondensedMatter.ElectronTransport

/-- Vectors of space, for the wave number, the velocity and the fields. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

export PhysicsMath.Mathematics (cross)

theorem inner_cross_self (a b : Vec3) : ⟪a, cross a b⟫ = 0 := by
  rw [cross, PiLp.inner_apply]
  have h := dot_self_cross a.ofLp b.ofLp
  simp only [dotProduct] at h
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using h

/-- The vector product with `b`, as a linear map. -/
noncomputable def crossRight (b : Vec3) : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => cross a b
      map_add' := fun a a' => by
        simp only [cross, WithLp.ofLp_add, map_add, LinearMap.add_apply, WithLp.toLp_add]
      map_smul' := fun c a => by
        simp only [cross, WithLp.ofLp_smul, map_smul, LinearMap.smul_apply, WithLp.toLp_smul,
          RingHom.id_apply] }

@[simp]
theorem crossRight_apply (a b : Vec3) : crossRight b a = cross a b := rfl

/-- `Φ` is the flow of the equation of motion `ħ k̇ = q (E + (ħk/m) × B)`. -/
def IsLorentzFlow (q m ħ : ℝ) (E B : Vec3) (Φ : Flow ℝ Vec3) : Prop :=
  ∀ k s, HasDerivAt (fun u => Φ u k) ((q / ħ) • (E + cross ((ħ / m) • Φ s k) B)) s

variable {q m ħ τ : ℝ} {E B : Vec3} {Φ : Flow ℝ Vec3}

/-- The equation of motion as an affine equation `k̇ = (q/m) k × B + (q/ħ) E`. -/
theorem IsLorentzFlow.hasDerivAt (hΦ : IsLorentzFlow q m ħ E B Φ) (hħ : ħ ≠ 0) (k : Vec3)
    (s : ℝ) : HasDerivAt (fun u => Φ u k) ((q / m) • cross (Φ s k) B + (q / ħ) • E) s := by
  refine (hΦ k s).congr_deriv ?_
  have h : cross ((ħ / m) • Φ s k) B = (ħ / m) • cross (Φ s k) B := by
    simp only [← crossRight_apply, map_smul]
  have e : q / ħ * (ħ / m) = q / m := by
    field_simp
  rw [h, smul_add, smul_smul, e, add_comm]

/-- **The flow of the equation of motion exists.** -/
theorem exists_isLorentzFlow (q m ħ : ℝ) (hħ : ħ ≠ 0) (E B : Vec3) :
    ∃ Φ : Flow ℝ Vec3, IsLorentzFlow q m ħ E B Φ := by
  -- the affine equation is linear in `(k, w)` with `w = 1`
  set b : Vec3 := (q / ħ) • E with hb
  set A : Vec3 →L[ℝ] Vec3 := (q / m) • crossRight B with hA
  set L : (Vec3 × ℝ) →L[ℝ] (Vec3 × ℝ) :=
    (A.comp (ContinuousLinearMap.fst ℝ Vec3 ℝ)
      + (ContinuousLinearMap.snd ℝ Vec3 ℝ).smulRight b).prod 0 with hL
  set U : ℝ → (Vec3 × ℝ) →L[ℝ] (Vec3 × ℝ) := fun s => NormedSpace.exp (s • L) with hU
  have dU : ∀ (x : Vec3 × ℝ) (s : ℝ), HasDerivAt (fun u => U u x) (L (U s x)) s := by
    intro x s
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L s).clm_apply (hasDerivAt_const s x)
    refine h.congr_deriv ?_
    rw [map_zero, add_zero]
    rfl
  have U0 : U 0 = 1 := by
    simp only [hU]
    rw [show (0 : ℝ) • L = 0 from zero_smul ℝ L]
    exact NormedSpace.exp_zero (𝔸 := (Vec3 × ℝ) →L[ℝ] (Vec3 × ℝ))
  have Uadd : ∀ s t : ℝ, U (s + t) = U s * U t := by
    intro s t
    have : NormedAlgebra ℚ ((Vec3 × ℝ) →L[ℝ] (Vec3 × ℝ)) := .restrictScalars ℚ ℝ _
    have comm : Commute (s • L) (t • L) := by
      refine ContinuousLinearMap.ext fun x => ?_
      change (s • L) ((t • L) x) = (t • L) ((s • L) x)
      simp only [_root_.smul_apply, map_smul]
      exact smul_comm _ _ _
    simp only [hU]
    rw [show (s + t) • L = s • L + t • L from add_smul s t L]
    exact NormedSpace.exp_add_of_commute comm
  have second : ∀ (k : Vec3) (s : ℝ), (U s (k, 1)).2 = 1 := by
    intro k s
    have d : ∀ t, HasDerivAt (fun u => (U u (k, 1)).2) 0 t := fun t =>
      ((ContinuousLinearMap.snd ℝ Vec3 ℝ).hasFDerivAt.comp_hasDerivAt t (dU (k, 1) t)).congr_deriv
        (by simp [hL])
    have h := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
      (fun t => (d t).deriv) s 0
    rw [h, U0]
    simp
  have pair : ∀ (k : Vec3) (s : ℝ), ((U s (k, 1)).1, (1 : ℝ)) = U s (k, 1) :=
    fun k s => Prod.ext rfl (second k s).symm
  have dk : ∀ (k : Vec3) (s : ℝ),
      HasDerivAt (fun u => (U u (k, 1)).1) (A (U s (k, 1)).1 + b) s := by
    intro k s
    refine ((ContinuousLinearMap.fst ℝ Vec3 ℝ).hasFDerivAt.comp_hasDerivAt s
      (dU (k, 1) s)).congr_deriv ?_
    simp [hL, second]
  have cont : Continuous (Function.uncurry fun (s : ℝ) (k : Vec3) => (U s (k, 1)).1) := by
    have hc : Continuous U := by
      have : NormedAlgebra ℚ ((Vec3 × ℝ) →L[ℝ] (Vec3 × ℝ)) := .restrictScalars ℚ ℝ _
      exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact ((hc.comp continuous_fst).clm_apply (continuous_snd.prodMk continuous_const)).fst
  refine ⟨{ toFun := fun s k => (U s (k, 1)).1
            cont' := cont
            map_add' := fun s t k => by
              simp only [pair]
              rw [Uadd]
              rfl
            map_zero' := fun k => by simp [U0] }, fun k s => ?_⟩
  refine (dk k s).congr_deriv ?_
  have h : cross ((ħ / m) • (U s (k, 1)).1) B = (ħ / m) • cross (U s (k, 1)).1 B := by
    simp only [← crossRight_apply, map_smul]
  have e : q / ħ * (ħ / m) = q / m := by
    field_simp
  change A (U s (k, 1)).1 + b = (q / ħ) • (E + cross ((ħ / m) • (U s (k, 1)).1) B)
  rw [h, smul_add, smul_smul, e, add_comm]
  rfl

/-- A solution of `w' = (q/m) w × B` keeps its length: the magnetic force does no work. -/
theorem norm_eq_of_hasDerivAt_cross {c : ℝ} {w : ℝ → Vec3}
    (h : ∀ s, HasDerivAt w (c • cross (w s) B) s) (s : ℝ) : ‖w s‖ = ‖w 0‖ := by
  have d : ∀ t, HasDerivAt (fun u => ‖w u‖ ^ 2) 0 t := by
    intro t
    refine (h t).norm_sq.congr_deriv ?_
    rw [real_inner_smul_right, inner_cross_self, mul_zero, mul_zero]
  have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) s 0
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e

/-- The flow keeps the distance of two wave vectors. -/
theorem IsLorentzFlow.isometry (hΦ : IsLorentzFlow q m ħ E B Φ) (hħ : ħ ≠ 0) (s : ℝ) :
    Isometry (Φ s) := by
  refine Isometry.of_dist_eq fun k k' => ?_
  have h : ∀ t, HasDerivAt (fun u => Φ u k - Φ u k')
      ((q / m) • cross (Φ t k - Φ t k') B) t := by
    intro t
    refine ((hΦ.hasDerivAt hħ k t).sub (hΦ.hasDerivAt hħ k' t)).congr_deriv ?_
    simp only [← crossRight_apply, map_sub, smul_sub]
    abel
  rw [dist_eq_norm, dist_eq_norm, norm_eq_of_hasDerivAt_cross h s, Φ.map_zero_apply,
    Φ.map_zero_apply]

/-- The flow as an isometry of the wave vectors. -/
noncomputable def IsLorentzFlow.isometryEquiv (hΦ : IsLorentzFlow q m ħ E B Φ) (hħ : ħ ≠ 0)
    (s : ℝ) : Vec3 ≃ᵢ Vec3 where
  toFun := Φ s
  invFun := Φ (-s)
  left_inv k := by
    have h := Φ.map_add (-s) s k
    rw [neg_add_cancel, Φ.map_zero_apply] at h
    exact h.symm
  right_inv k := by
    have h := Φ.map_add s (-s) k
    rw [add_neg_cancel, Φ.map_zero_apply] at h
    exact h.symm
  isometry_toFun := hΦ.isometry hħ s

/-- **Liouville's theorem**: the flow preserves the measure of the wave vectors. -/
theorem IsLorentzFlow.measurePreserving (hΦ : IsLorentzFlow q m ħ E B Φ) (hħ : ħ ≠ 0) (s : ℝ) :
    MeasurePreserving (Φ s) (stateMeasure Vec3 3) (stateMeasure Vec3 3) := by
  refine MeasurePreserving.smul_measure ?_ _
  set e := (hΦ.isometryEquiv hħ s).toRealAffineIsometryEquiv with he
  have h : (Φ s : Vec3 → Vec3) = fun k => e.linearIsometryEquiv k + Φ s 0 := by
    funext k
    have h1 := e.map_vadd 0 k
    simp only [vadd_eq_add, add_zero] at h1
    exact h1
  rw [h]
  exact (measurePreserving_add_right volume (Φ s 0)).comp e.linearIsometryEquiv.measurePreserving

/-- The distance from the starting point grows at most linearly. -/
theorem IsLorentzFlow.norm_apply_zero_le (hΦ : IsLorentzFlow q m ħ E B Φ) (hħ : ħ ≠ 0)
    {s : ℝ} (hs : 0 ≤ s) : ‖Φ s 0‖ ≤ ‖(q / ħ) • E‖ * s := by
  -- the rate of change of the wave number keeps its length
  set w := fun t => (q / m) • cross (Φ t 0) B + (q / ħ) • E with hw
  have dw : ∀ t, HasDerivAt w ((q / m) • cross (w t) B) t := by
    intro t
    have h := ((crossRight B).hasFDerivAt.comp_hasDerivAt t (hΦ.hasDerivAt hħ 0 t)).const_smul
      (q / m)
    exact (h.add_const ((q / ħ) • E)).congr_deriv rfl
  have len : ∀ t, ‖w t‖ = ‖(q / ħ) • E‖ := by
    intro t
    rw [norm_eq_of_hasDerivAt_cross dw t]
    have h0 : cross 0 B = 0 := by rw [← crossRight_apply, map_zero]
    simp [hw, h0]
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => Φ t 0) (a := 0) (b := s)
    (fun t _ => (hΦ.hasDerivAt hħ 0 t).hasDerivWithinAt) (fun t _ => (len t).le) s
    (right_mem_Icc.2 hs)
  simpa only [Φ.map_zero_apply, sub_zero] using h

/-- The equation `m u/τ = q (E + u × B)` of the drift velocity has at most one solution. -/
theorem drift_unique (hm : 0 < m) (hτ : 0 < τ) {u u' : Vec3}
    (hu : (m / τ) • u = q • (E + cross u B)) (hu' : (m / τ) • u' = q • (E + cross u' B)) :
    u = u' := by
  have h : (m / τ) • (u - u') = q • cross (u - u') B := by
    rw [smul_sub, hu, hu']
    simp only [← crossRight_apply, map_sub, smul_add, smul_sub]
    abel
  have h2 := congrArg (fun v => ⟪u - u', v⟫) h
  simp only [real_inner_smul_right, inner_cross_self, mul_zero] at h2
  have h3 : ⟪u - u', u - u'⟫ = 0 := (mul_eq_zero.1 h2).resolve_left (div_pos hm hτ).ne'
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h3)

/-- A bound `C s` on a continuous function makes it integrable with the weight `e^{-s/τ}/τ`. -/
private theorem integrableOn_exp_div_smul {V : ℝ → Vec3} (hτ : 0 < τ) (contV : Continuous V)
    {C : ℝ} (boundV : ∀ s, 0 ≤ s → ‖V s‖ ≤ C * s) :
    IntegrableOn (fun s => (exp (-s / τ) / τ) • V s) (Ioi 0) := by
  refine Integrable.mono' ((integrableOn_mul_exp_div hτ).const_mul C)
    (((by fun_prop : Continuous fun s => exp (-s / τ) / τ).smul contV).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s (hs : 0 < s) => ?_)
  have w0 : 0 ≤ exp (-s / τ) / τ := div_nonneg (exp_pos _).le hτ.le
  rw [norm_smul, norm_of_nonneg w0]
  exact (mul_le_mul_of_nonneg_left (boundV s hs.le) w0).trans_eq (by ring)

/-- **Integration by parts**: the mean over the times `s` with the weight `e^{-s/τ}/τ` of a
velocity `V` with `V' = (q/m)(E + V × B)` and `V 0 = 0` obeys Drude's equation. -/
private theorem drift_mean_eq {V : ℝ → Vec3} (hτ : 0 < τ) (hm : 0 < m)
    (dV : ∀ s, HasDerivAt V ((q / m) • (E + cross (V s) B)) s) (V0 : V 0 = 0) {C : ℝ}
    (boundV : ∀ s, 0 ≤ s → ‖V s‖ ≤ C * s) :
    (m / τ) • (∫ s in Ioi (0 : ℝ), (exp (-s / τ) / τ) • V s)
      = q • (E + cross (∫ s in Ioi (0 : ℝ), (exp (-s / τ) / τ) • V s) B) := by
  have contV : Continuous V := continuous_iff_continuousAt.2 fun s => (dV s).continuousAt
  have wint := integrableOn_exp_div hτ
  have wV := integrableOn_exp_div_smul hτ contV boundV
  set u := ∫ s in Ioi (0 : ℝ), (exp (-s / τ) / τ) • V s with hu
  have dF : ∀ s, HasDerivAt (fun t => exp (-t / τ) • V t)
      ((q * τ / m) • ((exp (-s / τ) / τ) • E + crossRight B ((exp (-s / τ) / τ) • V s))
        - (exp (-s / τ) / τ) • V s) s := by
    intro s
    have de : HasDerivAt (fun t => exp (-t / τ)) (exp (-s / τ) * (-1 / τ)) s :=
      ((hasDerivAt_id s).neg.div_const τ).exp
    refine (de.smul (dV s)).congr_deriv ?_
    have e1 : q * τ / m * (exp (-s / τ) / τ) = exp (-s / τ) * (q / m) := by
      field_simp
    have e2 : exp (-s / τ) * (-1 / τ) = -(exp (-s / τ) / τ) := by ring
    rw [map_smul, ← smul_add, smul_smul (q * τ / m), e1, e2, neg_smul, ← sub_eq_add_neg,
      mul_smul, crossRight_apply]
  have wc : IntegrableOn (fun s => crossRight B ((exp (-s / τ) / τ) • V s)) (Ioi 0) :=
    (crossRight B).integrable_comp wV
  have wE : IntegrableOn (fun s => (exp (-s / τ) / τ) • E) (Ioi 0) := wint.smul_const E
  have sum : IntegrableOn (fun s => (q * τ / m) • ((exp (-s / τ) / τ) • E
      + crossRight B ((exp (-s / τ) / τ) • V s))) (Ioi 0) := (wE.add wc).smul (q * τ / m)
  have dint := sum.sub wV
  have lim : Tendsto (fun t => exp (-t / τ) • V t) atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.atTop_div_const hτ)
    refine squeeze_zero_norm' ?_ (by simpa using h.const_mul (C * τ))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [norm_smul, norm_of_nonneg (exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (boundV t ht) (exp_pos _).le).trans_eq ?_
    simp only [neg_div]
    field_simp
  have ftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => dF s) dint lim
  rw [V0, smul_zero, sub_zero, integral_sub sum wV, integral_smul, integral_add wE wc,
    integral_smul_const, integral_exp_div hτ, one_smul,
    (crossRight B).integral_comp_comm wV, ← hu, sub_eq_zero] at ftc
  have e : m / τ * (q * τ / m) = q := by
    field_simp
  calc (m / τ) • u = (m / τ) • ((q * τ / m) • (E + crossRight B u)) := by rw [ftc]
    _ = q • (E + cross u B) := by rw [smul_smul, e, crossRight_apply]

/-- `‖Φ s k‖` grows at most linearly. -/
private theorem IsLorentzFlow.norm_apply_le (hΦ : IsLorentzFlow q m ħ E B Φ) (hħ : ħ ≠ 0)
    {s : ℝ} (hs : 0 ≤ s) (k : Vec3) : ‖Φ s k‖ ≤ ‖(q / ħ) • E‖ * s + ‖k‖ := by
  have h := (hΦ.isometry hħ s).dist_eq k 0
  rw [dist_eq_norm, dist_eq_norm, sub_zero] at h
  have t := norm_add_le (Φ s k - Φ s 0) (Φ s 0)
  rw [sub_add_cancel, h] at t
  linarith [hΦ.norm_apply_zero_le hħ hs]

/-- **The mean wave vector of an even distribution** moves like the single wave vector that starts
at rest. -/
private theorem IsLorentzFlow.integral_smul_apply (hΦ : IsLorentzFlow q m ħ E B Φ) (hħ : ħ ≠ 0)
    {f₀ : Vec3 → ℝ} (heven : ∀ k, f₀ (-k) = f₀ k) (h0 : Integrable f₀ (stateMeasure Vec3 3))
    (h1 : Integrable (fun k => ‖k‖ * f₀ k) (stateMeasure Vec3 3)) {s : ℝ} (hs : 0 ≤ s) :
    ∫ k, f₀ k • Φ s k ∂stateMeasure Vec3 3 = (∫ k, f₀ k ∂stateMeasure Vec3 3) • Φ s 0 := by
  set μ := stateMeasure Vec3 3 with hμ
  have odd : ∀ (s : ℝ) (k : Vec3), Φ s k - Φ s 0 + (Φ s (-k) - Φ s 0) = 0 := by
    intro s k
    have h : ∀ t, HasDerivAt (fun u => Φ u k - Φ u 0 + (Φ u (-k) - Φ u 0))
        ((q / m) • cross (Φ t k - Φ t 0 + (Φ t (-k) - Φ t 0)) B) t := by
      intro t
      refine (((hΦ.hasDerivAt hħ k t).sub (hΦ.hasDerivAt hħ 0 t)).add
        ((hΦ.hasDerivAt hħ (-k) t).sub (hΦ.hasDerivAt hħ 0 t))).congr_deriv ?_
      simp only [← crossRight_apply, map_add, map_sub, smul_add, smul_sub]
      abel
    have e := norm_eq_of_hasDerivAt_cross h s
    simp only [Φ.map_zero_apply, sub_zero, add_neg_cancel, norm_zero] at e
    exact norm_eq_zero.1 e
  have normle : ∀ s, 0 ≤ s → ∀ k, ‖Φ s k‖ ≤ ‖(q / ħ) • E‖ * s + ‖k‖ := by
    intro s hs k
    have h := (hΦ.isometry hħ s).dist_eq k 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at h
    have t := norm_add_le (Φ s k - Φ s 0) (Φ s 0)
    rw [sub_add_cancel, h] at t
    linarith [hΦ.norm_apply_zero_le hħ hs]
  have int1 : ∀ s, 0 ≤ s → Integrable (fun k => f₀ k • Φ s k) μ := by
    intro s hs
    refine Integrable.mono' ((h0.norm.const_mul (‖(q / ħ) • E‖ * s)).add h1.norm)
      (h0.aestronglyMeasurable.smul
        (Φ.continuous continuous_const continuous_id).aestronglyMeasurable)
      (ae_of_all _ fun k => ?_)
    rw [norm_smul, Pi.add_apply, Real.norm_eq_abs, norm_mul, norm_norm, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (normle s hs k) (abs_nonneg _)).trans_eq (by ring)
  have int1 : Integrable (fun k => f₀ k • Φ s k) μ := by
    refine Integrable.mono' ((h0.norm.const_mul (‖(q / ħ) • E‖ * s)).add h1.norm)
      (h0.aestronglyMeasurable.smul
        (Φ.continuous continuous_const continuous_id).aestronglyMeasurable)
      (ae_of_all _ fun k => ?_)
    rw [norm_smul, Pi.add_apply, Real.norm_eq_abs, norm_mul, norm_norm, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hΦ.norm_apply_le hħ hs k) (abs_nonneg _)).trans_eq
      (by ring)
  have neg : MeasurePreserving (Neg.neg : Vec3 → Vec3) μ μ := by
    rw [hμ, stateMeasure]
    exact (Measure.measurePreserving_neg volume).smul_measure _
  have i0 : Integrable (fun k => f₀ k • Φ s 0) μ := h0.smul_const _
  have io : Integrable (fun k => f₀ k • (Φ s k - Φ s 0)) μ := by
    simp only [smul_sub]
    exact int1.sub i0
  have zero : ∫ k, f₀ k • (Φ s k - Φ s 0) ∂μ = 0 := by
    have h := neg.integral_comp (MeasurableEquiv.neg Vec3).measurableEmbedding
      fun k => f₀ k • (Φ s k - Φ s 0)
    have e : (fun k => f₀ (-k) • (Φ s (-k) - Φ s 0))
        = fun k => -(f₀ k • (Φ s k - Φ s 0)) := by
      funext k
      rw [heven, eq_neg_of_add_eq_zero_right (odd s k), smul_neg]
    rw [e, integral_neg] at h
    have two : (2 : ℝ) • ∫ k, f₀ k • (Φ s k - Φ s 0) ∂μ = 0 := by
      rw [two_smul]
      nth_rw 1 [← h]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 two).resolve_left two_ne_zero
  have e : (fun k => f₀ k • Φ s k) = fun k => f₀ k • (Φ s k - Φ s 0) + f₀ k • Φ s 0 := by
    funext k
    rw [← smul_add, sub_add_cancel]
  rw [e, integral_add io i0, zero, zero_add, integral_smul_const]

/-- The integrand of the current in Chambers' distribution is integrable over times and wave
vectors. -/
private theorem IsLorentzFlow.integrable_chambers (hΦ : IsLorentzFlow q m ħ E B Φ) (hτ : 0 < τ)
    (hm : 0 < m) (hħ : 0 < ħ) {f₀ : Vec3 → ℝ} (h0 : Integrable f₀ (stateMeasure Vec3 3))
    (h1 : Integrable (fun k => ‖k‖ * f₀ k) (stateMeasure Vec3 3)) :
    Integrable (fun p : ℝ × Vec3 => (exp (-p.1 / τ) / τ * f₀ p.2) • (ħ / m) • Φ p.1 p.2)
      ((volume.restrict (Ioi 0)).prod (stateMeasure Vec3 3)) := by
  set μ := stateMeasure Vec3 3 with hμ
  have : SFinite μ := by
    rw [hμ, stateMeasure]
    infer_instance
  have wint := integrableOn_exp_div hτ
  have a : Integrable (fun p : ℝ × Vec3 => p.1 * (exp (-p.1 / τ) / τ) * ‖f₀ p.2‖)
      ((volume.restrict (Ioi 0)).prod μ) := (integrableOn_mul_exp_div hτ).mul_prod h0.norm
  have b : Integrable (fun p : ℝ × Vec3 => (exp (-p.1 / τ) / τ) * ‖‖p.2‖ * f₀ p.2‖)
      ((volume.restrict (Ioi 0)).prod μ) := wint.mul_prod h1.norm
  refine Integrable.mono' (((a.const_mul ‖(q / ħ) • E‖).add b).const_mul (ħ / m)) ?_ ?_
  · refine AEStronglyMeasurable.smul (AEStronglyMeasurable.mul
      (by fun_prop : Continuous fun p : ℝ × Vec3 => exp (-p.1 / τ) / τ).aestronglyMeasurable
      h0.aestronglyMeasurable.comp_snd) ?_
    exact ((Φ.continuous continuous_fst continuous_snd).const_smul (ħ / m)).aestronglyMeasurable
  · have pos : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ))).prod μ, 0 < p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    refine pos.mono fun p hp => ?_
    have w0 : 0 ≤ exp (-p.1 / τ) / τ := div_nonneg (exp_pos _).le hτ.le
    rw [norm_smul, norm_smul, norm_mul, norm_of_nonneg w0, norm_of_nonneg (div_pos hħ hm).le,
      Pi.add_apply, norm_mul ‖p.2‖, norm_norm]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hΦ.norm_apply_le hħ.ne' hp.le p.2)
      (div_pos hħ hm).le) (mul_nonneg w0 (norm_nonneg _))).trans_eq ?_
    ring

/-- **Drude's law** from the Boltzmann equation: the current of the stationary solution for an even
distribution `f₀` of density `n` is `j = q n u`, where `u` solves `m u/τ = q (E + u × B)`. -/
theorem drude_law (hτ : 0 < τ) (hm : 0 < m) (hħ : 0 < ħ) (hΦ : IsLorentzFlow q m ħ E B Φ)
    {f₀ : Vec3 → ℝ} (heven : ∀ k, f₀ (-k) = f₀ k) (h0 : Integrable f₀ (stateMeasure Vec3 3))
    (h1 : Integrable (fun k => ‖k‖ * f₀ k) (stateMeasure Vec3 3)) :
    ∃ u : Vec3, (m / τ) • u = q • (E + cross u B) ∧
      currentDensity q (stateMeasure Vec3 3) (fun k => (ħ / m) • k) (chambers τ Φ f₀)
        = (q * carrierDensity (stateMeasure Vec3 3) f₀) • u := by
  set μ := stateMeasure Vec3 3 with hμ
  have : SFinite μ := by
    rw [hμ, stateMeasure]
    infer_instance
  have liou : ∀ s, MeasurePreserving (Φ s) μ μ := fun s => hΦ.measurePreserving hħ.ne' s
  -- the velocity of a carrier that started at rest
  set V : ℝ → Vec3 := fun s => (ħ / m) • Φ s 0 with hV
  have dV : ∀ s, HasDerivAt V ((q / m) • (E + cross (V s) B)) s := by
    intro s
    refine ((hΦ 0 s).const_smul (ħ / m)).congr_deriv ?_
    have e : ħ / m * (q / ħ) = q / m := by
      field_simp
    rw [smul_smul, e]
  set C : ℝ := ħ / m * ‖(q / ħ) • E‖ with hC
  have boundV : ∀ s, 0 ≤ s → ‖V s‖ ≤ C * s := by
    intro s hs
    rw [hV, hC]
    rw [norm_smul, norm_of_nonneg (div_pos hħ hm).le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hΦ.norm_apply_zero_le hħ.ne' hs) (div_pos hħ hm).le
  have C0 : 0 ≤ C := mul_nonneg (div_pos hħ hm).le (norm_nonneg _)
  set u := ∫ s in Ioi (0 : ℝ), (exp (-s / τ) / τ) • V s with hu
  have eq : (m / τ) • u = q • (E + cross u B) :=
    drift_mean_eq hτ hm dV (by simp [hV]) boundV
  refine ⟨u, eq, ?_⟩
  rw [currentDensity, integral_chambers_smul liou (hΦ.integrable_chambers hτ hm hħ h0 h1)]
  have inner : ∫ s in Ioi (0 : ℝ), (exp (-s / τ) / τ) • ∫ k, f₀ k • (ħ / m) • Φ s k ∂μ
      = (∫ k, f₀ k ∂μ) • u := by
    rw [hu, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => ?_
    have mean : ∫ k, f₀ k • (ħ / m) • Φ s k ∂μ = (∫ k, f₀ k ∂μ) • V s := by
      simp only [smul_comm _ (ħ / m)]
      rw [integral_smul, hΦ.integral_smul_apply hħ.ne' heven h0 h1 hs.le, hV]
      exact smul_comm _ _ _
    rw [mean]
    exact smul_comm _ _ _
  rw [inner, smul_smul, carrierDensity]
  congr 1
  ring

/-- **The field for a given current** `j = q n u`:
`E = (m/(nq²τ)) j - (nq)⁻¹ j × B`, Hall's effect with the coefficient `1/(nq)`. -/
theorem drude_field {n : ℝ} (hq : q ≠ 0) (hn : n ≠ 0) {u : Vec3}
    (hu : (m / τ) • u = q • (E + cross u B)) :
    E = (m / (n * q ^ 2 * τ)) • ((q * n) • u) - (n * q)⁻¹ • cross ((q * n) • u) B := by
  have h1 : (n * q)⁻¹ • cross ((q * n) • u) B = cross u B := by
    have e : (n * q)⁻¹ * (q * n) = 1 := by
      field_simp
    rw [← crossRight_apply, map_smul, smul_smul, e, one_smul, crossRight_apply]
  have h2 : (m / (n * q ^ 2 * τ)) • ((q * n) • u) = E + cross u B := by
    have e : m / (n * q ^ 2 * τ) * (q * n) = q⁻¹ * (m / τ) := by
      rcases eq_or_ne τ 0 with rfl | hτ
      · simp
      · field_simp
    rw [smul_smul, e, mul_smul, hu, smul_smul, inv_mul_cancel₀ hq, one_smul]
  rw [h1, h2, add_sub_cancel_right]

/-- **No magnetoresistance**: the component of the field along the current,
`E · j = ρ j²` with `ρ = m/(nq²τ)`, does not depend on `B`. -/
theorem drude_field_inner_current {n : ℝ} (hq : q ≠ 0) (hn : n ≠ 0) {u j : Vec3}
    (hu : (m / τ) • u = q • (E + cross u B)) (hj : j = (q * n) • u) :
    ⟪j, E⟫ = m / (n * q ^ 2 * τ) * ‖j‖ ^ 2 := by
  have h := drude_field hq hn hu
  rw [← hj] at h
  conv_lhs => rw [h]
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_cross_self, mul_zero,
    sub_zero, real_inner_self_eq_norm_sq]

/-- **Ohm's law** without magnetic field: `j = σ₀ E` with `σ₀ = nq²τ/m`. -/
theorem drude_current_zero_field {n : ℝ} (hm : m ≠ 0) (hτ : τ ≠ 0) {u : Vec3}
    (hu : (m / τ) • u = q • (E + cross u 0)) :
    (q * n) • u = (n * q ^ 2 * τ / m) • E := by
  have h0 : cross u 0 = 0 := by
    simp [cross]
  rw [h0, add_zero] at hu
  have h := congrArg (fun v => (τ / m) • v) hu
  have e : τ / m * (m / τ) = 1 := by
    field_simp
  simp only [smul_smul, e, one_smul] at h
  rw [h, smul_smul]
  congr 1
  ring

end PhysicsMath.CondensedMatter.ElectronTransport
