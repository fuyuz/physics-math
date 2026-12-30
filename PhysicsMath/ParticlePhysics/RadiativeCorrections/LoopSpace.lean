module

public import PhysicsMath.ParticlePhysics.RadiativeCorrections.LoopIntegral

/-!
# The loop integral of the vertex: the integral over space

After the integral over `k⁰` (`LoopIntegral.lean`), the integrals over the space part of `k` and
over Feynman's parameters can be exchanged, since the difference of the two masses decays fast
enough. After the shift `l = 𝐤 + y 𝐪 - z 𝐩` the terms that are odd in `l` vanish, and of the
quadratic ones only the trace survives. The result, for a numerator
`N(k) = c + b_α k^α + a_αβ k^α k^β`, is

`∫d³k ∫dk⁰ N(k)[...] = -iπ² ∫ N(z p - y q) (1/(Δ_M - iε) - 1/(Δ_Λ - iε))
  + (πi/4) (η^αβ a_αβ) ∫ J`,

with the integrals over the triangle of Feynman's parameters and `J(y, z)` the difference of two
divergent integrals, `radialRemainder`. Only the trace `η^αβ a_αβ` of the quadratic part enters:
the result is Lorentz covariant.

## Physical assumptions
None beyond the choice of the integral, see `LoopIntegral.lean`.

## Main definitions
- `radialRemainder Δ₁ Δ₂ ε = ∫ d³l [(|l|² + Δ₁ - iε)^(-3/2) - (|l|² + Δ₂ - iε)^(-3/2)]`

## Main results
- `integrable_loopIntegral_space`: the integral over space converges absolutely
- `loopIntegral_quadraticNumerator`: the value of the loop integral

## References
- W. Pauli, F. Villars, *On the Invariant Regularization in Relativistic Quantum Theory*,
  Rev. Mod. Phys. 21, 434 (1949)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.RadiativeCorrections

open MeasureTheory Complex Set PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped Real

/-- `J = ∫ d³l [(|l|² + Δ₁ - iε)^(-3/2) - (|l|² + Δ₂ - iε)^(-3/2)]`. -/
noncomputable def radialRemainder (Δ₁ Δ₂ ε : ℝ) : ℂ :=
  ∫ l : Momentum, (shellShift Δ₁ ε l ^ (-(3 / 2) : ℂ) - shellShift Δ₂ ε l ^ (-(3 / 2) : ℂ))

private theorem continuous_shellShift_cpow {X : Type*} [TopologicalSpace X] {Δ : X → ℝ}
    {l : X → Momentum} (hΔ : Continuous Δ) (hl : Continuous l) {ε : ℝ} (hε : 0 < ε) (c : ℂ) :
    Continuous fun x => shellShift (Δ x) ε (l x) ^ c := by
  refine Continuous.cpow ?_ continuous_const fun x => ofReal_sub_mul_I_mem_slitPlane _ hε
  unfold shellShift
  fun_prop

/-- The difference of a power of `s` for the two masses, uniformly over the triangle. -/
private theorem norm_shellShift_cpow_sub_le (m M Λ : ℝ) {q2 ε : ℝ} (hq : q2 ≤ 0) (hε : 0 < ε)
    {r : ℝ × ℝ} (hr : r ∈ unitTriangle) (l : Momentum) {e : ℝ} (he : e ≤ 0) :
    ‖shellShift (feynmanMass m M q2 r.1 r.2) ε l ^ (e : ℂ)
      - shellShift (feynmanMass m Λ q2 r.1 r.2) ε l ^ (e : ℂ)‖
      ≤ |e| * ((min ε 1 / 2) ^ (e - 1) * (1 + ‖l‖ ^ 2) ^ (e - 1)) * |M ^ 2 - Λ ^ 2| := by
  have hκ0 : 0 < min ε 1 / 2 := half_pos (lt_min hε one_pos)
  have h1 : (0 : ℝ) < 1 + ‖l‖ ^ 2 := by positivity
  have h := norm_cpow_sub_cpow_le (T := ‖l‖ ^ 2) (u := ‖l‖ ^ 2 + feynmanMass m M q2 r.1 r.2)
    (v := ‖l‖ ^ 2 + feynmanMass m Λ q2 r.1 r.2) (sq_nonneg _)
    (le_add_of_nonneg_right (feynmanMass_nonneg m M hq hr))
    (le_add_of_nonneg_right (feynmanMass_nonneg m Λ hq hr)) hε he
  rw [Real.mul_rpow hκ0.le h1.le] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have e1 : ‖l‖ ^ 2 + feynmanMass m M q2 r.1 r.2 - (‖l‖ ^ 2 + feynmanMass m Λ q2 r.1 r.2)
      = r.2 * (M ^ 2 - Λ ^ 2) := by
    simp only [feynmanMass]
    ring
  obtain ⟨hy, hz, hyz⟩ := hr
  rw [e1, abs_mul, abs_of_nonneg hz]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

/-- The remainder of the quadratic part is integrable over Feynman's parameters. -/
theorem integrableOn_radialRemainder (m M Λ : ℝ) {q2 ε : ℝ} (hq : q2 ≤ 0) (hε : 0 < ε) :
    IntegrableOn (fun r : ℝ × ℝ => radialRemainder (feynmanMass m M q2 r.1 r.2)
      (feynmanMass m Λ q2 r.1 r.2) ε) unitTriangle := by
  have hκ0 : 0 < min ε 1 / 2 := half_pos (lt_min hε one_pos)
  have hΔc : ∀ M' : ℝ, Continuous fun w : Momentum × (ℝ × ℝ) =>
      feynmanMass m M' q2 w.2.1 w.2.2 := fun M' => by
    unfold feynmanMass
    fun_prop
  have h : Integrable (fun w : Momentum × (ℝ × ℝ) =>
      shellShift (feynmanMass m M q2 w.2.1 w.2.2) ε w.1 ^ (-(3 / 2) : ℂ)
        - shellShift (feynmanMass m Λ q2 w.2.1 w.2.2) ε w.1 ^ (-(3 / 2) : ℂ))
      (volume.prod (volume.restrict unitTriangle)) := by
    have hbound : Integrable (fun w : Momentum × (ℝ × ℝ) =>
        3 / 2 * (min ε 1 / 2) ^ (-(5 / 2) : ℝ) * |M ^ 2 - Λ ^ 2|
          * (1 + ‖w.1‖ ^ 2) ^ (-(5 : ℝ) / 2) * 1)
        (volume.prod (volume.restrict unitTriangle)) :=
      ((integrable_rpow_neg_one_add_norm_sq (E := Momentum) (μ := volume) (r := 5)
        (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul _).mul_prod
        (integrable_const 1)
    refine hbound.mono' ((continuous_shellShift_cpow (hΔc M) continuous_fst hε _).sub
      (continuous_shellShift_cpow (hΔc Λ) continuous_fst hε _)).aestronglyMeasurable ?_
    have hae : ∀ᵐ w : Momentum × (ℝ × ℝ) ∂volume.prod (volume.restrict unitTriangle),
        w.2 ∈ unitTriangle :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_unitTriangle)
    filter_upwards [hae] with w hw
    obtain ⟨l, r⟩ := w
    have h1 : (0 : ℝ) < 1 + ‖l‖ ^ 2 := by positivity
    have h32 := norm_shellShift_cpow_sub_le m M Λ hq hε hw l (e := -(3 / 2)) (by norm_num)
    have c32 : (((-(3 / 2)) : ℝ) : ℂ) = -(3 / 2) := by push_cast; ring
    have e52 : (-(3 / 2) - 1 : ℝ) = -(5 : ℝ) / 2 := by norm_num
    have a32 : |(-(3 / 2) : ℝ)| = 3 / 2 := by norm_num
    rw [c32, e52, a32] at h32
    refine h32.trans_eq ?_
    ring_nf
  exact h.integral_prod_right

/-- The sum of the norms of the coefficients. -/
private noncomputable def coefficientNorm (c : ℂ) (b : Fin 4 → ℂ) (a : Fin 4 → Fin 4 → ℂ) : ℝ :=
  ‖c‖ + ∑ i : Fin 3, ‖b i.succ‖ + ∑ i : Fin 3, ∑ j : Fin 3, ‖a i.succ j.succ‖

private theorem norm_spatialPart_le (c : ℂ) (b : Fin 4 → ℂ) (a : Fin 4 → Fin 4 → ℂ)
    (l : Momentum) : ‖spatialPart c b a l‖ ≤ coefficientNorm c b a * (1 + ‖l‖ ^ 2) := by
  have h1 : (1 : ℝ) ≤ 1 + ‖l‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have h2 : ∀ i, ‖(l i : ℂ)‖ ≤ ‖l‖ := fun i => by
    rw [norm_real]
    exact PiLp.norm_apply_le l i
  have h3 : ‖l‖ ≤ 1 + ‖l‖ ^ 2 := by nlinarith [sq_nonneg (‖l‖ - 1)]
  rw [spatialPart, coefficientNorm, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
  refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact le_mul_of_one_le_right (norm_nonneg _) h1
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((h2 i).trans h3) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (mul_le_mul (h2 i) (h2 j) (norm_nonneg _) (norm_nonneg _)).trans ?_
    nlinarith

/-- The integrals that occur are integrable, and the space integral of one summand has the
value that keeps only the constant and the trace of the quadratic part. -/
private theorem integral_energyIntegrated (c : ℂ) (b : Fin 4 → ℂ) (a : Fin 4 → Fin 4 → ℂ)
    {Δ₁ Δ₂ ε : ℝ} (h₁ : 0 ≤ Δ₁) (h₂ : 0 ≤ Δ₂) (hε : 0 < ε) :
    ∫ l : Momentum, energyIntegrated c b a Δ₁ Δ₂ ε l
      = -(I * π ^ 2 / 2) * c * (((Δ₁ : ℂ) - ε * I)⁻¹ - ((Δ₂ : ℂ) - ε * I)⁻¹)
        + π * I / 8 * (∑ α, metricSign α * a α α) * radialRemainder Δ₁ Δ₂ ε := by
  have h5 : ((-5 / 2 : ℝ) : ℂ) = -(5 / 2) := by push_cast; ring
  have h3 : ((-3 / 2 : ℝ) : ℂ) = -(3 / 2) := by push_cast; ring
  set f : ℝ → ℂ := fun r => (((r ^ 2 + Δ₁ : ℝ) : ℂ) - ε * I) ^ (-(5 / 2) : ℂ)
    - (((r ^ 2 + Δ₂ : ℝ) : ℂ) - ε * I) ^ (-(5 / 2) : ℂ) with hf
  have hf0 : Integrable fun l : Momentum => f ‖l‖ := by
    have := integrable_norm_pow_mul_cpow_sub h₁ h₂ hε (n := 5) (by norm_num) (k := 0)
      (by norm_num)
    simpa only [pow_zero, one_mul, h5, hf] using this
  have hf1 : Integrable fun l : Momentum => (‖l‖ : ℂ) * f ‖l‖ := by
    have := integrable_norm_pow_mul_cpow_sub h₁ h₂ hε (n := 5) (by norm_num) (k := 1)
      (by norm_num)
    simpa only [pow_one, h5, hf] using this
  have hf2 : Integrable fun l : Momentum => (‖l‖ : ℂ) ^ 2 * f ‖l‖ := by
    have := integrable_norm_pow_mul_cpow_sub h₁ h₂ hε (n := 5) (by norm_num) (k := 2)
      (by norm_num)
    simpa only [h5, hf] using this
  have hg : Integrable fun l : Momentum =>
      shellShift Δ₁ ε l ^ (-(3 / 2) : ℂ) - shellShift Δ₂ ε l ^ (-(3 / 2) : ℂ) := by
    have := integrable_norm_pow_mul_cpow_sub h₁ h₂ hε (n := 3) (by norm_num) (k := 0)
      (by norm_num)
    simpa only [pow_zero, one_mul, h3, shellShift] using this
  have hsecond : ∫ l : Momentum, (‖l‖ : ℂ) ^ 2 * f ‖l‖ = radialRemainder Δ₁ Δ₂ ε := by
    simp only [hf, radialRemainder, shellShift]
    exact integral_norm_sq_mul_sub_cpow h₁ h₂ hε
  have hzeroth : ∫ l : Momentum, f ‖l‖
      = 4 * π / 3 * (((Δ₁ : ℂ) - ε * I)⁻¹ - ((Δ₂ : ℂ) - ε * I)⁻¹) := by
    have one : ∀ Δ : ℝ, 0 ≤ Δ → Integrable (fun l : Momentum =>
          (((‖l‖ ^ 2 + Δ : ℝ) : ℂ) - ε * I) ^ (-(5 / 2) : ℂ)) ∧
        ∫ l : Momentum, (((‖l‖ ^ 2 + Δ : ℝ) : ℂ) - ε * I) ^ (-(5 / 2) : ℂ)
          = 4 * π / 3 * ((Δ : ℂ) - ε * I)⁻¹ := by
      intro Δ hΔ
      have h := integrable_norm_pow_mul_cpow hΔ hε (n := 5) (k := 0) (by norm_num)
      simp only [pow_zero, one_mul, h5] at h
      refine ⟨h, ?_⟩
      have e : ∀ l : Momentum, ((‖l‖ ^ 2 + Δ : ℝ) : ℂ) - ε * I
          = (‖l‖ : ℂ) ^ 2 + ((Δ : ℂ) - ε * I) := by
        intro l
        push_cast
        ring
      have hs := ofReal_sub_mul_I_mem_slitPlane Δ hε
      simp only [e]
      rw [integral_cpow_neg_five_halves hs]
      have := slitPlane_ne_zero hs
      field_simp
    simp only [hf]
    rw [integral_sub (one Δ₁ h₁).1 (one Δ₂ h₂).1, (one Δ₁ h₁).2, (one Δ₂ h₂).2, mul_sub]
  have hpoly : Integrable fun l : Momentum => spatialPart c b a l * f ‖l‖ := by
    have hco : Continuous (spatialPart c b a) := by
      unfold spatialPart
      fun_prop
    set C := coefficientNorm c b a
    refine ((hf0.norm.const_mul C).add (hf2.norm.const_mul C)).mono'
      (hco.aestronglyMeasurable.mul hf0.1) (ae_of_all _ fun l => ?_)
    rw [norm_mul, Pi.add_apply, norm_mul ((‖l‖ : ℂ) ^ 2), norm_pow, norm_real, norm_norm]
    refine (mul_le_mul_of_nonneg_right (norm_spatialPart_le c b a l)
      (norm_nonneg _)).trans_eq ?_
    ring
  have hfun : ∀ l : Momentum, energyIntegrated c b a Δ₁ Δ₂ ε l
      = -(3 * π * I / 8) * (spatialPart c b a l * f ‖l‖)
        + π * I / 8 * a 0 0 * (shellShift Δ₁ ε l ^ (-(3 / 2) : ℂ)
          - shellShift Δ₂ ε l ^ (-(3 / 2) : ℂ)) := fun l => by
    simp only [energyIntegrated, hf, shellShift]
  rw [integral_congr_ae (ae_of_all _ hfun), integral_add (hpoly.const_mul _) (hg.const_mul _),
    integral_const_mul, integral_const_mul, ← radialRemainder]
  have hq : ∫ l : Momentum, spatialPart c b a l * f ‖l‖
      = c * (∫ l : Momentum, f ‖l‖)
        + (∑ i : Fin 3, a i.succ i.succ) / 3 * ∫ l : Momentum, (‖l‖ : ℂ) ^ 2 * f ‖l‖ :=
    integral_quadratic_mul_radial hf2 hf0 hf1 c (fun i => b i.succ)
      fun i j => a i.succ j.succ
  have htr : ∑ α, (metricSign α : ℂ) * a α α = a 0 0 - ∑ i : Fin 3, a i.succ i.succ := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [metricSign]
    ring
  rw [hq, hzeroth, hsecond, htr]
  ring

section

variable (c : ℂ) (b : Fin 4 → ℂ) (a : Fin 4 → Fin 4 → ℂ) (m M Λ : ℝ) {ε : ℝ}
  (p p' : Momentum)

/-- `q² = (p' - p)²`. -/
local notation "q²" => minkowski (fourMomentum m p' - fourMomentum m p)
  (fourMomentum m p' - fourMomentum m p)

/-- The summand at the Feynman parameters `r`, before the shift of the space part. -/
private noncomputable def summand (ε : ℝ) (r : ℝ × ℝ) (l : Momentum) : ℂ :=
  energyIntegrated
    (quadraticNumerator c b a (loopShift (fourMomentum m p) (fourMomentum m p') r.1 r.2))
    (shiftedLinear b a (loopShift (fourMomentum m p) (fourMomentum m p') r.1 r.2)) a
    (feynmanMass m M q² r.1 r.2) (feynmanMass m Λ q² r.1 r.2) ε l

/-- The shifted summand is absolutely integrable over space and Feynman's parameters. -/
private theorem integrable_summand (hε : 0 < ε) :
    Integrable (fun w : Momentum × (ℝ × ℝ) =>
      summand c b a m M Λ p p' ε w.2 (spaceShifted p p' w.2.1 w.2.2 w.1))
      (volume.prod (volume.restrict unitTriangle)) := by
  have hq : q² ≤ 0 := minkowski_sub_fourMomentum_nonpos m p p'
  set v : ℝ × ℝ → Momentum := fun r => r.1 • (p' - p) - r.2 • p with hv
  have hvc : Continuous v := by fun_prop
  set k₀ : ℝ × ℝ → FourVector := fun r =>
    loopShift (fourMomentum m p) (fourMomentum m p') r.1 r.2 with hk₀
  have hk₀c : Continuous k₀ := by
    rw [hk₀]
    unfold loopShift
    fun_prop
  set C : ℝ × ℝ → ℝ := fun r => coefficientNorm (quadraticNumerator c b a (k₀ r))
    (shiftedLinear b a (k₀ r)) a with hC
  have hNc : Continuous fun r => quadraticNumerator c b a (k₀ r) := by
    unfold quadraticNumerator
    fun_prop
  have hLc : ∀ α, Continuous fun r => shiftedLinear b a (k₀ r) α := fun α => by
    unfold shiftedLinear
    fun_prop
  have hCc : Continuous C := by
    unfold C coefficientNorm
    fun_prop
  obtain ⟨V, hV⟩ := isCompact_unitTriangle.exists_bound_of_continuousOn hvc.continuousOn
  obtain ⟨B, hB⟩ := isCompact_unitTriangle.exists_bound_of_continuousOn hCc.continuousOn
  have hΔc : ∀ M' : ℝ, Continuous fun r : ℝ × ℝ => feynmanMass m M' q² r.1 r.2 := fun M' => by
    unfold feynmanMass
    fun_prop
  have hlc : Continuous fun w : Momentum × (ℝ × ℝ) => w.1 + v w.2 :=
    continuous_fst.add (hvc.comp continuous_snd)
  have hmeas : Continuous fun w : Momentum × (ℝ × ℝ) =>
      summand c b a m M Λ p p' ε w.2 (w.1 + v w.2) := by
    have hs : ∀ (M' : ℝ) (e : ℂ), Continuous fun w : Momentum × (ℝ × ℝ) =>
        shellShift (feynmanMass m M' q² w.2.1 w.2.2) ε (w.1 + v w.2) ^ e := fun M' e =>
      continuous_shellShift_cpow ((hΔc M').comp continuous_snd) hlc hε e
    have hP : Continuous fun w : Momentum × (ℝ × ℝ) =>
        spatialPart (quadraticNumerator c b a (k₀ w.2)) (shiftedLinear b a (k₀ w.2)) a
          (w.1 + v w.2) := by
      have h1 := hNc.comp (continuous_snd (X := Momentum))
      have h2 := fun α => (hLc α).comp (continuous_snd (X := Momentum))
      simp only [Function.comp_def] at h1 h2
      unfold spatialPart
      fun_prop
    exact (continuous_const.mul (hP.mul ((hs M _).sub (hs Λ _)))).add
      (continuous_const.mul ((hs M _).sub (hs Λ _)))
  set κ : ℝ := min ε 1 / 2 with hκ
  have hκ0 : 0 < κ := half_pos (lt_min hε one_pos)
  set D : ℝ := |M ^ 2 - Λ ^ 2| with hD
  set A : ℝ := ‖-(3 * π * I / 8)‖ * (max B 0 * (5 / 2 * κ ^ (-(7 / 2) : ℝ) * D))
    + ‖π * I / 8 * a 0 0‖ * (3 / 2 * κ ^ (-(5 / 2) : ℝ) * D) with hA
  set K : ℝ := 2 + 2 * V ^ 2 with hK
  have hK0 : 0 < K := by positivity
  have hbound : Integrable (fun w : Momentum × (ℝ × ℝ) =>
      A * K ^ (5 / 2 : ℝ) * (1 + ‖w.1‖ ^ 2) ^ (-(5 : ℝ) / 2) * 1)
      (volume.prod (volume.restrict unitTriangle)) :=
    ((integrable_rpow_neg_one_add_norm_sq (E := Momentum) (μ := volume) (r := 5)
      (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul _).mul_prod (integrable_const 1)
  refine hbound.mono' hmeas.aestronglyMeasurable ?_
  have hae : ∀ᵐ w : Momentum × (ℝ × ℝ) ∂volume.prod (volume.restrict unitTriangle),
      w.2 ∈ unitTriangle :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_unitTriangle)
  filter_upwards [hae] with w hw
  obtain ⟨k, r⟩ := w
  dsimp only at hw ⊢
  set l : Momentum := k + v r with hl
  have h1 : (0 : ℝ) < 1 + ‖l‖ ^ 2 := by positivity
  have hdiff : ∀ e : ℝ, e ≤ 0 →
      ‖shellShift (feynmanMass m M q² r.1 r.2) ε l ^ (e : ℂ)
        - shellShift (feynmanMass m Λ q² r.1 r.2) ε l ^ (e : ℂ)‖
        ≤ |e| * (κ ^ (e - 1) * (1 + ‖l‖ ^ 2) ^ (e - 1)) * D := fun e he =>
    norm_shellShift_cpow_sub_le m M Λ hq hε hw l he
  have h52 := hdiff (-(5 / 2)) (by norm_num)
  have h32 := hdiff (-(3 / 2)) (by norm_num)
  have c52 : (((-(5 / 2)) : ℝ) : ℂ) = -(5 / 2) := by push_cast; ring
  have c32 : (((-(3 / 2)) : ℝ) : ℂ) = -(3 / 2) := by push_cast; ring
  have e72 : (-(5 / 2) - 1 : ℝ) = -(7 / 2) := by norm_num
  have e52 : (-(3 / 2) - 1 : ℝ) = -(5 / 2) := by norm_num
  have a52 : |(-(5 / 2) : ℝ)| = 5 / 2 := by norm_num
  have a32 : |(-(3 / 2) : ℝ)| = 3 / 2 := by norm_num
  rw [c52, e72, a52] at h52
  rw [c32, e52, a32] at h32
  have hP : ‖spatialPart (quadraticNumerator c b a (k₀ r)) (shiftedLinear b a (k₀ r)) a l‖
      ≤ max B 0 * (1 + ‖l‖ ^ 2) := by
    refine (norm_spatialPart_le _ _ _ _).trans (mul_le_mul_of_nonneg_right ?_ h1.le)
    exact (le_abs_self _).trans ((hB r hw).trans (le_max_left _ _))
  have hpow : (1 + ‖l‖ ^ 2) * (1 + ‖l‖ ^ 2) ^ (-(7 / 2) : ℝ)
      = (1 + ‖l‖ ^ 2) ^ (-(5 / 2) : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one (1 + ‖l‖ ^ 2)]
    rw [← Real.rpow_add h1]
    norm_num
  have hshift : (1 + ‖l‖ ^ 2) ^ (-(5 / 2) : ℝ)
      ≤ K ^ (5 / 2 : ℝ) * (1 + ‖k‖ ^ 2) ^ (-(5 : ℝ) / 2) := by
    have h2 := one_add_sq_norm_le_mul (v := k) (w := v r) (hV r hw)
    have h3 : (1 + ‖k‖ ^ 2) / K ≤ 1 + ‖l‖ ^ 2 := by
      rw [div_le_iff₀ hK0, mul_comm]
      exact h2
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by norm_num)).trans_eq ?_
    rw [Real.div_rpow (by positivity) hK0.le, Real.rpow_neg hK0.le, div_inv_eq_mul, mul_comm,
      neg_div]
  have hmain : ‖summand c b a m M Λ p p' ε r l‖ ≤ A * (1 + ‖l‖ ^ 2) ^ (-(5 / 2) : ℝ) := by
    rw [summand, energyIntegrated, hA, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul (spatialPart _ _ _ _), mul_assoc ‖-(3 * π * I / 8)‖]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (mul_le_mul hP h52 (norm_nonneg _) (mul_nonneg (le_max_right _ _) h1.le)).trans_eq
        ?_
      rw [← hpow]
      ring
    · rw [norm_mul, mul_assoc ‖π * I / 8 * a 0 0‖]
      refine mul_le_mul_of_nonneg_left (h32.trans_eq ?_) (norm_nonneg _)
      ring
  have hA0 : 0 ≤ A := by
    have : 0 ≤ max B 0 := le_max_right _ _
    have : 0 ≤ D := abs_nonneg _
    positivity
  refine hmain.trans ((mul_le_mul_of_nonneg_left hshift hA0).trans_eq ?_)
  ring

/-- The integral over `k⁰` is integrable over the space part of `k`. -/
theorem integrable_loopIntegral_space (hε : 0 < ε) :
    Integrable fun k : Momentum => ∫ t : ℝ, loopIntegrand (quadraticNumerator c b a)
      (fourMomentum m p) (fourMomentum m p') m M Λ ε (timeSpace t k) := by
  refine ((integrable_summand c b a m M Λ p p' hε).integral_prod_left.const_mul 2).congr
    (ae_of_all _ fun k => ?_)
  exact (integral_loopIntegrand_energy c b a m M Λ p p' hε k).symm

/-- **The loop integral** with a numerator of degree at most two. -/
theorem loopIntegral_quadraticNumerator (hε : 0 < ε) :
    loopIntegral (quadraticNumerator c b a) (fourMomentum m p) (fourMomentum m p') m M Λ ε
      = -(I * π ^ 2) * (∫ r in unitTriangle,
          quadraticNumerator c b a (loopShift (fourMomentum m p) (fourMomentum m p') r.1 r.2)
            * (((feynmanMass m M q² r.1 r.2 : ℂ) - ε * I)⁻¹
              - ((feynmanMass m Λ q² r.1 r.2 : ℂ) - ε * I)⁻¹))
        + π * I / 4 * (∑ α, metricSign α * a α α) * ∫ r in unitTriangle,
          radialRemainder (feynmanMass m M q² r.1 r.2) (feynmanMass m Λ q² r.1 r.2) ε := by
  have hq : q² ≤ 0 := minkowski_sub_fourMomentum_nonpos m p p'
  have hs := integrable_summand c b a m M Λ p p' hε
  rw [loopIntegral, integral_congr_ae (ae_of_all _ fun k =>
      integral_loopIntegrand_energy c b a m M Λ p p' hε k), integral_const_mul]
  have hswap := integral_integral_swap (μ := volume) (ν := volume.restrict unitTriangle)
    (f := fun (k : Momentum) (r : ℝ × ℝ) =>
      summand c b a m M Λ p p' ε r (spaceShifted p p' r.1 r.2 k)) hs
  simp only [summand] at hswap
  rw [hswap]
  have value : ∀ r ∈ unitTriangle,
      ∫ k : Momentum, summand c b a m M Λ p p' ε r (spaceShifted p p' r.1 r.2 k)
        = -(I * π ^ 2 / 2)
          * (quadraticNumerator c b a (loopShift (fourMomentum m p) (fourMomentum m p') r.1 r.2)
            * (((feynmanMass m M q² r.1 r.2 : ℂ) - ε * I)⁻¹
              - ((feynmanMass m Λ q² r.1 r.2 : ℂ) - ε * I)⁻¹))
          + π * I / 8 * (∑ α, metricSign α * a α α)
            * radialRemainder (feynmanMass m M q² r.1 r.2) (feynmanMass m Λ q² r.1 r.2) ε := by
    intro r hr
    simp only [spaceShifted]
    rw [integral_add_right_eq_self (summand c b a m M Λ p p' ε r)]
    simp only [summand]
    rw [integral_energyIntegrated _ _ _ (feynmanMass_nonneg m M hq hr)
        (feynmanMass_nonneg m Λ hq hr) hε, mul_assoc]
  simp only [summand] at value
  rw [setIntegral_congr_fun measurableSet_unitTriangle value]
  have hi : ∀ M' : ℝ, Continuous fun r : ℝ × ℝ =>
      ((feynmanMass m M' q² r.1 r.2 : ℂ) - ε * I)⁻¹ := by
    intro M'
    refine Continuous.inv₀ (by unfold feynmanMass; fun_prop) fun r => ?_
    exact slitPlane_ne_zero (ofReal_sub_mul_I_mem_slitPlane _ hε)
  have h1 : IntegrableOn (fun r : ℝ × ℝ =>
      quadraticNumerator c b a (loopShift (fourMomentum m p) (fourMomentum m p') r.1 r.2)
        * (((feynmanMass m M q² r.1 r.2 : ℂ) - ε * I)⁻¹
          - ((feynmanMass m Λ q² r.1 r.2 : ℂ) - ε * I)⁻¹)) unitTriangle := by
    refine ContinuousOn.integrableOn_compact isCompact_unitTriangle
      (Continuous.continuousOn (Continuous.mul ?_ ((hi M).sub (hi Λ))))
    unfold quadraticNumerator loopShift
    fun_prop
  have h2 : IntegrableOn (fun r : ℝ × ℝ =>
      radialRemainder (feynmanMass m M q² r.1 r.2) (feynmanMass m Λ q² r.1 r.2) ε)
      unitTriangle := integrableOn_radialRemainder m M Λ hq hε
  rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul]
  ring

end

end PhysicsMath.ParticlePhysics.RadiativeCorrections
