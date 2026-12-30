module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.Mathematics.ThreeMomentumPhaseSpace
public import PhysicsMath.ParticlePhysics.InfraredPhotons.Emission
public import PhysicsMath.ParticlePhysics.InfraredPhotons.FormFactor

/-!
# The cancellation of the infrared divergences

With a photon of mass `M`, both the elastic scattering and the scattering with one soft photon
depend on `log M²`: the form factor gives `2 (F₁(q²) - F₁(0))` in the cross section of the
elastic scattering, and a detector with the resolution `E` adds the probability to emit a photon
of energy below `E`. The sum stays finite for `M → 0`, and it depends on the resolution like
`(α/π) f log(E²/m²)`, that is, `-(α/π) f log(m²/E²)` (Bloch–Nordsieck). The computation is made
in the frame `𝐩' = -𝐩`.

## Physical assumptions
Those of `FormFactor.lean` and `Emission.lean`. The massive photon has the three polarizations of
a vector meson; their sum is `-j·j` because `j·k = 0`, which is an input here.

## Main definitions
- `softPhotonProbability e m M p p' E`

## Main results
- `tendsto_softPhotonProbability_sub_log`: `P - (α/π) f log(E²/M²)` converges, and the limit
  does not depend on `E`
- `tendsto_cancellation`: **`2 (F₁(q²) - F₁(0)) + P` has a limit for `M → 0+`**

## References
- F. Bloch, A. Nordsieck, *Note on the Radiation Field of the Electron*, Phys. Rev. 52, 54 (1937)
- D. R. Yennie, S. C. Frautschi, H. Suura, *The infrared divergence phenomena and high-energy
  processes*, Ann. Phys. 13, 379 (1961)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §6.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.InfraredPhotons

open MeasureTheory Set Filter PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.RadiativeCorrections
open scoped Real Topology RealInnerProductSpace ENNReal

/-- **The probability to emit one photon of mass `M` with an energy below `E`**,
`e² ∫_{ω<E} d³k/((2π)³ 2ω) (-j·j)`. -/
noncomputable def softPhotonProbability (e m M : ℝ) (p p' : Momentum) (E : ℝ) : ℝ :=
  e ^ 2 * ∫ k in {k : Momentum | particleEnergy M k < E},
    -minkowski (softCurrent (fourMomentum m p) (fourMomentum m p') (fourMomentum M k))
        (softCurrent (fourMomentum m p) (fourMomentum m p') (fourMomentum M k))
      / ((2 * π) ^ 3 * (2 * particleEnergy M k))

variable {m : ℝ} {b : Momentum}

/-- `ω² (-j·j)` for a photon of the speed `β` in the direction `n`, in the frame `𝐩' = -𝐩`. -/
private noncomputable def angularFactor (m : ℝ) (b : Momentum) (β : ℝ) (n : Space3) : ℝ :=
  4 * particleEnergy m b ^ 2 * (‖b‖ ^ 2 - (β * (n ⬝ᵥ WithLp.ofLp b)) ^ 2)
    / (particleEnergy m b ^ 2 - (β * (n ⬝ᵥ WithLp.ofLp b)) ^ 2) ^ 2

/-- The mean of the angular factor over the directions. -/
private noncomputable def angularMean (m : ℝ) (b : Momentum) (β : ℝ) : ℝ :=
  (4 * π)⁻¹ * ∫ n, angularFactor m b β n ∂sphereMeasure 3

private theorem sq_particleEnergy (m : ℝ) (p : Momentum) :
    particleEnergy m p ^ 2 = ‖p‖ ^ 2 + m ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- `(β 𝐛·n)² ≤ |𝐛|²` on unit vectors. -/
private theorem sq_dot_le (b : Momentum) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) {n : Space3}
    (hn : n ⬝ᵥ n = 1) :
    (β * (n ⬝ᵥ WithLp.ofLp b)) ^ 2 ≤ β ^ 2 * ‖b‖ ^ 2 ∧ β ^ 2 * ‖b‖ ^ 2 ≤ ‖b‖ ^ 2 := by
  have h := abs_dotProduct_le_radius_mul n (WithLp.ofLp b)
  have h1 : radius n = 1 := by rw [radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one]
  rw [h1, one_mul, radius_eq_norm, WithLp.toLp_ofLp] at h
  refine ⟨?_, mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hβ.1 hβ.2)⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.2 (by rwa [abs_norm])) (sq_nonneg _)

private theorem le_denominator (b : Momentum) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) {n : Space3}
    (hn : n ⬝ᵥ n = 1) :
    m ^ 2 ≤ particleEnergy m b ^ 2 - (β * (n ⬝ᵥ WithLp.ofLp b)) ^ 2 := by
  have h := sq_dot_le b hβ hn
  rw [sq_particleEnergy]
  linarith [h.1.trans h.2]

private theorem angularFactor_nonneg (b : Momentum) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) {n : Space3}
    (hn : n ⬝ᵥ n = 1) : 0 ≤ angularFactor m b β n := by
  have h := sq_dot_le b hβ hn
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (sub_nonneg.2 (h.1.trans h.2))) (sq_nonneg _)

private theorem measurable_angularFactor (m : ℝ) (b : Momentum) :
    Measurable (Function.uncurry (angularFactor m b)) := by
  unfold Function.uncurry angularFactor
  simp only [dotProduct, Fin.sum_univ_three]
  fun_prop

/-- The angular factor differs from its value for light by at most a multiple of `1 - β²`. -/
private theorem abs_angularFactor_sub_le (hm : 0 < m) (b : Momentum) {β : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) {n : Space3} (hn : n ⬝ᵥ n = 1) :
    |angularFactor m b β n - angularFactor m b 1 n|
      ≤ 12 * particleEnergy m b ^ 2 * ‖b‖ ^ 2 / m ^ 4 * (1 - β ^ 2) := by
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set ε := particleEnergy m b with hε
  set y := (β * (n ⬝ᵥ WithLp.ofLp b)) ^ 2 with hy
  set x := (1 * (n ⬝ᵥ WithLp.ofLp b)) ^ 2 with hx
  set u := ε ^ 2 - y with hu
  set v := ε ^ 2 - x with hv
  have hum : m ^ 2 ≤ u := le_denominator b hβ hn
  have hvm : m ^ 2 ≤ v := le_denominator b h1 hn
  have hu0 := hm2.trans_le hum
  have hv0 := hm2.trans_le hvm
  have hxb : x ≤ ‖b‖ ^ 2 := (sq_dot_le b h1 hn).1.trans (sq_dot_le b h1 hn).2
  have hxy : x - y = (1 - β ^ 2) * x := by
    rw [hx, hy]
    ring
  have h1β : 0 ≤ 1 - β ^ 2 := sub_nonneg.2 (pow_le_one₀ hβ.1 hβ.2)
  have hd : |x - y| ≤ (1 - β ^ 2) * ‖b‖ ^ 2 := by
    rw [hxy, abs_of_nonneg (mul_nonneg h1β (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left hxb h1β
  have hbm : ‖b‖ ^ 2 = ε ^ 2 - m ^ 2 := by
    rw [hε, sq_particleEnergy, add_sub_cancel_right]
  have e : ∀ z : ℝ, ε ^ 2 - z ≠ 0 → 4 * ε ^ 2 * (‖b‖ ^ 2 - z) / (ε ^ 2 - z) ^ 2
      = 4 * ε ^ 2 * ((ε ^ 2 - z)⁻¹ - m ^ 2 * ((ε ^ 2 - z)⁻¹) ^ 2) := by
    intro z hz
    rw [hbm]
    field_simp
    ring
  have e' : angularFactor m b β n - angularFactor m b 1 n
      = 4 * ε ^ 2 * ((u⁻¹ - v⁻¹) * (1 - m ^ 2 * (u⁻¹ + v⁻¹))) := by
    rw [angularFactor, angularFactor, ← hε, ← hy, ← hx, e y hu0.ne', e x hv0.ne', ← hu, ← hv]
    ring
  have hinv : |u⁻¹ - v⁻¹| ≤ |x - y| / m ^ 4 := by
    have h : u⁻¹ - v⁻¹ = (y - x) / (u * v) := by
      rw [inv_sub_inv hu0.ne' hv0.ne']
      congr 1
      rw [hu, hv]
      ring
    rw [h, abs_div, abs_of_pos (mul_pos hu0 hv0), abs_sub_comm]
    refine div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hm 4) ?_
    have := mul_le_mul hum hvm hm2.le hu0.le
    linear_combination this
  have hfac : |1 - m ^ 2 * (u⁻¹ + v⁻¹)| ≤ 3 := by
    have a : m ^ 2 * u⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hu0]
      exact hum
    have c : m ^ 2 * v⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hv0]
      exact hvm
    have a0 := mul_nonneg hm2.le (inv_nonneg.2 hu0.le)
    have c0 := mul_nonneg hm2.le (inv_nonneg.2 hv0.le)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h4 : 0 ≤ 4 * ε ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  rw [e', abs_mul (4 * ε ^ 2), abs_mul (u⁻¹ - v⁻¹), abs_of_nonneg h4]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (hinv.trans (div_le_div_of_nonneg_right hd
    (pow_nonneg hm.le 4))) hfac (abs_nonneg _)
    (div_nonneg (mul_nonneg h1β (sq_nonneg _)) (pow_nonneg hm.le 4))) h4).trans_eq ?_
  ring

private theorem integrable_angularFactor (hm : 0 < m) (b : Momentum) {β : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) : Integrable (angularFactor m b β) (sphereMeasure 3) := by
  refine Integrable.mono' (integrable_const (4 * particleEnergy m b ^ 2 * ‖b‖ ^ 2 / m ^ 4))
    ((measurable_angularFactor m b).comp
      (measurable_prodMk_left (x := β))).aestronglyMeasurable ?_
  filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
  rw [Real.norm_of_nonneg (angularFactor_nonneg b hβ hn), angularFactor]
  have hd := le_denominator (m := m) b hβ hn
  refine div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)) (pow_pos hm 4) ?_
  have := pow_le_pow_left₀ (sq_nonneg m) hd 2
  rwa [← pow_mul] at this

private theorem measurable_angularMean (m : ℝ) (b : Momentum) : Measurable (angularMean m b) :=
  (((measurable_angularFactor m b).stronglyMeasurable.integral_prod_right').measurable).const_mul
    _

private theorem abs_angularMean_sub_le (hm : 0 < m) (b : Momentum) {β : ℝ}
    (hβ : β ∈ Icc (0 : ℝ) 1) :
    |angularMean m b β - angularMean m b 1|
      ≤ 12 * particleEnergy m b ^ 2 * ‖b‖ ^ 2 / m ^ 4 * (1 - β ^ 2) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set C := 12 * particleEnergy m b ^ 2 * ‖b‖ ^ 2 / m ^ 4 * (1 - β ^ 2) with hC
  have h4π : 0 < 4 * π := mul_pos four_pos Real.pi_pos
  have h := norm_integral_le_of_norm_le (μ := sphereMeasure 3) (integrable_const C)
    (f := fun n => angularFactor m b β n - angularFactor m b 1 n) (by
      filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
      exact abs_angularFactor_sub_le hm b hβ hn)
  rw [integral_sub (integrable_angularFactor hm b hβ) (integrable_angularFactor hm b h1),
    integral_const, measureReal_def, sphereMeasure_three_univ, ENNReal.toReal_ofReal h4π.le,
    smul_eq_mul, Real.norm_eq_abs] at h
  rw [angularMean, angularMean, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 h4π),
    inv_mul_le_iff₀ h4π]
  exact h

private theorem fourMomentum_neg_timeSpace (m : ℝ) (b : Momentum) :
    fourMomentum m (-b) 0 = particleEnergy m b ∧ ∀ i : Fin 3,
      fourMomentum m (-b) i.succ = -b i := by
  refine ⟨by simp [fourMomentum, particleEnergy], fun i => ?_⟩
  fin_cases i <;> rfl

/-- `-j·j` in the frame `𝐩' = -𝐩`, for a photon with the momentum `r n`. -/
private theorem neg_minkowski_softCurrent_frame (hm : 0 < m) (b : Momentum) (M : ℝ) {r : ℝ}
    (hr : 0 < r) {n : Space3} (hn : n ⬝ᵥ n = 1) :
    -minkowski
        (softCurrent (fourMomentum m (-b)) (fourMomentum m b)
          (fourMomentum M (WithLp.toLp 2 (r • n))))
        (softCurrent (fourMomentum m (-b)) (fourMomentum m b)
          (fourMomentum M (WithLp.toLp 2 (r • n))))
      = angularFactor m b (r / √(r ^ 2 + M ^ 2)) n / √(r ^ 2 + M ^ 2) ^ 2 := by
  set ω := √(r ^ 2 + M ^ 2) with hω
  have hω0 : 0 < ω := Real.sqrt_pos.2
    (add_pos_of_pos_of_nonneg (pow_pos hr 2) (sq_nonneg M))
  have hβ : r / ω ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg hr.le hω0.le, (div_le_one hω0).2 ?_⟩
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hnorm : ‖WithLp.toLp 2 (r • n)‖ = r := by
    have h1 : radius n = 1 := by rw [radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one]
    rw [← radius_eq_norm, radius_smul, h1, mul_one, abs_of_pos hr]
  have hk0 : fourMomentum M (WithLp.toLp 2 (r • n)) 0 = ω := by
    change √(‖WithLp.toLp 2 (r • n)‖ ^ 2 + M ^ 2) = ω
    rw [hnorm]
  set ε := particleEnergy m b with hε
  set X := r / ω * (n ⬝ᵥ WithLp.ofLp b) with hX
  have hrX : r * (n ⬝ᵥ WithLp.ofLp b) = ω * X := by
    rw [hX]
    field_simp
  have hdot : n ⬝ᵥ WithLp.ofLp b = n 0 * b 0 + n 1 * b 1 + n 2 * b 2 := by
    simp only [dotProduct, Fin.sum_univ_three]
  have hPk : ∀ p : Momentum, minkowski (fourMomentum m p) (fourMomentum M (WithLp.toLp 2 (r • n)))
      = particleEnergy m p * ω - r * (n 0 * p 0 + n 1 * p 1 + n 2 * p 2) := by
    intro p
    rw [minkowski_apply, hk0]
    simp only [fourMomentum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hE : particleEnergy m (-b) = ε := by rw [hε, particleEnergy, particleEnergy, norm_neg]
  have h1 : minkowski (fourMomentum m b) (fourMomentum M (WithLp.toLp 2 (r • n)))
      = ω * (ε - X) := by
    rw [hPk, ← hdot, hrX, ← hε]
    ring
  have h2 : minkowski (fourMomentum m (-b)) (fourMomentum M (WithLp.toLp 2 (r • n)))
      = ω * (ε + X) := by
    have h : n 0 * (-b) 0 + n 1 * (-b) 1 + n 2 * (-b) 2 = -(n ⬝ᵥ WithLp.ofLp b) := by
      rw [hdot]
      simp only [PiLp.neg_apply]
      ring
    rw [hPk, h, mul_neg, hrX, hE]
    ring
  have hPP : ∀ p : Momentum, minkowski (fourMomentum m p) (fourMomentum m p) = m ^ 2 :=
    fun p => minkowski_fourMomentum_self m p
  have hcross : minkowski (fourMomentum m (-b)) (fourMomentum m b) = ε ^ 2 + ‖b‖ ^ 2 := by
    rw [minkowski_fourMomentum, inner_neg_left, real_inner_self_eq_norm_sq, hE, ← hε]
    ring
  have hden := le_denominator (m := m) b hβ hn
  rw [← hε, ← hX] at hden
  have hXε : X ^ 2 < ε ^ 2 := by
    have := pow_pos hm 2
    linarith
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  have habs := abs_lt_of_sq_lt_sq hXε hε0
  have a0 : ε - X ≠ 0 := (sub_pos.2 (abs_lt.1 habs).2).ne'
  have c0 : ε + X ≠ 0 := by
    have := (abs_lt.1 habs).1
    exact (show 0 < ε + X by linarith).ne'
  have hm2 : m ^ 2 = ε ^ 2 - ‖b‖ ^ 2 := by
    rw [hε, sq_particleEnergy, add_sub_cancel_left]
  have hfac : ε ^ 2 - X ^ 2 = (ε - X) * (ε + X) := by ring
  rw [angularFactor, ← hε, ← hX, hfac]
  simp only [softCurrent, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, minkowski_comm (fourMomentum m b) (fourMomentum m (-b)), hPP, hcross, h1, h2]
  have := hω0.ne'
  rw [hm2]
  field_simp
  ring

private theorem measurable_minkowski_softCurrent {X : Type*} [MeasurableSpace X]
    (P P' : FourVector) {k : X → FourVector} (hk : Measurable k) :
    Measurable fun x => minkowski (softCurrent P P' (k x)) (softCurrent P P' (k x)) := by
  have h : ∀ Q : FourVector, Measurable fun x => minkowski Q (k x) := fun Q =>
    (LinearMap.continuous_of_finiteDimensional (minkowski Q)).measurable.comp hk
  have hj : Measurable fun x => softCurrent P P' (k x) :=
    (((h P').inv).smul_const P').sub (((h P).inv).smul_const P)
  have hq : Continuous fun j : FourVector => minkowski j j := by
    simp only [minkowski_apply]
    fun_prop
  exact hq.measurable.comp hj

/-- The probability as an integral over the length of the momentum. -/
private theorem softPhotonProbability_eq_radial (e : ℝ) (hm : 0 < m) (b : Momentum) {M E : ℝ}
    (hM : 0 < M) (hME : M < E) :
    softPhotonProbability e m M (-b) b E
      = e ^ 2 / (4 * π) / π * ∫ r in (0 : ℝ)..√(E ^ 2 - M ^ 2),
        r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3 * angularMean m b (r / √(r ^ 2 + M ^ 2)) := by
  set K := √(E ^ 2 - M ^ 2) with hK
  have hE : 0 < E := hM.trans hME
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have h4π : 0 < 4 * π := mul_pos four_pos Real.pi_pos
  set ω : ℝ → ℝ := fun r => √(r ^ 2 + M ^ 2) with hω
  have hω0 : ∀ r, 0 < ω r := fun r => Real.sqrt_pos.2
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hM 2))
  have hβ : ∀ r, 0 ≤ r → r / ω r ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨div_nonneg hr (hω0 r).le, (div_le_one (hω0 r)).2
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))⟩
  set F : Momentum → ℝ := fun k =>
    -minkowski (softCurrent (fourMomentum m (-b)) (fourMomentum m b) (fourMomentum M k))
        (softCurrent (fourMomentum m (-b)) (fourMomentum m b) (fourMomentum M k))
      / ((2 * π) ^ 3 * (2 * particleEnergy M k)) with hF
  have hset : {k : Momentum | particleEnergy M k < E} = {k : Momentum | ‖k‖ < K} := by
    ext k
    change √(‖k‖ ^ 2 + M ^ 2) < E ↔ ‖k‖ < K
    rw [Real.sqrt_lt' hE, hK, Real.lt_sqrt (norm_nonneg _), lt_sub_iff_add_lt]
  have hsm : MeasurableSet {k : Momentum | ‖k‖ < K} :=
    measurableSet_lt measurable_norm measurable_const
  have hFm : Measurable F := by
    have hk : Measurable fun k : Momentum => particleEnergy M k := by
      unfold particleEnergy
      fun_prop
    have h4 : ∀ μ, Measurable fun k : Momentum => fourMomentum M k μ := by
      intro μ
      fin_cases μ
      · exact hk
      · change Measurable fun k : Momentum => k 0
        fun_prop
      · change Measurable fun k : Momentum => k 1
        fun_prop
      · change Measurable fun k : Momentum => k 2
        fun_prop
    have hk4 : Measurable fun k : Momentum => fourMomentum M k := measurable_pi_iff.2 h4
    exact (measurable_minkowski_softCurrent _ _ hk4).neg.div ((hk.const_mul 2).const_mul _)
  -- the values on the sphere
  set c : ℝ → ℝ := fun r => r ^ 2 / ω r ^ 3 * ((2 * π) ^ 3 * 2)⁻¹ with hc
  have hc0 : ∀ r, 0 ≤ c r := fun r => mul_nonneg
    (div_nonneg (sq_nonneg _) (pow_nonneg (hω0 r).le 3))
    (inv_nonneg.2 (by positivity))
  have hval : ∀ r, 0 < r → ∀ n : Space3, n ⬝ᵥ n = 1 →
      r ^ 2 * F (WithLp.toLp 2 (r • n)) = c r * angularFactor m b (r / ω r) n := by
    intro r hr n hn
    have h1 : radius n = 1 := by rw [radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one]
    have hnorm : ‖WithLp.toLp 2 (r • n)‖ = r := by
      rw [← radius_eq_norm, radius_smul, h1, mul_one, abs_of_pos hr]
    have hk : particleEnergy M (WithLp.toLp 2 (r • n)) = ω r := by
      change √(‖WithLp.toLp 2 (r • n)‖ ^ 2 + M ^ 2) = ω r
      rw [hnorm]
    rw [hF]
    dsimp only
    rw [neg_minkowski_softCurrent_frame hm b M hr hn, hk, hc]
    have := (hω0 r).ne'
    have := Real.pi_ne_zero
    simp only [hω] at this ⊢
    field_simp
  have hF0 : ∀ k : Momentum, 0 ≤ F k := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · have hj : minkowski (fourMomentum m (-b)) (fourMomentum M 0)
          = minkowski (fourMomentum m b) (fourMomentum M 0) := by
        have hE' : particleEnergy m (-b) = particleEnergy m b := by
          rw [particleEnergy, particleEnergy, norm_neg]
        rw [minkowski_fourMomentum, minkowski_fourMomentum, inner_zero_right, inner_zero_right,
          hE']
      have h : 0 ≤ -minkowski
          (softCurrent (fourMomentum m (-b)) (fourMomentum m b) (fourMomentum M 0))
          (softCurrent (fourMomentum m (-b)) (fourMomentum m b) (fourMomentum M 0)) := by
        set d := minkowski (fourMomentum m b) (fourMomentum M 0) with hd
        have e : minkowski
            (softCurrent (fourMomentum m (-b)) (fourMomentum m b) (fourMomentum M 0))
            (softCurrent (fourMomentum m (-b)) (fourMomentum m b) (fourMomentum M 0))
            = -(d⁻¹ ^ 2 * (4 * ‖b‖ ^ 2)) := by
          have hE' : particleEnergy m (-b) = particleEnergy m b := by
            rw [particleEnergy, particleEnergy, norm_neg]
          simp only [softCurrent, hj, ← hd, map_sub, map_smul, LinearMap.sub_apply,
            LinearMap.smul_apply, smul_eq_mul, minkowski_fourMomentum, inner_neg_left,
            inner_neg_right, real_inner_self_eq_norm_sq, hE', ← sq]
          rw [sq_particleEnergy]
          ring
        rw [e, neg_neg]
        positivity
      exact div_nonneg h (mul_nonneg (by positivity)
        (mul_nonneg zero_le_two (Real.sqrt_nonneg _)))
    · have hr := norm_pos_iff.2 hk
      set n : Space3 := ‖k‖⁻¹ • WithLp.ofLp k with hn'
      have hn : n ⬝ᵥ n = 1 := by
        have h2 : WithLp.ofLp k ⬝ᵥ WithLp.ofLp k = ‖k‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          simp only [dotProduct, sq]
        rw [hn', smul_dotProduct, dotProduct_smul, h2, smul_eq_mul, smul_eq_mul]
        have := hr.ne'
        field_simp
      have hkn : WithLp.toLp 2 (‖k‖ • n) = k := by
        rw [hn', smul_inv_smul₀ hr.ne', WithLp.toLp_ofLp]
      have h := hval _ hr n hn
      rw [hkn] at h
      refine nonneg_of_mul_nonneg_right ?_ (pow_pos hr 2)
      rw [h]
      exact mul_nonneg (hc0 _) (angularFactor_nonneg b (hβ _ hr.le) hn)
  -- polar coordinates
  set G : ℝ → ℝ := fun r => c r * (4 * π * angularMean m b (r / ω r)) with hG
  have hinner : ∀ r, 0 < r →
      ∫⁻ n, ENNReal.ofReal (c r * angularFactor m b (r / ω r) n) ∂sphereMeasure 3
        = ENNReal.ofReal (G r) := by
    intro r hr
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_angularFactor hm b (hβ r hr.le)).const_mul _)]
    · rw [integral_const_mul]
      simp only [hG, angularMean]
      rw [mul_inv_cancel_left₀ h4π.ne']
    · filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
      exact mul_nonneg (hc0 _) (angularFactor_nonneg b (hβ r hr.le) hn)
  have hG0 : ∀ r, 0 < r → 0 ≤ G r := by
    intro r hr
    refine mul_nonneg (hc0 r) (mul_nonneg h4π.le (mul_nonneg (inv_nonneg.2 h4π.le) ?_))
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    exact angularFactor_nonneg b (hβ r hr.le) hn
  have hcm : Measurable c := by
    rw [hc, hω]
    fun_prop
  have hGm : Measurable G := by
    have h : Measurable fun r => r / ω r := by
      rw [hω]
      fun_prop
    exact hcm.mul (((measurable_angularMean m b).comp h).const_mul _)
  have hpolar : ∫⁻ k in {k : Momentum | ‖k‖ < K}, ENNReal.ofReal (F k)
      = ∫⁻ r in Ioo 0 K, ENNReal.ofReal (G r) := by
    rw [← lintegral_indicator hsm, lintegral_eq_lintegral_polar
      ((hFm.ennreal_ofReal).indicator hsm)]
    have h1 : ∀ᵐ n ∂sphereMeasure 3, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2)
          * {k : Momentum | ‖k‖ < K}.indicator (fun k => ENNReal.ofReal (F k))
            (WithLp.toLp 2 (r • n))
        = ∫⁻ r in Ioo 0 K, ENNReal.ofReal (c r * angularFactor m b (r / ω r) n) := by
      filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
      have h1 : radius n = 1 := by rw [radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one]
      rw [← Iio_inter_Ioi, ← setLIntegral_indicator measurableSet_Iio]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
      have hnorm : ‖WithLp.toLp 2 (r • n)‖ = r := by
        rw [← radius_eq_norm, radius_smul, h1, mul_one, abs_of_pos hr]
      by_cases h : r < K
      · rw [indicator_of_mem (show r ∈ Iio K from h), indicator_of_mem
          (show WithLp.toLp 2 (r • n) ∈ {k : Momentum | ‖k‖ < K} by rwa [mem_ofPred_eq, hnorm]),
          ← ENNReal.ofReal_mul (sq_nonneg _), hval r hr n hn]
      · rw [indicator_of_notMem (show r ∉ Iio K from h), indicator_of_notMem
          (show WithLp.toLp 2 (r • n) ∉ {k : Momentum | ‖k‖ < K} by rwa [mem_ofPred_eq, hnorm]),
          mul_zero]
    have hjm : Measurable (Function.uncurry fun (n : Space3) (r : ℝ) =>
        ENNReal.ofReal (c r * angularFactor m b (r / ω r) n)) := by
      have h : Measurable fun z : Space3 × ℝ => (z.2 / ω z.2, z.1) := by
        rw [hω]
        fun_prop
      exact ((hcm.comp measurable_snd).mul
        ((measurable_angularFactor m b).comp h)).ennreal_ofReal
    rw [lintegral_congr_ae h1, lintegral_lintegral_swap hjm.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    exact hinner r hr.1
  have hreal : ∫ k in {k : Momentum | ‖k‖ < K}, F k = ∫ r in Ioo 0 K, G r := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0) hFm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => hG0 r hr.1)
        hGm.aestronglyMeasurable, hpolar]
  have hdef : softPhotonProbability e m M (-b) b E
      = e ^ 2 * ∫ k in {k : Momentum | particleEnergy M k < E}, F k := rfl
  rw [hdef, hset, hreal, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hK0,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [hG, hc, hω]
  have := (hω0 r).ne'
  simp only [hω] at this
  have := Real.pi_ne_zero
  field_simp
  ring

/-- `∫₀^K r²/ω³ dr = arsinh(K/M) - K/√(K² + M²)`. -/
private theorem integral_sq_div_cube {M K : ℝ} (hM : 0 < M) :
    ∫ r in (0 : ℝ)..K, r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3
      = Real.arsinh (K / M) - K / √(K ^ 2 + M ^ 2) := by
  have hpos : ∀ r : ℝ, 0 < r ^ 2 + M ^ 2 := fun r =>
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hM 2)
  have hsq : ∀ r : ℝ, √(1 + (r / M) ^ 2) = √(r ^ 2 + M ^ 2) / M := by
    intro r
    have h : 1 + (r / M) ^ 2 = (r ^ 2 + M ^ 2) / M ^ 2 := by
      field_simp
      ring
    rw [h, Real.sqrt_div (hpos r).le, Real.sqrt_sq hM.le]
  have hd : ∀ r ∈ uIcc 0 K, HasDerivAt (fun r => Real.arsinh (r / M) - r / √(r ^ 2 + M ^ 2))
      (r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3) r := by
    intro r _
    have hs : 0 < √(r ^ 2 + M ^ 2) := Real.sqrt_pos.2 (hpos r)
    have hs2 : √(r ^ 2 + M ^ 2) ^ 2 = r ^ 2 + M ^ 2 := Real.sq_sqrt (hpos r).le
    have h1 : HasDerivAt (fun r => √(r ^ 2 + M ^ 2)) (r / √(r ^ 2 + M ^ 2)) r := by
      have h : HasDerivAt (fun r : ℝ => r ^ 2 + M ^ 2) (2 * r) r := by
        refine ((hasDerivAt_id r).pow 2 |>.add_const (M ^ 2)).congr_deriv ?_
        simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      refine (h.sqrt (hpos r).ne').congr_deriv ?_
      rw [mul_div_mul_left _ _ two_ne_zero]
    refine (((hasDerivAt_id r).div_const M).arsinh.sub
      ((hasDerivAt_id r).div h1 hs.ne')).congr_deriv ?_
    simp only [id, hsq, smul_eq_mul]
    have := hM.ne'
    have := hs.ne'
    field_simp
    ring
  have hc : Continuous fun r : ℝ => r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3 :=
    Continuous.div (by fun_prop) (by fun_prop) fun r =>
      (pow_pos (Real.sqrt_pos.2 (hpos r)) 3).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp only [zero_div, Real.arsinh_zero, sub_self, sub_zero]

/-- **The probability of a soft photon diverges like `(α/π) f log(E²/M²)`**, and the finite part
does not depend on `E`. -/
theorem tendsto_softPhotonProbability_sub_log (e : ℝ) (hm : 0 < m) (b : Momentum) :
    ∃ C : ℝ, ∀ E, 0 < E → Tendsto (fun M => softPhotonProbability e m M (-b) b E
        - e ^ 2 / (4 * π) / π * infraredFunction m (momentumTransfer m (-b) b)
          * Real.log (E ^ 2 / M ^ 2)) (𝓝[>] 0) (𝓝 C) := by
  set f := infraredFunction m (momentumTransfer m (-b) b) with hf
  set a : ℝ := e ^ 2 / (4 * π) / π with ha
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h4π : 0 < 4 * π := mul_pos four_pos Real.pi_pos
  -- at the speed of light the mean is `2 f`
  have h1 : angularMean m b 1 = 2 * f := by
    rw [hf, angularMean, ← mean_neg_minkowski_softCurrent hm (-b) b]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
    have h := neg_minkowski_softCurrent_frame hm b 0 one_pos hn
    have hk : fourMomentum 0 (WithLp.toLp 2 ((1 : ℝ) • n)) = photonDirection n := by
      have h1 : radius n = 1 := by rw [radius, radiusSq_eq_dotProduct, hn, Real.sqrt_one]
      have h0 : particleEnergy 0 (WithLp.toLp 2 n) = 1 := by
        change √(‖WithLp.toLp 2 n‖ ^ 2 + 0 ^ 2) = 1
        rw [← radius_eq_norm, h1]
        simp
      rw [one_smul]
      funext μ
      fin_cases μ
      exacts [h0, rfl, rfl, rfl]
    rw [hk] at h
    simp only [one_pow, zero_pow two_ne_zero, add_zero, Real.sqrt_one, div_one] at h
    exact h.symm
  set g : ℝ → ℝ := fun t => t ^ 2 / √(t ^ 2 + 1) ^ 3
    * (angularMean m b (t / √(t ^ 2 + 1)) - angularMean m b 1) with hg
  set D : ℝ := 12 * particleEnergy m b ^ 2 * ‖b‖ ^ 2 / m ^ 4 with hD
  have hs : ∀ t : ℝ, 0 < √(t ^ 2 + 1) := fun t =>
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos)
  have hβ1 : ∀ t : ℝ, 0 ≤ t → t / √(t ^ 2 + 1) ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨div_nonneg ht (hs t).le, (div_le_one (hs t)).2
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right zero_le_one))⟩
  have hgm : Measurable g := by
    have h : Measurable fun t : ℝ => t / √(t ^ 2 + 1) := by fun_prop
    exact (by fun_prop : Measurable fun t : ℝ => t ^ 2 / √(t ^ 2 + 1) ^ 3).mul
      (((measurable_angularMean m b).comp h).sub_const _)
  have hgi : IntegrableOn g (Ioi 0) := by
    refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul D).integrableOn)
      hgm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have h := abs_angularMean_sub_le hm b (hβ1 t ht.le)
    have hs2 : √(t ^ 2 + 1) ^ 2 = t ^ 2 + 1 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) zero_le_one)
    have h1β : 1 - (t / √(t ^ 2 + 1)) ^ 2 = (1 + t ^ 2)⁻¹ := by
      rw [div_pow, hs2]
      have : t ^ 2 + 1 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg t) one_pos).ne'
      rw [add_comm 1 (t ^ 2)]
      field_simp
      ring
    have hle : t ^ 2 / √(t ^ 2 + 1) ^ 3 ≤ 1 := by
      rw [div_le_one (pow_pos (hs t) 3)]
      have ht1 : t ≤ √(t ^ 2 + 1) := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right zero_le_one)
      have h1s : (1 : ℝ) ≤ √(t ^ 2 + 1) :=
        Real.le_sqrt_of_sq_le (by rw [one_pow]; exact le_add_of_nonneg_left (sq_nonneg _))
      refine (pow_le_pow_left₀ ht.le ht1 2).trans ?_
      exact pow_le_pow_right₀ h1s (by norm_num)
    have h0 : 0 ≤ t ^ 2 / √(t ^ 2 + 1) ^ 3 := div_nonneg (sq_nonneg _) (pow_nonneg (hs t).le 3)
    rw [h1β, ← hD] at h
    rw [Real.norm_eq_abs, hg, abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hle).trans h
  refine ⟨a * (2 * f * (Real.log 2 - 1) + ∫ t in Ioi (0 : ℝ), g t), fun E hE => ?_⟩
  set K : ℝ → ℝ := fun M => √(E ^ 2 - M ^ 2) with hK
  have hKt : Tendsto K (𝓝[>] 0) (𝓝 E) := by
    have h : Continuous K := by
      rw [hK]
      fun_prop
    have h0 := h.tendsto 0
    have e0 : K 0 = E := by
      rw [hK]
      simp [Real.sqrt_sq hE.le]
    rw [e0] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hKM : Tendsto (fun M => K M / M) (𝓝[>] 0) atTop := by
    have h := tendsto_inv_nhdsGT_zero.atTop_mul_pos hE hKt
    refine h.congr fun M => ?_
    rw [inv_mul_eq_div]
  have hmain : Tendsto (fun M => a * (2 * f * (Real.log (K M + E) - K M / E - Real.log E)
      + ∫ t in (0 : ℝ)..K M / M, g t)) (𝓝[>] 0)
      (𝓝 (a * (2 * f * (Real.log 2 - 1) + ∫ t in Ioi (0 : ℝ), g t))) := by
    have h1' : Tendsto (fun M => Real.log (K M + E) - K M / E - Real.log E) (𝓝[>] 0)
        (𝓝 (Real.log 2 - 1)) := by
      have h := (((hKt.add_const E).log (add_pos hE hE).ne').sub (hKt.div_const E)).sub_const
        (Real.log E)
      have e0 : Real.log (E + E) - E / E - Real.log E = Real.log 2 - 1 := by
        rw [← two_mul, Real.log_mul two_ne_zero hE.ne', div_self hE.ne']
        ring
      rwa [e0] at h
    exact ((h1'.const_mul (2 * f)).add
      (intervalIntegral_tendsto_integral_Ioi 0 hgi hKM)).const_mul a
  refine hmain.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hE] with M hM
  obtain ⟨hM0, hME⟩ := hM
  have hK0 : 0 ≤ K M := Real.sqrt_nonneg _
  have hKE : K M ^ 2 + M ^ 2 = E ^ 2 := by
    rw [hK]
    dsimp only
    rw [Real.sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ hM0.le hME.le 2)), sub_add_cancel]
  have hsq : ∀ r : ℝ, √((r / M) ^ 2 + 1) = √(r ^ 2 + M ^ 2) / M := by
    intro r
    have h : (r / M) ^ 2 + 1 = (r ^ 2 + M ^ 2) / M ^ 2 := by
      field_simp
    rw [h, Real.sqrt_div (add_nonneg (sq_nonneg _) (sq_nonneg _)), Real.sqrt_sq hM0.le]
  have hω0 : ∀ r : ℝ, 0 < √(r ^ 2 + M ^ 2) := fun r =>
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hM0 2))
  have hsub : ∫ t in (0 : ℝ)..K M / M, g t
      = ∫ r in (0 : ℝ)..K M, r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3
        * (angularMean m b (r / √(r ^ 2 + M ^ 2)) - angularMean m b 1) := by
    have h := intervalIntegral.integral_comp_div (a := 0) (b := K M) g hM0.ne'
    rw [zero_div, smul_eq_mul] at h
    have e : ∫ r in (0 : ℝ)..K M, g (r / M) = M * ∫ r in (0 : ℝ)..K M,
        r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3
          * (angularMean m b (r / √(r ^ 2 + M ^ 2)) - angularMean m b 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      have := (hω0 r).ne'
      have := hM0.ne'
      have hβ : r / M / (√(r ^ 2 + M ^ 2) / M) = r / √(r ^ 2 + M ^ 2) := by
        field_simp
      simp only [hg, hsq, hβ]
      field_simp
    rw [e] at h
    exact (mul_left_cancel₀ hM0.ne' h).symm
  have hbound : ∀ r ∈ uIcc 0 (K M), r / √(r ^ 2 + M ^ 2) ∈ Icc (0 : ℝ) 1 := by
    intro r hr
    rw [uIcc_of_le hK0] at hr
    exact ⟨div_nonneg hr.1 (hω0 r).le, (div_le_one (hω0 r)).2
      (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))⟩
  have hw : Continuous fun r : ℝ => r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3 :=
    Continuous.div (by fun_prop) (by fun_prop) fun r => (pow_pos (hω0 r) 3).ne'
  have hdiff : IntervalIntegrable (fun r => r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3
      * (angularMean m b (r / √(r ^ 2 + M ^ 2)) - angularMean m b 1)) volume 0 (K M) := by
    have h : Measurable fun r : ℝ => r / √(r ^ 2 + M ^ 2) := by fun_prop
    have hbi : IntervalIntegrable (fun r => |r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3| * D) volume 0 (K M) :=
      (hw.abs.mul continuous_const).intervalIntegrable _ _
    refine hbi.mono_fun'
      (hw.measurable.mul (((measurable_angularMean m b).comp h).sub_const
        _)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun r hr => ?_)
    have hβ := hbound r (uIoc_subset_uIcc hr)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_angularMean_sub_le hm b hβ).trans ?_) (abs_nonneg _)
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg _))
  have hP : softPhotonProbability e m M (-b) b E
      = a * (angularMean m b 1 * (∫ r in (0 : ℝ)..K M, r ^ 2 / √(r ^ 2 + M ^ 2) ^ 3)
        + ∫ t in (0 : ℝ)..K M / M, g t) := by
    rw [softPhotonProbability_eq_radial e hm b hM0 hME, hsub,
      ← intervalIntegral.integral_const_mul (angularMean m b 1),
      ← intervalIntegral.integral_add ((hw.intervalIntegrable _ _).const_mul _) hdiff]
    congr 1
    refine intervalIntegral.integral_congr fun r _ => ?_
    ring
  have hars : Real.arsinh (K M / M) = Real.log (K M + E) - Real.log M := by
    have h : √(1 + (K M / M) ^ 2) = E / M := by
      rw [add_comm, hsq, hKE, Real.sqrt_sq hE.le]
    rw [Real.arsinh, h, ← add_div,
      Real.log_div (add_pos_of_nonneg_of_pos hK0 hE).ne' hM0.ne']
  have hlog : Real.log (E ^ 2 / M ^ 2) = 2 * (Real.log E - Real.log M) := by
    rw [← div_pow, Real.log_pow, Real.log_div hE.ne' hM0.ne', Nat.cast_ofNat]
  rw [hP, h1, integral_sq_div_cube hM0, hars, hKE, Real.sqrt_sq hE.le, hlog]
  ring

/-- **The cancellation of the infrared divergences**: the correction `2 (F₁(q²) - F₁(0))` of the
elastic cross section plus the probability of a photon of energy below `E` has a limit for
`M → 0+`, which depends on the resolution `E` like `(α/π) f log(E²/m²)`. -/
theorem tendsto_cancellation (e : ℝ) (hm : 0 < m) (b : Momentum) :
    ∃ C : ℝ, ∀ E, 0 < E → Tendsto
      (fun M => 2 * subtractedFormFactor (e ^ 2 / (4 * π)) m M (momentumTransfer m (-b) b)
        + softPhotonProbability e m M (-b) b E) (𝓝[>] 0)
      (𝓝 (C + e ^ 2 / (4 * π) / π * infraredFunction m (momentumTransfer m (-b) b)
        * Real.log (E ^ 2 / m ^ 2))) := by
  obtain ⟨C, hC⟩ := tendsto_softPhotonProbability_sub_log e hm b
  obtain ⟨L, hL⟩ := tendsto_subtractedFormFactor_add_log (e ^ 2 / (4 * π)) hm
    (momentumTransfer_nonpos m (-b) b)
  refine ⟨2 * L + C, fun E hE => ?_⟩
  refine ((hL.const_mul 2).add (hC E hE)).add_const _ |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with M (hM : 0 < M)
  have h1 : Real.log (E ^ 2 / M ^ 2) = Real.log (E ^ 2 / m ^ 2) + Real.log (m ^ 2 / M ^ 2) := by
    rw [Real.log_div (pow_ne_zero _ hE.ne') (pow_ne_zero _ hM.ne'),
      Real.log_div (pow_ne_zero _ hE.ne') (pow_ne_zero _ hm.ne'),
      Real.log_div (pow_ne_zero _ hm.ne') (pow_ne_zero _ hM.ne')]
    ring
  have := Real.pi_ne_zero
  rw [h1]
  field_simp
  ring

end PhysicsMath.ParticlePhysics.InfraredPhotons
