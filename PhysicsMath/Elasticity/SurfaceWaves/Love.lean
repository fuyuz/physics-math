module

public import PhysicsMath.Elasticity.SurfaceWaves.Rayleigh
public import PhysicsMath.Mathematics.SecondOrderODE

/-!
# Waves polarized along the surface: none on a half space, Love waves in a layer

A shear wave polarized parallel to the surface and across its direction of travel cannot be bound
to the surface of a homogeneous half space. It can be bound if a layer of slower material lies on
top: these are Love's waves. With the speeds `c₁ < c₂` of shear waves in the layer and below, the
thickness `H` and the wave number `k`, they exist at the speed `c` exactly if `c₁ < c < c₂` and
`mu₂ √(1 - c²/c₂²) = mu₁ √(c²/c₁² - 1) tan (kH √(c²/c₁² - 1))`, and for every `k > 0` there is
such a speed.

## Physical assumptions
- Linear isotropic elasticity (`Linear/Postulates.lean`).
- The layer is welded to the half space: displacement and traction are continuous.

## Main definitions
- `shWave k c g`: the displacement `(0, g(z) cos k(x - ct), 0)`
- `IsLoveWave ρ₁ lam₁ mu₁ ρ₂ lam₂ mu₂ H k c g₁ g₂`

## Main results
- `shWave_eq_zero_of_halfSpace`: no bound wave of this polarization on a half space
- `exists_loveWave_iff`: Love's dispersion relation
- `IsLoveWave.eq_zero_of_interface`: a Love wave that vanishes at the interface vanishes
- `exists_love_speed`: there is a Love wave for every wave number

## Not covered
The number of modes of a thick layer, and attenuation.

## References
- A. E. H. Love, *Some Problems of Geodynamics*, Cambridge University Press (1911)
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.Elasticity.Linear PhysicsMath.Elasticity.Statics
open scoped Topology

namespace PhysicsMath.Elasticity.SurfaceWaves

variable {ρ lam mu ρ₁ lam₁ mu₁ ρ₂ lam₂ mu₂ H k c : ℝ} {g g₁ g₂ : ℝ → ℝ}

/-- The wave `(0, g(z) cos k(x - ct), 0)`, polarized along the surface and across its direction of
travel. -/
noncomputable def shWave (k c : ℝ) (g : ℝ → ℝ) : VectorField :=
  surfaceWave k c (fun _ => 0) g (fun _ => 0)

/-- The equation of the profile: `g'' = k² (1 - ρ c²/mu) g`. -/
private theorem profile_of_isSolutionAt (hmu : mu ≠ 0) (hk : k ≠ 0) (hg : ContDiff ℝ 2 g) {z : ℝ}
    (h : ∀ x : Event, x 3 = z → IsSolutionAt ρ lam mu (shWave k c g) x) :
    deriv (deriv g) z = k ^ 2 * (1 - ρ * c ^ 2 / mu) * g z := by
  have h' := ((isSolutionAt_surfaceWave_iff contDiff_const hg contDiff_const hk z).1 h).across
  field_simp
  linear_combination -h'

/-- The traction of the wave on the planes `z = const`: only `σ_yz = mu g' cos`. -/
private theorem stress_shWave (hg : Differentiable ℝ g) (x : Event) (i : Fin 3) :
    stress lam mu (shWave k c g) x i 2
      = (![0, mu * deriv g (x 3) * cos (phase k c x), 0] : Fin 3 → ℝ) i := by
  rw [shWave, stress_surfaceWave (differentiable_const 0) hg (differentiable_const 0)]
  fin_cases i <;> simp

/-- An event on the plane at the depth `z` with the phase `0`. -/
private theorem exists_event (k c z : ℝ) : ∃ x : Event, x 3 = z ∧ phase k c x = 0 :=
  ⟨![0, 0, 0, z], rfl, by simp [phase]⟩

/-- **No surface wave of this polarization on a half space**: a wave `shWave k c g` that solves the
equations of motion below the plane `z = 0`, leaves this plane free and decays with the depth
vanishes. -/
theorem shWave_eq_zero_of_halfSpace (hmu : mu ≠ 0) (hk : k ≠ 0) (hg : ContDiff ℝ 2 g)
    (heq : ∀ x : Event, x 3 < 0 → IsSolutionAt ρ lam mu (shWave k c g) x)
    (hfree : IsSurfaceFree lam mu (shWave k c g)) (hlim : Tendsto g atBot (𝓝 0)) :
    EqOn g 0 (Iic 0) := by
  set m := k ^ 2 * (1 - ρ * c ^ 2 / mu)
  have hode : ∀ z < 0, deriv (deriv g) z = m * g z := fun z hz =>
    profile_of_isSolutionAt hmu hk hg fun x hx => heq x (hx ▸ hz)
  have h0 : deriv g 0 = 0 := by
    obtain ⟨x, hx, hθ⟩ := exists_event k c 0
    have h := hfree x hx 1
    rw [stress_shWave (hg.differentiable two_ne_zero)] at h
    simpa [hx, hθ, hmu] using h
  rcases le_or_gt m 0 with hm | hm
  · exact eqOn_zero_of_deriv_deriv_eq_mul hg hm hode hlim
  -- for `m > 0` the decaying exponential has a slope at the surface
  have hκ : 0 < √m := sqrt_pos.2 hm
  have he := eqOn_exp_of_deriv_deriv_eq_sq_mul hg hκ
    (fun z hz => by rw [sq_sqrt hm.le]; exact hode z hz) hlim
  have hg0 : g 0 = 0 := by
    have h1 : HasDerivWithinAt g (g 0 * (exp (√m * 0) * √m)) (Iic 0) 0 := by
      have h2 : HasDerivAt (fun t => g 0 * exp (√m * t)) (g 0 * (exp (√m * 0) * √m)) 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).const_mul (√m)).exp).const_mul (g 0)
        simpa using this
      exact h2.hasDerivWithinAt.congr he (he self_mem_Iic)
    have h3 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ h1
      (hg.differentiable two_ne_zero 0).hasDerivAt.hasDerivWithinAt
    rw [h0, mul_zero, exp_zero, one_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_right hκ.ne'
  intro z hz
  rw [he hz]
  simp [hg0]

/-- A **Love wave**: an antiplane wave with the profile `g₁` in the layer `0 < z < H` of the first
material and `g₂` in the half space `z < 0` of the second one, welded at `z = 0`, free at `z = H`
and decaying with the depth. -/
structure IsLoveWave (ρ₁ lam₁ mu₁ ρ₂ lam₂ mu₂ H k c : ℝ) (g₁ g₂ : ℝ → ℝ) : Prop where
  contDiff_layer : ContDiff ℝ 2 g₁
  contDiff_base : ContDiff ℝ 2 g₂
  /-- The equations of motion in the layer. -/
  eq_layer : ∀ x : Event, x 3 ∈ Ioo 0 H → IsSolutionAt ρ₁ lam₁ mu₁ (shWave k c g₁) x
  /-- The equations of motion below. -/
  eq_base : ∀ x : Event, x 3 < 0 → IsSolutionAt ρ₂ lam₂ mu₂ (shWave k c g₂) x
  /-- The displacement is continuous at the interface. -/
  displacement : ∀ x : Event, x 3 = 0 → shWave k c g₁ x = shWave k c g₂ x
  /-- The traction is continuous at the interface. -/
  traction : ∀ x : Event, x 3 = 0 → ∀ i,
    stress lam₁ mu₁ (shWave k c g₁) x i 2 = stress lam₂ mu₂ (shWave k c g₂) x i 2
  /-- The top of the layer is free. -/
  free : ∀ x : Event, x 3 = H → ∀ i, stress lam₁ mu₁ (shWave k c g₁) x i 2 = 0
  /-- The wave is bound to the surface. -/
  decays : Tendsto g₂ atBot (𝓝 0)

namespace IsLoveWave

variable (h : IsLoveWave ρ₁ lam₁ mu₁ ρ₂ lam₂ mu₂ H k c g₁ g₂)
include h

private theorem ode_layer (hmu : mu₁ ≠ 0) (hk : k ≠ 0) :
    ∀ z ∈ Ioo 0 H, deriv (deriv g₁) z = k ^ 2 * (1 - ρ₁ * c ^ 2 / mu₁) * g₁ z := fun _ hz =>
  profile_of_isSolutionAt hmu hk h.contDiff_layer fun x hx => h.eq_layer x (hx ▸ hz)

private theorem ode_base (hmu : mu₂ ≠ 0) (hk : k ≠ 0) :
    ∀ z < 0, deriv (deriv g₂) z = k ^ 2 * (1 - ρ₂ * c ^ 2 / mu₂) * g₂ z := fun _ hz =>
  profile_of_isSolutionAt hmu hk h.contDiff_base fun x hx => h.eq_base x (hx ▸ hz)

private theorem interface : g₁ 0 = g₂ 0 ∧ mu₁ * deriv g₁ 0 = mu₂ * deriv g₂ 0 := by
  obtain ⟨x, hx, hθ⟩ := exists_event k c 0
  constructor
  · have h1 := congrFun (h.displacement x hx) 1
    simpa [shWave, surfaceWave, mode, hx, hθ] using h1
  · have h1 := h.traction x hx 1
    rw [stress_shWave (h.contDiff_layer.differentiable two_ne_zero),
      stress_shWave (h.contDiff_base.differentiable two_ne_zero)] at h1
    simpa [hx, hθ] using h1

private theorem slope_top (hmu : mu₁ ≠ 0) : deriv g₁ H = 0 := by
  obtain ⟨x, hx, hθ⟩ := exists_event k c H
  have h1 := h.free x hx 1
  rw [stress_shWave (h.contDiff_layer.differentiable two_ne_zero)] at h1
  simpa [hx, hθ, hmu] using h1

/-- A Love wave that vanishes at the interface vanishes everywhere: below, and in the layer. -/
theorem eq_zero_of_interface (hmu₁ : mu₁ ≠ 0) (hmu₂ : mu₂ ≠ 0) (hH : 0 < H) (hk : k ≠ 0)
    (h0 : g₂ 0 = 0) : EqOn g₁ 0 (Icc 0 H) ∧ EqOn g₂ 0 (Iic 0) := by
  have hbase : EqOn g₂ 0 (Iic 0) := by
    set m := k ^ 2 * (1 - ρ₂ * c ^ 2 / mu₂)
    rcases le_or_gt m 0 with hm | hm
    · exact eqOn_zero_of_deriv_deriv_eq_mul h.contDiff_base hm (h.ode_base hmu₂ hk) h.decays
    have he := eqOn_exp_of_deriv_deriv_eq_sq_mul h.contDiff_base (sqrt_pos.2 hm)
      (fun z hz => by rw [sq_sqrt hm.le]; exact h.ode_base hmu₂ hk z hz) h.decays
    intro z hz
    rw [he hz]
    simp [h0]
  have hd : deriv g₂ 0 = 0 := by
    have h1 : HasDerivWithinAt g₂ 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr hbase (hbase self_mem_Iic)
    exact (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _
      (h.contDiff_base.differentiable two_ne_zero 0).hasDerivAt.hasDerivWithinAt h1
  obtain ⟨i1, i2⟩ := h.interface
  rw [hd, mul_zero] at i2
  refine ⟨(eqOn_of_deriv_deriv_eq_mul_left h.contDiff_layer (g := 0) contDiff_const hH
    (h.ode_layer hmu₁ hk) (fun z _ => by simp) (by simp [i1, h0]) ?_).1, hbase⟩
  have h1 : deriv g₁ 0 = 0 := (mul_eq_zero.1 i2).resolve_left hmu₁
  simp [h1]

/-- Below the interface the profile is a decaying exponential: `c < c₂`, and its slope. -/
private theorem decay_below (hρ₂ : 0 < ρ₂) (hmu₂ : 0 < mu₂) (hk : 0 < k) (h0 : g₂ 0 ≠ 0) :
    0 < 1 - c ^ 2 / (mu₂ / ρ₂) ∧
      deriv g₂ 0 = g₂ 0 * (k * √(1 - c ^ 2 / (mu₂ / ρ₂))) := by
  have hm2 : ρ₂ * c ^ 2 / mu₂ = c ^ 2 / (mu₂ / ρ₂) := by field_simp
  have hα2 : 0 < 1 - c ^ 2 / (mu₂ / ρ₂) := by
    by_contra hle
    have hm : k ^ 2 * (1 - ρ₂ * c ^ 2 / mu₂) ≤ 0 := by
      rw [hm2]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) (not_lt.1 hle)
    exact h0 (eqOn_zero_of_deriv_deriv_eq_mul h.contDiff_base hm (h.ode_base hmu₂.ne' hk.ne')
      h.decays self_mem_Iic)
  set α := √(1 - c ^ 2 / (mu₂ / ρ₂)) with hα
  have hα0 : 0 < α := sqrt_pos.2 hα2
  have he := eqOn_exp_of_deriv_deriv_eq_sq_mul h.contDiff_base (mul_pos hk hα0)
    (fun z hz => by
      rw [mul_pow, hα, sq_sqrt hα2.le, ← hm2]
      exact h.ode_base hmu₂.ne' hk.ne' z hz) h.decays
  have hd : deriv g₂ 0 = g₂ 0 * (k * α) := by
    have h1 : HasDerivWithinAt g₂ (g₂ 0 * (k * α)) (Iic 0) 0 := by
      have h2 : HasDerivAt (fun t => g₂ 0 * exp (k * α * t)) (g₂ 0 * (k * α)) 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).const_mul (k * α)).exp).const_mul (g₂ 0)
        simpa using this
      exact h2.hasDerivWithinAt.congr he (he self_mem_Iic)
    exact (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _
      (h.contDiff_base.differentiable two_ne_zero 0).hasDerivAt.hasDerivWithinAt h1
  exact ⟨hα2, hd⟩

/-- In the layer the profile must oscillate: `c₁ < c`. -/
private theorem oscillates_in_layer (hρ₁ : 0 < ρ₁) (hmu₁ : 0 < mu₁) (hmu₂ : 0 < mu₂)
    (hH : 0 < H) (hk : 0 < k) (h0 : g₂ 0 ≠ 0) {α : ℝ} (hα0 : 0 < α)
    (hd : deriv g₂ 0 = g₂ 0 * (k * α)) : 0 < c ^ 2 / (mu₁ / ρ₁) - 1 := by
  have hm1 : ρ₁ * c ^ 2 / mu₁ = c ^ 2 / (mu₁ / ρ₁) := by field_simp
  obtain ⟨i1, i2⟩ := h.interface
  rw [hd] at i2
  have htop := h.slope_top hmu₁.ne'
  have hode := h.ode_layer hmu₁.ne' hk.ne'
  have hg := h.contDiff_layer
  by_contra hle
  set m := k ^ 2 * (1 - ρ₁ * c ^ 2 / mu₁) with hm
  have hm0 : 0 ≤ m := by
    rw [hm, hm1]
    exact mul_nonneg (sq_nonneg k) (by linarith [not_lt.1 hle])
  have hmono : MonotoneOn (fun z => g₁ z * deriv g₁ z) (Icc 0 H) := by
    have hd1 : ∀ z, HasDerivAt g₁ (deriv g₁ z) z := fun z =>
      (hg.differentiable two_ne_zero z).hasDerivAt
    have hd2 : ∀ z, HasDerivAt (deriv g₁) (deriv (deriv g₁) z) z := fun z =>
      ((hg.deriv' (n := 1)).differentiable one_ne_zero z).hasDerivAt
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (hg.continuous.mul (hg.continuous_deriv (by norm_num))).continuousOn
      (fun z _ => ((hd1 z).mul (hd2 z)).hasDerivWithinAt) fun z hz => ?_
    rw [interior_Icc] at hz
    rw [hode z hz]
    nlinarith [mul_nonneg hm0 (sq_nonneg (g₁ z)), sq_nonneg (deriv g₁ z)]
  have h1 := hmono (left_mem_Icc.2 hH.le) (right_mem_Icc.2 hH.le) hH.le
  simp only [htop, mul_zero] at h1
  have h2 : mu₁ * (g₁ 0 * deriv g₁ 0) = mu₂ * (g₂ 0 ^ 2 * (k * α)) := by
    rw [i1]
    linear_combination (g₂ 0) * i2
  have h3 : 0 < mu₂ * (g₂ 0 ^ 2 * (k * α)) :=
    mul_pos hmu₂ (mul_pos (by positivity) (mul_pos hk hα0))
  rw [← h2] at h3
  exact absurd h1 (not_le.2 (pos_of_mul_pos_right h3 hmu₁.le))

/-- A Love wave that moves the interface has `c₁ < c < c₂` and obeys the dispersion relation. -/
private theorem dispersion (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hmu₁ : 0 < mu₁) (hmu₂ : 0 < mu₂)
    (hH : 0 < H) (hk : 0 < k) (h0 : g₂ 0 ≠ 0) :
    mu₁ / ρ₁ < c ^ 2 ∧ c ^ 2 < mu₂ / ρ₂ ∧
      mu₂ * √(1 - c ^ 2 / (mu₂ / ρ₂))
        = mu₁ * √(c ^ 2 / (mu₁ / ρ₁) - 1) * tan (k * H * √(c ^ 2 / (mu₁ / ρ₁) - 1)) := by
  have hm1 : ρ₁ * c ^ 2 / mu₁ = c ^ 2 / (mu₁ / ρ₁) := by field_simp
  obtain ⟨hα2, hd⟩ := h.decay_below hρ₂ hmu₂ hk h0
  set α := √(1 - c ^ 2 / (mu₂ / ρ₂)) with hα
  have hα0 : 0 < α := sqrt_pos.2 hα2
  obtain ⟨i1, i2⟩ := h.interface
  rw [hd] at i2
  have htop := h.slope_top hmu₁.ne'
  have hode := h.ode_layer hmu₁.ne' hk.ne'
  have hg := h.contDiff_layer
  have hβ2 := h.oscillates_in_layer hρ₁ hmu₁ hmu₂ hH hk h0 hα0 hd
  set β := √(c ^ 2 / (mu₁ / ρ₁) - 1) with hβ
  have hβ0 : 0 < β := sqrt_pos.2 hβ2
  set A := g₂ 0 with hA
  set B := mu₂ * α / (mu₁ * β) * g₂ 0 with hB
  set f : ℝ → ℝ := fun z => A * cos (k * β * z) + B * sin (k * β * z) with hf
  have hlin : ∀ z : ℝ, HasDerivAt (fun z => k * β * z) (k * β) z := fun z => by
    simpa using (hasDerivAt_id z).const_mul (k * β)
  have hfd : deriv f = fun z => -(A * (k * β)) * sin (k * β * z) + B * (k * β) * cos (k * β * z) :=
    funext fun z => (((hlin z).cos.const_mul A).add ((hlin z).sin.const_mul B)).deriv.trans
      (by ring)
  have hfdd : ∀ z, deriv (deriv f) z = k ^ 2 * (1 - ρ₁ * c ^ 2 / mu₁) * f z := by
    intro z
    have hβsq : β ^ 2 = c ^ 2 / (mu₁ / ρ₁) - 1 := sq_sqrt hβ2.le
    rw [hfd]
    refine ((((hlin z).sin.const_mul (-(A * (k * β)))).add
      ((hlin z).cos.const_mul (B * (k * β)))).congr_deriv ?_).deriv
    rw [hm1, show 1 - c ^ 2 / (mu₁ / ρ₁) = -β ^ 2 by rw [hβsq]; ring]
    simp only [hf]
    ring
  have hagree := eqOn_of_deriv_deriv_eq_mul_left hg (g := f) (by rw [hf]; fun_prop) hH hode
    (fun z _ => hfdd z) (by simp [hf, hA, i1]) (by
      rw [hfd]
      simp only [mul_zero, sin_zero, cos_zero, mul_one, zero_add, hB]
      field_simp
      linear_combination i2)
  have hfH : deriv f H = 0 := by
    rw [← htop]
    exact (hagree.2 (right_mem_Icc.2 hH.le)).symm
  have hdisp : mu₂ * α * cos (k * H * β) = mu₁ * β * sin (k * H * β) := by
    rw [hfd] at hfH
    simp only [show k * β * H = k * H * β by ring, hB, ← hA] at hfH
    field_simp at hfH
    simp only [show k * β * H = k * H * β by ring] at hfH
    have : A * k * (mu₂ * α * cos (k * H * β) - mu₁ * β * sin (k * H * β)) = 0 := by
      linear_combination hfH
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero h0 hk.ne'))
  have hcos : cos (k * H * β) ≠ 0 := by
    intro hc
    rw [hc, mul_zero] at hdisp
    have hs : sin (k * H * β) = 0 :=
      (mul_eq_zero.1 hdisp.symm).resolve_left (mul_pos hmu₁ hβ0).ne'
    have := sin_sq_add_cos_sq (k * H * β)
    rw [hs, hc] at this
    norm_num at this
  refine ⟨?_, ?_, ?_⟩
  · rwa [sub_pos, one_lt_div (div_pos hmu₁ hρ₁)] at hβ2
  · rwa [sub_pos, div_lt_one (div_pos hmu₂ hρ₂)] at hα2
  · rw [tan_eq_sin_div_cos, ← mul_div_assoc, eq_div_iff hcos]
    exact hdisp

end IsLoveWave

/-- The wave built from the dispersion relation. -/
private theorem isLoveWave_of_dispersion (hmu₁ : mu₁ ≠ 0) (hmu₂ : mu₂ ≠ 0) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k)
    (hα2 : α ^ 2 = 1 - ρ₂ * c ^ 2 / mu₂) (hβ2 : β ^ 2 = ρ₁ * c ^ 2 / mu₁ - 1)
    (hdisp : mu₂ * α * cos (k * H * β) = mu₁ * β * sin (k * H * β)) (lam₁ lam₂ : ℝ) :
    IsLoveWave ρ₁ lam₁ mu₁ ρ₂ lam₂ mu₂ H k c
      (fun z => cos (k * β * z) + mu₂ * α / (mu₁ * β) * sin (k * β * z))
      fun z => exp (k * α * z) := by
  set B := mu₂ * α / (mu₁ * β) with hB
  set f : ℝ → ℝ := fun z => cos (k * β * z) + B * sin (k * β * z) with hf
  set e : ℝ → ℝ := fun z => exp (k * α * z) with he
  have hlin : ∀ a z : ℝ, HasDerivAt (fun z => a * z) a z := fun a z => by
    simpa using (hasDerivAt_id z).const_mul a
  have hfd : deriv f = fun z => -(k * β) * sin (k * β * z) + B * (k * β) * cos (k * β * z) :=
    funext fun z => ((hlin (k * β) z).cos.add ((hlin (k * β) z).sin.const_mul B)).deriv.trans
      (by ring)
  have hfdd : ∀ z, deriv (deriv f) z = -(k * β) ^ 2 * f z := by
    intro z
    rw [hfd]
    refine ((((hlin (k * β) z).sin.const_mul (-(k * β))).add
      ((hlin (k * β) z).cos.const_mul (B * (k * β)))).congr_deriv ?_).deriv
    simp only [hf]
    ring
  have hed : deriv e = fun z => k * α * e z :=
    funext fun z => (hlin (k * α) z).exp.deriv.trans (mul_comm _ _)
  have hedd : ∀ z, deriv (deriv e) z = (k * α) ^ 2 * e z := by
    intro z
    rw [hed]
    refine (((hlin (k * α) z).exp.const_mul (k * α)).congr_deriv ?_).deriv
    simp only [he]
    ring
  have hfc : ContDiff ℝ 2 f := by
    rw [hf]
    fun_prop
  have hec : ContDiff ℝ 2 e := by
    rw [he]
    fun_prop
  have hsol : ∀ (ρ lam mu : ℝ) (g : ℝ → ℝ), ContDiff ℝ 2 g → ∀ x : Event,
      -(ρ * (k * c) ^ 2 * g (x 3)) = mu * (deriv (deriv g) (x 3) - k ^ 2 * g (x 3)) →
      IsSolutionAt ρ lam mu (shWave k c g) x := by
    intro ρ lam mu g hg x h
    refine isSolutionAt_surfaceWave contDiff_const hg contDiff_const ⟨?_, h, ?_⟩
    · simp
    · simp
  refine ⟨hfc, hec, fun x _ => hsol _ _ _ _ hfc x ?_, fun x _ => hsol _ _ _ _ hec x ?_,
    fun x hx => ?_, fun x hx i => ?_, fun x hx i => ?_,
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (mul_pos hk hα))⟩
  · have h1 : ρ₁ * c ^ 2 = mu₁ * (1 + β ^ 2) := by
      rw [hβ2]
      field_simp
      ring
    rw [hfdd]
    linear_combination -(k ^ 2 * f (x 3)) * h1
  · have h1 : ρ₂ * c ^ 2 = mu₂ * (1 - α ^ 2) := by
      rw [hα2]
      field_simp
      ring
    rw [hedd]
    linear_combination -(k ^ 2 * e (x 3)) * h1
  · funext j
    fin_cases j <;> simp [shWave, surfaceWave, mode, hf, he, hx]
  · rw [stress_shWave (hfc.differentiable two_ne_zero),
      stress_shWave (hec.differentiable two_ne_zero)]
    have h1 : mu₁ * deriv f 0 = mu₂ * deriv e 0 := by
      rw [hfd, hed]
      simp only [mul_zero, sin_zero, cos_zero, mul_one, zero_add, hB, he, exp_zero]
      field_simp
    rw [hx, h1]
  · rw [stress_shWave (hfc.differentiable two_ne_zero)]
    have h1 : deriv f H = 0 := by
      rw [hfd]
      simp only [hB]
      field_simp
      simp only [show k * β * H = k * H * β by ring]
      linear_combination k * hdisp
    rw [hx, h1]
    fin_cases i <;> simp

/-- **Love's dispersion relation**: a layer of the thickness `H` on a half space carries a bound
antiplane wave of the wave number `k` and the speed `c` that moves the interface iff
`c₁ < c < c₂` and `mu₂ √(1 - c²/c₂²) = mu₁ √(c²/c₁² - 1) tan (kH √(c²/c₁² - 1))`, where
`c₁ = √(mu₁/ρ₁)` and `c₂ = √(mu₂/ρ₂)`. -/
theorem exists_loveWave_iff (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hmu₁ : 0 < mu₁) (hmu₂ : 0 < mu₂)
    (hH : 0 < H) (hk : 0 < k) (hc : 0 ≤ c) (lam₁ lam₂ : ℝ) :
    (∃ g₁ g₂, IsLoveWave ρ₁ lam₁ mu₁ ρ₂ lam₂ mu₂ H k c g₁ g₂ ∧ g₂ 0 ≠ 0) ↔
      √(mu₁ / ρ₁) < c ∧ c < √(mu₂ / ρ₂) ∧
        mu₂ * √(1 - c ^ 2 / (mu₂ / ρ₂))
          = mu₁ * √(c ^ 2 / (mu₁ / ρ₁) - 1) * tan (k * H * √(c ^ 2 / (mu₁ / ρ₁) - 1)) := by
  have h1 : 0 ≤ mu₁ / ρ₁ := (div_pos hmu₁ hρ₁).le
  rw [sqrt_lt h1 hc, lt_sqrt hc]
  constructor
  · rintro ⟨g₁, g₂, h, h0⟩
    exact h.dispersion hρ₁ hρ₂ hmu₁ hmu₂ hH hk h0
  · rintro ⟨hc1, hc2, hd⟩
    have hβ2 : 0 < c ^ 2 / (mu₁ / ρ₁) - 1 := by
      rwa [sub_pos, one_lt_div (div_pos hmu₁ hρ₁)]
    have hα2 : 0 < 1 - c ^ 2 / (mu₂ / ρ₂) := by
      rwa [sub_pos, div_lt_one (div_pos hmu₂ hρ₂)]
    set α := √(1 - c ^ 2 / (mu₂ / ρ₂)) with hα
    set β := √(c ^ 2 / (mu₁ / ρ₁) - 1) with hβ
    have hα0 : 0 < α := sqrt_pos.2 hα2
    have hβ0 : 0 < β := sqrt_pos.2 hβ2
    have hcos : cos (k * H * β) ≠ 0 := by
      intro h
      rw [tan_eq_sin_div_cos, h, div_zero, mul_zero] at hd
      exact (mul_pos hmu₂ hα0).ne' hd
    have hdisp : mu₂ * α * cos (k * H * β) = mu₁ * β * sin (k * H * β) := by
      rwa [tan_eq_sin_div_cos, ← mul_div_assoc, eq_div_iff hcos] at hd
    refine ⟨_, _, isLoveWave_of_dispersion hmu₁.ne' hmu₂.ne' hα0 hβ0 hk ?_ ?_ hdisp lam₁ lam₂,
      by simp⟩
    · rw [hα, sq_sqrt hα2.le]
      field_simp
    · rw [hβ, sq_sqrt hβ2.le]
      field_simp

/-- **There is a Love wave for every wave number** if the layer is slower than the half space. -/
theorem exists_love_speed (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hmu₁ : 0 < mu₁) (hmu₂ : 0 < mu₂)
    (hH : 0 < H) (hk : 0 < k) (hlt : mu₁ / ρ₁ < mu₂ / ρ₂) (lam₁ lam₂ : ℝ) :
    ∃ c ∈ Ioo (√(mu₁ / ρ₁)) (√(mu₂ / ρ₂)),
      ∃ g₁ g₂, IsLoveWave ρ₁ lam₁ mu₁ ρ₂ lam₂ mu₂ H k c g₁ g₂ ∧ g₂ 0 ≠ 0 := by
  set v := mu₁ / ρ₁ with hv
  set w := mu₂ / ρ₂ with hw
  have hv0 : 0 < v := div_pos hmu₁ hρ₁
  have hw0 : 0 < w := div_pos hmu₂ hρ₂
  -- the relation in terms of `β = √(c²/c₁² - 1)`
  set a : ℝ → ℝ := fun β => √(1 - v * (1 + β ^ 2) / w) with ha
  set f : ℝ → ℝ := fun β => mu₁ * β * sin (k * H * β) - mu₂ * a β * cos (k * H * β) with hf
  set M := √(w / v - 1) with hM
  have hM2 : 0 < w / v - 1 := by rwa [sub_pos, one_lt_div hv0]
  have hM0 : 0 < M := sqrt_pos.2 hM2
  have haM : a M = 0 := by
    simp only [ha, hM, sq_sqrt hM2.le]
    rw [show 1 - v * (1 + (w / v - 1)) / w = 0 by field_simp; ring, sqrt_zero]
  have hapos : ∀ β, 0 ≤ β → β < M → 0 < a β := by
    intro β hβ0 hβM
    refine sqrt_pos.2 ?_
    have h1 : β ^ 2 < w / v - 1 := (lt_sqrt hβ0).1 hβM
    rw [sub_pos, div_lt_one hw0]
    have h2 := mul_lt_mul_of_pos_left (show 1 + β ^ 2 < w / v by linarith) hv0
    rwa [mul_div_cancel₀ _ hv0.ne'] at h2
  set B := min M (π / 2 / (k * H)) with hB
  have hkH : 0 < k * H := mul_pos hk hH
  have hB0 : 0 < B := lt_min hM0 (by positivity)
  have hfB : 0 < f B := by
    have hle : k * H * B ≤ π / 2 := by
      rw [mul_comm]
      exact (le_div_iff₀ hkH).1 (min_le_right _ _)
    have hsin : 0 < sin (k * H * B) :=
      sin_pos_of_pos_of_lt_pi (mul_pos hkH hB0) (by linarith [pi_pos])
    have h1 : mu₂ * a B * cos (k * H * B) = 0 := by
      rcases le_total M (π / 2 / (k * H)) with h | h
      · rw [hB, min_eq_left h, haM, mul_zero, zero_mul]
      · have h2 : k * H * B = π / 2 := by
          rw [hB, min_eq_right h]
          field_simp
        rw [h2, cos_pi_div_two, mul_zero]
    simp only [hf, h1, sub_zero]
    exact mul_pos (mul_pos hmu₁ hB0) hsin
  have hf0 : f 0 < 0 := by
    have h1 := hapos 0 le_rfl hM0
    simp only [hf, mul_zero, sin_zero, cos_zero, mul_one, zero_sub, neg_lt_zero]
    exact mul_pos hmu₂ h1
  have hfc : Continuous f := by
    rw [hf, ha]
    fun_prop
  obtain ⟨β, ⟨hβ0, hβB⟩, hβf⟩ := intermediate_value_Ioo hB0.le hfc.continuousOn ⟨hf0, hfB⟩
  have hβM : β < M := hβB.trans_le (min_le_left _ _)
  have hβ2 : β ^ 2 < w / v - 1 := (lt_sqrt hβ0.le).1 hβM
  set c := √(v * (1 + β ^ 2)) with hc
  have hc2 : c ^ 2 = v * (1 + β ^ 2) := sq_sqrt (by positivity)
  have hcv : c ^ 2 / v - 1 = β ^ 2 := by
    rw [hc2]
    field_simp
    ring
  have hmem : c ∈ Ioo (√v) (√w) := by
    refine ⟨sqrt_lt_sqrt hv0.le ?_, sqrt_lt_sqrt (by positivity) ?_⟩
    · exact lt_mul_of_one_lt_right hv0 (lt_add_of_pos_right 1 (pow_pos hβ0 2))
    · have h2 := mul_lt_mul_of_pos_left (show 1 + β ^ 2 < w / v by linarith) hv0
      rwa [mul_div_cancel₀ _ hv0.ne'] at h2
  have hcos : cos (k * H * β) ≠ 0 := by
    refine (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · linarith [mul_pos hkH hβ0, pi_pos]
    · have h1 : β < π / 2 / (k * H) := hβB.trans_le (min_le_right _ _)
      rw [mul_comm]
      exact (lt_div_iff₀ hkH).1 h1
  refine ⟨c, hmem, (exists_loveWave_iff hρ₁ hρ₂ hmu₁ hmu₂ hH hk (sqrt_nonneg _) lam₁ lam₂).2
    ⟨hmem.1, hmem.2, ?_⟩⟩
  rw [← hv, ← hw, hcv, sqrt_sq hβ0.le, tan_eq_sin_div_cos, ← mul_div_assoc, eq_div_iff hcos,
    show c ^ 2 / w = v * (1 + β ^ 2) / w by rw [hc2]]
  simp only [hf, ha] at hβf
  linear_combination -hβf

end PhysicsMath.Elasticity.SurfaceWaves
