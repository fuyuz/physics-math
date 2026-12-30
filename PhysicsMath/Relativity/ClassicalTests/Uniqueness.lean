module

public import PhysicsMath.ClassicalMechanics.Kepler.Period
public import PhysicsMath.Relativity.ClassicalTests.Equatorial

/-!
# Uniqueness of geodesics, and copies of an equatorial geodesic

Two geodesics with the same position and velocity at one parameter value agree. An equatorial
geodesic of the Schwarzschild metric stays one under a shift of the time and of the angle, a
reflection of the angle and an affine change `λ ↦ kλ + c` of the parameter (also with `k < 0`).
Hence two equatorial geodesics whose radius, radial velocity, energy and angular momentum match up
to the factor `k` are copies of each other.

## Physical assumptions
- Free fall follows geodesics (`General/Postulates.lean`).

## Main results
- `IsGeodesicOn.eqOn_of_initial`: uniqueness, for every chart metric
- `IsEquatorialGeodesic.copy`, `IsEquatorialGeodesic.eqOn_copy`

## References
- R. M. Wald, *General Relativity*, §6.3
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General PhysicsMath.Relativity.BlackHoles
open PhysicsMath.ClassicalMechanics.Kepler

namespace PhysicsMath.Relativity.ClassicalTests

/-- **Uniqueness of geodesics**: two geodesics on an open interval of parameter values with the
same position and velocity at one value agree on the whole interval. -/
theorem _root_.PhysicsMath.Relativity.General.IsGeodesicOn.eqOn_of_initial {n : ℕ}
    {g : ChartMetric n} {x y : ℝ → Fin n → ℝ} {s : Set ℝ} {l₀ : ℝ} (hx : IsGeodesicOn g x s)
    (hy : IsGeodesicOn g y s) (hs : IsOpen s) (hs' : IsPreconnected s) (h₀ : l₀ ∈ s)
    (h : x l₀ = y l₀) (h' : deriv x l₀ = deriv y l₀) : EqOn x y s := by
  set F : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) :=
    fun z => (z.2, -geodesicTerm g z.1 z.2) with hF
  set U : Set ((Fin n → ℝ) × (Fin n → ℝ)) := g.domain ×ˢ univ with hU
  have hUo : IsOpen U := g.isOpen_domain.prod isOpen_univ
  have hC : ContDiffOn ℝ 1 F U := by
    intro z hz
    have hz1 : z.1 ∈ g.domain := hz.1
    have hv : ∀ a, ContDiffAt ℝ 1 (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 a) z :=
      fun a => (contDiffAt_pi.1 contDiffAt_snd) a
    have hΓ : ∀ b a c, ContDiffAt ℝ 1
        (fun z : (Fin n → ℝ) × (Fin n → ℝ) => g.christoffel z.1 b a c) z := fun b a c => by
      have h : ContDiffAt ℝ 1 (fun y => g.christoffel y b a c) z.1 :=
        (g.smooth_christoffel hz1 b a c).of_le (WithTop.coe_le_coe.2 le_top)
      exact h.comp z contDiffAt_fst
    refine (contDiffAt_snd.prodMk (contDiffAt_pi.2 fun a => ?_)).contDiffWithinAt
    simp only [geodesicTerm, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    exact (ContDiffAt.sum fun b _ => (hv b).mul (ContDiffAt.sum fun c _ =>
      (hΓ b a c).mul (hv c))).neg
  have hsol : ∀ w : ℝ → Fin n → ℝ, IsGeodesicOn g w s → ∀ t ∈ s,
      (w t, deriv w t) ∈ U ∧ HasDerivAt (fun t => (w t, deriv w t)) (F (w t, deriv w t)) t :=
    fun w hw t ht => ⟨⟨hw.mem_domain t ht, mem_univ _⟩,
      (hw.differentiableAt t ht).hasDerivAt.prodMk (hw.equation t ht)⟩
  have key := eqOn_of_hasDerivAt (y := fun t => (x t, deriv x t))
    (z := fun t => (y t, deriv y t)) hUo hC hs hs' (hsol x hx) (hsol y hy) h₀
    (Prod.ext h h')
  exact fun t ht => congrArg Prod.fst (key ht)

variable {rs η η' k c σ t₀ φ₀ m l₁ : ℝ} {hrs : 0 ≤ rs} {x y : ℝ → Fin 4 → ℝ} {s s' t : Set ℝ}

/-- The **copy** of an equatorial worldline `x`: the parameter `λ` is replaced by `kλ + c`, the time
is shifted by `t₀`, the angle is multiplied by `σ = ±1` and shifted by `φ₀`. -/
noncomputable def copyCurve (x : ℝ → Fin 4 → ℝ) (k c t₀ σ φ₀ : ℝ) (l : ℝ) : Fin 4 → ℝ :=
  ![t₀ + x (k * l + c) 0, x (k * l + c) 1, Real.pi / 2, φ₀ + σ * x (k * l + c) 3]

private theorem hasDerivAt_affine (k c l : ℝ) : HasDerivAt (fun l => k * l + c) k l := by
  simpa using ((hasDerivAt_id l).const_mul k).add_const c

/-- A copy of an equatorial geodesic is an equatorial geodesic, with `g(u, u) = k² η`. -/
theorem IsEquatorialGeodesic.copy (h : IsEquatorialGeodesic rs hrs η x s) (hσ : σ ^ 2 = 1)
    (ht : IsOpen t) (ht' : IsPreconnected t) (hmaps : ∀ l ∈ t, k * l + c ∈ s) {E L : ℝ}
    (hE : ∀ l ∈ s, energy rs x l = E) (hL : ∀ l ∈ s, angularMomentum x l = L) :
    IsEquatorialGeodesic rs hrs (k ^ 2 * η) (copyCurve x k c t₀ σ φ₀) t := by
  refine isEquatorialGeodesic_of_equations (E := k * E) (L := σ * k * L)
    (p := fun l => k * deriv x (k * l + c) 1) hrs ht ht'
    (fun l hl => h.lt_radius (hmaps l hl)) (fun l hl => ?_) (fun l hl => ?_) (fun l hl => ?_)
    (fun l hl => ?_) (fun l hl => ?_)
  · exact ((h.hasDerivAt_radius (hmaps l hl)).comp l (hasDerivAt_affine k c l)).congr_deriv
      (mul_comm _ _)
  · have hm := hmaps l hl
    have hd := ((h.hasDerivAt_radialVelocity hm hm).comp l (hasDerivAt_affine k c l)).const_mul k
    refine hd.congr_deriv ?_
    have hσL : (σ * k * L) ^ 2 = k ^ 2 * L ^ 2 := by
      rw [mul_pow, mul_pow, hσ, one_mul]
    rw [hL _ hm, radialAcceleration, radialAcceleration, hσL]
    ring
  · have hm := hmaps l hl
    refine (((h.hasDerivAt_time hm hm).comp l (hasDerivAt_affine k c l)).const_add t₀).congr_deriv
      ?_
    rw [hE _ hm]
    ring
  · have hm := hmaps l hl
    refine ((((h.hasDerivAt_angle hm hm).comp l (hasDerivAt_affine k c l)).const_mul σ).const_add
      φ₀).congr_deriv ?_
    rw [hL _ hm]
    ring
  · have hm := hmaps l hl
    have hr := h.radial hm hm
    rw [hE _ hm, hL _ hm] at hr
    have hσL : (σ * k * L) ^ 2 = k ^ 2 * L ^ 2 := by
      rw [mul_pow, mul_pow, hσ, one_mul]
    simp only [effectivePotential] at hr ⊢
    rw [hσL]
    linear_combination k ^ 2 * hr

/-- **Two equatorial geodesics with matching data are copies of each other.** If at `l₁` the
geodesic `x` has the radius of `y` at `m`, `k` times its radial velocity and energy and `σk` times
its angular momentum, then `x(λ)` is the copy of `y` with the parameter `k (λ - l₁) + m`, wherever
both are defined. -/
theorem IsEquatorialGeodesic.eqOn_copy (hx : IsEquatorialGeodesic rs hrs η x s)
    (hy : IsEquatorialGeodesic rs hrs η' y s') (hk : k ≠ 0) (hσ : σ ^ 2 = 1) (h₁ : l₁ ∈ s)
    (hm : m ∈ s') (hr : x l₁ 1 = y m 1) (hp : deriv x l₁ 1 = k * deriv y m 1)
    (hE : energy rs x l₁ = k * energy rs y m)
    (hL : angularMomentum x l₁ = σ * k * angularMomentum y m) :
    EqOn x (copyCurve y k (m - k * l₁) (x l₁ 0 - y m 0) σ (x l₁ 3 - σ * y m 3))
      (s ∩ (fun l => k * l + (m - k * l₁)) ⁻¹' s') := by
  set c := m - k * l₁ with hc
  set t := s ∩ (fun l => k * l + c) ⁻¹' s' with ht
  have hcm : k * l₁ + c = m := by rw [hc]; ring
  have h₁t : l₁ ∈ t := ⟨h₁, by rw [mem_preimage, hcm]; exact hm⟩
  have hto : IsOpen t := hx.isOpen.inter (hy.isOpen.preimage (by fun_prop))
  have htc : IsPreconnected t := by
    have himg : (fun l => k * l + c) ⁻¹' s' = (fun u => (u - c) / k) '' s' := by
      ext l
      constructor
      · intro hl
        refine ⟨k * l + c, hl, ?_⟩
        change (k * l + c - c) / k = l
        rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hk]
      · rintro ⟨u, hu, rfl⟩
        have e : k * ((u - c) / k) + c = u := by
          rw [mul_div_cancel₀ _ hk, sub_add_cancel]
        rwa [mem_preimage, e]
    have h2 : IsPreconnected ((fun l => k * l + c) ⁻¹' s') := by
      rw [himg]
      exact hy.isPreconnected.image _ (by fun_prop)
    exact (hx.isPreconnected.ordConnected.inter h2.ordConnected).isPreconnected
  have hz := hy.copy (t₀ := x l₁ 0 - y m 0) (φ₀ := x l₁ 3 - σ * y m 3) hσ hto htc
    (c := c) (k := k) (fun l hl => hl.2)
    (fun l hl => hy.energy_const hl hm) (fun l hl => hy.angularMomentum_const hl hm)
  have hxt := hx.mono (inter_subset_left : t ⊆ s) hto htc
  set z := copyCurve y k c (x l₁ 0 - y m 0) σ (x l₁ 3 - σ * y m 3) with hzdef
  have hz1 : z l₁ 1 = x l₁ 1 := by simp [hzdef, copyCurve, hcm, hr]
  have hpos : z l₁ = x l₁ := by
    ext a
    fin_cases a
    · simp [hzdef, copyCurve, hcm]
    · exact hz1
    · simp [hzdef, copyCurve, hx.polar l₁ h₁]
    · simp [hzdef, copyCurve, hcm]
  have hdz1 : deriv z l₁ 1 = deriv x l₁ 1 := by
    have h : HasDerivAt (fun l => z l 1) (k * deriv y m 1) l₁ := by
      have h := (hy.hasDerivAt_radius (l := k * l₁ + c) (hcm.symm ▸ hm)).comp l₁
        (hasDerivAt_affine k c l₁)
      rw [hcm] at h
      exact h.congr_deriv (mul_comm _ _)
    rw [hp]
    exact (hz.hasDerivAt_radius h₁t).unique h
  have hdz0 : deriv z l₁ 0 = deriv x l₁ 0 := by
    have h : HasDerivAt (fun l => z l 0) (k * energy rs y m / (1 - rs / x l₁ 1)) l₁ := by
      have h := ((hy.hasDerivAt_time (l := k * l₁ + c) (hcm.symm ▸ hm) hm).comp l₁
        (hasDerivAt_affine k c l₁)).const_add (x l₁ 0 - y m 0)
      rw [hcm, ← hr] at h
      refine h.congr_deriv ?_
      ring
    have h' := hx.hasDerivAt_time h₁ h₁
    rw [hE] at h'
    exact ((hasDerivAt_coordinate hz.geodesic h₁t 0).unique h).trans
      ((hasDerivAt_coordinate hx.geodesic h₁ 0).unique h').symm
  have hdz3 : deriv z l₁ 3 = deriv x l₁ 3 := by
    have h : HasDerivAt (fun l => z l 3) (σ * k * angularMomentum y m / x l₁ 1 ^ 2) l₁ := by
      have h := (((hy.hasDerivAt_angle (l := k * l₁ + c) (hcm.symm ▸ hm) hm).comp l₁
        (hasDerivAt_affine k c l₁)).const_mul σ).const_add (x l₁ 3 - σ * y m 3)
      rw [hcm, ← hr] at h
      refine h.congr_deriv ?_
      ring
    have h' := hx.hasDerivAt_angle h₁ h₁
    rw [hL] at h'
    exact ((hasDerivAt_coordinate hz.geodesic h₁t 3).unique h).trans
      ((hasDerivAt_coordinate hx.geodesic h₁ 3).unique h').symm
  have hvel : deriv z l₁ = deriv x l₁ := by
    ext a
    fin_cases a
    · exact hdz0
    · exact hdz1
    · exact (hz.deriv_polar h₁t).trans (hx.deriv_polar h₁).symm
    · exact hdz3
  exact hxt.geodesic.eqOn_of_initial hz.geodesic hto htc h₁t hpos.symm hvel.symm

/-- **Circles**: an equatorial geodesic with `r' = 0` at a radius where the radial acceleration
vanishes stays at this radius. -/
theorem IsEquatorialGeodesic.radius_const_of_equilibrium
    (h : IsEquatorialGeodesic rs hrs η x s) (h₁ : l₁ ∈ s) (hp : deriv x l₁ 1 = 0)
    (hacc : radialAcceleration rs η (angularMomentum x l₁) (x l₁ 1) = 0) :
    ∀ l ∈ s, x l 1 = x l₁ 1 := by
  set R := x l₁ 1 with hR
  set E := BlackHoles.energy rs x l₁ with hE
  set L := angularMomentum x l₁ with hL
  have hR0 : 0 < R := h.radius_pos h₁
  have hrsR : rs < R := h.lt_radius h₁
  have hfirst : (0 : ℝ) ^ 2 + effectivePotential rs η L R = E ^ 2 := by
    have h2 := h.radial h₁ h₁
    rwa [← hR, hp, ← hL, ← hE] at h2
  have hy := isEquatorialGeodesic_of_equations (rs := rs) (η := η) (E := E) (L := L) hrs
    isOpen_univ isPreconnected_univ (T := fun l => E / (1 - rs / R) * l) (r := fun _ => R)
    (p := fun _ => 0) (φ := fun l => L / R ^ 2 * l) (fun _ _ => hrsR)
    (fun l _ => hasDerivAt_const l R)
    (fun l _ => (hasDerivAt_const l (0 : ℝ)).congr_deriv hacc.symm)
    (fun l _ => by simpa using (hasDerivAt_id l).const_mul (E / (1 - rs / R)))
    (fun l _ => by simpa using (hasDerivAt_id l).const_mul (L / R ^ 2))
    (fun _ _ => hfirst)
  set y : ℝ → Fin 4 → ℝ :=
    fun l => ![E / (1 - rs / R) * l, R, Real.pi / 2, L / R ^ 2 * l] with hydef
  have hy1 : ∀ l, y l 1 = R := fun l => by simp [hydef]
  have hdy1 : deriv y l₁ 1 = 0 :=
    (hy.hasDerivAt_radius (mem_univ l₁)).unique
      (by simpa only [hy1] using hasDerivAt_const l₁ R)
  have hyE : BlackHoles.energy rs y l₁ = E := by
    have h1 : deriv y l₁ 0 = E / (1 - rs / R) := by
      refine (hasDerivAt_coordinate hy.geodesic (mem_univ l₁) 0).unique ?_
      simpa [hydef] using (hasDerivAt_id l₁).const_mul (E / (1 - rs / R))
    have hf := (hy.lapse_pos (mem_univ l₁)).ne'
    rw [hy1] at hf
    rw [BlackHoles.energy, hy1, h1, mul_div_cancel₀ _ hf]
  have hyL : angularMomentum y l₁ = L := by
    have h1 : deriv y l₁ 3 = L / R ^ 2 := by
      refine (hasDerivAt_coordinate hy.geodesic (mem_univ l₁) 3).unique ?_
      simpa [hydef] using (hasDerivAt_id l₁).const_mul (L / R ^ 2)
    rw [hy.angularMomentum_apply (mem_univ l₁), hy1, h1,
      mul_div_cancel₀ _ (pow_ne_zero 2 hR0.ne')]
  have hcopy := h.eqOn_copy hy (k := 1) (σ := 1) (m := l₁) one_ne_zero (one_pow 2) h₁
    (mem_univ l₁) (by rw [hy1, ← hR]) (by rw [hp, hdy1, mul_zero])
    (by rw [hyE, one_mul]) (by rw [hyL, one_mul, one_mul])
  rw [preimage_univ, inter_univ] at hcopy
  intro l hl
  rw [hcopy hl]
  simp [copyCurve, hy1]

end PhysicsMath.Relativity.ClassicalTests
