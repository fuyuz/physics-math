module

public import PhysicsMath.Astrophysics.StellarStructure.Polytrope
public import PhysicsMath.Mathematics.QuarticRoot

/-!
# Eddington's limit and Eddington's standard model: the luminosity of the stars

In a star light diffuses outwards. The gradient of the radiation pressure `P_rad = aT⁴/3` carries
the luminosity `L(r)` against the opacity `κ` per mass: `P_rad' = -κρL/(4πc r²)`.

- **Eddington's limit**: where the pressure of the gas does not increase outwards,
  `κ L ≤ 4πcG m`: light that shines more strongly would blow the matter away.
- **The standard model**: if `κL/m` does not depend on the radius, then `P_rad = (1 - β)P` with a
  constant `β`, and the luminosity of the star is `L = (1 - β) 4πcGM/κ`. With the ideal gas
  `P_gas = (k/m̄) ρT` the star is a polytrope of index `3`, with
  `K³ = 3(1 - β)(k/m̄)⁴/(aβ⁴)`.
- **Eddington's quartic**: the mass of this polytrope fixes `β`:
  `(1 - β)/β⁴ = πG³a m̄⁴M²/(48 w₁²k⁴)`, where `w₁ = ξ₁²θ'(ξ₁)`. For every mass there is exactly
  one `β ∈ (0, 1)`. It falls from `1` to `0` with the mass: heavy stars are held up by light. The
  luminosity stays below `4πcGM/κ`, increases with `M`, and grows like `M³` for light stars.

## Physical assumptions
- Hydrostatic equilibrium, `Star.IsInEquilibrium`.
- The **diffusion of radiation** inside a star, `IsRadiativeDiffusion`, with `P_rad = aT⁴/3`, is an
  input that describes the system. So are the ideal gas law and, for the standard model, the
  constancy of `κL/m`.

## Main definitions
- `Star.IsRadiativeDiffusion`, `eddingtonConstant`, `eddingtonParameter`,
  `eddingtonLuminosity`

## Main results
- `Star.opacity_mul_luminosity_le`: Eddington's limit
- `Star.radiationPressure_eq_of_eddington`, `Star.luminosity_surface_of_eddington`
- `Star.pressure_eq_polytrope_of_eddington`
- `LaneEmdenSolution.totalMass_eddington_iff`: Eddington's quartic
- `LaneEmdenSolution.existsUnique_eddington`: every mass has exactly one `β`
- `LaneEmdenSolution.exists_eddingtonModel`: the equations of the standard model are satisfied
- `eddingtonBeta_mass_dependence`, `LaneEmdenSolution.eddingtonLuminosity_eq`,
  `eddingtonLuminosity_lt`, `strictMonoOn_eddingtonLuminosity`,
  `tendsto_eddingtonLuminosity_div_cube`

## Not covered
Convection, the sources of the energy, the dependence of `κ` on temperature and density, and the
existence of a solution of the equation of Lane and Emden for `n = 3`, which is assumed as a
`LaneEmdenSolution 3`.

## References
- A. S. Eddington, *On the Relation between the Masses and Luminosities of the Stars*, Mon. Not.
  R. Astron. Soc. 84, 308 (1924)
- S. Rosseland, *Note on the Absorption of Radiation within a Star*, Mon. Not. R. Astron. Soc. 84,
  525 (1924)
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics
open scoped Real Topology

namespace PhysicsMath.Astrophysics.StellarStructure

namespace Star

variable (s : Star) {G c r a k mb β η : ℝ} {κ L Prad T : ℝ → ℝ}

/-- **Diffusion of radiation**: `P_rad' = -κρL/(4πc r²)` inside the star. -/
def IsRadiativeDiffusion (c : ℝ) (κ L Prad : ℝ → ℝ) : Prop :=
  ∀ r ∈ Ioo 0 s.R, HasDerivAt Prad (-(κ r * s.density r * L r / (4 * π * c * r ^ 2))) r

/-- **Eddington's limit**: where there is matter and the pressure of the gas `P - P_rad` does not
increase outwards, `κ L(r) ≤ 4πcG m(r)`. -/
theorem opacity_mul_luminosity_le (h : s.IsInEquilibrium G) (hd : s.IsRadiativeDiffusion c κ L Prad)
    (hc : 0 < c) (hr : r ∈ Ioo 0 s.R) (hρ : 0 < s.density r) {d : ℝ}
    (hg : HasDerivAt (fun r => s.pressure r - Prad r) d r) (hd0 : d ≤ 0) :
    κ r * L r ≤ 4 * π * c * G * s.mass r := by
  have hu := hg.unique ((h r hr).sub (hd r hr))
  have hr0 := hr.1
  have hπ := Real.pi_pos
  have e : d = s.density r / (4 * π * c * r ^ 2) * (κ r * L r - 4 * π * c * G * s.mass r) := by
    rw [hu]
    field_simp
    ring
  rw [e] at hd0
  have h1 : 0 < s.density r / (4 * π * c * r ^ 2) := by positivity
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_right hd0 h1)

/-- **Eddington's standard model**: if `κL = η m` and both pressures vanish at the surface, the
radiation pressure is the fixed fraction `η/(4πcG)` of the pressure. -/
theorem radiationPressure_eq_of_eddington (h : s.IsInEquilibrium G)
    (hd : s.IsRadiativeDiffusion c κ L Prad) (hc : 0 < c) (hG : 0 < G)
    (hη : ∀ r ∈ Ioo 0 s.R, κ r * L r = η * s.mass r) (hPc : ContinuousOn Prad (Icc 0 s.R))
    (hPR : Prad s.R = 0) (hr : r ∈ Icc 0 s.R) :
    Prad r = η / (4 * π * c * G) * s.pressure r := by
  set f : ℝ → ℝ := fun r => Prad r - η / (4 * π * c * G) * s.pressure r with hf
  have hfc : ContinuousOn f (Icc 0 s.R) := hPc.sub (continuousOn_const.mul s.continuousOn_pressure)
  have hfd : ∀ x ∈ Ioo 0 s.R, HasDerivAt f 0 x := fun x hx => by
    refine ((hd x hx).sub ((h x hx).const_mul (η / (4 * π * c * G)))).congr_deriv ?_
    have hx0 := hx.1.ne'
    have hπ := Real.pi_pos.ne'
    have hc0 := hc.ne'
    have hG0 := hG.ne'
    rw [show κ x * s.density x * L x = s.density x * (κ x * L x) by ring, hη x hx]
    field_simp
    ring
  have hfR : f s.R = 0 := by
    simp only [hf, hPR, s.pressure_surface, mul_zero, sub_zero]
  have h1 : EqOn f (fun _ => 0) (Ioo 0 s.R) := fun x hx => by
    have := constant_of_has_deriv_right_zero (a := x) (b := s.R) (f := f)
      (hfc.mono (Icc_subset_Icc hx.1.le le_rfl))
      (fun y hy => by
        have hy' : y ∈ Ioo 0 s.R := ⟨hx.1.trans_le hy.1, hy.2⟩
        exact (hfd y hy').hasDerivWithinAt) s.R ⟨hx.2.le, le_rfl⟩
    rw [hfR] at this
    exact this.symm
  have h2 : EqOn f (fun _ => 0) (Icc 0 s.R) :=
    h1.of_subset_closure hfc continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo s.R_pos.ne])
  exact sub_eq_zero.1 (h2 hr)

/-- The luminosity at the surface of the standard model: `κL = (1 - β) 4πcGM`, where
`P_rad = (1 - β)P`. -/
theorem luminosity_surface_of_eddington (hc : 0 < c) (hG : 0 < G)
    (hβ : 1 - β = η / (4 * π * c * G)) (hη : κ s.R * L s.R = η * s.mass s.R) :
    κ s.R * L s.R = (1 - β) * (4 * π * c * G * s.totalMass) := by
  have hπ := Real.pi_pos.ne'
  have hc0 := hc.ne'
  have hG0 := hG.ne'
  rw [hη, hβ, totalMass]
  field_simp

end Star

/-- The constant `K` of the standard model, `K³ = 3(1 - β)(k/m̄)⁴/(aβ⁴)`. -/
noncomputable def eddingtonConstant (a k mb β : ℝ) : ℝ :=
  (3 * (1 - β) * (k / mb) ^ 4 / (a * β ^ 4)) ^ (((3 : ℕ) : ℝ)⁻¹)

variable {G c a k mb β κ M : ℝ}

theorem eddingtonConstant_pow_three (ha : 0 < a) (hβ1 : β ≤ 1) :
    eddingtonConstant a k mb β ^ 3 = 3 * (1 - β) * (k / mb) ^ 4 / (a * β ^ 4) := by
  have : 0 ≤ 1 - β := sub_nonneg.2 hβ1
  refine Real.rpow_inv_natCast_pow ?_ three_ne_zero
  positivity

theorem eddingtonConstant_pos (ha : 0 < a) (hk : 0 < k) (hmb : 0 < mb) (hβ : 0 < β) (hβ1 : β < 1) :
    0 < eddingtonConstant a k mb β := by
  have : 0 < 1 - β := sub_pos.2 hβ1
  refine Real.rpow_pos_of_pos ?_ _
  positivity

/-- **The standard model is a polytrope of index `3`**: where `T > 0`, `P = K ρ^{4/3}`. -/
theorem Star.pressure_eq_polytrope_of_eddington (s : Star) (h : s.IsInEquilibrium G) (hG : 0 ≤ G)
    (ha : 0 < a) (hβ : 0 < β) {T : ℝ → ℝ} {r : ℝ} (hr : r ∈ Icc 0 s.R) (hT : 0 < T r)
    (hrad : (1 - β) * s.pressure r = a * T r ^ 4 / 3)
    (hgas : β * s.pressure r = k / mb * s.density r * T r) :
    s.pressure r = eddingtonConstant a k mb β * s.density r ^ (1 + 1 / 3 : ℝ) := by
  have hP0 := s.pressure_nonneg h hG hr
  have hρ := s.density_nonneg r hr
  have h1 : 0 < (1 - β) * s.pressure r := by
    rw [hrad]
    positivity
  have hP : 0 < s.pressure r := hP0.lt_of_ne fun e => by
    rw [← e, mul_zero] at h1
    exact lt_irrefl _ h1
  have hβ1 : β < 1 := by linarith [pos_of_mul_pos_left h1 hP.le]
  have hK := eddingtonConstant_pow_three (k := k) (mb := mb) ha hβ1.le
  have h3 : s.pressure r ^ 3 = eddingtonConstant a k mb β ^ 3 * s.density r ^ 4 := by
    have e1 : (β * s.pressure r) ^ 4 = (k / mb) ^ 4 * s.density r ^ 4 * T r ^ 4 := by
      rw [hgas]
      ring
    have e2 : T r ^ 4 = 3 * ((1 - β) * s.pressure r) / a := by
      rw [hrad]
      field_simp
    rw [e2] at e1
    rw [hK]
    have := ha.ne'
    have := hβ.ne'
    field_simp at e1 ⊢
    linear_combination e1
  have hK0 : 0 ≤ eddingtonConstant a k mb β := by
    have : 0 ≤ 1 - β := sub_nonneg.2 hβ1.le
    refine Real.rpow_nonneg ?_ _
    positivity
  refine (pow_left_inj₀ hP0 (mul_nonneg hK0 (Real.rpow_nonneg hρ _)) three_ne_zero).1 ?_
  rw [h3, mul_pow, ← Real.rpow_mul_natCast hρ, ← Real.rpow_natCast (s.density r) 4]
  norm_num

/-! ### Eddington's quartic -/

/-- `x = πG³a m̄⁴M²/(48 w₁²k⁴)`, so that `(1 - β)/β⁴ = x`. -/
noncomputable def eddingtonParameter (G a k mb w₁ M : ℝ) : ℝ :=
  π * G ^ 3 * a * mb ^ 4 / (48 * w₁ ^ 2 * k ^ 4) * M ^ 2

/-- The luminosity `L = (1 - β) 4πcGM/κ` of the standard model of the mass `M`. -/
noncomputable def eddingtonLuminosity (G c κ a k mb w₁ M : ℝ) : ℝ :=
  (1 - quarticRoot (eddingtonParameter G a k mb w₁ M)) * (4 * π * c * G * M / κ)

variable {w₁ : ℝ}

theorem eddingtonParameter_pos (hG : 0 < G) (ha : 0 < a) (hk : 0 < k) (hmb : 0 < mb)
    (hw : w₁ ≠ 0) (hM : M ≠ 0) : 0 < eddingtonParameter G a k mb w₁ M := by
  have := Real.pi_pos
  unfold eddingtonParameter
  positivity

theorem tendsto_eddingtonParameter_zero (hG : 0 < G) (ha : 0 < a) (hk : 0 < k) (hmb : 0 < mb)
    (hw : w₁ ≠ 0) :
    Tendsto (fun M => eddingtonParameter G a k mb w₁ M) (𝓝[>] 0) (𝓝[≥] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun M (hM : 0 < M) =>
    (eddingtonParameter_pos hG ha hk hmb hw hM.ne').le⟩
  have hc : Continuous fun M => eddingtonParameter G a k mb w₁ M := by
    unfold eddingtonParameter
    fun_prop
  have h0 : eddingtonParameter G a k mb w₁ 0 = 0 := by simp [eddingtonParameter]
  have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [h0] at this

/-- **Heavy stars are held up by light**: the fraction `β` of the gas in the pressure falls with
the mass, from `1` for light stars to `0` for heavy ones. -/
theorem eddingtonBeta_mass_dependence (hG : 0 < G) (ha : 0 < a) (hk : 0 < k) (hmb : 0 < mb)
    (hw : w₁ ≠ 0) :
    StrictAntiOn (fun M => quarticRoot (eddingtonParameter G a k mb w₁ M)) (Ioi 0) ∧
      Tendsto (fun M => quarticRoot (eddingtonParameter G a k mb w₁ M)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun M => quarticRoot (eddingtonParameter G a k mb w₁ M)) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  have hA : 0 < π * G ^ 3 * a * mb ^ 4 / (48 * w₁ ^ 2 * k ^ 4) := by positivity
  refine ⟨fun x (hx : 0 < x) y (hy : 0 < y) hxy => ?_,
    tendsto_quarticRoot_zero.comp (tendsto_eddingtonParameter_zero hG ha hk hmb hw), ?_⟩
  · exact strictAntiOn_quarticRoot (eddingtonParameter_pos hG ha hk hmb hw hx.ne').le
      (eddingtonParameter_pos hG ha hk hmb hw hy.ne').le
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.le two_ne_zero) hA)
  · exact tendsto_quarticRoot_atTop.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hA)

/-- The luminosity of the standard model stays below Eddington's limit. -/
theorem eddingtonLuminosity_lt (hG : 0 < G) (hc : 0 < c) (hκ : 0 < κ) (ha : 0 < a) (hk : 0 < k)
    (hmb : 0 < mb) (hw : w₁ ≠ 0) (hM : 0 < M) :
    eddingtonLuminosity G c κ a k mb w₁ M < 4 * π * c * G * M / κ := by
  have := Real.pi_pos
  have h := quarticRoot_pos (eddingtonParameter_pos hG ha hk hmb hw hM.ne').le
  exact mul_lt_of_lt_one_left (by positivity) (by linarith)

/-- **Heavier stars are brighter.** -/
theorem strictMonoOn_eddingtonLuminosity (hG : 0 < G) (hc : 0 < c) (hκ : 0 < κ) (ha : 0 < a)
    (hk : 0 < k) (hmb : 0 < mb) (hw : w₁ ≠ 0) :
    StrictMonoOn (eddingtonLuminosity G c κ a k mb w₁) (Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  have hπ := Real.pi_pos
  have hpx := eddingtonParameter_pos hG ha hk hmb hw hx.ne'
  have hpy := eddingtonParameter_pos hG ha hk hmb hw hy.ne'
  have hlt : eddingtonParameter G a k mb w₁ x < eddingtonParameter G a k mb w₁ y :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.le two_ne_zero) (by positivity)
  have hβ := strictAntiOn_quarticRoot hpx.le hpy.le hlt
  have h1 := quarticRoot_lt_one hpx
  refine mul_lt_mul'' (sub_lt_sub_left hβ 1)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy (by positivity)) hκ)
    (sub_nonneg.2 h1.le) (by positivity)

/-- **The luminosity of light stars grows like `M³`**: `L/M³` tends to a positive constant. -/
theorem tendsto_eddingtonLuminosity_div_cube (hG : 0 < G) (ha : 0 < a) (hk : 0 < k)
    (hmb : 0 < mb) (hw : w₁ ≠ 0) (c κ : ℝ) :
    Tendsto (fun M => eddingtonLuminosity G c κ a k mb w₁ M / M ^ 3) (𝓝[>] 0)
      (𝓝 (4 * π * c * G / κ * eddingtonParameter G a k mb w₁ 1)) := by
  have hp := tendsto_eddingtonParameter_zero hG ha hk hmb hw
  have h1 := (((tendsto_quarticRoot_zero.comp hp).pow 4).const_mul
    (4 * π * c * G / κ * eddingtonParameter G a k mb w₁ 1))
  rw [one_pow, mul_one] at h1
  refine h1.congr' (eventually_mem_nhdsWithin.mono fun M (hM : 0 < M) => ?_)
  have h := quarticRoot_eq (eddingtonParameter_pos hG ha hk hmb hw hM.ne').le
  have e : 1 - quarticRoot (eddingtonParameter G a k mb w₁ M)
      = eddingtonParameter G a k mb w₁ M * quarticRoot (eddingtonParameter G a k mb w₁ M) ^ 4 := by
    linarith
  have e2 : eddingtonParameter G a k mb w₁ M = eddingtonParameter G a k mb w₁ 1 * M ^ 2 := by
    simp only [eddingtonParameter]
    ring
  simp only [Function.comp_apply, eddingtonLuminosity, e]
  generalize quarticRoot (eddingtonParameter G a k mb w₁ M) = b
  rw [e2]
  have := hM.ne'
  field_simp

namespace LaneEmdenSolution

variable {ρc : ℝ} (S : LaneEmdenSolution 3)

/-- A polytrope of index `3` with matter at its centre has `w(ξ₁) < 0`. -/
theorem w_surface_neg (hθ : 0 < S.θ 0) : S.w S.ξ₁ < 0 := by
  have h3 : (0 : ℝ) < 3 := three_pos
  set s := S.star h3 one_pos one_pos one_pos with hs
  have h0 : 0 < s.density 0 := by
    have e : s.density 0 = 1 * S.θ (0 / lengthUnit 3 1 1 1) ^ (3 : ℝ) := rfl
    rw [e, zero_div, one_mul]
    exact Real.rpow_pos_of_pos hθ _
  have hm := s.mass_pos_of_antitoneOn (S.antitoneOn_density_star h3 one_pos one_pos one_pos) h0
    (right_mem_Ioc.2 s.R_pos)
  have e : s.mass s.R = s.totalMass := rfl
  rw [e, hs, S.totalMass_star h3 one_pos one_pos one_pos, mul_one, neg_pos] at hm
  have ha := pow_pos (lengthUnit_pos (ρc := 1) h3 one_pos one_pos one_pos) 3
  have hπ := Real.pi_pos
  exact neg_of_mul_neg_right hm (by positivity)

/-- **Eddington's quartic**: the polytrope with the constant of the standard model has the mass
`M > 0` iff `(1 - β)/β⁴ = πG³a m̄⁴M²/(48 w₁²k⁴)`. -/
theorem totalMass_eddington_iff (h3 : (0 : ℝ) < 3) (hθ : 0 < S.θ 0) (hG : 0 < G) (ha : 0 < a)
    (hk : 0 < k) (hmb : 0 < mb) (hβ : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρc) (hM : 0 < M) :
    (S.star h3 (eddingtonConstant_pos ha hk hmb hβ hβ1) hG hρ).totalMass = M ↔
      eddingtonParameter G a k mb (S.w S.ξ₁) M * β ^ 4 + β = 1 := by
  set K := eddingtonConstant a k mb β with hKdef
  have hK : 0 < K := eddingtonConstant_pos ha hk hmb hβ hβ1
  have hw := S.w_surface_neg hθ
  have hπ := Real.pi_pos
  have hKG : 0 < K / (π * G) := by positivity
  set N := (S.star h3 hK hG hρ).totalMass with hN
  have hN0 : 0 ≤ N := (S.star h3 hK hG hρ).totalMass_nonneg
  have hsq : N ^ 2 = 16 * K ^ 3 * S.w S.ξ₁ ^ 2 / (π * G ^ 3) := by
    rw [hN, totalMass_star_three hK hG hρ]
    have h1 : (√(K / (π * G)) ^ 3) ^ 2 = (K / (π * G)) ^ 3 := by
      rw [← pow_mul, show 3 * 2 = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hKG.le]
    rw [show (-(4 * π * √(K / (π * G)) ^ 3 * S.w S.ξ₁)) ^ 2
        = 16 * π ^ 2 * (√(K / (π * G)) ^ 3) ^ 2 * S.w S.ξ₁ ^ 2 by ring, h1]
    have := hπ.ne'
    have := hG.ne'
    field_simp
  rw [hKdef, eddingtonConstant_pow_three ha hβ1.le] at hsq
  have hx : eddingtonParameter G a k mb (S.w S.ξ₁) M * β ^ 4 + β - 1
      = (1 - β) * (M ^ 2 - N ^ 2) / N ^ 2 := by
    have hN2 : N ^ 2 ≠ 0 := by
      rw [hsq]
      have : 0 < 1 - β := sub_pos.2 hβ1
      have : S.w S.ξ₁ ≠ 0 := hw.ne
      positivity
    rw [eq_div_iff hN2, hsq, eddingtonParameter]
    have := hw.ne
    have := hk.ne'
    have := hmb.ne'
    have := ha.ne'
    have := hβ.ne'
    have := hπ.ne'
    have := hG.ne'
    field_simp
    ring
  have hN2 : 0 < N ^ 2 := by
    rw [hsq]
    have : 0 < 1 - β := sub_pos.2 hβ1
    have : S.w S.ξ₁ ≠ 0 := hw.ne
    positivity
  rw [← sub_eq_zero (b := (1 : ℝ)), hx, div_eq_zero_iff, or_iff_left hN2.ne', mul_eq_zero,
    or_iff_right (sub_pos.2 hβ1).ne', sub_eq_zero]
  exact ⟨fun h => by rw [h], fun h => ((pow_left_inj₀ hM.le hN0 two_ne_zero).1 h).symm⟩

/-- The luminosity of a standard model of the mass `M` is `eddingtonLuminosity`. -/
theorem eddingtonLuminosity_eq (h3 : (0 : ℝ) < 3) (hθ : 0 < S.θ 0) (hG : 0 < G) (ha : 0 < a)
    (hk : 0 < k) (hmb : 0 < mb) (hβ : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρc) (hM : 0 < M)
    (h : (S.star h3 (eddingtonConstant_pos ha hk hmb hβ hβ1) hG hρ).totalMass = M) (c κ : ℝ) :
    eddingtonLuminosity G c κ a k mb (S.w S.ξ₁) M = (1 - β) * (4 * π * c * G * M / κ) := by
  have hx := eddingtonParameter_pos hG ha hk hmb (S.w_surface_neg hθ).ne hM.ne'
  rw [eddingtonLuminosity, ← eq_quarticRoot hx.le hβ.le
    ((S.totalMass_eddington_iff h3 hθ hG ha hk hmb hβ hβ1 hρ hM).1 h)]

/-- **Every mass has exactly one standard model**: there is one `β ∈ (0, 1)` for which the
polytrope of the standard model has the mass `M`, and it is the root of Eddington's quartic. -/
theorem existsUnique_eddington (h3 : (0 : ℝ) < 3) (hθ : 0 < S.θ 0) (hG : 0 < G) (ha : 0 < a)
    (hk : 0 < k) (hmb : 0 < mb) (hρ : 0 < ρc) (hM : 0 < M) :
    ∃! β : ℝ, ∃ (hβ : 0 < β) (hβ1 : β < 1),
      (S.star h3 (eddingtonConstant_pos ha hk hmb hβ hβ1) hG hρ).totalMass = M := by
  have hx := eddingtonParameter_pos hG ha hk hmb (S.w_surface_neg hθ).ne hM.ne'
  have hβ := quarticRoot_pos hx.le
  have hβ1 := quarticRoot_lt_one hx
  refine ⟨_, ⟨hβ, hβ1, (S.totalMass_eddington_iff h3 hθ hG ha hk hmb hβ hβ1 hρ hM).2
    (quarticRoot_eq hx.le)⟩, fun b ⟨hb, hb1, h⟩ => ?_⟩
  exact eq_quarticRoot hx.le hb.le
    ((S.totalMass_eddington_iff h3 hθ hG ha hk hmb hb hb1 hρ hM).1 h)

/-- **The standard model exists**: on the polytrope of index `3` with the constant
`K(β)` there are a temperature, a radiation pressure and a luminosity that satisfy all the
equations, with the luminosity `(1 - β) 4πcGM/κ` at the surface. -/
theorem exists_eddingtonModel (h3 : (0 : ℝ) < 3) (hG : 0 < G) (ha : 0 < a) (hk : 0 < k)
    (hmb : 0 < mb) (hβ : 0 < β) (hβ1 : β < 1) (hρ : 0 < ρc) (hc : 0 < c) (hκ : 0 < κ) :
    let s := S.star h3 (eddingtonConstant_pos ha hk hmb hβ hβ1) hG hρ
    ∃ T Prad L : ℝ → ℝ, s.IsRadiativeDiffusion c (fun _ => κ) L Prad ∧
      (∀ r ∈ Icc 0 s.R, Prad r = a * T r ^ 4 / 3 ∧ Prad r = (1 - β) * s.pressure r ∧
        β * s.pressure r = k / mb * s.density r * T r ∧ 0 ≤ T r) ∧
      (∀ r ∈ Icc 0 s.R, κ * L r = (1 - β) * (4 * π * c * G * s.mass r)) := by
  intro s
  have hK := eddingtonConstant_pos ha hk hmb hβ hβ1
  set K := eddingtonConstant a k mb β with hKdef
  have h1β : 0 < 1 - β := sub_pos.2 hβ1
  set A := 3 * (1 - β) * (K * ρc ^ (1 + 1 / 3 : ℝ)) / a with hA
  have hA0 : 0 ≤ A := by positivity
  set θ : ℝ → ℝ := fun r => S.θ (r / lengthUnit 3 K G ρc) with hθ
  set T : ℝ → ℝ := fun r => A ^ (((4 : ℕ) : ℝ)⁻¹) * θ r with hT
  refine ⟨T, fun r => (1 - β) * s.pressure r,
    fun r => (1 - β) * (4 * π * c * G * s.mass r) / κ, fun r hr => ?_, fun r hr => ?_,
    fun r _ => mul_div_cancel₀ _ hκ.ne'⟩
  · refine ((S.isInEquilibrium_star h3 hK hG hρ r hr).const_mul (1 - β)).congr_deriv ?_
    have := hr.1.ne'
    have := Real.pi_pos.ne'
    have := hc.ne'
    have := hκ.ne'
    change (1 - β) * -(G * s.mass r * s.density r / r ^ 2) = _
    field_simp
  · have hθ0 : 0 ≤ θ r := S.θ_nonneg _ (S.mapsTo_div (lengthUnit_pos h3 hK hG hρ) hr)
    have hP : s.pressure r = K * ρc ^ (1 + 1 / 3 : ℝ) * θ r ^ 4 := by
      have e : s.pressure r = K * ρc ^ (1 + 1 / 3 : ℝ) * θ r ^ ((3 : ℝ) + 1) := rfl
      rw [e, show (3 : ℝ) + 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hD : s.density r = ρc * θ r ^ 3 := by
      have e : s.density r = ρc * θ r ^ (3 : ℝ) := rfl
      rw [e, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hT4 : T r ^ 4 = A * θ r ^ 4 := by
      rw [hT]
      dsimp only
      rw [mul_pow, Real.rpow_inv_natCast_pow hA0 four_ne_zero]
    have hT0 : 0 ≤ T r := mul_nonneg (Real.rpow_nonneg hA0 _) hθ0
    have hrad : (1 - β) * s.pressure r = a * T r ^ 4 / 3 := by
      rw [hT4, hP, hA]
      field_simp
    refine ⟨hrad, rfl, ?_, hT0⟩
    have hK3 := eddingtonConstant_pow_three (k := k) (mb := mb) ha hβ1.le
    rw [← hKdef] at hK3
    have hρ4 : (ρc ^ (1 + 1 / 3 : ℝ)) ^ 3 = ρc ^ 4 := by
      rw [← Real.rpow_mul_natCast hρ.le, ← Real.rpow_natCast ρc 4]
      norm_num
    have hl : 0 ≤ β * s.pressure r := by
      rw [hP]
      positivity
    have hr0 : 0 ≤ k / mb * s.density r * T r := by
      rw [hD]
      positivity
    refine (pow_left_inj₀ hl hr0 four_ne_zero).1 ?_
    rw [mul_pow (k / mb * s.density r), hT4, hA, hP, hD]
    set R := ρc ^ (1 + 1 / 3 : ℝ) with hR
    have e : (k / mb) ^ 4 = K ^ 3 * (a * β ^ 4) / (3 * (1 - β)) := by
      rw [hK3, div_mul_cancel₀ _ (by positivity : a * β ^ 4 ≠ 0),
        mul_div_cancel_left₀ _ (by positivity : 3 * (1 - β) ≠ 0)]
    rw [mul_pow (k / mb), e, mul_pow ρc, ← hρ4]
    have := h1β.ne'
    have := ha.ne'
    field_simp

end LaneEmdenSolution

end PhysicsMath.Astrophysics.StellarStructure
