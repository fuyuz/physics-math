module

public import PhysicsMath.Astrophysics.StellarStructure.Basic
public import PhysicsMath.Astrophysics.StellarStructure.ElectronPressure

/-!
# The maximum mass of white dwarfs

A star in equilibrium whose density does not increase outwards and whose pressure is nowhere above
`K ρ^{4/3}` has

`M² ≤ (2520/π) (K/G)³`,

whatever its radius and central density. Cold electrons have such a bound on their pressure
(`ElectronPressure.lean`), so there is no white dwarf of cold electrons above an explicit mass of
the order `(ħc/G)^{3/2}/(μ_e m_H)²`.

**The constant is not sharp.** The sharp one is that of the polytrope of index `3`,
`M = 4.555 (K/G)^{3/2}` (Chandrasekhar), while the bound here is `M ≤ 28.33 (K/G)^{3/2}`, larger
by a factor of about `6.2`. The sharp constant needs the solution of the equation of Lane and
Emden and a comparison argument.

## Proof
With `u = P^{1/4}` and `c = G/(4K^{3/4})`, equilibrium and `ρ ≥ (P/K)^{3/4}` give
`u' ≤ -c m/r²`. As `m(r) ≥ M r³/R³`, this gives `u(r) ≥ c M (R² - r²)/(2R³)`. Then
`M = ∫ ρ dV ≥ ∫ (u³/K^{3/4}) dV` bounds `M` by its own third power. The argument is applied up to
the first radius where `P` vanishes, outside which there is no matter.

## Physical assumptions
- Hydrostatic equilibrium, `Star.IsInEquilibrium` (see `Hydrostatics.lean`), with `G > 0`.

## Inputs
An upper bound `P ≤ K ρ^{4/3}` of the equation of state, or that of cold electrons with the mass
density `ρ = μ_e m_H n`, and a density that does not increase outwards.

## Main results
- `Star.totalMass_sq_le`: `M² ≤ (2520/π) (K/G)³`
- `Star.totalMass_sq_le_of_electrons`: `M² ≤ (945π/8) (ħc/G)³ / (μ_e m_H)⁴`

## Not covered
- The sharp constant, and that the mass of a white dwarf tends to it as `ρ_c → ∞`.
- The existence of stars with the equation of state of cold electrons.
- Rotation, finite temperature, general relativity and the reactions of nuclei, which change the
  limit.

## References
- S. Chandrasekhar, *The maximum mass of ideal white dwarfs*, Astrophys. J. **74**, 81 (1931)
- E. H. Lieb, H.-T. Yau, *The Chandrasekhar theory of stellar collapse as the limit of quantum
  mechanics*, Commun. Math. Phys. **112**, 147 (1987)
-/

@[expose] public section

open Set MeasureTheory
open scoped Real

namespace PhysicsMath.Astrophysics.StellarStructure

namespace Star

variable (s : Star) {G K r : ℝ}

/-- If `P ≤ K ρ^{4/3}`, then `ρ ≥ P^{3/4}/K^{3/4}`. -/
private theorem rpow_pressure_le (hK : 0 < K) (hr : r ∈ Icc 0 s.R) (hP : 0 ≤ s.pressure r)
    (h : s.pressure r ≤ K * s.density r ^ (4 / 3 : ℝ)) :
    (s.pressure r ^ (1 / 4 : ℝ)) ^ 3 ≤ K ^ (3 / 4 : ℝ) * s.density r := by
  have hρ := s.density_nonneg r hr
  have h1 := Real.rpow_le_rpow hP h (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg hρ _), ← Real.rpow_mul hρ] at h1
  rw [← Real.rpow_mul_natCast hP]
  norm_num at h1 ⊢
  exact h1

private theorem integral_sq_mul_cube (R : ℝ) :
    ∫ t in (0 : ℝ)..R, t ^ 2 * (R ^ 2 - t ^ 2) ^ 3 = 16 * R ^ 9 / 315 := by
  have e : (fun t : ℝ => t ^ 2 * (R ^ 2 - t ^ 2) ^ 3)
      = fun t => R ^ 6 * t ^ 2 - 3 * R ^ 4 * t ^ 4 + 3 * R ^ 2 * t ^ 6 - t ^ 8 := by
    funext t
    ring
  rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_sub]
  · simp only [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- `u = P^{1/4}` lies above `A (R² - r²)` with `A = G M/(8 K^{3/4} R³)`. -/
private theorem le_rpow_pressure (h : s.IsInEquilibrium G) (hG : 0 < G) (hK : 0 < K)
    (ha : AntitoneOn s.density (Icc 0 s.R))
    (heos : ∀ r ∈ Icc 0 s.R, s.pressure r ≤ K * s.density r ^ (4 / 3 : ℝ))
    (hpos : ∀ r ∈ Ico 0 s.R, 0 < s.pressure r) :
    ∀ t ∈ Icc 0 s.R, G * s.totalMass / (8 * K ^ (3 / 4 : ℝ) * s.R ^ 3) * (s.R ^ 2 - t ^ 2)
      ≤ s.pressure t ^ (1 / 4 : ℝ) := by
  have hR := s.R_pos
  set M := s.totalMass with hM
  set κ := K ^ (3 / 4 : ℝ) with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos hK _
  set A := G * M / (8 * κ * s.R ^ 3) with hA
  have hM0 : 0 ≤ M := s.totalMass_nonneg
  -- `u = P^{1/4}` lies above `A (R² - r²)`
  set v : ℝ → ℝ := fun r => s.pressure r ^ (1 / 4 : ℝ) - A * (s.R ^ 2 - r ^ 2) with hv
  have hanti : AntitoneOn v (Icc 0 s.R) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      ((s.continuousOn_pressure.rpow_const fun _ _ => Or.inr (by norm_num)).sub
        (by fun_prop : Continuous fun r : ℝ => A * (s.R ^ 2 - r ^ 2)).continuousOn)
      (f' := fun r => -(G * s.mass r * s.density r / r ^ 2) * (1 / 4)
        * s.pressure r ^ (1 / 4 - 1 : ℝ) - A * -(2 * r)) (fun r hr => ?_) fun r hr => ?_
    · rw [interior_Icc] at hr ⊢
      have hP := hpos r (Ioo_subset_Ico_self hr)
      refine (((h r hr).rpow_const (p := 1 / 4) (Or.inl hP.ne')).sub ?_).hasDerivWithinAt
      refine (((hasDerivAt_pow 2 r).const_sub (s.R ^ 2)).const_mul A).congr_deriv ?_
      push_cast
      ring
    · rw [interior_Icc] at hr
      have hr0 := hr.1
      have hrI := Ioo_subset_Icc_self hr
      have hP := hpos r (Ioo_subset_Ico_self hr)
      set u := s.pressure r ^ (1 / 4 : ℝ) with hu
      have hu0 : 0 < u := Real.rpow_pos_of_pos hP _
      have hneg : s.pressure r ^ (1 / 4 - 1 : ℝ) = (u ^ 3)⁻¹ := by
        rw [hu, ← Real.rpow_mul_natCast hP.le, ← Real.rpow_neg hP.le]
        norm_num
      have hρ : u ^ 3 ≤ κ * s.density r := s.rpow_pressure_le hK hrI hP.le (heos r hrI)
      have hm : M * r ^ 3 / s.R ^ 3 ≤ s.mass r := s.mass_ge_of_antitoneOn ha hrI
      have hmρ : M * r ^ 3 / s.R ^ 3 * u ^ 3 ≤ s.mass r * (κ * s.density r) :=
        mul_le_mul hm hρ (by positivity) (s.mass_nonneg hrI)
      have key : A * (2 * r)
          ≤ G * s.mass r * s.density r / r ^ 2 * (1 / 4) * (u ^ 3)⁻¹ := by
        have e1 : A * (2 * r)
            = G / (4 * κ * r ^ 2 * u ^ 3) * (M * r ^ 3 / s.R ^ 3 * u ^ 3) := by
          rw [hA]
          field_simp
          ring
        have e2 : G * s.mass r * s.density r / r ^ 2 * (1 / 4) * (u ^ 3)⁻¹
            = G / (4 * κ * r ^ 2 * u ^ 3) * (s.mass r * (κ * s.density r)) := by
          field_simp
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_left hmρ (by positivity)
      rw [hneg]
      linear_combination key
  intro t ht
  have h1 := hanti ht (right_mem_Icc.2 hR.le) ht.2
  simp only [hv, s.pressure_surface, sub_self, mul_zero,
    Real.zero_rpow (show (1 / 4 : ℝ) ≠ 0 by norm_num)] at h1
  linarith

/-- The bound for a star whose pressure is positive inside. -/
private theorem totalMass_sq_le_of_pressure_pos (h : s.IsInEquilibrium G) (hG : 0 < G)
    (hK : 0 < K) (ha : AntitoneOn s.density (Icc 0 s.R))
    (heos : ∀ r ∈ Icc 0 s.R, s.pressure r ≤ K * s.density r ^ (4 / 3 : ℝ))
    (hpos : ∀ r ∈ Ico 0 s.R, 0 < s.pressure r) :
    s.totalMass ^ 2 ≤ 2520 / π * (K / G) ^ 3 := by
  have hR := s.R_pos
  have hπ := Real.pi_pos
  set M := s.totalMass with hM
  set κ := K ^ (3 / 4 : ℝ) with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos hK _
  have hκ4 : κ ^ 4 = K ^ 3 := by
    rw [hκ, ← Real.rpow_mul_natCast hK.le, ← Real.rpow_natCast K 3]
    norm_num
  set A := G * M / (8 * κ * s.R ^ 3) with hA
  have hM0 : 0 ≤ M := s.totalMass_nonneg
  have hA0 : 0 ≤ A := by positivity
  have hu := s.le_rpow_pressure h hG hK ha heos hpos
  rw [← hM, ← hκ, ← hA] at hu
  -- the mass of this density
  have hmass : 4 * π * A ^ 3 / κ * (16 * s.R ^ 9 / 315) ≤ M := by
    have h1 : ∫ t in (0 : ℝ)..s.R, 4 * π * A ^ 3 / κ * (t ^ 2 * (s.R ^ 2 - t ^ 2) ^ 3)
        ≤ ∫ t in (0 : ℝ)..s.R, 4 * π * t ^ 2 * s.density t := by
      refine intervalIntegral.integral_mono_on hR.le
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_ fun t ht => ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hR.le]
        exact (by fun_prop : Continuous fun t : ℝ => 4 * π * t ^ 2).continuousOn.mul
          s.continuousOn_density
      have hP := s.pressure_nonneg h hG.le ht
      have hbase : 0 ≤ A * (s.R ^ 2 - t ^ 2) :=
        mul_nonneg hA0 (sub_nonneg.2 (pow_le_pow_left₀ ht.1 ht.2 2))
      have h3 : (A * (s.R ^ 2 - t ^ 2)) ^ 3 ≤ κ * s.density t :=
        (pow_le_pow_left₀ hbase (hu t ht) 3).trans (s.rpow_pressure_le hK ht hP (heos t ht))
      have e : 4 * π * A ^ 3 / κ * (t ^ 2 * (s.R ^ 2 - t ^ 2) ^ 3)
          = 4 * π * t ^ 2 * ((A * (s.R ^ 2 - t ^ 2)) ^ 3 / κ) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀' hκ0).2 h3) (by positivity)
    rwa [intervalIntegral.integral_const_mul, integral_sq_mul_cube] at h1
  have hval : 4 * π * A ^ 3 / κ * (16 * s.R ^ 9 / 315)
      = π * G ^ 3 * M ^ 3 / (2520 * K ^ 3) := by
    rw [← hκ4, hA]
    field_simp
    ring
  rw [hval, div_le_iff₀ (by positivity)] at hmass
  rcases hM0.eq_or_lt with h0 | h0
  · rw [← h0, zero_pow two_ne_zero]
    positivity
  have e : 2520 / π * (K / G) ^ 3 = 2520 * K ^ 3 / (π * G ^ 3) := by
    rw [div_pow]
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ h0
  linear_combination hmass

/-- Where the pressure has dropped to zero there is no more matter. -/
private theorem totalMass_eq_of_pressure_eq_zero (h : s.IsInEquilibrium G) (hG : 0 < G)
    (ha : AntitoneOn s.density (Icc 0 s.R)) (hr : r ∈ Icc 0 s.R) (h0 : s.pressure r = 0) :
    s.totalMass = s.mass r := by
  have hzero : ∀ t ∈ Ioo r s.R, s.density t = 0 := by
    intro t ht
    have htI : t ∈ Ioo 0 s.R := ⟨hr.1.trans_lt ht.1, ht.2⟩
    have hP : s.pressure =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      have huI : u ∈ Icc 0 s.R := ⟨hr.1.trans hu.1.le, hu.2.le⟩
      exact le_antisymm (h0 ▸ s.antitoneOn_pressure h hG.le hr huI hu.1.le)
        (s.pressure_nonneg h hG.le huI)
    have hd := (h t htI).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hP)
    by_contra hne
    have hρ : 0 < s.density t :=
      (s.density_nonneg t (Ioo_subset_Icc_self htI)).lt_of_ne' hne
    have ht0 := htI.1
    have hm : 0 < s.mass t := lt_of_lt_of_le (by positivity)
      (s.le_mass_of_antitoneOn ha (Ioo_subset_Icc_self htI))
    exact (neg_neg_of_pos (by positivity : 0 < G * s.mass t * s.density t / t ^ 2)).ne hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2 (f := s.mass)
    (f' := fun _ => (0 : ℝ)) (s.continuousOn_mass.mono (Icc_subset_Icc hr.1 le_rfl))
    (fun t ht => (s.hasDerivAt_mass ⟨hr.1.trans_lt ht.1, ht.2⟩).congr_deriv
      (by rw [hzero t ht, mul_zero]))
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  exact sub_eq_zero.1 hftc.symm

/-- **The maximum mass** (elementary form of the Chandrasekhar limit): a star in equilibrium, with
a density that does not increase outwards and `P ≤ K ρ^{4/3}`, has `M² ≤ (2520/π) (K/G)³`,
whatever its radius and central density. The constant is not sharp, by a factor of about `6` in
`M`. -/
theorem totalMass_sq_le (h : s.IsInEquilibrium G) (hG : 0 < G) (hK : 0 < K)
    (ha : AntitoneOn s.density (Icc 0 s.R))
    (heos : ∀ r ∈ Icc 0 s.R, s.pressure r ≤ K * s.density r ^ (4 / 3 : ℝ)) :
    s.totalMass ^ 2 ≤ 2520 / π * (K / G) ^ 3 := by
  -- the first radius where the pressure vanishes
  set Z : Set ℝ := Icc 0 s.R ∩ s.pressure ⁻¹' {0} with hZ
  have hZne : Z.Nonempty := ⟨s.R, right_mem_Icc.2 s.R_pos.le, s.pressure_surface⟩
  have hZb : BddBelow Z := ⟨0, fun t ht => ht.1.1⟩
  have hmem : sInf Z ∈ Z := (s.continuousOn_pressure.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton).csInf_mem hZne hZb
  set a := sInf Z with haa
  have hM := s.totalMass_eq_of_pressure_eq_zero h hG ha hmem.1 hmem.2
  rcases hmem.1.1.eq_or_lt with h0 | h0
  · rw [hM, ← h0, s.mass_zero, zero_pow two_ne_zero]
    positivity
  have hsub : Icc 0 a ⊆ Icc 0 s.R := Icc_subset_Icc le_rfl hmem.1.2
  -- the star inside this radius
  let t : Star :=
    { R := a
      R_pos := h0
      density := s.density
      pressure := s.pressure
      continuousOn_density := s.continuousOn_density.mono hsub
      density_nonneg := fun r hr => s.density_nonneg r (hsub hr)
      continuousOn_pressure := s.continuousOn_pressure.mono hsub
      pressure_surface := hmem.2 }
  rw [hM]
  refine t.totalMass_sq_le_of_pressure_pos (fun r hr => ?_) hG hK (ha.mono hsub)
    (fun r hr => heos r (hsub hr)) fun r hr => ?_
  · exact h r ⟨hr.1, hr.2.trans_le hmem.1.2⟩
  have hrI : r ∈ Icc 0 s.R := hsub (Ico_subset_Icc_self hr)
  refine (s.pressure_nonneg h hG.le hrI).lt_of_ne' fun hr0 => ?_
  exact (csInf_le hZb ⟨hrI, hr0⟩).not_gt hr.2

/-- **No white dwarf of cold electrons is heavier than this**: a star in equilibrium with the
pressure of cold electrons and the mass density `ρ = μ_e m_H n`, not increasing outwards, has
`M² ≤ (945π/8) (ħc/G)³ / (μ_e m_H)⁴`, that is `M ≤ 19.3 (ħc/G)^{3/2} / (μ_e m_H)²`. The sharp
constant is `3.10`. -/
theorem totalMass_sq_le_of_electrons {ħ c me μ mH : ℝ} (h : s.IsInEquilibrium G) (hG : 0 < G)
    (hħ : 0 < ħ) (hc : 0 < c) (hμ : 0 < μ) (hmH : 0 < mH)
    (ha : AntitoneOn s.density (Icc 0 s.R))
    (heos : ∀ r ∈ Icc 0 s.R,
      s.pressure r = electronPressure ħ c me (s.density r / (μ * mH))) :
    s.totalMass ^ 2 ≤ 945 * π / 8 * (ħ * c / G) ^ 3 / (μ * mH) ^ 4 := by
  have hμm : 0 < μ * mH := mul_pos hμ hmH
  set K := ħ * c / 4 * (3 * π ^ 2) ^ (1 / 3 : ℝ) / (μ * mH) ^ (4 / 3 : ℝ) with hK
  have hK0 : 0 < K := by
    have := Real.pi_pos
    positivity
  have h3 : K ^ 3 = (ħ * c) ^ 3 * (3 * π ^ 2) / (64 * (μ * mH) ^ 4) := by
    have e1 : ((3 * π ^ 2) ^ (1 / 3 : ℝ)) ^ 3 = 3 * π ^ 2 := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    have e2 : ((μ * mH) ^ (4 / 3 : ℝ)) ^ 3 = (μ * mH) ^ 4 := by
      rw [← Real.rpow_mul_natCast hμm.le, ← Real.rpow_natCast (μ * mH) 4]
      norm_num
    rw [hK, div_pow, mul_pow, e1, e2]
    ring
  refine (s.totalMass_sq_le h hG hK0 ha fun r hr => ?_).trans_eq ?_
  · have hρ := s.density_nonneg r hr
    rw [heos r hr]
    refine (electronPressure_le_ultrarelativistic hħ.le hc.le
      (div_nonneg hρ hμm.le)).trans_eq ?_
    rw [Real.div_rpow hρ hμm.le, hK]
    ring
  · have := Real.pi_pos.ne'
    have := hG.ne'
    have := hμm.ne'
    rw [div_pow, h3, div_pow]
    field_simp
    ring

end Star

end PhysicsMath.Astrophysics.StellarStructure
