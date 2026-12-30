module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.CondensedMatter.ElectronPhonon.LiebYamazaki
public import PhysicsMath.Mathematics.RadialIntegralThree

/-!
# Fröhlich's coupling

For an electron in an ionic crystal (`ħ = m = ω = 1`), Fröhlich's coupling to the optical vibrations
has a density in the space of wave vectors: a sum `∑_j v_j² F(k_j)` over modes stands for
`∫ F(k) (2√2 π α)/((2π)³ k²) d³k`, where `α` is the coupling constant. That sums over the modes of a
large box approach this integral is not proved here.

With this density:

* the bound of Lee, Low and Pines, `-∑ v²/(1 + k²/2)`, has the value `-α`;
* the modes with `|k| ≤ Λ` have `∑ v² = aΛ` and those with `|k| > Λ` have `∑ v²/k² = a/Λ`, with
  `a = √2 α/π`.

For every finite family of modes with these two properties as inequalities the bound of Lieb and
Yamazaki gives `E(P) ≥ -4a` if `4a ≤ 1` and `E(P) ≥ -8a² - 1/2` in general: **the energy is bounded
below independently of the number of modes and of the cutoff**.

## Physical input
Fröhlich's Hamiltonian (`Polaron.lean`), a continuum approximation of an ionic crystal. No new
postulate.

## Main definitions
- `froehlichDensity α k`: `2√2 π α/((2π)³ |k|²)`

## Main results
- `integral_froehlich_llp`: `∫ (density) d³k/(1 + k²/2) = α`
- `setIntegral_froehlich_low`, `setIntegral_froehlich_high`: the two integrals `√2αΛ/π`,
  `√2α/(πΛ)`
- `froehlich_lower_bound_weak`, `froehlich_lower_bound`: **`E(P) ≥ -4a`, `E(P) ≥ -8a² - 1/2`**

## Not covered
The limit of a large box, the removal of the cutoff in the Hamiltonian itself, the value of the
ground state energy, and the theorem of Lieb and Thomas on strong coupling.

## References
- H. Fröhlich, *Electrons in lattice fields*, Adv. Phys. 3, 325 (1954)
- T. D. Lee, F. E. Low, D. Pines, Phys. Rev. 90, 297 (1953)
- E. H. Lieb, K. Yamazaki, Phys. Rev. 111, 728 (1958)
- E. H. Lieb, L. E. Thomas, *Exact Ground State Energy of the Strong-Coupling Polaron*,
  Commun. Math. Phys. 183, 511 (1997) (not covered)
-/

@[expose] public section

open MeasureTheory Set Real
open scoped InnerProductSpace

namespace PhysicsMath.CondensedMatter.ElectronPhonon

/-- The density `v(k)² = 2√2 π α/((2π)³ |k|²)` of Fröhlich's coupling. -/
noncomputable def froehlichDensity (α : ℝ) (k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * √2 * π * α / (2 * π) ^ 3 / ‖k‖ ^ 2

private theorem integral_radial (f : ℝ → ℝ) :
    ∫ k : EuclideanSpace ℝ (Fin 3), f ‖k‖ = 4 * π * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  have h := PhysicsMath.Mathematics.integral_comp_radius_fin_three f
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  simpa only [PhysicsMath.Mathematics.radius_eq_norm, smul_eq_mul] using h

/-- **The bound of Lee, Low and Pines for Fröhlich's coupling** has the value `α`:
`∫ v(k)²/(1 + k²/2) d³k = α`. -/
theorem integral_froehlich_llp (α : ℝ) :
    ∫ k, froehlichDensity α k / (1 + ‖k‖ ^ 2 / 2) = α := by
  have h : ∫ r in Ioi (0 : ℝ), (1 + (r / √2) ^ 2)⁻¹ = √2 * (π / 2) := by
    have h2 : (0 : ℝ) < (√2)⁻¹ := by positivity
    have h3 := integral_comp_mul_left_Ioi (fun x : ℝ => (1 + x ^ 2)⁻¹) 0 h2
    rw [mul_zero, integral_Ioi_inv_one_add_sq, arctan_zero, sub_zero, inv_inv, smul_eq_mul] at h3
    simpa only [div_eq_inv_mul] using h3
  have e := integral_radial fun r => 2 * √2 * π * α / (2 * π) ^ 3 / r ^ 2 / (1 + r ^ 2 / 2)
  unfold froehlichDensity
  rw [e]
  have h4 : ∫ r in Ioi (0 : ℝ), r ^ 2 * (2 * √2 * π * α / (2 * π) ^ 3 / r ^ 2 / (1 + r ^ 2 / 2))
      = 2 * √2 * π * α / (2 * π) ^ 3 * ∫ r in Ioi (0 : ℝ), (1 + (r / √2) ^ 2)⁻¹ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : r ≠ 0 := (mem_Ioi.1 hr).ne'
    have hs : (r / √2) ^ 2 = r ^ 2 / 2 := by
      rw [div_pow, sq_sqrt zero_le_two]
    simp only [hs]
    field_simp
  rw [h4, h]
  have h2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have hp := pi_ne_zero
  field_simp
  linear_combination (4 : ℝ) * α * h2

/-- The modes with `|k| ≤ Λ`: `∫_{|k| ≤ Λ} v(k)² d³k = √2 α Λ/π`. -/
theorem setIntegral_froehlich_low (α : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∫ k in {k : EuclideanSpace ℝ (Fin 3) | ‖k‖ ≤ L}, froehlichDensity α k = √2 * α * L / π := by
  have hm : MeasurableSet {k : EuclideanSpace ℝ (Fin 3) | ‖k‖ ≤ L} :=
    measurableSet_le measurable_norm measurable_const
  have e := integral_radial (indicator (Iic L) fun r => 2 * √2 * π * α / (2 * π) ^ 3 / r ^ 2)
  have h0 : ∀ k : EuclideanSpace ℝ (Fin 3),
      indicator {k : EuclideanSpace ℝ (Fin 3) | ‖k‖ ≤ L} (froehlichDensity α) k
        = indicator (Iic L) (fun r => 2 * √2 * π * α / (2 * π) ^ 3 / r ^ 2) ‖k‖ := fun k => by
    simp only [indicator_apply, mem_ofPred_eq, mem_Iic, froehlichDensity]
  rw [← integral_indicator hm]
  simp only [h0]
  rw [e]
  have h1 : ∫ r in Ioi (0 : ℝ),
      r ^ 2 * indicator (Iic L) (fun r => 2 * √2 * π * α / (2 * π) ^ 3 / r ^ 2) r
        = ∫ r in Ioi (0 : ℝ), indicator (Iic L) (fun _ => 2 * √2 * π * α / (2 * π) ^ 3) r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : r ≠ 0 := (mem_Ioi.1 hr).ne'
    simp only [indicator_apply]
    split_ifs
    · field_simp
    · rw [mul_zero]
  rw [h1, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, setIntegral_const,
    measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hL, smul_eq_mul]
  have hp := pi_ne_zero
  field_simp
  ring

/-- The modes with `|k| > Λ`: `∫_{|k| > Λ} v(k)²/k² d³k = √2 α/(πΛ)`. -/
theorem setIntegral_froehlich_high (α : ℝ) {L : ℝ} (hL : 0 < L) :
    ∫ k in {k : EuclideanSpace ℝ (Fin 3) | L < ‖k‖}, froehlichDensity α k / ‖k‖ ^ 2
      = √2 * α / (π * L) := by
  have hm : MeasurableSet {k : EuclideanSpace ℝ (Fin 3) | L < ‖k‖} :=
    measurableSet_lt measurable_const measurable_norm
  have e := integral_radial
    (indicator (Ioi L) fun r => 2 * √2 * π * α / (2 * π) ^ 3 / r ^ 2 / r ^ 2)
  have h0 : ∀ k : EuclideanSpace ℝ (Fin 3),
      indicator {k : EuclideanSpace ℝ (Fin 3) | L < ‖k‖}
          (fun k => froehlichDensity α k / ‖k‖ ^ 2) k
        = indicator (Ioi L) (fun r => 2 * √2 * π * α / (2 * π) ^ 3 / r ^ 2 / r ^ 2) ‖k‖ :=
    fun k => by simp only [indicator_apply, mem_ofPred_eq, mem_Ioi, froehlichDensity]
  rw [← integral_indicator hm]
  simp only [h0]
  rw [e]
  have h1 : ∫ r in Ioi (0 : ℝ),
      r ^ 2 * indicator (Ioi L) (fun r => 2 * √2 * π * α / (2 * π) ^ 3 / r ^ 2 / r ^ 2) r
        = ∫ r in Ioi (0 : ℝ), indicator (Ioi L)
          (fun r => 2 * √2 * π * α / (2 * π) ^ 3 * r ^ (-2 : ℝ)) r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : r ≠ 0 := (mem_Ioi.1 hr).ne'
    simp only [indicator_apply]
    split_ifs
    · rw [rpow_neg (mem_Ioi.1 hr).le, rpow_two]
      field_simp
    · rw [mul_zero]
  have h2 : Ioi (0 : ℝ) ∩ Ioi L = Ioi L := inter_eq_right.2 (Ioi_subset_Ioi hL.le)
  rw [h1, setIntegral_indicator measurableSet_Ioi, h2, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hL]
  have h3 : (-2 : ℝ) + 1 = -1 := by norm_num
  rw [h3, rpow_neg_one]
  have hp := pi_ne_zero
  have := hL.ne'
  field_simp
  ring

/-! ### The bound for finitely many modes -/

variable {κ D : Type*} [DecidableEq κ] [Fintype κ] [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  (M : BosonModes κ D) {k : κ → EuclideanSpace ℝ (Fin 3)} {ω v : κ → ℝ} {a : ℝ}

/-- The bound of Lieb and Yamazaki with the split at `|k| = Λ`, `Λ ≥ 8a`. -/
private theorem froehlich_bound_split (hω : ∀ j, 1 ≤ ω j)
    (hlow : ∀ L > 0, ∑ j ∈ Finset.univ.filter (fun j => ‖k j‖ ≤ L), v j ^ 2 ≤ a * L)
    (hhigh : ∀ L > 0, ∑ j ∈ Finset.univ.filter (fun j => L < ‖k j‖), v j ^ 2 / ‖k j‖ ^ 2 ≤ a / L)
    {L : ℝ} (hL : 0 < L) (haL : 8 * a ≤ L) (P : EuclideanSpace ℝ (Fin 3)) (ψ : D) :
    -(a * L + 4 * (a / L)) * ‖ψ‖ ^ 2 ≤ M.polaronEnergy k 1 ω v P ψ := by
  set S := Finset.univ.filter (fun j => ‖k j‖ ≤ L) with hS
  have hSc : Sᶜ = Finset.univ.filter (fun j => L < ‖k j‖) := by
    rw [hS, Finset.compl_filter]
    exact Finset.filter_congr fun j _ => not_le
  have hC : ∑ j ∈ Sᶜ, v j ^ 2 / ‖k j‖ ^ 2 ≤ a / L := hSc ▸ hhigh L hL
  have h8 : 8 * (a / L) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hL]
    exact haL
  have h := M.lieb_yamazaki k one_pos (ω := ω) (v := v) S
    (fun j _ => zero_lt_one.trans_le (hω j))
    (fun j hj h0 => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [h0, norm_zero]
      exact hL.le⟩))
    (fun j _ => by
      rw [mul_one]
      exact ((mul_le_mul_of_nonneg_left hC (by norm_num)).trans h8).trans (hω j)) P ψ
  refine le_trans (mul_le_mul_of_nonneg_right (neg_le_neg ?_) (sq_nonneg _)) h
  refine add_le_add ?_ (by linarith)
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hlow L hL)
  exact div_le_self (sq_nonneg _) (hω j)

/-- **The energy is bounded below, for weak coupling `4a ≤ 1`**: `E(P) ≥ -4a`. The hypotheses
hold for Fröhlich's density with `a = √2 α/π` (`setIntegral_froehlich_low`,
`setIntegral_froehlich_high`). -/
theorem froehlich_lower_bound_weak (hω : ∀ j, 1 ≤ ω j)
    (hlow : ∀ L > 0, ∑ j ∈ Finset.univ.filter (fun j => ‖k j‖ ≤ L), v j ^ 2 ≤ a * L)
    (hhigh : ∀ L > 0, ∑ j ∈ Finset.univ.filter (fun j => L < ‖k j‖), v j ^ 2 / ‖k j‖ ^ 2 ≤ a / L)
    (ha : 4 * a ≤ 1) (P : EuclideanSpace ℝ (Fin 3)) (ψ : D) :
    -(4 * a) * ‖ψ‖ ^ 2 ≤ M.polaronEnergy k 1 ω v P ψ := by
  have h := froehlich_bound_split M hω hlow hhigh two_pos (by linarith) P ψ
  have e : a * 2 + 4 * (a / 2) = 4 * a := by ring
  rwa [e] at h

/-- **The energy is bounded below for every coupling**: `E(P) ≥ -8a² - 1/2`, independently of the
number of modes. -/
theorem froehlich_lower_bound (hω : ∀ j, 1 ≤ ω j)
    (hlow : ∀ L > 0, ∑ j ∈ Finset.univ.filter (fun j => ‖k j‖ ≤ L), v j ^ 2 ≤ a * L)
    (hhigh : ∀ L > 0, ∑ j ∈ Finset.univ.filter (fun j => L < ‖k j‖), v j ^ 2 / ‖k j‖ ^ 2 ≤ a / L)
    (P : EuclideanSpace ℝ (Fin 3)) (ψ : D) :
    -(8 * a ^ 2 + 1 / 2) * ‖ψ‖ ^ 2 ≤ M.polaronEnergy k 1 ω v P ψ := by
  have ha : 0 ≤ a := by
    have h := hlow 1 one_pos
    rw [mul_one] at h
    exact (Finset.sum_nonneg fun j _ => sq_nonneg (v j)).trans h
  rcases le_or_gt (4 * a) 1 with h | h
  · refine le_trans (mul_le_mul_of_nonneg_right (neg_le_neg ?_) (sq_nonneg _))
      (froehlich_lower_bound_weak M hω hlow hhigh h P ψ)
    nlinarith [sq_nonneg (a - 1 / 4)]
  · have h8 : (0 : ℝ) < 8 * a := by linarith
    have hb := froehlich_bound_split M hω hlow hhigh h8 le_rfl P ψ
    have e : a * (8 * a) + 4 * (a / (8 * a)) = 8 * a ^ 2 + 1 / 2 := by
      have : a ≠ 0 := by linarith
      field_simp
      ring
    rwa [e] at hb

end PhysicsMath.CondensedMatter.ElectronPhonon
