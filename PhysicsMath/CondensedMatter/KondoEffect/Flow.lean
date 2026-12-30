module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Exp
public import PhysicsMath.StatisticalMechanics.RenormalizationGroup.KosterlitzThouless

/-!
# The flow of the coupling and the Kondo temperature

Kondo's second-order amplitude (`KondoEffect/Logarithm.lean`) has the form of a change of the
coupling: reducing the half width of the band from `D` to `D e^{-l}` changes `g = ρ J` according
to `dg/dl = g²` (Anderson). With different couplings `g_z` of the components along the axis and
`g_⊥` of the transverse ones the equations are `dg_z/dl = g_⊥²` and `dg_⊥/dl = g_z g_⊥`: those of
Kosterlitz and Thouless (`RenormalizationGroup/KosterlitzThouless.lean`).

* `g(l) = g₀ / (1 - g₀ l)`. For `g₀ > 0` it diverges at `l = 1/g₀`, that is, at the half width
  `T_K = D e^{-1/g₀}`, the same from every point of the flow, and smaller than every power of `g₀`
  for weak coupling. For `g₀ < 0` it tends to `0`: the impurity becomes free.
* With anisotropy, `g_z² - g_⊥²` is conserved (`sq_sub_sq_eq`); for `g_z ≤ -|g_⊥|` the flow ends
  with `g_⊥ = 0` (`tendsto_of_le`), and otherwise, unless `g_⊥ = 0`, it leaves weak coupling.

## Physical assumptions
The flow equation is an input: the lowest order in the coupling. It is not derived here from the
Hamiltonian, and near `T_K`, where `g` is of order one, it loses its meaning. That the ground
state is a singlet there as for every `J > 0` is `kondo_singlet` (for a finite chain).

## Main definitions
- `IsKondoFlow g s`, `kondoCoupling g₀`, `kondoTemperature D g`

## Main results
- `isKondoFlow_kondoCoupling`, `IsKondoFlow.eq_kondoCoupling`
- `IsKondoFlow.not_global`, `IsKondoFlow.tendsto_zero`, `tendsto_kondoCoupling_atTop`
- `kondoTemperature_flow`, `tendsto_kondoTemperature_div_pow`
- `exists_anisotropic_flow_iff`

## Not covered
Higher orders of the flow, Wilson's numerical renormalization group and the Bethe ansatz.

## References
- P. W. Anderson, *A poor man's derivation of scaling laws for the Kondo problem*, J. Phys. C:
  Solid State Phys. 3, 2436 (1970)
- K. G. Wilson, *The renormalization group: Critical phenomena and the Kondo problem*, Rev. Mod.
  Phys. 47, 773 (1975)
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.CondensedMatter.KondoEffect

open PhysicsMath.StatisticalMechanics.RenormalizationGroup

variable {g : ℝ → ℝ} {s : Set ℝ} {g₀ l L : ℝ}

/-- `dg/dl = g²` on the set `s` of scales. -/
def IsKondoFlow (g : ℝ → ℝ) (s : Set ℝ) : Prop := ∀ l ∈ s, HasDerivWithinAt g (g l ^ 2) s l

/-- The isotropic flow is that of Kosterlitz and Thouless with `g_z = g_⊥`. -/
theorem isKondoFlow_iff : IsKondoFlow g s ↔ IsKosterlitzThoulessFlow g g s :=
  ⟨fun h => ⟨h, fun l hl => (h l hl).congr_deriv (sq _)⟩, fun h => h.stiffness⟩

/-- The solution with `g(0) = g₀`. -/
noncomputable def kondoCoupling (g₀ l : ℝ) : ℝ := g₀ / (1 - g₀ * l)

@[simp] theorem kondoCoupling_zero (g₀ : ℝ) : kondoCoupling g₀ 0 = g₀ := by
  rw [kondoCoupling, mul_zero, sub_zero, div_one]

/-- `g₀ / (1 - g₀ l)` solves the flow where `g₀ l < 1`. -/
theorem isKondoFlow_kondoCoupling (g₀ : ℝ) :
    IsKondoFlow (kondoCoupling g₀) {l | g₀ * l < 1} := by
  intro l hl
  have h0 : 1 - g₀ * l ≠ 0 := (sub_pos.2 hl).ne'
  have h := (hasDerivAt_const l g₀).div (((hasDerivAt_id l).const_mul g₀).const_sub 1) h0
  refine (h.congr_deriv ?_).hasDerivWithinAt
  rw [kondoCoupling, div_pow]
  simp only [id]
  ring

/-- **The solution is unique** as long as `g₀ L < 1`. -/
theorem IsKondoFlow.eq_kondoCoupling (h : IsKondoFlow g (Icc 0 L)) (h0 : g 0 = g₀)
    (hL : g₀ * L < 1) (hl : l ∈ Icc 0 L) : g l = kondoCoupling g₀ l := by
  have hcont : ContinuousOn g (Icc 0 L) := fun x hx => (h x hx).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set w : ℝ → ℝ := fun x => g x * (1 - g₀ * x) - g₀ with hw
  have hd : ∀ x ∈ Icc 0 L, HasDerivWithinAt w (g x * w x) (Icc 0 L) x := fun x hx => by
    have h1 := ((h x hx).mul (((hasDerivWithinAt_id x _).const_mul g₀).const_sub 1)).sub_const g₀
    refine h1.congr_deriv ?_
    simp only [hw, id]
    ring
  have hw0 : ∀ x ∈ Icc 0 L, w x = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := fun x => g x * w x)
      (K := M) (fun x hx => (hd x hx).continuousWithinAt) (fun x hx => ?_) ?_ fun x hx => ?_
    · exact (hd x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
    · simp only [hw, h0, mul_zero, sub_zero, mul_one, sub_self]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM x (Ico_subset_Icc_self hx)) (norm_nonneg _)
  have hpos : 0 < 1 - g₀ * l := by
    rcases le_total 0 g₀ with hg | hg
    · have := mul_le_mul_of_nonneg_left hl.2 hg
      linarith
    · have := mul_nonpos_of_nonpos_of_nonneg hg hl.1
      linarith
  rw [kondoCoupling, eq_div_iff hpos.ne']
  exact sub_eq_zero.1 (hw0 l hl)

/-- **For `g₀ > 0` there is no solution for all scales.** -/
theorem IsKondoFlow.not_global (h0 : 0 < g 0) : ¬IsKondoFlow g (Ici 0) := fun h =>
  IsKosterlitzThoulessFlow.not_global (by
    rw [abs_of_pos h0]
    linarith) h0.ne' (isKondoFlow_iff.1 h)

/-- **For `g₀ < 0` the coupling flows to zero.** -/
theorem IsKondoFlow.tendsto_zero (h : IsKondoFlow g (Ici 0)) (h0 : g 0 < 0) :
    Tendsto g atTop (𝓝 0) :=
  ((isKondoFlow_iff.1 h).tendsto_of_le (by rw [abs_of_neg h0, neg_neg])).2

/-- For `g₀ > 0` the coupling diverges as `l → 1/g₀`. -/
theorem tendsto_kondoCoupling_atTop (h0 : 0 < g₀) :
    Tendsto (kondoCoupling g₀) (𝓝[<] (1 / g₀)) atTop := by
  have h1 : Tendsto (fun l => 1 - g₀ * l) (𝓝[<] (1 / g₀)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun l => 1 - g₀ * l := by fun_prop
      have h := (hc.tendsto (1 / g₀)).mono_left (nhdsWithin_le_nhds (s := Iio (1 / g₀)))
      rwa [mul_one_div_cancel h0.ne', sub_self] at h
    · filter_upwards [self_mem_nhdsWithin] with l (hl : l < 1 / g₀)
      rw [lt_div_iff₀' h0] at hl
      exact sub_pos.2 hl
  exact ((tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop h0).congr fun l =>
    (div_eq_mul_inv _ _).symm

/-- The Kondo temperature `D e^{-1/g}` of a band of half width `D` with the coupling `g`
(`k_B = 1`). -/
noncomputable def kondoTemperature (D g : ℝ) : ℝ := D * exp (-(1 / g))

/-- **The Kondo temperature does not change along the flow.** (At `g₀ l = 1`, where the coupling
diverges, the statement has no meaning; there it only reflects `1 / 0 = 0`.) -/
theorem kondoTemperature_flow (D l : ℝ) (h0 : g₀ ≠ 0) :
    kondoTemperature (D * exp (-l)) (kondoCoupling g₀ l) = kondoTemperature D g₀ := by
  rw [kondoTemperature, kondoTemperature, kondoCoupling, one_div_div, mul_assoc, ← exp_add]
  congr 2
  field_simp
  ring

/-- **The Kondo temperature is smaller than every power of the coupling**: no expansion in the
coupling gives it. -/
theorem tendsto_kondoTemperature_div_pow (D : ℝ) (n : ℕ) :
    Tendsto (fun g => kondoTemperature D g / g ^ n) (𝓝[>] 0) (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))).const_mul D
  rw [mul_zero] at h
  refine h.congr fun g => ?_
  rw [kondoTemperature, Function.comp_apply, one_div, inv_pow, div_eq_mul_inv]
  ring

/-- **The anisotropic flow exists for all scales** exactly if `g_⊥ = 0`, or `g_z ≤ -|g_⊥|`. -/
theorem exists_anisotropic_flow_iff (z p : ℝ) :
    (∃ x y, IsKosterlitzThoulessFlow x y (Ici 0) ∧ x 0 = z ∧ y 0 = p) ↔ p = 0 ∨ z ≤ -|p| := by
  constructor
  · rintro ⟨x, y, h, rfl, rfl⟩
    by_contra hc
    rw [not_or, not_le] at hc
    exact IsKosterlitzThoulessFlow.not_global hc.2 hc.1 h
  · rintro (rfl | h)
    · refine ⟨fun _ => z, fun _ => 0, ⟨fun l _ => ?_, fun l _ => ?_⟩, rfl, rfl⟩
      · exact (hasDerivWithinAt_const l _ z).congr_deriv (by ring)
      · exact (hasDerivWithinAt_const l _ (0 : ℝ)).congr_deriv (by ring)
    · exact exists_isKosterlitzThoulessFlow h

end PhysicsMath.CondensedMatter.KondoEffect
