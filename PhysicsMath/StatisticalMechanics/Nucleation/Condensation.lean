module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.IntermediateValue
public import PhysicsMath.StatisticalMechanics.Nucleation.ClusterStationary

/-!
# Condensation in the equations of Becker and Döring

The equilibria `c_l = Q_l z^l`, `z ≥ 0`, of clusters of all sizes, and the mass
`∑ l Q_l z^l` that they can hold.

## Physical assumptions
The equilibria are those of the cluster equations of `ClusterStationary` (no flux between any two
sizes, `clusterFlux_equilibrium`), with positive weights `Q_l`. Everything here is exact. That the
mass above the largest equilibrium mass moves to larger and larger clusters is a statement on the
behaviour of solutions for large times, which is not proved here.

## Main definitions
- `IsEquilibriumMass`, `saturationMass`, `surfaceWeight`

## Main results
- `exists_equilibriumMass_iff`: **an equilibrium with the mass `ρ` exists exactly if
  `ρ ≤ ρ_s`**, where `ρ_s` is the mass at the radius of convergence, finite or not
- `equilibriumMass_unique`: it is unique
- `saturationMass_surfaceWeight_lt_top`: with a surface energy `s l^{2/3}`, `ρ_s` is finite

## Not covered
The approach of solutions to equilibrium (Ball, Carr, Penrose).

## References
- J. M. Ball, J. Carr, O. Penrose, *The Becker–Döring cluster equations: basic properties and
  asymptotic behaviour of solutions*, Commun. Math. Phys. 104, 657 (1986)
-/

@[expose] public section

open Filter Finset Set Real
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.Nucleation

/-- The equilibrium `c_l = Q_l z^l` holds the mass `ρ` (the size `0` does not contribute). -/
def IsEquilibriumMass (Q : ℕ → ℝ) (z ρ : ℝ) : Prop := HasSum (fun l : ℕ => l * (Q l * z ^ l)) ρ

/-- The mass `ρ_s = ∑ l Q_l z_s^l ≤ ∞` of the equilibrium at `z_s`. -/
noncomputable def saturationMass (Q : ℕ → ℝ) (zs : ℝ) : ℝ≥0∞ :=
  ∑' l : ℕ, ENNReal.ofReal (l * (Q l * zs ^ l))

variable {Q : ℕ → ℝ} {zs : ℝ}

section

variable (hQ : ∀ l, 1 ≤ l → 0 < Q l)

include hQ

theorem equilibriumTerm_nonneg {z : ℝ} (hz : 0 ≤ z) (l : ℕ) : 0 ≤ (l : ℝ) * (Q l * z ^ l) := by
  rcases Nat.eq_zero_or_pos l with h | h
  · simp [h]
  · exact mul_nonneg (Nat.cast_nonneg l) (mul_nonneg (hQ l h).le (pow_nonneg hz l))

theorem equilibriumTerm_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (l : ℕ) :
    (l : ℝ) * (Q l * x ^ l) ≤ l * (Q l * y ^ l) := by
  rcases Nat.eq_zero_or_pos l with h | h
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy l)
      (hQ l h).le) (Nat.cast_nonneg l)

/-- **The equilibrium of a given mass is unique**. -/
theorem equilibriumMass_unique {x y ρ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : IsEquilibriumMass Q x ρ) (h2 : IsEquilibriumMass Q y ρ) : x = y := by
  have key : ∀ u v : ℝ, 0 ≤ u → u < v → IsEquilibriumMass Q u ρ → IsEquilibriumMass Q v ρ →
      False := by
    intro u v hu huv hsu hsv
    refine lt_irrefl ρ (hasSum_lt (i := 1) (equilibriumTerm_mono hQ hu huv.le) ?_ hsu hsv)
    simpa using mul_lt_mul_of_pos_left huv (hQ 1 le_rfl)
  rcases lt_trichotomy x y with h | h | h
  · exact (key x y hx h h1 h2).elim
  · exact h
  · exact (key y x hy h h2 h1).elim

/-- **Condensation**: if `z_s` is the radius of convergence of `∑ l Q_l z^l`, an equilibrium with
the mass `ρ ≥ 0` exists exactly if `ρ` does not exceed the mass `ρ_s` at `z_s`. -/
theorem exists_equilibriumMass_iff (hzs : 0 < zs)
    (hin : ∀ z ∈ Ico 0 zs, Summable fun l : ℕ => (l : ℝ) * (Q l * z ^ l))
    (hout : ∀ z, zs < z → ¬Summable fun l : ℕ => (l : ℝ) * (Q l * z ^ l))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∃ z, 0 ≤ z ∧ IsEquilibriumMass Q z ρ) ↔ ENNReal.ofReal ρ ≤ saturationMass Q zs := by
  constructor
  · rintro ⟨z, hz, h⟩
    have hzle : z ≤ zs := le_of_not_gt fun hlt => hout z hlt h.summable
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (equilibriumTerm_nonneg hQ hz) h.summable]
    exact tsum_le_tsum fun l => ENNReal.ofReal_le_ofReal
      (equilibriumTerm_mono hQ hz hzle l)
  intro hle
  set f : ℝ → ℝ := fun z => ∑' l : ℕ, (l : ℝ) * (Q l * z ^ l) with hf
  have hf0 : f 0 = 0 := by
    refine (tsum_congr fun l => ?_).trans tsum_zero
    rcases Nat.eq_zero_or_pos l with h | h
    · simp [h]
    · simp [zero_pow h.ne']
  -- the mass is continuous on every interval on which it converges at the end
  have hcont : ∀ b, 0 ≤ b → (Summable fun l : ℕ => (l : ℝ) * (Q l * b ^ l)) →
      ContinuousOn f (Icc 0 b) := by
    intro b _ hs
    refine continuousOn_tsum (fun l => by fun_prop) hs fun l z hz => ?_
    rw [Real.norm_of_nonneg (equilibriumTerm_nonneg hQ hz.1 l)]
    exact equilibriumTerm_mono hQ hz.1 hz.2 l
  have hivt : ∀ b, 0 ≤ b → (Summable fun l : ℕ => (l : ℝ) * (Q l * b ^ l)) → ρ ≤ f b →
      ∃ z, 0 ≤ z ∧ IsEquilibriumMass Q z ρ := by
    intro b hb hs hρb
    obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hb (hcont b hb hs) ⟨hf0.le.trans hρ, hρb⟩
    have hsz : Summable fun l : ℕ => (l : ℝ) * (Q l * z ^ l) :=
      Summable.of_nonneg_of_le (equilibriumTerm_nonneg hQ hz.1)
        (equilibriumTerm_mono hQ hz.1 hz.2) hs
    exact ⟨z, hz.1, hfz ▸ hsz.hasSum⟩
  by_cases hs : Summable fun l : ℕ => (l : ℝ) * (Q l * zs ^ l)
  · refine hivt zs hzs.le hs ?_
    rwa [saturationMass, ← ENNReal.ofReal_tsum_of_nonneg (equilibriumTerm_nonneg hQ hzs.le) hs,
      ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (equilibriumTerm_nonneg hQ hzs.le))] at hle
  -- the mass at `z_s` is infinite: a partial sum exceeds `ρ`, also just below `z_s`
  have hlim := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (equilibriumTerm_nonneg hQ hzs.le)).1 hs
  obtain ⟨M, hM⟩ := (hlim.eventually_gt_atTop ρ).exists
  have hPc : Continuous fun z : ℝ => ∑ l ∈ range M, (l : ℝ) * (Q l * z ^ l) := by fun_prop
  have hev : ∀ᶠ z in 𝓝[<] zs, ρ < ∑ l ∈ range M, (l : ℝ) * (Q l * z ^ l) :=
    (hPc.continuousAt.eventually_const_lt hM).filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hρb, hb⟩ := (hev.and (Ioo_mem_nhdsLT hzs)).exists
  have hsb := hin b ⟨hb.1.le, hb.2⟩
  exact hivt b hb.1.le hsb (hρb.le.trans
    (hsb.sum_le_tsum _ fun l _ => equilibriumTerm_nonneg hQ hb.1.le l))

end

/-! ## Clusters with a surface energy -/

/-- The weights `Q_l = e^{−s(l^{2/3} − 1)} z_s^{1−l}` of clusters with a surface energy
proportional to `l^{2/3}`. -/
noncomputable def surfaceWeight (s zs : ℝ) (l : ℕ) : ℝ :=
  exp (-s * ((l : ℝ) ^ (2 / 3 : ℝ) - 1)) * (zs ^ l)⁻¹ * zs

theorem surfaceWeight_pos {s : ℝ} (hzs : 0 < zs) (l : ℕ) : 0 < surfaceWeight s zs l :=
  mul_pos (mul_pos (exp_pos _) (inv_pos.2 (pow_pos hzs l))) hzs

theorem surfaceWeight_one (s : ℝ) (hzs : zs ≠ 0) : surfaceWeight s zs 1 = 1 := by
  simp [surfaceWeight, hzs]

private theorem surfaceTerm_eq (s z : ℝ) (l : ℕ) :
    (l : ℝ) * (surfaceWeight s zs l * z ^ l)
      = zs * exp s * (l * exp (-s * (l : ℝ) ^ (2 / 3 : ℝ)) * (z / zs) ^ l) := by
  rw [surfaceWeight, show -s * ((l : ℝ) ^ (2 / 3 : ℝ) - 1)
    = s + -s * (l : ℝ) ^ (2 / 3 : ℝ) by ring, exp_add, div_pow, div_eq_mul_inv]
  ring

private theorem summable_stretched {s : ℝ} (hs : 0 < s) :
    Summable fun l : ℕ => (l : ℝ) * exp (-s * (l : ℝ) ^ (2 / 3 : ℝ)) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (9 / 2) s hs).comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine Summable.of_norm_bounded_eventually_nat
    (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2)) ?_
  filter_upwards [h.eventually (eventually_le_nhds one_pos), eventually_gt_atTop 0] with l hl h0
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 h0
  have e : ((l : ℝ) ^ (2 / 3 : ℝ)) ^ (9 / 2 : ℝ) = (l : ℝ) ^ 3 := by
    rw [← rpow_mul hl0.le, show (2 / 3 : ℝ) * (9 / 2) = (3 : ℕ) by norm_num, rpow_natCast]
  simp only [Function.comp_apply, e] at hl
  rw [norm_of_nonneg (by positivity), ← one_div, le_div_iff₀ (by positivity)]
  exact le_of_eq_of_le (by ring) hl

/-- With a surface energy the mass converges for `0 ≤ z ≤ z_s`, the endpoint included. -/
theorem summable_surfaceWeight {s z : ℝ} (hs : 0 < s) (hzs : 0 < zs) (hz : z ∈ Icc 0 zs) :
    Summable fun l : ℕ => (l : ℝ) * (surfaceWeight s zs l * z ^ l) := by
  simp_rw [surfaceTerm_eq]
  refine (Summable.of_nonneg_of_le (fun l => ?_) (fun l => ?_) (summable_stretched hs)).mul_left _
  · have := div_nonneg hz.1 hzs.le
    positivity
  · exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (div_nonneg hz.1 hzs.le) ((div_le_one hzs).2 hz.2))

/-- The mass diverges for `z > z_s`: the radius of convergence is `z_s`. -/
theorem not_summable_surfaceWeight (s : ℝ) {z : ℝ} (hzs : 0 < zs) (hz : zs < z) :
    ¬Summable fun l : ℕ => (l : ℝ) * (surfaceWeight s zs l * z ^ l) := by
  intro h
  have hr : 1 < z / zs := (one_lt_div hzs).2 hz
  set L := log (z / zs) with hL
  have hL0 : 0 < L := log_pos hr
  have h0 := h.tendsto_atTop_zero
  have hbig : ∀ᶠ l : ℕ in atTop, zs * exp s ≤ (l : ℝ) * (surfaceWeight s zs l * z ^ l) := by
    have hc : ∀ᶠ l : ℕ in atTop, s / L ≤ (l : ℝ) ^ (1 / 3 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
    filter_upwards [hc, eventually_ge_atTop 1] with l hl h1
    have hl1 : (1 : ℝ) ≤ l := Nat.one_le_cast.2 h1
    have hl0 : (0 : ℝ) < l := one_pos.trans_le hl1
    have hsplit : (l : ℝ) = (l : ℝ) ^ (1 / 3 : ℝ) * (l : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← rpow_add hl0, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, rpow_one]
    have hexp : 1 ≤ exp (-s * (l : ℝ) ^ (2 / 3 : ℝ)) * (z / zs) ^ l := by
      rw [← exp_log (zero_lt_one.trans hr), ← hL, ← exp_natCast_mul, ← exp_add]
      refine one_le_exp ?_
      have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hL0).1 hl)
        (rpow_nonneg hl0.le (2 / 3))
      rw [mul_right_comm, ← hsplit] at h2
      linarith
    rw [surfaceTerm_eq]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hl1 hexp
  have := ge_of_tendsto h0 hbig
  exact this.not_gt (mul_pos hzs (exp_pos s))

/-- **The saturation mass is finite** for clusters with a surface energy. -/
theorem saturationMass_surfaceWeight_lt_top {s : ℝ} (hs : 0 < s) (hzs : 0 < zs) :
    saturationMass (surfaceWeight s zs) zs < ∞ := by
  have h := summable_surfaceWeight hs hzs ⟨hzs.le, le_rfl⟩
  rw [saturationMass, ← ENNReal.ofReal_tsum_of_nonneg
    (equilibriumTerm_nonneg (fun l _ => surfaceWeight_pos hzs l) hzs.le) h]
  exact ENNReal.ofReal_lt_top

end PhysicsMath.StatisticalMechanics.Nucleation
