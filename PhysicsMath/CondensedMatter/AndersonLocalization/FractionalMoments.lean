module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import PhysicsMath.CondensedMatter.AndersonLocalization.Basic
public import PhysicsMath.Mathematics.FractionalSingularity
public import PhysicsMath.Mathematics.PiCoordinate

/-!
# Exponential decay of the fractional moments of the Green function

For strong disorder the Green function `G(x, y; z)` of the Anderson model is exponentially small in
the distance of `x` and `y`, on average: with `0 < s < 1`, `C = (2R)^s (2 - s)/(1 - s)` and
`q = D C/λ^s ≤ 1`,

`E |G_S(x, y; z)|^s ≤ (C/λ^s) q^{dist x y}`

for every set of sites `S`, all `x`, `y` and all non-real `z`. The constants do not depend on the
size of the system. The proof is the one of Aizenman and Molchanov in the form that removes one
site after the other.

## Physical assumptions
As in `Basic`.

## Not covered
Weak disorder; extreme energies at weak disorder; an infinite lattice.

## Main definitions
- `momentConstant P s`: the constant `C`

## Main results
- `lintegral_green_le`: the bound for non-real `z`
- `ae_lintegral_green_le`: the bound at almost every real energy
- `exists_lintegral_green_le_exp`: exponential decay for strong disorder

## References
- M. Aizenman, S. Molchanov, *Localization at large disorder and at extreme energies: an
  elementary derivation*, Commun. Math. Phys. **157**, 245 (1993)
- M. Aizenman, *Localization at weak disorder: some elementary bounds*, Rev. Math. Phys. **6**,
  1163 (1994)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.AndersonLocalization

open Matrix Complex MeasureTheory Filter
open PhysicsMath.Mathematics
open scoped ENNReal Topology

variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}

/-- The constant `C = (2R)^s (2 - s)/(1 - s)` of the bound for one site. -/
noncomputable def momentConstant (P : Disorder) (s : ℝ) : ℝ := (2 * P.R) ^ s * (2 - s) / (1 - s)

theorem momentConstant_pos (P : Disorder) {s : ℝ} (hs1 : s < 1) : 0 < momentConstant P s :=
  div_pos (mul_pos (Real.rpow_pos_of_pos (mul_pos two_pos P.R_pos) _) (by linarith))
    (by linarith)

variable (M : Hopping V D) (P : Disorder) {lam s : ℝ}

/-- **One site**: the average over the potential at `x` of `|G_S(x, x; z)|^s` is at most
`C/λ^s`. -/
theorem lintegral_green_diag_le (hlam : 0 < lam) (hs : 0 < s) (hs1 : s < 1) (ω : V → ℝ)
    {S : Finset V} {x : V} (hx : x ∈ S) {z : ℂ} (hz : z.im ≠ 0) :
    ∫⁻ v, ‖green M lam (Function.update ω x v) S z x x‖ₑ ^ s ∂P.ν
      ≤ ENNReal.ofReal (momentConstant P s / lam ^ s) := by
  set β : ℂ := z - M.T x x + selfEnergy M lam ω S z x with hβ
  have hlamC : (lam : ℂ) ≠ 0 := ofReal_ne_zero.2 hlam.ne'
  have hG : ∀ v : ℝ, ‖green M lam (Function.update ω x v) S z x x‖ₑ ^ s
      = (ENNReal.ofReal lam) ^ (-s) * ‖(v : ℂ) - β / lam‖ₑ ^ (-s) := by
    intro v
    have h := green_diag_mul M lam (Function.update ω x v) hz hx
    rw [selfEnergy_update, Function.update_self] at h
    have hden : ((lam * v : ℝ) : ℂ) + M.T x x - z - selfEnergy M lam ω S z x
        = (lam : ℂ) * ((v : ℂ) - β / lam) := by
      rw [hβ, ofReal_mul]
      field_simp
      ring
    rw [hden] at h
    have hne : (v : ℂ) - β / lam ≠ 0 := fun h0 => by
      rw [h0, mul_zero, mul_zero] at h
      exact zero_ne_one h
    have hlam' : ‖(lam : ℂ)‖ₑ = ENNReal.ofReal lam := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam]
    rw [eq_inv_of_mul_eq_one_left h, eNorm_inv (mul_ne_zero hlamC hne), eNorm_mul, hlam',
      ENNReal.inv_rpow, ← ENNReal.rpow_neg,
      ENNReal.mul_rpow_of_ne_zero (ENNReal.ofReal_pos.2 hlam).ne' (eNorm_ne_zero.2 hne)]
  simp only [hG]
  have hm : Measurable fun v : ℝ => ‖(v : ℂ) - β / lam‖ₑ ^ (-s) :=
    (measurable_ofReal.sub_const _).eNorm.pow_const _
  rw [lintegral_const_mul _ hm]
  refine (mul_le_mul_right (lintegral_enorm_sub_rpow_neg_le P.R_pos P.le_volume hs hs1
    (β / lam)) _).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_pos hlam, ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),
    Real.rpow_neg hlam.le, ← momentConstant, inv_mul_eq_div]

theorem measurable_enorm_green_rpow (S : Finset V) (z : ℂ) (x y : V) (s : ℝ) :
    Measurable fun ω => ‖green M lam ω S z x y‖ₑ ^ s :=
  (measurable_green_left M lam S z x y).eNorm.pow_const _

/-- `|∑_u a_u b_u|^s ≤ ∑_u |b_u|^s` for `|a_u| ≤ 1`. -/
private theorem enorm_sum_mul_rpow_le {ι : Type*} (t : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ t, ‖a i‖ ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) :
    ‖∑ i ∈ t, a i * b i‖ₑ ^ s ≤ ∑ i ∈ t, ‖b i‖ₑ ^ s := by
  have h1 : ‖∑ i ∈ t, a i * b i‖ₑ ≤ ∑ i ∈ t, ‖b i‖ₑ := by
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [eNorm_mul]
    refine mul_le_of_le_one_left zero_le ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (ha i hi)
  refine (ENNReal.rpow_le_rpow h1 hs.le).trans ?_
  exact Finset.le_sum_of_subadditive (fun c : ℝ≥0∞ => c ^ s) (ENNReal.zero_rpow_of_pos hs).le
    (fun c d => ENNReal.rpow_add_le_add_rpow c d hs.le hs1) t _

/-- `q · q^{d' } ≤ q^d` for `q ≤ 1` and `d ≤ d' + 1`. -/
theorem mul_pow_le_pow_of_le_add_one {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1) {d d' : ℕ}
    (h : d ≤ d' + 1) : q * q ^ d' ≤ q ^ d := by
  rw [← pow_succ']
  exact pow_le_pow_of_le_one hq0 hq h

/-- **The fractional moments of the Green function decay exponentially** (Aizenman–Molchanov):
if `q = D C/λ^s ≤ 1`, then `E |G_S(x, y; z)|^s ≤ (C/λ^s) q^{dist x y}`. -/
theorem lintegral_green_le (hlam : 0 < lam) (hs : 0 < s) (hs1 : s < 1)
    (hq : D * momentConstant P s / lam ^ s ≤ 1) (S : Finset V) {z : ℂ} (hz : z.im ≠ 0)
    (x y : V) :
    ∫⁻ ω, ‖green M lam ω S z x y‖ₑ ^ s ∂P.measure V
      ≤ ENNReal.ofReal (momentConstant P s / lam ^ s
          * (D * momentConstant P s / lam ^ s) ^ M.dist x y) := by
  set c := momentConstant P s / lam ^ s with hc
  set q := D * momentConstant P s / lam ^ s with hqdef
  have hc0 : 0 ≤ c := div_nonneg (momentConstant_pos P hs1).le (Real.rpow_nonneg hlam.le _)
  have hqc : q = D * c := by rw [hqdef, hc, mul_div_assoc]
  have hq0 : 0 ≤ q := hqc ▸ mul_nonneg (Nat.cast_nonneg _) hc0
  induction S using Finset.strongInduction generalizing x with
  | H S ih =>
    by_cases hxy : x ∈ S ∧ y ∈ S
    swap
    · have h0 : ∀ ω, green M lam ω S z x y = 0 := fun ω => by
        rcases not_and_or.1 hxy with h | h
        · exact restrictedResolvent_eq_zero_left h
        · exact restrictedResolvent_eq_zero_right h
      simp [h0, ENNReal.zero_rpow_of_pos hs]
    obtain ⟨hx, hy⟩ := hxy
    have hdiag : ∀ ω, ∫⁻ v, ‖green M lam (Function.update ω x v) S z x x‖ₑ ^ s ∂P.ν
        ≤ ENNReal.ofReal c := fun ω => lintegral_green_diag_le M P hlam hs hs1 ω hx hz
    by_cases h : x = y
    · subst h
      rw [M.dist_self, pow_zero, mul_one, Disorder.measure,
        lintegral_pi_update x (measurable_enorm_green_rpow M S z x x s)]
      refine (lintegral_mono hdiag).trans_eq ?_
      rw [lintegral_const, measure_univ, mul_one]
    set N := Finset.univ.filter fun u => u ≠ x ∧ M.T x u ≠ 0 with hN
    set g : (V → ℝ) → ℝ≥0∞ := fun ω => ∑ u ∈ N, ‖green M lam ω (S.erase x) z u y‖ₑ ^ s with hg
    have hgm : Measurable g :=
      Finset.measurable_fun_sum _ fun u _ => measurable_enorm_green_rpow M _ z u y s
    have hpt : ∀ ω, ‖green M lam ω S z x y‖ₑ ^ s
        ≤ ‖green M lam ω S z x x‖ₑ ^ s * g ω := by
      intro ω
      have hsum : ∑ u, M.T x u * green M lam ω (S.erase x) z u y
          = ∑ u ∈ N, M.T x u * green M lam ω (S.erase x) z u y := by
        refine (Finset.sum_subset (Finset.subset_univ N) fun u _ hu => ?_).symm
        by_cases hux : u = x
        · rw [green, restrictedResolvent_eq_zero_left (hux ▸ Finset.notMem_erase x S), mul_zero]
        · have h0 : M.T x u = 0 := by
            by_contra h0
            exact hu (Finset.mem_filter.2 ⟨Finset.mem_univ _, hux, h0⟩)
          rw [h0, zero_mul]
      rw [green_offDiag M lam ω hz hx hy h, eNorm_neg, eNorm_mul,
        ENNReal.mul_rpow_of_nonneg _ _ hs.le, hsum]
      refine mul_le_mul_right (enorm_sum_mul_rpow_le _ _ _ (fun u hu => ?_) hs hs1.le) _
      exact M.norm_le x u (Finset.mem_filter.1 hu).2.1.symm
    have hgx : ∀ ω v, g (Function.update ω x v) = g ω := fun ω v => by
      simp only [hg, green_update_of_notMem M lam ω (Finset.notMem_erase x S)]
    have hint : ∫⁻ ω, g ω ∂P.measure V
        ≤ ENNReal.ofReal (D * (c * q ^ (M.dist x y - 1))) := by
      simp only [hg]
      rw [lintegral_finsetSum _ fun u _ => measurable_enorm_green_rpow M _ z u y s]
      have hterm : ∀ u ∈ N, ∫⁻ ω, ‖green M lam ω (S.erase x) z u y‖ₑ ^ s ∂P.measure V
          ≤ ENNReal.ofReal (c * q ^ (M.dist x y - 1)) := by
        intro u hu
        have hu' := (Finset.mem_filter.1 hu).2
        have hd : M.dist x y ≤ M.dist u y + 1 := M.dist_le x u y hu'.1.symm hu'.2
        refine (ih _ (Finset.erase_ssubset hx) u).trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq (by omega)) hc0
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg D),
        ENNReal.ofReal_natCast]
      exact mul_le_mul_left (Nat.cast_le.2 (M.card_le x)) _
    calc ∫⁻ ω, ‖green M lam ω S z x y‖ₑ ^ s ∂P.measure V
        ≤ ∫⁻ ω, ‖green M lam ω S z x x‖ₑ ^ s * g ω ∂P.measure V := lintegral_mono hpt
      _ ≤ ENNReal.ofReal c * ∫⁻ ω, g ω ∂P.measure V :=
        lintegral_pi_mul_le x (measurable_enorm_green_rpow M S z x x s) hgm hgx hdiag
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal (D * (c * q ^ (M.dist x y - 1))) :=
        mul_le_mul_right hint _
      _ ≤ ENNReal.ofReal (c * q ^ M.dist x y) := by
        rw [← ENNReal.ofReal_mul hc0]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc0)
        rw [← mul_assoc, ← hqc]
        exact mul_pow_le_pow_of_le_add_one hq0 hq (by omega)

/-- **The bound at real energies**: for almost every real `E`,
`E |G_S(x, y; E)|^s ≤ (C/λ^s) q^{dist x y}`. -/
theorem ae_lintegral_green_le (hlam : 0 < lam) (hs : 0 < s) (hs1 : s < 1)
    (hq : D * momentConstant P s / lam ^ s ≤ 1) (S : Finset V) (x y : V) :
    ∀ᵐ E : ℝ, ∫⁻ ω, ‖green M lam ω S E x y‖ₑ ^ s ∂P.measure V
      ≤ ENNReal.ofReal (momentConstant P s / lam ^ s
          * (D * momentConstant P s / lam ^ s) ^ M.dist x y) := by
  filter_upwards [ae_ae_det_restrictedMatrix_ne_zero M lam (P.measure V) S] with E hE
  set η : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹ with hη
  have hη0 : ∀ k, 0 < η k := fun k => inv_pos.2 (Nat.cast_add_one_pos k)
  have hηlim : Tendsto η atTop (𝓝 0) := by
    simpa only [hη, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  set z : ℕ → ℂ := fun k => E + η k * I with hz
  have hzim : ∀ k, (z k).im ≠ 0 := fun k => by
    simpa [hz] using (hη0 k).ne'
  have hzlim : Tendsto z atTop (𝓝 E) := by
    have h := ((continuous_ofReal.tendsto 0).comp hηlim).mul_const I
    simpa [hz] using h.const_add (E : ℂ)
  have hlim : ∀ᵐ ω ∂P.measure V, ‖green M lam ω S E x y‖ₑ ^ s
      = liminf (fun k => ‖green M lam ω S (z k) x y‖ₑ ^ s) atTop := by
    filter_upwards [hE] with ω hω
    have hc : ContinuousAt (fun w : ℂ => green M lam ω S w x y) E :=
      continuousAt_restrictedResolvent (M := fun _ : ℂ => hamiltonian M lam ω) (w := fun w => w)
        continuous_const continuous_id S x y hω
    exact ((hc.tendsto.comp hzlim).eNorm.ennrpow_const s).liminf_eq.symm
  rw [lintegral_congr_ae hlim]
  refine (lintegral_liminf_le fun k => measurable_enorm_green_rpow M S (z k) x y s).trans ?_
  refine liminf_le_of_le (h := fun b hb => ?_)
  obtain ⟨k, hk⟩ := hb.exists
  exact hk.trans (lintegral_green_le M P hlam hs hs1 hq S (hzim k) x y)

/-- **Strong disorder localizes**: for `λ` large enough the fractional moments decay like
`e^{-dist x y}`, with constants that do not depend on the system, its size or the energy. -/
theorem exists_lintegral_green_le_exp.{u} (D : ℕ) (P : Disorder) {s : ℝ} (hs : 0 < s)
    (hs1 : s < 1) :
    ∃ lam₀ > 0, ∀ lam ≥ lam₀, ∃ C > 0, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (M : Hopping V D) (S : Finset V) (z : ℂ), z.im ≠ 0 → ∀ x y : V,
        ∫⁻ ω, ‖green M lam ω S z x y‖ₑ ^ s ∂P.measure V
          ≤ ENNReal.ofReal (C * Real.exp (-M.dist x y)) := by
  have hC := momentConstant_pos P hs1
  set K := Real.exp 1 * D * momentConstant P s with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max 1 (K ^ s⁻¹), lt_of_lt_of_le one_pos (le_max_left _ _), fun lam hlam => ?_⟩
  have hlam0 : 0 < lam := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hlam)
  have hpow : 0 < lam ^ s := Real.rpow_pos_of_pos hlam0 _
  have hKlam : K ≤ lam ^ s := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hK0 _) ((le_max_right _ _).trans hlam) hs.le
    rwa [Real.rpow_inv_rpow hK0 hs.ne'] at h
  have hq : D * momentConstant P s / lam ^ s ≤ Real.exp (-1) := by
    rw [div_le_iff₀ hpow, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos 1)]
    refine le_trans (le_of_eq ?_) hKlam
    rw [hK]
    ring
  refine ⟨momentConstant P s / lam ^ s, div_pos hC hpow, fun V _ _ M S z hz x y => ?_⟩
  refine (lintegral_green_le M P hlam0 hs hs1
    (hq.trans (Real.exp_le_one_iff.2 (by norm_num))) S hz x y).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (div_pos hC hpow).le))
  refine (pow_le_pow_left₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hC.le) hpow.le) hq
    _).trans_eq ?_
  rw [← Real.exp_natCast_mul, mul_neg_one]

end PhysicsMath.CondensedMatter.AndersonLocalization
