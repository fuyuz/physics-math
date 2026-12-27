module

public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Riemann sums over the unit cube

The mean over the points `x / N`, `x ∈ {0, …, N-1}^d`, tends to the integral over `[0, 1]^d`.
Pure analysis; no physical assumption is used.

## Main results
- `tendsto_cubeRiemannSum`
- `tendsto_cubeRiemannSum_family`: the same for a summand that depends continuously on `1/N`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Pointwise

namespace PhysicsMath.Mathematics

variable {d : ℕ}

/-- The Riemann sum of a continuous function on the unit cube tends to its integral. -/
theorem tendsto_cubeRiemannSum {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    Tendsto (fun N : ℕ => (∑ x : Fin d → Fin N, f fun j => (x j : ℝ) / N) / (N : ℝ) ^ d) atTop
      (𝓝 (∫ y in Icc (0 : Fin d → ℝ) 1, f y)) := by
  set s : Set (Fin d → ℝ) := Set.univ.pi fun _ => Ico 0 1 with hs
  have hs1 : Bornology.IsBounded s := Bornology.IsBounded.pi fun _ => Metric.isBounded_Ico 0 1
  have hs2 : MeasurableSet s := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hs3 : volume (frontier s) = 0 :=
    (convex_pi fun _ _ => convex_Ico (0 : ℝ) 1).addHaar_frontier volume
  have h := tendsto_tsum_div_pow_atTop_integral s f hf hs1 hs2 hs3
  have hint : ∫ y in s, f y = ∫ y in Icc (0 : Fin d → ℝ) 1, f y :=
    setIntegral_congr_set Measure.univ_pi_Ico_ae_eq_Icc
  rw [hint, Fintype.card_fin] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  congr 1
  -- the points of the lattice in the cube are the `x / N`
  set L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin d))) with hL
  have hmem : ∀ x : Fin d → Fin N,
      (fun j => (x j : ℝ) / N) ∈ s ∩ (N : ℝ)⁻¹ • (L : Set (Fin d → ℝ)) := by
    intro x
    refine ⟨fun j _ => ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one hN']
      exact_mod_cast (x j).isLt
    · refine Set.mem_smul_set.2 ⟨fun j => (x j : ℝ), ?_, ?_⟩
      · rw [SetLike.mem_coe, hL, Module.Basis.mem_span_iff_repr_mem]
        exact fun j => ⟨(x j : ℤ), by simp⟩
      · funext j
        simp [div_eq_inv_mul]
  set F : (Fin d → Fin N) → ↑(s ∩ (N : ℝ)⁻¹ • (L : Set (Fin d → ℝ))) :=
    fun x => ⟨_, hmem x⟩ with hF
  have hbij : Function.Bijective F := by
    constructor
    · intro x y hxy
      funext j
      have h := congrFun (congrArg Subtype.val hxy) j
      simp only [hF] at h
      rw [div_left_inj₀ hN'.ne', Nat.cast_inj] at h
      exact Fin.ext h
    · rintro ⟨v, hv, hvL⟩
      obtain ⟨w, hw, hwv⟩ := Set.mem_smul_set.1 hvL
      rw [SetLike.mem_coe, hL, Module.Basis.mem_span_iff_repr_mem] at hw
      have hk : ∀ j, ∃ k : Fin N, ((k : ℕ) : ℝ) = w j := by
        intro j
        obtain ⟨k, hk⟩ := hw j
        have hk' : (k : ℝ) = w j := by simpa using hk
        have hv' := hv j (mem_univ j)
        have hvj : v j = w j / N := by
          rw [← hwv, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
        rw [hvj, ← hk'] at hv'
        have h0 : (0 : ℝ) ≤ k := by
          have := mul_nonneg hv'.1 hN'.le
          rwa [div_mul_cancel₀ _ hN'.ne'] at this
        have h1 : (k : ℝ) < N := (div_lt_one hN').1 hv'.2
        have h0' : 0 ≤ k := by exact_mod_cast h0
        have h1' : k < (N : ℤ) := by exact_mod_cast h1
        refine ⟨⟨k.toNat, by omega⟩, ?_⟩
        rw [← hk']
        change ((k.toNat : ℕ) : ℝ) = (k : ℝ)
        exact_mod_cast Int.toNat_of_nonneg h0'
      choose k hk using hk
      refine ⟨k, Subtype.ext ?_⟩
      funext j
      change (k j : ℝ) / N = v j
      rw [hk, ← hwv, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
  rw [← (Equiv.ofBijective F hbij).tsum_eq, tsum_fintype]
  rfl

/-- Riemann sums of a summand that depends continuously on the spacing `1/N`. -/
theorem tendsto_cubeRiemannSum_family {Φ : ℝ × (Fin d → ℝ) → ℝ} (hΦ : Continuous Φ) :
    Tendsto (fun N : ℕ => (∑ x : Fin d → Fin N, Φ (1 / (N : ℝ), fun j => (x j : ℝ) / N))
        / (N : ℝ) ^ d) atTop
      (𝓝 (∫ y in Icc (0 : Fin d → ℝ) 1, Φ (0, y))) := by
  have h0 := tendsto_cubeRiemannSum (f := fun y => Φ (0, y)) (hΦ.comp (continuous_const.prodMk
    continuous_id))
  have hdiff : Tendsto (fun N : ℕ =>
      (∑ x : Fin d → Fin N, Φ (1 / (N : ℝ), fun j => (x j : ℝ) / N)) / (N : ℝ) ^ d
        - (∑ x : Fin d → Fin N, Φ (0, fun j => (x j : ℝ) / N)) / (N : ℝ) ^ d) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : Fin d → ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous hΦ.continuousOn) (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN1
    have hsmall : 1 / (N : ℝ) < δ := by
      have h : 1 / δ < N := hN₀.trans_le (Nat.cast_le.2 ((le_max_left _ _).trans hN))
      rw [div_lt_iff₀ hδ] at h
      rw [div_lt_iff₀ hN', mul_comm]
      exact h
    have hterm : ∀ x : Fin d → Fin N,
        |Φ (1 / (N : ℝ), fun j => (x j : ℝ) / N) - Φ (0, fun j => (x j : ℝ) / N)| ≤ ε / 2 := by
      intro x
      have hy : (fun j => (x j : ℝ) / N) ∈ Icc (0 : Fin d → ℝ) 1 :=
        ⟨fun j => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun j =>
          (div_le_one hN').2 (by exact_mod_cast (x j).isLt.le)⟩
      refine (huc (1 / (N : ℝ), _) ⟨⟨by positivity, (div_le_one hN').2 (by exact_mod_cast hN1)⟩,
        hy⟩ (0, _) ⟨left_mem_Icc.2 zero_le_one, hy⟩ ?_).le
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      refine ⟨?_, hδ⟩
      rwa [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)]
    have hNd : (0 : ℝ) < (N : ℝ) ^ d := pow_pos hN' d
    rw [Real.dist_0_eq_abs, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hNd,
      div_lt_iff₀ hNd]
    refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun x _ => hterm x)) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_comm]
    exact mul_lt_mul_of_pos_right (half_lt_self hε) hNd
  have h := hdiff.add h0
  rw [zero_add] at h
  exact h.congr fun N => sub_add_cancel _ _

/-- A sum over the periodic lattice `(ℤ/N)^d`, written with the representatives `0, …, N-1`. -/
theorem sum_zmod_eq_sum_fin {N : ℕ} [NeZero N] (g : (Fin d → ℕ) → ℝ) :
    ∑ x : Fin d → ZMod N, g (fun j => (x j).val) = ∑ x : Fin d → Fin N, g fun j => x j := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, (Nat.sub_add_cancel (NeZero.one_le)).symm⟩
  rfl

end PhysicsMath.Mathematics
