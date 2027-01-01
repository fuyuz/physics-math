module

public import PhysicsMath.CondensedMatter.QuantumSpins.MerminWagner
public import PhysicsMath.Mathematics.InverseSquareSums

/-!
# No magnetic order in one and two dimensions

The theorem of Mermin and Wagner. In one and two dimensions the magnetization of the Heisenberg
model on the torus, along a uniform, staggered or any other field pattern `|σ_x| ≤ 1`, is bounded
uniformly in the size `L` of the torus by a function of the field `h` that vanishes as `h → 0`:

* `d = 1`: `|m|³ ≤ 16 π² β² M (s (s+1))³ |h|`, that is `|m| = O(|h|^{1/3})`, for
  `0 < |h| ≤ π² M (s+1)`;
* `d = 2`: `m² ≤ 8π² β M (s (s+1))² / log (1 + 2π² M (s+1) / |h|)`, that is
  `|m| = O(|log |h||^{-1/2})`, for `h ≠ 0` and `M > 0`.

Here `M` bounds the second moment of the couplings, see `exchangeMoment`. So at every positive
temperature there is neither spontaneous magnetization nor antiferromagnetic order.

## Physical assumptions
None beyond the postulates of quantum mechanics and the canonical state.

## Main results
- `merminWagner_one`, `merminWagner_two`: the bounds
- `merminWagner_one_tendsto`, `merminWagner_two_tendsto`: the magnetization vanishes with the
  field, uniformly in the size of the torus

## Not covered
Order in the sense of long-range correlations at `h = 0` is not treated here; for classical spins
with a continuous symmetry see `StatisticalMechanics/VectorSpins/LowDimensions.lean`.

## References
- N. D. Mermin, H. Wagner, *Absence of ferromagnetism or antiferromagnetism in one- or
  two-dimensional isotropic Heisenberg models*, Phys. Rev. Lett. 17, 1133 (1966)
- H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems* (2020), ch. 4
-/

@[expose] public section

open Finset Real

namespace PhysicsMath.CondensedMatter.QuantumSpins

open PhysicsMath.CondensedMatter.LatticeVibrations PhysicsMath.Mathematics

variable {L : ℕ} [NeZero L] (n : ℕ) {h β M : ℝ}

omit [NeZero L] in
/-- The components of the wave vector of `k = i` with `i ≤ L/2` are `i` itself. -/
private theorem valMinAbs_cast_of_mem [NeZero L] {i : ℕ} (hi : i ∈ range (L / 2 + 1)) :
    ((i : ZMod L).valMinAbs : ℝ) = i := by
  rw [ZMod.valMinAbs_natCast_of_le_half (Nat.le_of_lt_succ (mem_range.1 hi))]
  exact Int.cast_natCast i

omit [NeZero L] in
private theorem injOn_natCast_half :
    Set.InjOn (fun i : ℕ => (i : ZMod L)) (range (L / 2 + 1)) := by
  intro i hi j hj hij
  have h := congrArg ZMod.valMinAbs hij
  rw [ZMod.valMinAbs_natCast_of_le_half (Nat.le_of_lt_succ (mem_range.1 hi)),
    ZMod.valMinAbs_natCast_of_le_half (Nat.le_of_lt_succ (mem_range.1 hj))] at h
  exact_mod_cast h

/-- **Mermin–Wagner in one dimension**: `|m|³ ≤ 16 π² β² M (s (s+1))³ |h|`, uniformly in `L`,
for `|h| ≤ π² M (s+1)`. -/
theorem merminWagner_one {J : Site 1 L → Site 1 L → ℝ} {σ : Site 1 L → ℝ} (hβ : 0 ≤ β)
    (hσ : ∀ x, |σ x| ≤ 1) (hM : exchangeMoment J ≤ M) (hh0 : h ≠ 0)
    (hh : |h| ≤ π ^ 2 * M * (n / 2 + 1)) :
    |magnetization n J h σ β| ^ 3
      ≤ 16 * π ^ 2 * β ^ 2 * M * (n / 2 * (n / 2 + 1)) ^ 3 * |h| := by
  set m := magnetization n J h σ β with hm
  set s : ℝ := n / 2 with hs
  have hms : |m| ≤ s := abs_magnetization_le n J h σ β hσ
  have hs0 : 0 ≤ s := by positivity
  have hM0 : 0 < M := by
    have := (abs_pos.2 hh0).trans_le hh
    exact pos_of_mul_pos_right (pos_of_mul_pos_left this (by positivity)) (sq_nonneg π)
  have hrhs : 0 ≤ 16 * π ^ 2 * β ^ 2 * M * (s * (s + 1)) ^ 3 * |h| := by
    have := hM0.le
    positivity
  rcases eq_or_ne m 0 with h0 | hm0'
  · rw [h0, abs_zero]
    simpa using hrhs
  have h0 : h * m ≠ 0 := mul_ne_zero hh0 hm0'
  have ha : 0 < |h * m| := abs_pos.2 h0
  have hm0 : 0 < |m| := abs_pos.2 (right_ne_zero_of_mul h0)
  have hsp : 0 < s := hm0.trans_le hms
  set a := |h * m| with had
  set b := s * (s + 1) * M with hb
  have hb0 : 0 < b := by positivity
  set κ := √(a / b) with hκ
  have hκ0 : 0 ≤ κ := sqrt_nonneg _
  have hκ2 : κ ^ 2 = a / b := sq_sqrt (div_nonneg ha.le hb0.le)
  have hκπ : κ ≤ π := by
    refine (sqrt_le_left pi_pos.le).2 ?_
    rw [div_le_iff₀ hb0, had, abs_mul]
    refine (mul_le_mul hh hms (abs_nonneg _)
      (mul_nonneg (mul_nonneg (sq_nonneg _) hM0.le) (by positivity))).trans_eq ?_
    rw [hb]
    ring
  have hN : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  -- the sum over the momenta
  have hlow : L * κ / (4 * π * a)
      ≤ ∑ k : Site 1 L, (a + s * (s + 1) * M * momentumSq k)⁻¹ := by
    refine (le_sum_inv_add_sq ha hb0.le hκ0 hκπ (by rw [hκ2, mul_div_cancel₀ _ hb0.ne'])
      (NeZero.pos L)).trans ?_
    have hinj : Set.InjOn (fun i : ℕ => fun _ : Fin 1 => (i : ZMod L)) (range (L / 2 + 1)) :=
      fun i hi j hj hij => injOn_natCast_half hi hj (congrFun hij 0)
    have hterm : ∀ i ∈ range (L / 2 + 1), (a + b * (2 * π / L * i) ^ 2)⁻¹
        = (a + s * (s + 1) * M * momentumSq (fun _ : Fin 1 => (i : ZMod L)))⁻¹ := by
      intro i hi
      rw [momentumSq, Fin.sum_univ_one, valMinAbs_cast_of_mem hi, hb]
      ring
    rw [sum_congr rfl hterm, ← sum_image (g := fun i : ℕ => fun _ : Fin 1 => (i : ZMod L))
      (f := fun k => (a + s * (s + 1) * M * momentumSq k)⁻¹) hinj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ =>
      inv_nonneg.2 (add_nonneg ha.le (mul_nonneg hb0.le (momentumSq_nonneg k)))
  have hsum := merminWagner_sum n J h σ β hβ hσ hM
  rw [← hm, ← hs, ← had, pow_one] at hsum
  have h1 := (mul_le_mul_of_nonneg_left hlow (sq_nonneg m)).trans hsum
  -- `m² κ ≤ 4π β s (s+1) a`
  have h2 : m ^ 2 * κ ≤ 4 * π * β * (s * (s + 1)) * a := by
    rw [mul_div_assoc', div_le_iff₀ (mul_pos (mul_pos four_pos pi_pos) ha)] at h1
    refine le_of_mul_le_mul_right ?_ hN
    linear_combination h1
  have h3 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg m) hκ0) h2 2
  rw [mul_pow, hκ2, mul_div_assoc', div_le_iff₀ hb0] at h3
  have h4 : |m| ^ 3 * |m| ≤ 16 * π ^ 2 * β ^ 2 * M * (s * (s + 1)) ^ 3 * |h| * |m| := by
    have hm4 : |m| ^ 3 * |m| = m ^ 4 := by
      rw [← pow_succ, show 3 + 1 = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [hm4]
    refine le_of_mul_le_mul_right ?_ ha
    have ha2 : a = |h| * |m| := had.trans (abs_mul _ _)
    calc m ^ 4 * a = (m ^ 2) ^ 2 * a := by ring
      _ ≤ (4 * π * β * (s * (s + 1)) * a) ^ 2 * b := h3
      _ = 16 * π ^ 2 * β ^ 2 * M * (s * (s + 1)) ^ 3 * |h| * |m| * a := by
        rw [hb, ha2]
        ring
  exact le_of_mul_le_mul_right h4 hm0

/-- The momentum sum of the square lattice grows like a logarithm. -/
private theorem log_le_sum_momentumSq {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) :
    log (1 + 2 * b * (2 * π / L) ^ 2 * (((L / 2 : ℕ) : ℝ) + 1) ^ 2 / a)
        / (2 * b * (2 * π / L) ^ 2)
      ≤ ∑ k : Site 2 L, (a + b * momentumSq k)⁻¹ := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  set c := 2 * b * (2 * π / L) ^ 2 with hc
  have hc0 : 0 < c := by
    have := pi_pos
    positivity
  refine (log_le_sum_inv_add_max_sq ha hc0 (L / 2)).trans ?_
  set g : ℕ × ℕ → Site 2 L := fun p => ![(p.1 : ZMod L), (p.2 : ZMod L)] with hg
  have hinj : Set.InjOn g ↑(range (L / 2 + 1) ×ˢ range (L / 2 + 1)) := by
    intro p hp q hq hpq
    rw [mem_coe, mem_product] at hp hq
    exact Prod.ext (injOn_natCast_half hp.1 hq.1 (congrFun hpq 0))
      (injOn_natCast_half hp.2 hq.2 (congrFun hpq 1))
  have hterm : ∀ p ∈ range (L / 2 + 1) ×ˢ range (L / 2 + 1),
      (a + c * ((max p.1 p.2 : ℕ) : ℝ) ^ 2)⁻¹
        ≤ (a + b * momentumSq (g p))⁻¹ := by
    intro p hp
    rw [mem_product] at hp
    refine inv_anti₀ (add_pos_of_pos_of_nonneg ha (mul_nonneg hb0.le (momentumSq_nonneg _)))
      (add_le_add le_rfl ?_)
    have h1 : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ 2 * ((max p.1 p.2 : ℕ) : ℝ) ^ 2 := by
      rw [two_mul, Nat.cast_max]
      exact add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_left _ _) 2)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) 2)
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg hb0.le (sq_nonneg (2 * π / L)))
    rw [momentumSq, Fin.sum_univ_two, hg]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, valMinAbs_cast_of_mem hp.1,
      valMinAbs_cast_of_mem hp.2]
    linear_combination h2
  rw [← sum_product (range (L / 2 + 1)) (range (L / 2 + 1))
    (fun p => (a + c * ((max p.1 p.2 : ℕ) : ℝ) ^ 2)⁻¹)]
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_image (g := g) (f := fun k => (a + b * momentumSq k)⁻¹) hinj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ =>
    inv_nonneg.2 (add_nonneg ha.le (mul_nonneg hb0.le (momentumSq_nonneg k)))

/-- **Mermin–Wagner in two dimensions**:
`m² ≤ 8π² β M (s (s+1))² / log (1 + 2π² M (s+1) / |h|)`, uniformly in `L`. -/
theorem merminWagner_two {J : Site 2 L → Site 2 L → ℝ} {σ : Site 2 L → ℝ} (hβ : 0 ≤ β)
    (hσ : ∀ x, |σ x| ≤ 1) (hM0 : 0 < M) (hM : exchangeMoment J ≤ M) (hh0 : h ≠ 0) :
    magnetization n J h σ β ^ 2
      ≤ 8 * π ^ 2 * β * M * (n / 2 * (n / 2 + 1)) ^ 2
        / log (1 + 2 * π ^ 2 * M * (n / 2 + 1) / |h|) := by
  set m := magnetization n J h σ β with hm
  set s : ℝ := n / 2 with hs
  have hms : |m| ≤ s := abs_magnetization_le n J h σ β hσ
  have hs0 : 0 ≤ s := by positivity
  have hlog : 0 < log (1 + 2 * π ^ 2 * M * (s + 1) / |h|) := by
    refine log_pos (lt_add_of_pos_right _ (div_pos ?_ (abs_pos.2 hh0)))
    have := pi_pos
    positivity
  rw [le_div_iff₀ hlog]
  rcases eq_or_ne m 0 with h0 | hm0
  · have := hM0.le
    rw [h0, zero_pow two_ne_zero, zero_mul]
    positivity
  have ha : 0 < |h * m| := abs_pos.2 (mul_ne_zero hh0 hm0)
  have hsp : 0 < s := (abs_pos.2 hm0).trans_le hms
  set a := |h * m| with had
  set b := s * (s + 1) * M with hb
  have hb0 : 0 < b := by positivity
  have hN : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  set c := 2 * b * (2 * π / L) ^ 2 with hc
  have hc0 : 0 < c := by
    have := pi_pos
    positivity
  have hlow : log (1 + c * (((L / 2 : ℕ) : ℝ) + 1) ^ 2 / a) / c
      ≤ ∑ k : Site 2 L, (a + b * momentumSq k)⁻¹ := log_le_sum_momentumSq ha hb0
  have hsum := merminWagner_sum n J h σ β hβ hσ hM
  rw [← hm, ← hs, ← had] at hsum
  have h1 := (mul_le_mul_of_nonneg_left hlow (sq_nonneg m)).trans hsum
  -- replace the argument of the logarithm by one that does not depend on `m`
  have harg : 2 * π ^ 2 * M * (s + 1) / |h| ≤ c * (((L / 2 : ℕ) : ℝ) + 1) ^ 2 / a := by
    have hhalf : (L : ℝ) / 2 ≤ ((L / 2 : ℕ) : ℝ) + 1 := by
      have h2 : L ≤ (L / 2 + 1) * 2 := by omega
      have h3 : (L : ℝ) ≤ (((L / 2 : ℕ) : ℝ) + 1) * 2 := by exact_mod_cast h2
      linarith
    have h4 : 2 * π ^ 2 * b ≤ c * (((L / 2 : ℕ) : ℝ) + 1) ^ 2 := by
      have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhalf 2) hc0.le
      refine le_trans (le_of_eq ?_) h5
      rw [hc]
      field_simp
    rw [div_le_div_iff₀ (abs_pos.2 hh0) ha]
    have ha2 : a = |h| * |m| := had.trans (abs_mul _ _)
    have h6 : 2 * π ^ 2 * M * (s + 1) * a ≤ 2 * π ^ 2 * b * |h| := by
      have h7 := mul_le_mul_of_nonneg_left hms (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg π)) hM0.le)
          (by positivity : (0 : ℝ) ≤ s + 1)) (abs_nonneg h))
      rw [ha2, hb]
      linear_combination h7
    exact h6.trans (mul_le_mul_of_nonneg_right h4 (abs_nonneg _))
  have hmono : log (1 + 2 * π ^ 2 * M * (s + 1) / |h|)
      ≤ log (1 + c * (((L / 2 : ℕ) : ℝ) + 1) ^ 2 / a) := by
    refine log_le_log (add_pos_of_pos_of_nonneg one_pos (div_nonneg ?_ (abs_nonneg _)))
      (add_le_add le_rfl harg)
    have := hM0.le
    positivity
  refine (mul_le_mul_of_nonneg_left hmono (sq_nonneg m)).trans ?_
  have hcN : c * (L : ℝ) ^ 2 = 8 * π ^ 2 * b := by
    rw [hc]
    field_simp
    ring
  rw [mul_div_assoc', div_le_iff₀ hc0] at h1
  refine h1.trans_eq ?_
  calc β * (s * (s + 1)) * (L : ℝ) ^ 2 * c = β * (s * (s + 1)) * (c * (L : ℝ) ^ 2) := by ring
    _ = 8 * π ^ 2 * β * M * (s * (s + 1)) ^ 2 := by
      rw [hcN, hb]
      ring

/-! ### The magnetization vanishes with the field -/

/-- **No magnetic order in one dimension**: the magnetization vanishes with the field, uniformly
in the length of the ring. -/
theorem merminWagner_one_tendsto (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| < δ → ∀ (L : ℕ) [NeZero L] (J : Site 1 L → Site 1 L → ℝ)
      (σ : Site 1 L → ℝ), (∀ x, |σ x| ≤ 1) → exchangeMoment J ≤ M →
      |magnetization n J h σ β| < ε := by
  -- a bound of the moment may be replaced by a positive one
  obtain ⟨M', hM0, hMM⟩ : ∃ M' : ℝ, 0 < M' ∧ M ≤ M' :=
    ⟨max M 1, one_pos.trans_le (le_max_right _ _), le_max_left _ _⟩
  set C := 16 * π ^ 2 * β ^ 2 * M' * (n / 2 * (n / 2 + 1)) ^ 3 with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨min (π ^ 2 * M' * (n / 2 + 1)) (ε ^ 3 / (C + 1)), lt_min ?_ ?_, ?_⟩
  · have := pi_pos
    positivity
  · exact div_pos (pow_pos hε 3) (by linarith)
  intro h hh0 hh L _ J σ hσ hM
  have h1 := merminWagner_one n hβ hσ (hM.trans hMM) hh0 (hh.le.trans (min_le_left _ _))
  have h2 : |h| * (C + 1) < ε ^ 3 :=
    (lt_div_iff₀ (by linarith)).1 (hh.trans_le (min_le_right _ _))
  refine lt_of_pow_lt_pow_left₀ 3 hε.le (h1.trans_lt ?_)
  rw [← hC]
  linarith [abs_nonneg h]

/-- **No magnetic order in two dimensions**: the magnetization vanishes with the field, uniformly
in the size of the torus. -/
theorem merminWagner_two_tendsto (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| < δ → ∀ (L : ℕ) [NeZero L] (J : Site 2 L → Site 2 L → ℝ)
      (σ : Site 2 L → ℝ), (∀ x, |σ x| ≤ 1) → exchangeMoment J ≤ M →
      |magnetization n J h σ β| < ε := by
  obtain ⟨M', hM0, hMM⟩ : ∃ M' : ℝ, 0 < M' ∧ M ≤ M' :=
    ⟨max M 1, one_pos.trans_le (le_max_right _ _), le_max_left _ _⟩
  set C := 8 * π ^ 2 * β * M' * (n / 2 * (n / 2 + 1)) ^ 2 with hC
  set D := 2 * π ^ 2 * M' * (n / 2 + 1) with hD
  have hC0 : 0 ≤ C := by positivity
  have hD0 : 0 < D := by
    have := pi_pos
    positivity
  set E := exp (C / ε ^ 2 + 1) with hE
  refine ⟨D / E, div_pos hD0 (exp_pos _), ?_⟩
  intro h hh0 hh L _ J σ hσ hM
  have h1 := merminWagner_two n hβ hσ hM0 (hM.trans hMM) hh0
  rw [← hC, ← hD] at h1
  have h2 : E < 1 + D / |h| := by
    have h3 : E < D / |h| := by
      rw [lt_div_iff₀ (abs_pos.2 hh0), mul_comm]
      exact (lt_div_iff₀ (exp_pos _)).1 hh
    linarith
  have h4 : C / ε ^ 2 + 1 < log (1 + D / |h|) := by
    have := log_lt_log (exp_pos _) h2
    rwa [log_exp] at this
  have h5 : 0 < log (1 + D / |h|) :=
    lt_trans (by have := div_nonneg hC0 (sq_nonneg ε); linarith) h4
  have h6 : C / log (1 + D / |h|) < ε ^ 2 := by
    rw [div_lt_iff₀ h5]
    have h7 : C < log (1 + D / |h|) * ε ^ 2 := by
      have := mul_lt_mul_of_pos_right (lt_trans (lt_add_one _) h4) (pow_pos hε 2)
      rwa [div_mul_cancel₀ _ (pow_pos hε 2).ne'] at this
    linarith
  have h8 := h1.trans_lt h6
  rw [← sq_abs] at h8
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h8

end PhysicsMath.CondensedMatter.QuantumSpins
