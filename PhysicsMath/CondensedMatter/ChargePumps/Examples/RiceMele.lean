module

public import PhysicsMath.CondensedMatter.ChargePumps.Basic
public import PhysicsMath.CondensedMatter.ChernInsulators.Examples.QiWuZhang

/-!
# The pump of Rice and Mele

A chain with two sites per cell, run through the cycle `0 ≤ λ ≤ 2π`: the hopping inside a cell is
`m + cos λ`, the hopping between cells is `1`, and the two sites have the energies `± sin λ`. The
Bloch Hamiltonian is `d(k, λ) · σ` with `d = (m + cos k + cos λ, sin k, sin λ)`.

It is the Hamiltonian of Qi, Wu and Zhang after a shift of `(k, λ)` by `(π, π)` and a proper
rotation of `d`, `(a, b, c) ↦ (c, -a, -b)`, so it has the same Chern numbers: for `0 < m < 2` one
electron is pumped per cycle towards increasing position, for `-2 < m < 0` one in the opposite
direction, and for `|m| > 2` none.

## Physical assumptions
Non-interacting spinless electrons on the chain, at half filling. The Hamiltonian is an input.

## Main results
- `exists_gap_closing_iff`: the gap closes exactly for `m ∈ {-2, 0, 2}`
- `chernNumber_of_pos_of_lt_two`, `chernNumber_of_neg_two_lt_of_neg`, `chernNumber_of_two_lt`,
  `chernNumber_of_lt_neg_two`: the Chern numbers `1`, `-1`, `0`, `0`
- `exists_abs_transportedCharge_sub_one_le`: **one electron per cycle**, up to `K ħ / T`

## References
- M. J. Rice, E. J. Mele, *Elementary excitations of a linearly conjugated diatomic polymer*,
  Phys. Rev. Lett. **49**, 1455 (1982)
- D. J. Thouless, *Quantization of particle transport*, Phys. Rev. B **27**, 6083 (1983)
-/

@[expose] public section

open Matrix Set Complex
open scoped Real

namespace PhysicsMath.CondensedMatter.ChargePumps.RiceMele

open PhysicsMath.QuantumMechanics.AdiabaticTheorem PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.CondensedMatter.ChernInsulators PhysicsMath.Mathematics

/-- `d(k, λ) = (m + cos k + cos λ, sin k, sin λ)`. -/
noncomputable def d (m : ℝ) (q : ℝ × ℝ) : Fin 3 → ℝ :=
  ![m + Real.cos q.1 + Real.cos q.2, Real.sin q.1, Real.sin q.2]

/-- The rotation `(a, b, c) ↦ (c, -a, -b)`. -/
private theorem d_eq_rotate (m : ℝ) (q : ℝ × ℝ) :
    d m q = ![QiWuZhang.d m (q + (π, π)) 2, -QiWuZhang.d m (q + (π, π)) 0,
      -QiWuZhang.d m (q + (π, π)) 1] := by
  funext i
  fin_cases i
  · simp [d, QiWuZhang.d, Real.cos_add_pi]
  · simp [d, QiWuZhang.d, Real.sin_add_pi]
  · simp [d, QiWuZhang.d, Real.sin_add_pi]

/-- **The gap closes exactly for `m ∈ {-2, 0, 2}`.** -/
theorem exists_gap_closing_iff (m : ℝ) : (∃ q, d m q = 0) ↔ m = -2 ∨ m = 0 ∨ m = 2 := by
  rw [← QiWuZhang.exists_gap_closing_iff]
  have h : ∀ q, d m q = 0 ↔ QiWuZhang.d m (q + (π, π)) = 0 := fun q => by
    rw [d_eq_rotate]
    constructor
    · intro h
      funext i
      fin_cases i
      · exact neg_eq_zero.1 (congrFun h 1)
      · exact neg_eq_zero.1 (congrFun h 2)
      · exact congrFun h 0
    · intro h
      funext i
      fin_cases i <;> simp [h]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨_, (h q).1 hq⟩
  · rintro ⟨q, hq⟩
    exact ⟨q - (π, π), (h _).2 (by rwa [sub_add_cancel])⟩

/-- The model is a gapped two-band model for `m ∉ {-2, 0, 2}`. -/
theorem isGapped {m : ℝ} (h1 : m ≠ -2) (h2 : m ≠ 0) (h3 : m ≠ 2) : IsGappedTwoBand (d m) where
  smooth i := by
    fin_cases i
    · exact (contDiff_const.add (Real.contDiff_cos.comp contDiff_fst)).add
        (Real.contDiff_cos.comp contDiff_snd)
    · exact Real.contDiff_sin.comp contDiff_fst
    · exact Real.contDiff_sin.comp contDiff_snd
  ne_zero q hq := by
    rcases (exists_gap_closing_iff m).1 ⟨q, hq⟩ with h | h | h
    exacts [h1 h, h2 h, h3 h]
  periodic_fst q := by simp [d]
  periodic_snd q := by simp [d]

/-- The Berry curvature is that of the model of Qi, Wu and Zhang at `q + (π, π)`. -/
private theorem berryCurvature_eq_shift {m : ℝ} (hd : IsGappedTwoBand (d m))
    (hd' : IsGappedTwoBand (QiWuZhang.d m)) (q : ℝ × ℝ) :
    berryCurvature (lowerBand (d m)) q
      = berryCurvature (lowerBand (QiWuZhang.d m)) (q + (π, π)) := by
  have hn : ∀ p, dNorm (d m) p = dNorm (QiWuZhang.d m) (p + (π, π)) := fun p => by
    rw [dNorm, dNorm, d_eq_rotate]
    congr 1
    simp only [Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val, neg_sq]
    ring
  set u := unitVector (QiWuZhang.d m) with hu
  have hun : ∀ p, unitVector (d m) p
      = ![u (p + (π, π)) 2, -u (p + (π, π)) 0, -u (p + (π, π)) 1] := fun p => by
    funext i
    simp only [unitVector, hn, hu]
    rw [d_eq_rotate]
    fin_cases i <;> simp [neg_div]
  have hderiv : ∀ e, unitVectorDeriv (d m) e q
      = ![unitVectorDeriv (QiWuZhang.d m) e (q + (π, π)) 2,
        -unitVectorDeriv (QiWuZhang.d m) e (q + (π, π)) 0,
        -unitVectorDeriv (QiWuZhang.d m) e (q + (π, π)) 1] := fun e => by
    have h : ∀ j, fderiv ℝ (fun p => u (p + (π, π)) j) q
        = fderiv ℝ (fun p => u p j) (q + (π, π)) := fun j =>
      fderiv_comp_add_right (𝕜 := ℝ) (f := fun p => u p j) (x := q) (π, π)
    funext i
    fin_cases i
    · have e0 : (fun p => unitVector (d m) p 0) = fun p => u (p + (π, π)) 2 :=
        funext fun p => by rw [hun]; rfl
      change fderiv ℝ (fun p => unitVector (d m) p 0) q e
        = fderiv ℝ (fun p => u p 2) (q + (π, π)) e
      rw [e0, h]
    · have e1 : (fun p => unitVector (d m) p 1) = fun p => -u (p + (π, π)) 0 :=
        funext fun p => by rw [hun]; rfl
      change fderiv ℝ (fun p => unitVector (d m) p 1) q e
        = -fderiv ℝ (fun p => u p 0) (q + (π, π)) e
      rw [e1, fderiv_fun_neg, h]
      rfl
    · have e2 : (fun p => unitVector (d m) p 2) = fun p => -u (p + (π, π)) 1 :=
        funext fun p => by rw [hun]; rfl
      change fderiv ℝ (fun p => unitVector (d m) p 2) q e
        = -fderiv ℝ (fun p => u p 1) (q + (π, π)) e
      rw [e2, fderiv_fun_neg, h]
      rfl
  rw [hd.berryCurvature_eq, hd'.berryCurvature_eq, hun, hderiv, hderiv]
  congr 2
  rw [← hu]
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val]
  ring

/-- The model has the Chern number of the model of Qi, Wu and Zhang. -/
theorem chernNumber_eq_qiWuZhang {m : ℝ} (hd : IsGappedTwoBand (d m))
    (hd' : IsGappedTwoBand (QiWuZhang.d m)) :
    chernNumber (lowerBand (d m)) = chernNumber (lowerBand (QiWuZhang.d m)) := by
  have hP := hd'.isBand.toIsPeriodicIdempotent
  have key : (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        projectionCurvature (lowerBand (d m)) (x, y))
      = ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π,
        projectionCurvature (lowerBand (QiWuZhang.d m)) (x, y) := by
    rw [← hP.integral_curvature_period π π]
    have h1 := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
      (fun x => ∫ y in π..π + 2 * π, projectionCurvature (lowerBand (QiWuZhang.d m)) (x, y)) π
    rw [zero_add, add_comm (2 * π)] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
      (fun y => projectionCurvature (lowerBand (QiWuZhang.d m)) (x + π, y)) π
    rw [zero_add, add_comm (2 * π)] at h2
    rw [← h2]
    refine intervalIntegral.integral_congr fun y _ => ?_
    exact berryCurvature_eq_shift hd hd' (x, y)
  rw [chernNumber, chernNumber, chernIntegral, chernIntegral, key]

/-- **`C = 1` for `0 < m < 2`.** -/
theorem chernNumber_of_pos_of_lt_two {m : ℝ} (h0 : 0 < m) (h2 : m < 2) :
    chernNumber (lowerBand (d m)) = 1 := by
  rw [chernNumber_eq_qiWuZhang (isGapped (by linarith) h0.ne' h2.ne)
    (QiWuZhang.isGapped (by linarith) h0.ne' h2.ne), QiWuZhang.chernNumber_of_pos_of_lt_two h0 h2]

/-- **`C = -1` for `-2 < m < 0`.** -/
theorem chernNumber_of_neg_two_lt_of_neg {m : ℝ} (h2 : -2 < m) (h0 : m < 0) :
    chernNumber (lowerBand (d m)) = -1 := by
  rw [chernNumber_eq_qiWuZhang (isGapped (by linarith) h0.ne (by linarith))
    (QiWuZhang.isGapped (by linarith) h0.ne (by linarith)),
    QiWuZhang.chernNumber_of_neg_two_lt_of_neg h2 h0]

/-- **`C = 0` for `m > 2`.** -/
theorem chernNumber_of_two_lt {m : ℝ} (h : 2 < m) : chernNumber (lowerBand (d m)) = 0 := by
  rw [chernNumber_eq_qiWuZhang (isGapped (by linarith) (by linarith) h.ne')
    (QiWuZhang.isGapped (by linarith) (by linarith) h.ne'), QiWuZhang.chernNumber_of_two_lt h]

/-- **`C = 0` for `m < -2`.** -/
theorem chernNumber_of_lt_neg_two {m : ℝ} (h : m < -2) : chernNumber (lowerBand (d m)) = 0 := by
  rw [chernNumber_eq_qiWuZhang (isGapped h.ne (by linarith) (by linarith))
    (QiWuZhang.isGapped h.ne (by linarith) (by linarith)), QiWuZhang.chernNumber_of_lt_neg_two h]

/-- **The pump of Rice and Mele transports one electron per cycle** for `0 < m < 2`, up to an error
of order `ħ / T`. -/
theorem exists_abs_transportedCharge_sub_one_le {m : ℝ} (h0 : 0 < m) (h2 : m < 2) :
    let hH := (isGapped (m := m) (by linarith) h0.ne' h2.ne).isGappedHamiltonian
    ∃ K, 0 ≤ K ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T →
      ∀ ρ : ℝ → ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      (∀ k, IsVonNeumannEvolution ħ (pumpHamiltonian (blochObservable hH) T k) (ρ k)) →
      (∀ k, ρ k 0 = bandOperator hH (k, 0)) →
        |transportedCharge ħ (blochObservable hH) T ρ T - 1| ≤ K * ħ / T := by
  intro hH
  have hd := isGapped (m := m) (by linarith) h0.ne' h2.ne
  obtain ⟨C, hC, K, hK0, hK⟩ := exists_abs_transportedCharge_sub_chernNumber_le hH
  have hC1 : C = 1 := by
    have e : chernNumber hH.filledBand = 1 := by
      rw [show hH.filledBand = lowerBand (d m) from hd.filledBand_eq_lowerBand,
        chernNumber_of_pos_of_lt_two h0 h2]
    rw [e] at hC
    exact_mod_cast hC.symm
  refine ⟨K, hK0, fun ħ T hħ hT ρ hρ hρ0 => ?_⟩
  have h := hK ħ T hħ hT ρ hρ hρ0
  rwa [hC1, Int.cast_one] at h

end PhysicsMath.CondensedMatter.ChargePumps.RiceMele
