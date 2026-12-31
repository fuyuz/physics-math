module

public import PhysicsMath.Electromagnetism.ParticleBeams.Focusing.OnePeriod
public import PhysicsMath.Mathematics.ShearVolume

/-!
# Phase stability (Veksler, McMillan): the map of one turn

A particle of a synchrotron arrives at the accelerating voltage with the phase `φ`. It gains
energy in proportion to `sin φ - sin φ_s` more than the synchronous particle, and a different
energy changes the time of the next turn: `δ ↦ δ + κ (sin φ - sin φ_s)`, `φ ↦ φ + k δ` with the
new `δ`, where `k = 2πhη` contains the harmonic number `h` and the slip factor `η`. The map
preserves the area. The synchronous particle is stable, to linear order, exactly if
`-4 < kκ cos φ_s < 0`; so the stable phase jumps from `φ_s` to `π - φ_s` when `η` changes sign.

## Physical assumptions
- Inputs that describe the system: one dimensional motion along the orbit; the cavity is a thin
  element that changes the energy by an amount fixed by the phase; the phase changes in
  proportion to the energy.

## Main definitions
- `phaseMap κ k φs`, `phaseLinearization c k`

## Main results
- `measurePreserving_phaseMap`, `phaseMap_synchronous`, `hasFDerivAt_phaseMap`
- `forall_bounded_phaseLinearization_iff`: stable exactly if `-4 < kc < 0`, `c = κ cos φ_s`
- `forall_bounded_transition_iff`: the jump of the stable phase at transition

## References
- E. M. McMillan, *The Synchrotron—A Proposed High Energy Particle Accelerator*, Phys. Rev.
  **68**, 143 (1945), doi 10.1103/PhysRev.68.143
-/

@[expose] public section

open Matrix MeasureTheory Real

namespace PhysicsMath.Electromagnetism.ParticleBeams

open PhysicsMath.Mathematics

variable {κ k φs c : ℝ}

/-- The map of one turn on `(φ, δ)`. -/
noncomputable def phaseMap (κ k φs : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + k * (p.2 + κ * (sin p.1 - sin φs)), p.2 + κ * (sin p.1 - sin φs))

/-- **The map of one turn preserves the area** of the phase plane. -/
theorem measurePreserving_phaseMap (κ k φs : ℝ) :
    MeasurePreserving (phaseMap κ k φs) volume volume := by
  rw [Measure.volume_eq_prod]
  have h1 := measurePreserving_shear_snd (μ := volume) (ν := volume)
    (F := fun φ : ℝ => κ * (sin φ - sin φs)) (by fun_prop)
  have h2 := measurePreserving_shear_fst (μ := volume) (ν := volume)
    (F := fun δ : ℝ => k * δ) (by fun_prop)
  exact h2.comp h1

/-- The synchronous particle returns. -/
theorem phaseMap_synchronous (κ k φs : ℝ) : phaseMap κ k φs (φs, 0) = (φs, 0) := by
  simp [phaseMap]

/-- The linear map near the synchronous particle, `c = κ cos φ_s`, on `(φ - φ_s, δ)`. -/
def phaseLinearization (c k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 + k * c, k; c, 1]

theorem det_phaseLinearization (c k : ℝ) : (phaseLinearization c k).det = 1 := by
  rw [phaseLinearization, det_fin_two_of]
  ring

theorem trace_phaseLinearization (c k : ℝ) : (phaseLinearization c k).trace = 2 + k * c := by
  rw [phaseLinearization, trace_fin_two_of]
  ring

/-- **The linearization** of the map at the synchronous particle is `phaseLinearization`. -/
theorem hasFDerivAt_phaseMap (κ k φs : ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (phaseMap κ k φs) L (φs, 0) ∧
      ∀ w, ![(L w).1, (L w).2] = phaseLinearization (κ * cos φs) k *ᵥ ![w.1, w.2] := by
  set F := ContinuousLinearMap.fst ℝ ℝ ℝ with hF
  set S := ContinuousLinearMap.snd ℝ ℝ ℝ with hS
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) F (φs, 0) := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) S (φs, 0) := hasFDerivAt_snd
  have hd := h2.add ((h1.sin.sub_const (sin φs)).const_mul κ)
  have h := (h1.add (hd.const_mul k)).prodMk hd
  refine ⟨_, h, fun w => ?_⟩
  funext i
  fin_cases i <;>
    simp only [phaseLinearization, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, Fin.zero_eta, Fin.mk_one,
      ContinuousLinearMap.prod_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      hF, hS, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] <;> ring

/-- **Stability of the synchronous particle**: all iterates of the linearized map stay bounded
exactly if `-4 < kc < 0`. -/
theorem forall_bounded_phaseLinearization_iff (hk : k ≠ 0) :
    (∀ y : Fin 2 → ℝ, ∃ C, ∀ n : ℕ, ‖phaseLinearization c k ^ n *ᵥ y‖ ≤ C) ↔
      -4 < k * c ∧ k * c < 0 := by
  constructor
  · intro h
    have unbounded : ∀ y : Fin 2 → ℝ, ∀ i, (∀ n : ℕ, (n : ℝ) * |k|
        ≤ |(phaseLinearization c k ^ n *ᵥ y) i|) → False := by
      intro y i hy
      obtain ⟨C, hC⟩ := h y
      obtain ⟨n, hn⟩ := exists_nat_gt (C / |k|)
      have h1 := (hy n).trans ((norm_le_pi_norm _ i).trans (hC n))
      exact ((div_lt_iff₀ (abs_pos.2 hk)).1 hn).not_ge h1
    have htr : |(phaseLinearization c k).trace| ≤ 2 := by
      by_contra hc
      obtain ⟨y, hy⟩ := exists_unbounded_of_two_lt_abs_trace (det_phaseLinearization c k)
        (not_le.1 hc)
      obtain ⟨C, hC⟩ := h y
      obtain ⟨n, hn⟩ := hy C
      exact (hC n).not_gt hn
    rw [trace_phaseLinearization, abs_le] at htr
    refine ⟨lt_of_le_of_ne (by linarith) fun h4 => ?_, lt_of_le_of_ne (by linarith) fun h0 => ?_⟩
    -- at `kc = -4` the map is `-1` plus a nilpotent matrix
    · have hpow : ∀ n : ℕ, phaseLinearization c k ^ n *ᵥ ![k, 0]
          = (-1 : ℝ) ^ n • ![k * (1 + 2 * n), k * -(n * c)] := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, pow_succ, mul_smul]
          congr 1
          funext i
          fin_cases i <;>
            simp only [phaseLinearization, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
              cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Fin.zero_eta, Fin.mk_one,
              Pi.smul_apply, smul_eq_mul, Nat.cast_succ]
          · linear_combination (-(k * (n : ℝ) + k)) * h4
          · ring
      refine unbounded ![k, 0] 0 fun n => ?_
      rw [hpow, Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg_one_pow, one_mul, cons_val_zero,
        abs_mul, mul_comm, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + 2 * (n : ℝ))]
      exact mul_le_mul_of_nonneg_left (by linarith [n.cast_nonneg (α := ℝ)]) (abs_nonneg _)
    -- at `kc = 0` the phase drifts
    · have hc0 : c = 0 := (mul_eq_zero.1 h0).resolve_left hk
      have hpow : ∀ n : ℕ, phaseLinearization c k ^ n *ᵥ ![0, 1] = ![n * k, 1] := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', ← mulVec_mulVec, ih]
          funext i
          fin_cases i <;> simp [phaseLinearization, mulVec, dotProduct, hc0]
          ring
      refine unbounded ![0, 1] 0 fun n => ?_
      rw [hpow, cons_val_zero, abs_mul, Nat.abs_cast]
  · rintro ⟨h1, h2⟩ y
    have ht : |(phaseLinearization c k).trace| < 2 := by
      rw [trace_phaseLinearization, abs_lt]
      constructor <;> linarith
    obtain ⟨⟨μ, α, β, γ⟩, h, -⟩ := existsUnique_isTwiss (det_phaseLinearization c k) ht
    exact h.exists_norm_pow_mulVec_le y

/-- **Transition**: the phase `φ_s` is stable for the slip `k` exactly if `π - φ_s`, which gains
the same energy per turn, is stable for the slip `-k`. -/
theorem forall_bounded_transition_iff (hk : k ≠ 0) (κ φs : ℝ) :
    (∀ y : Fin 2 → ℝ, ∃ C, ∀ n : ℕ, ‖phaseLinearization (κ * cos φs) k ^ n *ᵥ y‖ ≤ C) ↔
      ∀ y : Fin 2 → ℝ, ∃ C, ∀ n : ℕ,
        ‖phaseLinearization (κ * cos (π - φs)) (-k) ^ n *ᵥ y‖ ≤ C := by
  rw [forall_bounded_phaseLinearization_iff hk,
    forall_bounded_phaseLinearization_iff (neg_ne_zero.2 hk), cos_pi_sub, mul_neg κ,
    neg_mul_neg]

end PhysicsMath.Electromagnetism.ParticleBeams
