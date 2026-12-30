module

public import PhysicsMath.Mathematics.GlobalFlow
public import PhysicsMath.Mathematics.PositiveInvariance

/-!
# The rate equations of a laser: existence, uniqueness and bounds

The inversion `N` and the number of photons `n` in the laser mode obey
`N' = P - Γ N - G N n`, `n' = (G N - κ) n` with the pump `P ≥ 0`, the decay rate `Γ` of the
inversion, the gain `G` per inverted atom and the loss rate `κ` of the cavity. For nonnegative
initial values there is exactly one solution for `t ≥ 0`; it stays nonnegative, and
`N + n ≤ max (N₀ + n₀) (P / min Γ κ)`. `Threshold.lean` treats the long times.

## Physical assumptions
The rate equations are an input that describes the model. `Γ`, `G`, `κ` are positive, `P ≥ 0`.

## Main definitions
- `rateField`, `IsRateSolution`: solutions for `t ≥ 0`

## Main results
- `IsRateSolution.nonneg`, `IsRateSolution.add_le`
- `exists_isRateSolution`, `IsRateSolution.eqOn`: existence and uniqueness

## Not covered
Spontaneous emission into the laser mode, several modes, the finite life time of the lower level.

## References
- H. Haken, *Cooperative phenomena in systems far from thermal equilibrium and in nonphysical
  systems*, Rev. Mod. Phys. 47, 67 (1975)
-/

@[expose] public section

open Set PhysicsMath.Mathematics
open scoped NNReal

namespace PhysicsMath.Optics.Lasers

/-- The right-hand side of the rate equations for `c = (N, n)`. -/
def rateField (P Γ G κ : ℝ) (c : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![P - Γ * c 0 - G * c 0 * c 1, (G * c 0 - κ) * c 1]

/-- A solution of the rate equations for `t ≥ 0`: `c t 0` is the inversion, `c t 1` the number of
photons. -/
def IsRateSolution (P Γ G κ : ℝ) (c : ℝ → Fin 2 → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt c (rateField P Γ G κ (c t)) (Ici 0) t

variable {P Γ G κ t : ℝ} {c d : ℝ → Fin 2 → ℝ}

theorem contDiff_rateField (P Γ G κ : ℝ) : ContDiff ℝ 1 (rateField P Γ G κ) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [rateField] <;> fun_prop

private theorem isQuasipositive_rateField (hP : 0 ≤ P) :
    IsQuasipositive (rateField P Γ G κ) := by
  intro x _ s hs
  fin_cases s
  · change x 0 = 0 at hs
    simpa [rateField, hs] using hP
  · change x 1 = 0 at hs
    simp [rateField, hs]

/-- The inversion satisfies the first equation. -/
theorem IsRateSolution.hasDerivWithinAt_inversion (h : IsRateSolution P Γ G κ c) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => c t 0) (P - Γ * c t 0 - G * c t 0 * c t 1) (Ici 0) t :=
  hasDerivWithinAt_pi.1 (h t ht) 0

/-- The number of photons satisfies the second equation. -/
theorem IsRateSolution.hasDerivWithinAt_photons (h : IsRateSolution P Γ G κ c) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => c t 1) ((G * c t 0 - κ) * c t 1) (Ici 0) t :=
  hasDerivWithinAt_pi.1 (h t ht) 1

/-- **Inversion and photon number stay nonnegative.** -/
theorem IsRateSolution.nonneg (h : IsRateSolution P Γ G κ c) (hP : 0 ≤ P)
    (h0 : ∀ i, 0 ≤ c 0 i) (ht : 0 ≤ t) (i : Fin 2) : 0 ≤ c t i :=
  nonneg_of_quasipositive (contDiff_rateField P Γ G κ).locallyLipschitz
    (isQuasipositive_rateField hP) h h0 ht i

/-- A function that does not increase above the level `M` stays below it. -/
private theorem le_of_deriv_nonpos_above {f f' : ℝ → ℝ} {M : ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (h0 : f 0 ≤ M)
    (hneg : ∀ t, 0 ≤ t → M < f t → f' t ≤ 0) (ht : 0 ≤ t) : f t ≤ M := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / (1 + t) with hδ
  have hδ0 : 0 < δ := div_pos hε (by linarith)
  have hB : ∀ s : ℝ, HasDerivAt (fun s => M + δ * (1 + s)) δ s := fun s => by
    simpa using (((hasDerivAt_id s).const_add 1).const_mul δ).const_add M
  have := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t) (f := f) (f' := f')
    (B := fun s => M + δ * (1 + s)) (B' := fun _ => δ)
    (fun s hs => (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (hd s hs.1).mono (Ici_subset_Ici.2 hs.1))
    (by simpa using h0.trans (le_add_of_nonneg_right hδ0.le)) hB
    (fun s hs he => by
      refine (hneg s hs.1 ?_).trans_lt hδ0
      rw [he]
      exact lt_add_of_pos_right M (mul_pos hδ0 (by linarith [hs.1])))
    (right_mem_Icc.2 ht)
  rwa [hδ, div_mul_cancel₀ ε (by linarith : (1 : ℝ) + t ≠ 0)] at this

/-- **The solutions are bounded**: `N + n ≤ max (N₀ + n₀) (P / min Γ κ)`. -/
theorem IsRateSolution.add_le (h : IsRateSolution P Γ G κ c) (hP : 0 ≤ P) (hΓ : 0 < Γ)
    (hκ : 0 < κ) (h0 : ∀ i, 0 ≤ c 0 i) (ht : 0 ≤ t) :
    c t 0 + c t 1 ≤ max (c 0 0 + c 0 1) (P / min Γ κ) := by
  have hm : 0 < min Γ κ := lt_min hΓ hκ
  refine le_of_deriv_nonpos_above (f := fun t => c t 0 + c t 1)
    (f' := fun t => P - Γ * c t 0 - κ * c t 1)
    (fun s hs => ((h.hasDerivWithinAt_inversion hs).add
      (h.hasDerivWithinAt_photons hs)).congr_deriv (by ring))
    (le_max_left _ _) (fun s hs hlt => ?_) ht
  have hP' := (div_le_iff₀ hm).1 ((le_max_right (c 0 0 + c 0 1) _).trans hlt.le)
  have h1 := mul_le_mul_of_nonneg_right (min_le_left Γ κ) (h.nonneg hP h0 hs 0)
  have h2 := mul_le_mul_of_nonneg_right (min_le_right Γ κ) (h.nonneg hP h0 hs 1)
  linarith

/-- **For nonnegative initial values the rate equations have a solution for all `t ≥ 0`.** -/
theorem exists_isRateSolution (hP : 0 ≤ P) (hΓ : 0 < Γ) (G : ℝ) (hκ : 0 < κ)
    {c₀ : Fin 2 → ℝ} (h0 : ∀ i, 0 ≤ c₀ i) :
    ∃ c : ℝ → Fin 2 → ℝ, c 0 = c₀ ∧ IsRateSolution P Γ G κ c := by
  have hm : 0 < min Γ κ := lt_min hΓ hκ
  set M := max (c₀ 0 + c₀ 1) (P / min Γ κ) with hM
  have hM0 : 0 ≤ M := (add_nonneg (h0 0) (h0 1)).trans (le_max_left _ _)
  obtain ⟨L, hL⟩ := exists_lipschitzWith_comp_boxClip
    (contDiff_rateField P Γ G κ).locallyLipschitz hM0
  obtain ⟨Z, _, hZ0, hZ⟩ := exists_isTame_flow (P := Fin 2 → ℝ)
    (b := fun _ x => rateField P Γ G κ (boxClip M x)) (K := L)
    (hL.continuous.comp continuous_snd) fun _ => hL
  set c : ℝ → Fin 2 → ℝ := fun t => Z t c₀ with hc
  have hc0 : c 0 = c₀ := hZ0 c₀
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt c (rateField P Γ G κ (boxClip M (c t))) (Ici 0) t :=
    fun t _ => (hZ c₀ t).hasDerivWithinAt
  have hnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ c t i := fun t ht i =>
    nonneg_of_quasipositive hL.locallyLipschitz
      ((isQuasipositive_rateField hP).comp_boxClip hM0) hd (hc0 ▸ h0) ht i
  -- the clipped field does not let `N + n` grow above `M`, so the cut-off is never reached
  have hsum : ∀ t, 0 ≤ t → c t 0 + c t 1 ≤ M := fun t ht => by
    refine le_of_deriv_nonpos_above (f := fun t => c t 0 + c t 1)
      (f' := fun t => P - Γ * boxClip M (c t) 0 - κ * boxClip M (c t) 1)
      (fun s hs => ((hasDerivWithinAt_pi.1 (hd s hs) 0).add
        (hasDerivWithinAt_pi.1 (hd s hs) 1)).congr_deriv (by
          simp only [rateField, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring))
      (by rw [hc0]; exact le_max_left _ _) (fun s hs hlt => ?_) ht
    have hPM := (div_le_iff₀ hm).1 (le_max_right (c₀ 0 + c₀ 1) (P / min Γ κ))
    rw [← hM] at hPM
    have hb : ∀ i, boxClip M (c s) i = min (c s i) M := fun i => by
      rw [boxClip, max_eq_left (le_min (hnn s hs i) hM0)]
    have hab : M ≤ boxClip M (c s) 0 + boxClip M (c s) 1 := by
      have n0 := hnn s hs 0
      have n1 := hnn s hs 1
      rw [hb, hb]
      rcases le_total (c s 0) M with a | a <;> rcases le_total (c s 1) M with b | b <;>
        simp only [min_eq_left, min_eq_right, a, b] <;> linarith
    have h1 := mul_le_mul_of_nonneg_right (min_le_left Γ κ) (boxClip_nonneg M (c s) 0)
    have h2 := mul_le_mul_of_nonneg_right (min_le_right Γ κ) (boxClip_nonneg M (c s) 1)
    have h3 := mul_le_mul_of_nonneg_left hab hm.le
    rw [mul_add] at h3
    linarith [mul_comm M (min Γ κ)]
  refine ⟨c, hc0, fun t ht => ?_⟩
  have hclip : boxClip M (c t) = c t := by
    refine boxClip_eq_self (hnn t ht) fun i => ?_
    have n0 := hnn t ht 0
    have n1 := hnn t ht 1
    have := hsum t ht
    fin_cases i
    · change c t 0 ≤ M
      linarith
    · change c t 1 ≤ M
      linarith
  exact hclip ▸ hd t ht

/-- **The solution is unique**: two solutions with the same nonnegative initial values agree for
`t ≥ 0`. -/
theorem IsRateSolution.eqOn (hc : IsRateSolution P Γ G κ c) (hd : IsRateSolution P Γ G κ d)
    (hP : 0 ≤ P) (hΓ : 0 < Γ) (hκ : 0 < κ) (h0 : ∀ i, 0 ≤ c 0 i) (he : c 0 = d 0) :
    EqOn c d (Ici 0) := by
  intro T hT
  set M := max (c 0 0 + c 0 1) (P / min Γ κ) with hM
  have hd0 : ∀ i, 0 ≤ d 0 i := he ▸ h0
  have hM0 : 0 ≤ M := (add_nonneg (h0 0) (h0 1)).trans (le_max_left _ _)
  obtain ⟨L, hL⟩ := exists_lipschitzWith_comp_boxClip
    (contDiff_rateField P Γ G κ).locallyLipschitz hM0
  have key : ∀ e : ℝ → Fin 2 → ℝ, IsRateSolution P Γ G κ e → e 0 = c 0 →
      ∀ t ∈ Ico 0 T,
        HasDerivWithinAt e (rateField P Γ G κ (boxClip M (e t))) (Ici t) t := by
    intro e h he0 t ht
    have hn : ∀ i, 0 ≤ e 0 i := he0 ▸ h0
    have hs := h.add_le hP hΓ hκ hn ht.1
    rw [he0, ← hM] at hs
    have n0 := h.nonneg hP hn ht.1 0
    have n1 := h.nonneg hP hn ht.1 1
    have hclip : boxClip M (e t) = e t := by
      refine boxClip_eq_self (h.nonneg hP hn ht.1) fun i => ?_
      fin_cases i
      · change e t 0 ≤ M
        linarith
      · change e t 1 ≤ M
        linarith
    rw [hclip]
    exact (h t ht.1).mono (Ici_subset_Ici.2 ht.1)
  exact ODE_solution_unique (v := fun _ x => rateField P Γ G κ (boxClip M x)) (K := L)
    (fun _ => hL)
    (fun t ht => (hc t ht.1).continuousWithinAt.mono Icc_subset_Ici_self) (key c hc rfl)
    (fun t ht => (hd t ht.1).continuousWithinAt.mono Icc_subset_Ici_self) (key d hd he.symm)
    he ⟨hT, le_rfl⟩

end PhysicsMath.Optics.Lasers
