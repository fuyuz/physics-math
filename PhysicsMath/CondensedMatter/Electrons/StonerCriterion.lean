module

public import PhysicsMath.CondensedMatter.Electrons.StonerEnergy

/-!
# Stoner's criterion

At a fixed number `n_↑ + n_↓` of electrons, the state without magnetization, `μ_↑ = μ_↓ = ε_F`,
is a strict local minimum of Stoner's energy if `I g(ε_F)/2 < 1` and is not a local minimum if
`I g(ε_F)/2 > 1`: then the metal is a ferromagnet (**Stoner's criterion**).

Compare with a flat band (`HubbardModel/FlatBand/`), where the density of states at the Fermi
energy is infinite: there ferromagnetism at every `U > 0` is an exact statement about the ground
states, while the present one is a statement about an approximate energy.

In Landau's theory of Fermi liquids the same instability is `F₀ᵃ = -I g(ε_F)/2 → -1`, where the
susceptibility diverges (`FermiLiquids/Thermodynamics.lean`).

## Physical assumptions
- Those of `StonerEnergy.lean`.

## Main results
- `eventually_stonerEnergy_lt`: **stable if `I g(ε_F)/2 < 1`**
- `not_isLocalMinOn_stonerEnergy`: **unstable if `I g(ε_F)/2 > 1`**

## Not covered
The size of the magnetization above the threshold, the transition at it, positive temperatures,
spin waves, correlations (which reduce the tendency to ferromagnetism).

## References
- E. C. Stoner, *Collective electron ferromagnetism*, Proc. R. Soc. Lond. A **165**, 372 (1938)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 32
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Electrons

open MeasureTheory Set Filter
open PhysicsMath.Mathematics
open scoped Topology

variable {g : ℝ → ℝ} {εF I : ℝ}

/-- **Stoner's criterion, stability**: if `I g(ε_F)/2 < 1`, the state without magnetization has
strictly less energy than all others nearby with the same number of electrons. -/
theorem eventually_stonerEnergy_lt (hg : IsDensityOfStates g) (hc : ContinuousAt g εF)
    (hpos : 0 < g εF) (hI : I * g εF / 2 < 1) :
    ∀ᶠ p in 𝓝[fixedNumber g εF \ {(εF, εF)}] (εF, εF),
      stonerEnergy g I (εF, εF) < stonerEnergy g I p := by
  obtain ⟨r, lo, hi, w, hk⟩ := exists_fermiWindow_stable hc hpos hI
  filter_upwards [nhdsWithin_le_nhds w.prod_mem_nhds, self_mem_nhdsWithin] with p hp hmem
  obtain ⟨hmem, hne⟩ := hmem
  have h := w.le_stonerEnergy_sub (I := I) hg.toIsCutoffGrowth hmem hp.1 hp.2
  have hδ : statesBelow g p.1 - statesBelow g εF ≠ 0 := by
    intro h0
    have ha := (w.abs_states_bounds hg.toIsCutoffGrowth w.center_mem hp.1).1
    have hb := (w.abs_states_bounds hg.toIsCutoffGrowth w.center_mem hp.2).1
    have h0' : statesBelow g p.2 - statesBelow g εF = 0 := by
      rw [mem_fixedNumber_iff] at hmem
      linarith
    rw [h0, abs_zero] at ha
    rw [h0', abs_zero] at hb
    have zero : ∀ x : ℝ, lo * |x - εF| ≤ 0 → x = εF := fun x hx =>
      sub_eq_zero.1 (abs_nonpos_iff.1 (nonpos_of_mul_nonpos_right hx w.lo_pos))
    exact hne (Prod.ext (zero _ ha) (zero _ hb))
  have := mul_pos hk (pow_two_pos_of_ne_zero hδ)
  linarith

/-- Fillings with the same number of electrons and `μ_↑ = a > ε_F` close to `ε_F`. -/
private theorem FermiWindow.exists_mem_fixedNumber {r lo hi t : ℝ} (w : FermiWindow g εF r lo hi)
    (hg : IsCutoffGrowth g) (ht : 0 < t) (htr : hi * t ≤ lo * r) :
    ∃ b ∈ Icc (εF - r) εF, (εF + t, b) ∈ fixedNumber g εF := by
  have hr := w.pos
  have hhi : 0 < hi := w.lo_pos.trans_le w.lo_le_hi
  have htr' : t ≤ r :=
    le_of_mul_le_mul_left (htr.trans (mul_le_mul_of_nonneg_right w.lo_le_hi hr.le)) hhi
  have ha : εF + t ∈ Icc (εF - r) (εF + r) := ⟨by linarith, by linarith⟩
  have hl : εF - r ∈ Icc (εF - r) (εF + r) := ⟨le_rfl, by linarith⟩
  have h1 := w.states_bounds hg w.center_mem ha (by linarith)
  have h2 := w.states_bounds hg hl w.center_mem (by linarith)
  rw [add_sub_cancel_left] at h1
  rw [sub_sub_cancel] at h2
  have hcont : Continuous (statesBelow g) := hg.continuous_integral_Iic
  have hmem : 2 * statesBelow g εF - statesBelow g (εF + t)
      ∈ Icc (statesBelow g (εF - r)) (statesBelow g εF) := by
    have h3 : 0 ≤ lo * t := mul_nonneg w.lo_pos.le ht.le
    exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1]⟩
  obtain ⟨b, hb, he⟩ := intermediate_value_Icc (by linarith : εF - r ≤ εF) hcont.continuousOn
    hmem
  refine ⟨b, hb, ?_⟩
  rw [mem_fixedNumber_iff, he]
  ring

/-- **Stoner's criterion, instability**: if `I g(ε_F)/2 > 1`, the state without magnetization is
not a local minimum of the energy at fixed number of electrons. -/
theorem not_isLocalMinOn_stonerEnergy (hg : IsDensityOfStates g) (hc : ContinuousAt g εF)
    (hI : 1 < I * g εF / 2) :
    ¬IsLocalMinOn (stonerEnergy g I) (fixedNumber g εF) (εF, εF) := by
  intro hmin
  have hpos : 0 < g εF := by
    refine (hg.nonneg εF).lt_of_ne' fun h => ?_
    rw [h, mul_zero, zero_div] at hI
    exact not_lt.2 zero_le_one hI
  -- a window in which the upper bound of the excess energy is negative
  obtain ⟨r, lo, hi, w, hk⟩ : ∃ r lo hi, FermiWindow g εF r lo hi
      ∧ 0 < I / 4 - hi / (2 * lo ^ 2) := by
    refine exists_fermiWindow_pos hc hpos (φ := fun p => I / 4 - p.2 / (2 * p.1 ^ 2)) ?_ ?_
    · have : 2 * g εF ^ 2 ≠ 0 := by positivity
      fun_prop (disch := assumption)
    · have e : I / 4 - g εF / (2 * g εF ^ 2) = (I * g εF / 2 - 1) / (2 * g εF) := by
        field_simp
        ring
      rw [e]
      exact div_pos (sub_pos.2 hI) (by positivity)
  have hhi : 0 < hi := w.lo_pos.trans_le w.lo_le_hi
  have hcg := hg.toIsCutoffGrowth
  obtain ⟨s, hs, near⟩ := Metric.mem_nhdsWithin_iff.1 hmin
  -- a small step
  set t := min (min (lo * r / hi) (s / 2 * lo / hi)) (s / 2) with ht
  have hr := w.pos
  have hlo := w.lo_pos
  have ht0 : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (half_pos hs)
  have htr : hi * t ≤ lo * r := by
    rw [mul_comm, ← le_div_iff₀ hhi]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hts : hi * t ≤ s / 2 * lo := by
    rw [mul_comm, ← le_div_iff₀ hhi]
    exact (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨b, hb, hmem⟩ := w.exists_mem_fixedNumber hcg ht0 htr
  have htr' : t ≤ r :=
    le_of_mul_le_mul_left (htr.trans (mul_le_mul_of_nonneg_right w.lo_le_hi hr.le)) hhi
  have ha : εF + t ∈ Icc (εF - r) (εF + r) := ⟨by linarith, by linarith⟩
  have hb' : b ∈ Icc (εF - r) (εF + r) := ⟨hb.1, by linarith [hb.2]⟩
  set δ := statesBelow g (εF + t) - statesBelow g εF with hδ
  have hδt := w.states_bounds hcg w.center_mem ha (by linarith)
  rw [add_sub_cancel_left, ← hδ] at hδt
  have hδ0 : 0 < δ := (mul_pos hlo ht0).trans_le hδt.1
  have hbδ : statesBelow g b - statesBelow g εF = -δ := by
    rw [mem_fixedNumber_iff] at hmem
    linarith
  -- the other chemical potential stays close
  have hbs : lo * |b - εF| ≤ hi * t := by
    have h := (w.abs_states_bounds hcg w.center_mem hb').1
    rw [hbδ, abs_neg, abs_of_pos hδ0] at h
    exact h.trans hδt.2
  have hdist : (εF + t, b) ∈ Metric.ball (εF, εF) s := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht0]
      exact (min_le_right _ _).trans_lt (half_lt_self hs)
    · rw [Real.dist_eq]
      exact (le_of_mul_le_mul_left (hbs.trans (hts.trans_eq (mul_comm _ _))) hlo).trans_lt
        (half_lt_self hs)
  have hE : stonerEnergy g I (εF, εF) ≤ stonerEnergy g I (εF + t, b) := near ⟨hdist, hmem⟩
  -- the excess energy is negative
  have hA := w.excess_le_sq hcg w.center_mem ha
  have hB := w.excess_le_sq hcg w.center_mem hb'
  rw [← hδ] at hA
  rw [hbδ, neg_sq] at hB
  have h := stonerEnergy_sub (I := I) hcg hmem
  dsimp only at h
  rw [← hδ] at h
  have := mul_pos hk (pow_pos hδ0 2)
  linarith

end PhysicsMath.CondensedMatter.Electrons
