module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import PhysicsMath.Mathematics.BoundedHalfLineSolution

/-!
# Diffusion of spins: the model of Valet and Fert

Each spin channel `s = ↑, ↓` has a conductivity `σ_s` and an electrochemical potential `μ_s` that
depends on one coordinate. Ohm's law gives the current `j_s = σ_s μ_s'` (units and the sign of the
charge absorbed in `μ`), and spin flips move current from one channel to the other at a rate
proportional to the difference `Δμ = μ_↑ - μ_↓`:
`j_↑' = -j_↓' = σ_↑ σ_↓ Δμ/((σ_↑ + σ_↓) λ²)`.

A ferromagnet (`x < 0`) with `σ_↑ = σ_F (1 + β)/2`, `σ_↓ = σ_F (1 - β)/2` and the spin diffusion
length `λ_F` touches a normal metal (`x > 0`) with `σ_↑ = σ_↓ = σ_N/2` and `λ_N`.

## Physical assumptions
- Two channels with Ohm's law and relaxation of the difference of their potentials (the diffusive
  limit of the Boltzmann equation, an approximation). The conductivities, `β` and the lengths are
  inputs that describe the metals.
- No resistance and no flips of the spin at the interface: the potentials and the currents of each
  channel are continuous.
- `Δμ` stays bounded far from the interface.

## Main results
- `IsSpinChannels.hasDerivAt_spinSplitting`: `Δμ'' = Δμ/λ²`
- `IsSpinChannels.spinSplitting_eq_of_bounded`: bounded solutions on a half line decay with `λ`
- `IsSpinJunction.current_polarization`: at the interface the current has the polarization
  `β/(1 + r_N/r_F)`, `r_N = λ_N/σ_N`, `r_F = λ_F/(σ_F (1 - β²))`
- `tendsto_polarization_atTop`: it vanishes for `r_N → ∞` (a semiconductor; Schmidt and others)
- `isSpinJunction_solution`: the junction has a solution for every total current

## References
- T. Valet, A. Fert, *Theory of the perpendicular magnetoresistance in magnetic multilayers*, Phys.
  Rev. B **48**, 7099 (1993), doi 10.1103/PhysRevB.48.7099
- G. Schmidt, D. Ferrand, L. W. Molenkamp, A. T. Filip, B. J. van Wees, *Fundamental obstacle for
  electrical spin injection from a ferromagnetic metal into a diffusive semiconductor*, Phys. Rev. B
  **62**, R4790 (2000), doi 10.1103/PhysRevB.62.R4790
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.Spintronics

variable {σu σd lam J σF σN β lamF lamN x : ℝ} {μu μd ju jd : ℝ → ℝ}

/-- The two channels of spin on the set `s`: Ohm's law in each channel, and relaxation of the
difference of the potentials over the length `lam`. -/
structure IsSpinChannels (σu σd lam : ℝ) (s : Set ℝ) (μu μd ju jd : ℝ → ℝ) : Prop where
  ohm_up : ∀ x ∈ s, HasDerivAt μu (ju x / σu) x
  ohm_down : ∀ x ∈ s, HasDerivAt μd (jd x / σd) x
  relax_up : ∀ x ∈ s, HasDerivAt ju (σu * σd / ((σu + σd) * lam ^ 2) * (μu x - μd x)) x
  relax_down : ∀ x ∈ s, HasDerivAt jd (-(σu * σd / ((σu + σd) * lam ^ 2) * (μu x - μd x))) x

namespace IsSpinChannels

variable {s : Set ℝ}

/-- The total current does not change. -/
theorem hasDerivAt_total (h : IsSpinChannels σu σd lam s μu μd ju jd) (hx : x ∈ s) :
    HasDerivAt (fun x => ju x + jd x) 0 x :=
  ((h.relax_up x hx).add (h.relax_down x hx)).congr_deriv (add_neg_cancel _)

/-- **The equation of spin diffusion**: `Δμ' = j_↑/σ_↑ - j_↓/σ_↓` and `Δμ'' = Δμ/λ²`. -/
theorem hasDerivAt_spinSplitting (h : IsSpinChannels σu σd lam s μu μd ju jd) (hu : 0 < σu)
    (hd : 0 < σd) (hx : x ∈ s) :
    HasDerivAt (fun x => μu x - μd x) (ju x / σu - jd x / σd) x ∧
      HasDerivAt (fun x => ju x / σu - jd x / σd) ((μu x - μd x) / lam ^ 2) x := by
  refine ⟨(h.ohm_up x hx).sub (h.ohm_down x hx),
    (((h.relax_up x hx).div_const σu).sub ((h.relax_down x hx).div_const σd)).congr_deriv ?_⟩
  have := hu.ne'
  have := hd.ne'
  have := (add_pos hu hd).ne'
  rcases eq_or_ne lam 0 with rfl | hl
  · simp
  field_simp
  ring

/-- **A bounded solution on a half line** that leaves the point `0` in the direction `ε = ±1`
decays over the length `λ`, and at `0` the slope is fixed by the value. -/
theorem spinSplitting_eq_of_bounded {ε M : ℝ} (hε : ε = 1 ∨ ε = -1) (hu : 0 < σu) (hd : 0 < σd)
    (hl : 0 < lam) (h : IsSpinChannels σu σd lam {x | 0 < ε * x} μu μd ju jd)
    (hcμ : ContinuousOn (fun x => μu x - μd x) {x | 0 ≤ ε * x})
    (hcj : ContinuousOn (fun x => ju x / σu - jd x / σd) {x | 0 ≤ ε * x})
    (hM : ∀ x, 0 ≤ ε * x → |μu x - μd x| ≤ M) :
    (∀ x, 0 ≤ ε * x → μu x - μd x = (μu 0 - μd 0) * exp (-(ε * x) / lam)) ∧
      ju 0 / σu - jd 0 / σd = -(ε * (μu 0 - μd 0) / lam) := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  set c := ε * lam with hc
  have hcε : ∀ t : ℝ, ε * (c * t) = lam * t := fun t => by
    rw [hc]
    linear_combination lam * t * hε2
  have hmaps : MapsTo (fun t : ℝ => c * t) (Ici 0) {x | 0 ≤ ε * x} := fun t ht => by
    rw [mem_ofPred_eq, hcε]
    exact mul_nonneg hl.le ht
  have hmem : ∀ t : ℝ, 0 < t → c * t ∈ {x | 0 < ε * x} := fun t ht => by
    rw [mem_ofPred_eq, hcε]
    exact mul_pos hl ht
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c * t) c t := fun t => by
    simpa using (hasDerivAt_id t).const_mul c
  have hcont : Continuous fun t : ℝ => c * t := continuous_const.mul continuous_id
  have key := eq_mul_exp_of_bounded (c := 0) (M := M)
    (u := fun t => μu (c * t) - μd (c * t))
    (u' := fun t => c * (ju (c * t) / σu - jd (c * t) / σd))
    (hcμ.comp hcont.continuousOn hmaps)
    (continuousOn_const.mul (hcj.comp hcont.continuousOn hmaps))
    (fun t ht => ((h.hasDerivAt_spinSplitting hu hd (hmem t ht)).1.comp t (hline t)).congr_deriv
      (mul_comm _ _))
    (fun t ht => by
      refine (((h.hasDerivAt_spinSplitting hu hd (hmem t ht)).2.comp t (hline t)).const_mul
        c).congr_deriv ?_
      have hc2 : c * c = lam ^ 2 := by
        rw [hc]
        linear_combination lam ^ 2 * hε2
      rw [zero_mul, sub_zero]
      have := hl.ne'
      field_simp
      linear_combination (μu (c * t) - μd (c * t)) * hc2)
    (fun t ht => hM _ (hmaps ht))
  have hroot : decayRoot 0 = -1 := by
    rw [decayRoot, show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
    norm_num
  simp only [hroot, mul_zero] at key
  obtain ⟨k1, k2⟩ := key
  constructor
  · intro x hx
    have e : c * (ε * x / lam) = x := by
      rw [hc, mul_assoc, mul_div_cancel₀ _ hl.ne', ← mul_assoc, hε2, one_mul]
    have h := k1 (ε * x / lam) (div_nonneg hx hl.le)
    rw [e] at h
    rw [h, neg_one_mul, neg_div]
  · rw [neg_one_mul, hc] at k2
    generalize ju 0 / σu - jd 0 / σd = X at k2 ⊢
    rw [← neg_div, eq_div_iff hl.ne']
    linear_combination ε * k2 - X * lam * hε2

end IsSpinChannels

/-- A ferromagnet on `x < 0` and a normal metal on `x > 0`, in contact at `x = 0`. The functions
with the letter `N` describe the normal metal. -/
structure IsSpinJunction (σF σN β lamF lamN J : ℝ) (μu μd ju jd μuN μdN juN jdN : ℝ → ℝ) :
    Prop where
  ferromagnet : IsSpinChannels (σF * (1 + β) / 2) (σF * (1 - β) / 2) lamF (Iio 0) μu μd ju jd
  normal : IsSpinChannels (σN / 2) (σN / 2) lamN (Ioi 0) μuN μdN juN jdN
  continuousOn_ferromagnet : ContinuousOn μu (Iic 0) ∧ ContinuousOn μd (Iic 0) ∧
    ContinuousOn ju (Iic 0) ∧ ContinuousOn jd (Iic 0)
  continuousOn_normal : ContinuousOn μuN (Ici 0) ∧ ContinuousOn μdN (Ici 0) ∧
    ContinuousOn juN (Ici 0) ∧ ContinuousOn jdN (Ici 0)
  /-- The potentials and the currents of each channel are continuous at the interface. -/
  interface : μu 0 = μuN 0 ∧ μd 0 = μdN 0 ∧ ju 0 = juN 0 ∧ jd 0 = jdN 0
  /-- `J` is the total current at the interface. -/
  total : juN 0 + jdN 0 = J
  bounded : ∃ M, (∀ x ≤ 0, |μu x - μd x| ≤ M) ∧ ∀ x ≥ 0, |μuN x - μdN x| ≤ M

/-- The polarization `β/(1 + r_N/r_F)` of the current at the interface, with `r_N = λ_N/σ_N` and
`r_F = λ_F/(σ_F (1 - β²))`. -/
noncomputable def injectedPolarization (β rN rF : ℝ) : ℝ := β / (1 + rN / rF)

/-- **The spin polarization of the current that enters the normal metal.** -/
theorem IsSpinJunction.current_polarization {μuN μdN juN jdN : ℝ → ℝ}
    (h : IsSpinJunction σF σN β lamF lamN J μu μd ju jd μuN μdN juN jdN) (hσF : 0 < σF)
    (hσN : 0 < σN) (hβ : |β| < 1) (hlF : 0 < lamF) (hlN : 0 < lamN) (hJ : J ≠ 0) :
    (juN 0 - jdN 0) / J
      = injectedPolarization β (lamN / σN) (lamF / (σF * (1 - β ^ 2))) := by
  obtain ⟨hβ1, hβ2⟩ := abs_lt.1 hβ
  have hp : 0 < 1 + β := by linarith
  have hm : 0 < 1 - β := by linarith
  obtain ⟨M, hMF, hMN⟩ := h.bounded
  obtain ⟨cF1, cF2, cF3, cF4⟩ := h.continuousOn_ferromagnet
  obtain ⟨cN1, cN2, cN3, cN4⟩ := h.continuousOn_normal
  obtain ⟨i1, i2, i3, i4⟩ := h.interface
  have hN : {x : ℝ | 0 < 1 * x} = Ioi 0 := by ext; simp
  have hN' : {x : ℝ | 0 ≤ 1 * x} = Ici 0 := by ext; simp
  have hF : {x : ℝ | 0 < -1 * x} = Iio 0 := by ext; simp
  have hF' : {x : ℝ | 0 ≤ -1 * x} = Iic 0 := by ext; simp
  have kN := (IsSpinChannels.spinSplitting_eq_of_bounded (ε := 1) (M := M) (Or.inl rfl)
    (by positivity) (by positivity) hlN (hN ▸ h.normal) (hN' ▸ cN1.sub cN2)
    (hN' ▸ (cN3.div_const _).sub (cN4.div_const _)) (fun x hx => hMN x (by simpa using hx))).2
  have kF := (IsSpinChannels.spinSplitting_eq_of_bounded (ε := -1) (M := M) (Or.inr rfl)
    (by positivity) (by positivity) hlF (hF ▸ h.ferromagnet) (hF' ▸ cF1.sub cF2)
    (hF' ▸ (cF3.div_const _).sub (cF4.div_const _)) (fun x hx => hMF x (by
      rw [neg_one_mul, neg_nonneg] at hx
      exact hx))).2
  rw [i1, i2, i3, i4] at kF
  have htot := h.total
  have h2 : 0 < 1 - β ^ 2 := by nlinarith
  rw [injectedPolarization]
  set D := μuN 0 - μdN 0 with hD
  have hjd : jdN 0 = J - juN 0 := by linear_combination htot
  rw [hjd] at kN kF ⊢
  have hσF' := hσF.ne'
  have hσN' := hσN.ne'
  have hlF' := hlF.ne'
  have hlN' := hlN.ne'
  have hp' := hp.ne'
  have hm' := hm.ne'
  have h2' := h2.ne'
  have eN : 2 * juN 0 - J = -(σN * D / (2 * lamN)) := by
    field_simp at kN ⊢
    linear_combination kN
  have eF : 2 * juN 0 - J = β * J + σF * (1 - β ^ 2) * D / (2 * lamF) := by
    field_simp at kF ⊢
    linear_combination kF
  have e : juN 0 - (J - juN 0) = 2 * juN 0 - J := by ring
  have hden : 0 < lamF * σN + lamN * σF * (1 - β ^ 2) := by positivity
  have hDv : D * (lamF * σN + lamN * σF * (1 - β ^ 2)) = -(2 * β * J * lamF * lamN) := by
    have h := eN.symm.trans eF
    field_simp at h
    linear_combination -h
  have hr : 1 + lamN / σN / (lamF / (σF * (1 - β ^ 2)))
      = (lamF * σN + lamN * σF * (1 - β ^ 2)) / (lamF * σN) := by
    field_simp
  rw [e, eN, hr]
  have hden' := hden.ne'
  field_simp
  linear_combination -hDv

/-- **The conductivity mismatch**: the polarization vanishes for a large `r_N`. -/
theorem tendsto_polarization_atTop (β : ℝ) {rF : ℝ} (hrF : 0 < rF) :
    Tendsto (fun rN => injectedPolarization β rN rF) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_left _ 1 (tendsto_id.atTop_div_const hrF))

private theorem hasDerivAt_expScaled (D k x : ℝ) :
    HasDerivAt (fun x => D * exp (k * x)) (k * (D * exp (k * x))) x := by
  refine (((hasDerivAt_id x).const_mul k).exp.const_mul D).congr_deriv ?_
  simp only [id, mul_one]
  ring

/-- The explicit solution on one side: `Δμ = D e^{kx}` with `k = ±1/λ`. -/
private theorem isSpinChannels_exp {k : ℝ} (hu : 0 < σu) (hd : 0 < σd) (hk : k ^ 2 = (lam ^ 2)⁻¹)
    (J D C : ℝ) (s : Set ℝ) :
    IsSpinChannels σu σd lam s
      (fun x => J * x / (σu + σd) + C + σd / (σu + σd) * (D * exp (k * x)))
      (fun x => J * x / (σu + σd) + C - σu / (σu + σd) * (D * exp (k * x)))
      (fun x => σu * J / (σu + σd) + σu * σd / (σu + σd) * (k * (D * exp (k * x))))
      (fun x => σd * J / (σu + σd) - σu * σd / (σu + σd) * (k * (D * exp (k * x)))) := by
  have hs := (add_pos hu hd).ne'
  have hu' := hu.ne'
  have hd' := hd.ne'
  have hlin : ∀ x : ℝ, HasDerivAt (fun x => J * x / (σu + σd) + C) (J / (σu + σd)) x :=
    fun x => by
      simpa using (((hasDerivAt_id x).const_mul J).div_const (σu + σd)).add_const C
  have hdiff : ∀ x : ℝ, J * x / (σu + σd) + C + σd / (σu + σd) * (D * exp (k * x))
      - (J * x / (σu + σd) + C - σu / (σu + σd) * (D * exp (k * x))) = D * exp (k * x) :=
    fun x => by
      field_simp
      ring
  have hsrc : ∀ x : ℝ, σu * σd / (σu + σd) * (k * (k * (D * exp (k * x))))
      = σu * σd / ((σu + σd) * lam ^ 2) * (D * exp (k * x)) := fun x => by
    rw [← mul_assoc k, ← sq, hk, ← div_div]
    ring
  refine ⟨fun x _ => ?_, fun x _ => ?_, fun x _ => ?_, fun x _ => ?_⟩
  · refine ((hlin x).add ((hasDerivAt_expScaled D k x).const_mul _)).congr_deriv ?_
    field_simp
  · refine ((hlin x).sub ((hasDerivAt_expScaled D k x).const_mul _)).congr_deriv ?_
    field_simp
  · refine (((hasDerivAt_expScaled D k x).const_mul k).const_mul _ |>.const_add _).congr_deriv ?_
    rw [hdiff, hsrc]
  · refine (((hasDerivAt_expScaled D k x).const_mul k).const_mul _ |>.const_sub _).congr_deriv ?_
    rw [hdiff, hsrc]

/-- **The junction has a solution** for every total current `J`. -/
theorem isSpinJunction_solution (hσF : 0 < σF) (hσN : 0 < σN) (hβ : |β| < 1) (hlF : 0 < lamF)
    (hlN : 0 < lamN) (J : ℝ) :
    ∃ μu μd ju jd μuN μdN juN jdN : ℝ → ℝ,
      IsSpinJunction σF σN β lamF lamN J μu μd ju jd μuN μdN juN jdN := by
  obtain ⟨hβ1, hβ2⟩ := abs_lt.1 hβ
  have hp : 0 < 1 + β := by linarith
  have hm : 0 < 1 - β := by linarith
  have h2 : 0 < 1 - β ^ 2 := by nlinarith
  have hden : lamF * σN + lamN * σF * (1 - β ^ 2) ≠ 0 := by positivity
  set D := -(2 * β * J * lamF * lamN) / (lamF * σN + lamN * σF * (1 - β ^ 2)) with hD
  have hsF : σF * (1 + β) / 2 + σF * (1 - β) / 2 = σF := by ring
  have hsN : σN / 2 + σN / 2 = σN := add_halves σN
  have hF := isSpinChannels_exp (σu := σF * (1 + β) / 2) (σd := σF * (1 - β) / 2)
    (lam := lamF) (k := lamF⁻¹) (by positivity) (by positivity) (inv_pow _ _) J D (D * β / 2)
    (Iio 0)
  have hN := isSpinChannels_exp (σu := σN / 2) (σd := σN / 2) (lam := lamN) (k := -lamN⁻¹)
    (by positivity) (by positivity) (by rw [neg_sq, inv_pow]) J D 0 (Ioi 0)
  refine ⟨_, _, _, _, _, _, _, _, hF, hN, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ?_, |D|, fun x hx => ?_, fun x hx => ?_⟩
  iterate 8 exact (by fun_prop : Continuous _).continuousOn
  · simp only [hsF, hsN, mul_zero, zero_div, zero_add, exp_zero, mul_one]
    have := hσF.ne'
    have := hσN.ne'
    field_simp
    ring
  · simp only [hsF, hsN, mul_zero, zero_div, zero_add, exp_zero, mul_one]
    have := hσF.ne'
    have := hσN.ne'
    field_simp
    ring
  · simp only [hsF, hsN, mul_zero, exp_zero, mul_one]
    have := hσF.ne'
    have := hσN.ne'
    have := hlF.ne'
    have := hlN.ne'
    rw [hD]
    field_simp
    ring
  · simp only [hsF, hsN, mul_zero, exp_zero, mul_one]
    have := hσF.ne'
    have := hσN.ne'
    have := hlF.ne'
    have := hlN.ne'
    rw [hD]
    field_simp
    ring
  · simp only [hsN, mul_zero, exp_zero, mul_one]
    have := hσN.ne'
    field_simp
    ring
  · have e : (J * x / (σF * (1 + β) / 2 + σF * (1 - β) / 2) + D * β / 2
          + σF * (1 - β) / 2 / (σF * (1 + β) / 2 + σF * (1 - β) / 2) * (D * exp (lamF⁻¹ * x)))
        - (J * x / (σF * (1 + β) / 2 + σF * (1 - β) / 2) + D * β / 2
          - σF * (1 + β) / 2 / (σF * (1 + β) / 2 + σF * (1 - β) / 2) * (D * exp (lamF⁻¹ * x)))
        = D * exp (lamF⁻¹ * x) := by
      rw [hsF]
      have := hσF.ne'
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hlF.le) hx))
  · have e : (J * x / (σN / 2 + σN / 2) + 0 + σN / 2 / (σN / 2 + σN / 2)
          * (D * exp (-lamN⁻¹ * x)))
        - (J * x / (σN / 2 + σN / 2) + 0 - σN / 2 / (σN / 2 + σN / 2)
          * (D * exp (-lamN⁻¹ * x))) = D * exp (-lamN⁻¹ * x) := by
      rw [hsN]
      have := hσN.ne'
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (inv_nonneg.2 hlN.le)) hx))

end PhysicsMath.CondensedMatter.Spintronics
