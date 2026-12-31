module

public import PhysicsMath.StatisticalMechanics.SelfOrganization.AmplitudeEquations.Hexagons

/-!
# Stability of hexagons

For the amplitude equations of `Hexagons`: hexagons, three equal amplitudes `H`, exist from
`μ = -a²/(4(1+2g))` on, below the threshold `μ = 0`, and the larger one is stable exactly for
`-a²/(4(1+2g)) < μ < a²(g+2)/(g-1)²`. Above `μ = a²/(g-1)²` rolls are stable too: hysteresis.

## Physical assumptions
None. Stability is that of the **linearized** equation, up to the shifts of the pattern.

## Main definitions
- `largerHexagon`

## Main results
- `isStationary_hexagon_iff`, `exists_hexagon_iff`, `hexagon_eigenvalue_iff`,
  `largerHexagon_stable_iff`
- `rolls_and_hexagons_stable`, `zero_stable`

## Not covered
The stationary solutions with unequal amplitudes.

## References
- S. Ciliberto, P. Coullet, J. Lega, E. Pampaloni, C. Perez-Garcia, *Defects in roll-hexagon
  competition*, Phys. Rev. Lett. **65**, 2370 (1990), doi 10.1103/PhysRevLett.65.2370
-/

@[expose] public section

open Complex Filter Set
open scoped ComplexConjugate Topology

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

variable {μ a g H lam : ℝ} {w : Fin 3 → ℂ}

/-! ### Hexagons -/

/-- **The hexagons** `(H, H, H)` are stationary exactly if `H = 0` or
`μ + a H = (1 + 2g) H²`. -/
theorem isStationary_hexagon_iff :
    (∀ i, hexagonRate μ a g (fun _ => (H : ℂ)) i = 0)
      ↔ H = 0 ∨ μ + a * H = (1 + 2 * g) * H ^ 2 := by
  have e : ∀ i, hexagonRate μ a g (fun _ => (H : ℂ)) i
      = ((H * (μ + a * H - (1 + 2 * g) * H ^ 2) : ℝ) : ℂ) := fun i => by
    simp only [hexagonRate, conj_ofReal, normSq_ofReal]
    push_cast
    ring
  simp only [e, ofReal_eq_zero, forall_const, mul_eq_zero, sub_eq_zero]

/-- The larger root `H` of `μ + a H = (1 + 2g) H²`. -/
noncomputable def largerHexagon (μ a g : ℝ) : ℝ :=
  (a + √(a ^ 2 + 4 * (1 + 2 * g) * μ)) / (2 * (1 + 2 * g))

private theorem largerHexagon_spec (hg : 0 < 1 + 2 * g) (hμ : -(a ^ 2 / (4 * (1 + 2 * g))) ≤ μ) :
    μ + a * largerHexagon μ a g = (1 + 2 * g) * largerHexagon μ a g ^ 2 ∧
      2 * (1 + 2 * g) * largerHexagon μ a g - a = √(a ^ 2 + 4 * (1 + 2 * g) * μ) ∧
      0 ≤ a ^ 2 + 4 * (1 + 2 * g) * μ := by
  have d : 0 ≤ a ^ 2 + 4 * (1 + 2 * g) * μ := by
    have h := mul_le_mul_of_nonneg_left hμ (show 0 ≤ 4 * (1 + 2 * g) by positivity)
    rw [mul_neg, mul_div_cancel₀ _ (show 4 * (1 + 2 * g) ≠ 0 by positivity)] at h
    linarith
  have s := Real.sq_sqrt d
  have e : 2 * (1 + 2 * g) * largerHexagon μ a g - a = √(a ^ 2 + 4 * (1 + 2 * g) * μ) := by
    rw [largerHexagon, mul_div_cancel₀ _ (by positivity)]
    ring
  refine ⟨?_, e, d⟩
  rw [← e] at s
  refine mul_left_cancel₀ (show 4 * (1 + 2 * g) ≠ 0 by positivity) ?_
  linear_combination -s

/-- **Hexagons exist exactly for `μ ≥ -a²/(4(1 + 2g))`**, so already below the threshold
`μ = 0`. -/
theorem exists_hexagon_iff (ha : 0 < a) (hg : 0 < 1 + 2 * g) :
    (∃ H : ℝ, H ≠ 0 ∧ ∀ i, hexagonRate μ a g (fun _ => (H : ℂ)) i = 0)
      ↔ -(a ^ 2 / (4 * (1 + 2 * g))) ≤ μ := by
  simp only [isStationary_hexagon_iff]
  constructor
  · rintro ⟨H, h0, h⟩
    have h := h.resolve_left h0
    rw [neg_le, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * (1 + 2 * g) * H - a)]
  · intro h
    obtain ⟨e, d, -⟩ := largerHexagon_spec hg h
    refine ⟨largerHexagon μ a g, ?_, Or.inr e⟩
    have := Real.sqrt_nonneg (a ^ 2 + 4 * (1 + 2 * g) * μ)
    intro h0
    rw [h0, mul_zero] at d
    linarith

private theorem hexagon_eigen_iff (hH : μ + a * H = (1 + 2 * g) * H ^ 2) (w : Fin 3 → ℂ) :
    hexagonLinearization μ a g (fun _ => (H : ℂ)) w = (fun i => (lam : ℂ) * w i) ↔
      ∀ i, (-(a * H) - 2 * H ^ 2) * (w i).re
          + (a * H - 2 * g * H ^ 2) * ((w (i + 1)).re + (w (i + 2)).re) = lam * (w i).re ∧
        -(a * H) * ((w i).im + (w (i + 1)).im + (w (i + 2)).im) = lam * (w i).im := by
  rw [hexagonLinearization_eigen_iff_real (fun _ => H) w]
  refine forall_congr' fun i => and_congr (Eq.congr ?_ rfl) (Eq.congr ?_ rfl)
  · linear_combination (w i).re * hH
  · linear_combination (w i).im * hH

private theorem sum_shift (f : Fin 3 → ℝ) (i : Fin 3) :
    f i + f (i + 1) + f (i + 2) = ∑ j, f j := by
  rw [Fin.sum_univ_three]
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (1 : Fin 3) + 2 = 0 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  have e4 : (2 : Fin 3) + 2 = 1 := rfl
  fin_cases i <;> simp [e1, e2, e3, e4] <;> ring

private theorem hexagon_modes {w : Fin 3 → ℂ} (hH : μ + a * H = (1 + 2 * g) * H ^ 2)
    (hw : hexagonLinearization μ a g (fun _ => (H : ℂ)) w = fun i => (lam : ℂ) * w i)
    (h1 : lam ≠ a * H - 2 * (1 + 2 * g) * H ^ 2) (h2 : lam ≠ 2 * (g - 1) * H ^ 2 - 2 * a * H)
    (h3 : lam ≠ -(3 * a * H)) :
    (∀ i, (w i).re = 0) ∧ ∑ i, (w i).im = 0 ∧ ∀ i, lam * (w i).im = 0 := by
  rw [hexagon_eigen_iff hH] at hw
  have re : ∀ i, (lam - (2 * (g - 1) * H ^ 2 - 2 * a * H)) * (w i).re
      = (a * H - 2 * g * H ^ 2) * ∑ j, (w j).re := fun i => by
    have := sum_shift (fun j => (w j).re) i
    linear_combination -(hw i).1 + (a * H - 2 * g * H ^ 2) * this
  have im : ∀ i, -(a * H) * ∑ j, (w j).im = lam * (w i).im := fun i => by
    rw [← sum_shift (fun j => (w j).im) i]
    exact (hw i).2
  have sr : ∑ j, (w j).re = 0 := by
    have r0 := re 0
    have r1 := re 1
    have r2 := re 2
    have : (lam - (a * H - 2 * (1 + 2 * g) * H ^ 2)) * ∑ j, (w j).re = 0 := by
      rw [Fin.sum_univ_three] at r0 r1 r2 ⊢
      linear_combination r0 + r1 + r2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)
  have si : ∑ j, (w j).im = 0 := by
    have r0 := im 0
    have r1 := im 1
    have r2 := im 2
    have : (lam + 3 * a * H) * ∑ j, (w j).im = 0 := by
      rw [Fin.sum_univ_three] at r0 r1 r2 ⊢
      linear_combination -r0 - r1 - r2
    exact (mul_eq_zero.1 this).resolve_left fun h => h3 (by linear_combination h)
  refine ⟨fun i => ?_, si, fun i => ?_⟩
  · have := re i
    rw [sr, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h2)
  · rw [← im i, si, mul_zero]

private theorem hexagon_mode_mk (hH : μ + a * H = (1 + 2 * g) * H ^ 2) :
    (hexagonLinearization μ a g (fun _ => (H : ℂ)) ![1, 1, 1]
        = fun i => ((a * H - 2 * (1 + 2 * g) * H ^ 2 : ℝ) : ℂ) * ![1, 1, 1] i) ∧
      (hexagonLinearization μ a g (fun _ => (H : ℂ)) ![1, -1, 0]
        = fun i => ((2 * (g - 1) * H ^ 2 - 2 * a * H : ℝ) : ℂ) * ![1, -1, 0] i) ∧
      (hexagonLinearization μ a g (fun _ => (H : ℂ)) ![I, I, I]
        = fun i => ((-(3 * a * H) : ℝ) : ℂ) * ![I, I, I] i) ∧
      (hexagonLinearization μ a g (fun _ => (H : ℂ)) ![I, -I, 0]
        = fun i => ((0 : ℝ) : ℂ) * ![I, -I, 0] i) := by
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (1 : Fin 3) + 2 = 0 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  have e4 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [hexagon_eigen_iff hH]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> simp [e1, e2, e3, e4] <;> ring

/-- **The eigenvalues of the hexagons**: `aH - 2(1 + 2g)H²`, `2(g - 1)H² - 2aH`, `-3aH`, and
`0` (the shifts of the pattern). -/
theorem hexagon_eigenvalue_iff (hH : μ + a * H = (1 + 2 * g) * H ^ 2) :
    (∃ w, w ≠ 0 ∧
        hexagonLinearization μ a g (fun _ => (H : ℂ)) w = fun i => (lam : ℂ) * w i)
      ↔ lam = a * H - 2 * (1 + 2 * g) * H ^ 2 ∨ lam = 2 * (g - 1) * H ^ 2 - 2 * a * H
        ∨ lam = -(3 * a * H) ∨ lam = 0 := by
  constructor
  · rintro ⟨w, hw0, hw⟩
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨c1, c2, c3, c4⟩ := hc
    obtain ⟨hr, -, hi⟩ := hexagon_modes hH hw c1 c2 c3
    exact hw0 (funext fun i => Complex.ext (hr i) ((mul_eq_zero.1 (hi i)).resolve_left c4))
  · obtain ⟨m1, m2, m3, m4⟩ := hexagon_mode_mk (μ := μ) (a := a) (g := g) hH
    have mk : ∀ w : Fin 3 → ℂ, w 0 ≠ 0 → w ≠ 0 := fun w h e => h (by rw [e]; rfl)
    rintro (h | h | h | h) <;> subst h
    exacts [⟨_, mk _ one_ne_zero, m1⟩, ⟨_, mk _ one_ne_zero, m2⟩, ⟨_, mk _ I_ne_zero, m3⟩,
      ⟨_, mk _ I_ne_zero, m4⟩]

private theorem hexagon_stable_iff_rate (ha : 0 < a) (hH0 : 0 < H)
    (hH : μ + a * H = (1 + 2 * g) * H ^ 2) :
    IsStablePattern μ a g (fun _ => (H : ℂ))
      ↔ a * H - 2 * (1 + 2 * g) * H ^ 2 < 0 ∧ 2 * (g - 1) * H ^ 2 - 2 * a * H < 0 := by
  have aH : 0 < a * H := mul_pos ha hH0
  obtain ⟨m1, m2, -, -⟩ := hexagon_mode_mk (μ := μ) (a := a) (g := g) hH
  have notShift : ∀ w : Fin 3 → ℂ, w 0 = 1 → ∀ φ : Fin 3 → ℝ,
      w ≠ fun i => I * φ i * (H : ℂ) := fun w h φ e => by
    have := congrArg Complex.re (congrFun e 0)
    simp [h] at this
  have ne : ∀ w : Fin 3 → ℂ, w 0 = 1 → w ≠ 0 := fun w h e => by
    rw [e] at h
    exact zero_ne_one h
  constructor
  · intro h
    refine ⟨?_, ?_⟩ <;> by_contra hc <;> rw [not_lt] at hc
    · obtain ⟨-, φ, -, e⟩ := h _ _ m1 (ne _ rfl) hc
      exact notShift _ rfl φ e
    · obtain ⟨-, φ, -, e⟩ := h _ _ m2 (ne _ rfl) hc
      exact notShift _ rfl φ e
  · rintro ⟨h1, h2⟩ lam w hw hw0 hlam
    obtain ⟨hr, hs, hi⟩ := hexagon_modes hH hw (by intro e; linarith) (by intro e; linarith)
      (by intro e; linarith)
    refine ⟨?_, fun i => (w i).im / H, ?_, funext fun i => ?_⟩
    · by_contra hl
      exact hw0 (funext fun i =>
        Complex.ext (hr i) ((mul_eq_zero.1 (hi i)).resolve_left hl))
    · simp only [div_eq_mul_inv, ← Finset.sum_mul, hs, zero_mul]
    · have H0 : (H : ℂ) ≠ 0 := ofReal_ne_zero.2 hH0.ne'
      have : w i = I * (w i).im := Complex.ext (by simp [hr i]) (by simp)
      rw [ofReal_div, mul_assoc, div_mul_cancel₀ _ H0]
      exact this

/-- **The larger hexagon is stable exactly for
`-a²/(4(1 + 2g)) < μ < a²(g + 2)/(g - 1)²`.** -/
theorem largerHexagon_stable_iff (ha : 0 < a) (hg : 1 < g)
    (hμ : -(a ^ 2 / (4 * (1 + 2 * g))) ≤ μ) :
    IsStablePattern μ a g (fun _ => (largerHexagon μ a g : ℂ))
      ↔ -(a ^ 2 / (4 * (1 + 2 * g))) < μ ∧ μ < a ^ 2 * (g + 2) / (g - 1) ^ 2 := by
  have g0 : 0 < g - 1 := sub_pos.2 hg
  have g2 : 0 < 1 + 2 * g := by linarith
  obtain ⟨e, d, dnn⟩ := largerHexagon_spec g2 hμ
  set H := largerHexagon μ a g with hHdef
  have s0 := Real.sqrt_nonneg (a ^ 2 + 4 * (1 + 2 * g) * μ)
  have H0 : 0 < H := by
    have : 0 < 2 * (1 + 2 * g) * H := by linarith
    exact pos_of_mul_pos_right this (by positivity)
  have first : a * H - 2 * (1 + 2 * g) * H ^ 2 < 0 ↔ -(a ^ 2 / (4 * (1 + 2 * g))) < μ := by
    have r : a * H - 2 * (1 + 2 * g) * H ^ 2
        = -(H * √(a ^ 2 + 4 * (1 + 2 * g) * μ)) := by
      rw [← d]
      ring
    have q : -(a ^ 2 / (4 * (1 + 2 * g))) < μ ↔ 0 < a ^ 2 + 4 * (1 + 2 * g) * μ := by
      rw [← neg_div, div_lt_iff₀ (by positivity)]
      constructor <;> intro h <;> linarith
    rw [r, neg_neg_iff_pos, mul_pos_iff_of_pos_left H0, Real.sqrt_pos, q]
  have second : 2 * (g - 1) * H ^ 2 - 2 * a * H < 0 ↔ μ < a ^ 2 * (g + 2) / (g - 1) ^ 2 := by
    have r : 2 * (g - 1) * H ^ 2 - 2 * a * H = 2 * H * ((g - 1) * H - a) := by ring
    have h2H : 0 < 2 * H := by positivity
    rw [r, show ∀ y, 2 * H * y < 0 ↔ y < 0 from fun y =>
      ⟨fun h => neg_of_mul_neg_right h h2H.le, mul_neg_of_pos_of_neg h2H⟩, sub_neg,
      lt_div_iff₀ (pow_pos g0 2)]
    set b := (g - 1) * H with hb
    have b0 : 0 < b := mul_pos g0 H0
    -- `μ (g-1)² - a² (g+2) = (b - a) ((1+2g) (b+a) - a (g-1))`
    have key : μ * (g - 1) ^ 2 - a ^ 2 * (g + 2)
        = (b - a) * ((1 + 2 * g) * b + a * (g + 2)) := by
      rw [hb]
      linear_combination (g - 1) ^ 2 * e
    have pos : 0 < (1 + 2 * g) * b + a * (g + 2) := by
      have : 0 < g + 2 := by linarith
      positivity
    rw [← sub_neg (a := μ * (g - 1) ^ 2), key, ← sub_neg (a := b)]
    exact ⟨fun h => mul_neg_of_neg_of_pos h pos, fun h => neg_of_mul_neg_left h pos.le⟩
  rw [hexagon_stable_iff_rate ha H0 e, first, second]

/-- **Hysteresis**: for `a²/(g - 1)² < μ < a²(g + 2)/(g - 1)²` both the rolls and the hexagons
are stable. -/
theorem rolls_and_hexagons_stable (ha : 0 < a) (hg : 1 < g) (h1 : a ^ 2 / (g - 1) ^ 2 < μ)
    (h2 : μ < a ^ 2 * (g + 2) / (g - 1) ^ 2) :
    IsStablePattern μ a g (rollState μ) ∧
      IsStablePattern μ a g (fun _ => (largerHexagon μ a g : ℂ)) := by
  have μ0 : 0 < μ := lt_of_le_of_lt (by positivity) h1
  have fold : -(a ^ 2 / (4 * (1 + 2 * g))) < μ := by
    have : 0 < 4 * (1 + 2 * g) := by linarith
    have : 0 ≤ a ^ 2 / (4 * (1 + 2 * g)) := by positivity
    linarith
  exact ⟨(rolls_stable_iff μ0 ha hg).2 h1,
    (largerHexagon_stable_iff ha hg fold.le).2 ⟨fold, h2⟩⟩

/-- Below the threshold, `μ < 0`, the state without pattern is stable; with
`exists_hexagon_iff` and `largerHexagon_stable_iff` it coexists with stable hexagons. -/
theorem zero_stable (hμ : μ < 0) (a g : ℝ) : IsStablePattern μ a g 0 := by
  intro lam w hw hw0 hlam
  refine absurd (funext fun i => ?_) hw0
  have h := congrFun hw i
  simp only [hexagonLinearization, Pi.zero_apply, map_zero, mul_zero, add_zero, zero_mul,
    ofReal_zero, sub_zero] at h
  have : ((μ - lam : ℝ) : ℂ) * w i = 0 := by
    push_cast
    linear_combination h
  exact (mul_eq_zero.1 this).resolve_left (ofReal_ne_zero.2 (by linarith))

end PhysicsMath.StatisticalMechanics.SelfOrganization
