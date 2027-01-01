module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Spin-orbit coupling of Rashba and the spin rotation of Datta and Das

A two-dimensional electron gas with `H = ħ²k²/2m + α (σ_x k_y - σ_y k_x)`.

## Physical assumptions
- One band of an effective mass `m` with the Rashba coupling `α`; both are inputs.
- Motion along a line: a wire along `x` with one transverse mode and no scattering, the spin
  dependent reflections at the contacts neglected.

## Main results
- `rashbaMatrix_mulVec_spinor`, `spinExpectation_spinor`: the energies `ħ²k²/2m ± α|k|`, with
  spin orthogonal to `k`
- `neg_le_rashbaEnergy`, `rashbaEnergy_eq_min_iff`: the minimum `-mα²/2ħ²` is reached on a circle
- `eq_waveNumber_or`, `waveNumber_sub`: along a line the wave numbers of the two spin states
  differ by `2mα/ħ²` at every energy
- `isLineSolution_dattaDas`, `norm_sq_dattaDas`: a spin injected along `z` has turned by
  `θ = 2mαL/ħ²` after the length `L`

## References
- Yu. A. Bychkov, E. I. Rashba, *Oscillatory effects and the magnetic susceptibility of carriers in
  inversion layers*, J. Phys. C **17**, 6039 (1984), doi 10.1088/0022-3719/17/33/015
- S. Datta, B. Das, *Electronic analog of the electro-optic modulator*, Appl. Phys. Lett. **56**,
  665 (1990), doi 10.1063/1.102730
-/

@[expose] public section

open Complex Matrix

namespace PhysicsMath.CondensedMatter.Spintronics

/-! ### The spectrum in the plane -/

/-- The matrix `ħ²k²/2m + α (σ_x k_y - σ_y k_x)`. -/
noncomputable def rashbaMatrix (ħ m α kx ky : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((ħ ^ 2 * (kx ^ 2 + ky ^ 2) / (2 * m) : ℝ) : ℂ), α * (ky + I * kx);
    α * (ky - I * kx), ((ħ ^ 2 * (kx ^ 2 + ky ^ 2) / (2 * m) : ℝ) : ℂ)]

/-- The energy `ħ²q²/2m + s α q` of the branch `s = ±1` at the wave number `q = |k|`. -/
noncomputable def rashbaEnergy (ħ m α s q : ℝ) : ℝ := ħ ^ 2 * q ^ 2 / (2 * m) + s * α * q

/-- The spinor `(1, s (k_y - i k_x)/|k|)/√2`. -/
noncomputable def rashbaSpinor (kx ky s : ℝ) : Fin 2 → ℂ :=
  ![(√2 : ℂ)⁻¹, (√2 : ℂ)⁻¹ * (s * (ky - I * kx) / √(kx ^ 2 + ky ^ 2))]

private theorem sq_norm_k {kx ky : ℝ} (hk : kx ≠ 0 ∨ ky ≠ 0) :
    ((√(kx ^ 2 + ky ^ 2) : ℝ) : ℂ) ≠ 0 ∧
      ((√(kx ^ 2 + ky ^ 2) : ℝ) : ℂ) ^ 2 = (kx : ℂ) ^ 2 + (ky : ℂ) ^ 2 := by
  have h : 0 < kx ^ 2 + ky ^ 2 := by
    rcases hk with h | h
    exacts [add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _),
      add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)]
  refine ⟨ofReal_ne_zero.2 (Real.sqrt_pos.2 h).ne', ?_⟩
  rw [← ofReal_pow, Real.sq_sqrt h.le]
  push_cast
  ring

/-- **The two branches**: the spinors are eigenvectors with the energies `ħ²k²/2m + s α |k|`. -/
theorem rashbaMatrix_mulVec_spinor (ħ m α : ℝ) {kx ky s : ℝ} (hk : kx ≠ 0 ∨ ky ≠ 0)
    (hs : s ^ 2 = 1) :
    (rashbaMatrix ħ m α kx ky).mulVec (rashbaSpinor kx ky s)
      = (rashbaEnergy ħ m α s √(kx ^ 2 + ky ^ 2) : ℂ) • rashbaSpinor kx ky s := by
  obtain ⟨hq, hq2⟩ := sq_norm_k hk
  have hs' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hr : √(kx ^ 2 + ky ^ 2) ^ 2 = kx ^ 2 + ky ^ 2 := Real.sq_sqrt (by positivity)
  funext i
  fin_cases i <;>
    simp [rashbaMatrix, rashbaSpinor, rashbaEnergy, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      hr] <;>
    field_simp
  · linear_combination (-2 * (α : ℂ) * s * (kx : ℂ) ^ 2) * I_sq - (2 * α * s : ℂ) * hq2
  · linear_combination
      (-(2 * (α : ℂ) * √(kx ^ 2 + ky ^ 2) * (ky - I * kx))) * hs'

/-- The expectation values `(⟨σ_x⟩, ⟨σ_y⟩, ⟨σ_z⟩)` of a normalised spinor. -/
noncomputable def spinExpectation (χ : Fin 2 → ℂ) : Fin 3 → ℝ :=
  ![2 * (starRingEnd ℂ (χ 0) * χ 1).re, 2 * (starRingEnd ℂ (χ 0) * χ 1).im,
    ‖χ 0‖ ^ 2 - ‖χ 1‖ ^ 2]

/-- **The spin lies in the plane, orthogonal to `k`**: `⟨σ⟩ = s (k_y, -k_x, 0)/|k|`. -/
theorem spinExpectation_spinor {kx ky s : ℝ} (hk : kx ≠ 0 ∨ ky ≠ 0) (hs : s ^ 2 = 1) :
    spinExpectation (rashbaSpinor kx ky s)
      = ![s * ky / √(kx ^ 2 + ky ^ 2), -(s * kx / √(kx ^ 2 + ky ^ 2)), 0] := by
  set q := √(kx ^ 2 + ky ^ 2) with hq
  have hq0 : q ≠ 0 := by
    have h := (sq_norm_k hk).1
    exact_mod_cast h
  have hq2 : q ^ 2 = kx ^ 2 + ky ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : (√2 : ℝ)⁻¹ * (√2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]
  have e : starRingEnd ℂ (rashbaSpinor kx ky s 0) * rashbaSpinor kx ky s 1
      = ((s * ky / q / 2 : ℝ) : ℂ) + ((-(s * kx / q) / 2 : ℝ) : ℂ) * I := by
    have h2' : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ = 1 / 2 := by
      rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt zero_le_two, ofReal_ofNat, one_div]
    simp only [rashbaSpinor, ← hq, Matrix.cons_val_zero, Matrix.cons_val_one, map_inv₀,
      conj_ofReal]
    push_cast
    linear_combination (s * (ky - I * kx) / q) * h2'
  have hn : ‖rashbaSpinor kx ky s 0‖ ^ 2 = ‖rashbaSpinor kx ky s 1‖ ^ 2 := by
    have h : ‖(s : ℂ) * (ky - I * kx) / q‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, map_div₀, map_mul, normSq_ofReal, normSq_ofReal]
      have e : normSq ((ky : ℂ) - I * kx) = ky ^ 2 + kx ^ 2 := by
        simp [normSq_apply, pow_two]
      rw [e, ← pow_two s, hs, one_mul, ← pow_two q, hq2, add_comm,
        div_self (hq2 ▸ pow_ne_zero 2 hq0)]
    simp only [rashbaSpinor, ← hq, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [norm_mul, mul_pow, h, mul_one]
  funext i
  fin_cases i <;> simp [spinExpectation, e, hn] <;> ring

/-- The lower branch is bounded below by `-mα²/2ħ²`. -/
theorem neg_le_rashbaEnergy {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : 0 < m) (α q : ℝ) :
    -(m * α ^ 2 / (2 * ħ ^ 2)) ≤ rashbaEnergy ħ m α (-1) q := by
  have e : rashbaEnergy ħ m α (-1) q + m * α ^ 2 / (2 * ħ ^ 2)
      = (ħ ^ 2 * q - m * α) ^ 2 / (2 * m * ħ ^ 2) := by
    unfold rashbaEnergy
    field_simp
    ring
  have h : 0 ≤ (ħ ^ 2 * q - m * α) ^ 2 / (2 * m * ħ ^ 2) := by positivity
  linarith

/-- **The minimum is reached on the circle** `|k| = mα/ħ²` (for `α ≥ 0`, so that `q = |k|`). -/
theorem rashbaEnergy_eq_min_iff {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : 0 < m) (α q : ℝ) :
    rashbaEnergy ħ m α (-1) q = -(m * α ^ 2 / (2 * ħ ^ 2)) ↔ q = m * α / ħ ^ 2 := by
  have e : rashbaEnergy ħ m α (-1) q - -(m * α ^ 2 / (2 * ħ ^ 2))
      = (ħ ^ 2 * q - m * α) ^ 2 / (2 * m * ħ ^ 2) := by
    unfold rashbaEnergy
    field_simp
    ring
  have h : 2 * m * ħ ^ 2 ≠ 0 := by
    have := hm.ne'
    positivity
  rw [← sub_eq_zero, e, div_eq_zero_iff, or_iff_left h, sq_eq_zero_iff, sub_eq_zero,
    eq_div_iff (pow_ne_zero 2 hħ), mul_comm q]

/-! ### Motion along a line -/

/-- The wave number of the right moving state with spin `s = ±1` along `y` and energy `E`. -/
noncomputable def waveNumber (ħ m α E s : ℝ) : ℝ :=
  s * (m * α / ħ ^ 2) + √((m * α / ħ ^ 2) ^ 2 + 2 * m * E / ħ ^ 2)

/-- **At every energy** the two wave numbers differ by `2mα/ħ²`. -/
theorem waveNumber_sub (ħ m α E : ℝ) :
    waveNumber ħ m α E 1 - waveNumber ħ m α E (-1) = 2 * m * α / ħ ^ 2 := by
  unfold waveNumber
  ring

/-- The solutions of `ħ²k²/2m - s α k = E` are the right moving wave number and the other root,
`2 s mα/ħ² - waveNumber`. -/
theorem eq_waveNumber_or {ħ m α E s k : ℝ} (hħ : ħ ≠ 0) (hm : 0 < m) (hs : s ^ 2 = 1)
    (hE : -(m * α ^ 2 / (2 * ħ ^ 2)) ≤ E) :
    rashbaEnergy ħ m α (-s) k = E ↔
      k = waveNumber ħ m α E s ∨ k = 2 * s * (m * α / ħ ^ 2) - waveNumber ħ m α E s := by
  set a := m * α / ħ ^ 2 with ha
  set r := √(a ^ 2 + 2 * m * E / ħ ^ 2) with hr
  have hr2 : r ^ 2 = a ^ 2 + 2 * m * E / ħ ^ 2 := by
    refine Real.sq_sqrt ?_
    have e : a ^ 2 + 2 * m * E / ħ ^ 2
        = 2 * m / ħ ^ 2 * (E + m * α ^ 2 / (2 * ħ ^ 2)) := by
      rw [ha]
      field_simp
      ring
    rw [e]
    exact mul_nonneg (by positivity) (by linarith)
  have e : rashbaEnergy ħ m α (-s) k - E
      = ħ ^ 2 / (2 * m) * ((k - (s * a + r)) * (k - (2 * s * a - (s * a + r)))) := by
    have h : ħ ^ 2 / (2 * m) * ((k - (s * a + r)) * (k - (2 * s * a - (s * a + r))))
        = ħ ^ 2 / (2 * m) * (k ^ 2 - 2 * s * a * k + s ^ 2 * a ^ 2 - r ^ 2) := by ring
    rw [h, hs, hr2, rashbaEnergy, ha]
    have := hm.ne'
    field_simp
    ring
  have h0 : ħ ^ 2 / (2 * m) ≠ 0 := by
    have := hm.ne'
    positivity
  unfold waveNumber
  rw [← ha, ← hr, ← sub_eq_zero, e, mul_eq_zero, or_iff_right h0, mul_eq_zero, sub_eq_zero,
    sub_eq_zero]

/-- `ψ` solves the stationary equation along the line with energy `E`:
`-(ħ²/2m) ψ'' + i α σ_y ψ' = E ψ`, written in components. -/
def IsLineSolution (ħ m α E : ℝ) (ψ₀ ψ₁ : ℝ → ℂ) : Prop :=
  ∃ d₀ d₁ : ℝ → ℂ, (∀ x, HasDerivAt ψ₀ (d₀ x) x) ∧ (∀ x, HasDerivAt ψ₁ (d₁ x) x) ∧
    ∀ x, ∃ e₀ e₁ : ℂ, HasDerivAt d₀ e₀ x ∧ HasDerivAt d₁ e₁ x ∧
      -((ħ : ℂ) ^ 2 / (2 * m)) * e₀ + α * d₁ x = E * ψ₀ x ∧
      -((ħ : ℂ) ^ 2 / (2 * m)) * e₁ - α * d₀ x = E * ψ₁ x

/-- The wave function of an electron injected with spin up: component `0`. -/
noncomputable def dattaDasUp (ħ m α E x : ℝ) : ℂ :=
  (cexp (I * waveNumber ħ m α E 1 * x) + cexp (I * waveNumber ħ m α E (-1) * x)) / 2

/-- Component `1` of the wave function. -/
noncomputable def dattaDasDown (ħ m α E x : ℝ) : ℂ :=
  I * (cexp (I * waveNumber ħ m α E 1 * x) - cexp (I * waveNumber ħ m α E (-1) * x)) / 2

private theorem hasDerivAt_wave (c k : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => c * cexp (I * k * x)) (c * (I * k) * cexp (I * k * x)) x := by
  have h := ((((hasDerivAt_id' (x : ℂ)).const_mul (I * k)).cexp).const_mul c).comp_ofReal
  refine h.congr_deriv ?_
  ring

/-- The superposition of the two right moving states solves the equation of the line, and starts
with spin up. -/
theorem isLineSolution_dattaDas {ħ m α E : ℝ} (hħ : ħ ≠ 0) (hm : 0 < m)
    (hE : -(m * α ^ 2 / (2 * ħ ^ 2)) ≤ E) :
    IsLineSolution ħ m α E (dattaDasUp ħ m α E) (dattaDasDown ħ m α E) ∧
      dattaDasUp ħ m α E 0 = 1 ∧ dattaDasDown ħ m α E 0 = 0 := by
  set k := waveNumber ħ m α E 1 with hk
  set q := waveNumber ħ m α E (-1) with hq
  have disp : ∀ s : ℝ, s ^ 2 = 1 →
      (ħ : ℂ) ^ 2 / (2 * m) * (waveNumber ħ m α E s : ℂ) ^ 2 - s * α * waveNumber ħ m α E s
        = E := fun s hs => by
    have h := (eq_waveNumber_or (k := waveNumber ħ m α E s) hħ hm hs hE).2 (.inl rfl)
    have h' : ħ ^ 2 / (2 * m) * waveNumber ħ m α E s ^ 2 - s * α * waveNumber ħ m α E s = E := by
      rw [rashbaEnergy] at h
      linear_combination h
    exact_mod_cast h'
  have d1 := disp 1 (one_pow 2)
  have d2 := disp (-1) neg_one_sq
  rw [← hk, ofReal_one, one_mul] at d1
  rw [← hq, ofReal_neg, ofReal_one, neg_one_mul, neg_mul, sub_neg_eq_add] at d2
  have hu : dattaDasUp ħ m α E
      = fun x : ℝ => (1 / 2) * cexp (I * k * x) + (1 / 2) * cexp (I * q * x) := by
    funext x
    rw [dattaDasUp, ← hk, ← hq]
    ring
  have hd : dattaDasDown ħ m α E
      = fun x : ℝ => (I / 2) * cexp (I * k * x) + (-I / 2) * cexp (I * q * x) := by
    funext x
    rw [dattaDasDown, ← hk, ← hq]
    ring
  refine ⟨?_, by simp [hu]; norm_num, by simp [hd]; ring⟩
  rw [hu, hd]
  refine ⟨_, _, fun x => (hasDerivAt_wave _ _ x).add (hasDerivAt_wave _ _ x),
    fun x => (hasDerivAt_wave _ _ x).add (hasDerivAt_wave _ _ x), fun x =>
    ⟨_, _, (hasDerivAt_wave _ _ x).add (hasDerivAt_wave _ _ x),
      (hasDerivAt_wave _ _ x).add (hasDerivAt_wave _ _ x), ?_, ?_⟩⟩
  · linear_combination (cexp (I * k * x) / 2) * d1 + (cexp (I * q * x) / 2) * d2
      + (-((ħ : ℂ) ^ 2 / (2 * m)) * ((k : ℂ) ^ 2 * cexp (I * k * x)
          + (q : ℂ) ^ 2 * cexp (I * q * x)) / 2
        + α * ((k : ℂ) * cexp (I * k * x) - q * cexp (I * q * x)) / 2) * I_sq
  · linear_combination (I * cexp (I * k * x) / 2) * d1 - (I * cexp (I * q * x) / 2) * d2
      + (-((ħ : ℂ) ^ 2 / (2 * m)) * I * ((k : ℂ) ^ 2 * cexp (I * k * x)
          - (q : ℂ) ^ 2 * cexp (I * q * x)) / 2) * I_sq

private theorem norm_sq_add_exp (a b : ℝ) :
    ‖cexp (I * a) + cexp (I * b)‖ ^ 2 = 4 * Real.cos ((a - b) / 2) ^ 2 := by
  have h : cexp (I * a) + cexp (I * b)
      = cexp (I * ((a + b) / 2 : ℝ)) * (2 * (Real.cos ((a - b) / 2) : ℂ)) := by
    rw [ofReal_cos, two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> push_cast <;> ring
  rw [h, norm_mul, norm_exp_I_mul_ofReal, one_mul, norm_mul, Complex.norm_two, norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- **The transistor of Datta and Das**: after the length `L` the probabilities of spin up and
down are `cos²(θ/2)` and `sin²(θ/2)` with `θ = 2mαL/ħ²`, at every energy. -/
theorem norm_sq_dattaDas (ħ m α E L : ℝ) :
    ‖dattaDasUp ħ m α E L‖ ^ 2 = Real.cos (m * α * L / ħ ^ 2) ^ 2 ∧
      ‖dattaDasDown ħ m α E L‖ ^ 2 = Real.sin (m * α * L / ħ ^ 2) ^ 2 := by
  set k := waveNumber ħ m α E 1 with hk
  set q := waveNumber ħ m α E (-1) with hq
  have e : (k * L - q * L) / 2 = m * α * L / ħ ^ 2 := by
    have h := waveNumber_sub ħ m α E
    rw [← hk, ← hq] at h
    rw [← sub_mul, h]
    ring
  have h1 := norm_sq_add_exp (k * L) (q * L)
  rw [e] at h1
  push_cast at h1
  simp only [← mul_assoc] at h1
  have hup : ‖dattaDasUp ħ m α E L‖ ^ 2 = Real.cos (m * α * L / ħ ^ 2) ^ 2 := by
    rw [dattaDasUp, ← hk, ← hq, norm_div, div_pow, h1, Complex.norm_two]
    ring
  refine ⟨hup, ?_⟩
  have hn : ∀ t : ℝ, ‖cexp (I * t)‖ = 1 := norm_exp_I_mul_ofReal
  have hpar := parallelogram_law_with_norm ℝ (cexp (I * (k * L : ℝ))) (cexp (I * (q * L : ℝ)))
  rw [hn, hn] at hpar
  push_cast at hpar
  simp only [← mul_assoc] at hpar
  rw [dattaDasDown, ← hk, ← hq, norm_div, norm_mul, norm_I, one_mul, div_pow, Complex.norm_two,
    Real.sin_sq]
  rw [h1] at hpar
  linear_combination (1 / 4) * hpar

end PhysicsMath.CondensedMatter.Spintronics
