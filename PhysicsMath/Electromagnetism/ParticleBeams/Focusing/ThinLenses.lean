module

public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.Electromagnetism.Electrostatics.Static
public import PhysicsMath.Electromagnetism.ParticleBeams.Focusing.OnePeriod

/-!
# Alternating gradients (Courant, Livingston and Snyder)

A static magnet without currents in the beam pipe cannot focus in both directions across the
beam: the two derivatives of the force add to zero. A focusing and a defocusing lens one after
the other nevertheless focus in both directions. In the cell of thin lenses of focal lengths `f`
and `-f` at the distance `ℓ`, the phase advance obeys `cos μ = 1 - ℓ²/(2f²)`: the motion is stable
exactly for `ℓ < 2f`, in both directions at once.

## Physical assumptions
- Input that describes the system: **thin lenses**, which change the slope `x'` in proportion to
  `x`, separated by field-free drifts. The strength of a lens is `q = 1/f`.

## Main definitions
- `driftMatrix ℓ`, `lensMatrix q`, `fodoMatrix ℓ q`

## Main results
- `partialDeriv_magneticForce_add`: no static magnet focuses in both directions
- `doublet_apply`: a doublet focuses in both directions
- `abs_trace_fodoMatrix_lt_two_iff`, `IsTwiss.sin_half_fodo`, `IsTwiss.beta_fodo`: stability,
  `sin(μ/2) = ℓ/(2f)` and `β = 2ℓ(1 ± sin(μ/2))/sin μ` at the two lenses

## Not covered
Lenses of finite length.

## References
- E. D. Courant, M. S. Livingston, H. S. Snyder, *The Strong-Focusing Synchroton—A New High
  Energy Accelerator*, Phys. Rev. **88**, 1190 (1952), doi 10.1103/PhysRev.88.1190
-/

@[expose] public section

open Matrix Real Set

namespace PhysicsMath.Electromagnetism.ParticleBeams

open PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics

/-- The map of a drift of length `ℓ`: `x ↦ x + ℓx'`. -/
def driftMatrix (ℓ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, ℓ; 0, 1]

/-- The map of a thin lens of strength `q = 1/f`: `x' ↦ x' - q x`. -/
def lensMatrix (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -q, 1]

theorem det_driftMatrix (ℓ : ℝ) : (driftMatrix ℓ).det = 1 := by
  simp [driftMatrix, det_fin_two_of]

theorem det_lensMatrix (q : ℝ) : (lensMatrix q).det = 1 := by
  simp [lensMatrix, det_fin_two_of]

/-- **No static magnet focuses in both directions**: for a particle that moves along `z` in a field
without curl, the derivative of the force in `x` and that in `y` add to zero. -/
theorem partialDeriv_magneticForce_add {B : Space → Space} {y : Space} (q w : ℝ)
    (hBx : DifferentiableAt ℝ (fun z => B z 0) y) (hBy : DifferentiableAt ℝ (fun z => B z 1) y)
    (hcurl : curl B y 2 = 0) :
    partialDeriv 0 (fun z => (q • (![0, 0, w] ⨯₃ B z)) 0) y
      + partialDeriv 1 (fun z => (q • (![0, 0, w] ⨯₃ B z)) 1) y = 0 := by
  have h0 : (fun z => (q • (![0, 0, w] ⨯₃ B z)) 0) = fun z => -(q * w) * B z 1 := by
    funext z
    simp [cross_apply]
    ring
  have h1 : (fun z => (q • (![0, 0, w] ⨯₃ B z)) 1) = fun z => q * w * B z 0 := by
    funext z
    simp [cross_apply]
    ring
  have h : partialDeriv 0 (fun z => B z 1) y - partialDeriv 1 (fun z => B z 0) y = 0 := by
    simpa [curl] using hcurl
  rw [h0, h1, partialDeriv_const_mul _ hBy, partialDeriv_const_mul _ hBx,
    sub_eq_zero.1 h]
  ring

/-- **A doublet**: a lens of strength `q`, a drift and a lens of strength `-q`. -/
theorem doublet_apply (ℓ q : ℝ) :
    lensMatrix (-q) * driftMatrix ℓ * lensMatrix q = !![1 - ℓ * q, ℓ; -(ℓ * q ^ 2), 1 + ℓ * q] := by
  simp only [lensMatrix, driftMatrix, mul_fin_two]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one] <;> ring

/-- A doublet **focuses in both directions**: whichever lens comes first, a parallel ray on one
side of the axis leaves it towards the axis. -/
theorem doublet_apply_one_zero_neg {ℓ q : ℝ} (hℓ : 0 < ℓ) (hq : q ≠ 0) :
    (lensMatrix (-q) * driftMatrix ℓ * lensMatrix q) 1 0 < 0 := by
  rw [doublet_apply]
  exact neg_neg_of_pos (mul_pos hℓ (by positivity))

/-- One cell of the alternating lattice, from the middle of a lens of strength `q`: half of that
lens, a drift, a lens of strength `-q`, a drift, the other half. -/
noncomputable def fodoMatrix (ℓ q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  lensMatrix (q / 2) * driftMatrix ℓ * lensMatrix (-q) * driftMatrix ℓ * lensMatrix (q / 2)

theorem det_fodoMatrix (ℓ q : ℝ) : (fodoMatrix ℓ q).det = 1 := by
  simp [fodoMatrix, det_mul, det_driftMatrix, det_lensMatrix]

theorem fodoMatrix_eq (ℓ q : ℝ) :
    fodoMatrix ℓ q = !![1 - (ℓ * q) ^ 2 / 2, 2 * ℓ * (1 + ℓ * q / 2);
      -(ℓ * q ^ 2 / 2 * (1 - ℓ * q / 2)), 1 - (ℓ * q) ^ 2 / 2] := by
  simp only [fodoMatrix, lensMatrix, driftMatrix, mul_fin_two]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one] <;> ring

theorem trace_fodoMatrix (ℓ q : ℝ) : (fodoMatrix ℓ q).trace = 2 - (ℓ * q) ^ 2 := by
  rw [fodoMatrix_eq, trace_fin_two_of]
  ring

/-- **Stability of the alternating lattice**: `|tr| < 2` exactly for `0 < |ℓ/f| < 2`. The trace
does not change under `q ↦ -q`, so both directions across the beam are stable together. -/
theorem abs_trace_fodoMatrix_lt_two_iff (ℓ q : ℝ) :
    |(fodoMatrix ℓ q).trace| < 2 ↔ ℓ * q ≠ 0 ∧ |ℓ * q| < 2 := by
  rw [trace_fodoMatrix, abs_lt, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => ?_, ?_, ?_⟩
    · rw [h] at h2
      norm_num at h2
    · nlinarith
    · nlinarith
  · rintro ⟨h0, h1, h2⟩
    have : 0 < (ℓ * q) ^ 2 := by positivity
    constructor <;> nlinarith

variable {ℓ q μ α β γ : ℝ}

/-- The phase advance of a cell: `sin(μ/2) = ℓ/(2f)` (for either sign of the lens). -/
theorem IsTwiss.sin_half_fodo (h : IsTwiss (fodoMatrix ℓ q) μ α β γ) :
    sin (μ / 2) = |ℓ * q| / 2 := by
  have htr : 2 * cos μ = 2 - (ℓ * q) ^ 2 := by
    rw [← trace_fodoMatrix, h.eq, trace_oneTurnMatrix]
  have hpos : 0 ≤ sin (μ / 2) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [h.mem.1]) (by linarith [h.mem.2])
  have hc : cos μ = 1 - 2 * sin (μ / 2) ^ 2 := by
    have h2 := cos_two_mul (μ / 2)
    rw [mul_div_cancel₀ μ two_ne_zero] at h2
    linear_combination h2 + 2 * sin_sq_add_cos_sq (μ / 2)
  have hsq : sin (μ / 2) ^ 2 = (|ℓ * q| / 2) ^ 2 := by
    rw [div_pow, sq_abs]
    linear_combination (-(1 / 4 : ℝ)) * htr + (1 / 2 : ℝ) * hc
  exact (sq_eq_sq₀ hpos (by positivity)).1 hsq

/-- **The amplitude function at the lenses** of a stable cell: `β = 2ℓ(1 ± sin(μ/2))/sin μ`, the
larger value at the focusing lens (`q > 0`), the smaller at the defocusing one (`q < 0`). -/
theorem IsTwiss.beta_fodo (h : IsTwiss (fodoMatrix ℓ q) μ α β γ) (hℓ : 0 < ℓ)
    (hq : |ℓ * q| < 2) :
    β = 2 * ℓ * (1 + (if 0 ≤ q then sin (μ / 2) else -sin (μ / 2))) / sin μ ∧ 0 < sin μ := by
  have h01 : β * sin μ = 2 * ℓ * (1 + ℓ * q / 2) := by
    have e := congrFun (congrFun h.eq 0) 1
    rw [fodoMatrix_eq] at e
    exact e.symm
  have hsin : 0 < sin μ := by
    refine pos_of_mul_pos_right (h01 ▸ ?_) h.pos.le
    have := (abs_lt.1 hq).1
    exact mul_pos (by positivity) (by linarith)
  have hs : (if 0 ≤ q then sin (μ / 2) else -sin (μ / 2)) = ℓ * q / 2 := by
    rw [h.sin_half_fodo]
    split_ifs with hq0
    · rw [abs_of_nonneg (mul_nonneg hℓ.le hq0)]
    · rw [abs_of_neg (mul_neg_of_pos_of_neg hℓ (not_le.1 hq0))]
      ring
  refine ⟨?_, hsin⟩
  rw [hs, eq_div_iff hsin.ne', h01]

end PhysicsMath.Electromagnetism.ParticleBeams
