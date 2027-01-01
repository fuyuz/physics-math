module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.Mathematics.RapidDecay

/-!
# Conservation laws of the nonlinear Schrödinger equation and the collapse of beams

For `i ∂_z a + ½ Δ_⊥ a + |a|² a = 0` in `d` transverse dimensions the power `∫|a|²`, the momentum
`∫ Im(ā ∇a)` and the energy `H = ½∫|∇a|² - ½∫|a|⁴` are conserved, and the second moment obeys
`d²/dz² ∫r²|a|² = 4H + (2 - d)∫|a|⁴`. So for `d ≥ 2`, and in particular for a beam with two
transverse dimensions, a smooth and fast decaying solution with `H < 0` cannot exist for all `z`.
This is the collapse of the beam; how the solution breaks down is not shown.

## Physical assumptions
The **paraxial equation of a beam in a Kerr medium** is an input, an approximation of the wave
equation (`Schrodinger.lean`); near a collapse it ceases to describe light. The solutions are
assumed to be smooth and to decay, with all derivatives, faster than every power of the distance
from the axis, uniformly for bounded `z` (`IsRapid`). Existence of solutions is not treated.

Not covered: existence of solutions, and of a solution with `H < 0` for short times.

## Main results
- `IsBeam.power_eq`, `IsBeam.momentum_eq`, `IsBeam.energy_eq`
- `IsBeam.hasDerivAt_variance`, `IsBeam.hasDerivAt_varianceRate_energy`: the virial identity
- `IsBeam.energy_nonneg`: a solution that exists for all `z` has `H ≥ 0`

## References
- S. N. Vlasov, V. A. Petrishchev, V. I. Talanov, *Averaged description of wave beams in linear and
  nonlinear media (the method of moments)*, Radiophys. Quantum Electron. **14**, 1062 (1971)
- P. L. Kelley, *Self-Focusing of Optical Beams*, Phys. Rev. Lett. **15**, 1005 (1965)
-/

@[expose] public section

open Complex MeasureTheory PhysicsMath.Mathematics
open scoped ComplexConjugate

namespace PhysicsMath.Optics.NonlinearOptics

variable {d : ℕ}

/-- `Re(f̄ g)`. -/
noncomputable def reInner (f g : ℝ × (Fin d → ℝ) → ℂ) : ℝ × (Fin d → ℝ) → ℝ :=
  fun p => (conj (f p) * g p).re

/-- `Im(f̄ g)`. -/
noncomputable def imInner (f g : ℝ × (Fin d → ℝ) → ℂ) : ℝ × (Fin d → ℝ) → ℝ :=
  fun p => (conj (f p) * g p).im

variable {f g a : ℝ × (Fin d → ℝ) → ℂ}

private theorem isRapid_conj_mul (hf : IsRapid f) (hg : IsRapid g) :
    IsRapid fun p => conj (f p) * g p :=
  (hf.clm_comp conjCLE.toContinuousLinearMap).mul hg

theorem isRapid_reInner (hf : IsRapid f) (hg : IsRapid g) : IsRapid (reInner f g) :=
  (isRapid_conj_mul hf hg).clm_comp reCLM

theorem isRapid_imInner (hf : IsRapid f) (hg : IsRapid g) : IsRapid (imInner f g) :=
  (isRapid_conj_mul hf hg).clm_comp imCLM

private theorem dirDeriv_conj_mul (hf : IsRapid f) (hg : IsRapid g) (v p : ℝ × (Fin d → ℝ)) :
    dirDeriv v (fun p => conj (f p) * g p) p
      = conj (f p) * dirDeriv v g p + conj (dirDeriv v f p) * g p := by
  have c := dirDeriv_clm_comp v conjCLE.toContinuousLinearMap hf.differentiable
  rw [dirDeriv_mul (f := fun p => conj (f p)) v
    (hf.clm_comp conjCLE.toContinuousLinearMap).differentiable hg.differentiable]
  exact congrArg (fun w => conj (f p) * dirDeriv v g p + w * g p) (congrFun c p)

theorem dirDeriv_reInner (hf : IsRapid f) (hg : IsRapid g) (v p : ℝ × (Fin d → ℝ)) :
    dirDeriv v (reInner f g) p = reInner (dirDeriv v f) g p + reInner f (dirDeriv v g) p := by
  refine (congrFun (dirDeriv_clm_comp v reCLM (isRapid_conj_mul hf hg).differentiable) p).trans ?_
  rw [dirDeriv_conj_mul hf hg, map_add, add_comm]
  rfl

theorem dirDeriv_imInner (hf : IsRapid f) (hg : IsRapid g) (v p : ℝ × (Fin d → ℝ)) :
    dirDeriv v (imInner f g) p = imInner (dirDeriv v f) g p + imInner f (dirDeriv v g) p := by
  refine (congrFun (dirDeriv_clm_comp v imCLM (isRapid_conj_mul hf hg).differentiable) p).trans ?_
  rw [dirDeriv_conj_mul hf hg, map_add, add_comm]
  rfl

/-- The transverse derivative `∂_j a`. -/
noncomputable abbrev grad (a : ℝ × (Fin d → ℝ) → ℂ) (j : Fin d) : ℝ × (Fin d → ℝ) → ℂ :=
  dirDeriv (spaceDir j) a

/-- The transverse Laplacian `Δ_⊥ a`. -/
noncomputable def laplacian (a : ℝ × (Fin d → ℝ) → ℂ) : ℝ × (Fin d → ℝ) → ℂ :=
  fun p => ∑ j, grad (grad a j) j p

/-- A fast decaying solution `a(z, x)` of `i ∂_z a + ½ Δ_⊥ a + |a|² a = 0`, for all `z`. -/
structure IsBeam (a : ℝ × (Fin d → ℝ) → ℂ) : Prop where
  /-- The amplitude is smooth and decays fast, with all its derivatives. -/
  rapid : IsRapid a
  /-- The equation. -/
  equation : ∀ p, I * dirDeriv timeDir a p + laplacian a p / 2 + normSq (a p) * a p = 0

/-- The power `∫|a|²` in the plane `z`. -/
noncomputable def power (a : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ) : ℝ := ∫ x, reInner a a (z, x)

/-- The momentum `∫ Im(ā ∂_m a)`. -/
noncomputable def momentum (a : ℝ × (Fin d → ℝ) → ℂ) (m : Fin d) (z : ℝ) : ℝ :=
  ∫ x, imInner a (grad a m) (z, x)

/-- `|∇_⊥ a|²`. -/
noncomputable def gradSq (a : ℝ × (Fin d → ℝ) → ℂ) : ℝ × (Fin d → ℝ) → ℝ :=
  fun p => ∑ j, reInner (grad a j) (grad a j) p

/-- The energy `H = ½∫|∇a|² - ½∫|a|⁴`. -/
noncomputable def energy (a : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ) : ℝ :=
  ∫ x, (gradSq a (z, x) / 2 - reInner a a (z, x) ^ 2 / 2)

/-- The second moment `∫r²|a|²`. -/
noncomputable def variance (a : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ) : ℝ :=
  ∫ x, (∑ k, x k ^ 2) * reInner a a (z, x)

/-- The rate `2∫ x·Im(ā ∇a)` of the second moment. -/
noncomputable def varianceRate (a : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ) : ℝ :=
  ∫ x, 2 * ∑ j, x j * imInner a (grad a j) (z, x)

namespace IsBeam

variable (h : IsBeam a)
include h

private theorem rapid_grad (j : Fin d) : IsRapid (grad a j) := h.rapid.deriv _

private theorem rapid_dt : IsRapid (dirDeriv timeDir a) := h.rapid.deriv _

private theorem dt_eq (p : ℝ × (Fin d → ℝ)) :
    dirDeriv timeDir a p = I * (laplacian a p / 2 + normSq (a p) * a p) := by
  linear_combination (-I) * h.equation p + (dirDeriv timeDir a p) * I_sq

private theorem comm_dt (j : Fin d) :
    dirDeriv timeDir (grad a j) = grad (dirDeriv timeDir a) j :=
  dirDeriv_comm _ _ h.rapid.smooth

private theorem isFastC1_gradSq : IsFastC1 (gradSq a) :=
  IsFastC1.sum _ fun j _ => (isRapid_reInner (h.rapid_grad j) (h.rapid_grad j)).isFastC1

private theorem isRapid_sq : IsRapid fun p => reInner a a p * reInner a a p :=
  (isRapid_reInner h.rapid h.rapid).mul (isRapid_reInner h.rapid h.rapid)

private theorem dirDeriv_sq (v p : ℝ × (Fin d → ℝ)) :
    dirDeriv v (fun p => reInner a a p * reInner a a p) p
      = 2 * reInner a a p * (reInner (dirDeriv v a) a p + reInner a (dirDeriv v a) p) := by
  have r := isRapid_reInner h.rapid h.rapid
  rw [dirDeriv_mul v r.differentiable r.differentiable, dirDeriv_reInner h.rapid h.rapid]
  ring

private theorem dirDeriv_gradSq (v p : ℝ × (Fin d → ℝ)) :
    dirDeriv v (gradSq a) p = ∑ j, (reInner (dirDeriv v (grad a j)) (grad a j) p
      + reInner (grad a j) (dirDeriv v (grad a j)) p) := by
  unfold gradSq
  rw [dirDeriv_sum _ fun j _ =>
    (isRapid_reInner (h.rapid_grad j) (h.rapid_grad j)).differentiable]
  exact Finset.sum_congr rfl fun j _ => dirDeriv_reInner (h.rapid_grad j) (h.rapid_grad j) _ _

/-- The balance of the density of power. -/
private theorem dt_density (p : ℝ × (Fin d → ℝ)) :
    dirDeriv timeDir (reInner a a) p
      = -∑ j, dirDeriv (spaceDir j) (imInner a (grad a j)) p := by
  have s : ∑ j, dirDeriv (spaceDir j) (imInner a (grad a j)) p
      = (conj (a p) * laplacian a p).im := by
    rw [laplacian, Finset.mul_sum, im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dirDeriv_imInner h.rapid (h.rapid_grad j)]
    simp only [imInner, mul_im, conj_re, conj_im]
    ring
  rw [s, dirDeriv_reInner h.rapid h.rapid]
  simp only [reInner, h.dt_eq, mul_re, mul_im, conj_re, conj_im, I_re, I_im, add_re, add_im,
    ofReal_re, ofReal_im, div_ofNat_re, div_ofNat_im]
  ring

/-- **Conservation of power.** -/
theorem power_eq (z w : ℝ) : power a z = power a w := by
  have d : ∀ z, HasDerivAt (power a) 0 z := by
    intro z
    have := hasDerivAt_integral_of_flux (isRapid_reInner h.rapid h.rapid).isFastC1
      (J := fun j p => (-1) * imInner a (grad a j) p)
      (fun j => (isRapid_imInner h.rapid (h.rapid_grad j)).isFastC1.const_mul _)
      (q := fun _ => 0) continuous_const (fun N R => ⟨0, fun z x _ => by simp⟩) (fun p => ?_) z
    · exact this.congr_deriv (integral_zero _ _)
    rw [h.dt_density, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dirDeriv_const_mul (isRapid_imInner h.rapid (h.rapid_grad j)).differentiable,
      neg_one_mul]
  exact is_const_of_deriv_eq_zero (fun z => (d z).differentiableAt) (fun z => (d z).deriv) z w

/-! ### Momentum -/

/-- The diagonal part `W = Im(ā ∂_z a) + |∇a|²/2 - |a|⁴/2` of the flux of momentum. -/
private noncomputable def stressDiag (a : ℝ × (Fin d → ℝ) → ℂ) : ℝ × (Fin d → ℝ) → ℝ :=
  fun p => imInner a (dirDeriv timeDir a) p + (1 / 2) * gradSq a p
    + (-(1 / 2)) * (reInner a a p * reInner a a p)

private theorem isFastC1_stressDiag : IsFastC1 (stressDiag a) :=
  ((isRapid_imInner h.rapid h.rapid_dt).isFastC1.add (h.isFastC1_gradSq.const_mul _)).add
    (h.isRapid_sq.isFastC1.const_mul _)

private theorem dirDeriv_stressDiag (v p : ℝ × (Fin d → ℝ)) :
    dirDeriv v (stressDiag a) p = dirDeriv v (imInner a (dirDeriv timeDir a)) p
      + (1 / 2) * dirDeriv v (gradSq a) p
      + (-(1 / 2)) * dirDeriv v (fun p => reInner a a p * reInner a a p) p := by
  have d1 := (isRapid_imInner h.rapid h.rapid_dt).differentiable
  have d2 := h.isFastC1_gradSq.contDiff.differentiable one_ne_zero
  have d3 := h.isRapid_sq.differentiable
  unfold stressDiag
  rw [dirDeriv_fun_add (d1.fun_add (d2.const_mul _)) (d3.const_mul _),
    dirDeriv_fun_add d1 (d2.const_mul _), dirDeriv_const_mul d2, dirDeriv_const_mul d3]

/-- The balance of the density of momentum:
`∂_z Im(ā ∂_m a) = ∂_m W - Σ_j ∂_j Re(∂_m ā ∂_j a)`. -/
private theorem dt_momentumDensity (m : Fin d) (p : ℝ × (Fin d → ℝ)) :
    dirDeriv timeDir (imInner a (grad a m)) p = dirDeriv (spaceDir m) (stressDiag a) p
      - ∑ j, dirDeriv (spaceDir j) (reInner (grad a m) (grad a j)) p := by
  have comm : ∀ j, dirDeriv (spaceDir m) (grad a j) p = grad (grad a m) j p := fun j =>
    congrFun (dirDeriv_comm _ _ h.rapid.smooth) p
  have flux : ∑ j, dirDeriv (spaceDir j) (reInner (grad a m) (grad a j)) p
      = (∑ j, reInner (grad (grad a m) j) (grad a j) p)
        + (conj (grad a m p) * laplacian a p).re := by
    rw [laplacian, Finset.mul_sum, re_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      dirDeriv_reInner (h.rapid_grad m) (h.rapid_grad j) _ _
  have gs : dirDeriv (spaceDir m) (gradSq a) p
      = 2 * ∑ j, reInner (grad (grad a m) j) (grad a j) p := by
    rw [h.dirDeriv_gradSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [reInner, comm, mul_re, conj_re, conj_im]
    ring
  rw [flux, h.dirDeriv_stressDiag, gs, h.dirDeriv_sq, dirDeriv_imInner h.rapid (h.rapid_grad m),
    dirDeriv_imInner h.rapid h.rapid_dt, h.comm_dt m]
  simp only [reInner, imInner, grad, h.dt_eq, mul_re, mul_im, conj_re, conj_im, I_re, I_im,
    add_re, add_im, ofReal_re, ofReal_im, div_ofNat_re, div_ofNat_im, normSq_apply]
  ring

/-- **Conservation of momentum.** -/
theorem momentum_eq (m : Fin d) (z w : ℝ) : momentum a m z = momentum a m w := by
  have d' : ∀ z, HasDerivAt (momentum a m) 0 z := by
    intro z
    have i : IsFastC1 (stressDiag a) := h.isFastC1_stressDiag
    have J : ∀ j, IsFastC1 fun p => (Pi.single m 1 : Fin d → ℝ) j * stressDiag a p
        + (-1) * reInner (grad a m) (grad a j) p := fun j =>
      (i.const_mul _).add
        ((isRapid_reInner (h.rapid_grad m) (h.rapid_grad j)).isFastC1.const_mul _)
    have := hasDerivAt_integral_of_flux (isRapid_imInner h.rapid (h.rapid_grad m)).isFastC1 J
      (q := fun _ => 0) continuous_const (fun N R => ⟨0, fun z x _ => by simp⟩) (fun p => ?_) z
    · exact this.congr_deriv (integral_zero _ _)
    have e : ∀ j, dirDeriv (spaceDir j) (fun p => (Pi.single m 1 : Fin d → ℝ) j * stressDiag a p
        + (-1) * reInner (grad a m) (grad a j) p) p
        = (Pi.single m 1 : Fin d → ℝ) j * dirDeriv (spaceDir j) (stressDiag a) p
          - dirDeriv (spaceDir j) (reInner (grad a m) (grad a j)) p := by
      intro j
      have d1 := i.contDiff.differentiable one_ne_zero
      have d2 := (isRapid_reInner (h.rapid_grad m) (h.rapid_grad j)).differentiable
      rw [dirDeriv_fun_add (d1.const_mul _) (d2.const_mul _), dirDeriv_const_mul d1,
        dirDeriv_const_mul d2]
      ring
    rw [h.dt_momentumDensity, add_zero, Finset.sum_congr rfl fun j _ => e j,
      Finset.sum_sub_distrib]
    simp [Pi.single_apply]
  exact is_const_of_deriv_eq_zero (fun z => (d' z).differentiableAt) (fun z => (d' z).deriv) z w

/-! ### Energy -/

private theorem isFastC1_energyDensity :
    IsFastC1 fun p => (1 / 2) * gradSq a p + (-(1 / 2)) * (reInner a a p * reInner a a p) :=
  (h.isFastC1_gradSq.const_mul _).add (h.isRapid_sq.isFastC1.const_mul _)

omit h in
private theorem energy_eq_integral (z : ℝ) : energy a z
    = ∫ x, ((1 / 2) * gradSq a (z, x)
      + (-(1 / 2)) * (reInner a a (z, x) * reInner a a (z, x))) :=
  integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

/-- **Conservation of energy.** -/
theorem energy_eq (z w : ℝ) : energy a z = energy a w := by
  have d' : ∀ z, HasDerivAt (energy a) 0 z := by
    intro z
    have := hasDerivAt_integral_of_flux h.isFastC1_energyDensity
      (J := fun j => reInner (grad a j) (dirDeriv timeDir a))
      (fun j => (isRapid_reInner (h.rapid_grad j) h.rapid_dt).isFastC1)
      (q := fun _ => 0) continuous_const (fun N R => ⟨0, fun z x _ => by simp⟩) (fun p => ?_) z
    · rw [funext (energy_eq_integral (a := a))]
      exact this.congr_deriv (integral_zero _ _)
    have d1 := h.isFastC1_gradSq.contDiff.differentiable one_ne_zero
    have d2 := h.isRapid_sq.differentiable
    have lhs : dirDeriv timeDir (fun p => (1 / 2) * gradSq a p
          + (-(1 / 2)) * (reInner a a p * reInner a a p)) p
        = (1 / 2) * dirDeriv timeDir (gradSq a) p
          + (-(1 / 2)) * dirDeriv timeDir (fun p => reInner a a p * reInner a a p) p := by
      rw [dirDeriv_fun_add (d1.const_mul _) (d2.const_mul _), dirDeriv_const_mul d1,
        dirDeriv_const_mul d2]
    have flux : ∑ j, dirDeriv (spaceDir j) (reInner (grad a j) (dirDeriv timeDir a)) p
        = (conj (laplacian a p) * dirDeriv timeDir a p).re
          + ∑ j, reInner (grad a j) (grad (dirDeriv timeDir a) j) p := by
      rw [laplacian, map_sum, Finset.sum_mul, re_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ =>
        dirDeriv_reInner (h.rapid_grad j) h.rapid_dt _ _
    have gs : dirDeriv timeDir (gradSq a) p
        = 2 * ∑ j, reInner (grad a j) (grad (dirDeriv timeDir a) j) p := by
      rw [h.dirDeriv_gradSq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h.comm_dt j]
      simp only [reInner, mul_re, conj_re, conj_im]
      ring
    rw [lhs, gs, h.dirDeriv_sq, flux, add_zero]
    simp only [reInner, h.dt_eq, mul_re, mul_im, conj_re, conj_im, I_re, I_im,
      add_re, add_im, ofReal_re, ofReal_im, div_ofNat_re, div_ofNat_im, normSq_apply]
    ring
  exact is_const_of_deriv_eq_zero (fun z => (d' z).differentiableAt) (fun z => (d' z).deriv) z w

/-! ### The second moment -/

omit h in
private theorem isFastC1_weighted {w : ℝ × (Fin d → ℝ) → ℝ} (hw : IsFastC1 w) :
    IsFastC1 fun p => ∑ k, p.2 k * (p.2 k * w p) :=
  IsFastC1.sum _ fun k _ => (hw.coord_mul k).coord_mul k

/-- The **first derivative of the second moment**: `V' = 2∫ x·Im(ā ∇a)`. -/
theorem hasDerivAt_variance (z : ℝ) : HasDerivAt (variance a) (varianceRate a z) z := by
  have rN := (isRapid_reInner h.rapid h.rapid).isFastC1
  have rJ : ∀ j, IsFastC1 (imInner a (grad a j)) := fun j =>
    (isRapid_imInner h.rapid (h.rapid_grad j)).isFastC1
  have q : IsFastC1 fun p => 2 * ∑ j, p.2 j * imInner a (grad a j) p :=
    (IsFastC1.sum _ fun j _ => (rJ j).coord_mul j).const_mul 2
  have e : variance a = fun z => ∫ x, ∑ k, x k * (x k * reInner a a (z, x)) := by
    funext z
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Finset.sum_mul, sq, mul_assoc]
  rw [e]
  refine hasDerivAt_integral_of_flux (isFastC1_weighted rN)
    (J := fun j p => (-1) * ∑ k, p.2 k * (p.2 k * imInner a (grad a j) p))
    (fun j => (isFastC1_weighted (rJ j)).const_mul _) q.contDiff.continuous q.decay
    (fun p => ?_) z
  -- derivatives of the weighted functions
  have weighted : ∀ {w : ℝ × (Fin d → ℝ) → ℝ}, Differentiable ℝ w → ∀ v,
      dirDeriv v (fun p => ∑ k, p.2 k * (p.2 k * w p)) p
        = (∑ k, p.2 k * p.2 k) * dirDeriv v w p + 2 * (∑ k, v.2 k * p.2 k) * w p := by
    intro w hw v
    have c : ∀ k : Fin d, Differentiable ℝ fun p : ℝ × (Fin d → ℝ) => p.2 k * w p :=
      differentiable_coord_mul hw
    rw [dirDeriv_sum _ fun k _ => differentiable_coord_mul (c k) k, Finset.sum_mul,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dirDeriv_coord_mul (c k), dirDeriv_coord_mul hw]
    ring
  have neg : ∀ j, dirDeriv (spaceDir j)
        (fun p => (-1) * ∑ k, p.2 k * (p.2 k * imInner a (grad a j) p)) p
      = -((∑ k, p.2 k * p.2 k) * dirDeriv (spaceDir j) (imInner a (grad a j)) p
        + 2 * p.2 j * imInner a (grad a j) p) := by
    intro j
    have dw := (isFastC1_weighted (rJ j)).contDiff.differentiable one_ne_zero
    have w' := weighted (isRapid_imInner h.rapid (h.rapid_grad j)).differentiable (spaceDir j)
    have s : ∑ k, (spaceDir j).2 k * p.2 k = p.2 j := by
      simp [spaceDir, Pi.single_apply]
    rw [s] at w'
    rw [← w']
    rw [dirDeriv_const_mul dw, neg_one_mul]
  have t : ∑ k, (timeDir (d := d)).2 k * p.2 k = 0 := by simp [timeDir]
  have m : ∑ j, 2 * p.2 j * imInner a (grad a j) p
      = 2 * ∑ j, p.2 j * imInner a (grad a j) p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [weighted (isRapid_reInner h.rapid h.rapid).differentiable, t, h.dt_density,
    Finset.sum_congr rfl fun j _ => neg j, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, m]
  ring

/-- The **second derivative of the second moment**: `V'' = ∫ (2|∇a|² - d|a|⁴)`. -/
theorem hasDerivAt_varianceRate (z : ℝ) : HasDerivAt (varianceRate a)
    (∫ x, (2 * gradSq a (z, x) + (-(d : ℝ)) * (reInner a a (z, x) * reInner a a (z, x)))) z := by
  have rW := h.isFastC1_stressDiag
  have rJ : ∀ j, IsFastC1 (imInner a (grad a j)) := fun j =>
    (isRapid_imInner h.rapid (h.rapid_grad j)).isFastC1
  have rT : ∀ m j, IsFastC1 (reInner (grad a m) (grad a j)) := fun m j =>
    (isRapid_reInner (h.rapid_grad m) (h.rapid_grad j)).isFastC1
  have rR : ∀ j, IsFastC1 (reInner a (grad a j)) := fun j =>
    (isRapid_reInner h.rapid (h.rapid_grad j)).isFastC1
  have hh : IsFastC1 fun p => 2 * ∑ m, p.2 m * imInner a (grad a m) p :=
    (IsFastC1.sum _ fun m _ => (rJ m).coord_mul m).const_mul 2
  have hJ : ∀ j, IsFastC1 fun p => 2 * (p.2 j * stressDiag a p)
      + (-2) * (∑ m, p.2 m * reInner (grad a m) (grad a j) p)
      + (-(d : ℝ)) * reInner a (grad a j) p := fun j =>
    (((rW.coord_mul j).const_mul _).add
      ((IsFastC1.sum _ fun m _ => (rT m j).coord_mul m).const_mul _)).add ((rR j).const_mul _)
  have q : IsFastC1 fun p => 2 * gradSq a p + (-(d : ℝ)) * (reInner a a p * reInner a a p) :=
    (h.isFastC1_gradSq.const_mul _).add (h.isRapid_sq.isFastC1.const_mul _)
  refine hasDerivAt_integral_of_flux hh hJ q.contDiff.continuous q.decay (fun p => ?_) z
  have dJ := fun m => (rJ m).contDiff.differentiable one_ne_zero
  have dW := rW.contDiff.differentiable one_ne_zero
  have dT := fun m j => (rT m j).contDiff.differentiable one_ne_zero
  have dR := fun j => (rR j).contDiff.differentiable one_ne_zero
  have cd : ∀ (k : Fin d) {w : ℝ × (Fin d → ℝ) → ℝ}, Differentiable ℝ w →
      Differentiable ℝ fun p => p.2 k * w p := fun k _ hw => differentiable_coord_mul hw k
  have lhs : dirDeriv timeDir (fun p => 2 * ∑ m, p.2 m * imInner a (grad a m) p) p
      = 2 * ∑ m, p.2 m * (dirDeriv (spaceDir m) (stressDiag a) p
        - ∑ j, dirDeriv (spaceDir j) (reInner (grad a m) (grad a j)) p) := by
    have c : dirDeriv timeDir (fun p => 2 * ∑ m, p.2 m * imInner a (grad a m) p) p
        = 2 * dirDeriv timeDir (fun p => ∑ m, p.2 m * imInner a (grad a m) p) p :=
      dirDeriv_const_mul (Differentiable.fun_sum fun m _ => cd m (dJ m)) _ _ _
    rw [c, dirDeriv_sum _ fun m _ => cd m (dJ m)]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [dirDeriv_coord_mul (dJ m), h.dt_momentumDensity]
    simp [timeDir]
  have flux : ∀ j, dirDeriv (spaceDir j) (fun p => 2 * (p.2 j * stressDiag a p)
        + (-2) * (∑ m, p.2 m * reInner (grad a m) (grad a j) p)
        + (-(d : ℝ)) * reInner a (grad a j) p) p
      = 2 * (stressDiag a p + p.2 j * dirDeriv (spaceDir j) (stressDiag a) p)
        - 2 * (reInner (grad a j) (grad a j) p
          + ∑ m, p.2 m * dirDeriv (spaceDir j) (reInner (grad a m) (grad a j)) p)
        - d * dirDeriv (spaceDir j) (reInner a (grad a j)) p := by
    intro j
    have s : dirDeriv (spaceDir j) (fun p => ∑ m, p.2 m * reInner (grad a m) (grad a j) p) p
        = reInner (grad a j) (grad a j) p
          + ∑ m, p.2 m * dirDeriv (spaceDir j) (reInner (grad a m) (grad a j)) p := by
      rw [dirDeriv_sum _ fun m _ => cd m (dT m j)]
      simp only [dirDeriv_coord_mul (dT _ j), Finset.sum_add_distrib]
      congr 1
      simp [spaceDir, Pi.single_apply]
    have c : dirDeriv (spaceDir j) (fun p => p.2 j * stressDiag a p) p
        = stressDiag a p + p.2 j * dirDeriv (spaceDir j) (stressDiag a) p := by
      rw [dirDeriv_coord_mul dW]
      simp [spaceDir]
    have d1 := cd j dW
    have d2 : Differentiable ℝ fun p => ∑ m, p.2 m * reInner (grad a m) (grad a j) p :=
      Differentiable.fun_sum fun m _ => cd m (dT m j)
    rw [← s, ← c, dirDeriv_fun_add ((d1.const_mul _).fun_add (d2.const_mul _))
        ((dR j).const_mul _), dirDeriv_fun_add (d1.const_mul _) (d2.const_mul _),
      dirDeriv_const_mul d1, dirDeriv_const_mul d2, dirDeriv_const_mul (dR j)]
    ring
  -- `W` is a divergence plus `|a|⁴/2`
  have W : stressDiag a p = (1 / 2) * ∑ j, dirDeriv (spaceDir j) (reInner a (grad a j)) p
      + reInner a a p * reInner a a p / 2 := by
    have s : ∑ j, dirDeriv (spaceDir j) (reInner a (grad a j)) p
        = gradSq a p + (conj (a p) * laplacian a p).re := by
      rw [laplacian, Finset.mul_sum, re_sum, gradSq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => dirDeriv_reInner h.rapid (h.rapid_grad j) _ _
    rw [s, stressDiag]
    simp only [reInner, imInner, h.dt_eq, mul_re, mul_im, conj_re, conj_im, I_re, I_im,
      add_re, add_im, ofReal_re, ofReal_im, div_ofNat_re, div_ofNat_im, normSq_apply]
    ring
  have swap : ∑ m, p.2 m * ∑ j, dirDeriv (spaceDir j) (reInner (grad a m) (grad a j)) p
      = ∑ j, ∑ m, p.2 m * dirDeriv (spaceDir j) (reInner (grad a m) (grad a j)) p := by
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have G : ∑ j, reInner (grad a j) (grad a j) p = gradSq a p := rfl
  rw [lhs, Finset.sum_congr rfl fun j _ => flux j]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [swap, G, W]
  ring

/-- **The virial identity**: `V'' = 4H + (2 - d)∫|a|⁴`. In two transverse dimensions
`V'' = 4H`. -/
theorem hasDerivAt_varianceRate_energy (z : ℝ) : HasDerivAt (varianceRate a)
    (4 * energy a z + (2 - d) * ∫ x, reInner a a (z, x) * reInner a a (z, x)) z := by
  refine (h.hasDerivAt_varianceRate z).congr_deriv ?_
  have i1 := integrable_of_decaysFast h.isFastC1_energyDensity.contDiff.continuous
    h.isFastC1_energyDensity.decay z
  have i2 := integrable_of_decaysFast h.isRapid_sq.smooth.continuous h.isRapid_sq.decaysFast z
  rw [energy_eq_integral, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.const_mul 4) (i2.const_mul _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

/-- **Collapse**: in `d ≥ 2` transverse dimensions every fast decaying solution that exists for all
`z` has nonnegative energy. A beam with `H < 0` cannot go on as a smooth and fast decaying one. -/
theorem energy_nonneg (hd : 2 ≤ d) : 0 ≤ energy a 0 := by
  by_contra hE
  rw [not_le] at hE
  set E := energy a 0 with hEdef
  set V := variance a with hV
  set W := varianceRate a with hW
  have dV : ∀ z, HasDerivAt V (W z) z := h.hasDerivAt_variance
  -- `V'' ≤ 4H`
  have rate : ∀ z, 0 ≤ z → W z ≤ W 0 + 4 * E * z := by
    have mono : Antitone fun z => W z - 4 * E * z := by
      have d' : ∀ z, HasDerivAt (fun z => W z - 4 * E * z)
          ((2 - d) * ∫ x, reInner a a (z, x) * reInner a a (z, x)) z := by
        intro z
        refine ((h.hasDerivAt_varianceRate_energy z).sub
          ((hasDerivAt_id z).const_mul (4 * E))).congr_deriv ?_
        rw [h.energy_eq z 0, ← hEdef]
        ring
      refine antitone_of_deriv_nonpos (fun z => (d' z).differentiableAt) fun z => ?_
      rw [(d' z).deriv]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (integral_nonneg fun x => mul_self_nonneg _)
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    intro z hz
    have := mono hz
    simp only [mul_zero, sub_zero] at this
    linarith
  have bound : ∀ z, 0 ≤ z → V z ≤ V 0 + W 0 * z + 2 * E * z ^ 2 := by
    have mono : AntitoneOn (fun z => V z - (W 0 * z + 2 * E * z ^ 2)) (Set.Ici 0) := by
      have d' : ∀ z, HasDerivAt (fun z => V z - (W 0 * z + 2 * E * z ^ 2))
          (W z - (W 0 + 4 * E * z)) z := by
        intro z
        refine ((dV z).sub (((hasDerivAt_id z).const_mul (W 0)).add
          (((hasDerivAt_id z).pow 2).const_mul (2 * E)))).congr_deriv ?_
        simp only [id_eq]
        push_cast
        ring
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun z _ => (d' z).continuousAt.continuousWithinAt)
        (fun z _ => (d' z).differentiableAt.differentiableWithinAt) fun z hz => ?_
      rw [interior_Ici] at hz
      rw [(d' z).deriv]
      linarith [rate z (le_of_lt hz)]
    intro z hz
    have := mono (Set.self_mem_Ici) hz hz
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      sub_zero] at this
    linarith
  have pos : ∀ z, 0 ≤ V z := by
    intro z
    refine integral_nonneg fun x => mul_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) ?_
    simp only [reInner, ← normSq_eq_conj_mul_self, ofReal_re]
    exact normSq_nonneg _
  -- a parabola that opens downwards becomes negative
  set z := 1 + (|V 0| + |W 0|) / (-E) with hz
  have h1 : 1 ≤ z := le_add_of_nonneg_right (div_nonneg (by positivity) (by linarith))
  have h2 : (-E) * z = -E + (|V 0| + |W 0|) := by
    rw [hz]
    have := hE.ne
    field_simp
    ring
  have h3 := bound z (by linarith)
  have h4 := pos z
  have h5 := le_abs_self (V 0)
  have h6 := le_abs_self (W 0)
  have h7 := abs_nonneg (V 0)
  have h8 := abs_nonneg (W 0)
  have h9 : (-E) * z * z = (-E + (|V 0| + |W 0|)) * z := by rw [h2]
  have z0 : (0 : ℝ) ≤ z := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 h7, mul_le_mul_of_nonneg_right h6 z0,
    mul_le_mul_of_nonneg_left h1 (neg_nonneg.2 hE.le)]

end IsBeam

end PhysicsMath.Optics.NonlinearOptics
