module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Electromagnetism.Electrostatics.Static
public import PhysicsMath.Mathematics.ParametricPartialDeriv
public import PhysicsMath.Mathematics.ProductRule
public import PhysicsMath.Mathematics.SegmentAverage

/-!
# Polarization and magnetization from the charges of molecules

A molecule is a finite family of charges with total charge zero, at the positions `X(t) + r_a(t)`.
Its charge and current, averaged over space with a weight `w`, are those of a polarization `P` and
a magnetization `M`:

`∑ q_a w(x - X - r_a) = -∇ · P`, `∑ q_a (X' + r_a') w(x - X - r_a) = ∂_t P + ∇ × M`,

where, with `R_s = X + s r_a` and `u_s = X' + s r_a'`,

`P = ∑ q_a ∫₀¹ r_a w(x - R_s) ds`, `M = ∑ q_a ∫₀¹ (r_a × u_s) w(x - R_s) ds`.

These are exact identities: no expansion in the size of the molecule, no limit and no statistical
assumption. They hold for every `C¹` weight.

## Physical assumptions
- None. The description of the matter is an input: it consists of point charges in neutral groups
  with `C²` trajectories. How they move is not used.

## Main definitions
- `Molecule`, `Molecule.chargeDensity`, `Molecule.currentDensity`
- `Molecule.polarization`, `Molecule.magnetization`

## Main results
- `Molecule.chargeDensity_eq_neg_div`
- `Molecule.currentDensity_eq`
- `Molecule.charge_conservation`: `∂_t ρ + ∇ · j = 0`

## References
- J. D. Jackson, *Classical Electrodynamics*, §6.6
- G. Russakoff, *A derivation of the macroscopic Maxwell equations*, Am. J. Phys. **38** (1970)
  1188
-/

@[expose] public section

open MeasureTheory intervalIntegral Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Matter

/-- A **neutral molecule**: finitely many charges `q_a` with `∑ q_a = 0`, at the positions
`X(t) + r_a(t)`. -/
structure Molecule where
  /-- The number of charges. -/
  size : ℕ
  /-- The charges `q_a`. -/
  charge : Fin size → ℝ
  /-- The molecule is neutral. -/
  neutral : ∑ a, charge a = 0
  /-- The reference point `X(t)` of the molecule. -/
  center : ℝ → Space
  /-- The position `r_a(t)` of a charge relative to the reference point. -/
  offset : Fin size → ℝ → Space
  contDiff_center : ContDiff ℝ 2 center
  contDiff_offset : ∀ a, ContDiff ℝ 2 (offset a)

/-! ### The weight carried along a moving point -/

variable {w : Space → ℝ}

/-- The weight `w(x - Y(t))` of a point at `Y(t)`, seen at the event `(t, x)`. -/
def movingWeight (w : Space → ℝ) (Y : ℝ → Space) (p : FourVector) : ℝ :=
  w (spatial p - Y (p 0))

theorem contDiff_time {n : ℕ∞ω} : ContDiff ℝ n fun p : FourVector => p 0 :=
  contDiff_pi.1 (contDiff_id (E := FourVector)) 0

theorem contDiff_movingWeight {n : ℕ∞ω} (hw : ContDiff ℝ n w) {Y : ℝ → Space}
    (hY : ContDiff ℝ n Y) : ContDiff ℝ n (movingWeight w Y) :=
  hw.comp (spatial.contDiff.sub (hY.comp contDiff_time))

/-- `∂_j w(x - Y) = (∂_j w)(x - Y)`. -/
theorem partialDeriv_succ_movingWeight (hw : ContDiff ℝ 1 w) {Y : ℝ → Space}
    (hY : ContDiff ℝ 1 Y) (j : Fin 3) (p : FourVector) :
    partialDeriv j.succ (movingWeight w Y) p = partialDeriv j w (spatial p - Y (p 0)) := by
  have h : HasFDerivAt (movingWeight w Y) ((fderiv ℝ w (spatial p - Y (p 0))).comp
      (spatial - (fderiv ℝ Y (p 0)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0))) p := by
    refine (hw.differentiable one_ne_zero _).hasFDerivAt.comp p ?_
    exact spatial.hasFDerivAt.sub (((hY.differentiable one_ne_zero (p 0)).hasFDerivAt).comp p
      (hasFDerivAt_apply 0 p))
  have h1 : spatial (Pi.single j.succ 1) = Pi.single j 1 := by
    funext k
    simp [Pi.single_apply, Fin.succ_inj]
  simp [partialDeriv, h.fderiv, h1, (Fin.succ_ne_zero j).symm]

/-- `∂_t w(x - Y(t)) = -Y' · ∇w`. -/
theorem partialDeriv_zero_movingWeight (hw : ContDiff ℝ 1 w) {Y : ℝ → Space}
    (hY : ContDiff ℝ 1 Y) (p : FourVector) :
    partialDeriv 0 (movingWeight w Y) p
      = -∑ j, deriv Y (p 0) j * partialDeriv j w (spatial p - Y (p 0)) := by
  have h : HasFDerivAt (movingWeight w Y) ((fderiv ℝ w (spatial p - Y (p 0))).comp
      (spatial - (fderiv ℝ Y (p 0)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0))) p := by
    refine (hw.differentiable one_ne_zero _).hasFDerivAt.comp p ?_
    exact spatial.hasFDerivAt.sub (((hY.differentiable one_ne_zero (p 0)).hasFDerivAt).comp p
      (hasFDerivAt_apply 0 p))
  have h1 : spatial (Pi.single 0 1) = 0 := by
    funext k
    simp [Fin.succ_ne_zero]
  have h2 : fderiv ℝ Y (p 0) 1 = deriv Y (p 0) := fderiv_apply_one_eq_deriv
  rw [partialDeriv, h.fderiv]
  simp [h1, h2, fderiv_apply_eq_sum w]

namespace Molecule

variable (m : Molecule)

/-- The point `R_s = X + s r_a` of the segment from the reference point to the charge. -/
def point (a : Fin m.size) (s t : ℝ) : Space :=
  m.center t + s • m.offset a t

/-- The velocity `u_s = X' + s r_a'` of that point. -/
noncomputable def velocity (a : Fin m.size) (s t : ℝ) : Space :=
  deriv m.center t + s • deriv (m.offset a) t

/-- The **averaged charge density** `∑ q_a w(x - X - r_a)` of the molecule. -/
def chargeDensity (w : Space → ℝ) (p : FourVector) : ℝ :=
  ∑ a, m.charge a * movingWeight w (m.point a 1) p

/-- The **averaged current density** `∑ q_a (X' + r_a') w(x - X - r_a)` of the molecule. -/
noncomputable def currentDensity (w : Space → ℝ) (p : FourVector) : Space :=
  fun i => ∑ a, m.charge a * (m.velocity a 1 (p 0) i * movingWeight w (m.point a 1) p)

/-- The **polarization** `∑ q_a ∫₀¹ r_a w(x - R_s) ds`. -/
noncomputable def polarization (w : Space → ℝ) (p : FourVector) : Space :=
  fun i => ∑ a, m.charge a
    * ∫ s in (0 : ℝ)..1, m.offset a (p 0) i * movingWeight w (m.point a s) p

/-- The **magnetization** `∑ q_a ∫₀¹ (r_a × u_s) w(x - R_s) ds`. -/
noncomputable def magnetization (w : Space → ℝ) (p : FourVector) : Space :=
  fun i => ∑ a, m.charge a * ∫ s in (0 : ℝ)..1,
    (m.offset a (p 0) ⨯₃ m.velocity a s (p 0)) i * movingWeight w (m.point a s) p

theorem contDiff_point {n : ℕ∞ω} (hn : n ≤ 2) (a : Fin m.size) (s : ℝ) :
    ContDiff ℝ n (m.point a s) :=
  (m.contDiff_center.of_le hn).add ((m.contDiff_offset a).of_le hn |>.const_smul s)

theorem contDiff_deriv_center : ContDiff ℝ 1 (deriv m.center) :=
  ContDiff.deriv' (n := 1) m.contDiff_center

theorem contDiff_deriv_offset (a : Fin m.size) : ContDiff ℝ 1 (deriv (m.offset a)) :=
  ContDiff.deriv' (n := 1) (m.contDiff_offset a)

/-! ### The integrands, jointly in the event and the parameter `s` -/

theorem contDiff_weight_point (hw : ContDiff ℝ 1 w) (a : Fin m.size) :
    ContDiff ℝ 1 fun z : FourVector × ℝ => movingWeight w (m.point a z.2) z.1 := by
  have ht : ContDiff ℝ 1 fun z : FourVector × ℝ => z.1 0 := contDiff_time.comp contDiff_fst
  exact hw.comp ((spatial.contDiff.comp contDiff_fst).sub
    (((m.contDiff_center.of_le one_le_two).comp ht).add
      (contDiff_snd.smul (((m.contDiff_offset a).of_le one_le_two).comp ht))))

theorem contDiff_offset_time (a : Fin m.size) (i : Fin 3) :
    ContDiff ℝ 1 fun z : FourVector × ℝ => m.offset a (z.1 0) i :=
  contDiff_pi.1 (((m.contDiff_offset a).of_le one_le_two).comp
    (contDiff_time.comp contDiff_fst)) i

theorem contDiff_velocity_time (a : Fin m.size) (i : Fin 3) :
    ContDiff ℝ 1 fun z : FourVector × ℝ => m.velocity a z.2 (z.1 0) i := by
  have ht : ContDiff ℝ 1 fun z : FourVector × ℝ => z.1 0 := contDiff_time.comp contDiff_fst
  exact contDiff_pi.1 ((m.contDiff_deriv_center.comp ht).add
    (contDiff_snd.smul ((m.contDiff_deriv_offset a).comp ht))) i

theorem contDiff_cross_time (a : Fin m.size) (i : Fin 3) :
    ContDiff ℝ 1 fun z : FourVector × ℝ =>
      (m.offset a (z.1 0) ⨯₃ m.velocity a z.2 (z.1 0)) i := by
  have hr := fun j => m.contDiff_offset_time a j
  have hu := fun j => m.contDiff_velocity_time a j
  fin_cases i <;> simp only [cross_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] <;>
    exact ((hr _).mul (hu _)).sub ((hr _).mul (hu _))

/-! ### Derivatives of the polarization and the magnetization -/

/-- A component of `P` or `M`: the sum over the charges of the integral of `g` times the weight. -/
theorem partialDeriv_sum_integral {g : Fin m.size → FourVector × ℝ → ℝ}
    (hg : ∀ a, ContDiff ℝ 1 (g a)) (μ : Fin 4) (p : FourVector) :
    partialDeriv μ (fun q => ∑ a, m.charge a * ∫ s in (0 : ℝ)..1, g a (q, s)) p
      = ∑ a, m.charge a * ∫ s in (0 : ℝ)..1, partialDeriv μ (fun q => g a (q, s)) p := by
  have hd : ∀ a, DifferentiableAt ℝ (fun q => ∫ s in (0 : ℝ)..1, g a (q, s)) p := fun a =>
    differentiable_intervalIntegral (hg a) p
  rw [partialDeriv_sum (f := fun a q => m.charge a * ∫ s in (0 : ℝ)..1, g a (q, s))
    fun a _ => (hd a).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [partialDeriv_const_mul _ (hd a), partialDeriv_intervalIntegral (hg a)]

theorem partialDeriv_succ_offset_mul (hw : ContDiff ℝ 1 w) (a : Fin m.size) (s : ℝ)
    (c : ℝ → ℝ) (hc : Differentiable ℝ c) (j : Fin 3) (p : FourVector) :
    partialDeriv j.succ (fun q => c (q 0) * movingWeight w (m.point a s) q) p
      = c (p 0) * partialDeriv j w (spatial p - m.point a s (p 0)) := by
  have hR := m.contDiff_point one_le_two a s
  have hct : DifferentiableAt ℝ (fun q : FourVector => c (q 0)) p :=
    (hc _).comp p (differentiableAt_apply 0 p)
  have h0 : partialDeriv j.succ (fun q : FourVector => c (q 0)) p = 0 := by
    have h : HasFDerivAt (fun q : FourVector => c (q 0)) _ p :=
      (hc (p 0)).hasFDerivAt.comp p (hasFDerivAt_apply 0 p)
    simp [partialDeriv, h.fderiv, (Fin.succ_ne_zero j).symm]
  rw [partialDeriv_mul hct ((contDiff_movingWeight hw hR).differentiable one_ne_zero p), h0,
    partialDeriv_succ_movingWeight hw hR]
  ring

theorem partialDeriv_zero_offset_mul (hw : ContDiff ℝ 1 w) (a : Fin m.size) (s : ℝ) (i : Fin 3)
    (p : FourVector) :
    partialDeriv 0 (fun q => m.offset a (q 0) i * movingWeight w (m.point a s) q) p
      = deriv (m.offset a) (p 0) i * movingWeight w (m.point a s) p
        - m.offset a (p 0) i * ∑ j, m.velocity a s (p 0) j
          * partialDeriv j w (spatial p - m.point a s (p 0)) := by
  have hR := m.contDiff_point one_le_two a s
  have hr : Differentiable ℝ (m.offset a) := (m.contDiff_offset a).differentiable two_ne_zero
  have hX : Differentiable ℝ m.center := m.contDiff_center.differentiable two_ne_zero
  have hc : Differentiable ℝ fun t => m.offset a t i := differentiable_pi.1 hr i
  have hct : DifferentiableAt ℝ (fun q : FourVector => m.offset a (q 0) i) p :=
    (hc _).comp p (differentiableAt_apply 0 p)
  have h0 : partialDeriv 0 (fun q : FourVector => m.offset a (q 0) i) p
      = deriv (m.offset a) (p 0) i := by
    have h : HasFDerivAt (fun q : FourVector => m.offset a (q 0) i) _ p :=
      (hc (p 0)).hasFDerivAt.comp (f := fun q : FourVector => q 0) p (hasFDerivAt_apply 0 p)
    have h' : deriv (fun t => m.offset a t i) (p 0) = deriv (m.offset a) (p 0) i :=
      (hasDerivAt_pi.1 (hr (p 0)).hasDerivAt i).deriv
    rw [partialDeriv, h.fderiv, ← h']
    simp
  have hu : deriv (m.point a s) (p 0) = m.velocity a s (p 0) :=
    ((hX (p 0)).hasDerivAt.add ((hr (p 0)).hasDerivAt.const_smul s)).deriv
  rw [partialDeriv_mul hct ((contDiff_movingWeight hw hR).differentiable one_ne_zero p), h0,
    partialDeriv_zero_movingWeight hw hR, hu]
  ring

/-! ### The derivative along the segment -/

theorem hasDerivAt_weight_point (hw : ContDiff ℝ 1 w) (a : Fin m.size) (s : ℝ) (p : FourVector) :
    HasDerivAt (fun s => movingWeight w (m.point a s) p)
      (-∑ j, m.offset a (p 0) j * partialDeriv j w (spatial p - m.point a s (p 0))) s := by
  have h1 : HasDerivAt (fun s => spatial p - m.point a s (p 0)) (-m.offset a (p 0)) s := by
    have h := (((hasDerivAt_id s).smul_const (m.offset a (p 0))).const_add
      (m.center (p 0))).const_sub (spatial p)
    simpa only [point, id_eq, one_smul] using h
  have h := (hw.differentiable one_ne_zero
    (spatial p - m.point a s (p 0))).hasFDerivAt.comp_hasDerivAt s h1
  rw [map_neg, fderiv_apply_eq_sum] at h
  exact h

theorem continuous_partialDeriv_point (hw : ContDiff ℝ 1 w) (a : Fin m.size) (j : Fin 3)
    (p : FourVector) :
    Continuous fun s => partialDeriv j w (spatial p - m.point a s (p 0)) :=
  (continuous_partialDeriv hw).comp
    (continuous_const.sub (continuous_const.add (continuous_id.smul continuous_const)))

theorem continuous_weight_point (hw : ContDiff ℝ 1 w) (a : Fin m.size) (p : FourVector) :
    Continuous fun s => movingWeight w (m.point a s) p :=
  hw.continuous.comp
    (continuous_const.sub (continuous_const.add (continuous_id.smul continuous_const)))

/-- Neutrality removes every term that does not depend on the charge. -/
theorem sum_charge_mul_sub (f : Fin m.size → ℝ) (c : ℝ) :
    ∑ a, m.charge a * (f a - c) = ∑ a, m.charge a * f a := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, m.neutral, zero_mul, sub_zero]

theorem movingWeight_point_zero (a b : Fin m.size) (p : FourVector) :
    movingWeight w (m.point a 0) p = movingWeight w (m.point b 0) p := by
  simp only [movingWeight, point, zero_smul]

/-- **The bound charge**: the averaged charge density of a neutral molecule is `-∇ · P`. -/
theorem chargeDensity_eq_neg_div (hw : ContDiff ℝ 1 w) (p : FourVector) :
    m.chargeDensity w p = -spatialDiv (m.polarization w) p := by
  have hg : ∀ (i : Fin 3) (a : Fin m.size), ContDiff ℝ 1 fun z : FourVector × ℝ =>
      m.offset a (z.1 0) i * movingWeight w (m.point a z.2) z.1 := fun i a =>
    (m.contDiff_offset_time a i).mul (m.contDiff_weight_point hw a)
  have hr : ∀ a, Differentiable ℝ (m.offset a) := fun a =>
    (m.contDiff_offset a).differentiable two_ne_zero
  have hD : ∀ i : Fin 3, partialDeriv i.succ (fun y => m.polarization w y i) p
      = ∑ a, m.charge a * ∫ s in (0 : ℝ)..1,
          m.offset a (p 0) i * partialDeriv i w (spatial p - m.point a s (p 0)) := by
    intro i
    refine (m.partialDeriv_sum_integral (hg i) i.succ p).trans ?_
    refine Finset.sum_congr rfl fun a _ => congrArg _ (integral_congr fun s _ => ?_)
    exact m.partialDeriv_succ_offset_mul hw a s (fun t => m.offset a t i)
      (differentiable_pi.1 (hr a) i) i p
  have hint : ∀ (a : Fin m.size) (i : Fin 3), IntervalIntegrable
      (fun s => m.offset a (p 0) i * partialDeriv i w (spatial p - m.point a s (p 0)))
      volume 0 1 := fun a i =>
    (continuous_const.mul (m.continuous_partialDeriv_point hw a i p)).intervalIntegrable _ _
  have hftc : ∀ a : Fin m.size, ∑ i, ∫ s in (0 : ℝ)..1,
        m.offset a (p 0) i * partialDeriv i w (spatial p - m.point a s (p 0))
      = -(movingWeight w (m.point a 1) p - movingWeight w (m.point a 0) p) := by
    intro a
    have hc : Continuous fun s => -∑ j, m.offset a (p 0) j
        * partialDeriv j w (spatial p - m.point a s (p 0)) :=
      (continuous_finsetSum _ fun j _ => continuous_const.mul
        (m.continuous_partialDeriv_point hw a j p)).neg
    have h := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun s _ => m.hasDerivAt_weight_point hw a s p) (hc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_neg, integral_finsetSum fun j _ => hint a j] at h
    rw [← h, neg_neg]
  simp only [spatialDiv, hD]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hftc, mul_neg, Finset.sum_neg_distrib, neg_neg]
  unfold chargeDensity
  rcases Nat.eq_zero_or_pos m.size with h0 | h0
  · have : IsEmpty (Fin m.size) := by
      rw [h0]
      infer_instance
    simp
  · simp only [m.movingWeight_point_zero _ ⟨0, h0⟩, sum_charge_mul_sub]

/-- **The bound current**: the averaged current density of a neutral molecule is
`∂_t P + ∇ × M`. -/
theorem currentDensity_eq (hw : ContDiff ℝ 1 w) (p : FourVector) (i : Fin 3) :
    m.currentDensity w p i
      = partialDeriv 0 (fun y => m.polarization w y i) p
        + spatialCurl (m.magnetization w) p i := by
  set r : Fin m.size → Fin 3 → ℝ := fun a => m.offset a (p 0) with hr
  set r' : Fin m.size → Fin 3 → ℝ := fun a => deriv (m.offset a) (p 0) with hr'
  set u : Fin m.size → ℝ → Fin 3 → ℝ := fun a s => m.velocity a s (p 0) with hu
  set W : Fin m.size → ℝ → ℝ := fun a s => movingWeight w (m.point a s) p with hW
  set D : Fin m.size → ℝ → Fin 3 → ℝ := fun a s j =>
    partialDeriv j w (spatial p - m.point a s (p 0)) with hD
  have hWc : ∀ a, Continuous (W a) := fun a => m.continuous_weight_point hw a p
  have hDc : ∀ a j, Continuous fun s => D a s j := fun a j =>
    m.continuous_partialDeriv_point hw a j p
  have huc : ∀ a j, Continuous fun s => u a s j := fun a j =>
    (continuous_apply j).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hP : partialDeriv 0 (fun y => m.polarization w y i) p
      = ∑ a, m.charge a * ∫ s in (0 : ℝ)..1,
          (r' a i * W a s - r a i * ∑ j, u a s j * D a s j) := by
    refine (m.partialDeriv_sum_integral (g := fun a z =>
      m.offset a (z.1 0) i * movingWeight w (m.point a z.2) z.1)
      (fun a => (m.contDiff_offset_time a i).mul (m.contDiff_weight_point hw a)) 0 p).trans ?_
    refine Finset.sum_congr rfl fun a _ => congrArg _ (integral_congr fun s _ => ?_)
    exact m.partialDeriv_zero_offset_mul hw a s i p
  have hM : ∀ j k : Fin 3, partialDeriv j.succ (fun y => m.magnetization w y k) p
      = ∑ a, m.charge a * ∫ s in (0 : ℝ)..1, (r a ⨯₃ u a s) k * D a s j := by
    intro j k
    refine (m.partialDeriv_sum_integral (g := fun a z =>
      (m.offset a (z.1 0) ⨯₃ m.velocity a z.2 (z.1 0)) k * movingWeight w (m.point a z.2) z.1)
      (fun a => (m.contDiff_cross_time a k).mul (m.contDiff_weight_point hw a)) j.succ p).trans ?_
    refine Finset.sum_congr rfl fun a _ => congrArg _ (integral_congr fun s _ => ?_)
    have hcd : Differentiable ℝ fun t => (m.offset a t ⨯₃ m.velocity a s t) k := by
      have hr1 : ∀ n, Differentiable ℝ fun t => m.offset a t n := fun n =>
        differentiable_pi.1 ((m.contDiff_offset a).differentiable two_ne_zero) n
      have hu1 : ∀ n, Differentiable ℝ fun t => m.velocity a s t n := fun n =>
        differentiable_pi.1 ((m.contDiff_deriv_center.differentiable one_ne_zero).add
          (((m.contDiff_deriv_offset a).differentiable one_ne_zero).const_smul s)) n
      fin_cases k <;> simp only [cross_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val] <;>
        exact ((hr1 _).mul (hu1 _)).sub ((hr1 _).mul (hu1 _))
    exact m.partialDeriv_succ_offset_mul hw a s
      (fun t => (m.offset a t ⨯₃ m.velocity a s t) k) hcd j p
  -- The curl of `M` as one sum over the charges.
  have hcross : ∀ (a : Fin m.size) (j k : Fin 3),
      Continuous fun s => (r a ⨯₃ u a s) k * D a s j := by
    intro a j k
    refine Continuous.mul ?_ (hDc a j)
    fin_cases k <;> simp only [cross_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val] <;>
      exact (continuous_const.mul (huc a _)).sub (continuous_const.mul (huc a _))
  have hcurl : ∀ j k : Fin 3, partialDeriv j.succ (fun y => m.magnetization w y k) p
      - partialDeriv k.succ (fun y => m.magnetization w y j) p
      = ∑ a, m.charge a * ∫ s in (0 : ℝ)..1,
          ((r a ⨯₃ u a s) k * D a s j - (r a ⨯₃ u a s) j * D a s k) := by
    intro j k
    rw [hM, hM, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_sub, intervalIntegral.integral_sub ((hcross a j k).intervalIntegrable _ _)
      ((hcross a k j).intervalIntegrable _ _)]
  -- The sum is the derivative of `u_s w(x - R_s)` along the segment.
  have hftc : ∀ a : Fin m.size, ∫ s in (0 : ℝ)..1, (r' a i * W a s - u a s i * ∑ j, r a j * D a s j)
      = u a 1 i * W a 1 - u a 0 i * W a 0 := by
    intro a
    refine integral_eq_sub_of_hasDerivAt (f := fun s => u a s i * W a s) (fun s _ => ?_)
      (((continuous_const.mul (hWc a)).sub ((huc a i).mul (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (hDc a j)))).intervalIntegrable _ _)
    have h1 : HasDerivAt (fun s => u a s i) (r' a i) s := by
      have h := ((hasDerivAt_id s).smul_const (r' a)).const_add (deriv m.center (p 0))
      rw [one_smul] at h
      exact hasDerivAt_pi.1 h i
    refine (h1.mul (m.hasDerivAt_weight_point hw a s p)).congr_deriv ?_
    simp only [hr, hu, hW, hD]
    ring
  have hsum : partialDeriv 0 (fun y => m.polarization w y i) p
        + spatialCurl (m.magnetization w) p i
      = ∑ a, m.charge a * ∫ s in (0 : ℝ)..1, (r' a i * W a s - u a s i * ∑ j, r a j * D a s j) := by
    have hPint : ∀ a, IntervalIntegrable
        (fun s => r' a i * W a s - r a i * ∑ j, u a s j * D a s j) volume 0 1 := fun a =>
      ((continuous_const.mul (hWc a)).sub (continuous_const.mul (continuous_finsetSum _
        fun j _ => (huc a j).mul (hDc a j)))).intervalIntegrable _ _
    have key : ∀ j k : Fin 3, (∀ a s, r' a i * W a s - r a i * (∑ n, u a s n * D a s n)
          + ((r a ⨯₃ u a s) k * D a s j - (r a ⨯₃ u a s) j * D a s k)
          = r' a i * W a s - u a s i * ∑ n, r a n * D a s n) →
        partialDeriv 0 (fun y => m.polarization w y i) p
          + (partialDeriv j.succ (fun y => m.magnetization w y k) p
            - partialDeriv k.succ (fun y => m.magnetization w y j) p)
        = ∑ a, m.charge a * ∫ s in (0 : ℝ)..1,
            (r' a i * W a s - u a s i * ∑ n, r a n * D a s n) := by
      intro j k h
      rw [hP, hcurl, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h2 : IntervalIntegrable
          (fun s => (r a ⨯₃ u a s) k * D a s j - (r a ⨯₃ u a s) j * D a s k) volume 0 1 := by
        have hc : Continuous fun s => (r a ⨯₃ u a s) k * D a s j - (r a ⨯₃ u a s) j * D a s k :=
          (hcross a j k).sub (hcross a k j)
        exact hc.intervalIntegrable _ _
      rw [← mul_add, ← intervalIntegral.integral_add (hPint a) h2]
      exact congrArg _ (integral_congr fun s _ => h a s)
    fin_cases i
    · refine key 1 2 fun a s => ?_
      simp only [cross_apply, Fin.sum_univ_three, Matrix.cons_val, Fin.zero_eta]
      ring
    · refine key 2 0 fun a s => ?_
      simp only [cross_apply, Fin.sum_univ_three, Matrix.cons_val, Fin.mk_one]
      ring
    · refine key 0 1 fun a s => ?_
      simp only [cross_apply, Fin.sum_univ_three, Matrix.cons_val, Fin.reduceFinMk]
      ring
  rw [hsum]
  simp only [hftc]
  unfold currentDensity
  rcases Nat.eq_zero_or_pos m.size with h0 | h0
  · have : IsEmpty (Fin m.size) := by
      rw [h0]
      infer_instance
    simp
  · have h0' : ∀ a, u a 0 i * W a 0 = u ⟨0, h0⟩ 0 i * W ⟨0, h0⟩ 0 := fun a => by
      simp only [hu, hW, velocity, zero_smul, m.movingWeight_point_zero a ⟨0, h0⟩]
    simp only [h0', sum_charge_mul_sub]
    rfl

/-- The averaged charge of a molecule is conserved: `∂_t ρ + ∇ · j = 0`. -/
theorem charge_conservation (hw : ContDiff ℝ 1 w) (p : FourVector) :
    partialDeriv 0 (m.chargeDensity w) p + spatialDiv (m.currentDensity w) p = 0 := by
  have hR : ∀ a, ContDiff ℝ 1 (m.point a 1) := fun a => m.contDiff_point one_le_two a 1
  have hW : ∀ a, DifferentiableAt ℝ (movingWeight w (m.point a 1)) p := fun a =>
    (contDiff_movingWeight hw (hR a)).differentiable one_ne_zero p
  have hr : ∀ a, Differentiable ℝ (m.offset a) := fun a =>
    (m.contDiff_offset a).differentiable two_ne_zero
  have hX : Differentiable ℝ m.center := m.contDiff_center.differentiable two_ne_zero
  have hu : ∀ a, deriv (m.point a 1) (p 0) = m.velocity a 1 (p 0) := fun a =>
    ((hX (p 0)).hasDerivAt.add ((hr a (p 0)).hasDerivAt.const_smul (1 : ℝ))).deriv
  have h0 : partialDeriv 0 (m.chargeDensity w) p = -∑ a, m.charge a
      * ∑ j, m.velocity a 1 (p 0) j * partialDeriv j w (spatial p - m.point a 1 (p 0)) := by
    unfold chargeDensity
    rw [partialDeriv_sum (f := fun a q => m.charge a * movingWeight w (m.point a 1) q)
      fun a _ => (hW a).const_mul _, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [partialDeriv_const_mul _ (hW a), partialDeriv_zero_movingWeight hw (hR a), hu, mul_neg]
  have hj : ∀ j : Fin 3, partialDeriv j.succ (fun y => m.currentDensity w y j) p
      = ∑ a, m.charge a * (m.velocity a 1 (p 0) j
          * partialDeriv j w (spatial p - m.point a 1 (p 0))) := by
    intro j
    have hc : ∀ a, Differentiable ℝ fun t => m.velocity a 1 t j := fun a =>
      differentiable_pi.1 ((m.contDiff_deriv_center.differentiable one_ne_zero).add
        (((m.contDiff_deriv_offset a).differentiable one_ne_zero).const_smul (1 : ℝ))) j
    have hd : ∀ a, DifferentiableAt ℝ
        (fun q : FourVector => m.velocity a 1 (q 0) j * movingWeight w (m.point a 1) q) p :=
      fun a => ((hc a _).comp p (differentiableAt_apply 0 p)).mul (hW a)
    unfold currentDensity
    rw [partialDeriv_sum (f := fun a q => m.charge a
      * (m.velocity a 1 (q 0) j * movingWeight w (m.point a 1) q))
      fun a _ => (hd a).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [partialDeriv_const_mul _ (hd a),
      m.partialDeriv_succ_offset_mul hw a 1 (fun t => m.velocity a 1 t j) (hc a)]
  simp only [spatialDiv, hj, h0]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, neg_add_cancel]

theorem differentiable_polarization (hw : ContDiff ℝ 1 w) (i : Fin 3) :
    Differentiable ℝ fun y => m.polarization w y i := by
  refine Differentiable.fun_sum fun a _ => Differentiable.const_mul ?_ _
  exact differentiable_intervalIntegral (f := fun z =>
    m.offset a (z.1 0) i * movingWeight w (m.point a z.2) z.1)
    ((m.contDiff_offset_time a i).mul (m.contDiff_weight_point hw a))

theorem differentiable_magnetization (hw : ContDiff ℝ 1 w) (i : Fin 3) :
    Differentiable ℝ fun y => m.magnetization w y i := by
  refine Differentiable.fun_sum fun a _ => Differentiable.const_mul ?_ _
  exact differentiable_intervalIntegral (f := fun z =>
    (m.offset a (z.1 0) ⨯₃ m.velocity a z.2 (z.1 0)) i * movingWeight w (m.point a z.2) z.1)
    ((m.contDiff_cross_time a i).mul (m.contDiff_weight_point hw a))

end Molecule

end PhysicsMath.Electromagnetism.Matter
