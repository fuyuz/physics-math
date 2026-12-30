module

public import PhysicsMath.Mathematics.RegulatedRadialIntegrals
public import PhysicsMath.ParticlePhysics.VacuumPolarization.Loop

/-!
# The polarization tensor of the vacuum: the photon stays massless

The integral over the space part of the loop, after `Loop.lean`. With the two conditions of Pauli
and Villars it converges absolutely, and

`Π^{μν}(q) = (q² η^{μν} - q^μ q^ν) Π(q²) + (i e² ε/4π²) η^{μν} ∫₀¹ ∑ c_i log (Δ_i - iε) dx`,

`Π(q²) = (2α/π) ∫₀¹ x (1-x) ∑ c_i log (Δ_i - iε) dx`, `Δ_i = m_i² - x (1-x) q²`,

with the principal logarithm, for every real four-vector `q`, spacelike, timelike or zero. The
part that is not transverse is the flux of a vector field through a sphere at infinity, which the
two conditions make vanish. The term with `ε` remains at finite `ε` because the numerators contain
`Δ` and the denominators `Δ - iε`; in the limit `ε → 0⁺` the tensor is transverse.

## Physical assumptions
The amplitude of the loop (Feynman's rules), the regularization of Pauli and Villars and the order
of the integrals are inputs that describe the interaction; no postulate is added.

## Main definitions
- `polarization α c m ε q²`: `Π(q²)` at finite `ε`

## Main results
- `integrable_loop_space`: the integral over space converges absolutely
- `vacuumPolarizationTensor_eq`: the value of the tensor; `Transversality.lean` has the limit
  `ε → 0⁺`

## Not covered
The regularization with only `∑ c_i = 0`, which gives a term that breaks gauge invariance.

## References
- J. Schwinger, *Quantum Electrodynamics. II. Vacuum Polarization and Self-Energy*, Phys. Rev.
  75, 651 (1949)
- W. Pauli, F. Villars, *On the Invariant Regularization in Relativistic Quantum Theory*,
  Rev. Mod. Phys. 21, 434 (1949)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §7.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.VacuumPolarization

open Matrix Complex MeasureTheory Set Filter PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.RadiativeCorrections
open scoped Real Topology

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}
  {ι : Type*} [Fintype ι] (c m : ι → ℝ)

/-- **The polarization function** `Π(q²) = (2α/π) ∫₀¹ x (1-x) ∑ c_i log (Δ_i - iε) dx` with the
principal logarithm. -/
noncomputable def polarization (α : ℝ) (c m : ι → ℝ) (ε q2 : ℝ) : ℂ :=
  2 * α / π * ∫ x in (0 : ℝ)..1, ((x * (1 - x) : ℝ) : ℂ)
    * ∑ i, (c i : ℂ) * log ((loopDelta (m i) q2 x : ℂ) - ε * I)

theorem continuous_log_loopDelta {ε : ℝ} (hε : 0 < ε) (m₀ q2 : ℝ) :
    Continuous fun x : ℝ => log ((loopDelta m₀ q2 x : ℂ) - ε * I) := by
  refine Continuous.clog ?_ fun x => ofReal_sub_mul_I_mem_slitPlane _ hε
  unfold loopDelta
  fun_prop

private theorem continuous_sum_log {ε : ℝ} (hε : 0 < ε) (q2 : ℝ) :
    Continuous fun x : ℝ => ∑ i, (c i : ℂ) * log ((loopDelta (m i) q2 x : ℂ) - ε * I) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_log_loopDelta hε (m i) q2)

/-- The sum over the species of the integrands after the integral over the energy. -/
private noncomputable def speciesSum (ε : ℝ) (q : FourVector) (μ ν : Fin 4) (x : ℝ)
    (l : Momentum) : ℂ :=
  ∑ i, (c i : ℂ) * speciesEnergy (m i) ε q x μ ν l

private theorem speciesSum_eq (ε : ℝ) (q : FourVector) (μ ν : Fin 4) (x : ℝ) (l : Momentum) :
    speciesSum c m ε q μ ν x l
      = 2 * π * I
        * ((((2 * (x * (1 - x)) * transverseTensor q μ ν + (1 - 2 * x) * linearTerm q μ ν l
                + 2 * (timeSpace 0 l μ * timeSpace 0 l ν) : ℝ) : ℂ) + I * ε * metric μ ν)
            * shiftedCpowSum c (fun i => loopDelta (m i) (minkowski q q) x) ε (-(3 / 2)) ‖l‖
          + ((2 * (metric μ ν - unitFour 0 μ * unitFour 0 ν) : ℝ) : ℂ)
            * shiftedCpowSum c (fun i => loopDelta (m i) (minkowski q q) x) ε (-(1 / 2)) ‖l‖) := by
  have h3 : (((-(3 / 2) : ℝ)) : ℂ) = -(3 / 2) := by push_cast; ring
  have h1 : (((-(1 / 2) : ℝ)) : ℂ) = -(1 / 2) := by push_cast; ring
  simp only [speciesSum, speciesEnergy, shiftedCpowSum, shellShift, h3, h1, Finset.mul_sum,
    mul_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem sum_loopDelta (hc : ∑ i, c i = 0) (hm : ∑ i, c i * m i ^ 2 = 0) (q2 x : ℝ) :
    ∑ i, c i * loopDelta (m i) q2 x = 0 := by
  simp only [loopDelta, mul_sub, Finset.sum_sub_distrib, hm, ← Finset.sum_mul, hc, zero_mul,
    sub_zero]

private theorem spatial_apply_le (l : Momentum) (μ : Fin 4) : |timeSpace 0 l μ| ≤ ‖l‖ := by
  have h : ∀ i, |l i| ≤ ‖l‖ := fun i => by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le l i
  fin_cases μ
  · simp [timeSpace]
  all_goals simpa [timeSpace] using h _

private theorem continuous_timeSpace_zero (μ : Fin 4) :
    Continuous fun l : Momentum => timeSpace 0 l μ := by
  fin_cases μ <;> simp [timeSpace] <;> fun_prop

/-- The sum decays like `|l|^(-5)`, uniformly in Feynman's parameter. -/
private theorem exists_norm_speciesSum_le (hc : ∑ i, c i = 0) (hm : ∑ i, c i * m i ^ 2 = 0)
    {ε : ℝ} (hε : 0 < ε) (q : FourVector) (μ ν : Fin 4) :
    ∃ C : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ l : Momentum,
      ‖speciesSum c m ε q μ ν x l‖ ≤ C * (1 + ‖l‖ ^ 2) ^ (-(5 / 2) : ℝ) := by
  set B : ℝ := ∑ i, (m i ^ 2 + |minkowski q q|) with hB
  have hΔ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ i, |loopDelta (m i) (minkowski q q) x| ≤ B := by
    intro x hx i
    have h1 : |x * (1 - x) * minkowski q q| ≤ |minkowski q q| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hx.1 (sub_nonneg.2 hx.2))]
      exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [hx.1, hx.2])
    have h2 : |loopDelta (m i) (minkowski q q) x| ≤ m i ^ 2 + |minkowski q q| := by
      unfold loopDelta
      refine (abs_sub _ _).trans (add_le_add (le_of_eq (abs_of_nonneg (sq_nonneg _))) h1)
    exact h2.trans (Finset.single_le_sum (f := fun j => m j ^ 2 + |minkowski q q|)
      (fun j _ => by positivity) (Finset.mem_univ i))
  obtain ⟨C₃, h3⟩ := exists_norm_sum_shifted_cpow_le_two c hc hε (e := -(3 / 2)) (by norm_num) B
  obtain ⟨C₁, h1⟩ := exists_norm_sum_shifted_cpow_le_two c hc hε (e := -(1 / 2)) (by norm_num) B
  set Q : ℝ := ∑ j : Fin 3, |q j.succ| with hQ
  set A : ℝ := 2 * |transverseTensor q μ ν| + (|q ν| + |q μ| + |metric μ ν| * Q) + 2
    + ε * |metric μ ν| with hA
  set D : ℝ := |2 * (metric μ ν - unitFour 0 μ * unitFour 0 ν)| with hD
  refine ⟨2 * π * (A * C₃ + D * C₁), fun x hx l => ?_⟩
  have hw : (0 : ℝ) < 1 + ‖l‖ ^ 2 := by positivity
  have hsum := sum_loopDelta c m hc hm (minkowski q q) x
  have b3 := h3 _ (hΔ x hx) hsum ‖l‖
  have b1 := h1 _ (hΔ x hx) hsum ‖l‖
  rw [show (-(3 / 2) - 2 : ℝ) = -(5 / 2) + -1 by norm_num, Real.rpow_add hw,
    Real.rpow_neg_one] at b3
  rw [show (-(1 / 2) - 2 : ℝ) = -(5 / 2) by norm_num] at b1
  have hC3 : 0 ≤ C₃ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans b3)
    (mul_pos (Real.rpow_pos_of_pos hw _) (inv_pos.2 hw))
  have hr : ‖l‖ ≤ 1 + ‖l‖ ^ 2 := by nlinarith [sq_nonneg (‖l‖ - 1)]
  have hr1 : (1 : ℝ) ≤ 1 + ‖l‖ ^ 2 := by nlinarith
  have hlin : |linearTerm q μ ν l| ≤ (|q ν| + |q μ| + |metric μ ν| * Q) * (1 + ‖l‖ ^ 2) := by
    have h4 : |∑ j : Fin 3, l j * q j.succ| ≤ ‖l‖ * Q := by
      rw [hQ, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le l j) (abs_nonneg _)
    have h5 : |linearTerm q μ ν l| ≤ (|q ν| + |q μ| + |metric μ ν| * Q) * ‖l‖ := by
      unfold linearTerm
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, add_mul, add_mul]
      refine add_le_add (add_le_add ?_ ?_) ?_
      · rw [mul_comm |q ν|]
        exact mul_le_mul_of_nonneg_right (spatial_apply_le l μ) (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_left (spatial_apply_le l ν) (abs_nonneg _)
      · refine (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans_eq ?_
        ring
    exact h5.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  have hquad : |timeSpace 0 l μ * timeSpace 0 l ν| ≤ 1 + ‖l‖ ^ 2 := by
    rw [abs_mul]
    refine (mul_le_mul (spatial_apply_le l μ) (spatial_apply_le l ν) (abs_nonneg _)
      (norm_nonneg _)).trans ?_
    nlinarith
  have hx1 : |x * (1 - x)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hx.1 (sub_nonneg.2 hx.2))]
    nlinarith [hx.1, hx.2]
  have hx2 : |1 - 2 * x| ≤ 1 := abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcoef : ‖(((2 * (x * (1 - x)) * transverseTensor q μ ν + (1 - 2 * x) * linearTerm q μ ν l
        + 2 * (timeSpace 0 l μ * timeSpace 0 l ν) : ℝ) : ℂ) + I * ε * metric μ ν)‖
      ≤ A * (1 + ‖l‖ ^ 2) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_real, Real.norm_eq_abs, norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε, hA, add_mul _ (ε * |metric μ ν|)]
    refine add_le_add ?_ (le_mul_of_one_le_right (by positivity) hr1)
    refine (abs_add_three _ _ _).trans ?_
    rw [add_mul, add_mul]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [abs_mul, abs_mul, abs_two, mul_right_comm]
      exact mul_le_mul_of_nonneg_left (hx1.trans hr1) (by positivity)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx2).trans hlin
    · rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left hquad (by norm_num)
  have h2π : ‖(2 : ℂ) * π * I‖ = 2 * π := by
    rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, RCLike.norm_ofNat]
  rw [speciesSum_eq, norm_mul, h2π, mul_assoc (2 * π)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [add_mul (A * C₃)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    refine (mul_le_mul hcoef b3 (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  · rw [norm_mul, norm_real, Real.norm_eq_abs, ← hD, mul_assoc]
    exact mul_le_mul_of_nonneg_left b1 (abs_nonneg _)

private theorem continuous_speciesSum {ε : ℝ} (hε : 0 < ε) (q : FourVector) (μ ν : Fin 4) :
    Continuous fun w : Momentum × ℝ =>
      speciesSum c m ε q μ ν w.2 (w.1 + w.2 • spaceOf q) := by
  have hl : Continuous fun w : Momentum × ℝ => w.1 + w.2 • spaceOf q := by fun_prop
  have hs : ∀ e : ℂ, ∀ i, Continuous fun w : Momentum × ℝ =>
      shellShift (loopDelta (m i) (minkowski q q) w.2) ε (w.1 + w.2 • spaceOf q) ^ e := by
    intro e i
    refine Continuous.cpow ?_ continuous_const fun w => ofReal_sub_mul_I_mem_slitPlane _ hε
    unfold shellShift loopDelta
    fun_prop
  have ht : ∀ μ, Continuous fun w : Momentum × ℝ =>
      timeSpace 0 (w.1 + w.2 • spaceOf q) μ := fun μ => (continuous_timeSpace_zero μ).comp hl
  unfold speciesSum speciesEnergy linearTerm
  refine continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_const.mul
    ((Continuous.mul ?_ (hs _ i)).add (continuous_const.mul (hs _ i))))
  have := ht μ
  have := ht ν
  fun_prop

/-- The integral over space of the sum: only the transverse part and the term with `ε`
remain. -/
private theorem integral_speciesSum (hc : ∑ i, c i = 0) (hm : ∑ i, c i * m i ^ 2 = 0)
    {ε : ℝ} (hε : 0 < ε) (q : FourVector) (μ ν : Fin 4) (x : ℝ) :
    ∫ l : Momentum, speciesSum c m ε q μ ν x l
      = -(4 * π ^ 2 * I)
        * (((2 * (x * (1 - x)) * transverseTensor q μ ν : ℝ) : ℂ) + I * ε * metric μ ν)
        * ∑ i, (c i : ℂ) * log ((loopDelta (m i) (minkowski q q) x : ℂ) - ε * I) := by
  set Δ : ι → ℝ := fun i => loopDelta (m i) (minkowski q q) x with hΔdef
  have hΔ : ∑ i, c i * Δ i = 0 := sum_loopDelta c m hc hm (minkowski q q) x
  have hB : ∀ i, |Δ i| ≤ ∑ j, |Δ j| := fun i =>
    Finset.single_le_sum (f := fun j => |Δ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  set f : ℝ → ℂ := shiftedCpowSum c Δ ε (-(3 / 2)) with hf
  set g : ℝ → ℂ := shiftedCpowSum c Δ ε (-(1 / 2)) with hg
  have hf0 : Integrable fun l : Momentum => f ‖l‖ :=
    integrable_shiftedCpowSum c Δ hc hε (by norm_num)
  have hg0 : Integrable fun l : Momentum => g ‖l‖ := by
    obtain ⟨C, h⟩ := exists_norm_sum_shifted_cpow_le_two c hc hε (e := -(1 / 2)) (by norm_num)
      (∑ j, |Δ j|)
    refine integrable_of_norm_le_one_add_sq_rpow
      ((continuous_shiftedCpowSum c Δ hε _).comp continuous_norm) (C := C) (r := 5)
      (by norm_num) fun l => ?_
    have := h Δ hB hΔ ‖l‖
    rwa [show (-(1 / 2) - 2 : ℝ) = -5 / 2 by norm_num] at this
  have hf2 : Integrable fun l : Momentum => (‖l‖ : ℂ) ^ 2 * f ‖l‖ := by
    obtain ⟨C, h⟩ := exists_norm_sum_shifted_cpow_le_two c hc hε (e := -(3 / 2)) (by norm_num)
      (∑ j, |Δ j|)
    refine integrable_of_norm_le_one_add_sq_rpow
      ((by fun_prop : Continuous fun l : Momentum => (‖l‖ : ℂ) ^ 2).mul
        ((continuous_shiftedCpowSum c Δ hε _).comp continuous_norm)) (C := C) (r := 5)
      (by norm_num) fun l => ?_
    have hw : (0 : ℝ) < 1 + ‖l‖ ^ 2 := by positivity
    have := h Δ hB hΔ ‖l‖
    rw [show (-(3 / 2) - 2 : ℝ) = -5 / 2 + -1 by norm_num, Real.rpow_add hw,
      Real.rpow_neg_one] at this
    have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans this)
      (mul_pos (Real.rpow_pos_of_pos hw _) (inv_pos.2 hw))
    rw [norm_mul, norm_pow, norm_real, norm_norm]
    refine (mul_le_mul (show ‖l‖ ^ 2 ≤ 1 + ‖l‖ ^ 2 by linarith) this (norm_nonneg _)
      hw.le).trans_eq ?_
    field_simp
  set δ : Fin 4 → ℝ := unitFour 0 with hδ
  set a₀ : ℂ := ((2 * (x * (1 - x)) * transverseTensor q μ ν : ℝ) : ℂ) + I * ε * metric μ ν
    with ha₀
  set b : Fin 3 → ℂ := fun j => (((1 - 2 * x) * ((if μ = j.succ then q ν else 0)
      + (if ν = j.succ then q μ else 0) + metric μ ν * q j.succ) : ℝ) : ℂ) with hb
  set a : Fin 3 → Fin 3 → ℂ := fun i j =>
    if μ = i.succ ∧ ν = j.succ then 2 else 0 with ha
  have hcomp : ∀ (μ : Fin 4) (l : Momentum),
      timeSpace 0 l μ = ∑ j : Fin 3, if μ = j.succ then l j else 0 := by
    intro μ l
    rcases Fin.eq_zero_or_eq_succ μ with rfl | ⟨i, rfl⟩
    · simp [timeSpace, (Fin.succ_ne_zero _).symm]
    · simp only [Fin.succ_inj, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      fin_cases i <;> rfl
  have hfun : ∀ l : Momentum, speciesSum c m ε q μ ν x l
      = 2 * π * I * ((a₀ + ∑ j, b j * l j + ∑ i, ∑ j, a i j * l i * l j) * f ‖l‖
        + ((2 * (metric μ ν - δ μ * δ ν) : ℝ) : ℂ) * g ‖l‖) := by
    intro l
    rw [speciesSum_eq, ← hΔdef, ← hf, ← hg, ← hδ]
    have h1 : ∑ j, b j * l j = (((1 - 2 * x) * linearTerm q μ ν l : ℝ) : ℂ) := by
      have : (1 - 2 * x) * linearTerm q μ ν l = ∑ j : Fin 3, ((1 - 2 * x)
          * ((if μ = j.succ then q ν else 0) + (if ν = j.succ then q μ else 0)
            + metric μ ν * q j.succ)) * l j := by
        rw [linearTerm, hcomp μ, hcomp ν, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [this, hb]
      push_cast
      rfl
    have h2 : ∑ i, ∑ j, a i j * l i * l j
        = ((2 * (timeSpace 0 l μ * timeSpace 0 l ν) : ℝ) : ℂ) := by
      rw [hcomp μ, hcomp ν, Finset.sum_mul_sum, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : μ = i.succ <;> by_cases hj : ν = j.succ <;> simp [ha, hi, hj, mul_assoc]
    rw [h1, h2, ha₀]
    push_cast
    ring
  have htr : (∑ i, a i i) = ((-(2 * (metric μ ν - δ μ * δ ν)) : ℝ) : ℂ) := by
    simp only [ha, hδ, metric, unitFour, Fin.sum_univ_three]
    fin_cases μ <;> fin_cases ν <;> simp [metricSign, Fin.ext_iff]
  have hpoly : Integrable fun l : Momentum =>
      (a₀ + ∑ j, b j * l j + ∑ i, ∑ j, a i j * l i * l j) * f ‖l‖ := by
    have hco : Continuous fun l : Momentum =>
        a₀ + ∑ j, b j * l j + ∑ i, ∑ j, a i j * l i * l j := by fun_prop
    set M : ℝ := ‖a₀‖ + ∑ j, ‖b j‖ + ∑ i, ∑ j, ‖a i j‖ with hM
    refine ((hf0.norm.const_mul M).add (hf2.norm.const_mul M)).mono'
      (hco.aestronglyMeasurable.mul hf0.1) (ae_of_all _ fun l => ?_)
    have h1 : (1 : ℝ) ≤ 1 + ‖l‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have h2 : ∀ i, ‖(l i : ℂ)‖ ≤ ‖l‖ := fun i => by
      rw [norm_real]
      exact PiLp.norm_apply_le l i
    have h3 : ‖l‖ ≤ 1 + ‖l‖ ^ 2 := by nlinarith [sq_nonneg (‖l‖ - 1)]
    have hP : ‖a₀ + ∑ j, b j * l j + ∑ i, ∑ j, a i j * l i * l j‖ ≤ M * (1 + ‖l‖ ^ 2) := by
      rw [hM, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
      refine (norm_add₃_le).trans (add_le_add (add_le_add ?_ ?_) ?_)
      · exact le_mul_of_one_le_right (norm_nonneg _) h1
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((h2 i).trans h3) (norm_nonneg _)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (mul_le_mul (h2 i) (h2 j) (norm_nonneg _) (norm_nonneg _)).trans ?_
        nlinarith
    rw [norm_mul, Pi.add_apply, norm_mul ((‖l‖ : ℂ) ^ 2), norm_pow, norm_real, norm_norm]
    refine (mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans_eq ?_
    ring
  have hsurf : ∫ l : Momentum, (‖l‖ : ℂ) ^ 2 * f ‖l‖ = 3 * ∫ l : Momentum, g ‖l‖ := by
    have h := integral_sum_shifted_surface c Δ hc hΔ hε
    rw [← hf, ← hg] at h
    have e : ∀ l : Momentum, g ‖l‖ - (‖l‖ : ℂ) ^ 2 / 3 * f ‖l‖
        = g ‖l‖ - (1 / 3) * ((‖l‖ : ℂ) ^ 2 * f ‖l‖) := fun l => by ring
    simp only [e] at h
    rw [integral_sub hg0 (hf2.const_mul _), integral_const_mul] at h
    linear_combination (-3 : ℂ) * h
  rw [integral_congr_ae (ae_of_all _ hfun), integral_const_mul,
    integral_add hpoly (hg0.const_mul _), integral_const_mul,
    integral_quadratic_mul_radial hf2 hf0 a₀ b a, htr, hsurf,
    integral_sum_shifted_cpow_neg_three_halves c Δ hc hε]
  push_cast
  ring

variable (h : IsClifford γ) (hcard : Fintype.card n = 4)

include h hcard in
/-- After the integral over the energy, the sum over the species is an integral over Feynman's
parameter. -/
private theorem integral_loopIntegrand_species {ε : ℝ} (hε : 0 < ε) (q : FourVector)
    (μ ν : Fin 4) (k : Momentum) :
    ∫ t : ℝ, loopIntegrand γ c m ε q μ ν (timeSpace t k)
      = ∫ x in Ioc (0 : ℝ) 1, speciesSum c m ε q μ ν x (k + x • spaceOf q) := by
  have hi : ∀ i, IntegrableOn (fun x : ℝ =>
      speciesEnergy (m i) ε q x μ ν (k + x • spaceOf q)) (Ioc 0 1) := by
    intro i
    have hs : ∀ e : ℂ, Continuous fun x : ℝ =>
        shellShift (loopDelta (m i) (minkowski q q) x) ε (k + x • spaceOf q) ^ e := by
      intro e
      refine Continuous.cpow ?_ continuous_const fun x => ofReal_sub_mul_I_mem_slitPlane _ hε
      unfold shellShift loopDelta
      fun_prop
    have ht : ∀ μ, Continuous fun x : ℝ => timeSpace 0 (k + x • spaceOf q) μ := fun μ =>
      (continuous_timeSpace_zero μ).comp (by fun_prop)
    refine (Continuous.integrableOn_Ioc ?_)
    unfold speciesEnergy linearTerm
    refine continuous_const.mul ((Continuous.mul ?_ (hs _)).add (continuous_const.mul (hs _)))
    have := ht μ
    have := ht ν
    fun_prop
  unfold loopIntegrand speciesSum
  rw [integral_finsetSum _ fun i _ =>
      (integrable_species_energy h hcard (m i) q μ ν k hε).const_mul _,
    integral_finsetSum _ fun i _ => (hi i).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, integral_species_energy h hcard (m i) q μ ν k hε,
    intervalIntegral.integral_of_le zero_le_one]

/-- The shifted sum is absolutely integrable over space and Feynman's parameter. -/
private theorem integrable_shifted (hc : ∑ i, c i = 0) (hm : ∑ i, c i * m i ^ 2 = 0)
    {ε : ℝ} (hε : 0 < ε) (q : FourVector) (μ ν : Fin 4) :
    Integrable (fun w : Momentum × ℝ => speciesSum c m ε q μ ν w.2 (w.1 + w.2 • spaceOf q))
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  obtain ⟨C, hC⟩ := exists_norm_speciesSum_le c m hc hm hε q μ ν
  set K : ℝ := 2 + 2 * ‖spaceOf q‖ ^ 2 with hK
  have hK0 : 0 < K := by positivity
  have hbound : Integrable (fun w : Momentum × ℝ =>
      C * K ^ (5 / 2 : ℝ) * (1 + ‖w.1‖ ^ 2) ^ (-(5 : ℝ) / 2) * 1)
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    ((integrable_rpow_neg_one_add_norm_sq (E := Momentum) (μ := volume) (r := 5)
      (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul _).mul_prod (integrable_const 1)
  refine hbound.mono' (continuous_speciesSum c m hε q μ ν).aestronglyMeasurable ?_
  have hae : ∀ᵐ w : Momentum × ℝ ∂volume.prod (volume.restrict (Ioc (0 : ℝ) 1)),
      w.2 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hae] with w hw
  obtain ⟨k, x⟩ := w
  dsimp only at hw ⊢
  have hx : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hw
  set l : Momentum := k + x • spaceOf q with hl
  have hshift : (1 + ‖l‖ ^ 2) ^ (-(5 / 2) : ℝ)
      ≤ K ^ (5 / 2 : ℝ) * (1 + ‖k‖ ^ 2) ^ (-(5 : ℝ) / 2) := by
    have hv : ‖x • spaceOf q‖ ≤ ‖spaceOf q‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hx.2
    have h2 := one_add_sq_norm_le_mul (v := k) hv
    have h3 : (1 + ‖k‖ ^ 2) / K ≤ 1 + ‖l‖ ^ 2 := by
      rw [div_le_iff₀ hK0, mul_comm]
      exact h2
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by norm_num)).trans_eq ?_
    rw [Real.div_rpow (by positivity) hK0.le, Real.rpow_neg hK0.le, div_inv_eq_mul, mul_comm,
      neg_div]
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC x hx 0))
    (Real.rpow_pos_of_pos (by positivity) _)
  refine (hC x hx l).trans ((mul_le_mul_of_nonneg_left hshift hC0).trans_eq ?_)
  ring

include h hcard in
/-- **The integral over space converges absolutely** under the two conditions. -/
theorem integrable_loop_space (hc : ∑ i, c i = 0) (hm : ∑ i, c i * m i ^ 2 = 0) {ε : ℝ}
    (hε : 0 < ε) (q : FourVector) (μ ν : Fin 4) :
    Integrable fun k : Momentum => ∫ t : ℝ, loopIntegrand γ c m ε q μ ν (timeSpace t k) :=
  (integrable_shifted c m hc hm hε q μ ν).integral_prod_left.congr
    (ae_of_all _ fun k => (integral_loopIntegrand_species c m h hcard hε q μ ν k).symm)

include h hcard in
/-- **The polarization tensor of the vacuum**:
`Π^{μν} = (q² η^{μν} - q^μ q^ν) Π(q²) + (i e² ε/4π²) η^{μν} ∫₀¹ ∑ c_i log (Δ_i - iε) dx`
with `α = e²/4π`. -/
theorem vacuumPolarizationTensor_eq (hc : ∑ i, c i = 0) (hm : ∑ i, c i * m i ^ 2 = 0) (e : ℝ)
    {ε : ℝ} (hε : 0 < ε) (q : FourVector) (μ ν : Fin 4) :
    vacuumPolarizationTensor γ c m e ε q μ ν
      = (transverseTensor q μ ν : ℂ) * polarization (e ^ 2 / (4 * π)) c m ε (minkowski q q)
        + I * (e : ℂ) ^ 2 * ε / (4 * π ^ 2) * metric μ ν
          * ∫ x in (0 : ℝ)..1,
              ∑ i, (c i : ℂ) * log ((loopDelta (m i) (minkowski q q) x : ℂ) - ε * I) := by
  set L : ℝ → ℂ := fun x =>
    ∑ i, (c i : ℂ) * log ((loopDelta (m i) (minkowski q q) x : ℂ) - ε * I) with hL
  have hLc : Continuous L := continuous_sum_log c m hε (minkowski q q)
  have hkey : ∫ k : Momentum, ∫ t : ℝ, loopIntegrand γ c m ε q μ ν (timeSpace t k)
      = ∫ x in (0 : ℝ)..1, -(4 * π ^ 2 * I)
        * (((2 * (x * (1 - x)) * transverseTensor q μ ν : ℝ) : ℂ) + I * ε * metric μ ν)
        * L x := by
    rw [integral_congr_ae (ae_of_all _ fun k =>
        integral_loopIntegrand_species c m h hcard hε q μ ν k),
      integral_integral_swap (f := fun (k : Momentum) (x : ℝ) =>
        speciesSum c m ε q μ ν x (k + x • spaceOf q))
        (integrable_shifted c m hc hm hε q μ ν), intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    rw [integral_add_right_eq_self (speciesSum c m ε q μ ν x), integral_speciesSum c m hc hm hε]
  have h1 : IntervalIntegrable (fun x : ℝ => ((x * (1 - x) : ℝ) : ℂ) * L x) volume 0 1 :=
    ((by fun_prop : Continuous fun x : ℝ => ((x * (1 - x) : ℝ) : ℂ)).mul hLc).intervalIntegrable
      _ _
  have h2 : IntervalIntegrable L volume 0 1 := hLc.intervalIntegrable _ _
  have hsplit : ∀ x : ℝ, -(4 * π ^ 2 * I)
        * (((2 * (x * (1 - x)) * transverseTensor q μ ν : ℝ) : ℂ) + I * ε * metric μ ν) * L x
      = (-(8 * π ^ 2 * I) * transverseTensor q μ ν) * (((x * (1 - x) : ℝ) : ℂ) * L x)
        + (4 * π ^ 2 * ε * metric μ ν) * L x := by
    intro x
    push_cast
    linear_combination (-4 * (π : ℂ) ^ 2 * ε * (metric μ ν : ℂ) * L x) * I_sq
  rw [vacuumPolarizationTensor, hkey, intervalIntegral.integral_congr fun x _ => hsplit x,
    intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, polarization]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  change _ = (transverseTensor q μ ν : ℂ) * (2 * ((e ^ 2 / (4 * π) : ℝ) : ℂ) / π
      * ∫ x in (0 : ℝ)..1, ((x * (1 - x) : ℝ) : ℂ) * L x)
    + I * (e : ℂ) ^ 2 * ε / (4 * π ^ 2) * metric μ ν * ∫ x in (0 : ℝ)..1, L x
  generalize (∫ x in (0 : ℝ)..1, ((x * (1 - x) : ℝ) : ℂ) * L x) = J
  generalize (∫ x in (0 : ℝ)..1, L x) = K
  rw [ofReal_div, ofReal_pow, ofReal_mul, ofReal_ofNat]
  field_simp
  linear_combination (-(32 * (e : ℂ) ^ 2 * (transverseTensor q μ ν : ℂ) * J)) * I_sq

end PhysicsMath.ParticlePhysics.VacuumPolarization
