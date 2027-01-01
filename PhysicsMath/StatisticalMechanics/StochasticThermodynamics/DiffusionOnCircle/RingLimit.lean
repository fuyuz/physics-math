module

public import PhysicsMath.Mathematics.CycleSteps
public import PhysicsMath.Mathematics.PeriodicModeSplitting
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.RingOfBondAffinities

/-!
# A diffusion on a circle as a limit of rings

A diffusion on a circle has a stationary density `P`, a current `J > 0` and the affinity
`A = J ∫ 1/(T P)`. Divide the circle into `N` equal cells and let the state `j` of a ring have the
probability `∫ P` of the cell `j`, and let the bond `j → j + 1` have the affinity `J ∫ 1/(T P)`,
integrated over the same cell. This ring has exactly the current and the affinity of the diffusion,
for every `N`. Its modes are the fixed vectors of a recursion for the amplitude `q/P` and the
current, and as `N → ∞` the recursion converges to the equations of the modes of the diffusion. So
every exponent of the diffusion is a limit of exponents of rings with the same current and affinity.

Physical assumptions: those of `Ring.lean` for the rings. For the diffusion, `k` stands for
`1/(T P)` and `m` for the stationary density `P`.

## Main definitions
- `ringOfCells`: the ring of the `N` cells
- `modeOfCells`: the vector on the ring that belongs to an initial vector of the recursion

## Main results
- `stationary_ringOfCells`, `current_ringOfCells`, `affinity_ringOfCells`: **the ring has the
  current and the affinity of the diffusion**
- `isRelaxationMode_modeOfCells`: a fixed vector of the recursion gives a mode of the ring
- `eventually_exists_mode_ringOfCells`: **every exponent of the diffusion is a limit of exponents
  of the rings**
-/

@[expose] public section

open Filter Finset MeasureTheory

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle

open CoherentOscillations CoherentOscillations.SingleCycle Mathematics

variable {N : ℕ} {ℓ J : ℝ} {k m : ℝ → ℝ} {lam : ℂ} {u v : ℝ → ℂ} {y : ℂ × ℂ}

/-- **The ring of the cells**: the state `i` has the probability `∫ m` of its cell, and the bond
`i → i + 1` has the affinity `J ∫ k`, integrated over the cell of `i`. -/
noncomputable def ringOfCells (hN : 3 ≤ N) (hJ : 0 < J) (hℓ : 0 < ℓ) (hk : Continuous k)
    (hm : Continuous m) (hk0 : ∀ x, 0 < k x) (hm0 : ∀ x, 0 < m x) : SingleCycle N :=
  ofBonds (p := fun i => gridIntegral m ℓ N i.val) (α := fun i => J * gridIntegral k ℓ N i.val) hN
    hJ (fun _ => gridIntegral_pos hm hm0 hℓ (Nat.ne_zero_of_lt hN) _)
    fun _ => mul_pos hJ (gridIntegral_pos hk hk0 hℓ (Nat.ne_zero_of_lt hN) _)

/-- The vector `v i = p i u i` on the ring, where `u i` is the amplitude at the beginning of the
cell `i` in the recursion with the initial vector `y`. -/
noncomputable def modeOfCells (J : ℝ) (k m : ℝ → ℝ) (ℓ : ℝ) (N : ℕ) (lam : ℂ) (y : ℂ × ℂ)
    (i : ZMod N) : ℂ :=
  gridIntegral m ℓ N i.val * (cellFlow J k m ℓ N lam i.val y).1

variable (hN : 3 ≤ N) (hJ : 0 < J) (hℓ : 0 < ℓ) (hk : Continuous k) (hm : Continuous m)
  (hk0 : ∀ x, 0 < k x) (hm0 : ∀ x, 0 < m x)

section
variable [NeZero N]

theorem sum_gridIntegral_val {f : ℝ → ℝ} (hf : Continuous f) (ℓ : ℝ) :
    ∑ i : ZMod N, gridIntegral f ℓ N i.val = ∫ x in 0..ℓ, f x := by
  rw [← sum_gridIntegral hf ℓ (NeZero.ne N), ← sum_range_cyclic _ 0]
  refine sum_congr rfl fun j hj => ?_
  rw [zero_add, ZMod.val_cast_of_lt (mem_range.1 hj)]

include hN hJ hℓ hk hm hk0 hm0

/-- **The stationary probability of a state is the probability of its cell.** -/
theorem stationary_ringOfCells (h1 : ∫ x in 0..ℓ, m x = 1) (i : ZMod N) :
    (ringOfCells hN hJ hℓ hk hm hk0 hm0).stationary i = gridIntegral m ℓ N i.val :=
  congrFun (stationary_ofBonds hN hJ _ _ ((sum_gridIntegral_val hm ℓ).trans h1)) i

/-- **The ring has the current `J`.** -/
theorem current_ringOfCells (h1 : ∫ x in 0..ℓ, m x = 1) :
    (ringOfCells hN hJ hℓ hk hm hk0 hm0).current = J :=
  current_ofBonds hN hJ _ _ ((sum_gridIntegral_val hm ℓ).trans h1)

/-- **The ring has the affinity `J ∫ k`.** -/
theorem affinity_ringOfCells (h1 : ∫ x in 0..ℓ, m x = 1) :
    (ringOfCells hN hJ hℓ hk hm hk0 hm0).affinity = J * ∫ x in 0..ℓ, k x := by
  rw [ringOfCells, affinity_ofBonds hN hJ _ _ ((sum_gridIntegral_val hm ℓ).trans h1), ← mul_sum,
    sum_gridIntegral_val hk]

/-- The flux of the recursion over a bond of the ring. -/
theorem modeOfCells_flux (hfix : cellFlow J k m ℓ N lam N y = y) (i : ZMod N) :
    modeOfCells J k m ℓ N lam y i * (ringOfCells hN hJ hℓ hk hm hk0 hm0).a i
        - modeOfCells J k m ℓ N lam y (i + 1) * (ringOfCells hN hJ hℓ hk hm hk0 hm0).b i
      = (cellFlow J k m ℓ N lam (i.val + 1) y).2 := by
  have hp : ∀ i : ZMod N, 0 < gridIntegral m ℓ N i.val := fun _ =>
    gridIntegral_pos hm hm0 hℓ (Nat.ne_zero_of_lt hN) _
  have hα : ∀ i : ZMod N, 0 < J * gridIntegral k ℓ N i.val := fun _ =>
    mul_pos hJ (gridIntegral_pos hk hk0 hℓ (Nat.ne_zero_of_lt hN) _)
  have ha := mul_ofBonds_a hN hJ hp hα i
  have hb := mul_ofBonds_b hN hJ hp hα i
  have hnext := apply_val_add_one (g := fun j => cellFlow J k m ℓ N lam j y)
    (by simp [hfix]) i
  have h1 := cellFlow_succ_fst (J := J) (k := k) (m := m) (ℓ := ℓ) (N := N) (lam := lam) (y := y)
    i.val
  have hE : Real.exp (J * gridIntegral k ℓ N i.val) - 1 ≠ 0 :=
    (sub_pos.2 (Real.one_lt_exp_iff.2 (hα i))).ne'
  have hJ' := hJ.ne'
  have h2 : backwardFlux J (J * gridIntegral k ℓ N i.val) * cellGain J k ℓ N i.val = 1 := by
    rw [backwardFlux, cellGain]
    field_simp
  have h3 := forwardFlux_sub (J := J) (hα i)
  rw [modeOfCells, modeOfCells, hnext, mul_right_comm, mul_right_comm _ _ (Complex.ofReal _),
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ringOfCells, ha, hb, h1]
  have h4 := congrArg Complex.ofReal h2
  have h5 := congrArg Complex.ofReal h3
  push_cast at h4 h5
  linear_combination (cellFlow J k m ℓ N lam i.val y).1 * h5
    - (J * (cellFlow J k m ℓ N lam i.val y).1 - (cellFlow J k m ℓ N lam (i.val + 1) y).2) * h4

/-- **A fixed vector of the recursion gives a mode of the ring.** -/
theorem isRelaxationMode_modeOfCells (hy : y ≠ 0) (hfix : cellFlow J k m ℓ N lam N y = y) :
    IsRelaxationMode (ringOfCells hN hJ hℓ hk hm hk0 hm0).rates lam
      (modeOfCells J k m ℓ N lam y) := by
  set S := ringOfCells hN hJ hℓ hk hm hk0 hm0 with hS
  have hflux := modeOfCells_flux (lam := lam) hN hJ hℓ hk hm hk0 hm0 hfix
  rw [← hS] at hflux
  have key : ∀ i, (modeOfCells J k m ℓ N lam y (i - 1) * S.a (i - 1)
      - modeOfCells J k m ℓ N lam y i * S.b (i - 1))
      - (modeOfCells J k m ℓ N lam y i * S.a i - modeOfCells J k m ℓ N lam y (i + 1) * S.b i)
      = lam * modeOfCells J k m ℓ N lam y i := fun i => by
    have h1 := hflux (i - 1)
    have h2 := apply_val_add_one (g := fun j => cellFlow J k m ℓ N lam j y) (by simp [hfix]) (i - 1)
    rw [sub_add_cancel] at h1 h2
    rw [h1, hflux i, ← h2, cellFlow_succ_snd, modeOfCells]
    ring
  refine ⟨fun h0 => hy ?_, fun i => ?_, fun i => ?_⟩
  · have hu : ∀ j < N, (cellFlow J k m ℓ N lam j y).1 = 0 := fun j hj => by
      have h1 := congrFun h0 (j : ZMod N)
      rw [modeOfCells, ZMod.val_cast_of_lt hj, Pi.zero_apply, mul_eq_zero,
        Complex.ofReal_eq_zero] at h1
      exact h1.resolve_left (gridIntegral_pos hm hm0 hℓ (Nat.ne_zero_of_lt hN) _).ne'
    have h1 := hu 0 (by omega)
    have h2 := hu (0 + 1) (by omega)
    have h3 := gridIntegral_pos hk hk0 hℓ (Nat.ne_zero_of_lt hN) 0
    have h4 : cellGain J k ℓ N 0 ≠ 0 :=
      div_ne_zero (sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos hJ h3))).ne' hJ.ne'
    rw [cellFlow_succ_fst, cellFlow_succ_snd, h1, mul_zero, mul_zero, mul_zero, sub_zero, zero_add,
      zero_sub, mul_neg, neg_eq_zero, mul_eq_zero, Complex.ofReal_eq_zero] at h2
    have h5 := h2.resolve_left h4
    rw [cellFlow_zero] at h1 h5
    exact Prod.ext h1 h5
  · rw [S.masterRHS_rates, ← key i]
    simp only [Complex.sub_re, Complex.re_mul_ofReal]
  · rw [S.masterRHS_rates, ← key i]
    simp only [Complex.sub_im, Complex.im_mul_ofReal]

end

/-- **Every exponent of a diffusion is a limit of exponents of the rings of cells**, which have the
current and the affinity of the diffusion. -/
theorem eventually_exists_mode_ringOfCells (h : IsPeriodicMode ℓ (-J) k m lam u v) (hJ : 0 < J)
    {r : ℝ} (hr : 0 < r) : ∀ᶠ N : ℕ in atTop, ∃ (_ : NeZero N) (hN : 3 ≤ N) (z : ℂ)
      (w : ZMod N → ℂ), ‖z - lam‖ ≤ r ∧ IsRelaxationMode (ringOfCells hN hJ h.length_pos
        h.continuous_speed h.continuous_weight h.speed_pos h.weight_pos).rates z w := by
  filter_upwards [h.eventually_exists_cellFlow hJ.ne' hr, eventually_ge_atTop 3]
    with N ⟨z, hz, y, hy, hfix⟩ hN
  have : NeZero N := ⟨Nat.ne_zero_of_lt hN⟩
  exact ⟨this, hN, z, _, hz, isRelaxationMode_modeOfCells hN hJ _ _ _ _ _ hy hfix⟩

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle
