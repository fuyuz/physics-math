module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import PhysicsMath.StatisticalMechanics.IsingModel.Dimension
public import PhysicsMath.StatisticalMechanics.IsingModel.HighTemperature
public import PhysicsMath.StatisticalMechanics.IsingModel.Peierls

/-!
# The phase transition of the Ising model in `d ≥ 2` dimensions

The ferromagnetic nearest-neighbour Ising model on `ℤ^d` with `d ≥ 2`, in particular in three
dimensions, has a critical inverse temperature `β_c(d)` with `0 < β_c(d) < ∞`: the spontaneous
magnetization `m⁺_d(β)` vanishes for `β < β_c(d)` and is positive for `β > β_c(d)`. Above `β_c`
plus and minus boundary conditions give states with opposite nonzero magnetizations in the limit
of large boxes, although the energy without boundary terms has the spin flip symmetry:
spontaneous symmetry breaking. No finite system shows this: with free boundary conditions
`⟨σ_0⟩ = 0` in every box at every temperature.

The inverse temperature `β` is measured in units of the coupling: it stands for `β J`
(`tendsto_canonical_magnetization`).

The directory `Sharpness/` proves that correlations decay exponentially for every `β < β_c(d)`, a
lower bound for the magnetization above `β_c(d)`, that the susceptibility diverges at `β_c(d)`, and
the better bound `0.182 ≤ β_c(3)`.

The directory `Onsager/` computes the free energy in two dimensions and proves
`β_c(2) = ½ log (1 + √2)`.

Not covered: Gibbs measures on the infinite lattice, the value of `β_c(d)` for `d ≥ 3`, whether the
magnetization is continuous at `β_c(d)`, critical exponents.

## Physical assumptions
- The nearest-neighbour ferromagnetic Ising model; its Gibbs state is the canonical distribution,
  which follows from the principle of maximum entropy.

## Main definitions
- `criticalInverseTemperature`: `β_c(d) = sup {β ≥ 0 | m⁺_d(β) = 0}`

## Main results
- `spontaneousMagnetization_three_pos`: `m⁺_3(β) > 0` for `β ≥ log 4`
- `phase_transition`: the transition for every `d ≥ 2`
- `artanh_le_criticalInverseTemperature`, `criticalInverseTemperature_le_log_four`: bounds
- `criticalInverseTemperature_three_bounds`: `1/6 ≤ β_c(3) ≤ 1.3863`
- `criticalInverseTemperature_succ_le`: `β_c(d+1) ≤ β_c(d)`
- `spontaneous_symmetry_breaking`: two different limits for `β > β_c`
- `magnetization_free`: no magnetization in a finite box with free boundary conditions

## References
- R. Peierls, *On Ising's model of ferromagnetism*, Proc. Cambridge Philos. Soc. **32**, 477 (1936)
- R. B. Griffiths, *Correlations in Ising ferromagnets*, J. Math. Phys. **8**, 478 (1967)
-/

@[expose] public section

open Real Finset Filter Topology PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.IsingModel

variable {d : ℕ} {β : ℝ}

/-- For `d ≥ 2` and `β ≥ log 4` the spontaneous magnetization is at least `1/9`. -/
theorem one_ninth_le_spontaneousMagnetization (hd : 2 ≤ d) (hβ : log 4 ≤ β) :
    1 / 9 ≤ spontaneousMagnetization d β :=
  (one_ninth_le_spontaneousMagnetization_two hβ).trans
    (spontaneousMagnetization_mono_dim hd ((log_nonneg (by norm_num)).trans hβ))

/-- **Spontaneous magnetization in three dimensions**: `m⁺_3(β) > 0` for `β ≥ log 4`. -/
theorem spontaneousMagnetization_three_pos (hβ : log 4 ≤ β) :
    0 < spontaneousMagnetization 3 β :=
  lt_of_lt_of_le (by norm_num) (one_ninth_le_spontaneousMagnetization (by norm_num) hβ)

/-- At infinite temperature, `β = 0`, there is no spontaneous magnetization. -/
theorem spontaneousMagnetization_at_zero (d : ℕ) :
    spontaneousMagnetization d 0 = 0 :=
  spontaneousMagnetization_eq_zero_of_tanh le_rfl (by simp)

/-- The **critical inverse temperature**: the supremum of the inverse temperatures without
spontaneous magnetization. It is meaningful for `d ≥ 2`; in one dimension the set is unbounded. -/
noncomputable def criticalInverseTemperature (d : ℕ) : ℝ :=
  sSup {β | 0 ≤ β ∧ spontaneousMagnetization d β = 0}

private theorem zeroSet_nonempty (d : ℕ) :
    {β | 0 ≤ β ∧ spontaneousMagnetization d β = 0}.Nonempty :=
  ⟨0, le_rfl, spontaneousMagnetization_at_zero d⟩

private theorem lt_log_four_of_zero (hd : 2 ≤ d) :
    ∀ β ∈ {β | 0 ≤ β ∧ spontaneousMagnetization d β = 0}, β ≤ log 4 := by
  rintro β ⟨-, h⟩
  by_contra hlt
  have := one_ninth_le_spontaneousMagnetization hd (not_le.mp hlt).le
  rw [h] at this
  norm_num at this

private theorem zeroSet_bddAbove (hd : 2 ≤ d) :
    BddAbove {β | 0 ≤ β ∧ spontaneousMagnetization d β = 0} :=
  ⟨log 4, lt_log_four_of_zero hd⟩

/-- `β_c(d) ≤ log 4` for `d ≥ 2`. -/
theorem criticalInverseTemperature_le_log_four (hd : 2 ≤ d) :
    criticalInverseTemperature d ≤ log 4 :=
  csSup_le (zeroSet_nonempty d) (lt_log_four_of_zero hd)

/-- `artanh (1 / (2d)) ≤ β_c(d)` for `d ≥ 2`. -/
theorem artanh_le_criticalInverseTemperature (hd : 2 ≤ d) :
    artanh (1 / (2 * d)) ≤ criticalInverseTemperature d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hmem : (1 / (2 * d) : ℝ) ∈ Set.Ioo (-1) 1 := by
    refine ⟨lt_trans (by norm_num) (by positivity : (0 : ℝ) < 1 / (2 * d)), ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  have h0 : 0 < artanh (1 / (2 * d)) :=
    artanh_pos ⟨by positivity, hmem.2⟩
  -- Every `β` below `artanh (1 / (2d))` has no spontaneous magnetization.
  refine le_of_forall_lt_imp_le_of_dense fun β hβ => ?_
  rcases lt_or_ge β 0 with hneg | hβ0
  · exact hneg.le.trans (le_csSup (zeroSet_bddAbove hd)
      ⟨le_rfl, spontaneousMagnetization_at_zero d⟩)
  refine le_csSup (zeroSet_bddAbove hd) ⟨hβ0, spontaneousMagnetization_eq_zero_of_tanh hβ0 ?_⟩
  have htanh : tanh β < 1 / (2 * d) := by
    have h := artanh_lt_artanh_iff (x := tanh β) (y := 1 / (2 * d))
      ⟨neg_one_lt_tanh β, tanh_lt_one β⟩ hmem
    rw [artanh_tanh] at h
    exact h.mp hβ
  rw [lt_div_iff₀ (by positivity)] at htanh
  linarith

/-- **The critical inverse temperature is positive.** -/
theorem criticalInverseTemperature_pos (hd : 2 ≤ d) : 0 < criticalInverseTemperature d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine lt_of_lt_of_le (artanh_pos ⟨by positivity, ?_⟩) (artanh_le_criticalInverseTemperature hd)
  rw [div_lt_one (by positivity)]
  linarith

/-- There is no spontaneous magnetization below the critical inverse temperature. -/
theorem spontaneousMagnetization_eq_zero_of_lt_critical (hβ : 0 ≤ β)
    (h : β < criticalInverseTemperature d) : spontaneousMagnetization d β = 0 := by
  obtain ⟨β', ⟨-, h'⟩, hlt⟩ := exists_lt_of_lt_csSup (zeroSet_nonempty d) h
  refine le_antisymm ?_ (spontaneousMagnetization_nonneg hβ)
  exact h' ▸ monotoneOn_spontaneousMagnetization hβ (hβ.trans hlt.le) hlt.le

/-- There is spontaneous magnetization above the critical inverse temperature. -/
theorem spontaneousMagnetization_pos_of_critical_lt (hd : 2 ≤ d)
    (h : criticalInverseTemperature d < β) : 0 < spontaneousMagnetization d β := by
  have hβ : 0 ≤ β := (criticalInverseTemperature_pos hd).le.trans h.le
  refine (spontaneousMagnetization_nonneg hβ).lt_of_ne fun h0 => ?_
  exact h.not_ge (le_csSup (zeroSet_bddAbove hd) ⟨hβ, h0.symm⟩)

/-- **The phase transition of the Ising model** in every dimension `d ≥ 2`. -/
theorem phase_transition (hd : 2 ≤ d) :
    ∃ βc > 0, (∀ β, 0 ≤ β → β < βc → spontaneousMagnetization d β = 0)
      ∧ ∀ β, βc < β → 0 < spontaneousMagnetization d β :=
  ⟨_, criticalInverseTemperature_pos hd,
    fun _ hβ h => spontaneousMagnetization_eq_zero_of_lt_critical hβ h,
    fun _ h => spontaneousMagnetization_pos_of_critical_lt hd h⟩

/-- **The critical inverse temperature decreases with the dimension.** -/
theorem criticalInverseTemperature_succ_le (hd : 2 ≤ d) :
    criticalInverseTemperature (d + 1) ≤ criticalInverseTemperature d := by
  refine csSup_le_csSup (zeroSet_bddAbove hd) (zeroSet_nonempty _) fun β ⟨hβ, h⟩ => ⟨hβ, ?_⟩
  exact le_antisymm (h ▸ spontaneousMagnetization_le_succ hβ) (spontaneousMagnetization_nonneg hβ)

/-- Numerical bounds in three dimensions: `1/6 ≤ β_c(3) ≤ 1.3863`. -/
theorem criticalInverseTemperature_three_bounds :
    1 / 6 ≤ criticalInverseTemperature 3 ∧ criticalInverseTemperature 3 ≤ 1.3863 := by
  constructor
  · refine le_csSup (zeroSet_bddAbove (by norm_num))
      ⟨by norm_num, spontaneousMagnetization_eq_zero_of_tanh (by norm_num) ?_⟩
    have h : tanh (1 / 6) < 1 / 6 := by
      rw [tanh_eq_sinh_div_cosh, div_lt_iff₀ (cosh_pos _)]
      -- `sinh x < x cosh x` for `x = 1/6`.
      have h1 := exp_bound' (x := 1 / 6) (by norm_num) (by norm_num) (n := 4) (by norm_num)
      have h2 := add_one_le_exp (-(1 / 6) : ℝ)
      have h3 := quadratic_le_exp_of_nonneg (x := 1 / 6) (by norm_num)
      have h4 : exp (-(1 / 6)) * exp (1 / 6) = 1 := by rw [← exp_add]; norm_num
      norm_num [sum_range_succ, Nat.factorial] at h1
      rw [sinh_eq, cosh_eq]
      have h5 := exp_pos (-(1 / 6) : ℝ)
      nlinarith
    push_cast
    linarith
  · refine (criticalInverseTemperature_le_log_four (by norm_num)).trans ?_
    have h : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    have := log_two_lt_d9
    rw [h]
    norm_num at this ⊢
    linarith

/-! ### Spontaneous symmetry breaking -/

/-- Minus boundary conditions give the opposite magnetization. -/
theorem magnetization_minus (Λ : Finset (Site d)) (β : ℝ) :
    magnetization Λ (-1) β = -magnetization Λ 1 β :=
  magnetizationAt_neg _ _

/-- With free boundary conditions there is no magnetization in any finite region, at any
temperature. -/
theorem magnetization_free (Λ : Finset (Site d)) (β : ℝ) : magnetization Λ 0 β = 0 := by
  have h : magnetization Λ (-0) β = -magnetization Λ 0 β := magnetizationAt_neg _ _
  rw [neg_zero] at h
  linarith

/-- **Spontaneous symmetry breaking**: above the critical inverse temperature, plus and minus
boundary conditions lead to different limits, one positive and one negative. -/
theorem spontaneous_symmetry_breaking (hd : 2 ≤ d) (h : criticalInverseTemperature d < β) :
    Tendsto (fun L => magnetization (box d L) 1 β) atTop (𝓝 (spontaneousMagnetization d β))
      ∧ Tendsto (fun L => magnetization (box d L) (-1) β) atTop
          (𝓝 (-spontaneousMagnetization d β))
      ∧ -spontaneousMagnetization d β < spontaneousMagnetization d β := by
  have hβ : 0 ≤ β := (criticalInverseTemperature_pos hd).le.trans h.le
  have hpos := spontaneousMagnetization_pos_of_critical_lt hd h
  refine ⟨tendsto_spontaneousMagnetization hβ, ?_, by linarith⟩
  simp only [magnetization_minus]
  exact (tendsto_spontaneousMagnetization hβ).neg

/-- The statement for the Gibbs state: for the energy with coupling `J ≥ 0` at inverse temperature
`β`, the mean spin at the origin tends to `m⁺_d(β J)`. -/
theorem tendsto_canonical_magnetization {J : ℝ} (hJ : 0 ≤ J) (hβ : 0 ≤ β) :
    Tendsto (fun L => ∑ σ, canonical (energy (box d L) 1 J) β σ * spin (box d L) 1 σ 0) atTop
      (𝓝 (spontaneousMagnetization d (β * J))) := by
  simp only [sum_canonical_energy]
  exact tendsto_spontaneousMagnetization (mul_nonneg hβ hJ)

end PhysicsMath.StatisticalMechanics.IsingModel
