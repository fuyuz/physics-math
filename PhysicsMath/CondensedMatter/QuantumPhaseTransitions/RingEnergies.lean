module

public import PhysicsMath.CondensedMatter.QuantumPhaseTransitions.RingSpectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import PhysicsMath.Mathematics.CosineRootSums

/-!
# The energies of the ring: gap, degeneracy and critical point

The ring `H = -J ∑ σᶻ_j σᶻ_(j+1) - h ∑ σˣ_j` of `N` spins with `J > 0`, `h ≥ 0`, and
`ε(q) = 2 √(J² + h² - 2 J h cos q)`. The sectors are those of the spin reversal `∏ σˣ_j = ±1`.

## Physical assumptions
Those of `Chain`.

## Main definitions
- `ringHamiltonian J h N`, `sectorSpectrum J h σ N`
- `ringEnergyEven J h N = -∑_k ε((2k+1)π/N) / 2`
- `ringEnergyOdd J h N = -∑_k ε(2kπ/N) / 2 + max (2 (h - J)) 0`

## Main results
- `isLeast_sectorSpectrum_even`, `isLeast_sectorSpectrum_odd`: the lowest energy of each sector
- `chainGroundEnergy_ring`: the ground-state energy
- `gap_of_lt`: for `h > J` all other eigenvalues are at least `2 (h - J)` higher, for every `N`
- `ringEnergyOdd_sub_even_bounds`, `ringLevel_ge_of_ordered`: for `h < J` two almost degenerate
  states, exponentially close, and all others at least `4 (J - h)` higher
- `ringEnergyOdd_sub_even_critical`: at `h = J` the splitting is `2 J tan (π / 4N)`

## Not covered
Negative couplings. Critical exponents of the correlation functions and the continuum limit. For a
field that changes linearly in time see `FiniteSpeed/`.

## References
- P. Pfeuty, *The one-dimensional Ising model with a transverse field*, Ann. Phys. **57**, 79 (1970)
- E. Lieb, T. Schultz, D. Mattis, *Two soluble models of an antiferromagnetic chain*, Ann. Phys.
  **16**, 407 (1961)
- S. Sachdev, *Quantum Phase Transitions*
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumPhaseTransitions

open Matrix Finset Real Filter PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.StatisticalMechanics.IsingModel
open scoped Topology

variable {N : ℕ} [NeZero N] {J h : ℝ}

/-- The Hamiltonian of the ring of `N` spins. -/
noncomputable abbrev ringHamiltonian (J h : ℝ) (N : ℕ) [NeZero N] :
    Matrix (Finset (Fin N)) (Finset (Fin N)) ℝ :=
  chainHamiltonian (fun _ => J) (fun _ => h)

/-- The eigenvalues of the ring in the sector in which the spin reversal has the value `σ`. -/
def sectorSpectrum (J h σ : ℝ) (N : ℕ) [NeZero N] : Set ℝ :=
  {E | ∃ g : Finset (Fin N) → ℝ, g ≠ 0 ∧ (∀ T, g Tᶜ = σ * g T)
    ∧ ringHamiltonian J h N *ᵥ g = E • g}

/-- The energy `-∑_k ε((2k+1)π/N) / 2`: the vacuum of the antiperiodic momenta. -/
noncomputable def ringEnergyEven (J h : ℝ) (N : ℕ) : ℝ :=
  -(∑ k : Fin N, isingDispersion J h ((2 * k + 1) * π / N)) / 2

/-- The energy `-∑_k ε(2kπ/N) / 2 + max (2 (h - J)) 0`: the lowest state with an odd number of
quasiparticles of periodic momenta. -/
noncomputable def ringEnergyOdd (J h : ℝ) (N : ℕ) : ℝ :=
  -(∑ k : Fin N, isingDispersion J h (2 * k * π / N)) / 2 + max (2 * (h - J)) 0

/-! ### The quasiparticle energies -/

theorem two_mul_abs_sub_le_isingDispersion (hJ : 0 ≤ J) (hh : 0 ≤ h) (q : ℝ) :
    2 * |h - J| ≤ isingDispersion J h q := by
  unfold isingDispersion
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [← sqrt_sq_eq_abs]
  refine sqrt_le_sqrt ?_
  have := mul_le_mul_of_nonneg_left (cos_le_one q)
    (mul_nonneg (mul_nonneg zero_le_two hJ) hh)
  linear_combination this

theorem isingDispersion_nonneg (J h q : ℝ) : 0 ≤ isingDispersion J h q :=
  mul_nonneg zero_le_two (sqrt_nonneg _)

theorem isingDispersion_zero (J h : ℝ) : isingDispersion J h 0 = 2 * |h - J| := by
  rw [isingDispersion, cos_zero, ← sqrt_sq_eq_abs]
  congr 2
  ring

omit [NeZero N] in
/-- The antiperiodic momenta `(2k+1)π/N` have the energy `ε`; none of them is zero. -/
theorem modeEnergy_one (k : Fin N) :
    modeEnergy J h 1 N k = isingDispersion J h ((2 * k + 1) * π / N) := by
  have hq : closingMomentum 1 N k = (2 * k + 1) * π / N := by
    rw [closingMomentum, Nat.cast_one]
  rw [modeEnergy, ite_eq_right, hq]
  intro e
  refine cos_antiMomentum_ne_one k ?_
  rw [antiMomentum_eq, ← Complex.exp_ofReal_mul_I_re, ← closingPhase, e, Complex.one_re]

private theorem modeEnergy_zero (k : Fin N) :
    modeEnergy J h 0 N k
      = if k = 0 then 2 * (h - J) else isingDispersion J h (2 * k * π / N) := by
  have hq : closingMomentum 0 N k = 2 * k * π / N := by
    rw [closingMomentum, Nat.cast_zero, add_zero]
  have h2N : 2 * N ≠ 0 := mul_ne_zero two_ne_zero (NeZero.ne N)
  have hiff : closingPhase 0 N k = 1 ↔ k = 0 := by
    rw [closingPhase_eq_pow, add_zero,
      (Complex.isPrimitiveRoot_exp _ h2N).pow_eq_one_iff_dvd]
    refine ⟨fun hd => ?_, fun e => by rw [e]; simp⟩
    have hk := k.isLt
    have h0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    exact Fin.ext (by rw [Fin.val_zero]; omega)
  rw [modeEnergy, hq]
  exact ite_congr (propext hiff) (fun _ => rfl) fun _ => rfl

omit [NeZero N] in
/-- With an even number of quasiparticles the energy is `E₊ + ∑_(k ∈ S) ε`. -/
theorem ringLevel_of_even {S : Finset (Fin N)} (hS : Even S.card) :
    ringLevel J h N S
      = ringEnergyEven J h N + ∑ k ∈ S, isingDispersion J h ((2 * k + 1) * π / N) := by
  have hs : ringSector S = 1 := ite_eq_left hS
  rw [ringLevel, hs, ringEnergyEven]
  simp only [modeEnergy_one]
  ring

/-- With an odd number of quasiparticles the energy is `E₋ + ∑_(k ∈ S, k ≠ 0) ε` if the momentum
zero is occupied, and `E₋ + ∑_(k ∈ S) ε - 2 (h - J)` otherwise. -/
theorem ringLevel_of_odd {S : Finset (Fin N)} (hS : ¬Even S.card) :
    ringLevel J h N S
      = ringEnergyOdd J h N + ∑ k ∈ S.erase 0, isingDispersion J h (2 * k * π / N)
        - (if (0 : Fin N) ∈ S then 0
            else 2 * (h - J)) := by
  have hs : ringSector S = 0 := ite_eq_right hS
  set e : Fin N → ℝ := fun k => isingDispersion J h (2 * k * π / N) with he
  have hmode : ∀ k, modeEnergy J h 0 N k = e k + if k = 0 then 2 * (h - J) - e 0 else 0 := by
    intro k
    rw [modeEnergy_zero]
    split_ifs with hk
    · rw [hk]
      ring
    · rw [add_zero]
  have he0 : e 0 = 2 * |h - J| := by
    simp only [he, Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div,
      isingDispersion_zero]
  have hmax : max (2 * (h - J)) 0 = (h - J) + |h - J| := by
    rcases le_total 0 (h - J) with h0 | h0
    · rw [max_eq_left (by linarith), abs_of_nonneg h0]
      ring
    · rw [max_eq_right (by linarith), abs_of_nonpos h0]
      ring
  rw [ringLevel, hs, ringEnergyOdd]
  simp only [hmode, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have hsum : ∑ k ∈ S, e k = ∑ k ∈ S.erase 0, e k + if (0 : Fin N) ∈ S then e 0 else 0 := by
    split_ifs with h0
    · rw [sum_erase_add _ _ h0]
    · rw [erase_eq_of_notMem h0, add_zero]
  rw [hsum, hmax, he0]
  split_ifs <;> ring

/-! ### The two Riemann sums -/

private theorem isingDispersion_eq_sqrt (hJ : 0 < J) (q : ℝ) :
    isingDispersion J h q
      = 2 * √(J ^ 2 + h ^ 2) * √(1 - 2 * J * h / (J ^ 2 + h ^ 2) * cos q) := by
  have hpos : 0 < J ^ 2 + h ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hJ 2) (sq_nonneg h)
  rw [isingDispersion, mul_assoc 2 (√(J ^ 2 + h ^ 2)), ← sqrt_mul hpos.le]
  congr 2
  field_simp

private theorem dispersion_ratio (hJ : 0 < J) (hh : 0 ≤ h) (hne : h ≠ J) :
    0 ≤ 2 * J * h / (J ^ 2 + h ^ 2) ∧ 2 * J * h / (J ^ 2 + h ^ 2) < 1 := by
  have hpos : 0 < J ^ 2 + h ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hJ 2) (sq_nonneg h)
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg zero_le_two hJ.le) hh) hpos.le, ?_⟩
  rw [div_lt_one hpos]
  have : 0 < (h - J) ^ 2 := by
    have := sub_ne_zero.mpr hne
    positivity
  linear_combination this

omit [NeZero N] in
private theorem sum_dispersion_sub (hJ : 0 < J) :
    ∑ k : Fin N, isingDispersion J h ((2 * k + 1) * π / N)
        - ∑ k : Fin N, isingDispersion J h (2 * k * π / N)
      = 2 * √(J ^ 2 + h ^ 2)
        * (∑ k : Fin N, √(1 - 2 * J * h / (J ^ 2 + h ^ 2) * cos ((2 * k + 1) * π / N))
          - ∑ k : Fin N, √(1 - 2 * J * h / (J ^ 2 + h ^ 2) * cos (2 * k * π / N))) := by
  simp only [isingDispersion_eq_sqrt hJ, ← mul_sum, mul_sub]

/-- **The splitting at the critical point** `h = J`: `E₋ - E₊ = 2 J tan (π / 4N)`. -/
theorem ringEnergyOdd_sub_even_critical (hJ : 0 ≤ J) :
    ringEnergyOdd J J N - ringEnergyEven J J N = 2 * J * tan (π / (4 * N)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  -- `ε(q) = 4 J sin (q / 2)` on `0 ≤ q ≤ 2π`
  have hε : ∀ q : ℝ, 0 ≤ sin (q / 2) → isingDispersion J J q = 4 * J * sin (q / 2) := by
    intro q hq
    have h : J ^ 2 + J ^ 2 - 2 * J * J * cos q = (2 * J * sin (q / 2)) ^ 2 := by
      have hc : cos q = 1 - 2 * sin (q / 2) ^ 2 := by
        rw [← cos_two_mul_eq_one_sub, mul_div_cancel₀ q two_ne_zero]
      rw [hc]
      ring
    rw [isingDispersion, h, sqrt_sq (mul_nonneg (mul_nonneg zero_le_two hJ) hq)]
    ring
  have hsin : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * N → 0 ≤ sin (x * π / (2 * N)) := by
    intro x hx hx2
    refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    rw [div_le_iff₀ (by positivity), mul_comm π]
    exact mul_le_mul_of_nonneg_right hx2 pi_pos.le
  have hkN : ∀ k : Fin N, (k : ℝ) + 1 ≤ N := fun k => by exact_mod_cast k.isLt
  have hanti : ∀ k : Fin N, isingDispersion J J ((2 * k + 1) * π / N)
      = 4 * J * sin ((2 * k + 1) * π / (2 * N)) := by
    intro k
    have e : (2 * (k : ℝ) + 1) * π / N / 2 = (2 * k + 1) * π / (2 * N) := by ring
    rw [hε, e]
    rw [e]
    exact hsin _ (by positivity) (by linarith [hkN k])
  have hper : ∀ k : Fin N, isingDispersion J J (2 * k * π / N)
      = 4 * J * sin (k * π / N) := by
    intro k
    have e : 2 * (k : ℝ) * π / N / 2 = k * π / N := by ring
    have e2 : (k : ℝ) * π / N = 2 * k * π / (2 * N) := by ring
    rw [hε, e]
    rw [e, e2]
    exact hsin _ (by positivity) (by linarith [hkN k])
  rw [ringEnergyOdd, ringEnergyEven, sub_self, mul_zero, max_self, add_zero]
  simp only [hanti, hper, ← mul_sum]
  rw [sum_sin_shifted (NeZero.ne N), sum_sin_unshifted (NeZero.ne N)]
  set x : ℝ := π / (4 * N) with hx
  have h2x : π / (2 * N) = 2 * x := by
    rw [hx]
    ring
  have hxpos : 0 < x := by positivity
  have hxlt : x < π / 2 := by
    rw [hx, div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]
  have hs : sin x ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi hxpos (hxlt.trans (by linarith [pi_pos]))).ne'
  have hc : cos x ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hxlt⟩).ne'
  rw [h2x, tan_eq_sin_div_cos, sin_two_mul, cos_two_mul_eq_one_sub]
  field_simp
  ring

/-- The sum over the antiperiodic momenta is at least the sum over the periodic ones. -/
private theorem sum_dispersion_periodic_le (hJ : 0 < J) (hh : 0 ≤ h) :
    ∑ k : Fin N, isingDispersion J h (2 * k * π / N)
      ≤ ∑ k : Fin N, isingDispersion J h ((2 * k + 1) * π / N) := by
  rw [← sub_nonneg]
  by_cases hne : h = J
  · subst hne
    have h1 := ringEnergyOdd_sub_even_critical (N := N) hJ.le
    rw [ringEnergyOdd, ringEnergyEven, sub_self, mul_zero, max_self, add_zero] at h1
    have h2 : 0 ≤ tan (π / (4 * N)) := by
      have h1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
      refine tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity) ?_
      exact div_le_div_of_nonneg_left pi_pos.le two_pos (by linarith)
    have := mul_nonneg (mul_nonneg zero_le_two hJ.le) h2
    linarith
  · rw [sum_dispersion_sub hJ]
    obtain ⟨ht, ht1⟩ := dispersion_ratio hJ hh hne
    exact mul_nonneg (by positivity) (sum_sqrt_shifted_sub_bounds (NeZero.ne N) ht ht1).1

omit [NeZero N] in
private theorem ringEnergyOdd_sub_even_eq (J h : ℝ) :
    ringEnergyOdd J h N - ringEnergyEven J h N
      = (∑ k : Fin N, isingDispersion J h ((2 * k + 1) * π / N)
          - ∑ k : Fin N, isingDispersion J h (2 * k * π / N)) / 2 + max (2 * (h - J)) 0 := by
  rw [ringEnergyOdd, ringEnergyEven]
  ring

/-- The odd sector lies above the even one by at least `max (2 (h - J)) 0`. -/
theorem max_le_ringEnergyOdd_sub_even (hJ : 0 < J) (hh : 0 ≤ h) :
    max (2 * (h - J)) 0 ≤ ringEnergyOdd J h N - ringEnergyEven J h N := by
  rw [ringEnergyOdd_sub_even_eq]
  linarith [sum_dispersion_periodic_le (N := N) hJ hh]

/-- **Two almost degenerate states in the ordered phase**: for `0 ≤ h < J`, with
`t = 2 J h / (J² + h²) < 1`, the splitting of the two sectors is exponentially small in `N`. -/
theorem ringEnergyOdd_sub_even_bounds (hJ : 0 < J) (hh : 0 ≤ h) (hlt : h < J) :
    0 ≤ ringEnergyOdd J h N - ringEnergyEven J h N
      ∧ ringEnergyOdd J h N - ringEnergyEven J h N
        ≤ 2 * N * √(J ^ 2 + h ^ 2) * (2 * J * h / (J ^ 2 + h ^ 2)) ^ N
          / (1 - 2 * J * h / (J ^ 2 + h ^ 2)) := by
  obtain ⟨ht, ht1⟩ := dispersion_ratio hJ hh hlt.ne
  obtain ⟨h0, h1⟩ := sum_sqrt_shifted_sub_bounds (NeZero.ne N) ht ht1
  rw [ringEnergyOdd_sub_even_eq, sum_dispersion_sub hJ, max_eq_right (by linarith), add_zero]
  refine ⟨by positivity, ?_⟩
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 (by positivity)) zero_le_two).trans_eq ?_
  ring

/-- For `0 < h < J` the splitting does not vanish. -/
theorem ringEnergyEven_lt_odd (hJ : 0 < J) (hh : 0 < h) :
    ringEnergyEven J h N < ringEnergyOdd J h N := by
  rw [← sub_pos]
  rcases lt_trichotomy h J with hlt | rfl | hlt
  · obtain ⟨-, ht1⟩ := dispersion_ratio hJ hh.le hlt.ne
    have hpos : 0 < J ^ 2 + h ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hJ 2) (sq_nonneg h)
    have ht : 0 < 2 * J * h / (J ^ 2 + h ^ 2) := div_pos (by positivity) hpos
    have h1 := sum_sqrt_shifted_sub_pos (NeZero.ne N) ht ht1
    rw [ringEnergyOdd_sub_even_eq, sum_dispersion_sub hJ, max_eq_right (by linarith), add_zero]
    positivity
  · rw [ringEnergyOdd_sub_even_critical hh.le]
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    refine mul_pos (by positivity) (tan_pos_of_pos_of_lt_pi_div_two (by positivity) ?_)
    exact div_lt_div_of_pos_left pi_pos two_pos (by linarith)
  · exact lt_of_lt_of_le (lt_max_of_lt_left (by linarith))
      (max_le_ringEnergyOdd_sub_even hJ hh.le)

/-! ### The spectrum of the two sectors -/

/-- The eigenvalues of the ring are the energies `ringLevel`. -/
theorem spectrum_ringHamiltonian (hJ : 0 < J) (hh : 0 ≤ h) :
    spectrum ℝ (ringHamiltonian J h N) = Set.range (ringLevel J h N) := by
  obtain ⟨b, hb, -⟩ := exists_ring_spectral_basis (N := N) hJ hh
  exact spectrum_eq_range_of_complex_basis b _ hb

/-- **The spectrum of a sector**: the energies of the states with the right number of
quasiparticles. -/
theorem sectorSpectrum_eq (hJ : 0 < J) (hh : 0 ≤ h) (σ : ℝ) :
    sectorSpectrum J h σ N = ringLevel J h N '' {S | (-1 : ℝ) ^ S.card = σ} := by
  obtain ⟨b, hb, hbp⟩ := exists_ring_spectral_basis (N := N) hJ hh
  set M := (ringHamiltonian J h N).map Complex.ofReal with hM
  ext E
  constructor
  · rintro ⟨g, hg0, hgp, hg⟩
    set w : Finset (Fin N) → ℂ := fun T => (g T : ℂ) with hw
    have hw0 : w ≠ 0 := fun e => hg0 (funext fun T => Complex.ofReal_eq_zero.mp (congrFun e T))
    obtain ⟨S, hS⟩ : ∃ S, b.repr w S ≠ 0 := by
      by_contra h0
      push Not at h0
      refine hw0 (b.repr.map_eq_zero_iff.mp (Finsupp.ext fun S => ?_))
      rw [h0 S, zero_apply]
    have hMw : M *ᵥ w = (E : ℂ) • w := by
      funext T
      have := congrArg (fun x : ℝ => (x : ℂ)) (congrFun hg T)
      simpa [hM, hw, mulVec, dotProduct] using this
    have h1 : M *ᵥ w = ∑ U, (b.repr w U * (ringLevel J h N U : ℂ)) • b U := by
      conv_lhs => rw [← b.sum_repr w]
      rw [← Matrix.mulVecLin_apply, map_sum]
      refine sum_congr rfl fun U _ => ?_
      rw [map_smul, Matrix.mulVecLin_apply, hM, hb, smul_smul]
    have h2 : (fun T => w Tᶜ) = ∑ U, (b.repr w U * (-1) ^ U.card) • b U := by
      funext T
      conv_lhs => rw [← b.sum_repr w]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbp, mul_assoc]
    have h3 : (fun T => w Tᶜ) = (σ : ℂ) • w := by
      funext T
      simp only [hw, hgp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    have hE : (ringLevel J h N S : ℂ) = E := by
      have h4 := congrArg (fun x => b.repr x S) (h1.symm.trans hMw)
      simp only [b.repr_sum_self, map_smul, smul_apply, smul_eq_mul] at h4
      exact mul_left_cancel₀ hS (h4.trans (mul_comm _ _))
    have hP : ((-1 : ℂ)) ^ S.card = σ := by
      have h4 := congrArg (fun x => b.repr x S) (h2.symm.trans h3)
      simp only [b.repr_sum_self, map_smul, smul_apply, smul_eq_mul] at h4
      exact mul_left_cancel₀ hS (h4.trans (mul_comm _ _))
    exact ⟨S, by exact_mod_cast hP, Complex.ofReal_injective hE⟩
  · rintro ⟨S, hS, rfl⟩
    have hS' : ((-1 : ℂ)) ^ S.card = σ := by exact_mod_cast hS
    have hre : ∀ (f : ℂ →ₗ[ℝ] ℝ), (fun T => f (b S T)) ≠ 0 →
        ringLevel J h N S ∈ sectorSpectrum J h σ N := by
      intro f hf
      refine ⟨_, hf, fun T => ?_, funext fun T => ?_⟩
      · rw [hbp, hS', ← Complex.real_smul, map_smul, smul_eq_mul]
      · have := congrArg f (congrFun (hb S) T)
        rw [Pi.smul_apply, smul_eq_mul, ← Complex.real_smul, map_smul] at this
        rw [Pi.smul_apply, ← this]
        simp only [hM, mulVec, dotProduct, map_sum, Matrix.map_apply, ← Complex.real_smul,
          map_smul, smul_eq_mul]
    by_cases h0 : (fun T => (b S T).re) = 0
    · refine hre Complex.imLm fun h0' => b.ne_zero S (funext fun T => ?_)
      exact Complex.ext (congrFun h0 T) (congrFun h0' T)
    · exact hre Complex.reLm h0

private theorem zero_lt_card_erase_of_ne {S : Finset (Fin N)} (hS : ¬Even S.card)
    (h0 : (0 : Fin N) ∈ S) (hne : S ≠ {0}) : 2 ≤ (S.erase 0).card := by
  have h1 := card_erase_add_one h0
  have h2 : (S.erase 0).card ≠ 0 := fun e => by
    rw [card_eq_zero, erase_eq_empty_iff] at e
    rcases e with e | e
    · rw [e] at h0
      simp at h0
    · exact hne e
  rcases Nat.not_even_iff_odd.mp hS with ⟨m, hm⟩
  omega

/-- The states with an odd number of quasiparticles lie above `E₋`. -/
theorem ringEnergyOdd_le_ringLevel (hJ : 0 ≤ J) (hh : 0 ≤ h) {S : Finset (Fin N)}
    (hS : ¬Even S.card) : ringEnergyOdd J h N ≤ ringLevel J h N S := by
  rw [ringLevel_of_odd hS]
  split_ifs with h0
  · rw [sub_zero]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => isingDispersion_nonneg _ _ _)
  · rw [erase_eq_of_notMem h0]
    obtain ⟨k, hk⟩ : S.Nonempty :=
      card_pos.mp (Nat.pos_of_ne_zero fun e => hS (e ▸ Even.zero))
    have h1 := single_le_sum (f := fun k : Fin N => isingDispersion J h (2 * k * π / N))
      (fun _ _ => isingDispersion_nonneg _ _ _) hk
    have h2 := two_mul_abs_sub_le_isingDispersion hJ hh (2 * k * π / N)
    have h3 := le_abs_self (h - J)
    linarith

/-- **The lowest energy of the even sector** is `-∑_anti ε / 2`. -/
theorem isLeast_sectorSpectrum_even (hJ : 0 < J) (hh : 0 ≤ h) :
    IsLeast (sectorSpectrum J h 1 N) (ringEnergyEven J h N) := by
  rw [sectorSpectrum_eq hJ hh]
  refine ⟨⟨∅, by simp, ?_⟩, ?_⟩
  · rw [ringLevel_of_even (by simp), sum_empty, add_zero]
  · rintro E ⟨S, hS, rfl⟩
    rw [ringLevel_of_even ((neg_one_pow_eq_one_iff_even (by norm_num)).mp hS)]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => isingDispersion_nonneg _ _ _)

/-- **The lowest energy of the odd sector** is `-∑_per ε / 2 + max (2 (h - J)) 0`. -/
theorem isLeast_sectorSpectrum_odd (hJ : 0 < J) (hh : 0 ≤ h) :
    IsLeast (sectorSpectrum J h (-1) N) (ringEnergyOdd J h N) := by
  rw [sectorSpectrum_eq hJ hh]
  have hodd : ¬Even ({0} : Finset (Fin N)).card := by simp
  refine ⟨⟨{0}, by simp, ?_⟩, ?_⟩
  · rw [ringLevel_of_odd hodd, ite_eq_left (mem_singleton_self _), erase_singleton,
      sum_empty, add_zero, sub_zero]
  · rintro E ⟨S, hS, rfl⟩
    refine ringEnergyOdd_le_ringLevel hJ.le hh fun he => ?_
    rw [Set.mem_ofPred_eq, he.neg_one_pow] at hS
    norm_num at hS

/-- The lowest eigenvalue of the ring is that of the even sector. -/
theorem isLeast_spectrum_ringHamiltonian (hJ : 0 < J) (hh : 0 ≤ h) :
    IsLeast (spectrum ℝ (ringHamiltonian J h N)) (ringEnergyEven J h N) := by
  rw [spectrum_ringHamiltonian hJ hh]
  refine ⟨⟨∅, by rw [ringLevel_of_even (by simp), sum_empty, add_zero]⟩, ?_⟩
  rintro E ⟨S, rfl⟩
  by_cases hS : Even S.card
  · rw [ringLevel_of_even hS]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => isingDispersion_nonneg _ _ _)
  · have h1 := max_le_ringEnergyOdd_sub_even (N := N) hJ hh
    have h2 := ringEnergyOdd_le_ringLevel hJ.le hh hS
    have h3 := le_max_right (2 * (h - J)) 0
    linarith

/-- **The ground-state energy of the ring**: `E₀ = -∑_k ε((2k+1)π/N) / 2`. -/
theorem chainGroundEnergy_ring (hJ : 0 < J) (hh : 0 ≤ h) :
    chainGroundEnergy (N := N) (fun _ => J) (fun _ => h) = ringEnergyEven J h N :=
  (isLeast_spectrum_ringHamiltonian hJ hh).csInf_eq

/-! ### The gap -/

omit [NeZero N] in
/-- With two or more quasiparticles in the even sector the energy rises by `4 |h - J|`. -/
theorem le_ringLevel_of_even (hJ : 0 ≤ J) (hh : 0 ≤ h) {S : Finset (Fin N)} (hS : Even S.card)
    (hne : S ≠ ∅) : ringEnergyEven J h N + 4 * |h - J| ≤ ringLevel J h N S := by
  rw [ringLevel_of_even hS]
  have h2 : 2 ≤ S.card := by
    have := card_ne_zero.mpr (ne_empty_iff_nonempty.mp hne)
    rcases hS with ⟨m, hm⟩
    omega
  have h1 := card_nsmul_le_sum S (fun k : Fin N => isingDispersion J h ((2 * k + 1) * π / N))
    (2 * |h - J|) fun k _ => two_mul_abs_sub_le_isingDispersion hJ hh _
  rw [nsmul_eq_mul] at h1
  have h3 := mul_le_mul_of_nonneg_right (Nat.ofNat_le_cast.mpr h2 : (2 : ℝ) ≤ S.card)
    (mul_nonneg zero_le_two (abs_nonneg (h - J)))
  linarith

/-- **Two states below a gap in the ordered phase**: apart from the states without quasiparticles
and with the single quasiparticle of momentum zero, every eigenstate has an energy of at least
`E₊ + 4 (J - h)`. -/
theorem ringLevel_ge_of_ordered (hJ : 0 < J) (hh : 0 ≤ h) (hlt : h < J) {S : Finset (Fin N)}
    (h0 : S ≠ ∅) (h1 : S ≠ {0}) :
    ringEnergyEven J h N + 4 * (J - h) ≤ ringLevel J h N S := by
  have habs : |h - J| = J - h := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
  by_cases hS : Even S.card
  · rw [← habs]
    exact le_ringLevel_of_even hJ.le hh hS h0
  · have hsplit := (ringEnergyOdd_sub_even_bounds (N := N) hJ hh hlt).1
    have hε : ∀ k : Fin N, 2 * (J - h) ≤ isingDispersion J h (2 * k * π / N) := fun k =>
      habs ▸ two_mul_abs_sub_le_isingDispersion hJ.le hh _
    have hsum : ∀ T : Finset (Fin N), (T.card : ℝ) * (2 * (J - h))
        ≤ ∑ k ∈ T, isingDispersion J h (2 * k * π / N) := fun T => by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun k _ => hε k
    have h2 : ∀ T : Finset (Fin N), ∀ n : ℕ, n ≤ T.card → (n : ℝ) * (2 * (J - h))
        ≤ ∑ k ∈ T, isingDispersion J h (2 * k * π / N) := fun T n hn =>
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
        (mul_nonneg zero_le_two (sub_pos.mpr hlt).le)).trans (hsum T)
    rw [ringLevel_of_odd hS]
    split_ifs with hm
    · have := h2 _ 2 (zero_lt_card_erase_of_ne hS hm h1)
      push_cast at this
      linarith
    · rw [erase_eq_of_notMem hm]
      have := h2 S 1 (card_pos.mpr (ne_empty_iff_nonempty.mp h0))
      push_cast at this
      linarith

/-- **The gap in the disordered phase**: for `h > J` every eigenvalue of the ring other than the
ground-state energy lies at least `2 (h - J)` above it, for every length `N`. -/
theorem gap_of_lt (hJ : 0 < J) (hlt : J < h) {E : ℝ}
    (hE : E ∈ spectrum ℝ (ringHamiltonian J h N)) (hne : E ≠ ringEnergyEven J h N) :
    ringEnergyEven J h N + 2 * (h - J) ≤ E := by
  have hh : 0 ≤ h := hJ.le.trans hlt.le
  rw [spectrum_ringHamiltonian hJ hh] at hE
  obtain ⟨S, rfl⟩ := hE
  by_cases hS : Even S.card
  · have h0 : S ≠ ∅ := fun e => hne (by rw [e, ringLevel_of_even (by simp), sum_empty, add_zero])
    have h1 := le_ringLevel_of_even hJ.le hh hS h0
    rw [abs_of_pos (sub_pos.mpr hlt)] at h1
    linarith
  · have h1 := max_le_ringEnergyOdd_sub_even (N := N) hJ hh
    have h2 := ringEnergyOdd_le_ringLevel hJ.le hh hS
    have h3 := le_max_left (2 * (h - J)) 0
    linarith

/-- For `h > J` the splitting of the two sectors tends to `2 (h - J)`: the gap does not close. -/
theorem tendsto_ringEnergyOdd_sub_even (hJ : 0 < J) (hlt : J < h) :
    Tendsto (fun N : ℕ => ringEnergyOdd J h (N + 1) - ringEnergyEven J h (N + 1)) atTop
      (𝓝 (2 * (h - J))) := by
  have hh : 0 ≤ h := hJ.le.trans hlt.le
  obtain ⟨ht, ht1⟩ := dispersion_ratio hJ hh hlt.ne'
  set t := 2 * J * h / (J ^ 2 + h ^ 2) with htdef
  have hb : Tendsto (fun N : ℕ => 2 * √(J ^ 2 + h ^ 2) * ((N + 1 : ℕ) * t ^ (N + 1)) / (1 - t)
      + 2 * (h - J)) atTop (𝓝 (2 * (h - J))) := by
    have h1 := (tendsto_self_mul_const_pow_of_lt_one ht ht1).comp (tendsto_add_atTop_nat 1)
    have h2 := ((h1.const_mul (2 * √(J ^ 2 + h ^ 2))).div_const (1 - t)).add_const (2 * (h - J))
    simpa [Function.comp_def] using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun N => ?_)
    fun N => ?_
  · exact (le_max_left _ _).trans (max_le_ringEnergyOdd_sub_even hJ hh)
  · obtain ⟨-, h1⟩ := sum_sqrt_shifted_sub_bounds (Nat.succ_ne_zero N) ht ht1
    dsimp only
    rw [ringEnergyOdd_sub_even_eq, sum_dispersion_sub hJ, max_eq_left (by linarith), ← htdef]
    refine add_le_add ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by positivity)) zero_le_two).trans_eq ?_) le_rfl
    rw [Nat.succ_eq_add_one]
    ring

/-- **The gap closes like `1 / N` at the critical point**: `N (E₋ - E₊) → π J / 2`, the
dynamical exponent is one. -/
theorem tendsto_mul_ringEnergyOdd_sub_even_critical (hJ : 0 ≤ J) :
    Tendsto (fun N : ℕ => (N + 1 : ℕ) * (ringEnergyOdd J J (N + 1) - ringEnergyEven J J (N + 1)))
      atTop (𝓝 (π * J / 2)) := by
  have hslope : Tendsto (fun x => tan x / x) (𝓝[≠] 0) (𝓝 1) := by
    have h := (hasDerivAt_tan (x := 0) (by rw [cos_zero]; exact one_ne_zero)).tendsto_slope_zero
    rw [cos_zero, one_pow, div_one] at h
    refine h.congr fun x => ?_
    rw [zero_add, tan_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]
  have hx : Tendsto (fun N : ℕ => π / (4 * (N + 1 : ℕ))) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun N => ?_⟩
    · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (π / 4)
      rw [mul_zero] at h1
      refine h1.congr fun N => ?_
      push_cast
      field_simp
    · exact div_ne_zero pi_ne_zero (by positivity)
  have h := (hslope.comp hx).const_mul (π * J / 2)
  rw [mul_one] at h
  refine h.congr fun N => ?_
  have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [ringEnergyOdd_sub_even_critical hJ, Function.comp_apply]
  field_simp
  ring

end PhysicsMath.CondensedMatter.QuantumPhaseTransitions
