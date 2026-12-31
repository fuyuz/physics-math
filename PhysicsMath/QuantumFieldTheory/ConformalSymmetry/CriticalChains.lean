module

public import PhysicsMath.CondensedMatter.QuantumPhaseTransitions.RingEnergies
public import PhysicsMath.Mathematics.InverseSine

/-!
# Finite size corrections of chains at a critical point

For a conformally invariant chain of `N` sites with periodic ends the ground state energy is
expected to be `E₀ = e N - π c v / (6 N) + …`, where `v` is the speed of the excitations and `c` the
central charge of Virasoro's algebra (Blöte, Cardy, Nightingale; Affleck). Here the energies of two
free chains are expanded.

* The critical ring of Ising spins, `J = h = 1`, has `E₀ = -2 / sin (π / 2N)
  = -4N/π - π/(6N) + O(N⁻³)`. The excitation energy is `4 |sin (q/2)|`, so `v = 2`, and the
  correction is `-π c v/(6N)` with `c = 1/2`.
* Free fermions on a ring of `N = 4m + 2` sites with the band `-2 cos k` (the XX chain at zero
  magnetization) have `E₀ = -2 / sin (π / N) = -2N/π - π/(3N) + O(N⁻³)`. Here `v = 2` and the
  correction has `c = 1`.

## Physical assumptions
The formula `-π c v/(6 N)` is not derived: it is how the coefficient is read, an input of the
interpretation that needs the conformal field theory of the continuum limit. The theorems are the
expansions. For the XX chain the energy is that of fermions with the periodic momenta `2πk/N`; the
transformation from the spins is not carried out here.

## Main results
- `chainGroundEnergy_critical`: the Ising ring, `E₀ = -2 / sin (π / 2N)`
- `criticalIsing_expansion`: `|E₀ + 4N/π + π/(6N)| ≤ π³/(72 N³)`
- `isLeast_hopping`: the lowest energy of the fermions is `-2 / sin (π / N)`
- `hopping_expansion`: `|E₀ + 2N/π + π/(3N)| ≤ π³/(9 N³)`

## References
- H. W. J. Blöte, J. L. Cardy, M. P. Nightingale, *Conformal invariance, the central charge, and
  universal finite-size amplitudes at criticality*, Phys. Rev. Lett. **56**, 742 (1986),
  doi 10.1103/PhysRevLett.56.742
- I. Affleck, *Universal term in the free energy at a critical point and the conformal anomaly*,
  Phys. Rev. Lett. **56**, 746 (1986), doi 10.1103/PhysRevLett.56.746
-/

@[expose] public section

namespace PhysicsMath.QuantumFieldTheory.ConformalSymmetry

open Real Finset PhysicsMath.Mathematics PhysicsMath.CondensedMatter.QuantumPhaseTransitions
open PhysicsMath.StatisticalMechanics.IsingModel

/-- The expansion of `-2 / sin x`. -/
private theorem neg_two_div_sin_bound {x : ℝ} (hx : 0 < x) (h : x ≤ π / 2) :
    |-2 / sin x + 2 / x + x / 3| ≤ x ^ 3 / 9 := by
  obtain ⟨l, u⟩ := inv_sin_sub_bounds hx h
  have e : -2 / sin x + 2 / x + x / 3 = -2 * (1 / sin x - 1 / x - x / 6) := by ring
  rw [e, abs_le]
  constructor <;> linarith

/-! ### The Ising ring -/

private theorem sum_sin_odd (N : ℕ) [NeZero N] :
    ∑ k ∈ range N, sin ((2 * k + 1) * (π / (2 * N))) = 1 / sin (π / (2 * N)) := by
  set a := π / (2 * N) with ha
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have a0 : 0 < a := by positivity
  have aπ : a < π := by
    rw [ha, div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]
  have s : sin a ≠ 0 := (sin_pos_of_pos_of_lt_pi a0 aπ).ne'
  have step : ∀ k : ℕ, 2 * sin a * sin ((2 * k + 1) * a)
      = cos (2 * k * a) - cos (2 * (k + 1 : ℕ) * a) := fun k => by
    rw [cos_sub_cos]
    push_cast
    rw [show (2 * k * a + 2 * (k + 1) * a) / 2 = (2 * k + 1) * a by ring,
      show (2 * k * a - 2 * (k + 1) * a) / 2 = -a by ring, sin_neg]
    ring
  have total : 2 * sin a * ∑ k ∈ range N, sin ((2 * k + 1) * a) = 2 := by
    rw [mul_sum, sum_congr rfl fun k _ => step k,
      sum_range_sub' (fun k : ℕ => cos (2 * k * a))]
    have : 2 * (N : ℝ) * a = π := by
      rw [ha]
      field_simp
    rw [this, cos_pi, Nat.cast_zero, mul_zero, zero_mul, cos_zero]
    norm_num
  rw [eq_div_iff s]
  linear_combination total / 2

/-- **The ground state energy of the critical Ising ring** is `-2 / sin (π / 2N)`. -/
theorem chainGroundEnergy_critical (N : ℕ) [NeZero N] :
    chainGroundEnergy (N := N) (fun _ => 1) (fun _ => 1) = -2 / sin (π / (2 * N)) := by
  rw [chainGroundEnergy_ring one_pos zero_le_one, ringEnergyEven]
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have mode : ∀ k : Fin N, isingDispersion 1 1 ((2 * k + 1) * π / N)
      = 4 * sin ((2 * (k : ℕ) + 1) * (π / (2 * N))) := by
    intro k
    set b := (2 * (k : ℕ) + 1) * (π / (2 * N)) with hb
    have e : (2 * (k : ℕ) + 1) * π / N = 2 * b := by
      rw [hb]
      field_simp
    have k1 : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
    have sb : 0 ≤ sin b := by
      refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      rw [hb, mul_div_assoc', div_le_iff₀ (by positivity), mul_comm π]
      exact mul_le_mul_of_nonneg_right (by linarith) pi_pos.le
    have sq : (1 : ℝ) ^ 2 + 1 ^ 2 - 2 * 1 * 1 * cos (2 * b) = (2 * sin b) ^ 2 := by
      rw [cos_two_mul, cos_sq']
      ring
    rw [isingDispersion, e, sq, sqrt_sq (by positivity)]
    ring
  rw [sum_congr rfl fun k _ => mode k, ← mul_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => sin ((2 * k + 1) * (π / (2 * N)))), sum_sin_odd]
  ring

/-- **The finite size correction of the critical Ising ring** is `-π/(6N)`. -/
theorem criticalIsing_expansion (N : ℕ) [NeZero N] :
    |chainGroundEnergy (N := N) (fun _ => 1) (fun _ => 1) + 4 * N / π + π / (6 * N)|
      ≤ π ^ 3 / (72 * N ^ 3) := by
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have x2 : π / (2 * N) ≤ π / 2 :=
    div_le_div_of_nonneg_left pi_pos.le two_pos (by linarith)
  have h := neg_two_div_sin_bound (x := π / (2 * N)) (by positivity) x2
  rw [chainGroundEnergy_critical]
  have e1 : -2 / sin (π / (2 * N)) + 4 * N / π + π / (6 * N)
      = -2 / sin (π / (2 * N)) + 2 / (π / (2 * N)) + π / (2 * N) / 3 := by
    field_simp
    ring
  have e2 : π ^ 3 / (72 * N ^ 3) = (π / (2 * N)) ^ 3 / 9 := by
    field_simp
    ring
  rwa [e1, e2]

/-! ### Free fermions with a cosine band -/

/-- The energy `-2 cos (2πk/N)` of a fermion with the periodic momentum `2πk/N`. -/
noncomputable def hoppingEnergy (N : ℕ) (k : ℤ) : ℝ := -2 * cos (2 * π * k / N)

private theorem hoppingEnergy_periodic {N : ℕ} (hN : N ≠ 0) :
    Function.Periodic (hoppingEnergy N) (N : ℤ) := fun k => by
  have e : 2 * π * ((k + N : ℤ) : ℝ) / N = 2 * π * k / N + 2 * π := by
    push_cast
    field_simp
  rw [hoppingEnergy, hoppingEnergy, e, cos_add_two_pi]

/-- A sum over a period does not depend on where it starts. -/
private theorem sum_range_periodic_sub {f : ℤ → ℝ} {N : ℕ} (hf : Function.Periodic f (N : ℤ))
    (m : ℕ) : ∑ k ∈ range N, f (k - m) = ∑ k ∈ range N, f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih]
    have a := sum_range_succ' (fun k : ℕ => f (k - (m + 1 : ℕ))) N
    have b := sum_range_succ (fun k : ℕ => f (k - (m + 1 : ℕ))) N
    have shift : ∀ k : ℕ, f (((k + 1 : ℕ) : ℤ) - (m + 1 : ℕ)) = f (k - m) := fun k => by
      congr 1
      push_cast
      ring
    have per : f ((N : ℤ) - (m + 1 : ℕ)) = f (((0 : ℕ) : ℤ) - (m + 1 : ℕ)) := by
      rw [Nat.cast_zero, zero_sub, sub_eq_neg_add]
      exact hf _
    simp only [shift] at a
    rw [per] at b
    exact add_right_cancel (b.symm.trans a)

private theorem sum_min_hopping (m : ℕ) :
    ∑ k ∈ range (4 * m + 2), min (hoppingEnergy (4 * m + 2) k) 0
      = -2 / sin (π / (4 * m + 2 : ℕ)) := by
  set N := 4 * m + 2 with hN
  set a := π / (N : ℝ) with ha
  have NR : (N : ℝ) = 4 * m + 2 := by
    rw [hN]
    push_cast
    ring
  have N0 : (0 : ℝ) < N := by
    rw [NR]
    positivity
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have a0 : 0 < a := div_pos pi_pos N0
  have aN : a * (4 * m + 2) = π := by
    rw [← NR, ha, div_mul_cancel₀ _ N0.ne']
  have s : sin a ≠ 0 := by
    refine (sin_pos_of_pos_of_lt_pi a0 ?_).ne'
    nlinarith
  have arg : ∀ k : ℤ, hoppingEnergy N k = -2 * cos (2 * k * a) := fun k => by
    rw [hoppingEnergy, ha]
    congr 2
    ring
  have per : Function.Periodic (fun k => min (hoppingEnergy N k) 0) (N : ℤ) := fun k => by
    dsimp only
    rw [hoppingEnergy_periodic (by omega) k]
  rw [← sum_range_periodic_sub per m, show N = (2 * m + 1) + (2 * m + 1) by omega,
    sum_range_add, show (2 * m + 1) + (2 * m + 1) = N by omega]
  -- the occupied momenta
  have occ : ∀ k ∈ range (2 * m + 1), min (hoppingEnergy N (k - m)) 0
      = -2 * cos (2 * ((k : ℝ) - m) * a) := by
    intro k hk
    have k1 : (k : ℝ) ≤ 2 * m := by exact_mod_cast Nat.le_of_lt_succ (mem_range.1 hk)
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have c : 0 ≤ cos (2 * ((k : ℝ) - m) * a) :=
      cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
    rw [arg, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, min_eq_left (by linarith)]
  have empty : ∀ k ∈ range (2 * m + 1),
      min (hoppingEnergy N (((2 * m + 1 + k : ℕ) : ℤ) - m)) 0 = 0 := by
    intro k hk
    have k1 : (k : ℝ) ≤ 2 * m := by exact_mod_cast Nat.le_of_lt_succ (mem_range.1 hk)
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have c : cos (2 * ((m : ℝ) + 1 + k) * a) ≤ 0 :=
      cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
    have e : ((((2 * m + 1 + k : ℕ) : ℤ) - m : ℤ) : ℝ) = (m : ℝ) + 1 + k := by
      push_cast
      ring
    rw [arg, e, min_eq_right (by linarith)]
  rw [sum_congr rfl occ, sum_eq_zero empty, add_zero, ← mul_sum]
  have step : ∀ k : ℕ, 2 * sin a * cos (2 * ((k : ℝ) - m) * a)
      = sin ((2 * ((k + 1 : ℕ) - (m : ℝ)) - 1) * a) - sin ((2 * ((k : ℝ) - m) - 1) * a) := by
    intro k
    rw [sin_sub_sin]
    push_cast
    rw [show ((2 * ((k : ℝ) + 1 - m) - 1) * a - (2 * ((k : ℝ) - m) - 1) * a) / 2 = a by ring,
      show ((2 * ((k : ℝ) + 1 - m) - 1) * a + (2 * ((k : ℝ) - m) - 1) * a) / 2
        = 2 * ((k : ℝ) - m) * a by ring]
  have total : 2 * sin a * ∑ k ∈ range (2 * m + 1), cos (2 * ((k : ℝ) - m) * a) = 2 := by
    rw [mul_sum, sum_congr rfl fun k _ => step k,
      sum_range_sub (fun k : ℕ => sin ((2 * ((k : ℝ) - m) - 1) * a))]
    have top : (2 * (((2 * m + 1 : ℕ) : ℝ) - m) - 1) * a = π / 2 := by
      push_cast
      linear_combination aN / 2
    have bottom : (2 * (((0 : ℕ) : ℝ) - m) - 1) * a = -(π / 2) := by
      push_cast
      linear_combination -aN / 2
    rw [top, bottom, sin_neg, sin_pi_div_two]
    norm_num
  rw [eq_div_iff s]
  linear_combination -total

/-- **The ground state energy of the fermions**: the lowest energy of all sets of occupied momenta
on a ring of `4m + 2` sites is `-2 / sin (π / N)`. -/
theorem isLeast_hopping (m : ℕ) :
    IsLeast (Set.range fun S : Finset (Fin (4 * m + 2)) =>
        ∑ k ∈ S, hoppingEnergy (4 * m + 2) (k : ℕ))
      (-2 / sin (π / (4 * m + 2 : ℕ))) := by
  rw [← sum_min_hopping,
    ← Fin.sum_univ_eq_sum_range (fun k : ℕ => min (hoppingEnergy (4 * m + 2) k) 0)]
  constructor
  · refine ⟨univ.filter fun k : Fin (4 * m + 2) => hoppingEnergy (4 * m + 2) (k : ℕ) ≤ 0, ?_⟩
    dsimp only
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    rw [min_def]
  · rintro _ ⟨S, rfl⟩
    refine le_trans ?_ (sum_le_sum fun k (_ : k ∈ S) => min_le_left _ (0 : ℝ))
    exact sum_le_sum_of_subset_of_nonpos (subset_univ S) fun k _ _ => min_le_right _ _

/-- **The finite size correction of the fermions** is `-π/(3N)`. -/
theorem hopping_expansion (m : ℕ) :
    |-2 / sin (π / (4 * m + 2 : ℕ)) + 2 * (4 * m + 2 : ℕ) / π + π / (3 * (4 * m + 2 : ℕ))|
      ≤ π ^ 3 / (9 * ((4 * m + 2 : ℕ) : ℝ) ^ 3) := by
  set N : ℝ := ((4 * m + 2 : ℕ) : ℝ) with hN
  have N2 : (2 : ℝ) ≤ N := by
    rw [hN]
    exact_mod_cast Nat.le_add_left 2 (4 * m)
  have x2 : π / N ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le two_pos N2
  have h := neg_two_div_sin_bound (x := π / N) (div_pos pi_pos (by linarith)) x2
  have e1 : -2 / sin (π / N) + 2 * N / π + π / (3 * N)
      = -2 / sin (π / N) + 2 / (π / N) + π / N / 3 := by
    have : N ≠ 0 := by linarith
    field_simp
  have e2 : π ^ 3 / (9 * N ^ 3) = (π / N) ^ 3 / 9 := by
    have : N ≠ 0 := by linarith
    field_simp
  rwa [e1, e2]

end PhysicsMath.QuantumFieldTheory.ConformalSymmetry
