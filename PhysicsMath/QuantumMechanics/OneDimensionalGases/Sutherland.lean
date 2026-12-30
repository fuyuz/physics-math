module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PhysicsMath.Mathematics.PairProductDerivatives

/-!
# Sutherland's gas: inverse square interaction on a ring

`N` particles on a ring of length `L` with the Hamiltonian `H = -∑∂_i² + V` (`ħ = 1`, `2m = 1`) and
`V = 2λ(λ-1)(π/L)² ∑_{i<j} 1/sin²(π(x_i - x_j)/L)`, the inverse square of the chord. Where no two
particles are at the same place, `ψ₀ = ∏_{i<j} |sin(π(x_i - x_j)/L)|^λ` solves `Hψ₀ = E₀ψ₀` with
`E₀ = (π/L)² λ² N(N² - 1)/3`. The terms of three particles cancel up to a constant because
`cot a cot b + cot b cot c + cot c cot a = 1` for `a + b + c = 0`.

## Physical assumptions
- Schrödinger's equation for `N` particles on a line.
- The **pair potential** is an input. No statistics is imposed: the functions here are symmetric.

## Main results
- `sutherland_schrodinger`: `Hψ₀ = E₀ψ₀`
- `sutherlandState_pos`, `contDiffOn_sutherlandState`

## Not covered
The points where particles meet (the behaviour there selects the solution), and excited states.
That `E₀` is the lowest energy for a fixed order of the particles is shown in `GroundState.lean`.

## References
- B. Sutherland, *Quantum Many-Body Problem in One Dimension: Ground State*, J. Math. Phys. **12**,
  246 (1971)
- B. Sutherland, *Exact Results for a Quantum Many-Body Problem in One Dimension*, Phys. Rev. A
  **4**, 2019 (1971)
-/

@[expose] public section

open Real Finset PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.QuantumMechanics.OneDimensionalGases

variable {N : ℕ} {lam L : ℝ} {x : Fin N → ℝ}

/-- The potential `2λ(λ-1)(π/L)² ∑_{i<j} 1/sin²(π(x_i - x_j)/L)`. -/
noncomputable def sutherlandPotential (lam L : ℝ) (x : Fin N → ℝ) : ℝ :=
  2 * lam * (lam - 1) * (π / L) ^ 2 * ∑ i, ∑ j ∈ Ioi i, 1 / sin (π / L * (x i - x j)) ^ 2

/-- The state `∏_{i<j} |sin(π(x_i - x_j)/L)|^λ`. -/
noncomputable def sutherlandState (lam L : ℝ) (x : Fin N → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Ioi i, |sin (π / L * (x i - x j))| ^ lam

/-- The energy `(π/L)² λ² N(N² - 1)/3`. -/
noncomputable def sutherlandEnergy (lam L : ℝ) (N : ℕ) : ℝ :=
  (π / L) ^ 2 * lam ^ 2 * (N * ((N : ℝ) ^ 2 - 1)) / 3

/-- The differences of positions at which no two particles of the ring meet. -/
def ringSeparations (L : ℝ) : Set ℝ := {s | sin (π / L * s) ≠ 0}

/-- The configurations in which no two particles of the ring are at the same place. -/
abbrev ringConfigurations (N : ℕ) (L : ℝ) : Set (Fin N → ℝ) := pairDomain N (ringSeparations L)

theorem isOpen_ringSeparations (L : ℝ) : IsOpen (ringSeparations L) :=
  isOpen_ne.preimage (by fun_prop : Continuous fun s => sin (π / L * s))

theorem isOpen_ringConfigurations (N : ℕ) (L : ℝ) : IsOpen (ringConfigurations N L) :=
  isOpen_pairDomain (isOpen_ringSeparations L)

private noncomputable def logSin (lam L s : ℝ) : ℝ := lam * log (sin (π / L * s))

theorem sutherlandState_pos (hx : x ∈ ringConfigurations N L) : 0 < sutherlandState lam L x :=
  prod_pos fun i _ => prod_pos fun j hj =>
    rpow_pos_of_pos (abs_pos.2 (hx i j (mem_Ioi.1 hj).ne)) lam

private theorem sutherlandState_eq (hx : x ∈ ringConfigurations N L) :
    sutherlandState lam L x = exp (pairPotentialSum (logSin lam L) 0 x) := by
  have hdiag : ∀ i : Fin N, ∑ j, logSin lam L (x i - x j)
      = ∑ j ∈ univ.erase i, logSin lam L (x i - x j) := fun i => by
    refine (sum_erase _ ?_).symm
    simp [logSin]
  have heven : ∀ i j : Fin N, logSin lam L (x j - x i) = logSin lam L (x i - x j) := fun i j => by
    rw [logSin, logSin, ← neg_sub, mul_neg, sin_neg, log_neg_eq_log]
  have h : pairPotentialSum (logSin lam L) 0 x
      = ∑ i, ∑ j ∈ Ioi i, logSin lam L (x i - x j) := by
    rw [pairPotentialSum, sum_congr rfl fun i _ => hdiag i, sum_erase_eq_two_mul_sum_Ioi _ heven]
    simp
  rw [h, exp_sum, sutherlandState]
  refine prod_congr rfl fun i _ => ?_
  rw [exp_sum]
  refine prod_congr rfl fun j hj => ?_
  rw [rpow_def_of_pos (abs_pos.2 (hx i j (mem_Ioi.1 hj).ne)), log_abs, mul_comm, logSin]

private theorem hasDerivAt_logSin {s : ℝ} (hs : s ∈ ringSeparations L) :
    HasDerivAt (logSin lam L) (lam * (π / L) * cot (π / L * s)) s := by
  have h := ((((hasDerivAt_id s).const_mul (π / L)).sin).log hs).const_mul lam
  refine h.congr_deriv ?_
  rw [cot_eq_cos_div_sin]
  simp only [id_eq, mul_one]
  ring

private theorem hasDerivAt_cot_scaled {s : ℝ} (hs : s ∈ ringSeparations L) :
    HasDerivAt (fun s => lam * (π / L) * cot (π / L * s))
      (-(lam * (π / L) ^ 2 / sin (π / L * s) ^ 2)) s := by
  have hl := (hasDerivAt_id s).const_mul (π / L)
  have h := ((hl.cos).div hl.sin hs).const_mul (lam * (π / L))
  have e : (fun s => lam * (π / L) * cot (π / L * s))
      = fun s => lam * (π / L) * (cos (π / L * s) / sin (π / L * s)) := by
    funext y
    rw [cot_eq_cos_div_sin]
  rw [e]
  refine h.congr_deriv ?_
  have h1 := sin_sq_add_cos_sq (π / L * s)
  have h2 : sin (π / L * s) ≠ 0 := hs
  simp only [id_eq, mul_one]
  generalize π / L = c at h1 h2 ⊢
  field_simp
  linear_combination (-(lam * c ^ 2)) * h1

/-- The state is twice continuously differentiable where no two particles meet. -/
theorem contDiffOn_sutherlandState (lam L : ℝ) :
    ContDiffOn ℝ 2 (sutherlandState (N := N) lam L) (ringConfigurations N L) := by
  refine (contDiffOn_exp_pairPotentialSum (D := ringSeparations L) (w := logSin lam L) (v := 0)
    ?_ ?_
    contDiff_const).congr fun x hx => sutherlandState_eq hx
  · exact contDiffOn_const.mul (ContDiffOn.log (by fun_prop) fun s hs => hs)
  · rintro s rfl
    rfl

/-- **Sutherland's ground state**: `-∑∂_i²ψ₀ + Vψ₀ = E₀ψ₀` where no two particles meet. -/
theorem sutherland_schrodinger (lam L : ℝ) (hx : x ∈ ringConfigurations N L) :
    -(∑ i, partialDeriv i (partialDeriv i (sutherlandState lam L)) x)
        + sutherlandPotential lam L x * sutherlandState lam L x
      = sutherlandEnergy lam L N * sutherlandState lam L x := by
  have hev : sutherlandState (N := N) lam L
      =ᶠ[𝓝 x] fun y => exp (pairPotentialSum (logSin lam L) 0 y) := by
    filter_upwards [(isOpen_ringConfigurations N L).mem_nhds hx] with y hy
    exact sutherlandState_eq hy
  have h2 : ∀ i : Fin N, partialDeriv i (partialDeriv i (sutherlandState lam L)) x
      = partialDeriv i (partialDeriv i fun y => exp (pairPotentialSum (logSin lam L) 0 y)) x := by
    intro i
    have h1 : partialDeriv i (sutherlandState (N := N) lam L)
        =ᶠ[𝓝 x] partialDeriv i fun y => exp (pairPotentialSum (logSin lam L) 0 y) :=
      hev.fderiv.fun_comp (fun A => A (Pi.single i 1))
    exact congrArg (fun A : (Fin N → ℝ) →L[ℝ] ℝ => A (Pi.single i 1)) h1.fderiv_eq
  have hlap := laplacian_exp_pairPotentialSum (v := 0) (v' := 0) (v'' := 0) (w := logSin lam L)
    (isOpen_ringSeparations L) (fun s hs => hasDerivAt_logSin hs)
    (fun s hs => hasDerivAt_cot_scaled hs) (fun s => hasDerivAt_const s (0 : ℝ))
    (fun s => hasDerivAt_const s (0 : ℝ))
    (fun s => by rw [mul_neg, cot_eq_cos_div_sin, cot_eq_cos_div_sin, cos_neg, sin_neg, div_neg,
      mul_neg]) hx
  rw [sum_congr rfl fun i _ => h2 i, hlap, ← sutherlandState_eq hx]
  simp only [Pi.zero_apply, add_zero]
  -- the three-body terms
  have hthree : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      cot (π / L * (x i - x j)) * cot (π / L * (x i - x k))
        + cot (π / L * (x j - x k)) * cot (π / L * (x j - x i))
        + cot (π / L * (x k - x i)) * cot (π / L * (x k - x j)) = -1 := by
    intro i j k hij hik hjk
    have hneg : ∀ a b : Fin N, cot (π / L * (x a - x b)) = -cot (π / L * (x b - x a)) := by
      intro a b
      rw [← neg_sub, mul_neg, cot_eq_cos_div_sin, cot_eq_cos_div_sin, cos_neg, sin_neg, div_neg]
    have h := cot_cot_add_add (a := π / L * (x i - x j)) (b := π / L * (x j - x k))
      (c := π / L * (x k - x i)) (by ring) (hx i j hij) (hx j k hjk) (hx k i hik.symm)
    rw [hneg i k, hneg j i, hneg k j]
    linear_combination -h
  have hsq := sum_sq_sum_erase (fun i j : Fin N => cot (π / L * (x i - x j))) hthree
  have hcot : ∀ i : Fin N, ∑ j ∈ univ.erase i, cot (π / L * (x i - x j)) ^ 2
      = (∑ j ∈ univ.erase i, 1 / sin (π / L * (x i - x j)) ^ 2) - ((N : ℝ) - 1) := by
    intro i
    have hN : 1 ≤ N := Fin.pos i
    have e : ∀ j ∈ univ.erase i, cot (π / L * (x i - x j)) ^ 2
        = 1 / sin (π / L * (x i - x j)) ^ 2 - 1 := by
      intro j hj
      have h0 : sin (π / L * (x i - x j)) ≠ 0 := hx i j (ne_of_mem_erase hj).symm
      rw [cot_eq_cos_div_sin, div_pow, cos_sq', sub_div, div_self (pow_ne_zero 2 h0)]
    rw [sum_congr rfl e, sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hN, Nat.cast_one]
  have hpairs := sum_erase_eq_two_mul_sum_Ioi
    (fun i j : Fin N => 1 / sin (π / L * (x i - x j)) ^ 2) fun i j => by
      rw [← neg_sub, mul_neg, sin_neg, neg_sq]
  set S := ∑ i : Fin N, ∑ j ∈ univ.erase i, 1 / sin (π / L * (x i - x j)) ^ 2 with hS
  have hV : sutherlandPotential lam L x = lam * (lam - 1) * (π / L) ^ 2 * S := by
    rw [sutherlandPotential, hpairs]
    ring
  have htotal : ∑ k : Fin N, ((∑ j ∈ univ.erase k, lam * (π / L) * cot (π / L * (x k - x j))) ^ 2
        + ∑ j ∈ univ.erase k, -(lam * (π / L) ^ 2 / sin (π / L * (x k - x j)) ^ 2))
      = lam * (lam - 1) * (π / L) ^ 2 * S - sutherlandEnergy lam L N := by
    have e1 : ∀ k : Fin N, ∑ j ∈ univ.erase k, -(lam * (π / L) ^ 2 / sin (π / L * (x k - x j)) ^ 2)
        = -(lam * (π / L) ^ 2) * ∑ j ∈ univ.erase k, 1 / sin (π / L * (x k - x j)) ^ 2 := by
      intro k
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have e0 : ∀ k : Fin N, ∑ j ∈ univ.erase k, lam * (π / L) * cot (π / L * (x k - x j))
        = lam * (π / L) * ∑ j ∈ univ.erase k, cot (π / L * (x k - x j)) := fun k =>
      (mul_sum _ _ _).symm
    simp only [e0, e1, mul_pow (lam * (π / L))]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsq, sum_congr rfl fun i _ => hcot i,
      sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hS,
      sutherlandEnergy]
    ring
  rw [htotal, hV]
  ring

end PhysicsMath.QuantumMechanics.OneDimensionalGases
