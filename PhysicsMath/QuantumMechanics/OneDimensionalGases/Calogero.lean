module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PhysicsMath.Mathematics.PairProductDerivatives

/-!
# Calogero's gas: inverse square interaction in a harmonic trap

`N` particles on a line with `H = -∑∂_i² + 2λ(λ-1) ∑_{i<j} (x_i - x_j)⁻² + ω² ∑x_i²` (`ħ = 1`,
`2m = 1`). Where no two particles meet, `ψ₀ = ∏_{i<j} |x_i - x_j|^λ e^{-ω∑x²/2}` solves
`Hψ₀ = E₀ψ₀` with `E₀ = ωN(1 + λ(N - 1))`. The terms of three particles cancel.

## Physical assumptions
- Schrödinger's equation for `N` particles on a line.
- The **pair potential and the trap** are inputs. No statistics is imposed.

## Main results
- `calogero_schrodinger`: `Hψ₀ = E₀ψ₀`
- `calogeroState_pos`, `contDiffOn_calogeroState`

## Not covered
The points where particles meet, excited states, and the normalizability of `ψ₀` (which needs
`ω > 0` and `λ > -1/2`). The classical system is in
`ClassicalMechanics/Integrable/CalogeroMoser.lean`.

## References
- F. Calogero, *Solution of the One-Dimensional N-Body Problems with Quadratic and/or Inversely
  Quadratic Pair Potentials*, J. Math. Phys. **12**, 419 (1971)
-/

@[expose] public section

open Real Finset PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.QuantumMechanics.OneDimensionalGases

variable {N : ℕ} {lam ω : ℝ} {x : Fin N → ℝ}

/-- The potential `2λ(λ-1) ∑_{i<j} (x_i - x_j)⁻² + ω² ∑x_i²`. -/
noncomputable def calogeroPotential (lam ω : ℝ) (x : Fin N → ℝ) : ℝ :=
  2 * lam * (lam - 1) * (∑ i, ∑ j ∈ Ioi i, 1 / (x i - x j) ^ 2) + ω ^ 2 * ∑ i, x i ^ 2

/-- The state `∏_{i<j} |x_i - x_j|^λ e^{-ω∑x²/2}`. -/
noncomputable def calogeroState (lam ω : ℝ) (x : Fin N → ℝ) : ℝ :=
  (∏ i, ∏ j ∈ Ioi i, |x i - x j| ^ lam) * exp (-(ω * ∑ i, x i ^ 2) / 2)

/-- The energy `ωN(1 + λ(N - 1))`. -/
noncomputable def calogeroEnergy (lam ω : ℝ) (N : ℕ) : ℝ := ω * N * (1 + lam * ((N : ℝ) - 1))

/-- The configurations in which no two particles of the line are at the same place. -/
abbrev lineConfigurations (N : ℕ) : Set (Fin N → ℝ) := pairDomain N {s | s ≠ 0}

theorem isOpen_lineConfigurations (N : ℕ) : IsOpen (lineConfigurations N) :=
  isOpen_pairDomain isOpen_ne

theorem calogeroState_pos (hx : x ∈ lineConfigurations N) : 0 < calogeroState lam ω x :=
  mul_pos (prod_pos fun i _ => prod_pos fun j hj =>
    rpow_pos_of_pos (abs_pos.2 (hx i j (mem_Ioi.1 hj).ne)) lam) (exp_pos _)

private theorem calogeroState_eq (hx : x ∈ lineConfigurations N) :
    calogeroState lam ω x
      = exp (pairPotentialSum (fun s => lam * log s) (fun s => -(ω * s ^ 2) / 2) x) := by
  have hdiag : ∀ i : Fin N, ∑ j, lam * log (x i - x j)
      = ∑ j ∈ univ.erase i, lam * log (x i - x j) := fun i => by
    refine (sum_erase _ ?_).symm
    simp
  have heven : ∀ i j : Fin N, lam * log (x j - x i) = lam * log (x i - x j) := fun i j => by
    rw [← neg_sub, log_neg_eq_log]
  have hone : ∑ i, -(ω * x i ^ 2) / 2 = -(ω * ∑ i, x i ^ 2) / 2 := by
    simp only [div_eq_mul_inv, mul_sum, ← sum_neg_distrib, sum_mul]
  have h : pairPotentialSum (fun s => lam * log s) (fun s => -(ω * s ^ 2) / 2) x
      = (∑ i, ∑ j ∈ Ioi i, lam * log (x i - x j)) + -(ω * ∑ i, x i ^ 2) / 2 := by
    rw [pairPotentialSum, sum_congr rfl fun i _ => hdiag i, sum_erase_eq_two_mul_sum_Ioi _ heven,
      hone]
    ring
  rw [h, exp_add, exp_sum, calogeroState]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [exp_sum]
  refine prod_congr rfl fun j hj => ?_
  rw [rpow_def_of_pos (abs_pos.2 (hx i j (mem_Ioi.1 hj).ne)), log_abs, mul_comm]

/-- The state is twice continuously differentiable where no two particles meet. -/
theorem contDiffOn_calogeroState (lam ω : ℝ) :
    ContDiffOn ℝ 2 (calogeroState (N := N) lam ω) (lineConfigurations N) := by
  refine (contDiffOn_exp_pairPotentialSum (D := {s : ℝ | s ≠ 0}) (w := fun s => lam * log s)
    (v := fun s => -(ω * s ^ 2) / 2) ?_ ?_ (by fun_prop)).congr fun x hx => calogeroState_eq hx
  · exact contDiffOn_const.mul (ContDiffOn.log contDiffOn_id fun s hs => hs)
  · rintro s rfl
    rfl

private theorem sum_erase_comm (g : Fin N → Fin N → ℝ) :
    ∑ k, ∑ j ∈ univ.erase k, g k j = ∑ k, ∑ j ∈ univ.erase k, g j k :=
  sum_comm' (t' := univ) (s' := fun j => univ.erase j) (by simp [ne_comm])

private theorem sum_div_sub (hx : x ∈ lineConfigurations N) :
    ∑ k, ∑ j ∈ univ.erase k, x k / (x k - x j) = N * ((N : ℝ) - 1) / 2 := by
  have h : ∀ k : Fin N, ∑ j ∈ univ.erase k, (x k / (x k - x j) + x j / (x j - x k))
      = (N : ℝ) - 1 := by
    intro k
    have hN : 1 ≤ N := Fin.pos k
    have e : ∀ j ∈ univ.erase k, x k / (x k - x j) + x j / (x j - x k) = 1 := by
      intro j hj
      have h0 : x k - x j ≠ 0 := hx k j (ne_of_mem_erase hj).symm
      rw [← neg_sub (x k), div_neg, ← sub_eq_add_neg, ← sub_div, div_self h0]
    rw [sum_congr rfl e, sum_const, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_sub hN, Nat.cast_one]
  have hsum := sum_congr (s₁ := univ) rfl fun k _ => h k
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [sum_erase_comm (fun k j => x j / (x j - x k))] at hsum
  linear_combination (1 / 2 : ℝ) * hsum

/-- **Calogero's ground state**: `-∑∂_i²ψ₀ + Vψ₀ = E₀ψ₀` where no two particles meet. -/
theorem calogero_schrodinger (lam ω : ℝ) (hx : x ∈ lineConfigurations N) :
    -(∑ i, partialDeriv i (partialDeriv i (calogeroState lam ω)) x)
        + calogeroPotential lam ω x * calogeroState lam ω x
      = calogeroEnergy lam ω N * calogeroState lam ω x := by
  set w : ℝ → ℝ := fun s => lam * log s with hw
  set v : ℝ → ℝ := fun s => -(ω * s ^ 2) / 2 with hv
  have hev : calogeroState (N := N) lam ω =ᶠ[𝓝 x] fun y => exp (pairPotentialSum w v y) := by
    filter_upwards [(isOpen_lineConfigurations N).mem_nhds hx] with y hy
    exact calogeroState_eq hy
  have h2 : ∀ i : Fin N, partialDeriv i (partialDeriv i (calogeroState lam ω)) x
      = partialDeriv i (partialDeriv i fun y => exp (pairPotentialSum w v y)) x := by
    intro i
    have h1 : partialDeriv i (calogeroState (N := N) lam ω)
        =ᶠ[𝓝 x] partialDeriv i fun y => exp (pairPotentialSum w v y) :=
      hev.fderiv.fun_comp (fun A => A (Pi.single i 1))
    exact congrArg (fun A : (Fin N → ℝ) →L[ℝ] ℝ => A (Pi.single i 1)) h1.fderiv_eq
  have hlap := laplacian_exp_pairPotentialSum (D := {s : ℝ | s ≠ 0}) (w := w) 
    (w' := fun s => lam / s)
    (w'' := fun s => -(lam / s ^ 2)) (v := v) (v' := fun s => -(ω * s)) (v'' := fun _ => -ω)
    isOpen_ne
    (fun s hs => by
      simpa only [div_eq_mul_inv] using (hasDerivAt_log hs).const_mul lam)
    (fun s hs => by
      refine (((hasDerivAt_inv hs).const_mul lam).congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => div_eq_mul_inv lam y)
      rw [mul_neg, div_eq_mul_inv])
    (fun s => by
      refine ((((hasDerivAt_pow 2 s).const_mul ω).neg).div_const 2).congr_deriv ?_
      push_cast
      ring)
    (fun s => by simpa using ((hasDerivAt_id s).const_mul ω).fun_neg)
    (fun s => by rw [div_neg]) hx
  rw [sum_congr rfl fun i _ => h2 i, hlap, ← calogeroState_eq hx]
  have hthree : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      1 / (x i - x j) * (1 / (x i - x k)) + 1 / (x j - x k) * (1 / (x j - x i))
        + 1 / (x k - x i) * (1 / (x k - x j)) = 0 := by
    intro i j k hij hik hjk
    have h1 : x i - x j ≠ 0 := hx i j hij
    have h2 : x i - x k ≠ 0 := hx i k hik
    have h3 : x j - x k ≠ 0 := hx j k hjk
    rw [← neg_sub (x i) (x j), ← neg_sub (x i) (x k), ← neg_sub (x j) (x k)]
    field_simp
    ring
  have hsq := sum_sq_sum_erase (fun i j : Fin N => 1 / (x i - x j)) hthree
  have hpairs := sum_erase_eq_two_mul_sum_Ioi (fun i j : Fin N => 1 / (x i - x j) ^ 2)
    fun i j => by rw [← neg_sub, neg_sq]
  set S := ∑ i : Fin N, ∑ j ∈ univ.erase i, 1 / (x i - x j) ^ 2 with hS
  set T := ∑ i : Fin N, x i ^ 2 with hT
  have hV : calogeroPotential lam ω x = lam * (lam - 1) * S + ω ^ 2 * T := by
    rw [calogeroPotential, hpairs]
    ring
  have htotal : ∑ k : Fin N, ((∑ j ∈ univ.erase k, lam / (x k - x j) + -(ω * x k)) ^ 2
        + (∑ j ∈ univ.erase k, -(lam / (x k - x j) ^ 2) + -ω))
      = lam * (lam - 1) * S + ω ^ 2 * T - calogeroEnergy lam ω N := by
    have e1 : ∀ k : Fin N, ∑ j ∈ univ.erase k, lam / (x k - x j)
        = lam * ∑ j ∈ univ.erase k, 1 / (x k - x j) := fun k => by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => (mul_one_div _ _).symm
    have e2 : ∀ k : Fin N, ∑ j ∈ univ.erase k, -(lam / (x k - x j) ^ 2)
        = -lam * ∑ j ∈ univ.erase k, 1 / (x k - x j) ^ 2 := fun k => by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have e3 : ∀ k : Fin N, (lam * ∑ j ∈ univ.erase k, 1 / (x k - x j) + -(ω * x k)) ^ 2
        = lam ^ 2 * (∑ j ∈ univ.erase k, 1 / (x k - x j)) ^ 2
          - 2 * ω * lam * (∑ j ∈ univ.erase k, x k / (x k - x j)) + ω ^ 2 * x k ^ 2 := by
      intro k
      have h : ∑ j ∈ univ.erase k, x k / (x k - x j)
          = x k * ∑ j ∈ univ.erase k, 1 / (x k - x j) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => (mul_one_div _ _).symm
      rw [h]
      ring
    have e4 : ∀ i j : Fin N, (1 / (x i - x j)) ^ 2 = 1 / (x i - x j) ^ 2 := fun i j => by
      rw [div_pow, one_pow]
    simp only [e4] at hsq
    simp only [e1, e2, e3, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [hsq, sum_div_sub hx, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hS, ← hT,
      calogeroEnergy]
    ring
  rw [htotal, hV]
  ring

end PhysicsMath.QuantumMechanics.OneDimensionalGases
