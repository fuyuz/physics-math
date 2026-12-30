module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PhysicsMath.QuantumMechanics.ManyElectrons.GroundState

/-!
# The theorem of Hohenberg and Kohn

The density of a ground state determines the additional potential `v`, up to a constant, and the
derivative of the ground state energy with respect to `v` is the density.

The first part needs no assumption: if ground states for `v` and `v'` have the same density, each
of them is a ground state for both potentials and `E(v') - E(v) = ∑ (v' - v) ρ`. That `v - v'` is
constant needs that the wave function connects all basis states (`IsLinked`). Without such a
condition it is false: if there are as many electrons as basis states, every state has the density
one and is a ground state for every potential (`IsGroundState.of_card_eq`). It also fails for a
state with a definite spin along an axis if the basis states have both spins: moving an electron to
a state of the other spin changes the total spin. Then the density of both spins determines the
potential at best up to one constant for each spin.

## Physical assumptions
Those of `Basic.lean`.

## Main definitions
- `IsLinked ψ`: an electron can be moved from every basis state to every other one

## Main results
- `hohenberg_kohn`: equal densities give common ground states
- `hohenberg_kohn_potential`: **`v' - v` is constant**
- `density_eq_one_of_card_eq`, `IsGroundState.of_card_eq`: the full shell
- `hasDerivAt_groundEnergy`: **`dE/dv = ρ`** for a ground state that is unique up to a phase

## References
- P. Hohenberg, W. Kohn, *Inhomogeneous Electron Gas*, Phys. Rev. 136, B864 (1964)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyElectrons

open Finset Matrix Filter
open scoped ComplexConjugate Topology

variable {N : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
  {h : Matrix X X ℂ} {W : X → X → ℝ} {v v' : X → ℝ} {ψ ψ' : (Fin N → X) → ℂ}

/-- **Hohenberg and Kohn**: if ground states for the potentials `v` and `v'` have the same
density, each of them is a ground state for both potentials, and the energies differ by
`∑ (v' - v) ρ`. -/
theorem hohenberg_kohn (hψ : IsGroundState (addPotential h v) W ψ)
    (hψ' : IsGroundState (addPotential h v') W ψ') (hρ : density ψ = density ψ') :
    IsGroundState (addPotential h v') W ψ ∧ IsGroundState (addPotential h v) W ψ'
      ∧ groundEnergy (addPotential h v') W N - groundEnergy (addPotential h v) W N
        = ∑ x, (v' x - v x) * density ψ x := by
  have h1 := hψ.groundEnergy_addPotential_le v'
  have h2 := hψ'.groundEnergy_addPotential_le v
  have e1 := hψ.energy_eq
  have e2 := hψ'.energy_eq
  have neg : ∑ x, (v x - v' x) * density ψ x = -∑ x, (v' x - v x) * density ψ x := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [← hρ, neg] at h2
  have hE : groundEnergy (addPotential h v') W N - groundEnergy (addPotential h v) W N
      = ∑ x, (v' x - v x) * density ψ x := by linarith
  have swap : ∀ φ : (Fin N → X) → ℂ, energy (addPotential h v') W φ
      = energy (addPotential h v) W φ + ∑ x, (v' x - v x) * density φ x := fun φ => by
    simp only [energy_addPotential, sub_mul, sum_sub_distrib]
    ring
  refine ⟨⟨hψ.toIsState, ?_⟩, ⟨hψ'.toIsState, ?_⟩, hE⟩
  · rw [swap, e1]
    linarith
  · have := swap ψ'
    rw [← hρ] at this
    linarith

/-- The wave function **links all basis states**: for any two of them, `x` and `y`, there is a
configuration with an electron in `x` where `ψ` does not vanish, neither before nor after moving
this electron to `y`. -/
def IsLinked (ψ : (Fin N → X) → ℂ) : Prop :=
  ∀ x y, x ≠ y → ∃ (c : Fin N → X) (j : Fin N),
    c j = x ∧ ψ c ≠ 0 ∧ ψ (Function.update c j y) ≠ 0

/-- **The density determines the potential up to a constant**: if ground states for `v` and `v'`
have the same density and one of them links all basis states, then `v' - v` is constant. -/
theorem hohenberg_kohn_potential (hh : h.IsHermitian) (hψ : IsGroundState (addPotential h v) W ψ)
    (hψ' : IsGroundState (addPotential h v') W ψ') (hρ : density ψ = density ψ')
    (hl : IsLinked ψ) : ∃ a : ℝ, ∀ x, v' x = v x + a := by
  have S := (hohenberg_kohn hψ hψ' hρ).1
  have e := hψ.hamiltonian_eq (isHermitian_addPotential hh v)
  have e' := S.hamiltonian_eq (isHermitian_addPotential hh v')
  set D := groundEnergy (addPotential h v') W N - groundEnergy (addPotential h v) W N with hD
  have key : ∀ c : Fin N → X, ψ c ≠ 0 → ∑ j, (v' (c j) - v (c j)) = D := by
    intro c hc
    have a := congrFun e c
    have b := congrFun e' c
    rw [hamiltonian_addPotential, Pi.smul_apply, smul_eq_mul] at a b
    have : ((∑ j, (v' (c j) - v (c j)) : ℝ) : ℂ) * ψ c = (D : ℂ) * ψ c := by
      rw [sum_sub_distrib, hD]
      push_cast at a b ⊢
      linear_combination b - a
    exact_mod_cast mul_right_cancel₀ hc this
  have const : ∀ x y, v' x - v x = v' y - v y := by
    intro x y
    rcases eq_or_ne x y with rfl | hxy
    · rfl
    obtain ⟨c, j, hj, hc, hc'⟩ := hl x y hxy
    have a := key c hc
    have b := key _ hc'
    have upd : ∑ k, (v' (Function.update c j y k) - v (Function.update c j y k))
        = (v' y - v y) + ∑ k ∈ univ.erase j, (v' (c k) - v (c k)) := by
      rw [← add_sum_erase _ _ (mem_univ j), Function.update_self]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hk)]
    rw [← add_sum_erase _ _ (mem_univ j), hj] at a
    rw [upd] at b
    linarith
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · exact ⟨0, fun x => hX.elim x⟩
  · exact ⟨v' x0 - v x0, fun x => by linarith [const x x0]⟩

/-! ### The full shell -/

/-- With as many electrons as basis states, every state has the density one. -/
theorem density_eq_one_of_card_eq (hN : N = Fintype.card X) (hψ : IsState ψ) (x : X) :
    density ψ x = 1 := by
  have h1 : ∑ x, (1 - density ψ x) = 0 := by
    rw [sum_sub_distrib, hψ.sum_density, sum_const, card_univ, nsmul_eq_mul, mul_one, hN,
      sub_self]
  have := (sum_eq_zero_iff_of_nonneg fun x _ => sub_nonneg.2 (hψ.density_le_one x)).1 h1 x
    (mem_univ _)
  linarith

/-- **The full shell**: with as many electrons as basis states, a ground state for one potential
is a ground state for every potential. So the density does not determine the potential. -/
theorem IsGroundState.of_card_eq (hN : N = Fintype.card X)
    (hψ : IsGroundState (addPotential h v) W ψ) (v' : X → ℝ) :
    IsGroundState (addPotential h v') W ψ := by
  obtain ⟨ψ', hψ'⟩ := exists_isGroundState (N := N) hN.le (addPotential h v') W
  refine (hohenberg_kohn hψ hψ' (funext fun x => ?_)).1
  rw [density_eq_one_of_card_eq hN hψ.toIsState, density_eq_one_of_card_eq hN hψ'.toIsState]

/-! ### The derivative of the ground state energy -/

/-- **The density is the derivative of the ground state energy**: if the ground state for `v` is
unique up to a phase, then `d/dt E(v + t w) = ∑ w ρ` at `t = 0`. -/
theorem hasDerivAt_groundEnergy (hψ : IsGroundState (addPotential h v) W ψ)
    (unique : ∀ φ : (Fin N → X) → ℂ, IsGroundState (addPotential h v) W φ →
      ∃ a : ℂ, ‖a‖ = 1 ∧ φ = a • ψ) (w : X → ℝ) :
    HasDerivAt (fun t : ℝ => groundEnergy (addPotential h (v + t • w)) W N)
      (∑ x, w x * density ψ x) 0 := by
  have hN := hψ.toIsState.le_card
  choose χ hχ using fun t : ℝ => exists_isGroundState hN (addPotential h (v + t • w)) W
  set E := fun t : ℝ => groundEnergy (addPotential h (v + t • w)) W N with hE
  set d := ∑ x, w x * density ψ x with hd
  set D := fun t => ∑ x, w x * density (χ t) x with hD
  have E0 : E 0 = groundEnergy (addPotential h v) W N := by simp [hE]
  have shift : ∀ (t : ℝ) (φ : (Fin N → X) → ℂ), energy (addPotential h (v + t • w)) W φ
      = energy (addPotential h v) W φ + t * ∑ x, w x * density φ x := fun t φ => by
    rw [← addPotential_addPotential, energy_addPotential]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
  have upper : ∀ t, E t ≤ E 0 + t * d := fun t => by
    refine (groundEnergy_le hψ.toIsState).trans_eq ?_
    rw [shift, hψ.energy_eq, E0]
  have lower : ∀ t, E t = energy (addPotential h v) W (χ t) + t * D t := fun t => by
    rw [hE]
    dsimp only
    rw [← (hχ t).energy_eq, shift]
  have low : ∀ t, E 0 ≤ energy (addPotential h v) W (χ t) := fun t =>
    E0.trans_le (groundEnergy_le (hχ t).toIsState)
  -- every limit of the ground states `χ t` is a ground state for `v`
  have lim : Tendsto D (𝓝 0) (𝓝 d) := by
    refine (tendsto_iff_ultrafilter _ _ _).2 fun l hl => ?_
    obtain ⟨φ, hφ, hlim⟩ := isCompact_isState.ultrafilter_le_nhds (l.map χ)
      (tendsto_principal.2 (Eventually.of_forall fun t => (hχ t).toIsState))
    have cD : Continuous fun φ : (Fin N → X) → ℂ => ∑ x, w x * density φ x := by
      unfold density
      fun_prop
    have tD : Tendsto D l (𝓝 (∑ x, w x * density φ x)) := (cD.tendsto φ).comp hlim
    have tE : Tendsto (fun t => energy (addPotential h v) W (χ t)) l
        (𝓝 (energy (addPotential h v) W φ)) := ((continuous_energy _ W).tendsto φ).comp hlim
    have t0 : Tendsto (fun t : ℝ => t) l (𝓝 0) := hl
    have le : energy (addPotential h v) W φ ≤ E 0 := by
      have r : Tendsto (fun t => E 0 + t * d - t * D t) l
          (𝓝 (E 0 + 0 * d - 0 * ∑ x, w x * density φ x)) :=
        ((t0.mul_const d).const_add (E 0)).sub (t0.mul tD)
      rw [zero_mul, zero_mul, add_zero, sub_zero] at r
      refine le_of_tendsto_of_tendsto' tE r fun t => ?_
      linarith [upper t, lower t]
    obtain ⟨a, ha, e⟩ := unique φ ⟨hφ, le_antisymm (le.trans_eq E0)
      (groundEnergy_le hφ)⟩
    have : ∑ x, w x * density φ x = d := by
      simp only [hd, e, density_smul, ha, one_pow, one_mul]
    rwa [this] at tD
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 lim ε hε] with t ht
  rw [sub_zero, smul_eq_mul]
  change ‖E t - E 0 - t * d‖ ≤ ε * ‖t‖
  have h1 := upper t
  have h2 : E 0 + t * D t ≤ E t := by linarith [lower t, low t]
  have h3 : |t * (D t - d)| ≤ ε * |t| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (by rw [← Real.dist_eq]; exact ht.le) (abs_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  have h4 := neg_le_abs (t * (D t - d))
  rw [mul_sub] at h4 h3
  linarith

end PhysicsMath.QuantumMechanics.ManyElectrons
