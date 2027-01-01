module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# Giant magnetoresistance and tunnelling magnetoresistance

Electrons of the two spin directions flow through two separate channels. In a ferromagnetic layer
the resistance for a channel depends on whether the spin is along the magnetization (`R_1`) or
against it (`R_2`). Two layers in series with parallel magnetizations give the channels the
resistances `2 R_1` and `2 R_2`; with antiparallel ones both channels have `R_1 + R_2`.

For tunnelling between two ferromagnets the conductance is the sum over the two spin directions of
the products of the densities of states of the electrodes at the Fermi level (Jullière).

## Physical assumptions
- **Two channels of spin** that conduct in parallel without flips of the spin (Mott), each a series
  of ohmic resistances; the resistances are inputs that describe the layers.
- For tunnelling: the spin is conserved and the tunnelling amplitude is the same for both spin
  directions and all pairs of states, so that the conductance is proportional to `∑_σ n_σ n'_σ`.
  An approximation.

## Main results
- `IsTwoChannel.voltage_eq`: two channels in parallel conduct like `R₁ R₂/(R₁ + R₂)`
- `magnetoresistance_eq`: `(R_AP - R_P)/R_P = (R_1 - R_2)²/(4 R_1 R_2)`
- `julliere_ratio`: `(G_P - G_AP)/G_AP = 2 P P'/(1 - P P')`

## References
- M. N. Baibich and others, *Giant Magnetoresistance of (001)Fe/(001)Cr Magnetic Superlattices*,
  Phys. Rev. Lett. **61**, 2472 (1988), doi 10.1103/PhysRevLett.61.2472
- G. Binasch, P. Grünberg, F. Saurenbach, W. Zinn, *Enhanced magnetoresistance in layered magnetic
  structures with antiferromagnetic interlayer exchange*, Phys. Rev. B **39**, 4828 (1989), doi
  10.1103/PhysRevB.39.4828
- M. Julliere, *Tunneling between ferromagnetic films*, Phys. Lett. A **54**, 225 (1975), doi
  10.1016/0375-9601(75)90174-7
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Spintronics

variable {Rup Rdown a b c d V I i j R₁ R₂ : ℝ}

/-- Two channels in parallel: the channel `up` consists of the resistances `a`, `b` in series, the
channel `down` of `c`, `d`; `i` and `j` are their currents at the voltage `V`, and `I` is the total
current. -/
structure IsTwoChannel (a b c d V I i j : ℝ) : Prop where
  ohm_up : V = i * (a + b)
  ohm_down : V = j * (c + d)
  current : I = i + j

/-- The resistance of two parallel channels. -/
noncomputable def parallelResistance (R₁ R₂ : ℝ) : ℝ := R₁ * R₂ / (R₁ + R₂)

/-- **The circuit of the two channels** obeys Ohm's law with the parallel resistance. -/
theorem IsTwoChannel.voltage_eq (h : IsTwoChannel a b c d V I i j) (hab : 0 < a + b)
    (hcd : 0 < c + d) : V = parallelResistance (a + b) (c + d) * I := by
  have h1 := h.ohm_up
  have h2 := h.ohm_down
  rw [parallelResistance, h.current, div_mul_eq_mul_div, eq_div_iff (add_pos hab hcd).ne']
  linear_combination (c + d) * h1 + (a + b) * h2

/-- There are currents for every voltage. -/
theorem exists_isTwoChannel (hab : a + b ≠ 0) (hcd : c + d ≠ 0) (V : ℝ) :
    ∃ I i j, IsTwoChannel a b c d V I i j :=
  ⟨_, V / (a + b), V / (c + d), (div_mul_cancel₀ _ hab).symm, (div_mul_cancel₀ _ hcd).symm, rfl⟩

/-- The resistance with parallel magnetizations. -/
noncomputable def parallelAlignment (R₁ R₂ : ℝ) : ℝ := parallelResistance (R₁ + R₁) (R₂ + R₂)

/-- The resistance with antiparallel magnetizations. -/
noncomputable def antiparallelAlignment (R₁ R₂ : ℝ) : ℝ := parallelResistance (R₁ + R₂) (R₂ + R₁)

/-- **Giant magnetoresistance**: `(R_AP - R_P)/R_P = (R_1 - R_2)²/(4 R_1 R_2)`. -/
theorem magnetoresistance_eq (h1 : 0 < R₁) (h2 : 0 < R₂) :
    (antiparallelAlignment R₁ R₂ - parallelAlignment R₁ R₂) / parallelAlignment R₁ R₂
      = (R₁ - R₂) ^ 2 / (4 * R₁ * R₂) := by
  unfold antiparallelAlignment parallelAlignment parallelResistance
  have := h1.ne'
  have := h2.ne'
  have := (add_pos h1 h2).ne'
  rw [add_comm R₂ R₁]
  field_simp
  ring

/-- The polarization `(n₁ - n₂)/(n₁ + n₂)` of the densities of states of an electrode. -/
noncomputable def spinPolarization (n : Fin 2 → ℝ) : ℝ := (n 0 - n 1) / (n 0 + n 1)

/-- The conductance `∑_σ n_σ n'_σ` of a tunnel junction, up to the constant of the barrier. -/
def tunnelConductance (n n' : Fin 2 → ℝ) : ℝ := ∑ σ, n σ * n' σ

/-- **Jullière's ratio**: the relative difference of the conductance between parallel and
antiparallel magnetizations is `2 P P'/(1 - P P')`. The antiparallel configuration exchanges the
densities of the second electrode. -/
theorem julliere_ratio {n n' : Fin 2 → ℝ} (hn : ∀ σ, 0 < n σ) (hn' : ∀ σ, 0 < n' σ) :
    (tunnelConductance n n' - tunnelConductance n ![n' 1, n' 0])
        / tunnelConductance n ![n' 1, n' 0]
      = 2 * spinPolarization n * spinPolarization n'
        / (1 - spinPolarization n * spinPolarization n') := by
  simp only [tunnelConductance, spinPolarization, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h0 := hn 0
  have h1 := hn 1
  have h0' := hn' 0
  have h1' := hn' 1
  have h2 : 0 < n 0 * n' 1 + n 1 * n' 0 := by positivity
  have e : 1 - (n 0 - n 1) / (n 0 + n 1) * ((n' 0 - n' 1) / (n' 0 + n' 1))
      = 2 * (n 0 * n' 1 + n 1 * n' 0) / ((n 0 + n 1) * (n' 0 + n' 1)) := by
    have := (add_pos h0 h1).ne'
    have := (add_pos h0' h1').ne'
    field_simp
    ring
  rw [e]
  have := (add_pos h0 h1).ne'
  have := (add_pos h0' h1').ne'
  have := h2.ne'
  field_simp
  ring

end PhysicsMath.CondensedMatter.Spintronics
