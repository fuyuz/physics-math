module

public import PhysicsMath.CondensedMatter.Semiconductors.Carriers
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Basic

/-!
# Donors, acceptors and the neutrality of a doped semiconductor

A **donor** is an impurity with one electron more than the atom it replaces. It is either empty
(ionized, of charge `+e`) or holds one electron of either spin at the energy `E_d`; two electrons
are excluded by their repulsion. In the grand canonical state it is ionized with the probability
`1/(1 + 2e^{(μ - E_d)/T})`. An **acceptor** is ionized (of charge `-e`) if it has taken up one
electron, at the energy `E_a`, and it is neutral with a hole of either spin: it is ionized with the
probability `1/(1 + 2e^{(E_a - μ)/T})`. The charge of the crystal vanishes,

`n + N_a^- = p + N_d^+`,

which determines the chemical potential: there is exactly one solution.

## Physical assumptions
- The principle of maximum entropy (`GrandCanonical/Postulates.lean`).
- A donor binds at most one electron, with the two states of its spin, and an acceptor at most one
  hole: inputs that describe the model. So are the energies `E_d`, `E_a`, and the sharpness of
  these levels (no impurity bands). The degeneracy `4` of the acceptor levels of silicon is left
  out.

## Main results
- `grandCanonical_donor`, `grandCanonical_acceptor`: the probabilities of ionization
- `existsUnique_dopedPotential`: **neutrality has exactly one solution**

## References
- A. H. Wilson, *The theory of electronic semi-conductors*, Proc. R. Soc. Lond. A **133**, 458
  (1931)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real MeasureTheory Filter PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.GrandCanonical PhysicsMath.StatisticalMechanics.Canonical
open scoped Topology

/-- The probability `1/(1 + 2e^{(μ - E_d)/T})` that a donor is ionized. -/
noncomputable def ionizedDonorFraction (Ed μ T : ℝ) : ℝ := (1 + 2 * exp ((μ - Ed) / T))⁻¹

/-- The probability `1/(1 + 2e^{(E_a - μ)/T})` that an acceptor is ionized. -/
noncomputable def ionizedAcceptorFraction (Ea μ T : ℝ) : ℝ := (1 + 2 * exp ((Ea - μ) / T))⁻¹

/-- **A donor in equilibrium** with a reservoir of electrons: its three states are the empty one
and those with one electron of spin up or down at the energy `E_d`. It is empty, hence ionized,
with the probability `1/(1 + 2e^{(μ - E_d)/T})`. -/
theorem grandCanonical_donor (Ed μ T : ℝ) :
    grandCanonical ![0, Ed, Ed] ![0, 1, 1] T⁻¹ μ 0 = ionizedDonorFraction Ed μ T := by
  have e : -(T⁻¹ * (Ed - μ)) = (μ - Ed) / T := by ring
  simp [grandCanonical, canonical, partitionFunction, grandEnergy, Fin.sum_univ_three, e,
    ionizedDonorFraction, two_mul, add_assoc]

/-- **An acceptor in equilibrium**: its three states are the ionized one, with one more electron
at the energy `E_a`, and the two neutral ones with a hole of either spin. It is ionized with the
probability `1/(1 + 2e^{(E_a - μ)/T})`. -/
theorem grandCanonical_acceptor (Ea μ T : ℝ) :
    grandCanonical ![Ea, 0, 0] ![1, 0, 0] T⁻¹ μ 0 = ionizedAcceptorFraction Ea μ T := by
  have e : -T⁻¹ * (Ea - μ) = -((Ea - μ) / T) := by ring
  have h := (exp_pos ((Ea - μ) / T)).ne'
  simp [grandCanonical, canonical, partitionFunction, grandEnergy, Fin.sum_univ_three, e,
    ionizedAcceptorFraction, exp_neg]
  field_simp
  ring


theorem continuous_ionizedDonorFraction (Ed T : ℝ) :
    Continuous fun μ => ionizedDonorFraction Ed μ T := by
  refine Continuous.inv₀ (by fun_prop) fun μ => ?_
  positivity

theorem continuous_ionizedAcceptorFraction (Ea T : ℝ) :
    Continuous fun μ => ionizedAcceptorFraction Ea μ T := by
  refine Continuous.inv₀ (by fun_prop) fun μ => ?_
  positivity

theorem antitone_ionizedDonorFraction (Ed : ℝ) {T : ℝ} (hT : 0 < T) :
    Antitone fun μ => ionizedDonorFraction Ed μ T := fun a b h => by
  refine inv_anti₀ (by positivity) ?_
  gcongr

theorem monotone_ionizedAcceptorFraction (Ea : ℝ) {T : ℝ} (hT : 0 < T) :
    Monotone fun μ => ionizedAcceptorFraction Ea μ T := fun a b h => by
  refine inv_anti₀ (by positivity) ?_
  gcongr

private theorem tendsto_inv_one_add_two_exp {α : Type*} {l : Filter α} {f : α → ℝ} :
    (Tendsto f l atBot → Tendsto (fun x => (1 + 2 * exp (f x))⁻¹) l (𝓝 1))
      ∧ (Tendsto f l atTop → Tendsto (fun x => (1 + 2 * exp (f x))⁻¹) l (𝓝 0)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (((tendsto_exp_atBot.comp h).const_mul 2).const_add 1).inv₀ (by norm_num)
    simpa using this
  · exact (tendsto_atTop_add_const_left l 1
      ((tendsto_exp_atTop.comp h).const_mul_atTop two_pos)).inv_tendsto_atTop

theorem tendsto_ionizedDonorFraction (Ed : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun μ => ionizedDonorFraction Ed μ T) atBot (𝓝 1)
      ∧ Tendsto (fun μ => ionizedDonorFraction Ed μ T) atTop (𝓝 0) :=
  ⟨tendsto_inv_one_add_two_exp.1
      ((tendsto_atBot_add_const_right atBot (-Ed) tendsto_id).atBot_div_const hT),
    tendsto_inv_one_add_two_exp.2
      ((tendsto_atTop_add_const_right atTop (-Ed) tendsto_id).atTop_div_const hT)⟩

theorem tendsto_ionizedAcceptorFraction (Ea : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun μ => ionizedAcceptorFraction Ea μ T) atBot (𝓝 0)
      ∧ Tendsto (fun μ => ionizedAcceptorFraction Ea μ T) atTop (𝓝 1) :=
  ⟨tendsto_inv_one_add_two_exp.2
      ((tendsto_atTop_add_const_left atBot Ea tendsto_neg_atBot_atTop).atTop_div_const hT),
    tendsto_inv_one_add_two_exp.1
      ((tendsto_atBot_add_const_left atTop Ea tendsto_neg_atTop_atBot).atBot_div_const hT)⟩

/-- **Neutrality of a doped semiconductor**: `n + N_a^- = p + N_d^+` has exactly one solution
`μ`, for all densities of donors and acceptors. -/
theorem existsUnique_dopedPotential (B : TwoBands) {Nd Na : ℝ} (hNd : 0 ≤ Nd) (hNa : 0 ≤ Na)
    (Ed Ea : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃! μ, electronDensity B μ T + Na * ionizedAcceptorFraction Ea μ T
      = holeDensity B μ T + Nd * ionizedDonorFraction Ed μ T := by
  set F := fun μ => Na * ionizedAcceptorFraction Ea μ T - Nd * ionizedDonorFraction Ed μ T
  have cont : Continuous F :=
    (continuous_const.mul (continuous_ionizedAcceptorFraction Ea T)).sub
      (continuous_const.mul (continuous_ionizedDonorFraction Ed T))
  have mono : Monotone F := fun a b h =>
    sub_le_sub (mul_le_mul_of_nonneg_left (monotone_ionizedAcceptorFraction Ea hT h) hNa)
      (mul_le_mul_of_nonneg_left (antitone_ionizedDonorFraction Ed hT h) hNd)
  have low := ((tendsto_ionizedAcceptorFraction Ea hT).1.const_mul Na).sub
    ((tendsto_ionizedDonorFraction Ed hT).1.const_mul Nd)
  have high := ((tendsto_ionizedAcceptorFraction Ea hT).2.const_mul Na).sub
    ((tendsto_ionizedDonorFraction Ed hT).2.const_mul Nd)
  refine (existsUnique_congr fun μ => ?_).1 (existsUnique_neutrality B cont mono low
    (by linarith) high (by linarith) hT)
  constructor <;> intro h <;> linear_combination h

end PhysicsMath.CondensedMatter.Semiconductors
