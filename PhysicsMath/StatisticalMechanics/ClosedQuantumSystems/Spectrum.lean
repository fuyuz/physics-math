module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import PhysicsMath.Mathematics.TimeAverage
public import PhysicsMath.QuantumMechanics.Entropy.Gibbs
public import PhysicsMath.StatisticalMechanics.LinearResponse.Basic
public import PhysicsMath.StatisticalMechanics.LinearResponse.Evolution

/-!
# Energy levels and the time evolution of an isolated finite system

The Hamiltonian of a finite-dimensional system is `H = ∑_E E P_E` with the projections `P_E` on
its eigenspaces. The solution of the von Neumann equation is
`ρ t = ∑_{E,F} e^{-i(E-F)t/ħ} P_E ρ P_F`, a finite sum of oscillations. This file contains these
facts, which the other files of this directory use.

## Physical assumptions
The von Neumann equation with a time-independent Hamiltonian, `IsVonNeumannEvolution` (for a
constant Hamiltonian it holds for every mixture of solutions of the Schrödinger equation,
`MixedStates.vonNeumann_mix`). No new postulate.

## Main definitions
- `energy Ham n`: the eigenvalues of `H`, with the eigenvectors `Entropy.energyBasis Ham`
- `energies Ham`: the set of the energies
- `eigenProj Ham E`: the projection `P_E`
- `closedState ħ Ham ρ t`: the density operator at the time `t`

## Main results
- `eigenProj_eq_of_basis`: `P_E` computed in any orthonormal basis of eigenvectors
- `commute_eigenProj`: a conserved quantity commutes with every `P_E`
- `evolve_eq_sum`: `ρ t = ∑_{E,F} e^{-i(E-F)t/ħ} P_E ρ P_F`
- `tr_evolve_mul_eq_freeEvolution`: `Tr (ρ t B) = Tr (ρ B t)` with the Heisenberg picture

## Restriction
The Hilbert space is finite-dimensional.

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §2.1
-/

@[expose] public section

open NormedSpace InnerProductSpace
open scoped InnerProductSpace

namespace PhysicsMath.StatisticalMechanics.ClosedQuantumSystems

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.StatisticalMechanics.LinearResponse PhysicsMath.Mathematics
open PhysicsMath.QuantumMechanics.Entropy (energyBasis apply_energyBasis)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable (ħ : ℝ) (Ham : Observable H)

/-! ### Energy levels -/

/-- The eigenvalues of the Hamiltonian, with multiplicity. -/
noncomputable def energy (n : Fin (Module.finrank ℂ H)) : ℝ :=
  Ham.2.isSymmetric.eigenvalues rfl n

/-- The set of the energies, each one once. -/
noncomputable def energies : Finset ℝ := Finset.univ.image (energy Ham)

/-- The projection `P_E` onto the eigenvectors of energy `E`. -/
noncomputable def eigenProj (E : ℝ) : H →L[ℂ] H :=
  ∑ n with energy Ham n = E, rankOne ℂ (energyBasis Ham n) (energyBasis Ham n)

theorem ham_apply_energyBasis (n : Fin (Module.finrank ℂ H)) :
    (Ham : H →L[ℂ] H) (energyBasis Ham n) = (energy Ham n : ℂ) • energyBasis Ham n :=
  apply_energyBasis Ham n

theorem eigenProj_apply (E : ℝ) (v : H) :
    eigenProj Ham E v
      = ∑ n with energy Ham n = E, ⟪energyBasis Ham n, v⟫_ℂ • energyBasis Ham n := by
  simp only [eigenProj, _root_.sum_apply, rankOne_apply]

/-- `P_F` keeps the eigenvectors of energy `F` and annihilates all other ones. -/
theorem eigenProj_apply_of_eigenvector {E : ℝ} {v : H}
    (hv : (Ham : H →L[ℂ] H) v = (E : ℂ) • v) (F : ℝ) :
    eigenProj Ham F v = if F = E then v else 0 := by
  have h0 : ∀ n, energy Ham n ≠ E → ⟪energyBasis Ham n, v⟫_ℂ = 0 := fun n hn => by
    have h1 : ⟪energyBasis Ham n, (Ham : H →L[ℂ] H) v⟫_ℂ
        = ⟪(Ham : H →L[ℂ] H) (energyBasis Ham n), v⟫_ℂ := (Ham.2.isSymmetric _ _).symm
    rw [hv, ham_apply_energyBasis, inner_smul_right, inner_smul_left, Complex.conj_ofReal] at h1
    have h2 : ((E : ℂ) - energy Ham n) * ⟪energyBasis Ham n, v⟫_ℂ = 0 := by
      rw [sub_mul, h1, sub_self]
    refine (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr fun h => hn ?_)
    exact (Complex.ofReal_injective h).symm
  rw [eigenProj_apply]
  split_ifs with hF
  · rw [hF, Finset.sum_filter_of_ne, (energyBasis Ham).sum_repr']
    intro n _ hne
    by_contra h
    exact hne (by rw [h0 n h, zero_smul])
  · refine Finset.sum_eq_zero fun n hn => ?_
    rw [h0 n ((Finset.mem_filter.mp hn).2 ▸ hF), zero_smul]

theorem eigenProj_apply_energyBasis (E : ℝ) (n : Fin (Module.finrank ℂ H)) :
    eigenProj Ham E (energyBasis Ham n)
      = if E = energy Ham n then energyBasis Ham n else 0 :=
  eigenProj_apply_of_eigenvector Ham (ham_apply_energyBasis Ham n) E

/-- `H (P_E v) = E (P_E v)`. -/
theorem ham_apply_eigenProj (E : ℝ) (v : H) :
    (Ham : H →L[ℂ] H) (eigenProj Ham E v) = (E : ℂ) • eigenProj Ham E v := by
  rw [eigenProj_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [map_smul, ham_apply_energyBasis, (Finset.mem_filter.mp hn).2, smul_comm]

theorem isSelfAdjoint_eigenProj (E : ℝ) : IsSelfAdjoint (eigenProj Ham E) :=
  isSelfAdjoint_sum _ fun n _ => (isPositive_rankOne_self (energyBasis Ham n)).isSelfAdjoint

theorem adjoint_eigenProj (E : ℝ) : (eigenProj Ham E).adjoint = eigenProj Ham E := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact (isSelfAdjoint_eigenProj Ham E).star_eq

theorem inner_eigenProj_left (E : ℝ) (v w : H) :
    ⟪eigenProj Ham E v, w⟫_ℂ = ⟪v, eigenProj Ham E w⟫_ℂ :=
  (isSelfAdjoint_eigenProj Ham E).isSymmetric v w

/-- `P_E P_F = δ_EF P_E`. -/
theorem eigenProj_mul_eigenProj (E F : ℝ) :
    eigenProj Ham E * eigenProj Ham F = if E = F then eigenProj Ham E else 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [mul_apply_eq_comp, eigenProj_apply_of_eigenvector Ham (ham_apply_eigenProj Ham F v) E]
  split_ifs with h
  · rw [h]
  · rfl

theorem eigenProj_mul_self (E : ℝ) : eigenProj Ham E * eigenProj Ham E = eigenProj Ham E := by
  rw [eigenProj_mul_eigenProj, ite_eq_left rfl]

theorem energy_mem_energies (n : Fin (Module.finrank ℂ H)) : energy Ham n ∈ energies Ham :=
  Finset.mem_image_of_mem _ (Finset.mem_univ n)

/-- **Completeness**: `∑_E P_E = 1`. -/
theorem sum_eigenProj : ∑ E ∈ energies Ham, eigenProj Ham E = 1 := by
  rw [ContinuousLinearMap.one_def, ← (energyBasis Ham).sum_rankOne_eq_id]
  exact Finset.sum_fiberwise_of_maps_to (fun n _ => energy_mem_energies Ham n) _

/-- `H P_E = E P_E`. -/
theorem ham_mul_eigenProj (E : ℝ) :
    (Ham : H →L[ℂ] H) * eigenProj Ham E = (E : ℂ) • eigenProj Ham E :=
  ContinuousLinearMap.ext fun v => ham_apply_eigenProj Ham E v

/-- `P_E H = E P_E`. -/
theorem eigenProj_mul_ham (E : ℝ) :
    eigenProj Ham E * (Ham : H →L[ℂ] H) = (E : ℂ) • eigenProj Ham E := by
  have h := congrArg star (ham_mul_eigenProj Ham E)
  rwa [star_mul, star_smul, selfAdjoint.star_val_eq, (isSelfAdjoint_eigenProj Ham E).star_eq,
    Complex.star_def, Complex.conj_ofReal] at h

/-- For energies without degeneracy `P_E = |n⟩⟨n|`. -/
theorem eigenProj_energy_of_injective (hinj : Function.Injective (energy Ham))
    (n : Fin (Module.finrank ℂ H)) :
    eigenProj Ham (energy Ham n) = rankOne ℂ (energyBasis Ham n) (energyBasis Ham n) := by
  have h : Finset.univ.filter (fun m => energy Ham m = energy Ham n) = {n} := by
    ext m
    simp [hinj.eq_iff]
  rw [eigenProj, h, Finset.sum_singleton]

/-- **A conserved quantity commutes with every `P_E`.** -/
theorem commute_eigenProj {Q : H →L[ℂ] H} (hQ : Commute Q (Ham : H →L[ℂ] H)) (E : ℝ) :
    Commute Q (eigenProj Ham E) := by
  have h : ∀ F G : ℝ, eigenProj Ham G * (Q * eigenProj Ham F)
      = if G = F then Q * eigenProj Ham F else 0 := fun F G => by
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : (Ham : H →L[ℂ] H) (Q (eigenProj Ham F v)) = (F : ℂ) • Q (eigenProj Ham F v) := by
      rw [← mul_apply_eq_comp, ← hQ.eq, mul_apply_eq_comp, ham_apply_eigenProj, map_smul]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, eigenProj_apply_of_eigenvector Ham hv G]
    split_ifs <;> rfl
  have h1 : eigenProj Ham E * Q = eigenProj Ham E * Q * eigenProj Ham E := by
    conv_lhs => rw [← mul_one (eigenProj Ham E * Q), ← sum_eigenProj Ham, Finset.mul_sum]
    simp only [mul_assoc, h]
    rw [Finset.sum_ite_eq]
    split_ifs with hE
    · rfl
    · have h0 : eigenProj Ham E = 0 := by
        rw [eigenProj, Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
        exact fun n _ hn => hE (hn ▸ energy_mem_energies Ham n)
      simp [h0]
  have h2 : eigenProj Ham E * (Q * eigenProj Ham E) = Q * eigenProj Ham E := by
    rw [h E E, ite_eq_left rfl]
  rw [commute_iff_eq, h1, mul_assoc, h2]

/-- The energies are the values of `e` if `c` is an orthonormal basis with `H c_m = e_m c_m`, and
`P_E = ∑_{e_m = E} |c_m⟩⟨c_m|`. -/
theorem eigenProj_eq_of_basis {ι : Type*} [Fintype ι] (c : OrthonormalBasis ι ℂ H) {e : ι → ℝ}
    (hc : ∀ m, (Ham : H →L[ℂ] H) (c m) = (e m : ℂ) • c m) (E : ℝ) :
    eigenProj Ham E = ∑ m with e m = E, rankOne ℂ (c m) (c m) := by
  classical
  refine ContinuousLinearMap.coe_inj.mp (c.toBasis.ext fun k => ?_)
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, c.coe_toBasis,
    eigenProj_apply_of_eigenvector Ham (hc k), _root_.sum_apply]
  simp only [rankOne_apply, c.inner_eq_ite, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_filter_univ, eq_comm (a := E)]

theorem mem_energies_iff {E : ℝ} :
    E ∈ energies Ham ↔ ∃ v : H, v ≠ 0 ∧ (Ham : H →L[ℂ] H) v = (E : ℂ) • v := by
  constructor
  · intro h
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨energyBasis Ham n, (energyBasis Ham).orthonormal.ne_zero n,
      ham_apply_energyBasis Ham n⟩
  · rintro ⟨v, hv0, hv⟩
    by_contra hE
    have h := eigenProj_apply_of_eigenvector Ham hv E
    rw [ite_eq_left rfl, eigenProj, Finset.filter_eq_empty_iff.mpr, Finset.sum_empty,
      zero_apply] at h
    · exact hv0 h.symm
    · exact fun n _ hn => hE (hn ▸ energy_mem_energies Ham n)

/-- The energies computed in an orthonormal basis of eigenvectors. -/
theorem energies_eq_of_basis {ι : Type*} [Fintype ι] (c : OrthonormalBasis ι ℂ H) {e : ι → ℝ}
    (hc : ∀ m, (Ham : H →L[ℂ] H) (c m) = (e m : ℂ) • c m) :
    energies Ham = Finset.univ.image e := by
  classical
  ext E
  rw [mem_energies_iff, Finset.mem_image]
  constructor
  · rintro ⟨v, hv0, hv⟩
    by_contra h
    have h1 := eigenProj_apply_of_eigenvector Ham hv E
    rw [ite_eq_left rfl, eigenProj_eq_of_basis Ham c hc, Finset.filter_eq_empty_iff.mpr,
      Finset.sum_empty, zero_apply] at h1
    · exact hv0 h1.symm
    · exact fun m _ hm => h ⟨m, Finset.mem_univ m, hm⟩
  · rintro ⟨m, _, rfl⟩
    exact ⟨c m, c.orthonormal.ne_zero m, hc m⟩

/-! ### Time evolution -/

/-- The solution of the von Neumann equation at the time `t` that starts in the density operator
`ρ`, as a density operator. -/
noncomputable def closedState (ρ : DensityOperator H) (t : ℝ) : DensityOperator H :=
  densityEvolve (ħ := ħ) (Ham := fun _ => Ham) continuous_const ρ t

/-- The frequency `(F - E)/ħ` with which the block `P_E X P_F` oscillates. -/
noncomputable def gapFreq (p : ℝ × ℝ) : ℝ := (p.2 - p.1) / ħ

/-- The propagator of a time-independent Hamiltonian: `U t = ∑_E e^{-iEt/ħ} P_E`. -/
theorem propagator_const (t : ℝ) :
    propagator ħ (fun _ => Ham) t
      = ∑ E ∈ energies Ham, oscillation (-(E / ħ)) t • eigenProj Ham E := by
  have h := eq_propagator (ħ := ħ) (Ham := fun _ : ℝ => Ham) continuous_const
    (Y := fun t => ∑ E ∈ energies Ham, oscillation (-(E / ħ)) t • eigenProj Ham E)
    (by simp only [oscillation_zero_right, one_smul, sum_eigenProj]) fun s => by
      refine (HasDerivAt.fun_sum fun E _ =>
        (hasDerivAt_oscillation (-(E / ħ)) s).smul_const (eigenProj Ham E)).congr_deriv ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun E _ => ?_
      rw [generator, mul_smul_comm, smul_mul_assoc, ham_mul_eigenProj, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
  exact (congrFun h t).symm

/-- **The solution is a finite sum of oscillations**:
`ρ t = ∑_{E,F} e^{-i(E-F)t/ħ} P_E ρ P_F`. -/
theorem evolve_eq_sum (X : H →L[ℂ] H) (t : ℝ) :
    evolve ħ (fun _ => Ham) X t = ∑ p ∈ energies Ham ×ˢ energies Ham,
      oscillation (gapFreq ħ p) t • (eigenProj Ham p.1 * X * eigenProj Ham p.2) := by
  rw [evolve, propagator_const, star_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_product]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [star_smul, (isSelfAdjoint_eigenProj Ham F).star_eq, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, Complex.star_def, conj_oscillation, oscillation_mul_oscillation]
  congr 2
  rw [gapFreq]
  ring

omit [FiniteDimensional ℂ H] in
/-- The propagator of a time-independent Hamiltonian is `e^{-iHt/ħ}`. -/
theorem propagator_const_eq_exp (t : ℝ) :
    propagator ħ (fun _ => Ham) t
      = exp ((-(Complex.I * t / ħ)) • (Ham : H →L[ℂ] H)) := by
  have h := eq_propagator (ħ := ħ) (Ham := fun _ : ℝ => Ham) continuous_const
    (Y := fun t : ℝ => exp (t • generator ħ (fun _ => Ham) 0))
    (by rw [zero_smul, exp_zero]) fun s =>
      hasDerivAt_exp_smul_const' (𝕂 := ℝ) (generator ħ (fun _ => Ham) 0) s
  rw [← congrFun h t]
  congr 1
  rw [generator, ← Complex.coe_smul, smul_smul]
  congr 1
  ring

omit [FiniteDimensional ℂ H] in
/-- **Schrödinger and Heisenberg picture**: `Tr (ρ t B) = Tr (ρ B(t))`. -/
theorem tr_evolve_mul_eq_freeEvolution (X B : H →L[ℂ] H) (t : ℝ) :
    tr (evolve ħ (fun _ => Ham) X t * B) = tr (X * freeEvolution ħ Ham t B) := by
  rw [tr_evolve_mul, freeEvolution, propagator_const_eq_exp, ← star_exp_free, star_star]

end PhysicsMath.StatisticalMechanics.ClosedQuantumSystems
