module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.Mathematics.ConjugationFlow
public import PhysicsMath.Mathematics.ReducedResolvent
public import PhysicsMath.StatisticalMechanics.LinearResponse.Evolution

/-!
# The adiabatic theorem

A family of Hamiltonians `K s` is run through slowly: the Hamiltonian at the time `t` is
`K (t / T)`. A state that starts in an energy level that is separated from the rest of the
spectrum by a gap stays in that level, up to an error of order `ħ / T`.

## Physical assumptions
The von Neumann equation with a time-dependent Hamiltonian,
`LinearResponse.IsVonNeumannEvolution`; its unitary propagator is used here. The family `K`, the
energy `E` of the level and the projections `P` onto it describe the system (`IsGappedLevel`).

## Main definitions
- `IsGappedLevel K E P g`: an energy level `E s` of `K s` with the eigenprojection `P s`, separated
  from the rest of the spectrum by the gap `g`
- `slowHamiltonian K T`: the Hamiltonian `t ↦ K (t / T)`, see `hasDerivAt_slowPropagator`

## Main results
- `IsGappedLevel.exists_norm_conj_sub_le`: for every unitary solution of `iε V' = K V`,
  `‖V† P(s) V - P(0)‖ ≤ C ε` (T. Kato's commutator trick)
- `IsGappedLevel.exists_norm_intertwining_le`: `‖P(t/T) U(t) - U(t) P(0)‖ ≤ C ħ / T`
- `IsGappedLevel.exists_norm_leakage_le`: **the adiabatic theorem**,
  `‖(1 - P(t/T)) U(t) P(0)‖ ≤ C ħ / T` for `0 ≤ t ≤ T`, with `C` independent of `T` and `ħ`

The Hilbert space may be infinite-dimensional and the level may have any multiplicity.

## Not covered
Unbounded Hamiltonians, levels without a gap (crossings, continuous spectrum), errors of higher
order in `ħ / T`, open systems.

## References
- M. Born, V. Fock, *Beweis des Adiabatensatzes*, Z. Phys. **51**, 165 (1928)
- T. Kato, *On the adiabatic theorem of quantum mechanics*, J. Phys. Soc. Jpn. **5**, 435 (1950)
-/

@[expose] public section

open Set

namespace PhysicsMath.QuantumMechanics.AdiabaticTheorem

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.StatisticalMechanics.LinearResponse
open PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An energy level `E s` of the Hamiltonians `K s`, with the orthogonal projection `P s` onto it,
separated from the rest of the spectrum by a gap `g` that does not depend on `s`. The level may be
degenerate. This describes the system; it is not a postulate. -/
structure IsGappedLevel (K : ℝ → Observable H) (E : ℝ → ℝ) (P : ℝ → H →L[ℂ] H) (g : ℝ) :
    Prop where
  /-- The Hamiltonian depends continuously differentiably on the parameter. -/
  contDiff_K : ContDiff ℝ 1 fun s => (K s : H →L[ℂ] H)
  /-- The energy of the level is continuously differentiable. -/
  contDiff_E : ContDiff ℝ 1 E
  /-- The projection onto the level is twice continuously differentiable. -/
  contDiff_P : ContDiff ℝ 2 P
  /-- At each `s`, `P s` projects onto eigenvectors of `K s` with the eigenvalue `E s`, and the
  rest of the spectrum has at least the distance `g` from `E s`. -/
  gapped : ∀ s, IsGappedProjection (K s : H →L[ℂ] H) (P s) (E s) g

/-- The Hamiltonian `t ↦ K (t / T)`, which runs through the family `K s`, `0 ≤ s ≤ 1`, in the
time `T`. -/
noncomputable def slowHamiltonian (K : ℝ → Observable H) (T : ℝ) : ℝ → Observable H :=
  fun t => K (t / T)

/-- In the rescaled time `s = t / T` the propagator solves `iε V' = K V` with `ε = ħ / T`. -/
theorem hasDerivAt_slowPropagator {K : ℝ → Observable H} (hK : Continuous fun s => (K s : H →L[ℂ] H))
    (ħ : ℝ) {T : ℝ} (hT : T ≠ 0) (s : ℝ) :
    HasDerivAt (fun s => propagator ħ (slowHamiltonian K T) (s * T))
      (((-(Complex.I / (ħ / T : ℝ))) • (K s : H →L[ℂ] H))
        * propagator ħ (slowHamiltonian K T) (s * T)) s := by
  have hcont : Continuous fun t => (slowHamiltonian K T t : H →L[ℂ] H) :=
    hK.comp (continuous_id.div_const T)
  have h1 : HasDerivAt (fun s : ℝ => s * T) T s := by
    simpa using (hasDerivAt_id s).mul_const T
  refine ((hasDerivAt_propagator (ħ := ħ) hcont (s * T)).scomp s h1).congr_deriv ?_
  have h2 : generator ħ (slowHamiltonian K T) (s * T)
      = (-(Complex.I / ħ)) • (K s : H →L[ℂ] H) := by
    rw [generator, slowHamiltonian, mul_div_cancel_right₀ _ hT]
  have h3 : (T : ℂ) * -(Complex.I / ħ) = -(Complex.I / (ħ / T : ℝ)) := by
    rw [Complex.ofReal_div, div_div_eq_mul_div]
    ring
  rw [h2, ← Complex.coe_smul T, ← smul_mul_assoc, smul_smul, h3]

/-- A unitary operator, as far as `V† V = 1` says, does not increase norms. -/
theorem norm_le_one_of_star_mul_self {V : H →L[ℂ] H} (hV : star V * V = 1) : ‖V‖ ≤ 1 := by
  have h : ‖V‖ * ‖V‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, hV]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg V]

namespace IsGappedLevel

variable {K : ℝ → Observable H} {E : ℝ → ℝ} {P : ℝ → H →L[ℂ] H} {g : ℝ}

/-- **The leakage out of the level**, in the Heisenberg picture: for every solution of
`iε V' = K V` with `V(0) = 1` and `V† V = 1` on `[0, 1]`, the operator `V† P(s) V` stays within
`C ε` of `P(0)`, with `C` independent of `ε`. -/
theorem exists_norm_conj_sub_le (h : IsGappedLevel K E P g) :
    ∃ C, 0 ≤ C ∧ ∀ (ε : ℝ) (V : ℝ → H →L[ℂ] H), 0 < ε → V 0 = 1 →
      (∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt V (((-(Complex.I / ε)) • (K s : H →L[ℂ] H)) * V s) s) →
      (∀ s ∈ Icc (0 : ℝ) 1, star (V s) * V s = 1) →
      ∀ s ∈ Icc (0 : ℝ) 1, ‖star (V s) * P s * V s - P 0‖ ≤ C * ε := by
  set D : ℝ → H →L[ℂ] H := deriv P with hDdef
  set S : ℝ → H →L[ℂ] H := fun s => reducedResolvent (K s : H →L[ℂ] H) (P s) (E s) with hSdef
  set Y : ℝ → H →L[ℂ] H := fun s => S s * D s * P s - P s * D s * S s with hYdef
  have hP1 : ContDiff ℝ 1 P := h.contDiff_P.of_le one_le_two
  have hD : ContDiff ℝ 1 D := by
    have h2 := h.contDiff_P
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at h2
    exact h2.2.2
  have hS : ContDiff ℝ 1 S :=
    contDiff_reducedResolvent h.gapped h.contDiff_K h.contDiff_E hP1
  have hY : ContDiff ℝ 1 Y := ((hS.mul hD).mul hP1).sub ((hP1.mul hD).mul hS)
  have hPd : ∀ s, HasDerivAt P (D s) s := fun s =>
    ((hP1.differentiable one_ne_zero) s).hasDerivAt
  have hDP : ∀ s, D s = D s * P s + P s * D s := fun s => by
    have h1 : (fun s => P s * P s) = P := funext fun s => (h.gapped s).proj.isIdempotentElem.eq
    have h2 := (hPd s).mul (hPd s)
    have h3 : HasDerivAt (fun s => P s * P s) (D s) s := by
      rw [h1]
      exact hPd s
    exact h3.unique h2
  have hcomm : ∀ s, (K s : H →L[ℂ] H) * Y s - Y s * (K s : H →L[ℂ] H) = D s := fun s =>
    (h.gapped s).commutator_eq (hDP s)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hY.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hY.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) 1))
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 h00)
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' 0 h00)
  refine ⟨2 * M + M', by positivity, fun ε V hε h0 hV hunit s hs => ?_⟩
  set c : ℂ := Complex.I * ε with hc
  have hcn : ‖c‖ = ε := by
    rw [hc, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have hcc : c * -(Complex.I / ε) = 1 := by
    have : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    rw [hc]
    field_simp
    rw [Complex.I_sq, neg_neg]
  -- the derivative of `V† A V` for an operator family `A`
  have hconj : ∀ (A : ℝ → H →L[ℂ] H) (A' : H →L[ℂ] H), ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt A A' u →
      HasDerivAt (fun u => star (V u) * A u * V u)
        (star (V u) * (A' - (-(Complex.I / ε)) •
          ((K u : H →L[ℂ] H) * A u - A u * (K u : H →L[ℂ] H))) * V u) u := by
    intro A A' u hu hA
    have hstar : star ((-(Complex.I / ε)) • (K u : H →L[ℂ] H))
        = -((-(Complex.I / ε)) • (K u : H →L[ℂ] H)) := by
      rw [star_smul, selfAdjoint.star_val_eq, star_neg, Complex.star_def, map_div₀,
        Complex.conj_I, Complex.conj_ofReal, neg_div, neg_neg, neg_smul, neg_neg]
    refine (((hV u hu).star.mul hA).mul (hV u hu)).congr_deriv ?_
    rw [star_mul, hstar, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    simp only [Pi.mul_apply]
    noncomm_ring
  set Z : ℝ → H →L[ℂ] H := fun u => star (V u) * P u * V u with hZ
  set W : ℝ → H →L[ℂ] H := fun u => star (V u) * Y u * V u with hW
  have hsand : ∀ (A : H →L[ℂ] H), ∀ u ∈ Icc (0 : ℝ) 1, ‖star (V u) * A * V u‖ ≤ ‖A‖ := by
    intro A u hu
    have h1 := norm_le_one_of_star_mul_self (hunit u hu)
    calc ‖star (V u) * A * V u‖ ≤ ‖star (V u)‖ * ‖A‖ * ‖V u‖ := norm_mul₃_le
      _ ≤ 1 * ‖A‖ * 1 := by
          rw [norm_star]
          gcongr
      _ = ‖A‖ := by ring
  have hF : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u => Z u + c • W u)
      (c • (star (V u) * deriv Y u * V u)) (Icc 0 1) u := by
    intro u hu
    have hZd := hconj P (D u) u hu (hPd u)
    have hWd := hconj Y (deriv Y u) u hu ((hY.differentiable one_ne_zero) u).hasDerivAt
    have hKP : (K u : H →L[ℂ] H) * P u - P u * (K u : H →L[ℂ] H) = 0 := by
      rw [(h.gapped u).eigen, (h.gapped u).eigen', sub_self]
    rw [hKP, smul_zero, sub_zero] at hZd
    rw [hcomm u] at hWd
    refine (hZd.add (hWd.const_smul c)).hasDerivWithinAt.congr_deriv ?_
    rw [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul, hcc, one_smul]
    abel
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hF (C := ε * M')
    (fun u hu => by
      have hu' := Ico_subset_Icc_self hu
      rw [norm_smul, hcn]
      exact mul_le_mul_of_nonneg_left ((hsand _ u hu').trans (hM' u hu')) hε.le) s hs
  have hZ0 : Z 0 = P 0 := by simp [hZ, h0]
  have hsplit : star (V s) * P s * V s - P 0
      = ((Z s + c • W s) - (Z 0 + c • W 0)) - c • (W s - W 0) := by
    rw [hZ0, smul_sub]
    simp only [hZ]
    abel
  have hWn : ‖W s - W 0‖ ≤ 2 * M := by
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add ((hsand _ s hs).trans (hM s hs)) ((hsand _ 0 h00).trans (hM 0 h00))
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, hcn]
  have h1 : ε * M' * (s - 0) ≤ ε * M' := by
    rw [sub_zero]
    exact mul_le_of_le_one_right (mul_nonneg hε.le hM'0) hs.2
  have h2 := mul_le_mul_of_nonneg_left hWn hε.le
  linarith

/-- **The level is carried along**: `P(t/T) U(t)` and `U(t) P(0)` differ by at most `C ħ / T`. -/
theorem exists_norm_intertwining_le (h : IsGappedLevel K E P g) :
    ∃ C, 0 ≤ C ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T → ∀ t ∈ Icc 0 T,
      ‖P (t / T) * propagator ħ (slowHamiltonian K T) t
        - propagator ħ (slowHamiltonian K T) t * P 0‖ ≤ C * ħ / T := by
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_conj_sub_le
  refine ⟨C, hC0, fun ħ T hħ hT t ht => ?_⟩
  set Ham := slowHamiltonian K T with hHam
  have hcont : Continuous fun t => (Ham t : H →L[ℂ] H) :=
    h.contDiff_K.continuous.comp (continuous_id.div_const T)
  set V : ℝ → H →L[ℂ] H := fun s => propagator ħ Ham (s * T) with hVdef
  have hV : ∀ s, HasDerivAt V
      (((-(Complex.I / (ħ / T : ℝ))) • (K s : H →L[ℂ] H)) * V s) s :=
    hasDerivAt_slowPropagator h.contDiff_K.continuous ħ hT.ne'
  have hunit : ∀ s, star (V s) * V s = 1 := fun s => star_propagator_mul_self hcont _
  have hs : t / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  have hVt : V (t / T) = propagator ħ Ham t := by
    rw [hVdef]
    simp only [div_mul_cancel₀ t hT.ne']
  have hV0 : V 0 = 1 := by
    rw [hVdef]
    simp only [zero_mul, propagator_zero]
  have hco : V (t / T) * star (V (t / T)) = 1 := by
    rw [hVt]
    exact mul_star_self_eq_one_of_hasDerivAt (continuous_generator hcont)
      (fun t => star_generator t) (hasDerivAt_propagator hcont) propagator_zero ht.1
  have h1 := hC (ħ / T) V (div_pos hħ hT) hV0 (fun s _ => hV s) (fun s _ => hunit s) (t / T) hs
  rw [← hVt]
  have h2 : P (t / T) * V (t / T) - V (t / T) * P 0
      = V (t / T) * (star (V (t / T)) * P (t / T) * V (t / T) - P 0) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hco, one_mul]
  rw [h2, mul_div_assoc]
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (norm_le_one_of_star_mul_self (hunit _))).trans h1

/-- **The adiabatic theorem**: a state that starts in the level is found outside the level with an
amplitude of at most `C ħ / T`, at all times `0 ≤ t ≤ T`. The constant `C` depends on the family of
Hamiltonians, not on `T`, `ħ` or the initial state. -/
theorem exists_norm_leakage_le (h : IsGappedLevel K E P g) :
    ∃ C, 0 ≤ C ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T → ∀ t ∈ Icc 0 T,
      ‖(1 - P (t / T)) * propagator ħ (slowHamiltonian K T) t * P 0‖ ≤ C * ħ / T := by
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_intertwining_le
  refine ⟨C, hC0, fun ħ T hħ hT t ht => ?_⟩
  set U := propagator ħ (slowHamiltonian K T) t
  have hPP : P 0 * P 0 = P 0 := (h.gapped 0).proj.isIdempotentElem.eq
  have h1 : (1 - P (t / T)) * U * P 0 = -((P (t / T) * U - U * P 0) * P 0) := by
    rw [sub_mul (P (t / T) * U), mul_assoc U, hPP]
    noncomm_ring
  rw [h1, norm_neg]
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (h.gapped 0).proj.norm_le).trans
    (hC ħ T hħ hT t ht)

/-- **The adiabatic theorem for state vectors**. -/
theorem exists_norm_leakage_apply_le (h : IsGappedLevel K E P g) :
    ∃ C, 0 ≤ C ∧ ∀ ħ T : ℝ, 0 < ħ → 0 < T → ∀ t ∈ Icc 0 T, ∀ ψ₀ : H, P 0 ψ₀ = ψ₀ →
      ‖(1 - P (t / T)) (propagator ħ (slowHamiltonian K T) t ψ₀)‖ ≤ C * ħ / T * ‖ψ₀‖ := by
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_leakage_le
  refine ⟨C, hC0, fun ħ T hħ hT t ht ψ₀ hψ₀ => ?_⟩
  have h1 := ContinuousLinearMap.le_of_opNorm_le _ (hC ħ T hħ hT t ht) ψ₀
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, hψ₀] at h1

end IsGappedLevel

end PhysicsMath.QuantumMechanics.AdiabaticTheorem
