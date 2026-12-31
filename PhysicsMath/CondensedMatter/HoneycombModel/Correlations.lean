module

public import PhysicsMath.CondensedMatter.HoneycombModel.Fluxes
public import PhysicsMath.Mathematics.CommutingEigenbasis
public import PhysicsMath.Mathematics.MatrixExp
public import PhysicsMath.QuantumMechanics.Entropy.GibbsMatrix
public import PhysicsMath.QuantumMechanics.ManyBody.Evolution

/-!
# No correlations beyond neighbouring spins

`σ^α_j` flips the two fluxes on both sides of the link of the kind `α` at `j`. For sides
`L₁, L₂ ≥ 3` two Pauli matrices `σ^α_i`, `σ^β_j` flip the same two fluxes only if they are equal,
or if `α = β` and `i`, `j` are the two ends of a link of the kind `α`. In all other cases there is
a flux that anticommutes with `σ^α_i σ^β_j`, so in every eigenstate of the fluxes the correlation
of the two spins vanishes, at any distance, at any two times and at every temperature: the model
has no magnetic order (Baskaran, Mandal and Shankar).

The states of the statements are eigenvectors of all fluxes. There is a basis of eigenvectors of
`H` of this form, and one of them has the lowest energy.

## Physical assumptions
Those of `Lattice`. The thermal state is that of `QuantumMechanics/Entropy/GibbsMatrix`.

## Main definitions
- `IsLinkPair α i j`: `i` and `j` are the two ends of a link of the kind `α`
- `honeycombObservable J`: the Hamiltonian as a self-adjoint operator

## Main results
- `flipSign_eq_neg_one_iff`: `σ^α_j` flips exactly two fluxes
- `flipSign_eq_iff`: which two Pauli matrices flip the same fluxes
- `expectation_pauliSite_eq_zero`, `expectation_pauliSite_mul_eq_zero`,
  `expectation_heisenberg_eq_zero`: **the correlations vanish** in eigenstates of the fluxes
- `thermalExpectation_pauliSite_eq_zero`, `thermalExpectation_pauliSite_mul_eq_zero`,
  `thermalExpectation_heisenberg_eq_zero`: the same in thermal states
- `exists_eigenbasis_flux`, `exists_ground_state_flux`

## Not covered
The values of the correlations of neighbouring spins, and which fluxes the lowest state has
(Lieb's theorem).

## References
- G. Baskaran, S. Mandal, R. Shankar, *Exact Results for Spin Dynamics and Fractionalization in
  the Kitaev Model*, Phys. Rev. Lett. **98**, 247201 (2007), doi 10.1103/PhysRevLett.98.247201
- A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Phys. **321**, 2 (2006),
  doi 10.1016/j.aop.2005.10.005
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.HoneycombModel

open Matrix Finset Complex PhysicsMath.Mathematics PhysicsMath.CondensedMatter.ToricCode
  PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.QuantumMechanics.Entropy
open scoped InnerProductSpace

variable {L₁ L₂ : ℕ}

/-! ### Which fluxes are flipped -/

/-- `i` and `j` are the two ends of a link of the kind `α`. -/
def IsLinkPair (α : Fin 3) (i j : Site L₁ L₂) : Prop :=
  ∃ u : Cell L₁ L₂, (i = (u, 0) ∧ j = (u + linkOffset α, 1))
    ∨ (j = (u, 0) ∧ i = (u + linkOffset α, 1))

section Flips

variable [Fact (1 < L₁)] [Fact (1 < L₂)]

private theorem flipStep_ne_zero (α : Fin 3) : (flipStep α : Cell L₁ L₂) ≠ 0 := by
  have h1 : (1 : ZMod L₁) ≠ 0 := one_ne_zero
  have h2 : (1 : ZMod L₂) ≠ 0 := one_ne_zero
  fin_cases α <;> simp [flipStep, Prod.ext_iff, h1, h2]

private theorem flipStep_injective : Function.Injective (flipStep : Fin 3 → Cell L₁ L₂) := by
  have h1 : (1 : ZMod L₁) ≠ 0 := one_ne_zero
  have h2 : (1 : ZMod L₂) ≠ 0 := one_ne_zero
  intro α β h
  fin_cases α <;> fin_cases β <;> first
    | rfl
    | (simp [flipStep, Prod.ext_iff, h1, h2, h1.symm, h2.symm] at h)

/-- **`σ^α_j` flips the fluxes of exactly two cells**: those of `flipBase` and of the next cell in
the direction `flipStep`. -/
theorem flipSign_eq_neg_one_iff (α : Fin 3) (j : Site L₁ L₂) (v : Cell L₁ L₂) :
    flipSign α j v = -1 ↔ v = flipBase α j ∨ v = flipBase α j + flipStep α := by
  have hne : flipBase α j + flipStep α ≠ flipBase α j := fun h =>
    flipStep_ne_zero α (add_eq_left.1 h)
  unfold flipSign cellSign
  by_cases h1 : v = flipBase α j
  · have h2 : v ≠ flipBase α j + flipStep α := fun h => hne (h.symm.trans h1)
    rw [ite_eq_left h1, ite_eq_right h2, mul_one]
    exact iff_of_true rfl (Or.inl h1)
  · by_cases h2 : v = flipBase α j + flipStep α
    · rw [ite_eq_right h1, ite_eq_left h2, one_mul]
      exact iff_of_true rfl (Or.inr h2)
    · rw [ite_eq_right h1, ite_eq_right h2, one_mul]
      exact iff_of_false (by norm_num) (not_or.2 ⟨h1, h2⟩)

omit [Fact (1 < L₁)] [Fact (1 < L₂)] in
private theorem flipSign_eq_one_or (α : Fin 3) (j : Site L₁ L₂) (v : Cell L₁ L₂) :
    flipSign α j v = 1 ∨ flipSign α j v = -1 :=
  mul_self_eq_one_iff.1 (flipSign_mul_self α j v)

omit [Fact (1 < L₁)] [Fact (1 < L₂)] in
/-- The first flipped cell determines the site up to the other end of its link. -/
private theorem eq_or_isLinkPair_of_flipBase (α : Fin 3) (i j : Site L₁ L₂)
    (h : flipBase α i = flipBase α j) : i = j ∨ IsLinkPair α i j := by
  have inj : ∀ (s : Fin 2) (u u' : Cell L₁ L₂),
      flipBase α (u, s) = flipBase α (u', s) → u = u' := by
    intro s u u' h
    fin_cases s <;> simpa [flipBase] using h
  obtain ⟨u, s⟩ := i
  obtain ⟨u', s'⟩ := j
  have two : ∀ s : Fin 2, s = 0 ∨ s = 1 := by decide
  rcases two s with rfl | rfl <;> rcases two s' with rfl | rfl
  · exact Or.inl (by rw [inj _ _ _ h])
  · refine Or.inr ⟨u, Or.inl ⟨rfl, ?_⟩⟩
    rw [← flipBase_link] at h
    rw [inj _ _ _ h]
  · refine Or.inr ⟨u', Or.inr ⟨rfl, ?_⟩⟩
    rw [← flipBase_link α u'] at h
    rw [inj _ _ _ h]
  · exact Or.inl (by rw [inj _ _ _ h])

omit [Fact (1 < L₁)] [Fact (1 < L₂)] in
/-- **Two Pauli matrices flip the same fluxes** only if they are equal, or if they are of the same
kind `α` and sit at the two ends of a link of the kind `α`. -/
theorem flipSign_eq_iff (h₁ : 2 < L₁) (h₂ : 2 < L₂) (α β : Fin 3) (i j : Site L₁ L₂) :
    (∀ v, flipSign α i v = flipSign β j v) ↔ α = β ∧ (i = j ∨ IsLinkPair α i j) := by
  have : Fact (1 < L₁) := ⟨by omega⟩
  have : Fact (1 < L₂) := ⟨by omega⟩
  constructor
  · intro h
    have two : ∀ (L : ℕ), 2 < L → (2 : ZMod L) ≠ 0 := fun L hL h => by
      have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 L).1 (by exact_mod_cast h))
      omega
    have t1 := two L₁ h₁
    have t2 := two L₂ h₂
    have h1 : (1 : ZMod L₁) ≠ 0 := one_ne_zero
    have h2 : (1 : ZMod L₂) ≠ 0 := one_ne_zero
    -- a step is not the opposite of a step
    have opp : ∀ α β : Fin 3, (flipStep α : Cell L₁ L₂) + flipStep β ≠ 0 := by
      intro α β e
      have n1 : (1 : ZMod L₁) + 1 ≠ 0 := by rwa [one_add_one_eq_two]
      have n2 : (1 : ZMod L₂) + 1 ≠ 0 := by rwa [one_add_one_eq_two]
      have n3 : (-1 : ZMod L₂) + -1 ≠ 0 := by
        rw [← neg_add, neg_ne_zero]
        exact n2
      fin_cases α <;> fin_cases β <;> simp [flipStep, Prod.ext_iff, h1, h2, n1, n2, n3] at e
    have m : ∀ v, (v = flipBase α i ∨ v = flipBase α i + flipStep α)
        ↔ (v = flipBase β j ∨ v = flipBase β j + flipStep β) := fun v => by
      rw [← flipSign_eq_neg_one_iff, ← flipSign_eq_neg_one_iff, h v]
    set b := flipBase α i with hb
    set c := flipBase β j with hc
    have key : b = c ∧ (flipStep α : Cell L₁ L₂) = flipStep β := by
      rcases (m b).1 (Or.inl rfl) with e1 | e1
      · rcases (m (b + flipStep α)).1 (Or.inr rfl) with e2 | e2
        · exact absurd (add_eq_left.1 (e2.trans e1.symm)) (flipStep_ne_zero α)
        · exact ⟨e1, by rw [e1] at e2; exact add_left_cancel e2⟩
      · rcases (m (b + flipStep α)).1 (Or.inr rfl) with e2 | e2
        · refine absurd ?_ (opp β α)
          rw [e1, add_assoc] at e2
          exact add_eq_left.1 e2
        · exact absurd (add_eq_left.1 (e2.trans e1.symm)) (flipStep_ne_zero α)
    obtain ⟨e1, e2⟩ := key
    obtain rfl := flipStep_injective e2
    exact ⟨rfl, eq_or_isLinkPair_of_flipBase α i j e1⟩
  · rintro ⟨rfl, rfl | ⟨u, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ v
    · rfl
    · rw [flipSign, flipSign, flipBase_link]
    · rw [flipSign, flipSign, flipBase_link]

end Flips

/-! ### Correlations -/

variable [NeZero L₁] [NeZero L₂] [Fact (1 < L₁)] [Fact (1 < L₂)]

/-- **The honeycomb model** as a self-adjoint operator. -/
noncomputable def honeycombObservable (J : Fin 3 → ℝ) : selfAdjoint (QubitOp (Site L₁ L₂)) :=
  ⟨honeycombHamiltonian J, isHermitian_honeycombHamiltonian J⟩

omit [Fact (1 < L₁)] [Fact (1 < L₂)] in
private theorem flux_anticommute {v : Cell L₁ L₂} {α : Fin 3} {j : Site L₁ L₂}
    (h : flipSign α j v = -1) :
    flux v * pauliSite α j = -(pauliSite α j * flux v) := by
  rw [flux_mul_pauliSite, h, neg_one_smul]

omit [Fact (1 < L₁)] [Fact (1 < L₂)] in
private theorem flux_anticommute_mul {v : Cell L₁ L₂} {α β : Fin 3} {i j : Site L₁ L₂}
    (h : flipSign α i v ≠ flipSign β j v) {A : QubitOp (Site L₁ L₂)}
    (hA : flux v * A = flipSign α i v • (A * flux v)) :
    flux v * (A * pauliSite β j) = -(A * pauliSite β j * flux v) := by
  have hs : flipSign α i v * flipSign β j v = -1 := by
    rcases flipSign_eq_one_or α i v with a | a <;>
      rcases flipSign_eq_one_or β j v with b | b <;> simp [a, b] at h ⊢
  rw [← mul_assoc, hA, smul_mul_assoc, mul_assoc, flux_mul_pauliSite, mul_smul_comm, smul_smul,
    hs, neg_one_smul, mul_assoc]

omit [Fact (1 < L₁)] [Fact (1 < L₂)] in
/-- The flux commutes with the propagator, so with the evolution of `σ^α_i`. -/
private theorem flux_mul_heisenberg (J : Fin 3 → ℝ) (t : ℝ) (v : Cell L₁ L₂) (α : Fin 3)
    (i : Site L₁ L₂) :
    flux v * heisenberg (honeycombObservable J) t (pauliSite α i)
      = flipSign α i v
        • (heisenberg (honeycombObservable J) t (pauliSite α i) * flux v) := by
  have hfix : heisenberg (honeycombObservable J) t (flux v) = flux v := by
    have hc : Commute (propagator (honeycombObservable (L₁ := L₁) (L₂ := L₂) J) t :
        QubitOp (Site L₁ L₂)) (flux v) := by
      rw [coe_propagator]
      exact (((commute_flux_honeycombHamiltonian J v).symm.smul_left I).smul_left t).exp_left
    rw [heisenberg_apply, hc.eq, mul_assoc,
      Unitary.mul_star_self_of_mem (propagator _ t).2, mul_one]
  calc flux v * heisenberg (honeycombObservable J) t (pauliSite α i)
      = heisenberg (honeycombObservable J) t (flux v * pauliSite α i) := by
        rw [map_mul, hfix]
    _ = _ := by rw [flux_mul_pauliSite, map_smul, map_mul, hfix]

section Eigenstate

variable {ψ : (Site L₁ L₂ → ZMod 2) → ℂ} {w : Cell L₁ L₂ → ℂ} (hψ : ∀ v, flux v *ᵥ ψ = w v • ψ)
include hψ

/-- **No magnetization**: `⟨ψ, σ^α_j ψ⟩ = 0` in every eigenstate of the fluxes. -/
theorem expectation_pauliSite_eq_zero (α : Fin 3) (j : Site L₁ L₂) :
    star ψ ⬝ᵥ pauliSite α j *ᵥ ψ = 0 := by
  have h : flipSign α j (flipBase α j) = -1 := (flipSign_eq_neg_one_iff _ _ _).2 (Or.inl rfl)
  exact dotProduct_mulVec_eq_zero_of_anticommute (isHermitian_flux _) (flux_mul_self _)
    (flux_anticommute h) (hψ _)

omit [Fact (1 < L₁)] [Fact (1 < L₂)] in
/-- **No correlations**: `⟨ψ, σ^α_i σ^β_j ψ⟩ = 0` unless the two matrices are equal or sit at the
two ends of a link of their kind. -/
theorem expectation_pauliSite_mul_eq_zero (h₁ : 2 < L₁) (h₂ : 2 < L₂) {α β : Fin 3}
    {i j : Site L₁ L₂} (h : ¬(α = β ∧ (i = j ∨ IsLinkPair α i j))) :
    star ψ ⬝ᵥ (pauliSite α i * pauliSite β j) *ᵥ ψ = 0 := by
  have : Fact (1 < L₁) := ⟨by omega⟩
  have : Fact (1 < L₂) := ⟨by omega⟩
  obtain ⟨v, hv⟩ := not_forall.1 (mt (flipSign_eq_iff h₁ h₂ α β i j).1 h)
  exact dotProduct_mulVec_eq_zero_of_anticommute (isHermitian_flux v) (flux_mul_self v)
    (flux_anticommute_mul hv (flux_mul_pauliSite v α i)) (hψ v)

omit [Fact (1 < L₁)] [Fact (1 < L₂)] in
/-- **No correlations at two times**: `⟨ψ, σ^α_i(t) σ^β_j ψ⟩ = 0` in the same cases, for every
`t`. -/
theorem expectation_heisenberg_eq_zero (J : Fin 3 → ℝ) (t : ℝ) (h₁ : 2 < L₁) (h₂ : 2 < L₂)
    {α β : Fin 3} {i j : Site L₁ L₂} (h : ¬(α = β ∧ (i = j ∨ IsLinkPair α i j))) :
    star ψ ⬝ᵥ (heisenberg (honeycombObservable J) t (pauliSite α i) * pauliSite β j) *ᵥ ψ
      = 0 := by
  have : Fact (1 < L₁) := ⟨by omega⟩
  have : Fact (1 < L₂) := ⟨by omega⟩
  obtain ⟨v, hv⟩ := not_forall.1 (mt (flipSign_eq_iff h₁ h₂ α β i j).1 h)
  exact dotProduct_mulVec_eq_zero_of_anticommute (isHermitian_flux v) (flux_mul_self v)
    (flux_anticommute_mul hv (flux_mul_heisenberg J t v α i)) (hψ v)

end Eigenstate

/-! ### Thermal states -/

/-- In a thermal state an operator that anticommutes with a flux has no expectation value. -/
private theorem thermalExpectation_eq_zero (J : Fin 3 → ℝ) (β : ℝ) {v : Cell L₁ L₂}
    {X : QubitOp (Site L₁ L₂)} (hX : flux v * X = -(X * flux v)) :
    thermalExpectation (honeycombHamiltonian J) (isHermitian_honeycombHamiltonian J) β X = 0 := by
  have hexp : NormedSpace.exp ((-β : ℂ) • (matrixObservable (honeycombHamiltonian J)
        (isHermitian_honeycombHamiltonian (L₁ := L₁) (L₂ := L₂) J)
          : EuclideanSpace ℂ (Site L₁ L₂ → ZMod 2) →L[ℂ] _))
      = toEuclideanCLM (𝕜 := ℂ)
        (NormedSpace.exp ((-β : ℂ) • honeycombHamiltonian (L₁ := L₁) (L₂ := L₂) J)) := by
    simp only [matrixObservable]
    rw [← map_smul, exp_toEuclideanCLM]
  have htr : (NormedSpace.exp ((-β : ℂ) • honeycombHamiltonian (L₁ := L₁) (L₂ := L₂) J)
      * X).trace = 0 :=
    trace_mul_eq_zero_of_anticommute (flux_mul_self v)
      (((commute_flux_honeycombHamiltonian J v).smul_right _).exp_right) hX
  rw [thermalExpectation, thermalState, gibbsState_op_eq_exp, hexp, smul_mul_assoc,
    PhysicsMath.QuantumMechanics.MixedStates.tr_smul, ← map_mul, tr_toEuclideanCLM, htr, mul_zero]

/-- No magnetization at any temperature. -/
theorem thermalExpectation_pauliSite_eq_zero (J : Fin 3 → ℝ) (β : ℝ) (α : Fin 3)
    (j : Site L₁ L₂) :
    thermalExpectation (honeycombHamiltonian J) (isHermitian_honeycombHamiltonian J) β
      (pauliSite α j) = 0 :=
  thermalExpectation_eq_zero J β
    (flux_anticommute ((flipSign_eq_neg_one_iff α j _).2 (Or.inl rfl)))

omit [Fact (1 < L₁)] [Fact (1 < L₂)] in
/-- **No correlations at any temperature.** -/
theorem thermalExpectation_pauliSite_mul_eq_zero (J : Fin 3 → ℝ) (β : ℝ) (h₁ : 2 < L₁)
    (h₂ : 2 < L₂) {α γ : Fin 3} {i j : Site L₁ L₂}
    (h : ¬(α = γ ∧ (i = j ∨ IsLinkPair α i j))) :
    thermalExpectation (honeycombHamiltonian J) (isHermitian_honeycombHamiltonian J) β
      (pauliSite α i * pauliSite γ j) = 0 := by
  have : Fact (1 < L₁) := ⟨by omega⟩
  have : Fact (1 < L₂) := ⟨by omega⟩
  obtain ⟨v, hv⟩ := not_forall.1 (mt (flipSign_eq_iff h₁ h₂ α γ i j).1 h)
  exact thermalExpectation_eq_zero J β (flux_anticommute_mul hv (flux_mul_pauliSite v α i))

omit [Fact (1 < L₁)] [Fact (1 < L₂)] in
/-- No correlations at two times at any temperature. -/
theorem thermalExpectation_heisenberg_eq_zero (J : Fin 3 → ℝ) (β t : ℝ) (h₁ : 2 < L₁)
    (h₂ : 2 < L₂) {α γ : Fin 3} {i j : Site L₁ L₂}
    (h : ¬(α = γ ∧ (i = j ∨ IsLinkPair α i j))) :
    thermalExpectation (honeycombHamiltonian J) (isHermitian_honeycombHamiltonian J) β
      (heisenberg (honeycombObservable J) t (pauliSite α i) * pauliSite γ j) = 0 := by
  have : Fact (1 < L₁) := ⟨by omega⟩
  have : Fact (1 < L₂) := ⟨by omega⟩
  obtain ⟨v, hv⟩ := not_forall.1 (mt (flipSign_eq_iff h₁ h₂ α γ i j).1 h)
  exact thermalExpectation_eq_zero J β (flux_anticommute_mul hv (flux_mul_heisenberg J t v α i))

/-! ### A basis of states with definite fluxes -/

/-- **There is an orthonormal basis of eigenstates of `H` in which all fluxes are diagonal.** -/
theorem exists_eigenbasis_flux (J : Fin 3 → ℝ) :
    ∃ (b : OrthonormalBasis (Site L₁ L₂ → ZMod 2) ℂ (EuclideanSpace ℂ (Site L₁ L₂ → ZMod 2)))
      (E : (Site L₁ L₂ → ZMod 2) → ℝ) (w : Cell L₁ L₂ → (Site L₁ L₂ → ZMod 2) → ℝ),
      (∀ n, honeycombHamiltonian J *ᵥ b n = (E n : ℂ) • ⇑(b n))
        ∧ ∀ v n, flux v *ᵥ b n = (w v n : ℂ) • ⇑(b n) := by
  set T : Option (Cell L₁ L₂) → QubitOp (Site L₁ L₂) := fun k =>
    k.elim (honeycombHamiltonian J) flux with hT
  have hH : ∀ k, (T k).IsHermitian := by
    rintro (_ | v)
    · exact isHermitian_honeycombHamiltonian J
    · exact isHermitian_flux v
  have hc : ∀ k l, Commute (T k) (T l) := by
    rintro (_ | v) (_ | u)
    · exact Commute.refl _
    · exact (commute_flux_honeycombHamiltonian J u).symm
    · exact commute_flux_honeycombHamiltonian J v
    · exact commute_flux v u
  obtain ⟨b, ev, h⟩ := exists_orthonormalBasis_of_commute T hH hc
  have h' : ∀ k n, T k *ᵥ b n = (ev k n : ℂ) • ⇑(b n) := fun k n =>
    congrArg WithLp.ofLp (h k n)
  exact ⟨b, ev none, fun v => ev (some v), h' none, fun v => h' (some v)⟩

/-- **The lowest energy is reached by a state with definite fluxes.** -/
theorem exists_ground_state_flux (J : Fin 3 → ℝ) :
    ∃ (ψ : EuclideanSpace ℂ (Site L₁ L₂ → ZMod 2)) (E : ℝ) (w : Cell L₁ L₂ → ℝ),
      ψ ≠ 0 ∧ honeycombHamiltonian J *ᵥ ψ = (E : ℂ) • ⇑ψ
        ∧ (∀ v, flux v *ᵥ ψ = (w v : ℂ) • ⇑ψ)
        ∧ ∀ φ : EuclideanSpace ℂ (Site L₁ L₂ → ZMod 2), E * ‖φ‖ ^ 2
          ≤ (⟪φ, toEuclideanLin (honeycombHamiltonian J) φ⟫_ℂ).re := by
  obtain ⟨b, E, w, hE, hw⟩ := exists_eigenbasis_flux (L₁ := L₁) (L₂ := L₂) J
  obtain ⟨n, hn⟩ := Finite.exists_min E
  refine ⟨b n, E n, fun v => w v n, b.orthonormal.ne_zero n, hE n, fun v => hw v n, fun φ => ?_⟩
  refine mul_le_re_inner_of_eigenbasis b
    (isSymmetric_toEuclideanLin_iff.2 (isHermitian_honeycombHamiltonian J)) (ev := E)
    (fun m => ?_) hn φ
  exact congrArg (WithLp.toLp 2) (hE m)

end PhysicsMath.CondensedMatter.HoneycombModel
