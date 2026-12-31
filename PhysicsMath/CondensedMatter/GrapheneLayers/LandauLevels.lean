module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import PhysicsMath.CondensedMatter.GrapheneLayers.RhombohedralStack

/-!
# Landau levels of one and of two layers of graphene

With `c² = 2ħqBv²` and `N` flux quanta:

* one layer: the energies are `E² = c² n`, `N` states each for `n ≥ 1` (and for `n = 0`, see
  `RhombohedralStack.lean`);
* two layers (McCann and Fal'ko): the energies other than zero are the solutions of
  `E⁴ - (γ² + (2n+1) c²) E² + c⁴ n (n+1) = 0`, `n ≥ 0`, that is
  `E² = (γ² + (2n+1)c² ∓ √(γ⁴ + 2(2n+1)c²γ² + c⁴))/2`; the lower ones satisfy
  `c⁴n(n+1)/(γ² + (2n+1)c²) ≤ E² ≤ c⁴n(n+1)/γ²`.

## Physical assumptions
Those of `RhombohedralStack.lean`.

## Main results
- `exists_one_layer_eigenvector_iff`, `finrank_eigenspace_one_layer`
- `exists_two_layer_eigenvector_iff`: **the spectrum of two layers**
- `two_layer_sq_eq_iff`, `two_layer_lower_bounds`

## Not covered
The degeneracies of the levels of two layers other than zero.

## References
- E. McCann, V. I. Fal'ko, *Landau-Level Degeneracy and Quantum Hall Effect in a Graphite Bilayer*,
  Phys. Rev. Lett. **96**, 086805 (2006)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.GrapheneLayers

open Complex Module
open PhysicsMath.CondensedMatter.QuantumHall PhysicsMath.CondensedMatter.WeylSemimetals
open scoped Real

variable {p : ChargedParticle} {v γ L₁ L₂ θ₁ θ₂ : ℝ} {N : ℕ}

/-! ### The eigenvalues of the number operator -/

/-- An eigenvalue of `a† a` on the torus is a natural number. -/
private theorem eq_natCast_of_number (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    {u : torusStates p L₁ L₂ θ₁ θ₂} (hu : u ≠ 0) {ν : ℂ}
    (h : torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ u) = ν • u) : ∃ n : ℕ, ν = n := by
  have hH : torusHamiltonian p L₁ L₂ θ₁ θ₂ u
      = (((p.hbar * p.cyclotronFreq : ℝ) : ℂ) * (ν + 1 / 2)) • u := by
    have e : torusHamiltonian p L₁ L₂ θ₁ θ₂ u = ((p.hbar * p.cyclotronFreq : ℝ) : ℂ)
        • (torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ u) + (1 / 2 : ℂ) • u) := rfl
    rw [e, h, ← add_smul, smul_smul]
  obtain ⟨n, hn⟩ := exists_torus_energy_eq h₁ h₂ hu hH
  refine ⟨n, ?_⟩
  have hw : ((p.hbar * p.cyclotronFreq : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (mul_pos p.hbar_pos p.cyclotronFreq_pos).ne'
  rw [ofReal_mul (p.hbar * p.cyclotronFreq)] at hn
  have := mul_left_cancel₀ hw hn
  push_cast at this
  linear_combination this

/-- There is a state with `a† a = n` for every `n`. -/
private theorem exists_number_state (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2) (n : ℕ) :
    ∃ u : torusStates p L₁ L₂ θ₁ θ₂, u ≠ 0
      ∧ torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ u) = (n : ℂ) • u := by
  have d := finrank_torusHamiltonian_eigenspace (θ₁ := θ₁) (θ₂ := θ₂) h₁ h₂ hflux n
  have ne : Module.End.eigenspace (R := ℂ) (M := torusStates p L₁ L₂ θ₁ θ₂)
      (torusHamiltonian p L₁ L₂ θ₁ θ₂) ((p.hbar * p.cyclotronFreq * (n + 1 / 2) : ℝ) : ℂ)
      ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at d
    exact (pos_of_flux h₁ h₂ hflux).ne d
  obtain ⟨u, hu, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  refine ⟨u, u0, ?_⟩
  rw [Module.End.mem_eigenspace_iff] at hu
  have hw : ((p.hbar * p.cyclotronFreq : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (mul_pos p.hbar_pos p.cyclotronFreq_pos).ne'
  have e : torusHamiltonian p L₁ L₂ θ₁ θ₂ u = ((p.hbar * p.cyclotronFreq : ℝ) : ℂ)
      • (torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ u) + (1 / 2 : ℂ) • u) := rfl
  have e' : ((p.hbar * p.cyclotronFreq * (n + 1 / 2) : ℝ) : ℂ) • u
      = ((p.hbar * p.cyclotronFreq : ℝ) : ℂ) • ((n : ℂ) • u + (1 / 2 : ℂ) • u) := by
    rw [← add_smul, smul_smul]
    congr 1
    push_cast
    ring
  rw [e, e'] at hu
  exact add_right_cancel (smul_right_injective _ hw hu)

/-- A quadratic equation `α N² x + β N x + δ x = 0` for the number operator `N = a† a`, `x ≠ 0`,
has a natural number as a root. -/
private theorem exists_natCast_root (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    {x : torusStates p L₁ L₂ θ₁ θ₂} (x0 : x ≠ 0) {α β δ : ℂ} (hα : α ≠ 0)
    (h : α • (torusRaise p L₁ L₂ θ₁ θ₂ * torusLower p L₁ L₂ θ₁ θ₂)
          ((torusRaise p L₁ L₂ θ₁ θ₂ * torusLower p L₁ L₂ θ₁ θ₂) x)
        + β • (torusRaise p L₁ L₂ θ₁ θ₂ * torusLower p L₁ L₂ θ₁ θ₂) x + δ • x = 0) :
    ∃ n : ℕ, α * (n : ℂ) ^ 2 + β * n + δ = 0 := by
  set M : Module.End ℂ (torusStates p L₁ L₂ θ₁ θ₂) :=
    torusRaise p L₁ L₂ θ₁ θ₂ * torusLower p L₁ L₂ θ₁ θ₂ with hM
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (β ^ 2 - 4 * α * δ) (n := 2) two_pos
  set ν₁ : ℂ := (-β + s) / (2 * α) with hν₁
  set ν₂ : ℂ := (-β - s) / (2 * α) with hν₂
  have sum : α * (ν₁ + ν₂) = -β := by
    rw [hν₁, hν₂]
    field_simp
    ring
  have prod : α * (ν₁ * ν₂) = δ := by
    rw [hν₁, hν₂]
    field_simp
    linear_combination (-1 : ℂ) * hs
  have factor : M (M x + (-ν₂) • x) = ν₁ • (M x + (-ν₂) • x) := by
    refine smul_right_injective _ hα ?_
    change α • _ = α • _
    rw [map_add, map_smul]
    have s1 := congrArg (fun z => z • M x) sum
    have s2 := congrArg (fun z => z • x) prod
    linear_combination (norm := module) h - s1 + s2
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ν₁ = n ∨ ν₂ = n := by
    by_cases h0 : M x + (-ν₂) • x = 0
    · have h' : M x = ν₂ • x := by linear_combination (norm := module) h0
      obtain ⟨n, hn⟩ := eq_natCast_of_number h₁ h₂ x0 h'
      exact ⟨n, Or.inr hn⟩
    · obtain ⟨n, hn⟩ := eq_natCast_of_number h₁ h₂ h0 factor
      exact ⟨n, Or.inl hn⟩
  have z : α * (((n : ℂ) - ν₁) * ((n : ℂ) - ν₂)) = 0 := by
    rcases hn with h | h <;> rw [h] <;> ring
  exact ⟨n, by linear_combination z + (n : ℂ) * sum - prod⟩

/-! ### One layer -/

/-- **The energies of one layer**: `E² = c² n`. -/
theorem exists_one_layer_eigenvector_iff (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2) (hv : v ≠ 0) (E : ℂ) :
    (∃ ψ ≠ 0, stackHamiltonian p v γ 1 L₁ L₂ θ₁ θ₂ ψ = E • ψ)
      ↔ ∃ n : ℕ, E ^ 2 = (layerCoupling p v : ℂ) ^ 2 * n := by
  set c : ℂ := (layerCoupling p v : ℂ) with hc
  have c0 : c ≠ 0 := layerCoupling_ne_zero hv
  have eqs : ∀ ψ : Fin 1 → torusStates p L₁ L₂ θ₁ θ₂ × torusStates p L₁ L₂ θ₁ θ₂,
      stackHamiltonian p v γ 1 L₁ L₂ θ₁ θ₂ ψ = E • ψ ↔
        c • torusRaise p L₁ L₂ θ₁ θ₂ (ψ 0).2 = E • (ψ 0).1
          ∧ c • torusLower p L₁ L₂ θ₁ θ₂ (ψ 0).1 = E • (ψ 0).2 := fun ψ => by
    have e1 : (stackHamiltonian p v γ 1 L₁ L₂ θ₁ θ₂ ψ 0).1
        = c • torusRaise p L₁ L₂ θ₁ θ₂ (ψ 0).2 := by
      rw [stackHamiltonian, stackOperator_apply_fst]
      simp only [Fin.val_eq_zero, ↓reduceIte, smul_zero, add_zero, ← hc]
    have e2 : (stackHamiltonian p v γ 1 L₁ L₂ θ₁ θ₂ ψ 0).2
        = c • torusLower p L₁ L₂ θ₁ θ₂ (ψ 0).1 := by
      rw [stackHamiltonian, stackOperator_apply_snd, layer_of_le (by simp)]
      simp only [Prod.fst_zero, smul_zero, add_zero, ← hc]
    rw [funext_iff, Fin.forall_fin_one, Prod.ext_iff, e1, e2]
    rfl
  constructor
  · rintro ⟨ψ, ψ0, h⟩
    obtain ⟨c1, c2⟩ := (eqs ψ).1 h
    rcases eq_or_ne E 0 with rfl | hE
    · exact ⟨0, by simp⟩
    have u0 : (ψ 0).1 ≠ 0 := fun u0 => by
      rw [u0, map_zero, smul_zero] at c2
      have w0 := (smul_eq_zero.1 c2.symm).resolve_left hE
      refine ψ0 (funext fun j => ?_)
      rw [Subsingleton.elim j 0]
      exact Prod.ext u0 w0
    have h : torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ (ψ 0).1)
        = (E ^ 2 / c ^ 2) • (ψ 0).1 := by
      have e := congrArg (torusRaise p L₁ L₂ θ₁ θ₂) c2
      rw [map_smul, map_smul] at e
      refine smul_right_injective _ (pow_ne_zero 2 c0) ?_
      change c ^ 2 • _ = c ^ 2 • ((E ^ 2 / c ^ 2) • (ψ 0).1)
      rw [smul_smul (c ^ 2), mul_div_cancel₀ _ (pow_ne_zero 2 c0)]
      linear_combination (norm := module) c • e + E • c1
    obtain ⟨n, hn⟩ := eq_natCast_of_number h₁ h₂ u0 h
    exact ⟨n, by rw [← hn, mul_div_cancel₀ _ (pow_ne_zero 2 c0)]⟩
  · rintro ⟨n, hn⟩
    obtain ⟨u, u0, hu⟩ := exists_number_state (θ₁ := θ₁) (θ₂ := θ₂) h₁ h₂ hflux n
    rcases eq_or_ne E 0 with rfl | hE
    · obtain ⟨w, hw, w0⟩ := exists_number_state (θ₁ := θ₁) (θ₂ := θ₂) h₁ h₂ hflux 0
      have low : torusLower p L₁ L₂ θ₁ θ₂ w = 0 := by
        refine torusRaise_injective h₁ h₂ ?_
        rw [w0, map_zero, Nat.cast_zero, zero_smul]
      refine ⟨fun _ => (w, 0), fun h => hw (congrArg Prod.fst (congrFun h 0)), (eqs _).2 ?_⟩
      simp [low]
    refine ⟨fun _ => (E • u, c • torusLower p L₁ L₂ θ₁ θ₂ u), fun h => ?_, (eqs _).2 ?_⟩
    · exact u0 ((smul_eq_zero.1 (congrArg Prod.fst (congrFun h 0))).resolve_left hE)
    · refine ⟨?_, ?_⟩
      · rw [map_smul, hu, smul_smul, smul_smul, smul_smul, ← sq, ← hn, sq]
      · rw [map_smul, smul_comm]

/-- **The levels `±c√n`, `n ≥ 1`, of one layer have `N` states.** -/
theorem finrank_eigenspace_one_layer (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2) (hv : v ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {E : ℝ} (hE : E ^ 2 = layerCoupling p v ^ 2 * n) :
    finrank ℂ (Module.End.eigenspace (R := ℂ)
      (M := Fin 1 → torusStates p L₁ L₂ θ₁ θ₂ × torusStates p L₁ L₂ θ₁ θ₂)
      (stackHamiltonian p v γ 1 L₁ L₂ θ₁ θ₂) (E : ℂ)) = N := by
  have hE' : E ^ 2 = landauEnergy p v n 0 ^ 2 := by
    rw [hE, landauEnergy_sq, layerCoupling]
    ring
  have d := finrank_eigenspace_landauLevel (θ₁ := θ₁) (θ₂ := θ₂) (χ := 1) (k := 0) h₁ h₂ hflux
    (one_pow 2) hv hn hE'
  set e := LinearEquiv.funUnique (Fin 1) ℂ
    (torusStates p L₁ L₂ θ₁ θ₂ × torusStates p L₁ L₂ θ₁ θ₂) with he
  have conj : ∀ ψ, e (stackHamiltonian p v γ 1 L₁ L₂ θ₁ θ₂ ψ)
      = landauHamiltonian p 1 v 0 L₁ L₂ θ₁ θ₂ (e ψ) := fun ψ => by
    change stackHamiltonian p v γ 1 L₁ L₂ θ₁ θ₂ ψ 0
      = landauHamiltonian p 1 v 0 L₁ L₂ θ₁ θ₂ ((ψ 0).1, (ψ 0).2)
    rw [landauHamiltonian_apply]
    refine Prod.ext ?_ ?_
    · rw [stackHamiltonian, stackOperator_apply_fst]
      simp only [Fin.val_eq_zero, ↓reduceIte, smul_zero, add_zero, layerCoupling, one_mul,
        mul_zero, ofReal_zero, zero_smul, zero_add, ofReal_mul, mul_smul]
    · rw [stackHamiltonian, stackOperator_apply_snd, layer_of_le (by simp)]
      simp only [Prod.fst_zero, smul_zero, add_zero, layerCoupling, one_mul, mul_zero, ofReal_zero,
        neg_zero, zero_smul, ofReal_mul, mul_smul]
  have m : (Module.End.eigenspace (R := ℂ)
        (M := Fin 1 → torusStates p L₁ L₂ θ₁ θ₂ × torusStates p L₁ L₂ θ₁ θ₂)
        (stackHamiltonian p v γ 1 L₁ L₂ θ₁ θ₂) (E : ℂ)).map e.toLinearMap
      = Module.End.eigenspace (R := ℂ)
        (M := torusStates p L₁ L₂ θ₁ θ₂ × torusStates p L₁ L₂ θ₁ θ₂)
        (landauHamiltonian p 1 v 0 L₁ L₂ θ₁ θ₂) (E : ℂ) := by
    ext x
    rw [Submodule.mem_map_equiv, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
    have h := conj (e.symm x)
    rw [e.apply_symm_apply] at h
    rw [← h, ← e.injective.eq_iff, map_smul, e.apply_symm_apply]
  rw [← d, ← m, e.finrank_map_eq]

/-! ### Two layers -/

private theorem two_layer_eqs
    (ψ : Fin 2 → torusStates p L₁ L₂ θ₁ θ₂ × torusStates p L₁ L₂ θ₁ θ₂) (E : ℂ) :
    stackHamiltonian p v γ 2 L₁ L₂ θ₁ θ₂ ψ = E • ψ ↔
      ((layerCoupling p v : ℂ) • torusRaise p L₁ L₂ θ₁ θ₂ (ψ 0).2 = E • (ψ 0).1
        ∧ (layerCoupling p v : ℂ) • torusLower p L₁ L₂ θ₁ θ₂ (ψ 0).1 + (γ : ℂ) • (ψ 1).1
          = E • (ψ 0).2)
      ∧ ((layerCoupling p v : ℂ) • torusRaise p L₁ L₂ θ₁ θ₂ (ψ 1).2 + (γ : ℂ) • (ψ 0).2
          = E • (ψ 1).1
        ∧ (layerCoupling p v : ℂ) • torusLower p L₁ L₂ θ₁ θ₂ (ψ 1).1 = E • (ψ 1).2) := by
  have e1 : (stackHamiltonian p v γ 2 L₁ L₂ θ₁ θ₂ ψ 0).1
      = (layerCoupling p v : ℂ) • torusRaise p L₁ L₂ θ₁ θ₂ (ψ 0).2 := by
    rw [stackHamiltonian, stackOperator_apply_fst]
    simp only [Fin.val_zero, ↓reduceIte, smul_zero, add_zero]
  have e2 : (stackHamiltonian p v γ 2 L₁ L₂ θ₁ θ₂ ψ 0).2
      = (layerCoupling p v : ℂ) • torusLower p L₁ L₂ θ₁ θ₂ (ψ 0).1 + (γ : ℂ) • (ψ 1).1 := by
    rw [stackHamiltonian, stackOperator_apply_snd, layer_of_lt (by simp)]
    rfl
  have e3 : (stackHamiltonian p v γ 2 L₁ L₂ θ₁ θ₂ ψ 1).1
      = (layerCoupling p v : ℂ) • torusRaise p L₁ L₂ θ₁ θ₂ (ψ 1).2 + (γ : ℂ) • (ψ 0).2 := by
    rw [stackHamiltonian, stackOperator_apply_fst, layer_of_lt (by simp)]
    rfl
  have e4 : (stackHamiltonian p v γ 2 L₁ L₂ θ₁ θ₂ ψ 1).2
      = (layerCoupling p v : ℂ) • torusLower p L₁ L₂ θ₁ θ₂ (ψ 1).1 := by
    rw [stackHamiltonian, stackOperator_apply_snd, layer_of_le (by simp)]
    simp only [Prod.fst_zero, smul_zero, add_zero]
  rw [funext_iff, Fin.forall_fin_two, Prod.ext_iff, Prod.ext_iff, e1, e2, e3, e4]
  rfl

/-- **The spectrum of two layers** in a magnetic field: zero, and the solutions of
`E⁴ - (γ² + (2n+1) c²) E² + c⁴ n (n+1) = 0`. -/
theorem exists_two_layer_eigenvector_iff (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2) (hv : v ≠ 0) (hγ : γ ≠ 0) {E : ℂ}
    (hE : E ≠ 0) :
    (∃ ψ ≠ 0, stackHamiltonian p v γ 2 L₁ L₂ θ₁ θ₂ ψ = E • ψ)
      ↔ ∃ n : ℕ, E ^ 4 - ((γ : ℂ) ^ 2 + (2 * n + 1) * (layerCoupling p v : ℂ) ^ 2) * E ^ 2
        + (layerCoupling p v : ℂ) ^ 4 * n * (n + 1) = 0 := by
  set c : ℂ := (layerCoupling p v : ℂ) with hc
  have c0 : c ≠ 0 := layerCoupling_ne_zero hv
  have g0 : (γ : ℂ) ≠ 0 := ofReal_ne_zero.2 hγ
  set a := torusLower p L₁ L₂ θ₁ θ₂ with ha
  set b := torusRaise p L₁ L₂ θ₁ θ₂ with hb
  have ab : ∀ w, a (b w) = b (a w) + w := lower_raise_apply
  constructor
  · rintro ⟨ψ, ψ0, h⟩
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := (two_layer_eqs ψ E).1 h
    rw [← hc, ← hb] at q1 q3
    rw [← hc, ← ha] at q2 q4
    set x := (ψ 0).2 with hx
    have x0 : x ≠ 0 := by
      intro x0
      have u0 : (ψ 0).1 = 0 := by
        rw [x0, map_zero, smul_zero] at q1
        exact (smul_eq_zero.1 q1.symm).resolve_left hE
      have y0 : (ψ 1).1 = 0 := by
        rw [u0, map_zero, smul_zero, zero_add, x0, smul_zero] at q2
        exact (smul_eq_zero.1 q2).resolve_left g0
      have z0 : (ψ 1).2 = 0 := by
        rw [y0, map_zero, smul_zero] at q4
        exact (smul_eq_zero.1 q4.symm).resolve_left hE
      refine ψ0 (funext fun j => ?_)
      fin_cases j
      exacts [Prod.ext u0 x0, Prod.ext y0 z0]
    set y := (ψ 1).1 with hy
    -- the two equations for the components that are coupled by `γ`
    have r1 : c ^ 2 • (b (a x) + x) + ((γ : ℂ) * E) • y = E ^ 2 • x := by
      have e := congrArg a q1
      rw [map_smul, map_smul, ab] at e
      linear_combination (norm := module) c • e + E • q2
    have r2 : c ^ 2 • b (a y) + ((γ : ℂ) * E) • x = E ^ 2 • y := by
      have e := congrArg b q4
      rw [map_smul, map_smul] at e
      linear_combination (norm := module) c • e + E • q3
    set M : Module.End ℂ (torusStates p L₁ L₂ θ₁ θ₂) := b * a with hM
    have Mx : ∀ w, b (a w) = M w := fun _ => rfl
    rw [Mx] at r1 r2
    have quad : c ^ 4 • M (M x) + (c ^ 2 * (c ^ 2 - 2 * E ^ 2)) • M x
        + (E ^ 4 - E ^ 2 * c ^ 2 - (γ : ℂ) ^ 2 * E ^ 2) • x = 0 := by
      have ey : ((γ : ℂ) * E) • y = (E ^ 2 - c ^ 2) • x + (-c ^ 2) • M x := by
        linear_combination (norm := module) r1
      have eM := congrArg M ey
      rw [map_smul, map_add, map_smul, map_smul] at eM
      linear_combination (norm := module)
        c ^ 2 • eM - ((γ : ℂ) * E) • r2 - E ^ 2 • ey
    obtain ⟨n, hn⟩ := exists_natCast_root h₁ h₂ x0 (pow_ne_zero 4 c0) quad
    exact ⟨n, by linear_combination hn⟩
  · rintro ⟨n, hn⟩
    obtain ⟨u, u0, hu⟩ := exists_number_state (θ₁ := θ₁) (θ₂ := θ₂) h₁ h₂ hflux n
    rw [← ha, ← hb] at hu
    set x := ((γ : ℂ) * E) • u with hx
    set y := (E ^ 2 - c ^ 2 * (n + 1)) • u with hy
    set ψ : Fin 2 → torusStates p L₁ L₂ θ₁ θ₂ × torusStates p L₁ L₂ θ₁ θ₂ :=
      ![((c / E) • b x, x), (y, (c / E) • a y)] with hψ
    have p0 : ψ 0 = ((c / E) • b x, x) := rfl
    have p1 : ψ 1 = (y, (c / E) • a y) := rfl
    refine ⟨ψ, fun h => ?_, (two_layer_eqs ψ E).2 ?_⟩
    · have : x = 0 := congrArg Prod.snd (congrFun h 0)
      exact u0 ((smul_eq_zero.1 this).resolve_left (mul_ne_zero g0 hE))
    have abx : a (b x) = ((n : ℂ) + 1) • x := by
      rw [ab, hx, map_smul, map_smul, hu]
      module
    have bay : b (a y) = (n : ℂ) • y := by
      rw [hy, map_smul, map_smul, hu, smul_comm]
    have cE : E * (c / E) = c := mul_div_cancel₀ _ hE
    rw [← hc, ← ha, ← hb, p0, p1]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [smul_smul E, cE]
    · change c • a ((c / E) • b x) + (γ : ℂ) • y = E • x
      rw [map_smul, abx, hx, hy]
      match_scalars
      field_simp
      ring
    · change c • b ((c / E) • a y) + (γ : ℂ) • x = E • y
      rw [map_smul, bay, hx, hy]
      match_scalars
      field_simp
      linear_combination (-1 : ℂ) * hn
    · change c • a y = E • (c / E) • a y
      rw [smul_smul, cE]

/-- The two solutions of the equation of a level. -/
theorem two_layer_sq_eq_iff (c γ X : ℝ) (n : ℕ) :
    X ^ 2 - (γ ^ 2 + (2 * n + 1) * c ^ 2) * X + c ^ 4 * n * (n + 1) = 0 ↔
      X = (γ ^ 2 + (2 * n + 1) * c ^ 2
          - √(γ ^ 4 + 2 * (2 * n + 1) * c ^ 2 * γ ^ 2 + c ^ 4)) / 2
        ∨ X = (γ ^ 2 + (2 * n + 1) * c ^ 2
          + √(γ ^ 4 + 2 * (2 * n + 1) * c ^ 2 * γ ^ 2 + c ^ 4)) / 2 := by
  set D := γ ^ 4 + 2 * (2 * n + 1) * c ^ 2 * γ ^ 2 + c ^ 4 with hD
  have D0 : 0 ≤ D := by positivity
  have s := Real.sq_sqrt D0
  have key : X ^ 2 - (γ ^ 2 + (2 * n + 1) * c ^ 2) * X + c ^ 4 * n * (n + 1)
      = (X - (γ ^ 2 + (2 * n + 1) * c ^ 2 - √D) / 2)
        * (X - (γ ^ 2 + (2 * n + 1) * c ^ 2 + √D) / 2) := by
    linear_combination (1 / 4 : ℝ) * s + (1 / 4 : ℝ) * hD
  rw [key, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **The lower levels** `E² = (γ² + (2n+1)c² - √…)/2` lie between `c⁴n(n+1)/(γ² + (2n+1)c²)` and
`c⁴n(n+1)/γ²`. -/
theorem two_layer_lower_bounds (c : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (n : ℕ) :
    let X := (γ ^ 2 + (2 * n + 1) * c ^ 2
      - √(γ ^ 4 + 2 * (2 * n + 1) * c ^ 2 * γ ^ 2 + c ^ 4)) / 2
    c ^ 4 * n * (n + 1) / (γ ^ 2 + (2 * n + 1) * c ^ 2) ≤ X ∧ X ≤ c ^ 4 * n * (n + 1) / γ ^ 2 := by
  intro X
  set D := γ ^ 4 + 2 * (2 * n + 1) * c ^ 2 * γ ^ 2 + c ^ 4 with hD
  set S := γ ^ 2 + (2 * n + 1) * c ^ 2 with hS
  have D0 : 0 ≤ D := by positivity
  have s := Real.sq_sqrt D0
  have g : 0 < γ ^ 2 := by positivity
  have S0 : 0 < S := by positivity
  have low : γ ^ 2 ≤ √D := by
    refine Real.le_sqrt_of_sq_le ?_
    have : 0 ≤ 2 * (2 * n + 1) * c ^ 2 * γ ^ 2 + c ^ 4 := by positivity
    linear_combination this
  have SD : S ^ 2 - D = 4 * (c ^ 4 * n * (n + 1)) := by
    rw [hS, hD]
    ring
  have up : √D ≤ S := by
    rw [Real.sqrt_le_left S0.le]
    have : 0 ≤ c ^ 4 * n * (n + 1) := by positivity
    linarith
  have X0 : 0 ≤ X := div_nonneg (sub_nonneg.2 up) two_pos.le
  have prod : X * ((S + √D) / 2) = c ^ 4 * n * (n + 1) := by
    change (S - √D) / 2 * ((S + √D) / 2) = _
    linear_combination (1 / 4 : ℝ) * SD - (1 / 4 : ℝ) * s
  have big : γ ^ 2 ≤ (S + √D) / 2 := by
    have : γ ^ 2 ≤ S := le_add_of_nonneg_right (by positivity)
    linarith
  have small : (S + √D) / 2 ≤ S := by linarith
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ S0, ← prod]
    exact mul_le_mul_of_nonneg_left small X0
  · rw [le_div_iff₀ g, ← prod]
    exact mul_le_mul_of_nonneg_left big X0

end PhysicsMath.CondensedMatter.GrapheneLayers
