module

public import PhysicsMath.QuantumMechanics.Composite.Basic
public import PhysicsMath.QuantumMechanics.Foundations.Examples.SpinHalf

/-!
# No information without disturbance

An eavesdropper couples a system with a probe by a linear isometry `U : H → H ⊗ K` (the probe is
part of `K`; this is `ψ ⊗ e ↦ U' (ψ ⊗ e)` for a unitary operator `U'` and a fixed state `e` of the
probe). If `U` leaves two states that are not orthogonal undisturbed, `U ψ = ψ ⊗ a` and
`U φ = φ ⊗ b`, then `a = b`: the probe is in the same state, and so it is for every superposition of
the two. In particular an attack that leaves the states `|0⟩`, `|1⟩` and `|+⟩` of the key
distribution of Bennett and Brassard unchanged learns nothing.

## Physical assumptions
None beyond the postulates of quantum mechanics and the composition postulate. That the attack is
an isometry on each system separately is an input that describes the eavesdropper.

## Main results
- `probe_eq_of_inner_ne_zero`: the probe states of two undisturbed non-orthogonal states agree
- `apply_eq_tmul_of_mem_span`: every superposition of the two leaves the probe in that state
- `no_information_without_disturbance_bb84`: the attack on the states `|0⟩`, `|1⟩`, `|+⟩` learns
  nothing

## Not covered
Attacks that act on several systems at once, and the relation between a small disturbance and a
small information.

## References
- C. H. Bennett, G. Brassard, N. D. Mermin, *Quantum cryptography without Bell's theorem*, Phys.
  Rev. Lett. 68, 557 (1992), doi 10.1103/PhysRevLett.68.557
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct

namespace PhysicsMath.QuantumMechanics.Cryptography

open Foundations Foundations.SpinHalf

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- **Two undisturbed states that are not orthogonal leave the probe in the same state.** -/
theorem probe_eq_of_inner_ne_zero (U : H →ₗᵢ[ℂ] H ⊗[ℂ] K) {ψ φ : State H} {a b : K}
    (hψ : U ψ.vec = ψ.vec ⊗ₜ[ℂ] a) (hφ : U φ.vec = φ.vec ⊗ₜ[ℂ] b)
    (h : ⟪ψ.vec, φ.vec⟫_ℂ ≠ 0) : a = b := by
  have ha : ‖a‖ = 1 := by
    have := U.norm_map ψ.vec
    rwa [hψ, TensorProduct.norm_tmul, ψ.norm_vec, one_mul] at this
  have hb : ‖b‖ = 1 := by
    have := U.norm_map φ.vec
    rwa [hφ, TensorProduct.norm_tmul, φ.norm_vec, one_mul] at this
  have hab : ⟪a, b⟫_ℂ = 1 := by
    have h1 := U.inner_map_map ψ.vec φ.vec
    rw [hψ, hφ] at h1
    have h2 : ⟪ψ.vec, φ.vec⟫_ℂ * ⟪a, b⟫_ℂ = ⟪ψ.vec, φ.vec⟫_ℂ * 1 := by
      rw [mul_one, ← TensorProduct.inner_tmul]
      exact h1
    exact mul_left_cancel₀ h h2
  exact (inner_eq_one_iff_of_norm_eq_one ha hb).mp hab

/-- If two states leave the probe in the same state, so does every superposition of them. -/
theorem apply_eq_tmul_of_mem_span (U : H →ₗᵢ[ℂ] H ⊗[ℂ] K) {ψ φ χ : H} {a : K}
    (hψ : U ψ = ψ ⊗ₜ[ℂ] a) (hφ : U φ = φ ⊗ₜ[ℂ] a) (hχ : χ ∈ Submodule.span ℂ {ψ, φ}) :
    U χ = χ ⊗ₜ[ℂ] a := by
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hχ
  rw [map_add, map_smul, map_smul, hψ, hφ, TensorProduct.add_tmul, TensorProduct.smul_tmul',
    TensorProduct.smul_tmul']

/-- **No information without disturbance**: if an attack leaves two non-orthogonal states
undisturbed, every superposition of them is undisturbed and leaves the probe in one and the same
state. For two states of a qubit that are not equal up to a phase these are all states. -/
theorem no_information_without_disturbance (U : H →ₗᵢ[ℂ] H ⊗[ℂ] K) {ψ φ : State H} {a b : K}
    (hψ : U ψ.vec = ψ.vec ⊗ₜ[ℂ] a) (hφ : U φ.vec = φ.vec ⊗ₜ[ℂ] b)
    (h : ⟪ψ.vec, φ.vec⟫_ℂ ≠ 0) {χ : H} (hχ : χ ∈ Submodule.span ℂ {ψ.vec, φ.vec}) :
    U χ = χ ⊗ₜ[ℂ] a := by
  obtain rfl := probe_eq_of_inner_ne_zero U hψ hφ h
  exact apply_eq_tmul_of_mem_span U hψ hφ hχ

/-- **An attack on the key distribution of Bennett and Brassard that causes no disturbance learns
nothing**: if the states `|0⟩`, `|1⟩` and `|+⟩` are left unchanged, the probe is left in the same
state for every input. -/
theorem no_information_without_disturbance_bb84 (U : Spinor →ₗᵢ[ℂ] Spinor ⊗[ℂ] K)
    {a₀ a₁ a₂ : K} (h0 : U !₂[1, 0] = !₂[1, 0] ⊗ₜ[ℂ] a₀) (h1 : U !₂[0, 1] = !₂[0, 1] ⊗ₜ[ℂ] a₁)
    (hplus : U !₂[(√2 : ℂ)⁻¹, (√2 : ℂ)⁻¹]
      = !₂[(√2 : ℂ)⁻¹, (√2 : ℂ)⁻¹] ⊗ₜ[ℂ] a₂) :
    ∀ χ : Spinor, U χ = χ ⊗ₜ[ℂ] a₀ := by
  have hs : (√2 : ℂ)⁻¹ ≠ 0 := by simp
  let zero : State Spinor := spinUp
  let one : State Spinor := ⟨!₂[0, 1], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩
  let plus : State Spinor := ⟨!₂[(√2 : ℂ)⁻¹, (√2 : ℂ)⁻¹], by
    have h : ‖(√2 : ℂ)⁻¹‖ ^ 2 = 2⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
        Real.sq_sqrt two_pos.le]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h]
    norm_num⟩
  have h02 : ⟪zero.vec, plus.vec⟫_ℂ ≠ 0 := by
    change ⟪(!₂[1, 0] : Spinor), !₂[(√2 : ℂ)⁻¹, (√2 : ℂ)⁻¹]⟫_ℂ ≠ 0
    rw [inner_spinor]
    simp [hs]
  have h12 : ⟪one.vec, plus.vec⟫_ℂ ≠ 0 := by
    change ⟪(!₂[0, 1] : Spinor), !₂[(√2 : ℂ)⁻¹, (√2 : ℂ)⁻¹]⟫_ℂ ≠ 0
    rw [inner_spinor]
    simp [hs]
  have e02 : a₀ = a₂ := probe_eq_of_inner_ne_zero U (ψ := zero) (φ := plus) h0 hplus h02
  have e12 : a₁ = a₂ := probe_eq_of_inner_ne_zero U (ψ := one) (φ := plus) h1 hplus h12
  rw [e12, ← e02] at h1
  intro χ
  refine apply_eq_tmul_of_mem_span U h0 h1 (Submodule.mem_span_pair.mpr ⟨χ 0, χ 1, ?_⟩)
  ext i
  fin_cases i <;> simp

end PhysicsMath.QuantumMechanics.Cryptography
