module

public import PhysicsMath.Mathematics.Dilation
public import PhysicsMath.QuantumMechanics.Hydrogen.Hamiltonian

/-!
# The virial theorem and the sign of the bound state energies

For every eigenvector `H ψ = E ψ` of the hydrogen Hamiltonian `⟨ψ, H₀ ψ⟩ = -E ‖ψ‖²` and
`⟨ψ, V ψ⟩ = 2 E ‖ψ‖²`: the mean potential energy is twice the energy, as for the time averages of a
classical bound orbit. Hence every eigenvalue is negative: there are no bound states with `E ≥ 0`.
The proof compares `ψ` with the dilated state `s^{3/2} ψ(s x)`, `s = r²`. It holds for every sign of
the coupling. The assumptions are those of `Hamiltonian.lean`.

## Main results
- `HydrogenAtom.virial_potential`, `virial_kinetic`: **the virial theorem**
- `HydrogenAtom.eigenvalue_neg`: **every eigenvalue is real and negative**

## References
- V. Fock, *Bemerkung zum Virialsatz*, Z. Phys. **63**, 855 (1930)
-/

@[expose] public section

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate Topology

namespace PhysicsMath.QuantumMechanics.Hydrogen

open Mathematics Unbounded

namespace HydrogenAtom

variable (o : HydrogenAtom)

/-- The potential under dilations: `V (D ψ) = r² D (V ψ)`, because `1/‖x‖` is homogeneous of degree
`-1`. -/
theorem potential_dilation {r : ℝ} (hr : r ≠ 0) (ψ : o.potential.domain) :
    ∃ h : dilation hr (ψ : L²(ℝ³)) ∈ o.potential.domain,
      o.potential ⟨_, h⟩ = ((r ^ 2 : ℝ) : ℂ) • dilation hr (o.potential ψ) := by
  have hq : QuasiMeasurePreserving (fun x : ℝ³ => r ^ 2 • x) volume volume := by
    refine ⟨(measurable_const_smul _).aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul _ (pow_ne_zero 2 hr)]
    exact Measure.smul_absolutelyContinuous
  have hae : (fun x => (o.coulombPotential x : ℂ) * dilation hr (ψ : L²(ℝ³)) x)
      =ᵐ[volume] ⇑(((r ^ 2 : ℝ) : ℂ) • dilation hr (o.potential ψ)) := by
    filter_upwards [dilation_ae hr (ψ : L²(ℝ³)), dilation_ae hr (o.potential ψ),
      hq.ae_eq_comp (o.potential_ae ψ),
      Lp.coeFn_smul ((r ^ 2 : ℝ) : ℂ) (dilation hr (o.potential ψ))] with x h1 h2 h3 h4
    simp only [Function.comp_apply] at h3
    have e : o.coulombPotential x = r ^ 2 * o.coulombPotential (r ^ 2 • x) := by
      rw [coulombPotential, coulombPotential, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
        mul_inv]
      field_simp
    rw [h4, Pi.smul_apply, h1, h2, h3, smul_eq_mul, e]
    push_cast
    ring
  have hmem : dilation hr (ψ : L²(ℝ³)) ∈ o.potential.domain :=
    (o.mem_domain_potential_iff _).mpr ((Lp.memLp _).ae_eq hae.symm)
  exact ⟨hmem, Lp.ext ((o.potential_ae ⟨_, hmem⟩).trans hae)⟩

/-- **The virial theorem**, potential energy: `⟨ψ, V ψ⟩ = 2 E ‖ψ‖²` for `H ψ = E ψ`. -/
theorem virial_potential (ψ : o.hamiltonian.1.domain) {E : ℝ}
    (hψ : o.hamiltonian.1 ψ = (E : ℂ) • (ψ : L²(ℝ³))) :
    ⟪(ψ : L²(ℝ³)), o.potential ⟨ψ, ψ.2.2⟩⟫_ℂ = ((2 * E * ‖(ψ : L²(ℝ³))‖ ^ 2 : ℝ) : ℂ) := by
  set u : L²(ℝ³) := (ψ : L²(ℝ³)) with hu
  set v := o.potential ⟨ψ, ψ.2.2⟩ with hv
  set k := o.kinetic ⟨ψ, ψ.2.1⟩ with hk
  have hkv : k + v = (E : ℂ) • u := hψ
  set ρ : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1) with hρ
  have hρ1 : ∀ n, 1 < ρ n := fun n => lt_add_of_pos_right _ (by positivity)
  have hρ0 : ∀ n, ρ n ≠ 0 := fun n => (one_pos.trans (hρ1 n)).ne'
  have hρlim : Tendsto ρ atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    rwa [add_zero] at h
  -- the identity for one dilation
  have key : ∀ n, (E : ℂ) * (1 + (ρ n : ℂ) ^ 2) * ⟪dilation (hρ0 n) u, u⟫_ℂ
      = (ρ n : ℂ) ^ 2 * ⟪dilation (hρ0 n) v, u⟫_ℂ := by
    intro n
    set r := ρ n with hr
    obtain ⟨hmk, hvk⟩ := negLaplacian_dilation o.kineticCoeff_pos.le (hρ0 n) ⟨_, ψ.2.1⟩
    obtain ⟨hmv, hvv⟩ := o.potential_dilation (hρ0 n) ⟨_, ψ.2.2⟩
    have hmem : dilation (hρ0 n) u ∈ o.hamiltonian.1.domain :=
      (o.mem_domain_hamiltonian_iff _).mpr hmk
    have hH : o.hamiltonian.1 ⟨_, hmem⟩
        = ((r ^ 4 : ℝ) : ℂ) • dilation (hρ0 n) k + ((r ^ 2 : ℝ) : ℂ) • dilation (hρ0 n) v :=
      congrArg₂ (· + ·) hvk hvv
    have hk' : dilation (hρ0 n) k = (E : ℂ) • dilation (hρ0 n) u - dilation (hρ0 n) v := by
      rw [eq_sub_iff_add_eq, ← map_add, hkv, map_smul]
    have hsym := o.hamiltonian.isSymmetricOp ⟨_, hmem⟩ ψ
    rw [hH, hψ, ← hu] at hsym
    change ⟪((r ^ 4 : ℝ) : ℂ) • dilation (hρ0 n) k + ((r ^ 2 : ℝ) : ℂ) • dilation (hρ0 n) v,
      u⟫_ℂ = ⟪dilation (hρ0 n) u, (E : ℂ) • u⟫_ℂ at hsym
    rw [hk', inner_add_left, inner_smul_left, inner_smul_left, inner_sub_left, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal] at hsym
    have hne : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by
      have h1 : r ^ 2 ≠ 1 := (one_lt_pow₀ (hρ1 n) two_ne_zero).ne'
      rw [sub_ne_zero]
      exact_mod_cast h1.symm
    refine mul_left_cancel₀ hne ?_
    push_cast at hsym
    linear_combination -hsym
  -- the limit `r → 1`
  have h1 := (tendsto_dilation hρlim hρ0 u).inner (𝕜 := ℂ) (tendsto_const_nhds (x := u))
  have h2 := (tendsto_dilation hρlim hρ0 v).inner (𝕜 := ℂ) (tendsto_const_nhds (x := u))
  have hρC : Tendsto (fun n => (ρ n : ℂ) ^ 2) atTop (𝓝 1) := by
    have h := ((Complex.continuous_ofReal.tendsto _).comp hρlim).pow 2
    rwa [Complex.ofReal_one, one_pow] at h
  have hL := ((hρC.const_add 1).const_mul (E : ℂ)).mul h1
  have hR := hρC.mul h2
  have e := tendsto_nhds_unique hL (hR.congr fun n => (key n).symm)
  rw [one_mul, inner_self_eq_norm_sq_to_K] at e
  have e' : ⟪v, u⟫_ℂ = ((2 * E * ‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← e]
    push_cast
    rw [← Complex.coe_algebraMap]
    ring
  rw [← inner_conj_symm, e', Complex.conj_ofReal]

/-- **The virial theorem**, kinetic energy: `⟨ψ, H₀ ψ⟩ = -E ‖ψ‖²` for `H ψ = E ψ`. -/
theorem virial_kinetic (ψ : o.hamiltonian.1.domain) {E : ℝ}
    (hψ : o.hamiltonian.1 ψ = (E : ℂ) • (ψ : L²(ℝ³))) :
    ⟪(ψ : L²(ℝ³)), o.kinetic ⟨ψ, ψ.2.1⟩⟫_ℂ = ((-E * ‖(ψ : L²(ℝ³))‖ ^ 2 : ℝ) : ℂ) := by
  have h : o.kinetic ⟨ψ, ψ.2.1⟩ + o.potential ⟨ψ, ψ.2.2⟩ = (E : ℂ) • (ψ : L²(ℝ³)) := hψ
  rw [eq_sub_of_add_eq h, inner_sub_right, inner_smul_right, o.virial_potential ψ hψ,
    inner_self_eq_norm_sq_to_K, ← Complex.coe_algebraMap]
  push_cast
  simp only [Complex.coe_algebraMap]
  ring

/-- **Every eigenvalue is real and negative**: the hydrogen atom has no bound states with energy
`≥ 0`. -/
theorem eigenvalue_neg {μ : ℂ} (h : IsEigenvalue o.hamiltonian.1 μ) : μ.im = 0 ∧ μ.re < 0 := by
  obtain ⟨ψ, h0, hψ⟩ := h
  have hreal : μ.im = 0 := by
    have h1 := inner_apply_eq_expectation o.hamiltonian.isSymmetricOp ψ
    rw [hψ, inner_smul_right, inner_self_eq_norm_sq_to_K, ← Complex.coe_algebraMap] at h1
    have h2 := congrArg Complex.im h1
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.im_mul_ofReal,
      Complex.ofReal_im] at h2
    exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))
  refine ⟨hreal, ?_⟩
  have hμ : μ = (μ.re : ℂ) := Complex.ext rfl (by rw [hreal, Complex.ofReal_im])
  have hk := o.virial_kinetic ψ (E := μ.re) (by rw [← hμ]; exact hψ)
  by_contra hE
  rw [not_lt] at hE
  refine h0 (eq_zero_of_re_inner_negLaplacian_nonpos o.kineticCoeff_pos ⟨_, ψ.2.1⟩ ?_)
  refine (congrArg Complex.re hk).trans_le ?_
  rw [Complex.ofReal_re, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg hE (sq_nonneg _))

end HydrogenAtom

end PhysicsMath.QuantumMechanics.Hydrogen
