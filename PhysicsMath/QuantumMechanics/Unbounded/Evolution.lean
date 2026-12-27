module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import PhysicsMath.QuantumMechanics.Unbounded.Postulates

/-!
# Consequences of the Schrödinger equation with an unbounded Hamiltonian

Only the symmetry of the Hamiltonian is used.

## Main results
- `IsUnboundedSchrodingerEvolution.inner_eq`: the inner product of two solutions is constant
- `IsUnboundedSchrodingerEvolution.norm_eq`: conservation of the norm
- `IsUnboundedSchrodingerEvolution.unique`: a solution is determined by its value at one time
- `IsUnboundedSchrodingerEvolution.expectation_energy_eq`, `norm_hamiltonian_eq`: conservation of
  `⟨H⟩` and of `⟨H²⟩ = ‖Hψ‖²`

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I, §VIII.4
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Unbounded.IsUnboundedSchrodingerEvolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ħ : ℝ} {Ham : UnboundedObservable H} {ψ φ : ℝ → H}

/-- The derivative of a solution is `-(i/ħ) H ψ`. -/
theorem hasDerivAt (h : IsUnboundedSchrodingerEvolution ħ Ham ψ) (t : ℝ) :
    HasDerivAt ψ ((Complex.I * ħ)⁻¹ • Ham.1 ⟨ψ t, h.mem_domain t⟩) t := by
  have hne : (Complex.I * ħ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h.hbar_pos.ne')
  rw [← h.schrodinger t, inv_smul_smul₀ hne]
  exact (h.differentiable t).hasDerivAt

/-- The inner product of two solutions of the same Schrödinger equation is constant in time. -/
theorem inner_eq (hψ : IsUnboundedSchrodingerEvolution ħ Ham ψ)
    (hφ : IsUnboundedSchrodingerEvolution ħ Ham φ) (t₁ t₂ : ℝ) :
    ⟪ψ t₁, φ t₁⟫_ℂ = ⟪ψ t₂, φ t₂⟫_ℂ := by
  have key : ∀ t, HasDerivAt (fun s => ⟪ψ s, φ s⟫_ℂ) 0 t := by
    intro t
    have h := (hψ.hasDerivAt t).inner ℂ (hφ.hasDerivAt t)
    have hsym := Ham.isSymmetricOp ⟨ψ t, hψ.mem_domain t⟩ ⟨φ t, hφ.mem_domain t⟩
    rw [inner_smul_left, inner_smul_right, hsym] at h
    have hc : (starRingEnd ℂ) (Complex.I * ħ)⁻¹ = -(Complex.I * ħ)⁻¹ := by
      rw [map_inv₀, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, inv_neg]
    rwa [hc, neg_mul, add_neg_cancel] at h
  exact is_const_of_deriv_eq_zero (fun t => (key t).differentiableAt) (fun t => (key t).deriv)
    t₁ t₂

/-- **Conservation of the norm**. -/
theorem norm_eq (h : IsUnboundedSchrodingerEvolution ħ Ham ψ) (t₁ t₂ : ℝ) : ‖ψ t₁‖ = ‖ψ t₂‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, h.inner_eq h t₁ t₂]

/-- A solution delayed or advanced by a fixed time is a solution. -/
theorem comp_add (h : IsUnboundedSchrodingerEvolution ħ Ham ψ) (s : ℝ) :
    IsUnboundedSchrodingerEvolution ħ Ham (fun t => ψ (t + s)) where
  hbar_pos := h.hbar_pos
  mem_domain t := h.mem_domain (t + s)
  differentiable t := ((h.hasDerivAt (t + s)).comp_add_const t s).differentiableAt
  schrodinger t := by
    rw [deriv_comp_add_const]
    exact h.schrodinger (t + s)

/-- The difference of two solutions is a solution. -/
theorem sub (hψ : IsUnboundedSchrodingerEvolution ħ Ham ψ)
    (hφ : IsUnboundedSchrodingerEvolution ħ Ham φ) :
    IsUnboundedSchrodingerEvolution ħ Ham (ψ - φ) where
  hbar_pos := hψ.hbar_pos
  mem_domain t := Ham.1.domain.sub_mem (hψ.mem_domain t) (hφ.mem_domain t)
  differentiable := hψ.differentiable.sub hφ.differentiable
  schrodinger t := by
    rw [deriv_sub (hψ.differentiable t) (hφ.differentiable t), smul_sub, hψ.schrodinger t,
      hφ.schrodinger t]
    exact (Ham.1.map_sub ⟨ψ t, hψ.mem_domain t⟩ ⟨φ t, hφ.mem_domain t⟩).symm

/-- **Uniqueness**: two solutions that agree at one time agree at all times. -/
theorem unique (hψ : IsUnboundedSchrodingerEvolution ħ Ham ψ)
    (hφ : IsUnboundedSchrodingerEvolution ħ Ham φ) {t₀ : ℝ} (h : ψ t₀ = φ t₀) : ψ = φ := by
  funext t
  have := (hψ.sub hφ).norm_eq t t₀
  rw [Pi.sub_apply, Pi.sub_apply, h, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at this
  exact this

/-- **Conservation of the energy**: the expectation value of the Hamiltonian is constant. -/
theorem expectation_energy_eq (h : IsUnboundedSchrodingerEvolution ħ Ham ψ) (t₁ t₂ : ℝ) :
    expectation Ham.1 ⟨ψ t₁, h.mem_domain t₁⟩ = expectation Ham.1 ⟨ψ t₂, h.mem_domain t₂⟩ := by
  have key : ∀ t, HasDerivAt (fun s => ⟪ψ (t + s), ψ t⟫_ℂ)
      ⟪(Complex.I * ħ)⁻¹ • Ham.1 ⟨ψ t, h.mem_domain t⟩, ψ t⟫_ℂ 0 := by
    intro t
    have h1 := HasDerivAt.comp_const_add t 0 (by rw [add_zero]; exact h.hasDerivAt t)
    simpa using h1.inner ℂ (hasDerivAt_const (0 : ℝ) (ψ t))
  have hfun : (fun s => ⟪ψ (t₁ + s), ψ t₁⟫_ℂ) = fun s => ⟪ψ (t₂ + s), ψ t₂⟫_ℂ := by
    funext s
    have := (h.comp_add s).inner_eq h t₁ t₂
    simpa only [add_comm s] using this
  have h12 := (key t₁).unique (hfun ▸ key t₂)
  rw [inner_smul_left, inner_smul_left] at h12
  have hne : (starRingEnd ℂ) (Complex.I * ħ)⁻¹ ≠ 0 := by
    rw [Ne, map_eq_zero, inv_eq_zero]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h.hbar_pos.ne')
  have h3 := mul_left_cancel₀ hne h12
  rw [expectation, expectation, ← inner_conj_symm, Complex.conj_re, h3, ← inner_conj_symm,
    Complex.conj_re]

/-- The norm of `H ψ`, and with it `⟨H²⟩`, is constant. -/
theorem norm_hamiltonian_eq (h : IsUnboundedSchrodingerEvolution ħ Ham ψ) (t₁ t₂ : ℝ) :
    ‖Ham.1 ⟨ψ t₁, h.mem_domain t₁⟩‖ = ‖Ham.1 ⟨ψ t₂, h.mem_domain t₂⟩‖ := by
  have hd : ∀ t, HasDerivAt (fun s => ψ (t + s))
      ((Complex.I * ħ)⁻¹ • Ham.1 ⟨ψ t, h.mem_domain t⟩) 0 := fun t =>
    HasDerivAt.comp_const_add t 0 (by rw [add_zero]; exact h.hasDerivAt t)
  have hn : ∀ s, ‖ψ (t₁ + s) - ψ t₁‖ = ‖ψ (t₂ + s) - ψ t₂‖ := by
    intro s
    have := ((h.comp_add s).sub h).norm_eq t₁ t₂
    simpa only [Pi.sub_apply, add_comm s] using this
  have hlim : ∀ t, Filter.Tendsto (fun s => ‖s⁻¹ • (ψ (t + s) - ψ t)‖) (nhdsWithin 0 {0}ᶜ)
      (nhds ‖(Complex.I * ħ)⁻¹ • Ham.1 ⟨ψ t, h.mem_domain t⟩‖) := by
    intro t
    have := (hd t).tendsto_slope_zero
    simp only [zero_add, add_zero] at this
    exact this.norm
  have heq : (fun s => ‖s⁻¹ • (ψ (t₁ + s) - ψ t₁)‖) = fun s => ‖s⁻¹ • (ψ (t₂ + s) - ψ t₂)‖ := by
    funext s
    rw [norm_smul, norm_smul, hn]
  have h12 := tendsto_nhds_unique (hlim t₁) (heq ▸ hlim t₂)
  rw [norm_smul, norm_smul] at h12
  refine mul_left_cancel₀ ?_ h12
  rw [Ne, norm_eq_zero, inv_eq_zero]
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h.hbar_pos.ne')

end PhysicsMath.QuantumMechanics.Unbounded.IsUnboundedSchrodingerEvolution
