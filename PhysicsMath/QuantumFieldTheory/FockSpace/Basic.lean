module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import PhysicsMath.Mathematics.ExpGram
public import PhysicsMath.Mathematics.GramIsometry

/-!
# Fock space

The Hilbert space of states of any number of identical bosons whose single-particle states form
the Hilbert space `𝓗`. The field theory uses `ħ = c = 1`.

It is constructed as the reproducing kernel Hilbert space of the positive kernel
`K(f, g) = e^{⟪f, g⟫}` on `𝓗`. Its kernel functions are the *exponential vectors* `e(f)`, with
`⟪e(f), e(g)⟫ = e^{⟪f, g⟫}`. This is the usual Fock space `⊕ₙ Symⁿ 𝓗`: there
`e(f) = ∑ₙ f^{⊗n} / √n!` has exactly these inner products, and the exponential vectors span a
dense subspace. An element `ψ` of the present space is the function `g ↦ ⟪e(g), ψ⟫` on `𝓗`,
which is the wave function of Bargmann (antiholomorphic in `g`).

## Physical assumptions
- None: this is the construction of a Hilbert space. That it describes bosons is a matter of
  interpretation.

## Main definitions
- `Fock 𝓗`: Fock space
- `expVec f`: the exponential vector `e(f)`
- `vacuum 𝓗`: the vacuum `Ω = e(0)`

## Main results
- `inner_expVec`: `⟪e(f), e(g)⟫ = e^{⟪f, g⟫}`
- `dense_span_expVec`: the exponential vectors are total
- `continuous_expVec`

## Not covered
Fermions (see `FermionicFock/`); the decomposition into spaces of `n` particles.

## References
- V. Fock, *Konfigurationsraum und zweite Quantelung*, Z. Phys. **75**, 622 (1932)
- I. E. Segal, *Tensor algebras over Hilbert spaces. I*, Trans. Am. Math. Soc. **81**, 106 (1956)
- V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform.
  Part I*, Commun. Pure Appl. Math. **14**, 187 (1961)
-/

@[expose] public section

open ContinuousLinearMap Submodule Set PhysicsMath.Mathematics
open scoped InnerProductSpace ComplexConjugate ComplexOrder Topology

namespace PhysicsMath.QuantumFieldTheory.FockSpace

variable (𝓗 : Type*) [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- The kernel `K(f, g) = e^{⟪f, g⟫}`, as a matrix of operators on `ℂ`. -/
noncomputable def fockKernel : Matrix 𝓗 𝓗 (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun f g => Complex.exp ⟪f, g⟫_ℂ • ContinuousLinearMap.id ℂ ℂ

/-- The kernel `e^{⟪f, g⟫}` is positive. -/
theorem posSemidef_fockKernel : (fockKernel 𝓗).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun w => ?_⟩
  · ext f g
    simp [fockKernel, star_eq_adjoint, ← Complex.exp_conj, inner_conj_symm]
  · have h := sum_exp_inner_nonneg w.support (fun f => f) w
    refine (Complex.nonneg_iff.1 h).1.trans_eq (congrArg Complex.re ?_)
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    simp [fockKernel, ← Complex.exp_conj, inner_conj_symm]
    ring

instance : Fact (fockKernel 𝓗).PosSemidef := ⟨posSemidef_fockKernel 𝓗⟩

/-- **Fock space** over the space `𝓗` of single-particle states: the reproducing kernel Hilbert
space of the kernel `e^{⟪f, g⟫}`. -/
abbrev Fock := RKHS.OfKernel (fockKernel 𝓗)

variable {𝓗}

/-- The **exponential vector** (coherent state, not normalized) `e(f)`. -/
noncomputable def expVec (f : 𝓗) : Fock 𝓗 := RKHS.kerFun (Fock 𝓗) f 1

/-- `⟪e(f), e(g)⟫ = e^{⟪f, g⟫}`. -/
@[simp]
theorem inner_expVec (f g : 𝓗) : ⟪expVec f, expVec g⟫_ℂ = Complex.exp ⟪f, g⟫_ℂ := by
  rw [expVec, expVec, RKHS.kerFun_inner, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]
  simp [fockKernel]

theorem norm_sq_expVec (f : 𝓗) : ‖expVec f‖ ^ 2 = Real.exp (‖f‖ ^ 2) := by
  rw [@norm_sq_eq_re_inner ℂ, inner_expVec, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem expVec_ne_zero (f : 𝓗) : expVec f ≠ 0 := by
  intro h
  have := inner_expVec f f
  rw [h, inner_zero_left] at this
  exact Complex.exp_ne_zero _ this.symm

variable (𝓗) in
/-- **The exponential vectors are total**: their span is dense in Fock space. -/
theorem dense_span_expVec : Dense (span ℂ (range (expVec (𝓗 := 𝓗))) : Set (Fock 𝓗)) := by
  rw [dense_iff_topologicalClosure_eq_top, eq_top_iff, ← RKHS.kerFun_dense (Fock 𝓗)]
  refine topologicalClosure_mono (span_le.2 ?_)
  rintro _ ⟨f, v, rfl⟩
  have : RKHS.kerFun (Fock 𝓗) f v = v • expVec f := by
    rw [expVec, ← map_smul, smul_eq_mul, mul_one]
  rw [this]
  exact smul_mem _ _ (subset_span (mem_range_self f))

/-- Two bounded operators on Fock space that agree on the exponential vectors are equal. -/
theorem ext_expVec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A B : Fock 𝓗 →L[ℂ] F} (h : ∀ f, A (expVec f) = B (expVec f)) : A = B :=
  ContinuousLinearMap.ext_on (dense_span_expVec 𝓗) (by
    rintro _ ⟨f, rfl⟩
    exact h f)

/-- Two unitary operators that agree on the exponential vectors are equal. -/
theorem ext_expVec_equiv {U V : Fock 𝓗 ≃ₗᵢ[ℂ] Fock 𝓗} (h : ∀ f, U (expVec f) = V (expVec f)) :
    U = V :=
  LinearIsometryEquiv.ext fun x => DFunLike.congr_fun
    (ext_expVec (A := U.toContinuousLinearEquiv.toContinuousLinearMap)
      (B := V.toContinuousLinearEquiv.toContinuousLinearMap) h) x

/-- `f ↦ e(f)` is continuous. -/
theorem continuous_expVec : Continuous (expVec (𝓗 := 𝓗)) := by
  refine continuous_iff_continuousAt.2 fun f => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h : ∀ g : 𝓗, ‖expVec g - expVec f‖
      = √(Real.exp (‖g‖ ^ 2) - 2 * (Complex.exp ⟪g, f⟫_ℂ).re + Real.exp (‖f‖ ^ 2)) := by
    intro g
    rw [← Real.sqrt_sq (norm_nonneg (expVec g - expVec f)), @norm_sub_sq ℂ, norm_sq_expVec,
      norm_sq_expVec, inner_expVec, RCLike.re_to_complex]
  simp only [h]
  have h0 : √(Real.exp (‖f‖ ^ 2) - 2 * (Complex.exp ⟪f, f⟫_ℂ).re + Real.exp (‖f‖ ^ 2)) = 0 := by
    rw [← h f, sub_self, norm_zero]
  rw [← h0]
  exact Continuous.tendsto (by fun_prop) f

variable (𝓗) in
/-- The **vacuum** `Ω = e(0)`: the state without particles. -/
noncomputable def vacuum : Fock 𝓗 := expVec 0

@[simp]
theorem norm_vacuum : ‖vacuum 𝓗‖ = 1 := by
  have h := norm_sq_expVec (0 : 𝓗)
  rw [norm_zero, zero_pow two_ne_zero, Real.exp_zero] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

@[simp]
theorem inner_vacuum_expVec (f : 𝓗) : ⟪vacuum 𝓗, expVec f⟫_ℂ = 1 := by
  simp [vacuum]

@[simp]
theorem inner_expVec_vacuum (f : 𝓗) : ⟪expVec f, vacuum 𝓗⟫_ℂ = 1 := by
  simp [vacuum]

end PhysicsMath.QuantumFieldTheory.FockSpace
