module

public import Mathlib.Analysis.Calculus.FDeriv.Star
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.PartialDeriv
public import PhysicsMath.Mathematics.PeriodBoxDeriv
public import PhysicsMath.Mathematics.PeriodicBox

/-!
# Feynman's bound on the excitations of a Bose liquid

`N` particles of mass `m` in a periodic box of side `L` have the Hamiltonian
`H = -(ħ²/2m) Δ + V`. Let `Φ > 0` be a periodic solution of `HΦ = E₀Φ` (the ground state). For
every periodic `F`,

`⟨FΦ, (H - E₀) FΦ⟩ = (ħ²/2m) ∫ |∇F|² Φ²`.

Feynman's ansatz is the density wave `F = ∑_j e^{iQ·x_j}`, for which `|∇F|² = N Q²`: the energy of
`FΦ` above `E₀` is

`ħ²Q²/(2m S(Q))`, with the **structure factor** `S(Q) = ⟨|F|²⟩/N`.

If `Φ` does not change under common translations of the particles, `FΦ` has the total momentum
`ħQ` and is orthogonal to `Φ`. So the lowest energy of the states of momentum `ħQ` is at most
`ħ²Q²/(2m S(Q))`. The equation for `⟨FΦ, (H - E₀) FΦ⟩` with this `F` is also Placzek's sum rule:
the first moment of the density fluctuations is `ħ²Q²/2m` per particle, whatever the interaction.

## Physical assumptions (inputs and approximations)
- The particles are identical bosons; only the existence of a positive periodic ground state `Φ` is
  used. Its existence is a hypothesis of the theorems, not proved here.
- The potential `V` is arbitrary (the equation for `Φ` determines it).
No new postulate.

## Main definitions
- `manyBodyHamiltonian ħ m V`, `excitationForm`, `waveNormSq`
- `densityWave Q`, `structureFactor L Φ Q`
- `HasTotalMomentum Q Ψ`, `lowestExcitationEnergy`

## Main results
- `excitationForm_mul`: the ground state transformation
- `excitationForm_densityWave`: **Placzek's sum rule** for a positive ground state
- `feynman_energy`: the energy of Feynman's state is `ħ²Q²/(2m S(Q))`
- `densityWave_hasTotalMomentum`, `integral_densityWave_mul_sq`: momentum and orthogonality
- `lowestExcitationEnergy_le`: **Feynman's bound**

## Not covered
The existence of the ground state, the value of `S(Q)`, Feynman and Cohen's backflow.

## References
- R. P. Feynman, *Atomic Theory of the Two-Fluid Model of Liquid Helium*, Phys. Rev. **94**, 262
  (1954), doi 10.1103/PhysRev.94.262
- R. P. Feynman and M. Cohen, *Energy Spectrum of the Excitations in Liquid Helium*, Phys. Rev.
  **102**, 1189 (1956), doi 10.1103/PhysRev.102.1189
- G. Placzek, *The Scattering of Neutrons by Systems of Heavy Nuclei*, Phys. Rev. **86**, 377
  (1952), doi 10.1103/PhysRev.86.377
-/

@[expose] public section

open MeasureTheory Set Function PhysicsMath.Mathematics
open scoped ComplexConjugate Topology Matrix

namespace PhysicsMath.CondensedMatter.Superfluidity

/-- The configurations of `N` particles in space. -/
abbrev BoxConfiguration (N : ℕ) := Fin (N * 3) → ℝ

variable {N : ℕ} {ħ m L E₀ : ℝ} {V Φ : BoxConfiguration N → ℝ} {F Ψ : BoxConfiguration N → ℂ}
  {Q : Fin 3 → ℝ}

/-- The Laplacian `∑ᵢ ∂ᵢ²f` in all coordinates. -/
noncomputable def configurationLaplacian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : BoxConfiguration N → E) (x : BoxConfiguration N) : E :=
  ∑ i, partialDeriv i (partialDeriv i f) x

/-- The Hamiltonian `-(ħ²/2m) Δ + V`. -/
noncomputable def manyBodyHamiltonian (ħ m : ℝ) (V : BoxConfiguration N → ℝ)
    (Ψ : BoxConfiguration N → ℂ) (x : BoxConfiguration N) : ℂ :=
  -(ħ ^ 2 / (2 * m) : ℝ) * configurationLaplacian Ψ x + V x * Ψ x

/-- The quadratic form `⟨Ψ, (H - E₀)Ψ⟩` over the periodic box. -/
noncomputable def excitationForm (ħ m L E₀ : ℝ) (V : BoxConfiguration N → ℝ)
    (Ψ : BoxConfiguration N → ℂ) : ℂ :=
  ∫ x in periodBox (fun _ => L), conj (Ψ x) * (manyBodyHamiltonian ħ m V Ψ x - E₀ * Ψ x)

/-- `⟨Ψ, Ψ⟩` over the periodic box. -/
noncomputable def waveNormSq (L : ℝ) (Ψ : BoxConfiguration N → ℂ) : ℝ :=
  ∫ x in periodBox (fun _ => L), ‖Ψ x‖ ^ 2

/-- `Φ` is a positive periodic solution of `HΦ = E₀Φ`. -/
structure IsPositiveGroundState (ħ m L E₀ : ℝ) (V Φ : BoxConfiguration N → ℝ) : Prop where
  /-- `Φ` is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 Φ
  /-- `Φ` is periodic with the period `L` in every coordinate. -/
  periodic : IsBoxPeriodic (fun _ => L) Φ
  /-- `Φ` is positive. -/
  pos : ∀ x, 0 < Φ x
  /-- The stationary Schrödinger equation. -/
  schrodinger : ∀ x, -(ħ ^ 2 / (2 * m)) * configurationLaplacian Φ x + V x * Φ x = E₀ * Φ x

/-! ### The ground state transformation -/

private theorem isBoxPeriodic_partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : BoxConfiguration N → E} (h : IsBoxPeriodic (fun _ => L) f) (i : Fin (N * 3)) :
    IsBoxPeriodic (fun _ => L) (partialDeriv i f) :=
  fun j => periodic_partialDeriv (h j) i

private theorem contDiff_ofReal_comp (hΦ : ContDiff ℝ 2 Φ) :
    ContDiff ℝ 2 fun x => (Φ x : ℂ) :=
  Complex.ofRealCLM.contDiff.comp hΦ

private theorem partialDeriv_ofReal_comp (hΦ : Differentiable ℝ Φ) (i : Fin (N * 3))
    (x : BoxConfiguration N) :
    partialDeriv i (fun y => (Φ y : ℂ)) x = ((partialDeriv i Φ x : ℝ) : ℂ) :=
  partialDeriv_clm_comp Complex.ofRealCLM (hΦ x) i

private theorem partialDeriv_mul' {f g : BoxConfiguration N → ℂ} {x : BoxConfiguration N}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin (N * 3)) :
    partialDeriv i (fun y => f y * g y) x
      = partialDeriv i f x * g x + f x * partialDeriv i g x := by
  simp only [partialDeriv, fderiv_fun_mul hf hg, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private theorem partialDeriv_conj {f : BoxConfiguration N → ℂ} {x : BoxConfiguration N}
    (hf : DifferentiableAt ℝ f x) (i : Fin (N * 3)) :
    partialDeriv i (fun y => conj (f y)) x = conj (partialDeriv i f x) :=
  partialDeriv_clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) hf i

/-- The Laplacian of a product. -/
private theorem configurationLaplacian_mul {f g : BoxConfiguration N → ℂ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : BoxConfiguration N) :
    configurationLaplacian (fun y => f y * g y) x
      = configurationLaplacian f x * g x
        + 2 * ∑ i, partialDeriv i f x * partialDeriv i g x
        + f x * configurationLaplacian g x := by
  have hf1 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hg1 : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hf2 : ∀ i, Differentiable ℝ (partialDeriv i f) := fun i =>
    (contDiff_partialDeriv (n := 1) hf).differentiable one_ne_zero
  have hg2 : ∀ i, Differentiable ℝ (partialDeriv i g) := fun i =>
    (contDiff_partialDeriv (n := 1) hg).differentiable one_ne_zero
  simp only [configurationLaplacian, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : partialDeriv i (fun y => f y * g y)
      = fun y => partialDeriv i f y * g y + f y * partialDeriv i g y :=
    funext fun y => partialDeriv_mul' (hf1 y) (hg1 y) i
  rw [h, partialDeriv_add ((hf2 i x).fun_mul (hg1 x)) ((hf1 x).fun_mul (hg2 i x)),
    partialDeriv_mul' (hf2 i x) (hg1 x), partialDeriv_mul' (hf1 x) (hg2 i x)]
  ring

/-- **The ground state transformation**: `⟨FΦ, (H - E₀) FΦ⟩ = (ħ²/2m) ∫ |∇F|² Φ²`. -/
theorem excitationForm_mul (hL : 0 < L) (h : IsPositiveGroundState ħ m L E₀ V Φ)
    (hF : ContDiff ℝ 2 F) (hFp : IsBoxPeriodic (fun _ => L) F) :
    excitationForm ħ m L E₀ V (fun x => F x * Φ x)
      = (ħ ^ 2 / (2 * m) * ∫ x in periodBox (fun _ => L),
          (∑ i, ‖partialDeriv i F x‖ ^ 2) * Φ x ^ 2 : ℝ) := by
  set φ : BoxConfiguration N → ℂ := fun x => (Φ x : ℂ) with hφ
  have hφ2 : ContDiff ℝ 2 φ := contDiff_ofReal_comp h.contDiff
  have hΦ1 : Differentiable ℝ Φ := h.contDiff.differentiable two_ne_zero
  have hF1 : Differentiable ℝ F := hF.differentiable two_ne_zero
  have hφ1 : Differentiable ℝ φ := hφ2.differentiable two_ne_zero
  have hFd : ∀ i, ContDiff ℝ 1 (partialDeriv i F) := fun i => contDiff_partialDeriv hF
  set g : Fin (N * 3) → BoxConfiguration N → ℂ :=
    fun i x => conj (F x) * (φ x * φ x * partialDeriv i F x) with hg
  have hg1 : ∀ i, ContDiff ℝ 1 (g i) := fun i =>
    (Complex.conjCLE.contDiff.comp (hF.of_le one_le_two)).mul
      (((hφ2.of_le one_le_two).mul (hφ2.of_le one_le_two)).mul (hFd i))
  have hgp : ∀ i, IsBoxPeriodic (fun _ => L) (g i) := by
    intro i j x
    simp only [hg, hφ, hFp j x, h.periodic j x, isBoxPeriodic_partialDeriv hFp i j x]
  -- the integrand is a divergence and the square of the gradient
  have hpt : ∀ x, conj (F x * φ x)
        * (manyBodyHamiltonian ħ m V (fun x => F x * φ x) x - E₀ * (F x * φ x))
      = -(ħ ^ 2 / (2 * m) : ℝ) * ∑ i, partialDeriv i (g i) x
        + (ħ ^ 2 / (2 * m) * ((∑ i, ‖partialDeriv i F x‖ ^ 2) * Φ x ^ 2) : ℝ) := by
    intro x
    have hdiv : ∑ i, partialDeriv i (g i) x
        = ((∑ i, ‖partialDeriv i F x‖ ^ 2) * Φ x ^ 2 : ℝ)
          + conj (F x) * φ x * (configurationLaplacian F x * φ x
            + 2 * ∑ i, partialDeriv i F x * partialDeriv i φ x) := by
      simp only [configurationLaplacian, Finset.sum_mul, Finset.mul_sum, Complex.ofReal_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd := (hFd i).differentiable one_ne_zero x
      have h2 : DifferentiableAt ℝ (fun y => φ y * φ y * partialDeriv i F y) x :=
        ((hφ1 x).mul (hφ1 x)).mul hd
      have hc : DifferentiableAt ℝ (fun y => conj (F y)) x :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x (hF1 x)
      rw [hg, partialDeriv_mul' hc h2, partialDeriv_conj (hF1 x),
        partialDeriv_mul' ((hφ1 x).fun_mul (hφ1 x)) hd, partialDeriv_mul' (hφ1 x) (hφ1 x),
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.conj_mul']
      simp only [hφ]
      ring
    have hlap : configurationLaplacian φ x = ((configurationLaplacian Φ x : ℝ) : ℂ) := by
      simp only [configurationLaplacian, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : partialDeriv i φ = fun y => ((partialDeriv i Φ y : ℝ) : ℂ) :=
        funext fun y => partialDeriv_ofReal_comp hΦ1 i y
      rw [e]
      exact partialDeriv_ofReal_comp
        ((contDiff_partialDeriv (n := 1) h.contDiff).differentiable one_ne_zero) i x
    have hS : -((ħ ^ 2 / (2 * m) : ℝ) : ℂ) * configurationLaplacian φ x + V x * φ x
        = E₀ * φ x := by
      have hc := congrArg (fun r : ℝ => (r : ℂ)) (h.schrodinger x)
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg] at hc
      rw [hlap, hφ]
      simpa only [Complex.ofReal_mul, Complex.ofReal_neg] using hc
    have hconj : conj (φ x) = φ x := Complex.conj_ofReal _
    rw [manyBodyHamiltonian, configurationLaplacian_mul hF hφ2, hdiv, map_mul, hconj,
      Complex.ofReal_mul _ (_ * _)]
    linear_combination conj (F x) * φ x * F x * hS
  have hint : ∀ i, IntegrableOn (partialDeriv i (g i)) (periodBox fun _ => L) := fun i =>
    integrableOn_periodBox (continuous_partialDeriv (hg1 i))
  have hzero : ∀ i, ∫ x in periodBox (fun _ => L), partialDeriv i (g i) x = 0 := fun i =>
    setIntegral_periodBox_fderiv (fun _ => hL) (hg1 i) (hgp i) (Pi.single i 1)
  have hD : Continuous fun x => (∑ i, ‖partialDeriv i F x‖ ^ 2) * Φ x ^ 2 :=
    (continuous_finsetSum _ fun i _ => (hFd i).continuous.norm.pow 2).mul
      (h.contDiff.continuous.pow 2)
  rw [excitationForm, integral_congr_ae (ae_of_all _ hpt), integral_add, integral_const_mul,
    integral_finsetSum _ fun i _ => hint i, Finset.sum_eq_zero fun i _ => hzero i, mul_zero,
    zero_add, integral_complex_ofReal, integral_const_mul]
  · exact (integrable_finsetSum _ fun i _ => hint i).const_mul _
  · exact (integrableOn_periodBox (hD.const_mul _)).ofReal

/-- The energy above `E₀` is not negative: `Φ` is a ground state. -/
theorem excitationForm_re_nonneg (hm : 0 ≤ m) (hL : 0 < L)
    (h : IsPositiveGroundState ħ m L E₀ V Φ) (hΨ : ContDiff ℝ 2 Ψ)
    (hΨp : IsBoxPeriodic (fun _ => L) Ψ) : 0 ≤ (excitationForm ħ m L E₀ V Ψ).re := by
  set F : BoxConfiguration N → ℂ := fun x => Ψ x * ((Φ x)⁻¹ : ℝ) with hF
  have hF2 : ContDiff ℝ 2 F :=
    hΨ.mul (Complex.ofRealCLM.contDiff.comp (h.contDiff.inv fun x => (h.pos x).ne'))
  have hFp : IsBoxPeriodic (fun _ => L) F := by
    intro j x
    simp only [hF, hΨp j x, h.periodic j x]
  have e : Ψ = fun x => F x * Φ x := by
    funext x
    rw [hF, mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (h.pos x).ne', Complex.ofReal_one,
      mul_one]
  rw [e, excitationForm_mul hL h hF2 hFp, Complex.ofReal_re]
  exact mul_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hm))
    (integral_nonneg fun x => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (sq_nonneg _))

/-! ### Feynman's state -/

/-- The position of the particle `j`. -/
def particlePosition (x : BoxConfiguration N) (j : Fin N) : Fin 3 → ℝ :=
  fun k => x (finProdFinEquiv (j, k))

/-- All particles moved by the same vector `a`. -/
def commonShift (N : ℕ) (a : Fin 3 → ℝ) : BoxConfiguration N :=
  fun i => a (finProdFinEquiv.symm i).2

/-- **The density wave** `F = ∑_j e^{iQ·x_j}`. -/
noncomputable def densityWave (Q : Fin 3 → ℝ) (x : BoxConfiguration N) : ℂ :=
  ∑ j, Complex.exp ((Q ⬝ᵥ particlePosition x j : ℝ) * Complex.I)

/-- **The structure factor** `S(Q) = ⟨|∑_j e^{iQ·x_j}|²⟩/N` in the state `Φ`. -/
noncomputable def structureFactor (L : ℝ) (Φ : BoxConfiguration N → ℝ) (Q : Fin 3 → ℝ) : ℝ :=
  (∫ x in periodBox (fun _ => L), ‖densityWave Q x‖ ^ 2 * Φ x ^ 2)
    / (N * ∫ x in periodBox (fun _ => L), Φ x ^ 2)

/-- `Q` belongs to the dual lattice of the box: `Q_k L ∈ 2πℤ`. -/
def IsBoxMomentum (L : ℝ) (Q : Fin 3 → ℝ) : Prop := ∀ k, ∃ n : ℤ, Q k * L = n * (2 * Real.pi)

private noncomputable def phaseCLM (Q : Fin 3 → ℝ) (j : Fin N) : BoxConfiguration N →L[ℝ] ℝ :=
  ∑ k, Q k • ContinuousLinearMap.proj (finProdFinEquiv (j, k))

private theorem phaseCLM_apply (Q : Fin 3 → ℝ) (j : Fin N) (x : BoxConfiguration N) :
    phaseCLM Q j x = Q ⬝ᵥ particlePosition x j := by
  simp only [phaseCLM, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  rfl

private theorem densityWave_eq (Q : Fin 3 → ℝ) :
    densityWave (N := N) Q = fun x => ∑ j, Complex.exp ((phaseCLM Q j x : ℝ) * Complex.I) := by
  funext x
  simp only [densityWave, phaseCLM_apply]

theorem contDiff_densityWave (Q : Fin 3 → ℝ) : ContDiff ℝ 2 (densityWave (N := N) Q) := by
  rw [densityWave_eq]
  exact ContDiff.sum fun j _ =>
    ((Complex.ofRealCLM.contDiff.comp (phaseCLM Q j).contDiff).mul contDiff_const).cexp

theorem densityWave_periodic (hQ : IsBoxMomentum L Q) :
    IsBoxPeriodic (fun _ => L) (densityWave (N := N) Q) := by
  intro i x
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨⟨j', k⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨n, hn⟩ := hQ k
  have h : particlePosition (x + Pi.single (finProdFinEquiv (j', k)) L) j
      = particlePosition x j + if j = j' then Pi.single k L else 0 := by
    funext k'
    simp only [particlePosition, Pi.add_apply, Pi.single_apply, finProdFinEquiv.injective.eq_iff,
      Prod.mk.injEq]
    split_ifs with h1 h2 h2 <;> simp_all
  rw [h, dotProduct_add]
  split_ifs with hj
  · rw [dotProduct_single, hn, Complex.ofReal_add, add_mul, Complex.exp_add]
    have e : Complex.exp (((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I n]
      congr 1
      push_cast
      ring
    rw [e, mul_one]
  · rw [dotProduct_zero, add_zero]

/-- `|∇F|² = N Q²` for the density wave. -/
theorem sum_norm_sq_partialDeriv_densityWave (Q : Fin 3 → ℝ) (x : BoxConfiguration N) :
    ∑ i, ‖partialDeriv i (densityWave (N := N) Q) x‖ ^ 2 = N * (Q ⬝ᵥ Q) := by
  have h : ∀ (j' : Fin N) (k : Fin 3), partialDeriv (finProdFinEquiv (j', k)) (densityWave Q) x
      = Complex.exp ((phaseCLM Q j' x : ℝ) * Complex.I) * (Q k * Complex.I) := by
    intro j' k
    have hd : HasFDerivAt (densityWave (N := N) Q)
        (∑ j, Complex.exp ((phaseCLM Q j x : ℝ) * Complex.I)
          • (Complex.I • Complex.ofRealCLM.comp (phaseCLM Q j))) x := by
      rw [densityWave_eq]
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have h1 := (Complex.ofRealCLM.comp (phaseCLM Q j)).hasFDerivAt (x := x)
      exact (h1.mul_const Complex.I).cexp
    have hs : ∀ j, phaseCLM Q j (Pi.single (finProdFinEquiv (j', k)) (1 : ℝ))
        = if j = j' then Q k else 0 := by
      intro j
      have e : particlePosition (Pi.single (finProdFinEquiv (j', k)) (1 : ℝ) : BoxConfiguration N) j
          = if j = j' then Pi.single k 1 else 0 := by
        funext k'
        simp only [particlePosition, Pi.single_apply, finProdFinEquiv.injective.eq_iff,
          Prod.mk.injEq]
        split_ifs with h1 h2 h2 <;> simp_all
      rw [phaseCLM_apply, e]
      split_ifs
      · rw [dotProduct_single, mul_one]
      · rw [dotProduct_zero]
    rw [partialDeriv, hd.fderiv]
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, hs, smul_eq_mul]
    rw [Finset.sum_eq_single j']
    · rw [ite_eq_left rfl, mul_comm Complex.I]
    · intro j _ hj
      rw [ite_eq_right hj, Complex.ofReal_zero, mul_zero, mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [h, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_I,
    one_mul, mul_one, Real.norm_eq_abs, sq_abs, dotProduct, ← sq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Placzek's sum rule** for a positive ground state: whatever the interaction,
`⟨FΦ, (H - E₀) FΦ⟩ = N (ħ²Q²/2m) ⟨Φ, Φ⟩` for the density wave `F`. -/
theorem excitationForm_densityWave (hL : 0 < L) (h : IsPositiveGroundState ħ m L E₀ V Φ)
    (hQ : IsBoxMomentum L Q) :
    excitationForm ħ m L E₀ V (fun x => densityWave Q x * Φ x)
      = (N * (ħ ^ 2 * (Q ⬝ᵥ Q) / (2 * m)) * ∫ x in periodBox (fun _ => L), Φ x ^ 2 : ℝ) := by
  rw [excitationForm_mul hL h (contDiff_densityWave Q) (densityWave_periodic hQ)]
  simp only [sum_norm_sq_partialDeriv_densityWave]
  rw [integral_const_mul]
  congr 1
  ring

private theorem integral_pos_of_periodBox (hL : 0 < L) {f : BoxConfiguration N → ℝ}
    (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x) (h : f 0 ≠ 0) :
    0 < ∫ x in periodBox (fun _ => L), f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ h0) (integrableOn_periodBox hf)]
  set U : Set (BoxConfiguration N) := support f ∩ univ.pi fun _ => Ioo 0 L with hU
  have hUo : IsOpen U :=
    hf.isOpen_support.inter (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
  have hUne : U.Nonempty := by
    have hcl : (0 : BoxConfiguration N) ∈ closure (univ.pi fun _ => Ioo 0 L) := by
      rw [closure_pi_set]
      intro i _
      rw [closure_Ioo hL.ne]
      exact ⟨le_rfl, hL.le⟩
    exact mem_closure_iff.1 hcl _ hf.isOpen_support h
  refine lt_of_lt_of_le (hUo.measure_pos volume hUne) (measure_mono ?_)
  exact inter_subset_inter_right _ (pi_mono fun _ _ => Ioo_subset_Ico_self)

/-- The norm of Feynman's state is `N S(Q) ⟨Φ, Φ⟩`, and it is not zero. -/
theorem waveNormSq_densityWave [NeZero N] (hL : 0 < L) (h : IsPositiveGroundState ħ m L E₀ V Φ)
    (Q : Fin 3 → ℝ) :
    waveNormSq L (fun x => densityWave Q x * Φ x)
        = N * structureFactor L Φ Q * ∫ x in periodBox (fun _ => L), Φ x ^ 2
      ∧ 0 < waveNormSq L (fun x => densityWave (N := N) Q x * Φ x) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hΦ : 0 < ∫ x in periodBox (fun _ => L), Φ x ^ 2 :=
    integral_pos_of_periodBox hL (h.contDiff.continuous.pow 2) (fun _ => sq_nonneg _)
      (pow_ne_zero 2 (h.pos 0).ne')
  have e : waveNormSq L (fun x => densityWave Q x * Φ x)
      = ∫ x in periodBox (fun _ => L), ‖densityWave Q x‖ ^ 2 * Φ x ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.pos x).le, mul_pow]
  refine ⟨?_, ?_⟩
  · rw [e, structureFactor]
    have := hΦ.ne'
    field_simp
  · rw [e]
    refine integral_pos_of_periodBox hL
      (((contDiff_densityWave Q).continuous.norm.pow 2).mul (h.contDiff.continuous.pow 2))
      (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
    have h0 : densityWave (N := N) Q 0 = N := by
      have hp : ∀ j : Fin N, particlePosition (0 : BoxConfiguration N) j = 0 := fun _ => rfl
      simp only [densityWave, hp, dotProduct_zero, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    rw [h0, Complex.norm_natCast]
    exact mul_ne_zero (pow_ne_zero 2 hN) (pow_ne_zero 2 (h.pos 0).ne')

/-- **The energy of Feynman's state** above `E₀` is `ħ²Q²/(2m S(Q))`. -/
theorem feynman_energy [NeZero N] (hL : 0 < L) (h : IsPositiveGroundState ħ m L E₀ V Φ)
    (hQ : IsBoxMomentum L Q) :
    (excitationForm ħ m L E₀ V (fun x => densityWave Q x * Φ x)).re
        / waveNormSq L (fun x => densityWave Q x * Φ x)
      = ħ ^ 2 * (Q ⬝ᵥ Q) / (2 * m * structureFactor L Φ Q) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  obtain ⟨e, hpos⟩ := waveNormSq_densityWave hL h Q
  rw [e] at hpos
  have hΦ : (∫ x in periodBox (fun _ => L), Φ x ^ 2) ≠ 0 :=
    right_ne_zero_of_mul hpos.ne'
  rw [excitationForm_densityWave hL h hQ, Complex.ofReal_re, e]
  field_simp

/-! ### Momentum and the variational principle -/

/-- `Ψ` has the total momentum `ħQ`: moving all particles by `a` multiplies it by `e^{iQ·a}`. -/
def HasTotalMomentum (Q : Fin 3 → ℝ) (Ψ : BoxConfiguration N → ℂ) : Prop :=
  ∀ a x, Ψ (x + commonShift N a) = Complex.exp ((Q ⬝ᵥ a : ℝ) * Complex.I) * Ψ x

/-- If the ground state does not change under common translations, Feynman's state has the total
momentum `ħQ`. -/
theorem densityWave_hasTotalMomentum (hΦ : ∀ a x, Φ (x + commonShift N a) = Φ x)
    (Q : Fin 3 → ℝ) : HasTotalMomentum Q fun x => densityWave Q x * Φ x := by
  intro a x
  have hp : ∀ j, particlePosition (x + commonShift N a) j = particlePosition x j + a := by
    intro j
    funext k
    simp only [particlePosition, commonShift, Pi.add_apply, Equiv.symm_apply_apply]
  have h : densityWave Q (x + commonShift N a)
      = Complex.exp ((Q ⬝ᵥ a : ℝ) * Complex.I) * densityWave Q x := by
    rw [densityWave, densityWave, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hp, dotProduct_add, Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm]
  simp only [h, hΦ, mul_assoc]

/-- A state of non-zero total momentum is orthogonal to a translation invariant one; in
particular `⟨Φ, FΦ⟩ = 0`. -/
theorem integral_densityWave_mul_sq (hL : 0 < L) (hΦp : IsBoxPeriodic (fun _ => L) Φ)
    (hΦ : ∀ a x, Φ (x + commonShift N a) = Φ x) (hQ : IsBoxMomentum L Q) (hQ0 : Q ≠ 0) :
    ∫ x in periodBox (fun _ => L), densityWave Q x * (Φ x : ℂ) ^ 2 = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hQ0
  set a : Fin 3 → ℝ := Pi.single k (Real.pi / Q k) with ha
  set f : BoxConfiguration N → ℂ := fun x => densityWave Q x * (Φ x : ℂ) ^ 2 with hf
  have hfp : IsBoxPeriodic (fun _ => L) f := by
    intro i x
    simp only [hf, densityWave_periodic hQ i x, hΦp i x]
  have hshift : ∀ x, f (x + commonShift N a) = -f x := by
    intro x
    have h := densityWave_hasTotalMomentum (Φ := fun _ : BoxConfiguration N => (1 : ℝ))
      (fun _ _ => rfl) Q a x
    simp only [Complex.ofReal_one, mul_one] at h
    have e : Q ⬝ᵥ a = Real.pi := by
      rw [ha, dotProduct_single, mul_div_cancel₀ _ (show Q k ≠ 0 from hk)]
    rw [e, Complex.exp_pi_mul_I, neg_one_mul] at h
    simp only [hf, h, hΦ, neg_mul]
  have h := setIntegral_periodBox_add (fun _ => hL) hfp (commonShift N a)
  simp only [hshift, integral_neg] at h
  exact CharZero.neg_eq_self_iff.1 h

/-- The **lowest energy** above `E₀` of the states of total momentum `ħQ`: the infimum of the
Rayleigh quotient `⟨Ψ, (H - E₀)Ψ⟩/⟨Ψ, Ψ⟩` over twice differentiable periodic `Ψ` of that
momentum. -/
noncomputable def lowestExcitationEnergy (ħ m L E₀ : ℝ) (V : BoxConfiguration N → ℝ)
    (Q : Fin 3 → ℝ) : ℝ :=
  sInf {r | ∃ Ψ : BoxConfiguration N → ℂ, ContDiff ℝ 2 Ψ ∧ IsBoxPeriodic (fun _ => L) Ψ
    ∧ HasTotalMomentum Q Ψ ∧ 0 < waveNormSq L Ψ
    ∧ r = (excitationForm ħ m L E₀ V Ψ).re / waveNormSq L Ψ}

/-- **Feynman's bound**: the lowest energy of the states of total momentum `ħQ` is at most
`ħ²Q²/(2m S(Q))`. -/
theorem lowestExcitationEnergy_le [NeZero N] (hm : 0 ≤ m) (hL : 0 < L)
    (h : IsPositiveGroundState ħ m L E₀ V Φ) (hΦ : ∀ a x, Φ (x + commonShift N a) = Φ x)
    (hQ : IsBoxMomentum L Q) :
    lowestExcitationEnergy ħ m L E₀ V Q
      ≤ ħ ^ 2 * (Q ⬝ᵥ Q) / (2 * m * structureFactor L Φ Q) := by
  refine csInf_le ⟨0, ?_⟩ ?_
  · rintro r ⟨Ψ, h1, h2, -, h4, rfl⟩
    exact div_nonneg (excitationForm_re_nonneg hm hL h h1 h2) h4.le
  refine ⟨fun x => densityWave Q x * Φ x, ?_, ?_, densityWave_hasTotalMomentum hΦ Q,
    (waveNormSq_densityWave hL h Q).2, (feynman_energy hL h hQ).symm⟩
  · exact (contDiff_densityWave Q).mul (contDiff_ofReal_comp h.contDiff)
  · intro i x
    simp only [densityWave_periodic hQ i x, h.periodic i x]

end PhysicsMath.CondensedMatter.Superfluidity
