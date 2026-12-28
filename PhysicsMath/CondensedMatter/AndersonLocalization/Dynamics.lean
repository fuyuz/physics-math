module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhysicsMath.CondensedMatter.AndersonLocalization.Eigenfunctions
public import PhysicsMath.ParticlePhysics.FlavourMixing.Oscillation

/-!
# Dynamical localization: a disordered crystal does not let an electron move away

An electron starts at the site `y` and evolves with the Schrödinger equation. For strong disorder
(`q = D C/λ^s ≤ 1`) the probability `p_t(x)` to find it later at `x` satisfies

`E sup_t p_t(x) ≤ K q^{min (dist x y) (dist y x)}`,

uniformly in the size of the system. The expected value of the *largest* probability over all times
is exponentially small far from the start: the electron stays near `y` for ever. The same bound
holds for the modulus of the matrix elements of `e^{-itH/ħ}`, which is what is estimated.

## Physical assumptions
The postulates of quantum mechanics (`IsSchrodingerEvolution`, `IsBornDistribution`). The model is
that of `Basic`, with a bounded potential `|ω x| ≤ B` and on-site energies at most `τ`.

## Not covered
Weak disorder (in two and more dimensions no localization is proved there, and in three extended
states are expected), many electrons with interaction, unbounded potentials, an infinite lattice.

## Main definitions
- `amplitude M lam ħ ω t x y`: `⟨x| e^{-itH_ω/ħ} |y⟩`
- `hamiltonianObservable M lam ω`: `H_ω` as an observable of the Hilbert space `ℂ^V`

## Main results
- `apply_eq_amplitude`: the solution of the Schrödinger equation that starts at `y`
- `lintegral_iSup_amplitude_le`: **dynamical localization**
- `lintegral_iSup_probability_le`: the same for the probabilities of Born's rule
- `measurable_iSup_enorm_amplitude`, `measurable_iSup_sum_probability`: the functions whose
  expectations are bounded are measurable

## References
- P. W. Anderson, *Absence of diffusion in certain random lattices*, Phys. Rev. **109**, 1492
  (1958)
- M. Aizenman, *Localization at weak disorder: some elementary bounds*, Rev. Math. Phys. **6**,
  1163 (1994)
- J. Fröhlich, T. Spencer, *Absence of diffusion in the Anderson tight binding model for large
  disorder or low energy*, Commun. Math. Phys. **88**, 151 (1983)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.AndersonLocalization

open Matrix Complex MeasureTheory
open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Foundations
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ} (M : Hopping V D) (lam ħ : ℝ)

/-- The amplitude `⟨x| e^{-itH_ω/ħ} |y⟩` to go from `y` to `x` in the time `t`. -/
noncomputable def amplitude (ω : V → ℝ) (t : ℝ) (x y : V) : ℂ :=
  NormedSpace.exp ((-(I * (t / ħ : ℝ))) • hamiltonian M lam ω) x y

theorem amplitude_eq_sum (ω : V → ℝ) (t : ℝ) (x y : V) :
    amplitude M lam ħ ω t x y
      = ∑ n, (isHermitian_hamiltonian M lam ω).eigenvectorBasis n x
          * exp (-(I * ((isHermitian_hamiltonian M lam ω).eigenvalues n * t / ħ : ℝ)))
          * conj ((isHermitian_hamiltonian M lam ω).eigenvectorBasis n y) := by
  rw [amplitude, exp_smul_apply (isHermitian_hamiltonian M lam ω)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Complex.exp_eq_exp_ℂ]
  congr 3
  push_cast
  ring

/-- `|⟨x| e^{-itH/ħ} |y⟩| ≤ ∑_n |ψ_n(x)| |ψ_n(y)|`, at all times. -/
theorem enorm_amplitude_le_sum (ω : V → ℝ) (t : ℝ) (x y : V) :
    ‖amplitude M lam ħ ω t x y‖ₑ
      ≤ ∑ n, ENNReal.ofReal (‖(isHermitian_hamiltonian M lam ω).eigenvectorBasis n x‖
          * ‖(isHermitian_hamiltonian M lam ω).eigenvectorBasis n y‖) := by
  rw [amplitude_eq_sum]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => le_of_eq ?_)
  rw [← ofReal_norm, norm_mul, norm_mul, RCLike.norm_conj, norm_exp]
  simp

/-- A matrix element of the unitary `e^{-itH/ħ}` has modulus at most one. -/
theorem enorm_amplitude_le_one (ω : V → ℝ) (t : ℝ) (x y : V) :
    ‖amplitude M lam ħ ω t x y‖ₑ ≤ 1 := by
  refine (enorm_amplitude_le_sum M lam ħ ω t x y).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => by positivity, ENNReal.ofReal_le_one]
  set hH := isHermitian_hamiltonian M lam ω
  have h : ∀ n, ‖hH.eigenvectorBasis n x‖ * ‖hH.eigenvectorBasis n y‖
      ≤ (‖hH.eigenvectorBasis n x‖ ^ 2 + ‖hH.eigenvectorBasis n y‖ ^ 2) / 2 := fun n => by
    nlinarith [sq_nonneg (‖hH.eigenvectorBasis n x‖ - ‖hH.eigenvectorBasis n y‖)]
  refine (Finset.sum_le_sum fun n _ => h n).trans_eq ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_norm_sq_eigenvectorBasis_apply,
    sum_norm_sq_eigenvectorBasis_apply]
  norm_num

/-- `a b ≤ (a^{2-s} b^s + a^s b^{2-s}) / 2`. -/
private theorem mul_le_half_rpow_add {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s)
    (hs1 : s < 1) : a * b ≤ (a ^ (2 - s) * b ^ s + b ^ (2 - s) * a ^ s) / 2 := by
  have hsplit : ∀ c : ℝ, 0 ≤ c → c ^ (2 - s) * c ^ s = c ^ 2 := fun c hc => by
    rw [← Real.rpow_add_of_nonneg hc (by linarith) hs.le, sub_add_cancel, Real.rpow_two]
  set p := a ^ (2 - s) * b ^ s with hp
  set q := b ^ (2 - s) * a ^ s with hq
  have hp0 : 0 ≤ p := mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
  have hq0 : 0 ≤ q := mul_nonneg (Real.rpow_nonneg hb _) (Real.rpow_nonneg ha _)
  have hpq : p * q = (a * b) ^ 2 := by
    rw [mul_pow, ← hsplit a ha, ← hsplit b hb, hp, hq]
    ring
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg (p - q)]

/-- The amplitude is bounded, at all times, by the two measurable bounds for the
eigenfunctions. -/
theorem enorm_amplitude_le_bound {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (ω : V → ℝ) (t : ℝ)
    {x y : V} (hxy : x ≠ y) :
    ‖amplitude M lam ħ ω t x y‖ₑ
      ≤ 2⁻¹ * ((∫⁻ E, eigenfunctionBound M lam s x y ω E ∂spectralMeasure M lam ω x)
        + ∫⁻ E, eigenfunctionBound M lam s y x ω E ∂spectralMeasure M lam ω y) := by
  refine (enorm_amplitude_le_sum M lam ħ ω t x y).trans ?_
  refine le_trans ?_ (mul_le_mul_right (add_le_add
    (sum_eigenfunctions_le M lam hs hs1.le ω hxy)
    (sum_eigenfunctions_le M lam hs hs1.le ω hxy.symm)) _)
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  set a := ‖(isHermitian_hamiltonian M lam ω).eigenvectorBasis n x‖ with ha
  set b := ‖(isHermitian_hamiltonian M lam ω).eigenvectorBasis n y‖ with hb
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hp : 0 ≤ a ^ (2 - s) * b ^ s := by positivity
  have hq : 0 ≤ b ^ (2 - s) * a ^ s := by positivity
  rw [← ENNReal.ofReal_add hp hq, h2, ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
  exact ENNReal.ofReal_le_ofReal (mul_le_half_rpow_add ha0 hb0 hs hs1)

theorem continuous_amplitude (t : ℝ) (x y : V) :
    Continuous fun ω => amplitude M lam ħ ω t x y := by
  have h : Continuous fun ω => (-(I * (t / ħ : ℝ))) • hamiltonian M lam ω := by
    refine continuous_matrix fun a b => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact continuous_const.mul ((continuous_hamiltonian M lam).matrix_elem a b)
  exact continuous_exp_apply (M := fun ω => (-(I * (t / ħ : ℝ))) • hamiltonian M lam ω) h x y

/-- The largest modulus of the amplitude over all times is a measurable function of the
potential. -/
theorem measurable_iSup_enorm_amplitude (x y : V) :
    Measurable fun ω => ⨆ t, ‖amplitude M lam ħ ω t x y‖ₑ :=
  (lowerSemicontinuous_iSup fun t =>
    (continuous_amplitude M lam ħ t x y).eNorm.lowerSemicontinuous).measurable

variable (P : Disorder) {s τ B : ℝ}

/-- **Dynamical localization** at strong disorder:
`E sup_t |⟨x| e^{-itH/ħ} |y⟩| ≤ K q^{min (dist x y) (dist y x)}` with `q = D C/λ^s ≤ 1`. -/
theorem lintegral_iSup_amplitude_le (hlam : 0 < lam) (hs : 0 < s) (hs1 : s < 1)
    (hq : D * momentConstant P s / lam ^ s ≤ 1) (hτ : ∀ x, ‖M.T x x‖ ≤ τ)
    (hB : ∀ᵐ v ∂P.ν, |v| ≤ B) (x y : V) :
    ∫⁻ ω, ⨆ t, ‖amplitude M lam ħ ω t x y‖ₑ ∂P.measure V
      ≤ ENNReal.ofReal (localizationConstant P D lam τ B
          * (D * momentConstant P s / lam ^ s) ^ min (M.dist x y) (M.dist y x)) := by
  have hK : 1 ≤ localizationConstant P D lam τ B :=
    one_le_localizationConstant P D hlam ((norm_nonneg _).trans (hτ x)) hB
  have hK0 : 0 ≤ localizationConstant P D lam τ B := zero_le_one.trans hK
  set K := localizationConstant P D lam τ B with hKdef
  set q := D * momentConstant P s / lam ^ s with hqdef
  have hq0 : 0 ≤ q := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (momentConstant_pos P hs1).le) (Real.rpow_nonneg hlam.le _)
  by_cases hxy : x = y
  · subst hxy
    rw [M.dist_self, min_self, pow_zero, mul_one]
    refine (lintegral_mono fun ω => iSup_le fun t =>
      enorm_amplitude_le_one M lam ħ ω t x x).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.one_le_ofReal.2 hK
  have hm : ∀ a b, Measurable fun ω =>
      ∫⁻ E, eigenfunctionBound M lam s a b ω E ∂spectralMeasure M lam ω a := fun a b =>
    Measurable.lintegral_kernel_prod_right (κ := spectralKernel M lam a)
      (measurable_eigenfunctionBound M lam s a b)
  have hbound : ∀ a b, min (M.dist x y) (M.dist y x) ≤ M.dist a b →
      ∫⁻ ω, ∫⁻ E, eigenfunctionBound M lam s a b ω E ∂spectralMeasure M lam ω a ∂P.measure V
        ≤ ENNReal.ofReal (K * q ^ min (M.dist x y) (M.dist y x)) := fun a b hab =>
    (lintegral_eigenfunctionBound_le M lam P hlam hs hs1 hq hτ hB a b).trans
      (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq hab) hK0))
  refine (lintegral_mono fun ω => iSup_le fun t =>
    enorm_amplitude_le_bound M lam ħ hs hs1 ω t hxy).trans ?_
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left (hm x y)]
  refine (mul_le_mul_right (add_le_add (hbound x y (min_le_left _ _))
    (hbound y x (min_le_right _ _))) _).trans_eq ?_
  rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-! ### The Schrödinger equation and Born's rule -/

/-- The Hamiltonian as an observable of the Hilbert space `ℂ^V`. -/
noncomputable def hamiltonianObservable (ω : V → ℝ) : Observable (EuclideanSpace ℂ V) :=
  ⟨toEuclideanCLM (n := V) (𝕜 := ℂ) (hamiltonian M lam ω),
    (show IsSelfAdjoint (hamiltonian M lam ω) from isHermitian_hamiltonian M lam ω).map
      (toEuclideanCLM (n := V) (𝕜 := ℂ))⟩

private theorem hamiltonianObservable_eigenvectorBasis (ω : V → ℝ) (n : V) :
    (hamiltonianObservable M lam ω : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V)
        ((isHermitian_hamiltonian M lam ω).eigenvectorBasis n)
      = ((isHermitian_hamiltonian M lam ω).eigenvalues n : ℂ)
        • (isHermitian_hamiltonian M lam ω).eigenvectorBasis n := by
  refine PiLp.ext fun a => ?_
  change (hamiltonian M lam ω *ᵥ ⇑((isHermitian_hamiltonian M lam ω).eigenvectorBasis n)) a = _
  rw [(isHermitian_hamiltonian M lam ω).mulVec_eigenvectorBasis n]
  exact Complex.real_smul

/-- **The solution of the Schrödinger equation that starts at the site `y`** has the components
`⟨x| e^{-itH/ħ} |y⟩`. -/
theorem apply_eq_amplitude {ω : V → ℝ} {ψ : ℝ → EuclideanSpace ℂ V}
    (h : IsSchrodingerEvolution ħ (hamiltonianObservable M lam ω) ψ) {y : V}
    (h0 : ψ 0 = EuclideanSpace.single y 1) (t : ℝ) (x : V) :
    ψ t x = amplitude M lam ħ ω t x y := by
  set hH := isHermitian_hamiltonian M lam ω
  have hcoef : ∀ n, ⟪hH.eigenvectorBasis n, ψ t⟫_ℂ
      = exp (-(I * (hH.eigenvalues n * t / ħ : ℝ))) * conj (hH.eigenvectorBasis n y) := by
    intro n
    rw [PhysicsMath.ParticlePhysics.FlavourMixing.inner_massState_evolution h
      (hamiltonianObservable_eigenvectorBasis M lam ω) n t, h0,
      EuclideanSpace.inner_single_right, one_mul]
  have hexp := congrArg (fun v : EuclideanSpace ℂ V => v x) (hH.eigenvectorBasis.sum_repr' (ψ t))
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, hcoef] at hexp
  rw [← hexp, amplitude_eq_sum]
  exact Finset.sum_congr rfl fun n _ => by ring

/-- The Schrödinger equation has a solution that starts at `y`: the hypotheses can be
satisfied. -/
theorem exists_isSchrodingerEvolution (hħ : 0 < ħ) (ω : V → ℝ) (y : V) :
    ∃ ψ : ℝ → EuclideanSpace ℂ V,
      IsSchrodingerEvolution ħ (hamiltonianObservable M lam ω) ψ
        ∧ ψ 0 = EuclideanSpace.single y 1 := by
  set b := (isHermitian_hamiltonian M lam ω).eigenvectorBasis with hb
  refine ⟨_, PhysicsMath.ParticlePhysics.FlavourMixing.isSchrodingerEvolution_flavour hħ
    (hamiltonianObservable_eigenvectorBasis M lam ω)
    (Matrix.of fun _ n => conj ⟪b n, EuclideanSpace.single y 1⟫_ℂ) y, ?_⟩
  refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_)
    (b.sum_repr' (EuclideanSpace.single y 1))
  simp [hb]

/-- Weighted sums of the probabilities, such as a mean square displacement, have a largest value
over all times that is a measurable function of the potential. So the expectations below are
integrals of measurable functions. -/
theorem measurable_iSup_sum_probability {y : V} {ψ : (V → ℝ) → ℝ → EuclideanSpace ℂ V}
    (h : ∀ ω, IsSchrodingerEvolution ħ (hamiltonianObservable M lam ω) (ψ ω))
    (h0 : ∀ ω, ψ ω 0 = EuclideanSpace.single y 1) (w : V → ℝ≥0∞) (hw : ∀ x, w x ≠ ∞) :
    Measurable fun ω => ⨆ t, ∑ x, w x * ‖ψ ω t x‖ₑ ^ 2 := by
  refine (lowerSemicontinuous_iSup fun t => Continuous.lowerSemicontinuous ?_).measurable
  have hamp : (fun ω => ∑ x, w x * ‖ψ ω t x‖ₑ ^ 2)
      = fun ω => ∑ x, w x * ‖amplitude M lam ħ ω t x y‖ₑ ^ 2 := by
    funext ω
    exact Finset.sum_congr rfl fun x _ => by
      rw [apply_eq_amplitude M lam ħ (h ω) (h0 ω)]
  rw [hamp]
  exact continuous_finsetSum _ fun x _ => (ENNReal.continuous_const_mul (hw x)).comp
    ((ENNReal.continuous_pow 2).comp (continuous_amplitude M lam ħ t x y).eNorm)

/-- **An electron in a strongly disordered crystal stays where it is**: if `ψ_ω t` solves the
Schrödinger equation with `H_ω` and starts at the site `y`, the probability `p_t(x)` to find the
electron at `x` satisfies `E sup_t p_t(x) ≤ K q^{min (dist x y) (dist y x)}`. -/
theorem lintegral_iSup_probability_le (hlam : 0 < lam) (hs : 0 < s) (hs1 : s < 1)
    (hq : D * momentConstant P s / lam ^ s ≤ 1) (hτ : ∀ x, ‖M.T x x‖ ≤ τ)
    (hB : ∀ᵐ v ∂P.ν, |v| ≤ B) {y : V} {ψ : (V → ℝ) → ℝ → EuclideanSpace ℂ V}
    (h : ∀ ω, IsSchrodingerEvolution ħ (hamiltonianObservable M lam ω) (ψ ω))
    (h0 : ∀ ω, ψ ω 0 = EuclideanSpace.single y 1)
    {χ : (V → ℝ) → ℝ → State (EuclideanSpace ℂ V)} (hχ : ∀ ω t, (χ ω t).vec = ψ ω t)
    {p : (V → ℝ) → ℝ → V → ℝ}
    (hp : ∀ ω t, IsBornDistribution
      (ProjectiveMeasurement.ofBasis (EuclideanSpace.basisFun V ℂ)) (χ ω t) (p ω t)) (x : V) :
    ∫⁻ ω, ⨆ t, ENNReal.ofReal (p ω t x) ∂P.measure V
      ≤ ENNReal.ofReal (localizationConstant P D lam τ B
          * (D * momentConstant P s / lam ^ s) ^ min (M.dist x y) (M.dist y x)) := by
  refine (lintegral_mono fun ω => iSup_mono fun t => ?_).trans
    (lintegral_iSup_amplitude_le M lam ħ P hlam hs hs1 hq hτ hB x y)
  rw [(hp ω t).born x, ProjectiveMeasurement.norm_sq_ofBasis_proj, hχ,
    EuclideanSpace.basisFun_inner, apply_eq_amplitude M lam ħ (h ω) (h0 ω),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact pow_le_of_le_one zero_le (enorm_amplitude_le_one M lam ħ ω t x y) two_ne_zero

end PhysicsMath.CondensedMatter.AndersonLocalization
