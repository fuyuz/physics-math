module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Algebra.Polynomial.Derivative
public import PhysicsMath.Mathematics.FourierLpTwo
public import PhysicsMath.QuantumMechanics.PhaseSpace.Moyal

/-!
# The motion of Wigner's function

If the wave function obeys Schrödinger's equation with the potential `U`, Wigner's function obeys
`∂_t W = −(p/m) ∂_x W + (i/(πħ²)) ∫ (U(x+y) − U(x−y)) conj ψ(x+y) ψ(x−y) e^{2ipy/ħ} dy`.
For a polynomial `U` of degree at most two this is Liouville's equation of the classical motion, so
that `W` is constant along the classical paths (see `ClassicalPaths`); for degree at most four
there is exactly one quantum correction, `−(ħ²/24) U‴ ∂_p³ W`.

## Physical input
Schrödinger's equation `iħ ∂_t ψ = −(ħ²/2m) ∂_x² ψ + U ψ` for a particle on the line: the
Schrödinger equation of the library with the Hamiltonian `p²/(2m) + U`, which is an input. It is
read pointwise, for a curve `t ↦ ψ_t` in the Schwartz space that is continuous together with its
time derivative `χ_t`.

## Main definitions
- `IsSchrodingerCurve ħ m U ψ χ`
- `potentialTerm ħ U ψ x p`

## Main results
- `hasDerivAt_crossWigner_time`: **the equation of motion**
- `hasDerivAt_wigner_polynomial`: Liouville's equation with the quantum correction
- `hasDerivAt_wigner_quadratic`: **Liouville's equation** for degree at most two

## Not covered
Existence of solutions, potentials with states that leave the Schwartz space, and the expansion in
`ħ` for general potentials (Moyal's bracket).

## References
- E. Wigner, *On the Quantum Correction For Thermodynamic Equilibrium*, Phys. Rev. 40, 749 (1932),
  doi 10.1103/PhysRev.40.749
- J. E. Moyal, *Quantum mechanics as a statistical theory*, Math. Proc. Camb. Philos. Soc. 45, 99
  (1949), doi 10.1017/S0305004100000487
-/

@[expose] public section

open MeasureTheory SchwartzMap FourierTransform Polynomial Filter
open scoped ComplexConjugate SchwartzMap Real Topology

namespace PhysicsMath.QuantumMechanics.PhaseSpace

open Mathematics

variable {ħ m : ℝ} {U : ℝ → ℝ} {ψ χ : ℝ → 𝓢(ℝ, ℂ)}

/-- **A solution of Schrödinger's equation** in the Schwartz space: `ψ t` is the wave function at
the time `t` and `χ t` its time derivative. -/
structure IsSchrodingerCurve (ħ m : ℝ) (U : ℝ → ℝ) (ψ χ : ℝ → 𝓢(ℝ, ℂ)) : Prop where
  /-- The state is continuous in time, in the Schwartz space. -/
  continuous_state : Continuous ψ
  /-- Its time derivative is continuous in time, in the Schwartz space. -/
  continuous_rate : Continuous χ
  /-- `χ` is the time derivative of `ψ`. -/
  hasDerivAt : ∀ t x, HasDerivAt (fun s => ψ s x) (χ t x) t
  /-- Schrödinger's equation. -/
  schrodinger : ∀ t x, Complex.I * ħ * χ t x
    = -((ħ : ℂ) ^ 2 / (2 * m)) * deriv (deriv (ψ t)) x + U x * ψ t x

/-! ### The integrals that appear in the derivatives -/

/-- `∫ K(y) e^{2ipy/ħ} dy`. -/
noncomputable def phaseIntegral (ħ : ℝ) (K : 𝓢(ℝ, ℂ)) (p : ℝ) : ℂ :=
  ∫ y, K y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I)

/-- The function `y ↦ (2iy/ħ) K(y)`. -/
noncomputable def timesPosition (ħ : ℝ) (K : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  smulLeftCLM ℂ (fun y : ℝ => ((2 / ħ : ℝ) : ℂ) * Complex.I * (y : ℂ)) K

theorem timesPosition_apply (ħ : ℝ) (K : 𝓢(ℝ, ℂ)) (y : ℝ) :
    timesPosition ħ K y = ((2 / ħ : ℝ) : ℂ) * Complex.I * y * K y := by
  have h : (fun y : ℝ => ((2 / ħ : ℝ) : ℂ) * Complex.I * (y : ℂ)).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).mul Complex.ofRealCLM.hasTemperateGrowth
  rw [timesPosition, smulLeftCLM_apply_apply h, smul_eq_mul]

theorem crossWigner_eq_phaseIntegral (ħ : ℝ) (f g : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    crossWigner ħ f g x p = ((π * ħ)⁻¹ : ℝ) * phaseIntegral ħ (pairKernel f g x) p := rfl

theorem integrable_phaseIntegral (ħ : ℝ) (K : 𝓢(ℝ, ℂ)) (p : ℝ) :
    Integrable fun y => K y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I) :=
  K.integrable.mul_bdd (c := 1) (by fun_prop)
    (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

theorem phaseIntegral_add (ħ : ℝ) (K L : 𝓢(ℝ, ℂ)) (p : ℝ) :
    phaseIntegral ħ (K + L) p = phaseIntegral ħ K p + phaseIntegral ħ L p := by
  simp only [phaseIntegral, add_apply, add_mul]
  exact integral_add (integrable_phaseIntegral ħ K p) (integrable_phaseIntegral ħ L p)

theorem phaseIntegral_smul (ħ : ℝ) (c : ℂ) (K : 𝓢(ℝ, ℂ)) (p : ℝ) :
    phaseIntegral ħ (c • K) p = c * phaseIntegral ħ K p := by
  simp only [phaseIntegral, smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul _ _

/-- The derivative in the momentum. -/
theorem hasDerivAt_phaseIntegral (ħ : ℝ) (K : 𝓢(ℝ, ℂ)) (p : ℝ) :
    HasDerivAt (phaseIntegral ħ K) (phaseIntegral ħ (timesPosition ħ K) p) p := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
    (F := fun p y => K y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I))
    (F' := fun p y => timesPosition ħ K y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I))
    (bound := fun y => ‖timesPosition ħ K y‖) univ_mem (.of_forall fun q => ?_)
    (integrable_phaseIntegral ħ K p) (integrable_phaseIntegral ħ _ p).aestronglyMeasurable
    (ae_of_all _ fun y q _ => ?_) (timesPosition ħ K).integrable.norm
    (ae_of_all _ fun y q _ => ?_)).2
  · exact (integrable_phaseIntegral ħ K q).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  · have h := ((((((hasDerivAt_id q).const_mul 2).mul_const y).div_const ħ).ofReal_comp).mul_const
      Complex.I).cexp.const_mul (K y)
    simp only [id_eq, mul_one] at h
    refine h.congr_deriv ?_
    rw [timesPosition_apply]
    push_cast
    ring

/-- Integration by parts. -/
theorem phaseIntegral_derivCLM (hħ : ħ ≠ 0) (K : 𝓢(ℝ, ℂ)) (p : ℝ) :
    phaseIntegral ħ (derivCLM ℂ ℂ K) p
      = -(2 * Complex.I * p / ħ) * phaseIntegral ħ K p := by
  have h : ∀ L : 𝓢(ℝ, ℂ), phaseIntegral ħ L p = (𝓕 L : 𝓢(ℝ, ℂ)) (-p / (π * ħ)) := by
    intro L
    rw [phaseIntegral, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    congr 1
    funext y
    rw [smul_eq_mul, mul_comm]
    congr 3
    have := Real.pi_ne_zero
    field_simp
  rw [h, h, fourier_derivCLM_apply]
  congr 1
  have h1 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  push_cast
  field_simp

/-- The derivative of the cross Wigner function in the momentum. -/
theorem hasDerivAt_crossWigner_momentum (ħ : ℝ) (f g : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    HasDerivAt (crossWigner ħ f g x)
      (((π * ħ)⁻¹ : ℝ) * phaseIntegral ħ (timesPosition ħ (pairKernel f g x)) p) p :=
  (hasDerivAt_phaseIntegral ħ (pairKernel f g x) p).const_mul _

/-- The derivative of the kernel in the position. -/
noncomputable def pairKernelDeriv (f g : 𝓢(ℝ, ℂ)) (x : ℝ) : 𝓢(ℝ, ℂ) :=
  pairKernel (derivCLM ℂ ℂ f) g x + pairKernel f (derivCLM ℂ ℂ g) x

theorem pairKernelDeriv_apply (f g : 𝓢(ℝ, ℂ)) (x y : ℝ) :
    pairKernelDeriv f g x y
      = conj (deriv f (x + y)) * g (x - y) + conj (f (x + y)) * deriv g (x - y) := by
  simp only [pairKernelDeriv, add_apply, pairKernel_apply, derivCLM_apply]

private theorem hasDerivAt_pairKernel (f g : 𝓢(ℝ, ℂ)) (x y : ℝ) :
    HasDerivAt (fun x => pairKernel f g x y) (pairKernelDeriv f g x y) x := by
  simp only [pairKernel_apply, pairKernelDeriv_apply]
  exact (((f.hasDerivAt (x + y)).comp_add_const x y).star).mul
    ((g.hasDerivAt (x - y)).comp_sub_const x y)

/-- The derivative of the cross Wigner function in the position. -/
theorem hasDerivAt_crossWigner_position (ħ : ℝ) (f g : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    HasDerivAt (fun x => crossWigner ħ f g x p)
      (((π * ħ)⁻¹ : ℝ) * phaseIntegral ħ (pairKernelDeriv f g x) p) x := by
  refine HasDerivAt.const_mul _ ?_
  obtain ⟨C, hC⟩ := exists_norm_sub_le g x
  obtain ⟨C', hC'⟩ := exists_norm_sub_le (derivCLM ℂ ℂ g) x
  set A := SchwartzMap.seminorm ℝ 0 0 f
  set A' := SchwartzMap.seminorm ℝ 0 0 (derivCLM ℂ ℂ f)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x y => pairKernel f g x y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I))
    (F' := fun x y => pairKernelDeriv f g x y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I))
    (bound := fun y => A' * (C * (1 + y ^ 2)⁻¹) + A * (C' * (1 + y ^ 2)⁻¹))
    (Metric.closedBall_mem_nhds x one_pos)
    (.of_forall fun z => (integrable_phaseIntegral ħ _ p).aestronglyMeasurable)
    (integrable_phaseIntegral ħ _ p) (integrable_phaseIntegral ħ _ p).aestronglyMeasurable
    (ae_of_all _ fun y z hz => ?_) ?_ (ae_of_all _ fun y z _ => ?_)).2
  · have hz' : |z - x| ≤ 1 := by simpa [Real.dist_eq] using hz
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, pairKernelDeriv_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (norm_le_seminorm ℝ (derivCLM ℂ ℂ f) _) (hC z hz' y) (norm_nonneg _)
        (apply_nonneg _ _)
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (norm_le_seminorm ℝ f _) (hC' z hz' y) (norm_nonneg _) (apply_nonneg _ _)
  · exact ((integrable_inv_one_add_sq.const_mul C).const_mul _).add
      ((integrable_inv_one_add_sq.const_mul C').const_mul _)
  · exact (hasDerivAt_pairKernel f g z y).mul_const _

/-! ### The equation of motion -/

/-- The **potential term**
`(i/(πħ²)) ∫ (U(x+y) − U(x−y)) conj ψ(x+y) ψ(x−y) e^{2ipy/ħ} dy`. -/
noncomputable def potentialTerm (ħ : ℝ) (U : ℝ → ℝ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) : ℂ :=
  Complex.I / ((π : ℂ) * ħ ^ 2) * ∫ y, ((U (x + y) - U (x - y) : ℝ) : ℂ)
    * (pairKernel ψ ψ x y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I))

/-- The derivative in time, for any curve with a continuous rate. -/
theorem hasDerivAt_crossWigner_of_curve (hψ : Continuous ψ) (hχ : Continuous χ)
    (hd : ∀ t x, HasDerivAt (fun s => ψ s x) (χ t x) t) (ħ x p t : ℝ) :
    HasDerivAt (fun s => crossWigner ħ (ψ s) (ψ s) x p)
      (((π * ħ)⁻¹ : ℝ) * phaseIntegral ħ
        (pairKernel (χ t) (ψ t) x + pairKernel (ψ t) (χ t) x) p) t := by
  refine HasDerivAt.const_mul _ ?_
  set S := Set.Icc (t - 1) (t + 1)
  obtain ⟨C, hC⟩ := exists_norm_sub_le_of_isCompact hψ (isCompact_Icc : IsCompact S) x
  obtain ⟨C', hC'⟩ := exists_norm_sub_le_of_isCompact hχ (isCompact_Icc : IsCompact S) x
  have hx : |x - x| ≤ 1 := by simp
  have hbound : ∀ (f g : ℝ → 𝓢(ℝ, ℂ)) (D E : ℝ),
      (∀ s ∈ S, ∀ z, |z - x| ≤ 1 → ∀ y, ‖f s (z - y)‖ ≤ D * (1 + y ^ 2)⁻¹) →
      (∀ s ∈ S, ∀ z, |z - x| ≤ 1 → ∀ y, ‖g s (z - y)‖ ≤ E * (1 + y ^ 2)⁻¹) →
      ∀ s ∈ S, ∀ y, ‖conj (f s (x + y)) * g s (x - y)‖ ≤ D * (E * (1 + y ^ 2)⁻¹) := by
    intro f g D E hf hg s hs y
    have h1 := hf s hs x hx (-y)
    rw [sub_neg_eq_add, neg_sq] at h1
    have hD : 0 ≤ D * (1 + y ^ 2)⁻¹ := (norm_nonneg _).trans h1
    have h2 : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg y))
    have hD0 : 0 ≤ D := nonneg_of_mul_nonneg_left hD (by positivity)
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (h1.trans (mul_le_of_le_one_right hD0 h2)) (hg s hs x hx y) (norm_nonneg _)
      hD0
  have hS : S ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => pairKernel (ψ s) (ψ s) x y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I))
    (F' := fun s y => (pairKernel (χ s) (ψ s) x + pairKernel (ψ s) (χ s) x) y
      * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I))
    (bound := fun y => C' * (C * (1 + y ^ 2)⁻¹) + C * (C' * (1 + y ^ 2)⁻¹)) hS
    (.of_forall fun s => (integrable_phaseIntegral ħ _ p).aestronglyMeasurable)
    (integrable_phaseIntegral ħ _ p) (integrable_phaseIntegral ħ _ p).aestronglyMeasurable
    (ae_of_all _ fun y s hs => ?_) ?_ (ae_of_all _ fun y s _ => ?_)).2
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, add_apply, pairKernel_apply,
      pairKernel_apply]
    exact (norm_add_le _ _).trans (add_le_add (hbound χ ψ C' C hC' hC s hs y)
      (hbound ψ χ C C' hC hC' s hs y))
  · exact ((integrable_inv_one_add_sq.const_mul C).const_mul C').add
      ((integrable_inv_one_add_sq.const_mul C').const_mul C)
  · simp only [pairKernel_apply, add_apply]
    exact ((hd s (x + y)).star.mul (hd s (x - y))).mul_const _

/-- **The equation of motion of Wigner's function**:
`∂_t W = −(p/m) ∂_x W + (potential term)`. -/
theorem hasDerivAt_crossWigner_time (h : IsSchrodingerCurve ħ m U ψ χ) (hħ : ħ ≠ 0) (hm : m ≠ 0)
    (t x p : ℝ) :
    HasDerivAt (fun s => crossWigner ħ (ψ s) (ψ s) x p)
      (-((p / m : ℝ) : ℂ) * deriv (fun x => crossWigner ħ (ψ t) (ψ t) x p) x
        + potentialTerm ħ U (ψ t) x p) t := by
  refine (hasDerivAt_crossWigner_of_curve h.continuous_state h.continuous_rate h.hasDerivAt
    ħ x p t).congr_deriv ?_
  set f := ψ t with hf
  set D2 := derivCLM ℂ ℂ (derivCLM ℂ ℂ f) with hD2
  -- `U ψ` is a Schwartz function, by Schrödinger's equation
  set V : 𝓢(ℝ, ℂ) := (Complex.I * ħ) • χ t + ((ħ : ℂ) ^ 2 / (2 * m)) • D2 with hV
  have hD2a : ∀ z, D2 z = deriv (deriv f) z := by
    intro z
    have e : ⇑(derivCLM ℂ ℂ f) = deriv f := funext fun w => derivCLM_apply ℂ f w
    rw [hD2, derivCLM_apply, e]
  have hVa : ∀ z, V z = U z * f z := by
    intro z
    simp only [hV, add_apply, smul_apply, smul_eq_mul, hD2a, h.schrodinger, ← hf]
    ring
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hker : pairKernel (χ t) f x + pairKernel f (χ t) x
      = (-(Complex.I * ħ / (2 * m))) • derivCLM ℂ ℂ (pairKernelDeriv f f x)
        + (Complex.I / ħ) • (pairKernel V f x - pairKernel f V x) := by
    have hχ : ∀ z, χ t z = Complex.I * ħ / (2 * m) * D2 z - Complex.I / ħ * V z := by
      intro z
      have e : χ t z = -(Complex.I / ħ) * (Complex.I * ħ * χ t z) := by
        field_simp
        rw [Complex.I_sq]
        ring
      rw [e, h.schrodinger, hVa, hD2a, ← hf]
      field_simp
      ring
    have hder : ∀ y, derivCLM ℂ ℂ (pairKernelDeriv f f x) y
        = conj (D2 (x + y)) * f (x - y) - conj (f (x + y)) * D2 (x - y) := by
      intro y
      rw [derivCLM_apply]
      have e : ⇑(pairKernelDeriv f f x) = fun y =>
          conj (derivCLM ℂ ℂ f (x + y)) * f (x - y)
            + conj (f (x + y)) * derivCLM ℂ ℂ f (x - y) := by
        funext y
        rw [pairKernelDeriv_apply, derivCLM_apply, derivCLM_apply]
      have h1 := (((derivCLM ℂ ℂ f).hasDerivAt (x + y)).comp_const_add x y).star
      have h2 := (f.hasDerivAt (x - y)).comp_const_sub x y
      have h3 := ((f.hasDerivAt (x + y)).comp_const_add x y).star
      have h4 := ((derivCLM ℂ ℂ f).hasDerivAt (x - y)).comp_const_sub x y
      rw [e]
      refine ((h1.mul h2).add (h3.mul h4)).deriv.trans ?_
      simp only [derivCLM_apply, hD2, RCLike.star_def]
      ring
    ext y
    simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, pairKernel_apply, hder, hχ]
    rw [map_sub, map_mul, map_mul]
    have e1 : conj (Complex.I * ħ / (2 * m)) = -(Complex.I * ħ / (2 * m)) := by
      rw [map_div₀, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
        map_ofNat]
      ring
    have e2 : conj (Complex.I / ħ) = -(Complex.I / ħ) := by
      rw [map_div₀, Complex.conj_I, Complex.conj_ofReal, neg_div]
    rw [e1, e2]
    ring
  have hpot : potentialTerm ħ U f x p = ((π * ħ)⁻¹ : ℝ) * (Complex.I / ħ
      * phaseIntegral ħ (pairKernel V f x - pairKernel f V x) p) := by
    have e : ∫ y, ((U (x + y) - U (x - y) : ℝ) : ℂ)
          * (pairKernel f f x y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I))
        = phaseIntegral ħ (pairKernel V f x - pairKernel f V x) p := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [sub_apply, pairKernel_apply, hVa, map_mul, Complex.conj_ofReal,
        Complex.ofReal_sub]
      ring
    have h1 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [potentialTerm, e]
    push_cast
    field_simp
  rw [hker, phaseIntegral_add, phaseIntegral_smul, phaseIntegral_smul,
    phaseIntegral_derivCLM hħ, (hasDerivAt_crossWigner_position ħ f f x p).deriv, hpot]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  field_simp

/-! ### Polynomial potentials -/

/-- For degree at most four, `U(x+y) − U(x−y) = 2y U'(x) + (y³/3) U‴(x)`. -/
private theorem eval_add_sub_eval_sub {P : ℝ[X]} (hP : P.natDegree ≤ 4) (x y : ℝ) :
    P.eval (x + y) - P.eval (x - y)
      = 2 * y * (derivative P).eval x
        + y ^ 3 / 3 * (derivative (derivative (derivative P))).eval x := by
  have h := P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hP)
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, derivative_add,
    derivative_C_mul_X_pow, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  push_cast
  ring

private theorem iteratedDeriv_three_crossWigner (ħ : ℝ) (f g : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    iteratedDeriv 3 (crossWigner ħ f g x) p = ((π * ħ)⁻¹ : ℝ) * phaseIntegral ħ
      (timesPosition ħ (timesPosition ħ (timesPosition ħ (pairKernel f g x)))) p := by
  have h : ∀ K : 𝓢(ℝ, ℂ), deriv (fun p => (((π * ħ)⁻¹ : ℝ) : ℂ) * phaseIntegral ħ K p)
      = fun p => (((π * ħ)⁻¹ : ℝ) : ℂ) * phaseIntegral ħ (timesPosition ħ K) p := fun K =>
    funext fun p => ((hasDerivAt_phaseIntegral ħ K p).const_mul _).deriv
  have e : crossWigner ħ f g x = fun p => (((π * ħ)⁻¹ : ℝ) : ℂ)
      * phaseIntegral ħ (pairKernel f g x) p := rfl
  rw [e, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h, h, h]

/-- **The potential term of a polynomial of degree at most four**:
`U' ∂_p W − (ħ²/24) U‴ ∂_p³ W`. -/
theorem potentialTerm_polynomial (hħ : ħ ≠ 0) {P : ℝ[X]} (hP : P.natDegree ≤ 4)
    (f : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    potentialTerm ħ (fun x => P.eval x) f x p
      = (derivative P).eval x * deriv (crossWigner ħ f f x) p
        - ((ħ ^ 2 / 24 : ℝ) : ℂ) * (derivative (derivative (derivative P))).eval x
          * iteratedDeriv 3 (crossWigner ħ f f x) p := by
  set K := pairKernel f f x with hK
  set a := (derivative P).eval x with ha
  set b := (derivative (derivative (derivative P))).eval x with hb
  set T1 := timesPosition ħ K with hT1
  set T3 := timesPosition ħ (timesPosition ħ T1) with hT3
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hpt : ∀ y, ((P.eval (x + y) - P.eval (x - y) : ℝ) : ℂ)
        * (K y * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I))
      = ((-(Complex.I * ħ) * a) • T1 + (Complex.I * ħ ^ 3 / 24 * b) • T3) y
        * Complex.exp ((2 * p * y / ħ : ℝ) * Complex.I) := by
    intro y
    rw [eval_add_sub_eval_sub hP, ← ha, ← hb, add_apply, smul_apply, smul_apply, hT3, hT1]
    simp only [timesPosition_apply, smul_eq_mul]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    field_simp
    rw [Complex.I_pow_four, mul_one]
  have h1 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [(hasDerivAt_crossWigner_momentum ħ f f x p).deriv, iteratedDeriv_three_crossWigner, ← hK,
    ← hT1, ← hT3, potentialTerm]
  simp only [← hK, hpt]
  rw [← phaseIntegral.eq_def, phaseIntegral_add, phaseIntegral_smul, phaseIntegral_smul]
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

private theorem deriv_ofReal {g : ℝ → ℝ} {x : ℝ} (h : DifferentiableAt ℝ g x) :
    deriv (fun x => (g x : ℂ)) x = ((deriv g x : ℝ) : ℂ) :=
  h.hasDerivAt.ofReal_comp.deriv

private theorem differentiable_wigner_position (ħ : ℝ) (f : 𝓢(ℝ, ℂ)) (p : ℝ) :
    Differentiable ℝ fun x => wigner ħ f x p := fun x =>
  (Complex.reCLM.hasFDerivAt.comp x
    (hasDerivAt_crossWigner_position ħ f f x p).hasFDerivAt).differentiableAt

private theorem differentiable_wigner_momentum (ħ : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Differentiable ℝ fun p => wigner ħ f x p := fun p =>
  (Complex.reCLM.hasFDerivAt.comp p
    (hasDerivAt_crossWigner_momentum ħ f f x p).hasFDerivAt).differentiableAt

/-- **Liouville's equation with its quantum correction**: for a potential of degree at most four
`∂_t W = −(p/m) ∂_x W + U' ∂_p W − (ħ²/24) U‴ ∂_p³ W`. -/
theorem hasDerivAt_wigner_polynomial {P : ℝ[X]} (hP : P.natDegree ≤ 4)
    (h : IsSchrodingerCurve ħ m (fun x => P.eval x) ψ χ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (t x p : ℝ) :
    HasDerivAt (fun s => wigner ħ (ψ s) x p)
      (-(p / m) * deriv (fun x => wigner ħ (ψ t) x p) x
        + (derivative P).eval x * deriv (fun p => wigner ħ (ψ t) x p) p
        - ħ ^ 2 / 24 * (derivative (derivative (derivative P))).eval x
          * iteratedDeriv 3 (fun p => wigner ħ (ψ t) x p) p) t := by
  have H := hasDerivAt_crossWigner_time h hħ hm t x p
  rw [potentialTerm_polynomial hħ hP] at H
  have ex : (fun x => crossWigner ħ (ψ t) (ψ t) x p) = fun x => (wigner ħ (ψ t) x p : ℂ) :=
    funext fun x => crossWigner_self _ _ _ _
  have ep : crossWigner ħ (ψ t) (ψ t) x = fun p => (wigner ħ (ψ t) x p : ℂ) :=
    funext fun p => crossWigner_self _ _ _ _
  have e3 : iteratedDeriv 3 (fun p => (wigner ħ (ψ t) x p : ℂ)) p
      = ((iteratedDeriv 3 (fun p => wigner ħ (ψ t) x p) p : ℝ) : ℂ) := by
    have hc : ContDiff ℝ 3 (fun p => wigner ħ (ψ t) x p) := by
      have hsm : ∀ (n : ℕ) (K : 𝓢(ℝ, ℂ)), ContDiff ℝ n (phaseIntegral ħ K) := by
        intro n
        induction n with
        | zero =>
          intro K
          exact contDiff_zero.mpr (Differentiable.continuous fun q =>
            (hasDerivAt_phaseIntegral ħ K q).differentiableAt)
        | succ n ih =>
          intro K
          rw [Nat.cast_succ, contDiff_succ_iff_deriv]
          refine ⟨fun q => (hasDerivAt_phaseIntegral ħ K q).differentiableAt, by simp, ?_⟩
          have e : deriv (phaseIntegral ħ K) = phaseIntegral ħ (timesPosition ħ K) :=
            funext fun q => (hasDerivAt_phaseIntegral ħ K q).deriv
          rw [e]
          exact ih _
      have : ContDiff ℝ 3 (crossWigner ħ (ψ t) (ψ t) x) :=
        contDiff_const.mul (hsm 3 _)
      exact Complex.reCLM.contDiff.comp this
    have := Complex.ofRealCLM.iteratedFDeriv_comp_left (hc.contDiffAt (x := p)) le_rfl
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    exact congrArg (fun L => L fun _ => (1 : ℝ)) this
  rw [ex, ep, e3, deriv_ofReal (differentiable_wigner_position ħ (ψ t) p x),
    deriv_ofReal (differentiable_wigner_momentum ħ (ψ t) x p)] at H
  have H' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t H
  refine H'.congr_deriv ?_
  rw [Complex.reCLM_apply, ← Complex.ofReal_re (-(p / m) * deriv (fun x => wigner ħ (ψ t) x p) x
    + (derivative P).eval x * deriv (fun p => wigner ħ (ψ t) x p) p
    - ħ ^ 2 / 24 * (derivative (derivative (derivative P))).eval x
      * iteratedDeriv 3 (fun p => wigner ħ (ψ t) x p) p)]
  congr 1
  push_cast
  ring

/-- **Liouville's equation**: for a potential of degree at most two Wigner's function obeys the
equation of a classical density in phase space, `∂_t W = −(p/m) ∂_x W + U' ∂_p W`. -/
theorem hasDerivAt_wigner_quadratic {P : ℝ[X]} (hP : P.natDegree ≤ 2)
    (h : IsSchrodingerCurve ħ m (fun x => P.eval x) ψ χ) (hħ : ħ ≠ 0) (hm : m ≠ 0) (t x p : ℝ) :
    HasDerivAt (fun s => wigner ħ (ψ s) x p)
      (-(p / m) * deriv (fun x => wigner ħ (ψ t) x p) x
        + (derivative P).eval x * deriv (fun p => wigner ħ (ψ t) x p) p) t := by
  have h3 : derivative (derivative (derivative P)) = 0 :=
    iterate_derivative_eq_zero (x := 3) (Nat.lt_succ_of_le hP)
  refine (hasDerivAt_wigner_polynomial (hP.trans (by norm_num)) h hħ hm t x p).congr_deriv ?_
  rw [h3, eval_zero, mul_zero, zero_mul, sub_zero]

end PhysicsMath.QuantumMechanics.PhaseSpace
