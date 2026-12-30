module

public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Basic
public import PhysicsMath.QuantumMechanics.Spectral.FreeParticle

/-!
# The standard quantum limit of a free mass

The position of a free particle at two times cannot be sharp:
`Δx(0) Δx(t) ≥ ħ |t| / (2 m)`, because `x(t) = x + t p/m` does not commute with `x`. A second
measurement of the position of a test mass therefore has an uncertainty set by the first one
(Caves and others).

## Physical assumptions
The free particle of `Spectral/FreeParticle` (the Hamiltonian `p²/(2m)` is an input there), with a
Schwartz wave packet.

## Main results
- `variance_position_free`: `Var_t x = Var_0 (x + t p/m)`
- `standardQuantumLimit_free`

## Not covered
Contractive states and measurements that avoid the limit by back action, the measurement process.

## References
- C. M. Caves, K. S. Thorne, R. W. P. Drever, V. D. Sandberg, M. Zimmermann, *On the measurement of
  a weak classical force coupled to a quantum-mechanical oscillator. I*, Rev. Mod. Phys. 52, 341
  (1980)
-/

@[expose] public section

open MeasureTheory SchwartzMap
open scoped InnerProductSpace ComplexConjugate SchwartzMap

namespace PhysicsMath.QuantumMechanics.Metrology

open HarmonicOscillator Spectral Unbounded Mathematics

variable (o : FreeParticle)

/-- The Heisenberg operator `x + t p/m` on Schwartz functions. -/
noncomputable def freePositionOp (t : ℝ) : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
  positionOp + ((t / o.mass : ℝ) : ℂ)
    • momentumOp ⟨o.mass, 1, o.hbar, o.mass_pos, one_pos, o.hbar_pos⟩

private theorem inner_freePositionOp (t : ℝ) (f g : 𝓢(ℝ, ℂ)) :
    ⟪toL2 (freePositionOp o t f), toL2 g⟫_ℂ = ⟪toL2 f, toL2 (freePositionOp o t g)⟫_ℂ := by
  have h : ∀ u : 𝓢(ℝ, ℂ), toL2 (freePositionOp o t u) = toL2 (positionOp u)
      + ((t / o.mass : ℝ) : ℂ)
        • toL2 (momentumOp ⟨o.mass, 1, o.hbar, o.mass_pos, one_pos, o.hbar_pos⟩ u) := by
    intro u
    simp only [freePositionOp, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  rw [h, h, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, inner_positionOp, inner_momentumOp]

private theorem norm_sq_toL2 (u : 𝓢(ℝ, ℂ)) : ‖toL2 u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  have h : ⟪toL2 u, toL2 u⟫_ℂ = ((∫ x, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_toL2, ← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only
      rw [Complex.conj_mul', Complex.ofReal_pow])
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), h, RCLike.re_to_complex, Complex.ofReal_re]

/-- The second moment of the position at time `t` is that of `x + t p/m` at time `0`. -/
theorem norm_positionOp_freeSchwartz (t : ℝ) (f : 𝓢(ℝ, ℂ)) :
    ‖toL2 (positionOp (freeSchwartz o t f))‖ = ‖toL2 (freePositionOp o t f)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hsq : ∀ u : 𝓢(ℝ, ℂ), Integrable fun x => ‖u x‖ ^ 2 := fun u =>
    (u.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero
  have hx : ∀ (u : 𝓢(ℝ, ℂ)) (x : ℝ), ‖positionOp u x‖ ^ 2 = x ^ 2 * ‖u x‖ ^ 2 := by
    intro u x
    rw [positionOp_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  set c : ℝ := o.hbar * t / o.mass with hc
  have h2 : ∀ x : ℝ, freePositionOp o t f x = (x : ℂ) * f x - Complex.I * (c : ℂ) * deriv f x := by
    intro x
    simp only [freePositionOp, momentumOp, LinearMap.add_apply, LinearMap.smul_apply,
      _root_.add_apply, _root_.smul_apply, positionOp_apply, derivOp_apply, smul_eq_mul, hc]
    push_cast
    ring
  have h1 : Integrable fun x : ℝ => x ^ 2 * ‖f x‖ ^ 2 :=
    (hsq (positionOp f)).congr (Filter.Eventually.of_forall (hx f))
  have h3 : Integrable fun x : ℝ => ‖deriv f x‖ ^ 2 := by
    refine (hsq (derivOp f)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [derivOp_apply]
  have e : ∀ x : ℝ, ‖freePositionOp o t f x‖ ^ 2
      = x ^ 2 * ‖f x‖ ^ 2 + c * (2 * x * (conj (f x) * deriv f x).im)
        + c ^ 2 * ‖deriv f x‖ ^ 2 := by
    intro x
    rw [h2]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have h4 : Integrable fun x : ℝ => c * (2 * x * (conj (f x) * deriv f x).im) := by
    refine (((hsq (freePositionOp o t f)).sub h1).sub (h3.const_mul (c ^ 2))).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    rw [e]
    ring
  rw [norm_sq_toL2, norm_sq_toL2]
  simp only [hx, e]
  have h12 : Integrable fun x : ℝ =>
      x ^ 2 * ‖f x‖ ^ 2 + c * (2 * x * (conj (f x) * deriv f x).im) :=
    h1.add h4
  rw [integral_sq_mul_freeSchwartz, integral_add h12 (h3.const_mul _), integral_add h1 h4,
    integral_const_mul, integral_const_mul, ← hc]

/-- **The variance of the position at time `t`** is that of `x + t p/m` in the initial state. -/
theorem variance_position_free (t : ℝ) (f : 𝓢(ℝ, ℂ)) :
    variance (schwartzPMap positionOp)
        ⟨toL2 (freeSchwartz o t f), toL2_mem_schwartzPMap _ _⟩
      = variance (schwartzPMap (freePositionOp o t)) ⟨toL2 f, toL2_mem_schwartzPMap _ _⟩ := by
  have hmean : ⟪toL2 (freeSchwartz o t f), toL2 (positionOp (freeSchwartz o t f))⟫_ℂ
      = ⟪toL2 f, toL2 (freePositionOp o t f)⟫_ℂ := by
    rw [position_mean_free]
    simp only [freePositionOp, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      inner_add_right, inner_smul_right]
  have hn : ‖toL2 (freeSchwartz o t f)‖ = ‖toL2 f‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_toL2, norm_sq_toL2, integral_norm_sq_freeSchwartz]
  have key : ∀ (A B u v : Lp ℂ 2 (volume : Measure ℝ)), ‖A‖ = ‖B‖ → ‖u‖ = ‖v‖ →
      ⟪u, A⟫_ℂ = ⟪v, B⟫_ℂ → ∀ m : ℂ, m = ⟪v, B⟫_ℂ →
      ‖A - (m.re : ℂ) • u‖ = ‖B - (m.re : ℂ) • v‖ := by
    intro A B u v h1 h2 h3 m hm
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h4 : ⟪A, u⟫_ℂ = ⟪B, v⟫_ℂ := by
      rw [← inner_conj_symm, h3, inner_conj_symm]
    rw [@norm_sub_sq ℂ, @norm_sub_sq ℂ, inner_smul_right, inner_smul_right, h4, norm_smul,
      norm_smul, h1, h2]
  unfold variance expectation
  rw [schwartzPMap_apply, schwartzPMap_apply]
  change ‖toL2 (positionOp (freeSchwartz o t f))
      - ((⟪toL2 (freeSchwartz o t f), toL2 (positionOp (freeSchwartz o t f))⟫_ℂ).re : ℂ)
        • toL2 (freeSchwartz o t f)‖ ^ 2
    = ‖toL2 (freePositionOp o t f)
      - ((⟪toL2 f, toL2 (freePositionOp o t f)⟫_ℂ).re : ℂ) • toL2 f‖ ^ 2
  rw [hmean, key _ _ _ _ (norm_positionOp_freeSchwartz o t f) hn hmean _ rfl]

/-- **The standard quantum limit of a free mass**: `Δx(0) Δx(t) ≥ ħ |t| / (2 m)`. -/
theorem standardQuantumLimit_free (t : ℝ) (f : 𝓢(ℝ, ℂ)) (hf : ‖toL2 f‖ = 1) :
    o.hbar * |t| / (2 * o.mass)
      ≤ √(variance (schwartzPMap positionOp) ⟨toL2 f, toL2_mem_schwartzPMap _ _⟩)
        * √(variance (schwartzPMap positionOp)
          ⟨toL2 (freeSchwartz o t f), toL2_mem_schwartzPMap _ _⟩) := by
  have h := robertson_uncertainty (isSymmetricOp_schwartzPMap inner_positionOp)
    (isSymmetricOp_schwartzPMap (inner_freePositionOp o t))
    ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩ ⟨toL2 f, toL2_mem_schwartzPMap _ f⟩ rfl hf
  set o' : Oscillator := ⟨o.mass, 1, o.hbar, o.mass_pos, one_pos, o.hbar_pos⟩ with ho'
  have hcomm : ⟪toL2 (positionOp f), toL2 (freePositionOp o t f)⟫_ℂ
      - ⟪toL2 (freePositionOp o t f), toL2 (positionOp f)⟫_ℂ
      = ((t / o.mass : ℝ) : ℂ) * (Complex.I * o.hbar) := by
    have hc : ⟪toL2 (positionOp f), toL2 (momentumOp o' f)⟫_ℂ
        - ⟪toL2 (momentumOp o' f), toL2 (positionOp f)⟫_ℂ = Complex.I * o.hbar := by
      rw [inner_positionOp, inner_momentumOp, ← inner_sub_right, ← map_sub,
        canonical_commutator, map_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, hf]
      simp [ho']
    have h1 : toL2 (freePositionOp o t f)
        = toL2 (positionOp f) + ((t / o.mass : ℝ) : ℂ) • toL2 (momentumOp o' f) := by
      simp only [freePositionOp, ho', LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
    rw [h1, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, ← hc]
    ring
  rw [schwartzPMap_apply, schwartzPMap_apply, hcomm, ← variance_position_free] at h
  have h1 : ‖((t / o.mass : ℝ) : ℂ) * (Complex.I * o.hbar)‖ / 2
      = o.hbar * |t| / (2 * o.mass) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos o.mass_pos, abs_of_pos o.hbar_pos]
    ring
  rw [h1] at h
  have h2 : 0 ≤ o.hbar * |t| / (2 * o.mass) :=
    div_nonneg (mul_nonneg o.hbar_pos.le (abs_nonneg _)) (mul_nonneg zero_le_two o.mass_pos.le)
  have h3 : ∀ ψ : (schwartzPMap positionOp).domain, 0 ≤ variance (schwartzPMap positionOp) ψ :=
    fun _ => sq_nonneg _
  rw [← Real.sqrt_mul (h3 _)]
  exact Real.le_sqrt_of_sq_le h

end PhysicsMath.QuantumMechanics.Metrology
