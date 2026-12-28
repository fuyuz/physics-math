module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.CondensedMatter.Superconductivity.Examples.DomainWall
public import PhysicsMath.CondensedMatter.Superconductivity.FluxQuantization
public import PhysicsMath.Mathematics.SecondDerivativeBound

/-!
# The Josephson effect

Two superconductors separated by a weak link of length `L`.

* **From Ginzburg–Landau.** If in the link `ψ'' = 0`, with `ψ = √n₁ e^{iθ₁}` and `√n₂ e^{iθ₂}` at
  the ends, the current is `I_c sin(θ₂ - θ₁)` with `I_c = qħ√(n₁n₂)/(mL)`. Neglecting the terms
  `αψ + β|ψ|²ψ` is the limit `L ≪ ξ`: for every solution of the full one-dimensional equation the
  current differs from `I_c sin(θ₂ - θ₁)` by at most a constant times `L` (while `I_c ∝ 1/L`).
* **Two coupled condensates** (Feynman's model): `iħψ₁' = E₁ψ₁ + Kψ₂`, `iħψ₂' = E₂ψ₂ + Kψ₁`.
  The density `|ψ₁|²` changes at the rate `(2K/ħ)|ψ₁||ψ₂| sin(φ₂ - φ₁)`, and at an instant at which
  the densities are equal `d(φ₂ - φ₁)/dt = (E₁ - E₂)/ħ`.
* **Two junctions in a loop** enclosing the flux `Φ`: the largest total current is
  `2 I_c |cos(qΦ/(2ħ))|`.

## Physical assumptions
- The first Ginzburg–Landau equation in one dimension, from stationarity of the free energy. The
  reduction to one dimension and the boundary values at the electrodes describe the junction; the
  current is computed for the given `ψ`, the field it produces is neglected.
- Feynman's two-state equations describe the system (`IsCoupledCondensates`); they are an input,
  not derived here. The energies are constant and the coupling `K` is real.
- With `E₁ - E₂ = qV`, equal densities at one instant do **not** stay equal in these equations
  (`energy_eq_of_norm_eq`): in a real junction a battery keeps the densities fixed, which the two
  equations do not describe. The alternating current of frequency `qV/h` is therefore an
  approximation: `periodic_current_of_voltage` takes `dδ/dt = qV/ħ` at all times as its hypothesis.
- For two junctions, the current-phase relation `I_c sin δ` with the gauge invariant phase `δ`
  (`weakLink_current_gauge`), equal junctions, and the self-inductance of the loop neglected.

## Main results
- `weakLink_current`, `weakLink_current_gauge`, `abs_current_sub_le`
- `IsCoupledCondensates.hasDerivAt_normSq`, `.hasDerivAt_phase_sub`, `.energy_eq_of_norm_eq`
- `periodic_current_of_voltage`
- `isGreatest_squidCurrent`

## References
- B. D. Josephson, Phys. Lett. 1 (1962) 251
- R. P. Feynman, R. B. Leighton, M. Sands, *The Feynman Lectures on Physics*, vol. III, ch. 21
- M. Tinkham, *Introduction to Superconductivity*, ch. 6
-/

@[expose] public section

open Filter Set PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff ComplexConjugate Real Topology

namespace PhysicsMath.CondensedMatter.Superconductivity

variable {M : Material} {ψ ψ' ψ'' : ℝ → ℂ} {n₁ n₂ θ₁ θ₂ L : ℝ}

/-! ### A short weak link -/

/-- The boundary value `√n e^{iθ}` of the order parameter at an electrode. -/
noncomputable def electrodeValue (n θ : ℝ) : ℂ :=
  (√n : ℝ) * Complex.exp (θ * Complex.I)

/-- The current density `(q/m) Re(ψ̄(-iħ∂ - qa)ψ)` in one dimension. -/
noncomputable def linkCurrent (M : Material) (a : ℝ → ℝ) (ψ ψ' : ℝ → ℂ) (x : ℝ) : ℝ :=
  M.q / M.m * (M.ħ * (conj (ψ x) * ψ' x).im - M.q * a x * ‖ψ x‖ ^ 2)

/-- The critical current `I_c = qħ√(n₁n₂)/(mL)`; it has the sign of `q`. -/
noncomputable def criticalCurrent (M : Material) (n₁ n₂ L : ℝ) : ℝ :=
  M.q * M.ħ * √(n₁ * n₂) / (M.m * L)

/-- `linkCurrent` is the supercurrent of the theory for fields that depend on one coordinate. -/
theorem supercurrent_oneDim {x : Space} (hψ : HasDerivAt ψ (ψ' (x 0)) (x 0)) (a : ℝ → ℝ) :
    supercurrent M (fun y => ψ (y 0)) (fun y => ![a (y 0), 0, 0]) x 0
      = linkCurrent M a ψ ψ' (x 0) := by
  have h : (conj (ψ (x 0)) * kineticMomentum M (fun y => ![a (y 0), 0, 0])
        (fun y => ψ (y 0)) 0 x).re
      = M.ħ * (conj (ψ (x 0)) * ψ' (x 0)).im - M.q * a (x 0) * ‖ψ (x 0)‖ ^ 2 := by
    rw [kineticMomentum, partialDeriv_comp_first hψ]
    simp only [↓reduceIte, Matrix.cons_val_zero, Complex.sq_norm, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [supercurrent, h, linkCurrent]

theorem norm_electrodeValue {n : ℝ} (θ : ℝ) : ‖electrodeValue n θ‖ = √n := by
  rw [electrodeValue, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

theorem im_conj_electrodeValue_mul (hn : 0 ≤ n₁) :
    (conj (electrodeValue n₁ θ₁) * electrodeValue n₂ θ₂).im
      = √(n₁ * n₂) * Real.sin (θ₂ - θ₁) := by
  rw [Real.sqrt_mul hn, Real.sin_sub]
  simp only [electrodeValue, map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- **The Josephson current-phase relation** of a short link: if `ψ'' = 0` between the values
`√n₁ e^{iθ₁}` and `√n₂ e^{iθ₂}`, the current is `I_c sin(θ₂ - θ₁)` everywhere. -/
theorem weakLink_current (hL : L ≠ 0) (hn : 0 ≤ n₁) (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x, HasDerivAt ψ' 0 x) (h0 : ψ 0 = electrodeValue n₁ θ₁)
    (hL' : ψ L = electrodeValue n₂ θ₂) (x : ℝ) :
    linkCurrent M 0 ψ ψ' x = criticalCurrent M n₁ n₂ L * Real.sin (θ₂ - θ₁) := by
  have hc : ∀ y, ψ' y = ψ' 0 := fun y =>
    is_const_of_deriv_eq_zero (fun t => (hψ' t).differentiableAt) (fun t => (hψ' t).deriv) y 0
  have hlin : ∀ y, ψ y = ψ 0 + (y : ℂ) * ψ' 0 := by
    intro y
    have h : ∀ t, HasDerivAt (fun s => ψ s - (s : ℂ) * ψ' 0) 0 t := fun t => by
      have h := (hψ t).sub ((hasDerivAt_id t).ofReal_comp.mul_const (ψ' 0))
      rw [hc t, Complex.ofReal_one, one_mul, sub_self] at h
      exact h
    have := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) y 0
    rw [Complex.ofReal_zero, zero_mul, sub_zero, sub_eq_iff_eq_add] at this
    exact this
  have him : ∀ y, (conj (ψ y) * ψ' y).im = (conj (ψ 0) * ψ' 0).im := by
    intro y
    rw [hc y, hlin y, map_add, map_mul, Complex.conj_ofReal, add_mul, Complex.add_im,
      mul_assoc, Complex.im_ofReal_mul, mul_comm (conj (ψ' 0)), Complex.mul_conj,
      Complex.ofReal_im, mul_zero, add_zero]
  have h0L : L * (conj (ψ 0) * ψ' 0).im = (conj (ψ 0) * ψ L).im := by
    have h00 : (conj (ψ 0) * ψ 0).im = 0 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]
    rw [hlin L, mul_add, Complex.add_im, h00, zero_add, mul_left_comm, Complex.im_ofReal_mul]
  have hval : (conj (ψ x) * ψ' x).im = √(n₁ * n₂) * Real.sin (θ₂ - θ₁) / L := by
    rw [him, eq_div_iff hL, mul_comm, h0L, h0, hL', im_conj_electrodeValue_mul hn]
  have hm := M.m_pos.ne'
  rw [linkCurrent, hval, criticalCurrent, Pi.zero_apply]
  field_simp
  ring

/-- **With a vector potential** `a = χ'`: if the gauge transformed order parameter
`φ = e^{-iqχ/ħ} ψ` satisfies `φ'' = 0`, the current is `I_c` times the sine of the gauge invariant
phase difference `θ₂ - θ₁ - (q/ħ) ∫₀^L a`. -/
theorem weakLink_current_gauge {χ a : ℝ → ℝ} {φ φ' : ℝ → ℂ} (hL : L ≠ 0) (hn : 0 ≤ n₁)
    (hχ : ∀ x, HasDerivAt χ (a x) x) (hφ : ∀ x, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x, HasDerivAt φ' 0 x)
    (hψdef : ∀ x, ψ x = Complex.exp ((M.q * χ x / M.ħ : ℝ) * Complex.I) * φ x)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (h0 : ψ 0 = electrodeValue n₁ θ₁)
    (hL' : ψ L = electrodeValue n₂ θ₂) (x : ℝ) :
    linkCurrent M a ψ ψ' x = criticalCurrent M n₁ n₂ L
      * Real.sin (θ₂ - θ₁ - M.q * (χ L - χ 0) / M.ħ) := by
  have hħ := M.ħ_pos.ne'
  have hback : ∀ (y n θ : ℝ), ψ y = electrodeValue n θ →
      φ y = electrodeValue n (θ - M.q * χ y / M.ħ) := by
    intro y n θ h
    rw [hψdef] at h
    have he : Complex.exp ((M.q * χ y / M.ħ : ℝ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    refine mul_left_cancel₀ he (h.trans ?_)
    rw [electrodeValue, electrodeValue, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h := weakLink_current (M := M) hL hn hφ hφ' (hback 0 _ _ h0) (hback L _ _ hL') x
  have hang : θ₂ - M.q * χ L / M.ħ - (θ₁ - M.q * χ 0 / M.ħ)
      = θ₂ - θ₁ - M.q * (χ L - χ 0) / M.ħ := by ring
  rw [hang] at h
  rw [← h]
  set e : ℝ → ℂ := fun y => Complex.exp ((M.q * χ y / M.ħ : ℝ) * Complex.I) with he
  have hed : HasDerivAt e (e x * ((M.q * a x / M.ħ : ℝ) * Complex.I)) x :=
    ((((hχ x).const_mul M.q).div_const M.ħ).ofReal_comp.mul_const Complex.I).cexp
  have hψ'eq : ψ' x = e x * ((M.q * a x / M.ħ : ℝ) * Complex.I) * φ x + e x * φ' x := by
    have h1 : ψ = e * φ := funext fun y => by rw [hψdef, Pi.mul_apply]
    have h2 := hed.mul (hφ x)
    rw [← h1] at h2
    exact (hψ x).unique h2
  have hee : conj (e x) * e x = 1 := by
    rw [mul_comm, Complex.mul_conj']
    simp only [he, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]
  have hn2 : ‖ψ x‖ = ‖φ x‖ := by
    rw [hψdef, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hprod : conj (ψ x) * ψ' x
      = conj (φ x) * φ' x + (M.q * a x / M.ħ : ℝ) * Complex.I * (conj (φ x) * φ x) := by
    have h1 : ψ x = e x * φ x := hψdef x
    rw [h1, hψ'eq, map_mul]
    linear_combination (conj (φ x) * φ' x
      + (M.q * a x / M.ħ : ℝ) * Complex.I * (conj (φ x) * φ x)) * hee
  have him : (conj (ψ x) * ψ' x).im
      = (conj (φ x) * φ' x).im + M.q * a x / M.ħ * ‖φ x‖ ^ 2 := by
    rw [hprod, mul_comm (conj (φ x)) (φ x), Complex.mul_conj']
    simp only [← Complex.ofReal_pow, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero, sub_self, zero_add]
  rw [linkCurrent, linkCurrent, him, hn2, Pi.zero_apply]
  field_simp
  ring

/-! ### The short link as a limit of the Ginzburg–Landau equation -/

section FullEquation

variable (M)

/-- The first Ginzburg–Landau equation in one dimension without vector potential, on `[0, L]`. -/
structure IsLinkSolution (L : ℝ) (ψ ψ' ψ'' : ℝ → ℂ) : Prop where
  hasDerivAt : ∀ x ∈ Icc 0 L, HasDerivAt ψ (ψ' x) x
  hasDerivAt_deriv : ∀ x ∈ Icc 0 L, HasDerivAt ψ' (ψ'' x) x
  equation : ∀ x ∈ Icc 0 L,
    -(M.ħ ^ 2 / (2 * M.m) : ℝ) * ψ'' x + M.α * ψ x + (M.β * ‖ψ x‖ ^ 2 : ℝ) * ψ x = 0

variable {M}

/-- The equation has solutions: the homogeneous condensate `√(-α/β)`. -/
theorem isLinkSolution_const (hα : M.α ≤ 0) (L : ℝ) :
    IsLinkSolution M L (fun _ => (√(-M.α / M.β) : ℝ)) (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun x _ => hasDerivAt_const _ _, fun x _ => hasDerivAt_const _ _, fun x _ => ?_⟩
  have h : M.β * ‖((√(-M.α / M.β) : ℝ) : ℂ)‖ ^ 2 = -M.α := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (div_nonneg (neg_nonneg.2 hα) M.β_pos.le), mul_div_cancel₀ _ M.β_pos.ne']
  rw [h]
  push_cast
  ring

theorem IsLinkSolution.second_eq (h : IsLinkSolution M L ψ ψ' ψ'') {x : ℝ} (hx : x ∈ Icc 0 L) :
    ψ'' x = (2 * M.m / M.ħ ^ 2 * (M.α + M.β * ‖ψ x‖ ^ 2) : ℝ) * ψ x := by
  have hm : (M.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 M.m_pos.ne'
  have hħ : (M.ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 M.ħ_pos.ne'
  have he := h.equation x hx
  push_cast at he ⊢
  field_simp at he ⊢
  linear_combination -he

/-- **Maximum principle**: the density in the link is not larger than at the electrodes and than
the bulk value `-α/β`. -/
theorem IsLinkSolution.norm_sq_le (h : IsLinkSolution M L ψ ψ' ψ'') {N : ℝ} (hN0 : 0 ≤ N)
    (hN : -M.α / M.β ≤ N) (h0 : ‖ψ 0‖ ^ 2 ≤ N) (hL : ‖ψ L‖ ^ 2 ≤ N) (hLpos : 0 ≤ L) :
    ∀ x ∈ Icc 0 L, ‖ψ x‖ ^ 2 ≤ N := by
  set u : ℝ → ℝ := fun x => ‖ψ x‖ ^ 2 with hu
  have hud : ∀ x ∈ Icc 0 L, HasDerivAt u (2 * inner ℝ (ψ x) (ψ' x)) x := fun x hx =>
    (h.hasDerivAt x hx).norm_sq
  have huc : ContinuousOn u (Icc 0 L) := fun x hx => (hud x hx).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hLpos⟩ huc
  intro x hx
  refine le_trans (hmax hx) (le_of_not_gt fun hzN => ?_)
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact h0.not_gt hzN
  have hzL : z ≠ L := by
    rintro rfl
    exact hL.not_gt hzN
  have hzI : z ∈ Ioo 0 L := ⟨hz.1.lt_of_ne' hz0, hz.2.lt_of_ne hzL⟩
  have hlm : IsLocalMax u z := hmax.isLocalMax (Icc_mem_nhds hzI.1 hzI.2)
  have hd1 : deriv u =ᶠ[𝓝 z] fun t => 2 * inner ℝ (ψ t) (ψ' t) := by
    filter_upwards [Ioo_mem_nhds hzI.1 hzI.2] with t ht
    exact (hud t (Ioo_subset_Icc_self ht)).deriv
  have hd2 : HasDerivAt (fun t => 2 * inner ℝ (ψ t) (ψ' t))
      (2 * (inner ℝ (ψ z) (ψ'' z) + inner ℝ (ψ' z) (ψ' z))) z :=
    ((h.hasDerivAt z hz).inner ℝ (h.hasDerivAt_deriv z hz)).const_mul 2
  have hin : inner ℝ (ψ z) (ψ'' z) = 2 * M.m / M.ħ ^ 2 * (M.α + M.β * u z) * u z := by
    have h1 : ψ'' z = (2 * M.m / M.ħ ^ 2 * (M.α + M.β * ‖ψ z‖ ^ 2)) • ψ z := by
      rw [h.second_eq hz, Complex.real_smul]
    rw [h1, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hpos : 0 < deriv (deriv u) z := by
    rw [hd1.deriv_eq, hd2.deriv, hin]
    have huz : 0 < u z := hN0.trans_lt hzN
    have hb : 0 < M.α + M.β * u z := by
      have h1 := (div_lt_iff₀ M.β_pos).1 (hN.trans_lt hzN)
      linarith
    have hm := M.m_pos
    have hħ := M.ħ_pos
    have h2 : 0 < 2 * M.m / M.ħ ^ 2 * (M.α + M.β * u z) * u z := by positivity
    have h3 : 0 ≤ inner ℝ (ψ' z) (ψ' z) := real_inner_self_nonneg
    linarith
  have hmin : IsLocalMin u z :=
    isLocalMin_of_deriv_deriv_pos hpos hlm.deriv_eq_zero (hud z hz).continuousAt
  have hconst : u =ᶠ[𝓝 z] fun _ => u z := by
    filter_upwards [hlm, hmin] with t h1 h2
    exact le_antisymm h1 h2
  have h0' : deriv (deriv u) z = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  exact hpos.ne' h0'

/-- In one dimension the current of a solution does not depend on the point. -/
theorem IsLinkSolution.linkCurrent_eq (h : IsLinkSolution M L ψ ψ' ψ'') :
    ∀ x ∈ Icc 0 L, linkCurrent M 0 ψ ψ' x = linkCurrent M 0 ψ ψ' 0 := by
  have hd : ∀ x ∈ Icc 0 L, HasDerivAt (fun x => (conj (ψ x) * ψ' x).im) 0 x := by
    intro x hx
    have hc : HasDerivAt (fun y => conj (ψ y)) (conj (ψ' x)) x :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x (h.hasDerivAt x hx)
    have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hc.mul (h.hasDerivAt_deriv x hx))
    refine h1.congr_deriv ?_
    have h2 : (conj (ψ' x) * ψ' x).im = 0 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]
    have h3 : (conj (ψ x) * ψ'' x).im = 0 := by
      rw [h.second_eq hx, mul_left_comm, mul_comm (conj (ψ x)), Complex.im_ofReal_mul,
        Complex.mul_conj, Complex.ofReal_im, mul_zero]
    rw [Complex.imCLM_apply, Complex.add_im, h2, h3, add_zero]
  intro x hx
  have hc := constant_of_has_deriv_right_zero
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) x hx
  simp only [linkCurrent, hc, Pi.zero_apply, mul_zero, zero_mul, sub_zero]

/-- **The limit of a short link**: for every solution of the full equation with the electrode
values at the ends, the current differs from `I_c sin(θ₂ - θ₁)` by at most
`(|q|ħ/m) √n₁ K L`, with `K = (2m/ħ²)(|α| + βN)√N` and `N = max (max n₁ n₂) (-α/β)`. -/
theorem abs_current_sub_le (h : IsLinkSolution M L ψ ψ' ψ'') (hL : 0 < L) (hn₁ : 0 ≤ n₁)
    (hn₂ : 0 ≤ n₂) (h0 : ψ 0 = electrodeValue n₁ θ₁) (hL' : ψ L = electrodeValue n₂ θ₂) {x : ℝ}
    (hx : x ∈ Icc 0 L) :
    |linkCurrent M 0 ψ ψ' x - criticalCurrent M n₁ n₂ L * Real.sin (θ₂ - θ₁)|
      ≤ |M.q| * M.ħ / M.m * √n₁
        * (2 * M.m / M.ħ ^ 2 * (|M.α| + M.β * max (max n₁ n₂) (-M.α / M.β))
          * √(max (max n₁ n₂) (-M.α / M.β))) * L := by
  set N : ℝ := max (max n₁ n₂) (-M.α / M.β) with hN
  have hN0 : 0 ≤ N := hn₁.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hm := M.m_pos
  have hħ := M.ħ_pos
  have hβ := M.β_pos
  set K : ℝ := 2 * M.m / M.ħ ^ 2 * (|M.α| + M.β * N) * √N with hK
  have hsq : ∀ (n θ : ℝ), 0 ≤ n → ‖electrodeValue n θ‖ ^ 2 = n := fun n θ hn => by
    rw [norm_electrodeValue, Real.sq_sqrt hn]
  have hbound := h.norm_sq_le hN0 (le_max_right _ _)
    (by rw [h0, hsq _ _ hn₁]; exact (le_max_left _ _).trans (le_max_left _ _))
    (by rw [hL', hsq _ _ hn₂]; exact (le_max_right _ _).trans (le_max_left _ _)) hL.le
  have h2 : ∀ t ∈ Icc 0 L, ‖ψ'' t‖ ≤ K := by
    intro t ht
    have hu := hbound t ht
    have h1 : ‖ψ t‖ ≤ √N := (Real.le_sqrt (norm_nonneg _) hN0).2 hu
    have h2 : |M.α + M.β * ‖ψ t‖ ^ 2| ≤ |M.α| + M.β * N := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_of_nonneg (mul_nonneg hβ.le (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left hu hβ.le
    have hc : 0 ≤ 2 * M.m / M.ħ ^ 2 := by positivity
    rw [h.second_eq ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc,
      hK]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 hc) h1 (norm_nonneg _)
      (mul_nonneg hc (add_nonneg (abs_nonneg _) (mul_nonneg hβ.le hN0)))
  have hslope := norm_deriv_sub_slope_le hL h.hasDerivAt h.hasDerivAt_deriv h2
  set D : ℂ := ψ' 0 - L⁻¹ • (ψ L - ψ 0) with hD
  have h00 : (conj (ψ 0) * ψ 0).im = 0 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]
  have hsplit : (conj (ψ 0) * ψ' 0).im
      = √(n₁ * n₂) * Real.sin (θ₂ - θ₁) / L + (conj (ψ 0) * D).im := by
    have h1 : ψ' 0 = (L⁻¹ : ℝ) * (ψ L - ψ 0) + D := by
      rw [hD, Complex.real_smul]
      ring
    rw [h1, mul_add, Complex.add_im, mul_left_comm, Complex.im_ofReal_mul, mul_sub,
      Complex.sub_im, h00, sub_zero, h0, hL', im_conj_electrodeValue_mul hn₁,
      inv_mul_eq_div]
  have hdiff : linkCurrent M 0 ψ ψ' x - criticalCurrent M n₁ n₂ L * Real.sin (θ₂ - θ₁)
      = M.q * M.ħ / M.m * (conj (ψ 0) * D).im := by
    rw [h.linkCurrent_eq x hx, linkCurrent, criticalCurrent, hsplit, Pi.zero_apply]
    have hm' := hm.ne'
    have hL0 := hL.ne'
    field_simp
    ring
  have him : |(conj (ψ 0) * D).im| ≤ √n₁ * (K * L) := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, h0, norm_electrodeValue]
    exact mul_le_mul_of_nonneg_left hslope (Real.sqrt_nonneg _)
  rw [hdiff, abs_mul, abs_div, abs_mul, abs_of_pos hħ, abs_of_pos hm]
  refine (mul_le_mul_of_nonneg_left him (by positivity)).trans_eq ?_
  ring

end FullEquation

/-! ### Two coupled condensates -/

/-- **Feynman's model** of a junction: two condensates with amplitudes `ψ₁`, `ψ₂`, energies `E₁`,
`E₂` and coupling `K`, obeying the Schrödinger equation of a two-state system. A description of
the system, used as an input. -/
structure IsCoupledCondensates (ħ E₁ E₂ K : ℝ) (ψ₁ ψ₂ : ℝ → ℂ) : Prop where
  ħ_pos : 0 < ħ
  first : ∀ t, HasDerivAt ψ₁ (-(Complex.I / ħ) * (E₁ * ψ₁ t + K * ψ₂ t)) t
  second : ∀ t, HasDerivAt ψ₂ (-(Complex.I / ħ) * (E₂ * ψ₂ t + K * ψ₁ t)) t

/-- The equations have solutions: the symmetric state `ψ₁ = ψ₂ = e^{-i(E+K)t/ħ}`. -/
theorem isCoupledCondensates_symmetric {ħ : ℝ} (hħ : 0 < ħ) (E K : ℝ) :
    IsCoupledCondensates ħ E E K (fun t => Complex.exp (-(Complex.I / ħ) * (E + K) * t))
      (fun t => Complex.exp (-(Complex.I / ħ) * (E + K) * t)) := by
  have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-(Complex.I / ħ) * (E + K) * t))
      (-(Complex.I / ħ) * (E * Complex.exp (-(Complex.I / ħ) * (E + K) * t)
        + K * Complex.exp (-(Complex.I / ħ) * (E + K) * t))) t := by
    intro t
    have h := ((hasDerivAt_id t).ofReal_comp.const_mul (-(Complex.I / ħ) * (E + K))).cexp
    refine h.congr_deriv ?_
    simp only [id_eq, Complex.ofReal_one]
    ring
  exact ⟨hħ, h, h⟩

namespace IsCoupledCondensates

variable {ħ E₁ E₂ K : ℝ} {ψ₁ ψ₂ : ℝ → ℂ}

theorem symm (h : IsCoupledCondensates ħ E₁ E₂ K ψ₁ ψ₂) :
    IsCoupledCondensates ħ E₂ E₁ K ψ₂ ψ₁ :=
  ⟨h.ħ_pos, h.second, h.first⟩

/-- **The current through the junction**: `d|ψ₁|²/dt = (2K/ħ) Im(ψ̄₁ψ₂)`. -/
theorem hasDerivAt_normSq (h : IsCoupledCondensates ħ E₁ E₂ K ψ₁ ψ₂) (t : ℝ) :
    HasDerivAt (fun s => ‖ψ₁ s‖ ^ 2) (2 * K / ħ * (conj (ψ₁ t) * ψ₂ t).im) t := by
  refine (h.first t).norm_sq.congr_deriv ?_
  have hħ := h.ħ_pos.ne'
  simp only [Complex.inner, neg_mul, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.add_re, Complex.add_im, Complex.div_ofReal_re,
    Complex.div_ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  field_simp
  ring

/-- With phases, `d|ψ₁|²/dt = (2K/ħ) |ψ₁||ψ₂| sin(φ₂ - φ₁)`. -/
theorem hasDerivAt_normSq_sin (h : IsCoupledCondensates ħ E₁ E₂ K ψ₁ ψ₂) {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : ∀ t, ψ₁ t = ‖ψ₁ t‖ * Complex.exp (φ₁ t * Complex.I))
    (h₂ : ∀ t, ψ₂ t = ‖ψ₂ t‖ * Complex.exp (φ₂ t * Complex.I)) (t : ℝ) :
    HasDerivAt (fun s => ‖ψ₁ s‖ ^ 2)
      (2 * K / ħ * (‖ψ₁ t‖ * ‖ψ₂ t‖ * Real.sin (φ₂ t - φ₁ t))) t := by
  refine (h.hasDerivAt_normSq t).congr_deriv (congrArg (2 * K / ħ * ·) ?_)
  have hp : ∀ (r s a b : ℝ), (conj ((r : ℂ) * Complex.exp (a * Complex.I))
      * ((s : ℂ) * Complex.exp (b * Complex.I))).im = r * s * Real.sin (b - a) := by
    intro r s a b
    rw [Real.sin_sub]
    simp only [map_mul, Complex.conj_ofReal, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  conv_lhs => rw [h₁ t, h₂ t]
  exact hp _ _ _ _

/-- The rate of the phase of the first condensate:
`dφ₁/dt = -(E₁ + K (|ψ₂|/|ψ₁|) cos(φ₂ - φ₁))/ħ`. -/
theorem deriv_phase (h : IsCoupledCondensates ħ E₁ E₂ K ψ₁ ψ₂) {φ₁ φ₂ : ℝ → ℝ} {t d : ℝ}
    (h₁ : ∀ s, ψ₁ s = ‖ψ₁ s‖ * Complex.exp (φ₁ s * Complex.I))
    (h₂ : ψ₂ t = ‖ψ₂ t‖ * Complex.exp (φ₂ t * Complex.I)) (h0 : ψ₁ t ≠ 0)
    (hd : HasDerivAt φ₁ d t) : d = -(E₁ + K * (‖ψ₂ t‖ / ‖ψ₁ t‖) * Real.cos (φ₂ t - φ₁ t)) / ħ := by
  have hr : DifferentiableAt ℝ (fun s => ‖ψ₁ s‖) t :=
    (h.first t).differentiableAt.norm ℝ h0
  set r' := deriv (fun s => ‖ψ₁ s‖) t with hr'
  have h3 : HasDerivAt ψ₁ (r' * Complex.exp (φ₁ t * Complex.I)
      + ‖ψ₁ t‖ * (Complex.exp (φ₁ t * Complex.I) * (d * Complex.I))) t := by
    have h3 := hr.hasDerivAt.ofReal_comp.mul (hd.ofReal_comp.mul_const Complex.I).cexp
    have he : ψ₁ = (fun s => ((‖ψ₁ s‖ : ℝ) : ℂ)) * fun s => Complex.exp (φ₁ s * Complex.I) := by
      funext s
      rw [Pi.mul_apply, ← h₁]
    rw [← he] at h3
    exact h3
  have h4 := (h.first t).unique h3
  have hn : ‖ψ₁ t‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hh := h.ħ_pos.ne'
  set e₁ := Complex.exp (φ₁ t * Complex.I) with he1
  have he : e₁ ≠ 0 := Complex.exp_ne_zero _
  have hrel : Complex.exp (φ₂ t * Complex.I)
      = e₁ * Complex.exp ((φ₂ t - φ₁ t : ℝ) * Complex.I) := by
    rw [he1, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h5 : -(Complex.I / ħ) * (E₁ * ‖ψ₁ t‖
        + K * (‖ψ₂ t‖ * Complex.exp ((φ₂ t - φ₁ t : ℝ) * Complex.I)))
      = r' + ‖ψ₁ t‖ * (d * Complex.I) := by
    refine mul_left_cancel₀ he ?_
    have h6 : ψ₁ t = ‖ψ₁ t‖ * e₁ := h₁ t
    have h7 : ψ₂ t = ‖ψ₂ t‖ * (e₁ * Complex.exp ((φ₂ t - φ₁ t : ℝ) * Complex.I)) := by
      rw [← hrel]
      exact h₂
    linear_combination h4 + (Complex.I / ħ * E₁) * h6 + (Complex.I / ħ * K) * h7
  have h8 := congrArg Complex.im h5
  simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.add_re,
    Complex.add_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, mul_zero, zero_div, sub_zero, add_zero, zero_add,
    mul_one, one_div] at h8
  field_simp at h8 ⊢
  linear_combination -h8

/-- **The second Josephson relation**: at an instant at which the densities are equal,
`d(φ₂ - φ₁)/dt = (E₁ - E₂)/ħ`. -/
theorem hasDerivAt_phase_sub (h : IsCoupledCondensates ħ E₁ E₂ K ψ₁ ψ₂) {φ₁ φ₂ : ℝ → ℝ} {t : ℝ}
    (h₁ : ∀ s, ψ₁ s = ‖ψ₁ s‖ * Complex.exp (φ₁ s * Complex.I))
    (h₂ : ∀ s, ψ₂ s = ‖ψ₂ s‖ * Complex.exp (φ₂ s * Complex.I)) (hd₁ : DifferentiableAt ℝ φ₁ t)
    (hd₂ : DifferentiableAt ℝ φ₂ t) (heq : ‖ψ₁ t‖ = ‖ψ₂ t‖) (h0 : ψ₁ t ≠ 0) :
    HasDerivAt (fun s => φ₂ s - φ₁ s) ((E₁ - E₂) / ħ) t := by
  have h0' : ψ₂ t ≠ 0 := norm_ne_zero_iff.1 (heq ▸ norm_ne_zero_iff.2 h0)
  have e₁ := h.deriv_phase h₁ (h₂ t) h0 hd₁.hasDerivAt
  have e₂ := h.symm.deriv_phase h₂ (h₁ t) h0' hd₂.hasDerivAt
  refine (hd₂.hasDerivAt.sub hd₁.hasDerivAt).congr_deriv ?_
  have hn : ‖ψ₂ t‖ ≠ 0 := norm_ne_zero_iff.2 h0'
  have hcos : Real.cos (φ₁ t - φ₂ t) = Real.cos (φ₂ t - φ₁ t) := by
    rw [← Real.cos_neg, neg_sub]
  rw [e₁, e₂, heq, div_self hn, hcos]
  ring

/-- **Equal densities do not persist** in the two-state model: if `|ψ₁| = |ψ₂| ≠ 0` on an open set
of times and `K ≠ 0`, then `E₁ = E₂`. -/
theorem energy_eq_of_norm_eq (h : IsCoupledCondensates ħ E₁ E₂ K ψ₁ ψ₂) (hK : K ≠ 0) {s : Set ℝ}
    (hs : IsOpen s) (heq : ∀ t ∈ s, ‖ψ₁ t‖ = ‖ψ₂ t‖) {t : ℝ} (ht : t ∈ s) (h0 : ψ₁ t ≠ 0) :
    E₁ = E₂ := by
  have hħ := h.ħ_pos.ne'
  set w : ℝ → ℂ := fun t => conj (ψ₁ t) * ψ₂ t with hw
  have him : ∀ u ∈ s, (w u).im = 0 := by
    intro u hu
    have h1 := h.hasDerivAt_normSq u
    have h2 := h.symm.hasDerivAt_normSq u
    have h3 : (fun v => ‖ψ₁ v‖ ^ 2) =ᶠ[𝓝 u] fun v => ‖ψ₂ v‖ ^ 2 := by
      filter_upwards [hs.mem_nhds hu] with v hv
      rw [heq v hv]
    have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
    have h5 : (conj (ψ₂ u) * ψ₁ u).im = -(w u).im := by
      simp only [hw, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [h5] at h4
    have h6 : 4 * K / ħ * (w u).im = 0 := by
      simp only [hw] at h4 ⊢
      linear_combination h4
    exact (mul_eq_zero.1 h6).resolve_left (div_ne_zero (mul_ne_zero four_ne_zero hK) hħ)
  have hwd : HasDerivAt w (Complex.I / ħ * ((E₁ - E₂) * w t
      + K * ((‖ψ₂ t‖ ^ 2 : ℝ) - (‖ψ₁ t‖ ^ 2 : ℝ)))) t := by
    have hc : HasDerivAt (fun y => conj (ψ₁ y))
        (conj (-(Complex.I / ħ) * (E₁ * ψ₁ t + K * ψ₂ t))) t :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t (h.first t)
    refine (hc.mul (h.second t)).congr_deriv ?_
    simp only [hw, map_mul, map_neg, map_add, map_div₀, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have hzero : (fun u => (w u).im) =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [hs.mem_nhds ht] with u hu
    exact him u hu
  have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hwd
  have h2 := h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero)
  rw [heq t ht, sub_self, mul_zero, add_zero, Complex.imCLM_apply] at h2
  have h3 : (Complex.I / ħ * ((E₁ - E₂) * w t)).im = (E₁ - E₂) / ħ * (w t).re := by
    simp only [Complex.mul_im, Complex.mul_re, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [h3] at h2
  have hre : (w t).re ≠ 0 := by
    intro hr
    have hw0 : w t = 0 := Complex.ext hr (him t ht)
    have h2' : ψ₂ t ≠ 0 := norm_ne_zero_iff.1 (heq t ht ▸ norm_ne_zero_iff.2 h0)
    exact mul_ne_zero ((map_ne_zero _).2 h0) h2' hw0
  have h4 := (mul_eq_zero.1 h2).resolve_right hre
  rw [div_eq_zero_iff, or_iff_left hħ, sub_eq_zero] at h4
  exact h4

end IsCoupledCondensates

/-- **The alternating current**: if the phase difference grows at the rate `qV/ħ`, the current
`I_c sin δ` has the period `2πħ/(qV)`, the frequency `qV/h`. -/
theorem periodic_current_of_voltage {ħ q V Ic : ℝ} {δ : ℝ → ℝ} (hħ : ħ ≠ 0)
    (h : ∀ t, HasDerivAt δ (q * V / ħ) t) :
    (∀ t, δ t = δ 0 + q * V / ħ * t) ∧
      Function.Periodic (fun t => Ic * Real.sin (δ t)) (2 * π * ħ / (q * V)) := by
  have hlin : ∀ t, δ t = δ 0 + q * V / ħ * t := by
    intro t
    have hd : ∀ s, HasDerivAt (fun s => δ s - q * V / ħ * s) 0 s := fun s => by
      have h' := (h s).sub ((hasDerivAt_id s).const_mul (q * V / ħ))
      rw [mul_one, sub_self] at h'
      exact h'
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
      t 0
    rw [mul_zero, sub_zero, sub_eq_iff_eq_add] at this
    exact this
  refine ⟨hlin, fun t => ?_⟩
  rcases eq_or_ne (q * V) 0 with h0 | h0
  · simp only [h0, div_zero, add_zero]
  have he : δ (t + 2 * π * ħ / (q * V)) = δ t + 2 * π := by
    rw [hlin, hlin t, mul_add, ← add_assoc]
    have hq := left_ne_zero_of_mul h0
    have hV := right_ne_zero_of_mul h0
    field_simp
  simp only [he, Real.sin_add_two_pi]

/-! ### Two junctions in a loop -/

/-- **The interference of two junctions.** With gauge invariant phase differences `δa`, `δb`
across the two junctions, both counted from the same electrode to the other, and
`δa - δb = 2πn - qΦ/ħ` from the loop, the total current `I_c (sin δa + sin δb)` is
`2 I_c cos(qΦ/(2ħ)) sin(δa + qΦ/(2ħ))`. -/
theorem squidCurrent_eq {ħ q Φ Ic δa δb : ℝ} {n : ℤ} (h : δa - δb = 2 * π * n - q * Φ / ħ) :
    Ic * Real.sin δa + Ic * Real.sin δb
      = 2 * Ic * Real.cos (q * Φ / (2 * ħ)) * Real.sin (δa + q * Φ / (2 * ħ)) := by
  have hhalf : q * Φ / (2 * ħ) = q * Φ / ħ / 2 := by ring
  rw [hhalf]
  set c := q * Φ / ħ / 2 with hc
  have h2 : q * Φ / ħ = 2 * c := by
    rw [hc]
    ring
  have hb : δb = (δa + c) + c - n * (2 * π) := by
    rw [h2] at h
    linear_combination -h
  have ha : δa = (δa + c) - c := by ring
  rw [hb, Real.sin_sub_int_mul_two_pi, Real.sin_add]
  conv_lhs => arg 1; arg 2; arg 1; rw [ha]
  rw [Real.sin_sub]
  ring

/-- **The largest current through two junctions** is `2 |I_c| |cos(qΦ/(2ħ))|`. -/
theorem isGreatest_squidCurrent (ħ q Φ Ic : ℝ) (n : ℤ) :
    IsGreatest (range fun δa => Ic * Real.sin δa
        + Ic * Real.sin (δa - (2 * π * n - q * Φ / ħ)))
      (2 * |Ic| * |Real.cos (q * Φ / (2 * ħ))|) := by
  have he : ∀ δa, Ic * Real.sin δa + Ic * Real.sin (δa - (2 * π * n - q * Φ / ħ))
      = 2 * Ic * Real.cos (q * Φ / (2 * ħ)) * Real.sin (δa + q * Φ / (2 * ħ)) := fun δa =>
    squidCurrent_eq (n := n) (by ring)
  have habs : |2 * Ic * Real.cos (q * Φ / (2 * ħ))|
      = 2 * |Ic| * |Real.cos (q * Φ / (2 * ħ))| := by
    rw [abs_mul, abs_mul, abs_two]
  constructor
  · rcases le_total 0 (2 * Ic * Real.cos (q * Φ / (2 * ħ))) with h | h
    · refine ⟨π / 2 - q * Φ / (2 * ħ), ?_⟩
      simp only [he]
      rw [sub_add_cancel, Real.sin_pi_div_two, mul_one, ← habs, abs_of_nonneg h]
    · refine ⟨-(π / 2) - q * Φ / (2 * ħ), ?_⟩
      simp only [he]
      rw [sub_add_cancel, Real.sin_neg, Real.sin_pi_div_two, mul_neg_one, ← habs,
        abs_of_nonpos h]
  · refine forall_mem_range.2 fun δa => ?_
    rw [he, ← habs]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- **A loop with two junctions** and no supercurrent in its arms: with `δa` the phase difference
along the first junction and `δb` against the direction of the loop along the second,
`δa - δb = 2πn - qΦ/ħ` with `Φ = ∮ A·dl`. -/
theorem exists_int_phase_sub_of_loop {ψ : Space → ℂ} {A : Space → Space} {γ : ℝ → Space}
    {a b c d : ℝ} (hψ : ContDiff ℝ 1 ψ) (hA : Continuous A) (hγ : ContDiff ℝ 1 γ)
    (hloop : γ 0 = γ 1) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ψ (γ t) ≠ 0) (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 1)
    (hj : ∀ t ∈ Icc 0 a ∪ Icc b c ∪ Icc d 1, supercurrent M ψ A (γ t) = 0) :
    ∃ n : ℤ, phaseDifference M ψ A γ a b - -phaseDifference M ψ A γ c d
      = 2 * π * n - M.q * circulation A γ 0 1 / M.ħ := by
  obtain ⟨n, hn⟩ := phaseDifference_add hψ hA hγ hloop h0 ha hab hbc hcd hd hj
  refine ⟨n, ?_⟩
  rw [sub_neg_eq_add, hn, div_mul_eq_mul_div]

end PhysicsMath.CondensedMatter.Superconductivity
