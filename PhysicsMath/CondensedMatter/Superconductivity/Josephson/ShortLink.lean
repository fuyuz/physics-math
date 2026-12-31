module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.CondensedMatter.Superconductivity.FluxQuantization
public import PhysicsMath.CondensedMatter.Superconductivity.OneDimensional
public import PhysicsMath.Mathematics.SecondDerivativeBound

/-!
# The Josephson current of a short weak link

The supercurrent through a short link, from the linearized and from the full Ginzburg–Landau
equation. See `Josephson.lean`.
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

/-- The critical current `I_c = qħ√(n₁n₂)/(mL)`; it has the sign of `q`. -/
noncomputable def criticalCurrent (M : Material) (n₁ n₂ L : ℝ) : ℝ :=
  M.q * M.ħ * √(n₁ * n₂) / (M.m * L)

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

/-- **The Josephson current-phase relation** of a short link: if `ψ'' = 0` in the link `[0, L]`,
between the values `√n₁ e^{iθ₁}` and `√n₂ e^{iθ₂}`, the current in it is `I_c sin(θ₂ - θ₁)`. -/
theorem weakLink_current (hL : 0 < L) (hn : 0 ≤ n₁)
    (hψ : ∀ x ∈ Icc 0 L, HasDerivAt ψ (ψ' x) x) (hψ' : ∀ x ∈ Icc 0 L, HasDerivAt ψ' 0 x)
    (h0 : ψ 0 = electrodeValue n₁ θ₁) (hL' : ψ L = electrodeValue n₂ θ₂) {x : ℝ}
    (hx : x ∈ Icc 0 L) :
    linkCurrent M 0 ψ ψ' x = criticalCurrent M n₁ n₂ L * Real.sin (θ₂ - θ₁) := by
  have hconst : ∀ {f : ℝ → ℂ}, (∀ t ∈ Icc 0 L, HasDerivAt f 0 t) → ∀ y ∈ Icc 0 L, f y = f 0 :=
    fun h => constant_of_has_deriv_right_zero
      (fun t ht => (h t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
  have hc : ∀ y ∈ Icc 0 L, ψ' y = ψ' 0 := hconst hψ'
  have hlin : ∀ y ∈ Icc 0 L, ψ y = ψ 0 + (y : ℂ) * ψ' 0 := by
    intro y hy
    have h : ∀ t ∈ Icc 0 L, HasDerivAt (fun s => ψ s - (s : ℂ) * ψ' 0) 0 t := fun t ht => by
      have h := (hψ t ht).sub ((hasDerivAt_id t).ofReal_comp.mul_const (ψ' 0))
      rw [hc t ht, Complex.ofReal_one, one_mul, sub_self] at h
      exact h
    have := hconst h y hy
    rw [Complex.ofReal_zero, zero_mul, sub_zero, sub_eq_iff_eq_add] at this
    exact this
  have him : ∀ y ∈ Icc 0 L, (conj (ψ y) * ψ' y).im = (conj (ψ 0) * ψ' 0).im := by
    intro y hy
    rw [hc y hy, hlin y hy, map_add, map_mul, Complex.conj_ofReal, add_mul, Complex.add_im,
      mul_assoc, Complex.im_ofReal_mul, mul_comm (conj (ψ' 0)), Complex.mul_conj,
      Complex.ofReal_im, mul_zero, add_zero]
  have h0L : L * (conj (ψ 0) * ψ' 0).im = (conj (ψ 0) * ψ L).im := by
    have h00 : (conj (ψ 0) * ψ 0).im = 0 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]
    rw [hlin L (right_mem_Icc.2 hL.le), mul_add, Complex.add_im, h00, zero_add, mul_left_comm,
      Complex.im_ofReal_mul]
  have hval : (conj (ψ x) * ψ' x).im = √(n₁ * n₂) * Real.sin (θ₂ - θ₁) / L := by
    rw [him x hx, eq_div_iff hL.ne', mul_comm, h0L, h0, hL', im_conj_electrodeValue_mul hn]
  have hm := M.m_pos.ne'
  rw [linkCurrent, hval, criticalCurrent, Pi.zero_apply]
  field_simp
  ring

/-- **With a vector potential** `a = χ'`: if the gauge transformed order parameter
`φ = e^{-iqχ/ħ} ψ` satisfies `φ'' = 0`, the current is `I_c` times the sine of the gauge invariant
phase difference `θ₂ - θ₁ - (q/ħ) ∫₀^L a`. Everything is asked for in the link `[0, L]` only. -/
theorem weakLink_current_gauge {χ a : ℝ → ℝ} {φ φ' : ℝ → ℂ} (hL : 0 < L) (hn : 0 ≤ n₁)
    (hχ : ∀ x ∈ Icc 0 L, HasDerivAt χ (a x) x) (hφ : ∀ x ∈ Icc 0 L, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Icc 0 L, HasDerivAt φ' 0 x)
    (hψdef : ∀ x ∈ Icc 0 L, ψ x = Complex.exp ((M.q * χ x / M.ħ : ℝ) * Complex.I) * φ x)
    (hψ : ∀ x ∈ Icc 0 L, HasDerivAt ψ (ψ' x) x) (h0 : ψ 0 = electrodeValue n₁ θ₁)
    (hL' : ψ L = electrodeValue n₂ θ₂) {x : ℝ} (hx : x ∈ Icc 0 L) :
    linkCurrent M a ψ ψ' x = criticalCurrent M n₁ n₂ L
      * Real.sin (θ₂ - θ₁ - M.q * (χ L - χ 0) / M.ħ) := by
  have hħ := M.ħ_pos.ne'
  have hback : ∀ y ∈ Icc 0 L, ∀ n θ : ℝ, ψ y = electrodeValue n θ →
      φ y = electrodeValue n (θ - M.q * χ y / M.ħ) := by
    intro y hy n θ h
    rw [hψdef y hy] at h
    have he : Complex.exp ((M.q * χ y / M.ħ : ℝ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    refine mul_left_cancel₀ he (h.trans ?_)
    rw [electrodeValue, electrodeValue, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h := weakLink_current (M := M) hL hn hφ hφ'
    (hback 0 (left_mem_Icc.2 hL.le) _ _ h0) (hback L (right_mem_Icc.2 hL.le) _ _ hL') hx
  have hang : θ₂ - M.q * χ L / M.ħ - (θ₁ - M.q * χ 0 / M.ħ)
      = θ₂ - θ₁ - M.q * (χ L - χ 0) / M.ħ := by ring
  rw [hang] at h
  rw [← h]
  set e : ℝ → ℂ := fun y => Complex.exp ((M.q * χ y / M.ħ : ℝ) * Complex.I) with he
  have hed : HasDerivAt e (e x * ((M.q * a x / M.ħ : ℝ) * Complex.I)) x :=
    ((((hχ x hx).const_mul M.q).div_const M.ħ).ofReal_comp.mul_const Complex.I).cexp
  have hψ'eq : ψ' x = e x * ((M.q * a x / M.ħ : ℝ) * Complex.I) * φ x + e x * φ' x := by
    have h2 : HasDerivWithinAt ψ _ (Icc 0 L) x :=
      (hed.mul (hφ x hx)).hasDerivWithinAt.congr (fun y hy => hψdef y hy) (hψdef x hx)
    exact (uniqueDiffOn_Icc hL x hx).eq_deriv _ (hψ x hx).hasDerivWithinAt h2
  have hee : conj (e x) * e x = 1 := by
    rw [mul_comm, Complex.mul_conj']
    simp only [he, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]
  have hn2 : ‖ψ x‖ = ‖φ x‖ := by
    rw [hψdef x hx, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hprod : conj (ψ x) * ψ' x
      = conj (φ x) * φ' x + (M.q * a x / M.ħ : ℝ) * Complex.I * (conj (φ x) * φ x) := by
    have h1 : ψ x = e x * φ x := hψdef x hx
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
  /-- `ψ'` is the first derivative. -/
  hasDerivAt : ∀ x ∈ Icc 0 L, HasDerivAt ψ (ψ' x) x
  /-- `ψ''` is the second derivative. -/
  hasDerivAt_deriv : ∀ x ∈ Icc 0 L, HasDerivAt ψ' (ψ'' x) x
  /-- `-(ħ²/2m) ψ'' + αψ + β|ψ|²ψ = 0`. -/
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
theorem IsLinkSolution.norm_sq_le (h : IsLinkSolution M L ψ ψ' ψ'') {N : ℝ}
    (hN : -M.α / M.β ≤ N) (h0 : ‖ψ 0‖ ^ 2 ≤ N) (hL : ‖ψ L‖ ^ 2 ≤ N) :
    ∀ x ∈ Icc 0 L, ‖ψ x‖ ^ 2 ≤ N := by
  intro x hx
  have hN0 : 0 ≤ N := (sq_nonneg _).trans h0
  have hLpos : 0 ≤ L := hx.1.trans hx.2
  set u : ℝ → ℝ := fun x => ‖ψ x‖ ^ 2 with hu
  have hud : ∀ x ∈ Icc 0 L, HasDerivAt u (2 * inner ℝ (ψ x) (ψ' x)) x := fun x hx =>
    (h.hasDerivAt x hx).norm_sq
  have huc : ContinuousOn u (Icc 0 L) := fun x hx => (hud x hx).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hLpos⟩ huc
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
  have hbound := h.norm_sq_le (N := N) (le_max_right _ _)
    (by rw [h0, hsq _ _ hn₁]; exact (le_max_left _ _).trans (le_max_left _ _))
    (by rw [hL', hsq _ _ hn₂]; exact (le_max_right _ _).trans (le_max_left _ _))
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

end PhysicsMath.CondensedMatter.Superconductivity
