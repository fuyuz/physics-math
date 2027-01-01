module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.MonotoneBoundaryValue

/-!
# The double layer of Gouy and Chapman

A charged plane wall in contact with a solution of two kinds of ions with the charges `±q` and the
density `n` far away. Without linearization, the mean potential obeys
`ε φ'' = 2nq sinh(qφ/T)`. The only solution with `φ(0) = φ₀` that vanishes far away is
`tanh(qφ/(4T)) = tanh(qφ₀/(4T)) e^{-κx}`, `κ² = 2nq²/(εT)`, and the charge of the wall per area is
`σ = √(8nεT) sinh(qφ₀/(2T))` (Grahame).

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **Poisson and Boltzmann**: the densities of the ions are `n e^{∓qφ/T}` in the mean potential (a
  mean field **approximation**), the solvent acts only through its permittivity `ε`, and the ions
  are points. Heaviside–Lorentz units, `k_B = 1`.
- The wall is plane and uniformly charged, and there is no field on its other side, so that
  `σ = -ε φ'(0)`.

## Main definitions
- `IsDoubleLayer`: the boundary value problem
- `doubleLayerKappa`, `doubleLayerPotential`

## Main results
- `isDoubleLayer_doubleLayerPotential`, `IsDoubleLayer.eqOn`: **existence and uniqueness**
- `IsDoubleLayer.tanh_eq`: the solution in the form of Gouy
- `IsDoubleLayer.tendsto_wallCharge`: **the equation of Grahame**

## References
- G. Gouy, *Sur la constitution de la charge électrique à la surface d'un électrolyte*,
  J. Phys. Théor. Appl. **9**, 457 (1910)
- D. L. Chapman, *A contribution to the theory of electrocapillarity*, Philos. Mag. **25**, 475
  (1913)
- D. C. Grahame, *The Electrical Double Layer and the Theory of Electrocapillarity*, Chem. Rev.
  **41**, 441 (1947)
-/

@[expose] public section

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.SoftMatter.Electrolytes

variable {n q T ε φ0 x : ℝ} {φ φ' : ℝ → ℝ}

/-- **The double layer at a plane wall**: `ε φ'' = 2nq sinh(qφ/T)` in the solution `x > 0`, the
potential `φ₀` at the wall and `0` far away. -/
structure IsDoubleLayer (n q T ε φ0 : ℝ) (φ φ' : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn φ (Ici 0)
  hasDerivAt : ∀ x, 0 < x → HasDerivAt φ (φ' x) x
  equation : ∀ x, 0 < x → HasDerivAt φ' (2 * n * q * sinh (q * φ x / T) / ε) x
  wall : φ 0 = φ0
  far : Tendsto φ atTop (𝓝 0)

/-- The inverse of the screening length, `κ² = 2nq²/(εT)`. -/
noncomputable def doubleLayerKappa (n q T ε : ℝ) : ℝ :=
  √(2 * n * q ^ 2 / (ε * T))

private theorem doubleLayerKappa_pos (hn : 0 < n) (hq : q ≠ 0) (hT : 0 < T) (hε : 0 < ε) :
    0 < doubleLayerKappa n q T ε :=
  sqrt_pos.2 (div_pos (mul_pos (mul_pos two_pos hn) (sq_pos_of_ne_zero hq)) (mul_pos hε hT))

private theorem sq_doubleLayerKappa (hn : 0 < n) (hT : 0 < T) (hε : 0 < ε) :
    doubleLayerKappa n q T ε ^ 2 = 2 * n * q ^ 2 / (ε * T) :=
  sq_sqrt (by positivity)

/-- The potential of Gouy and Chapman,
`(4T/q) artanh(tanh(qφ₀/(4T)) e^{-κx})`. -/
noncomputable def doubleLayerPotential (n q T ε φ0 x : ℝ) : ℝ :=
  4 * T / q * artanh (tanh (q * φ0 / (4 * T)) * exp (-(doubleLayerKappa n q T ε * x)))

private theorem abs_argument_lt_one (a : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) :
    tanh a * exp (-(κ * x)) ∈ Ioo (-1 : ℝ) 1 := by
  rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos (exp_pos _)]
  have h1 : exp (-(κ * x)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ hx))
  exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans_lt (abs_tanh_lt_one a)

/-- The derivative of `4 artanh(c e^{-κx})` and of its derivative. -/
private theorem hasDerivAt_four_artanh {c κ : ℝ}
    (h : c * exp (-(κ * x)) ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x => 4 * artanh (c * exp (-(κ * x))))
        (-(4 * κ * (c * exp (-(κ * x)))) / (1 - (c * exp (-(κ * x))) ^ 2)) x
      ∧ HasDerivAt
        (fun x => -(4 * κ * (c * exp (-(κ * x)))) / (1 - (c * exp (-(κ * x))) ^ 2))
        (κ ^ 2 * sinh (4 * artanh (c * exp (-(κ * x))))) x := by
  set w : ℝ → ℝ := fun x => c * exp (-(κ * x)) with hw
  have hwd : HasDerivAt w (-κ * w x) x := by
    refine (((hasDerivAt_id' x).const_mul κ).fun_neg.exp.const_mul c).congr_deriv ?_
    simp only [hw]
    ring
  have hwx : w x ∈ Ioo (-1 : ℝ) 1 := h
  have h1 : 0 < 1 + w x := by linarith [hwx.1]
  have h2 : 0 < 1 - w x := by linarith [hwx.2]
  have h3 : 1 - w x ^ 2 ≠ 0 := by
    have : 1 - w x ^ 2 = (1 + w x) * (1 - w x) := by ring
    rw [this]
    exact (mul_pos h1 h2).ne'
  have hev : ∀ᶠ y in 𝓝 x, w y ∈ Ioo (-1 : ℝ) 1 :=
    hwd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hwx)
  constructor
  · have hlog : HasDerivAt (fun y => 2 * (log (1 + w y) - log (1 - w y)))
        (-(4 * κ * w x) / (1 - w x ^ 2)) x := by
      refine ((((hwd.const_add 1).log h1.ne').fun_sub
        ((hwd.const_sub 1).log h2.ne')).const_mul 2).congr_deriv ?_
      have := h1.ne'
      have := h2.ne'
      field_simp
      ring
    refine hlog.congr_of_eventuallyEq ?_
    filter_upwards [hev] with y hy
    have h4 : 0 < 1 + w y := by linarith [hy.1]
    have h5 : 0 < 1 - w y := by linarith [hy.2]
    change 4 * artanh (w y) = _
    rw [artanh_eq_half_log (Ioo_subset_Icc_self hy), log_div h4.ne' h5.ne']
    ring
  · have hd : HasDerivAt (fun y => -(4 * κ * w y) / (1 - w y ^ 2))
        (κ ^ 2 * (4 * w x * (1 + w x ^ 2) / (1 - w x ^ 2) ^ 2)) x := by
      refine (((hwd.const_mul (4 * κ)).fun_neg).fun_div ((hwd.fun_pow 2).const_sub 1)
        h3).congr_deriv ?_
      push_cast
      field_simp
      ring
    refine hd.congr_deriv (congrArg (κ ^ 2 * ·) ?_)
    change _ = sinh (4 * artanh (w x))
    have he : exp (2 * artanh (w x)) = (1 + w x) / (1 - w x) := by
      rw [artanh_eq_half_log (Ioo_subset_Icc_self hwx), show 2 * (1 / 2 * log ((1 + w x)
        / (1 - w x))) = log ((1 + w x) / (1 - w x)) by ring, exp_log (div_pos h1 h2)]
    have h4 : exp (4 * artanh (w x)) = ((1 + w x) / (1 - w x)) ^ 2 := by
      rw [← he, ← exp_natCast_mul]
      congr 1
      push_cast
      ring
    have := h1.ne'
    have := h2.ne'
    rw [sinh_eq, exp_neg, h4, show (1 - w x ^ 2) = (1 + w x) * (1 - w x) by ring]
    field_simp
    ring

/-- The derivative of the potential of Gouy and Chapman, minus the field. -/
noncomputable def doubleLayerDeriv (n q T ε φ0 x : ℝ) : ℝ :=
  T / q * (-(4 * doubleLayerKappa n q T ε
      * (tanh (q * φ0 / (4 * T)) * exp (-(doubleLayerKappa n q T ε * x))))
    / (1 - (tanh (q * φ0 / (4 * T)) * exp (-(doubleLayerKappa n q T ε * x))) ^ 2))

/-- **Existence**: the potential of Gouy and Chapman solves the boundary value problem. -/
theorem isDoubleLayer_doubleLayerPotential (hn : 0 < n) (hq : q ≠ 0) (hT : 0 < T) (hε : 0 < ε)
    (φ0 : ℝ) : IsDoubleLayer n q T ε φ0 (doubleLayerPotential n q T ε φ0)
      (doubleLayerDeriv n q T ε φ0) := by
  set κ := doubleLayerKappa n q T ε with hκ
  have hκ0 : 0 < κ := doubleLayerKappa_pos hn hq hT hε
  set c := tanh (q * φ0 / (4 * T)) with hc
  have harg : ∀ x, 0 ≤ x → c * exp (-(κ * x)) ∈ Ioo (-1 : ℝ) 1 := fun x hx =>
    abs_argument_lt_one _ hκ0.le hx
  have hfun : doubleLayerPotential n q T ε φ0
      = fun x => T / q * (4 * artanh (c * exp (-(κ * x)))) := by
    funext x
    rw [doubleLayerPotential, ← hκ, ← hc]
    ring
  have hd : ∀ x, 0 ≤ x → HasDerivAt (doubleLayerPotential n q T ε φ0)
      (doubleLayerDeriv n q T ε φ0 x) x := fun x hx => by
    rw [hfun]
    exact (hasDerivAt_four_artanh (harg x hx)).1.const_mul (T / q)
  refine ⟨fun x hx => (hd x hx).continuousAt.continuousWithinAt, fun x hx => hd x hx.le,
    fun x hx => ?_, ?_, ?_⟩
  · refine ((hasDerivAt_four_artanh (harg x hx.le)).2.const_mul (T / q)).congr_deriv ?_
    have h1 : q * doubleLayerPotential n q T ε φ0 x / T = 4 * artanh (c * exp (-(κ * x))) := by
      rw [hfun]
      field_simp
    have := hT.ne'
    have := hε.ne'
    rw [h1, sq_doubleLayerKappa hn hT hε]
    field_simp
  · rw [doubleLayerPotential, mul_zero, neg_zero, exp_zero, mul_one, artanh_tanh]
    have := hT.ne'
    field_simp
  · have h1 : Tendsto (fun x => c * exp (-(κ * x))) atTop (𝓝 0) := by
      have := (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hκ0)).const_mul c
      rwa [mul_zero] at this
    have h2 : ContinuousAt (fun w : ℝ => T / q * (2 * log ((1 + w) / (1 - w)))) 0 := by
      have h3 : ContinuousAt (fun w : ℝ => (1 + w) / (1 - w)) 0 :=
        (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
          (by norm_num)
      exact continuousAt_const.mul (continuousAt_const.mul (h3.log (by norm_num)))
    have h4 := h2.tendsto.comp h1
    rw [add_zero, sub_zero, div_one, log_one, mul_zero, mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [hfun, Function.comp_apply]
    simp only [artanh_eq_half_log (Ioo_subset_Icc_self (harg x hx))]
    ring

/-- **Uniqueness**: every solution is the potential of Gouy and Chapman. -/
theorem IsDoubleLayer.eqOn (h : IsDoubleLayer n q T ε φ0 φ φ') (hn : 0 < n) (hq : q ≠ 0)
    (hT : 0 < T) (hε : 0 < ε) : EqOn φ (doubleLayerPotential n q T ε φ0) (Ici 0) := by
  have h' := isDoubleLayer_doubleLayerPotential hn hq hT hε φ0
  set ψ := doubleLayerPotential n q T ε φ0 with hψ
  set ψ' := doubleLayerDeriv n q T ε φ0
  set k : ℝ := 2 * n * q ^ 2 / (ε * T) with hk
  have hk0 : 0 < k :=
    div_pos (mul_pos (mul_pos two_pos hn) (sq_pos_of_ne_zero hq)) (mul_pos hε hT)
  have hmono : StrictMono fun u => k * sinh u := fun a b hab =>
    mul_lt_mul_of_pos_left (sinh_strictMono hab) hk0
  have key : ∀ (χ χ' : ℝ → ℝ), IsDoubleLayer n q T ε φ0 χ χ' →
      ContinuousOn (fun x => q / T * χ x) (Ici 0)
      ∧ (∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => q / T * χ x) (q / T * χ' x) x)
      ∧ (∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => q / T * χ' x) (k * sinh (q / T * χ x)) x) :=
    fun χ χ' hχ => by
      refine ⟨continuousOn_const.mul hχ.continuousOn,
        fun x hx => (hχ.hasDerivAt x hx).const_mul _, fun x hx => ?_⟩
      refine ((hχ.equation x hx).const_mul (q / T)).congr_deriv ?_
      have := hT.ne'
      have := hε.ne'
      rw [hk, div_mul_eq_mul_div q T (χ x)]
      field_simp
  obtain ⟨a1, a2, a3⟩ := key φ φ' h
  obtain ⟨b1, b2, b3⟩ := key ψ ψ' h'
  have hlim : Tendsto (fun x => q / T * φ x - q / T * ψ x) atTop (𝓝 0) := by
    have := (h.far.const_mul (q / T)).sub (h'.far.const_mul (q / T))
    rwa [mul_zero, sub_zero] at this
  have he := eqOn_Ici_of_deriv_deriv_eq hmono a1 b1 a2 a3 b2 b3 (by rw [h.wall, h'.wall]) hlim
  intro x hx
  exact mul_left_cancel₀ (div_ne_zero hq hT.ne') (he hx)

/-- **The solution of Gouy**: `tanh(qφ/(4T)) = tanh(qφ₀/(4T)) e^{-κx}`. -/
theorem IsDoubleLayer.tanh_eq (h : IsDoubleLayer n q T ε φ0 φ φ') (hn : 0 < n) (hq : q ≠ 0)
    (hT : 0 < T) (hε : 0 < ε) (hx : 0 ≤ x) :
    tanh (q * φ x / (4 * T))
      = tanh (q * φ0 / (4 * T)) * exp (-(doubleLayerKappa n q T ε * x)) := by
  have h1 : q * doubleLayerPotential n q T ε φ0 x / (4 * T)
      = artanh (tanh (q * φ0 / (4 * T)) * exp (-(doubleLayerKappa n q T ε * x))) := by
    rw [doubleLayerPotential]
    have := hT.ne'
    field_simp
  rw [h.eqOn hn hq hT hε hx, h1, tanh_artanh
    (abs_argument_lt_one _ (doubleLayerKappa_pos hn hq hT hε).le hx)]

/-- **The equation of Grahame**: for `q > 0` the charge per area of the wall, `-ε φ'(0)`, is
`√(8nεT) sinh(qφ₀/(2T))`. -/
theorem IsDoubleLayer.tendsto_wallCharge (h : IsDoubleLayer n q T ε φ0 φ φ') (hn : 0 < n)
    (hq : 0 < q) (hT : 0 < T) (hε : 0 < ε) :
    Tendsto (fun x => -(ε * φ' x)) (𝓝[>] 0)
      (𝓝 (√(8 * n * ε * T) * sinh (q * φ0 / (2 * T)))) := by
  have h' := isDoubleLayer_doubleLayerPotential hn hq.ne' hT hε φ0
  have hφ' : ∀ x, 0 < x → φ' x = doubleLayerDeriv n q T ε φ0 x := fun x hx => by
    refine (h.hasDerivAt x hx).unique ((h'.hasDerivAt x hx).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact h.eqOn hn hq.ne' hT hε (le_of_lt hy)
  set κ := doubleLayerKappa n q T ε with hκ
  set c := tanh (q * φ0 / (4 * T)) with hc
  have hc1 : 1 - c ^ 2 ≠ 0 :=
    (sub_pos.2 ((sq_lt_one_iff_abs_lt_one c).2 (abs_tanh_lt_one _))).ne'
  have hcont : ContinuousAt (fun x => -(ε * doubleLayerDeriv n q T ε φ0 x)) 0 := by
    unfold doubleLayerDeriv
    rw [← hκ, ← hc]
    have h1 : ContinuousAt (fun x => c * exp (-(κ * x))) 0 := by fun_prop
    refine (continuousAt_const.mul (continuousAt_const.mul
      (ContinuousAt.div ((continuousAt_const.mul h1).neg) (continuousAt_const.sub (h1.pow 2))
        ?_))).neg
    simpa only [Pi.sub_apply, Pi.pow_apply, mul_zero, neg_zero, exp_zero, mul_one] using hc1
  have hval : -(ε * doubleLayerDeriv n q T ε φ0 0)
      = √(8 * n * ε * T) * sinh (q * φ0 / (2 * T)) := by
    have hs : √(8 * n * ε * T) = 2 * ε * T * κ / q := by
      have hκ2 := sq_doubleLayerKappa (q := q) hn hT hε
      rw [← hκ] at hκ2
      have h0 : 0 ≤ 2 * ε * T * κ / q := by
        have := (doubleLayerKappa_pos hn hq.ne' hT hε).le
        rw [← hκ] at this
        positivity
      rw [← sqrt_sq h0]
      congr 1
      have := hq.ne'
      have := hε.ne'
      have := hT.ne'
      rw [div_pow, mul_pow, hκ2]
      field_simp
      ring
    have hsinh : sinh (q * φ0 / (2 * T)) = 2 * c / (1 - c ^ 2) := by
      have h2 : q * φ0 / (2 * T) = 2 * (q * φ0 / (4 * T)) := by ring
      have h3 := cosh_sq_sub_sinh_sq (q * φ0 / (4 * T))
      have h4 := (cosh_pos (q * φ0 / (4 * T))).ne'
      have h5 : 1 - c ^ 2 = (cosh (q * φ0 / (4 * T)) ^ 2)⁻¹ := by
        rw [hc, tanh_eq_sinh_div_cosh, div_pow]
        field_simp
        linear_combination h3
      rw [h2, sinh_two_mul, h5, hc, tanh_eq_sinh_div_cosh]
      field_simp
    rw [hs, hsinh, doubleLayerDeriv, ← hκ, ← hc, mul_zero, neg_zero, exp_zero, mul_one]
    have := hq.ne'
    field_simp
    ring
  rw [← hval]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  exact eventually_nhdsWithin_of_forall fun x hx => by simp only [hφ' x hx]

end PhysicsMath.SoftMatter.Electrolytes
