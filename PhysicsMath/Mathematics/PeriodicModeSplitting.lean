module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import PhysicsMath.Mathematics.HurwitzZeros
public import PhysicsMath.Mathematics.PeriodicModeFlow

/-!
# The exponents of periodic solutions as limits

The system `u' = k (J u - c)`, `c' = -λ m u` with the period `ℓ` is replaced by a recursion over `N`
equal cells. In the cell `j`, with the integrals `τ` of `k` and `μ` of `m`, first `c` changes by
`-λ μ u`, and then `u` changes as the exact solution with constant `c`: it grows by
`(e^{Jτ} - 1)/J · (J u - c)`. As `N → ∞` the recursion converges to the flow of the system, locally
uniformly in `λ`, and by the theorem of Hurwitz every exponent of a periodic solution is a limit of
exponents of the recursions. Pure mathematics; no physical assumption is used.

## Main definitions
- `cellGain J k ℓ N j`: the factor `(e^{Jτ} - 1)/J`
- `cellFlow J k m ℓ N lam j`: the recursion over the first `j` of `N` cells, a linear map of `ℂ²`

## Main results
- `exists_norm_cellFlow_sub_le`: the distance to the flow is at most `C (1/N + |λ - λ'|)`
- `IsPeriodicMode.eventually_exists_cellFlow`: **every exponent is a limit of exponents of the
  recursions**
-/

@[expose] public section

open Filter Function Set Topology

namespace PhysicsMath.Mathematics

/-- The factor `(e^{Jτ} - 1)/J`, where `τ` is the integral of `k` over the cell `j`. -/
noncomputable def cellGain (J : ℝ) (k : ℝ → ℝ) (ℓ : ℝ) (N j : ℕ) : ℝ :=
  (Real.exp (J * gridIntegral k ℓ N j) - 1) / J

/-- The recursion over the first `j` of `N` equal cells. -/
noncomputable def cellFlow (J : ℝ) (k m : ℝ → ℝ) (ℓ : ℝ) (N : ℕ) (lam : ℂ) (j : ℕ) :
    ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  splitProduct (amplitudeStep J) currentStep (cellGain J k ℓ N) (gridIntegral m ℓ N) lam j

variable {ℓ J : ℝ} {k m : ℝ → ℝ} {lam : ℂ} {u v : ℝ → ℂ} {y : ℂ × ℂ} {N : ℕ}

@[simp] theorem cellFlow_zero : cellFlow J k m ℓ N lam 0 = 1 := splitProduct.eq_1 _ _ _ _ _

/-- The change of the current in a cell. -/
theorem cellFlow_succ_snd (j : ℕ) : (cellFlow J k m ℓ N lam (j + 1) y).2
    = (cellFlow J k m ℓ N lam j y).2
      - lam * (gridIntegral m ℓ N j * (cellFlow J k m ℓ N lam j y).1) := by
  rw [cellFlow, splitProduct, ← cellFlow]
  simp [mul_assoc, sub_eq_add_neg]

/-- The change of the amplitude in a cell. -/
theorem cellFlow_succ_fst (j : ℕ) : (cellFlow J k m ℓ N lam (j + 1) y).1
    = (cellFlow J k m ℓ N lam j y).1 + cellGain J k ℓ N j
      * (J * (cellFlow J k m ℓ N lam j y).1 - (cellFlow J k m ℓ N lam (j + 1) y).2) := by
  rw [cellFlow_succ_snd, cellFlow, splitProduct, ← cellFlow]
  simp [-mul_eq_mul_left_iff]
  ring

theorem differentiable_cellFlow (j : ℕ) :
    Differentiable ℂ fun lam => cellFlow J k m ℓ N lam j :=
  differentiable_splitProduct _ _ _ _ j

/-- **The recursion converges to the flow.** -/
theorem exists_norm_cellFlow_sub_le (hJ : J ≠ 0) (hℓ : 0 ≤ ℓ) (hk : Continuous k)
    (hm : Continuous m) (hkb : Bornology.IsBounded (range k)) (hmb : Bornology.IsBounded (range m))
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ lam lam' : ℂ, ‖lam‖ ≤ R → ‖lam'‖ ≤ R → ∀ j ≤ N,
      ‖cellFlow J k m ℓ N lam' j - modeFlow J k m lam (j * (ℓ / N))‖
        ≤ C * (1 / N + ‖lam' - lam‖) := by
  obtain ⟨k₀, hk₀⟩ := hkb.exists_norm_le
  obtain ⟨m₀, hm₀⟩ := hmb.exists_norm_le
  have hk₁ : ∀ x, |k x| ≤ k₀ := fun x => hk₀ _ (mem_range_self x)
  have hm₁ : ∀ x, |m x| ≤ m₀ := fun x => hm₀ _ (mem_range_self x)
  obtain ⟨C, hC, h⟩ := exists_norm_splitProduct_sub_le (amplitudeStep J) currentStep hk hm hk₁ hm₁
    hℓ (by positivity : 0 ≤ |J| * k₀ ^ 2) hR
  refine ⟨C, hC, ?_⟩
  have hlim : Tendsto (fun N : ℕ => |J| * (k₀ * (ℓ / N))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat ℓ).const_mul k₀).const_mul |J|
  filter_upwards [hlim.eventually_le_const one_pos, eventually_ne_atTop 0] with N hN hN0
  refine h N hN0 _ fun j _ => ?_
  set τ := gridIntegral k ℓ N j with hτ
  have h1 : |τ| ≤ k₀ * (ℓ / N) := abs_gridIntegral_le hk₁ hℓ N j
  have h2 : |J * τ| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg J)).trans hN
  have h3 : cellGain J k ℓ N j - τ = (Real.exp (J * τ) - 1 - J * τ) / J := by
    rw [cellGain, ← hτ]
    field_simp
  rw [h3, abs_div, div_le_iff₀ (abs_pos.2 hJ)]
  calc |Real.exp (J * τ) - 1 - J * τ| ≤ (J * τ) ^ 2 := Real.abs_exp_sub_one_sub_id_le h2
    _ = |J| ^ 2 * |τ| ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
    _ ≤ |J| ^ 2 * (k₀ * (ℓ / N)) ^ 2 := by gcongr
    _ = _ := by ring

/-- The maps over one period converge locally uniformly in `λ`. -/
theorem tendstoLocallyUniformlyOn_cellFlow (hJ : J ≠ 0) (hℓ : 0 ≤ ℓ) (hk : Continuous k)
    (hm : Continuous m) (hkb : Bornology.IsBounded (range k))
    (hmb : Bornology.IsBounded (range m)) :
    TendstoLocallyUniformlyOn (fun N lam => cellFlow J k m ℓ N lam N)
      (fun lam => modeFlow J k m lam ℓ) atTop univ := by
  refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x _ => ?_
  obtain ⟨C, -, h⟩ := exists_norm_cellFlow_sub_le hJ hℓ hk hm hkb hmb
    (by positivity : 0 ≤ ‖x‖ + 1)
  refine ⟨Metric.ball x 1, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x one_pos), ?_⟩
  have hlim : Tendsto (fun N : ℕ => C * (1 / (N : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_mul C
  filter_upwards [h, hlim.eventually_lt_const hε, eventually_ne_atTop 0] with N hN h1 hN0 z hz
  have hz' : ‖z‖ ≤ ‖x‖ + 1 := by
    have := norm_le_norm_add_norm_sub' z x
    rw [mem_ball_iff_norm] at hz
    linarith
  have h2 := hN z z hz' hz' N le_rfl
  rw [mul_div_cancel₀ ℓ (Nat.cast_ne_zero.2 hN0), sub_self, norm_zero, add_zero] at h2
  rw [dist_comm, dist_eq_norm]
  exact h2.trans_lt h1

/-- The flow over one period is an entire function of `λ`. -/
theorem differentiable_modeFlow (hJ : J ≠ 0) (hℓ : 0 ≤ ℓ) (hk : Continuous k)
    (hm : Continuous m) (hkb : Bornology.IsBounded (range k))
    (hmb : Bornology.IsBounded (range m)) : Differentiable ℂ fun lam => modeFlow J k m lam ℓ :=
  differentiableOn_univ.1 <| (tendstoLocallyUniformlyOn_cellFlow hJ hℓ hk hm hkb
    hmb).differentiableOn (.of_forall fun _ => (differentiable_cellFlow _).differentiableOn)
    isOpen_univ

/-- **Every exponent of a periodic solution is a limit of exponents of the recursions.** -/
theorem IsPeriodicMode.eventually_exists_cellFlow (h : IsPeriodicMode ℓ (-J) k m lam u v)
    (hJ : J ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, ∃ z, ‖z - lam‖ ≤ r ∧ ∃ y, y ≠ 0 ∧ cellFlow J k m ℓ N z N y = y := by
  have hk := h.continuous_speed
  have hm := h.continuous_weight
  have hkb := h.periodic_speed.isBounded_of_continuous h.length_pos.ne' hk
  have hmb := h.periodic_weight.isBounded_of_continuous h.length_pos.ne' hm
  have hlim := tendstoLocallyUniformlyOn_cellFlow hJ h.length_pos.le hk hm hkb hmb
  have hd := differentiable_modeFlow hJ h.length_pos.le hk hm hkb hmb
  have hdet := differentiable_fixedVectorDet
  have hχ : Differentiable ℂ fun lam => fixedVectorDet (modeFlow J k m lam ℓ) := hdet.comp hd
  have hlim' : TendstoLocallyUniformlyOn
      (fun N lam => fixedVectorDet (cellFlow J k m ℓ N lam N))
      (fun lam => fixedVectorDet (modeFlow J k m lam ℓ)) atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto] at hlim ⊢
    intro x hx
    have h1 : Tendsto (fun p : ℕ × ℂ => modeFlow J k m p.2 ℓ) (atTop ×ˢ 𝓝[univ] x)
        (𝓝 (modeFlow J k m x ℓ)) := by
      rw [nhdsWithin_univ]
      exact (hd.continuous.tendsto x).comp tendsto_snd
    have h2 := h1.congr_uniformity (hlim x hx)
    exact ((hdet.continuous.tendsto _).comp h1).prodMk_nhds ((hdet.continuous.tendsto _).comp h2)
      |>.mono_right (nhds_le_uniformity _)
  have h0 : fixedVectorDet (modeFlow J k m lam ℓ) = 0 := by
    obtain ⟨y, hy, hfix, -⟩ := h.exists_fixedVector
    exact (fixedVectorDet_eq_zero_iff _).2 ⟨y, hy, hfix⟩
  have hne : ¬∀ᶠ z in 𝓝 lam, fixedVectorDet (modeFlow J k m z ℓ) = 0 := fun hev => by
    have h1 := (hχ.differentiableOn.analyticOnNhd isOpen_univ)
      |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ lam) hev
      (mem_univ 1)
    obtain ⟨y, hy, hfix⟩ := (fixedVectorDet_eq_zero_iff _).1 h1
    have h2 := (isPeriodicMode_of_fixedVector h.length_pos hk hm h.periodic_speed h.periodic_weight
      h.speed_pos h.weight_pos hy hfix).re_neg one_ne_zero
    rw [Complex.one_re] at h2
    linarith
  filter_upwards [eventually_exists_zero_of_tendstoLocallyUniformlyOn isOpen_univ (mem_univ lam)
    (fun N => (hdet.comp (differentiable_cellFlow N)).differentiableOn) hlim' h0 hne hr]
    with N ⟨z, hz, hzr⟩
  exact ⟨z, hzr, (fixedVectorDet_eq_zero_iff _).1 hz⟩

end PhysicsMath.Mathematics
