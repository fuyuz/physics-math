module

public import Mathlib.Analysis.Real.Sqrt
public import PhysicsMath.CondensedMatter.Superconductivity.GinzburgLandau
public import PhysicsMath.Mathematics.ScreenedPoisson

/-!
# London's equation and the Meissner effect

Where the density `|ψ|² = n` of the condensate is constant, the supercurrent satisfies London's
equation `∇×j = -(q²n/m) B`. With `∇×B = j` this gives `ΔB = B/λ²`, with the penetration depth
`λ = √(m/(q²n))`. A bounded solution on all of space vanishes; in the half-space `x₂ > 0` a bounded
solution decays at least as `exp(-x₂/λ)`: the field does not penetrate the superconductor. In a
normal metal (`ψ = 0`) a uniform field of any strength is a solution
(`isStationary_normal`).

## An exact solution cannot have both constant `|ψ|` and a field
The first Ginzburg–Landau equation forces `|j|` to be constant where `|ψ|` is constant, and
London's equation then forces `j = 0` and `B = 0` (`field_eq_zero_of_norm_sq_eq`). So the screening
solution `B₀ exp(-x₂/λ)` with `B₀ ≠ 0` belongs to **no** exact solution of the Ginzburg–Landau
equations with constant `|ψ|`. The London theory is an approximation, good when `|ψ|` changes
little (`κ = λ/ξ` large and weak fields), and the theorems about the decay are theorems about
solutions of London's equation `ΔB = B/λ²`. The approximation itself is not estimated here.

The postulate asks for `C²` states. That a stationary state is smoother (elliptic regularity) is not
proved, so `ΔB = B/λ²` assumes `A ∈ C³`, and `field_eq_zero_of_norm_sq_eq` assumes `ψ ∈ C³`.

## Physical assumptions
- Stationarity of the free energy (`Postulates.lean`), through the Ginzburg–Landau equations.
- For the decay: the London limit, that is, `ΔB = B/λ²` with a constant `λ`.

## Main results
- `curl_supercurrent_of_norm_sq_eq`: London's equation
- `laplacian_magneticField`: `ΔB = B/λ²`
- `field_eq_zero_of_norm_sq_eq`
- `eq_zero_of_screened_of_bounded`: the Meissner effect on the whole space
- `sum_sq_le_of_screened_halfSpace`, `eq_of_screened_halfSpace`: the half-space
- `curl_curl_londonPotential`, `isScreenedInHalfSpace_exp`: the screening solution exists
- `apply_two_eq_zero_of_divergence_eq_zero`: the screened field is parallel to the surface

## References
- F. London, H. London, *The electromagnetic equations of the supraconductor*, Proc. R. Soc. A 149
  (1935) 71
- M. Tinkham, *Introduction to Superconductivity*, ch. 1
-/

@[expose] public section

open Filter Set PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff ComplexConjugate Topology

namespace PhysicsMath.CondensedMatter.Superconductivity

variable {M : Material} {ψ : Space → ℂ} {A B : Space → Space} {U : Set Space} {x : Space}
  {n : ℝ}

/-- The London penetration depth `λ = √(m/(q²n))` of a condensate of density `n`. -/
noncomputable def londonDepth (M : Material) (n : ℝ) : ℝ :=
  √(M.m / (M.q ^ 2 * n))

theorem londonDepth_pos (M : Material) (hn : 0 < n) : 0 < londonDepth M n :=
  Real.sqrt_pos.2 (div_pos M.m_pos (mul_pos (sq_pos_of_ne_zero M.q_ne_zero) hn))

theorem londonDepth_sq (M : Material) (hn : 0 ≤ n) :
    londonDepth M n ^ 2 = M.m / (M.q ^ 2 * n) :=
  Real.sq_sqrt (div_nonneg M.m_pos.le (mul_nonneg (sq_nonneg _) hn))

theorem inv_londonDepth_sq (M : Material) (hn : 0 ≤ n) :
    (londonDepth M n)⁻¹ ^ 2 = M.q ^ 2 * n / M.m := by
  rw [inv_pow, londonDepth_sq M hn, inv_div]

/-! ### London's equation -/

/-- **London's equation**: where `|ψ|² = n` is constant, `∇×j = -(q²n/m) ∇×A`. -/
theorem curl_supercurrent_of_norm_sq_eq (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 1 A)
    (hU : IsOpen U) (hn : ∀ y ∈ U, ‖ψ y‖ ^ 2 = n) (hx : x ∈ U) :
    curl (supercurrent M ψ A) x = -(M.q ^ 2 * n / M.m) • curl A x := by
  have hψd : Differentiable ℝ ψ := hψ.differentiable two_ne_zero
  have hdψ : ∀ k, ContDiff ℝ 1 (partialDeriv k ψ) := fun k => contDiff_partialDeriv hψ
  have hAk : ∀ k, DifferentiableAt ℝ (fun y => A y k) x := fun k =>
    (contDiff_pi.1 hA k).differentiable one_ne_zero x
  set s : Fin 3 → Space → ℝ := fun l y => (conj (ψ y) * partialDeriv l ψ y).im with hs
  have hc : HasFDerivAt (fun y => conj (ψ y))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ ψ x)) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x (hψd x).hasFDerivAt
  have hsd : ∀ l, HasFDerivAt (s l) (Complex.imCLM.comp
      (conj (ψ x) • fderiv ℝ (partialDeriv l ψ) x
        + partialDeriv l ψ x • (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ ψ x))) x := by
    intro l
    have := Complex.imCLM.hasFDerivAt.comp x
      (hc.mul ((hdψ l).differentiable one_ne_zero x).hasFDerivAt)
    simpa only [hs, Function.comp_def, Pi.mul_apply, Complex.imCLM_apply] using this
  have hds : ∀ k l, partialDeriv k (s l) x
      = (conj (ψ x) * partialDeriv k (partialDeriv l ψ) x
        + partialDeriv l ψ x * conj (partialDeriv k ψ x)).im := by
    intro k l
    simp [partialDeriv, (hsd l).fderiv]
  have hj : ∀ l, (fun y => supercurrent M ψ A y l)
      =ᶠ[𝓝 x] fun y => M.q / M.m * M.ħ * s l y - M.q ^ 2 * n / M.m * A y l := by
    intro l
    filter_upwards [hU.mem_nhds hx] with y hy
    have h : (conj (ψ y) * kineticMomentum M A ψ l y).re
        = M.ħ * s l y - M.q * A y l * ‖ψ y‖ ^ 2 := by
      simp only [kineticMomentum, hs, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
        Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im]
      ring
    simp only [supercurrent, h, hn y hy]
    ring
  have hdj : ∀ k l, partialDeriv k (fun y => supercurrent M ψ A y l) x
      = M.q / M.m * M.ħ * partialDeriv k (s l) x
        - M.q ^ 2 * n / M.m * partialDeriv k (fun y => A y l) x := by
    intro k l
    rw [partialDeriv_congr_of_eventuallyEq (hj l)]
    have h1 := (hsd l).differentiableAt
    rw [partialDeriv_sub (h1.const_mul _) ((hAk l).const_mul _), partialDeriv_const_mul _ h1,
      partialDeriv_const_mul _ (hAk l)]
  have hreal : ∀ k, (conj (ψ x) * partialDeriv k ψ x).re = 0 := by
    intro k
    have h : (fun y => ‖ψ y‖ ^ 2) =ᶠ[𝓝 x] fun _ => n := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hn y hy
    have h0 : partialDeriv k (fun y => ‖ψ y‖ ^ 2) x = 0 := by
      rw [partialDeriv_congr_of_eventuallyEq h, partialDeriv_const]
    have h1 := (hψd x).hasFDerivAt.norm_sq
    rw [partialDeriv, h1.fderiv] at h0
    have h2 : (conj (ψ x) * partialDeriv k ψ x).re
        = inner ℝ (ψ x) (fderiv ℝ ψ x (Pi.single k 1)) := by
      rw [Complex.inner, mul_comm, partialDeriv]
    rw [h2]
    simp [Complex.inner] at h0 ⊢
    linarith
  have hsym : ∀ k l, partialDeriv k (s l) x = partialDeriv l (s k) x := by
    intro k l
    have hz : (conj (partialDeriv k ψ x) * partialDeriv l ψ x).im = 0 := by
      rcases eq_or_ne n 0 with h0 | hn0
      · -- without carriers `ψ` vanishes near `x`, and so do its derivatives
        have h : ψ =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [hU.mem_nhds hx] with y hy
          simpa [h0] using hn y hy
        rw [partialDeriv_congr_of_eventuallyEq h, partialDeriv_const]
        simp
      have h1 : ∀ z a b : ℂ, ‖z‖ ^ 2 * (conj a * b).im
          = (conj z * a).re * (conj z * b).im - (conj z * a).im * (conj z * b).re := by
        intro z a b
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im]
        ring
      have h2 : (conj (ψ x) * partialDeriv k ψ x).im * (conj (ψ x) * partialDeriv l ψ x).re
          = 0 := by
        rw [hreal l, mul_zero]
      have h3 := h1 (ψ x) (partialDeriv k ψ x) (partialDeriv l ψ x)
      rw [hn x hx, hreal k, zero_mul, h2, sub_zero] at h3
      exact (mul_eq_zero.1 h3).resolve_left hn0
    have h1 : (partialDeriv l ψ x * conj (partialDeriv k ψ x)).im = 0 := by
      rw [mul_comm]
      exact hz
    have h2 : (partialDeriv k ψ x * conj (partialDeriv l ψ x)).im = 0 := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hz ⊢
      linear_combination -hz
    rw [hds, hds, partialDeriv_comm hψ k l, Complex.add_im, Complex.add_im, h1, h2]
  funext i
  fin_cases i <;> simp only [curl, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.smul_apply,
    smul_eq_mul, hdj]
  · rw [hsym 1 2]
    ring
  · rw [hsym 2 0]
    ring
  · rw [hsym 0 1]
    ring

/-- **The field equation in a condensate of constant density**: `ΔB = B/λ²`, with `B = ∇×A` and
`λ = londonDepth M n`. The regularity `A ∈ C³` makes `ΔB` meaningful. -/
theorem laplacian_magneticField (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 3 A) (hU : IsOpen U)
    (hn : ∀ y ∈ U, ‖ψ y‖ ^ 2 = n) (hn0 : 0 < n)
    (hmax : ∀ y ∈ U, curl (curl A) y = supercurrent M ψ A y) (hx : x ∈ U) (i : Fin 3) :
    laplacian (fun y => curl A y i) x = (londonDepth M n)⁻¹ ^ 2 * curl A x i := by
  have hB : ContDiff ℝ 2 (curl A) := contDiff_curl (by norm_num [hA])
  have h1 : curl (curl (curl A)) x = curl (supercurrent M ψ A) x :=
    curl_congr_of_eventuallyEq (by filter_upwards [hU.mem_nhds hx] with y hy using hmax y hy)
  have h2 := curl_curl hB x i
  have h3 : divergence (curl A) = fun _ => 0 :=
    funext fun y => divergence_curl (hA.of_le (by norm_num)) y
  rw [h3, partialDeriv_const, zero_sub, h1, curl_supercurrent_of_norm_sq_eq hψ
    (hA.of_le (by norm_num)) hU hn hx] at h2
  rw [inv_londonDepth_sq M hn0.le]
  simp only [Pi.smul_apply, smul_eq_mul, neg_mul, neg_inj] at h2
  exact h2.symm

/-- With `|ψ|² = n` on an open set the kinetic momentum is a multiple of `ψ`,
`Pψ = (m/(q n)) j ψ`. -/
private theorem kineticMomentum_eq_of_norm_sq_eq (hψ2 : ContDiff ℝ 2 ψ) (hA1 : ContDiff ℝ 1 A)
    (hU : IsOpen U) (hn : ∀ y ∈ U, ‖ψ y‖ ^ 2 = n) (hn0 : 0 < n) (i : Fin 3) {y : Space}
    (hy : y ∈ U) :
    kineticMomentum M A ψ i y = (M.m / (M.q * n) * supercurrent M ψ A y i : ℝ) * ψ y := by
  have hm := M.m_pos.ne'
  have hq := M.q_ne_zero
  have hħ := M.ħ_pos.ne'
  set j := supercurrent M ψ A with hjdef
  set p : Fin 3 → Space → ℝ := fun i y => M.m / (M.q * n) * j y i with hp
  have hL := curl_supercurrent_of_norm_sq_eq (M := M) hψ2 hA1 hU hn hy
  have hre : (conj (ψ y) * kineticMomentum M A ψ i y).im = 0 := by
    have h : (fun z => ‖ψ z‖ ^ 2) =ᶠ[𝓝 y] fun _ => n := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hn z hz
    have h0 : partialDeriv i (fun z => ‖ψ z‖ ^ 2) y = 0 := by
      rw [partialDeriv_congr_of_eventuallyEq h, partialDeriv_const]
    have h1 := (hψ2.differentiable two_ne_zero y).hasFDerivAt.norm_sq
    rw [partialDeriv, h1.fderiv] at h0
    have h2 : (conj (ψ y) * partialDeriv i ψ y).re = 0 := by
      have h3 : (conj (ψ y) * partialDeriv i ψ y).re
          = inner ℝ (ψ y) (fderiv ℝ ψ y (Pi.single i 1)) := by
        rw [Complex.inner, mul_comm, partialDeriv]
      rw [h3]
      simp [Complex.inner] at h0 ⊢
      linarith
    have h4 : (conj (ψ y) * kineticMomentum M A ψ i y).im
        = -M.ħ * (conj (ψ y) * partialDeriv i ψ y).re := by
      simp only [kineticMomentum, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [h4, h2, mul_zero]
  have hcr : conj (ψ y) * kineticMomentum M A ψ i y = ((M.m / M.q * j y i : ℝ) : ℂ) := by
    refine Complex.ext ?_ (by rw [hre, Complex.ofReal_im])
    rw [Complex.ofReal_re, hjdef, supercurrent]
    field_simp
  have hψψ : ψ y * conj (ψ y) = (n : ℂ) := by
    rw [Complex.mul_conj', ← hn y hy, Complex.ofReal_pow]
  have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn0.ne'
  have hqC : (M.q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  have h := congrArg (ψ y * ·) hcr
  simp only [← mul_assoc, hψψ] at h
  refine mul_left_cancel₀ hnC (h.trans ?_)
  push_cast
  field_simp

/-- The first Ginzburg–Landau equation fixes `|j|` where `|ψ|` is constant. -/
private theorem sum_supercurrent_sq_of_norm_sq_eq (hψ2 : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 2 A)
    (hψ : ContDiff ℝ 3 ψ) (hU : IsOpen U) (hn : ∀ y ∈ U, ‖ψ y‖ ^ 2 = n) (hn0 : 0 < n)
    (hgl : ∀ y ∈ U, glOperator M ψ A y = 0) {y : Space} (hy : y ∈ U) :
    ∑ i, supercurrent M ψ A y i ^ 2
      = -(2 * M.m * (M.α + M.β * n)) * (M.q * n / M.m) ^ 2 := by
  have hm := M.m_pos.ne'
  have hq := M.q_ne_zero
  set j := supercurrent M ψ A with hjdef
  have hj : ContDiff ℝ 2 j := contDiff_supercurrent hA (by norm_num [hψ])
  have hjk : ∀ k, ContDiff ℝ 2 fun y => j y k := contDiff_pi.1 hj
  set p : Fin 3 → Space → ℝ := fun i y => M.m / (M.q * n) * j y i with hp
  have hpd : ∀ i, Differentiable ℝ (p i) := fun i =>
    ((hjk i).differentiable two_ne_zero).const_mul _
  have hP : ∀ i, ∀ y ∈ U, kineticMomentum M A ψ i y = p i y * ψ y := fun i y hy =>
    kineticMomentum_eq_of_norm_sq_eq hψ2 (hA.of_le one_le_two) hU hn hn0 i hy
  have hPP : ∀ i, kineticMomentum M A (kineticMomentum M A ψ i) i y
      = -(Complex.I * M.ħ) * (partialDeriv i (p i) y : ℝ) * ψ y + (p i y ^ 2 : ℝ) * ψ y := by
    intro i
    have h : kineticMomentum M A ψ i =ᶠ[𝓝 y] fun z => (p i z : ℂ) * ψ z := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hP i z hz
    have hd : HasFDerivAt (fun z => (p i z : ℂ) * ψ z)
        ((p i y : ℂ) • fderiv ℝ ψ y
          + ψ y • Complex.ofRealCLM.comp (fderiv ℝ (p i) y)) y :=
      (Complex.ofRealCLM.hasFDerivAt.comp y (hpd i y).hasFDerivAt).mul
        (hψ2.differentiable two_ne_zero y).hasFDerivAt
    have h1 : partialDeriv i (kineticMomentum M A ψ i) y
        = (p i y : ℂ) * partialDeriv i ψ y + ψ y * (partialDeriv i (p i) y : ℝ) := by
      rw [partialDeriv_congr_of_eventuallyEq h]
      simp [partialDeriv, hd.fderiv]
    have h2 := hP i y hy
    rw [kineticMomentum, h1, h2]
    rw [kineticMomentum] at h2
    push_cast at h2 ⊢
    linear_combination (p i y : ℂ) * h2
  have h := hgl y hy
  have he : glOperator M ψ A y
      = ((M.α + M.β * n + (∑ i, p i y ^ 2) / (2 * M.m) : ℝ)
          - Complex.I * (M.ħ * (∑ i, partialDeriv i (p i) y) / (2 * M.m) : ℝ)) * ψ y := by
    simp only [glOperator, hPP, hn y hy, Fin.sum_univ_three]
    push_cast
    ring
  have hψ0 : ψ y ≠ 0 := by
    intro h0
    have := hn y hy
    rw [h0, norm_zero, zero_pow two_ne_zero] at this
    exact hn0.ne this
  rw [he, mul_eq_zero, or_iff_left hψ0] at h
  have h' := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, zero_mul, mul_zero, sub_self, sub_zero] at h'
  have hsum : ∑ i, p i y ^ 2 = (M.m / (M.q * n)) ^ 2 * ∑ i, j y i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_pow]
  have hn' := hn0.ne'
  rw [hsum] at h'
  field_simp at h' ⊢
  linear_combination h'

/-- **No exact solution with constant `|ψ|` carries a current or a field.** If the
Ginzburg–Landau equations hold on an open set on which `|ψ|² = n > 0`, then `j = 0`, `∇×A = 0` and
`n = -α/β` there. -/
theorem field_eq_zero_of_norm_sq_eq (hψ : ContDiff ℝ 3 ψ) (hA : ContDiff ℝ 2 A) (hU : IsOpen U)
    (hn : ∀ y ∈ U, ‖ψ y‖ ^ 2 = n) (hn0 : 0 < n) (hgl : ∀ y ∈ U, glOperator M ψ A y = 0)
    (hmax : ∀ y ∈ U, curl (curl A) y = supercurrent M ψ A y) (hx : x ∈ U) :
    supercurrent M ψ A x = 0 ∧ curl A x = 0 ∧ n = -M.α / M.β := by
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hA1 : ContDiff ℝ 1 A := hA.of_le one_le_two
  set j := supercurrent M ψ A with hjdef
  have hj : ContDiff ℝ 2 j := contDiff_supercurrent hA (by norm_num [hψ])
  have hjk : ∀ k, ContDiff ℝ 2 fun y => j y k := contDiff_pi.1 hj
  have hm := M.m_pos.ne'
  have hq := M.q_ne_zero
  -- hence `|j|` is constant
  have hjsq : ∀ y ∈ U, ∑ i, j y i ^ 2 = -(2 * M.m * (M.α + M.β * n)) * (M.q * n / M.m) ^ 2 :=
    fun y hy => sum_supercurrent_sq_of_norm_sq_eq hψ2 hA hψ hU hn hn0 hgl hy
  -- `Δj = j/λ²`
  have hlam : ∀ i, ∀ y ∈ U,
      laplacian (fun z => j z i) y = M.q ^ 2 * n / M.m * j y i := by
    intro i y hy
    have h1 : curl (curl j) y = -(M.q ^ 2 * n / M.m) • curl (curl A) y := by
      have h : curl j =ᶠ[𝓝 y] fun z => -(M.q ^ 2 * n / M.m) • curl A z := by
        filter_upwards [hU.mem_nhds hy] with z hz
        exact curl_supercurrent_of_norm_sq_eq hψ2 hA1 hU hn hz
      rw [curl_congr_of_eventuallyEq h, curl_const_smul]
      exact (contDiff_curl (n := 1) (by norm_num [hA])).differentiable one_ne_zero y
    have hdiv : divergence j =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact divergence_supercurrent_eq_zero hψ2 hA1 (hgl z hz)
    have h2 := curl_curl hj y i
    rw [partialDeriv_congr_of_eventuallyEq hdiv, partialDeriv_const, zero_sub, h1,
      Pi.smul_apply, smul_eq_mul, hmax y hy] at h2
    linear_combination h2
  have hc : 0 < M.q ^ 2 * n / M.m :=
    div_pos (mul_pos (sq_pos_of_ne_zero hq) hn0) M.m_pos
  have hj0 : ∀ i, j x i = 0 ∧ ∀ k, partialDeriv k (fun z => j z i) x = 0 :=
    eq_zero_of_laplacian_eq_of_sum_sq_eventually_eq hjk hc (fun i => hlam i x hx)
      (by filter_upwards [hU.mem_nhds hx] with y hy using hjsq y hy)
  have hjx : j x = 0 := funext fun i => (hj0 i).1
  refine ⟨hjx, ?_, ?_⟩
  · have hcurl : curl j x = 0 := by
      funext i
      fin_cases i <;> simp [curl, (hj0 _).2]
    rw [hjdef, curl_supercurrent_of_norm_sq_eq hψ2 hA1 hU hn hx] at hcurl
    exact (smul_eq_zero.1 hcurl).resolve_left
      (neg_ne_zero.2 (div_pos (mul_pos (sq_pos_of_ne_zero hq) hn0) M.m_pos).ne')
  · have h := hjsq x hx
    simp only [hjx, Pi.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero] at h
    have h1 : (M.q * n / M.m) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (div_ne_zero (mul_ne_zero hq hn0.ne') hm)
    have h2 := (mul_eq_zero.1 h.symm).resolve_right h1
    have h3 : M.α + M.β * n = 0 :=
      (mul_eq_zero.1 (neg_eq_zero.1 h2)).resolve_left (mul_ne_zero two_ne_zero hm)
    rw [eq_div_iff M.β_pos.ne']
    linear_combination h3

/-! ### The Meissner effect -/

/-- **Meissner effect on the whole space**: a bounded `C²` field with `ΔB = B/λ²` vanishes. -/
theorem eq_zero_of_screened_of_bounded {lam C : ℝ} (hlam : lam ≠ 0) (hB : ContDiff ℝ 2 B)
    (hΔ : ∀ y i, laplacian (fun z => B z i) y = lam⁻¹ ^ 2 * B y i)
    (hC : ∀ y i, |B y i| ≤ C) : B = 0 := by
  funext x i
  refine eq_zero_of_laplacian_eq_of_bounded (inv_pos.2 (abs_pos.2 hlam)) (contDiff_pi.1 hB i)
    (fun y => ?_) (fun y => hC y i) x
  rw [hΔ y i, inv_pow, inv_pow, sq_abs]

/-- A bounded field with `ΔB = B/λ²` in the half-space `x₂ > 0`, continuous up to the boundary. -/
structure IsScreenedInHalfSpace (lam : ℝ) (B : Space → Space) : Prop where
  continuousOn : ContinuousOn B {y | 0 ≤ y 2}
  contDiffOn : ContDiffOn ℝ 2 B {y | 0 < y 2}
  /-- London's equation `ΔB = B/λ²` inside. -/
  laplacian_eq : ∀ y, 0 < y 2 → ∀ i, laplacian (fun z => B z i) y = lam⁻¹ ^ 2 * B y i
  /-- The field stays bounded far from the surface. -/
  bounded : ∃ C, ∀ y, 0 ≤ y 2 → ∀ i, |B y i| ≤ C

/-- **Meissner effect in a half-space**: the Euclidean length of the field at the depth `x₂` is at
most `exp(-x₂/λ)` times a bound `M` for its length on the surface. -/
theorem sum_sq_le_of_screened_halfSpace {lam M : ℝ} (hlam : 0 < lam)
    (hB : IsScreenedInHalfSpace lam B) (hM : ∀ y, y 2 = 0 → ∑ i, B y i ^ 2 ≤ M ^ 2)
    (hx : 0 ≤ x 2) : ∑ i, B x i ^ 2 ≤ (M * Real.exp (-x 2 / lam)) ^ 2 := by
  obtain ⟨C, hC⟩ := hB.bounded
  -- apply the scalar estimate to the component along `e = B x`
  set e : Space := B x with he
  set u : Space → ℝ := fun y => e 0 * B y 0 + e 1 * B y 1 + e 2 * B y 2 with hu
  have hcont : ∀ i, ContinuousOn (fun y => B y i) {y | 0 ≤ y 2} := fun i =>
    continuousOn_pi.1 hB.continuousOn i
  have hdiff : ∀ i, ContDiffOn ℝ 2 (fun y => B y i) {y | 0 < y 2} := fun i =>
    contDiffOn_pi.1 hB.contDiffOn i
  have hopen : IsOpen {y : Space | 0 < y 2} := isOpen_lt continuous_const (continuous_apply 2)
  set r : ℝ := √(∑ i, e i ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = ∑ i, e i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have huc : ContinuousOn u {y | 0 ≤ y 2} :=
    ((continuousOn_const.mul (hcont 0)).add (continuousOn_const.mul (hcont 1))).add
      (continuousOn_const.mul (hcont 2))
  have hud : ContDiffOn ℝ 2 u {y | 0 < y 2} :=
    ((contDiffOn_const.mul (hdiff 0)).add (contDiffOn_const.mul (hdiff 1))).add
      (contDiffOn_const.mul (hdiff 2))
  have huΔ : ∀ y : Space, 0 < y 2 → laplacian u y = lam⁻¹ ^ 2 * u y := by
    intro y hy
    have hat : ∀ i, ContDiffAt ℝ 2 (fun z => B z i) y := fun i =>
      (hdiff i).contDiffAt (hopen.mem_nhds hy)
    have h0 : ContDiffAt ℝ 2 (fun z => e 0 * B z 0) y := contDiffAt_const.mul (hat 0)
    have h01 : ContDiffAt ℝ 2 (fun z => e 0 * B z 0 + e 1 * B z 1) y :=
      h0.add (contDiffAt_const.mul (hat 1))
    have hfirst : laplacian (fun z => e 0 * B z 0) y
        = e 0 * laplacian (fun z => B z 0) y := by
      have h := laplacian_add_const_mul (f := fun _ => 0) (g := fun z => B z 0) (x := y)
        contDiffAt_const (hat 0) (e 0)
      simpa only [zero_add, laplacian_const] using h
    simp only [hu]
    rw [laplacian_add_const_mul h01 (hat 2), laplacian_add_const_mul h0 (hat 1), hfirst,
      hB.laplacian_eq y hy, hB.laplacian_eq y hy, hB.laplacian_eq y hy]
    ring
  have hcs : ∀ y : Space, |u y| ≤ r * √(∑ i, B y i ^ 2) := by
    intro y
    rw [hr, ← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => e i) (fun i => B y i)
    simpa only [hu, Fin.sum_univ_three] using h
  have hbound : ∀ y : Space, 0 ≤ y 2 → |u y| ≤ r * √(∑ _i : Fin 3, C ^ 2) := by
    intro y hy
    refine (hcs y).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hr0)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC y hy i) 2
  have hsurf : ∀ y : Space, y 2 = 0 → |u y| ≤ r * |M| := by
    intro y hy
    refine (hcs y).trans (mul_le_mul_of_nonneg_left ?_ hr0)
    exact (Real.sqrt_le_sqrt (hM y hy)).trans_eq (Real.sqrt_sq_eq_abs M)
  have h := abs_le_mul_exp_of_halfSpace 2 (inv_pos.2 hlam) huc hud huΔ hbound hsurf hx
  have hux : u x = r ^ 2 := by
    rw [hr2, Fin.sum_univ_three]
    simp only [hu, he]
    ring
  rw [hux, abs_of_nonneg (sq_nonneg r)] at h
  have hexp : -lam⁻¹ * x 2 = -x 2 / lam := by ring
  rw [hexp] at h
  have habs : (M * Real.exp (-x 2 / lam)) ^ 2 = (|M| * Real.exp (-x 2 / lam)) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
  rw [← hr2, habs]
  refine pow_le_pow_left₀ hr0 ?_ 2
  rcases hr0.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (abs_nonneg M) (Real.exp_pos _).le
  · refine le_of_mul_le_mul_left ?_ h0
    rw [← sq, ← mul_assoc]
    exact h

/-- **The screening solution is unique**: with the constant value `B₀` on the surface, the only
bounded solution in the half-space is `B₀ exp(-x₂/λ)`. -/
theorem eq_of_screened_halfSpace {lam : ℝ} {B₀ : Space} (hlam : 0 < lam)
    (hB : IsScreenedInHalfSpace lam B) (h0 : ∀ y, y 2 = 0 → B y = B₀) (hx : 0 ≤ x 2) :
    B x = Real.exp (-x 2 / lam) • B₀ := by
  obtain ⟨C, hC⟩ := hB.bounded
  have hopen : IsOpen {y : Space | 0 < y 2} := isOpen_lt continuous_const (continuous_apply 2)
  funext i
  set u : Space → ℝ := fun y => B y i + (-1) * (B₀ i * Real.exp (-lam⁻¹ * y 2)) with hu
  have hexp : ContDiff ℝ 2 fun y : Space => B₀ i * Real.exp (-lam⁻¹ * y 2) :=
    contDiff_const_mul_exp_neg_mul _ _ _
  have huc : ContinuousOn u {y | 0 ≤ y 2} :=
    (continuousOn_pi.1 hB.continuousOn i).add
      (continuousOn_const.mul hexp.continuous.continuousOn)
  have hud : ContDiffOn ℝ 2 u {y | 0 < y 2} :=
    (contDiffOn_pi.1 hB.contDiffOn i).add (contDiffOn_const.mul hexp.contDiffOn)
  have huΔ : ∀ y : Space, 0 < y 2 → laplacian u y = lam⁻¹ ^ 2 * u y := by
    intro y hy
    simp only [hu]
    rw [laplacian_add_const_mul ((contDiffOn_pi.1 hB.contDiffOn i).contDiffAt
      (hopen.mem_nhds hy)) hexp.contDiffAt, hB.laplacian_eq y hy, laplacian_exp_neg_mul]
    ring
  have hbound : ∀ y : Space, 0 ≤ y 2 → |u y| ≤ C + |B₀ i| := by
    intro y hy
    refine (abs_add_le _ _).trans (add_le_add (hC y hy i) ?_)
    rw [neg_one_mul, abs_neg, abs_mul, Real.abs_exp]
    refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (inv_nonneg.2 hlam.le)) hy
  have hsurf : ∀ y : Space, y 2 = 0 → |u y| ≤ 0 := by
    intro y hy
    refine le_of_eq (abs_eq_zero.2 ?_)
    simp only [hu, h0 y hy, hy, mul_zero, Real.exp_zero]
    ring
  have h := abs_le_mul_exp_of_halfSpace 2 (inv_pos.2 hlam) huc hud huΔ hbound hsurf hx
  rw [zero_mul] at h
  have h' := abs_nonpos_iff.1 h
  have he : -lam⁻¹ * x 2 = -x 2 / lam := by ring
  simp only [hu, he] at h'
  rw [Pi.smul_apply, smul_eq_mul]
  linear_combination h'

/-- The screening field satisfies the hypotheses, so they can be met. -/
theorem isScreenedInHalfSpace_exp {lam : ℝ} (hlam : 0 < lam) (B₀ : Space) :
    IsScreenedInHalfSpace lam fun x => Real.exp (-lam⁻¹ * x 2) • B₀ := by
  have hc : ∀ i, (fun z : Space => (Real.exp (-lam⁻¹ * z 2) • B₀) i)
      = fun z => B₀ i * Real.exp (-lam⁻¹ * z 2) := fun i => by
    funext z
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  have hs : ContDiff ℝ 2 fun x : Space => Real.exp (-lam⁻¹ * x 2) • B₀ :=
    contDiff_pi.2 fun i => by
      rw [hc]
      exact contDiff_const_mul_exp_neg_mul _ _ _
  refine ⟨hs.continuous.continuousOn, hs.contDiffOn, fun y _ i => ?_, ∑ i, |B₀ i|,
    fun y hy i => ?_⟩
  · rw [hc, laplacian_exp_neg_mul, Pi.smul_apply, smul_eq_mul, mul_comm (B₀ i)]
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.abs_exp]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (B₀ j)) (Finset.mem_univ i))
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (inv_nonneg.2 hlam.le)) hy

/-- A screening field `exp(-x₂/λ) B₀` without sources, `∇·B = 0`, is parallel to the surface. -/
theorem apply_two_eq_zero_of_divergence_eq_zero {lam : ℝ} (hlam : lam ≠ 0) {B₀ x : Space}
    (h : divergence (fun y => Real.exp (-lam⁻¹ * y 2) • B₀) x = 0) : B₀ 2 = 0 := by
  have hc : ∀ i, (fun z : Space => (Real.exp (-lam⁻¹ * z 2) • B₀) i)
      = fun z => B₀ i * Real.exp (-lam⁻¹ * z 2) := fun i => by
    funext z
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  simp only [divergence, Fin.sum_univ_three, hc, partialDeriv_exp_neg_mul, Fin.reduceEq,
    ↓reduceIte, zero_mul, zero_add] at h
  have h1 := (mul_eq_zero.1 h).resolve_left (neg_ne_zero.2 (inv_ne_zero hlam))
  exact (mul_eq_zero.1 h1).resolve_right (Real.exp_pos _).ne'

/-- London's vector potential `λ exp(-x₂/λ) (-B₀₁, B₀₀, 0)` for a field parallel to the surface. -/
noncomputable def londonPotential (lam : ℝ) (B₀ : Space) (x : Space) : Space :=
  ![-lam * B₀ 1 * Real.exp (-lam⁻¹ * x 2), lam * B₀ 0 * Real.exp (-lam⁻¹ * x 2), 0]

/-- **The screening solution**: `∇×A = exp(-x₂/λ) (B₀₀, B₀₁, 0)` and `∇×(∇×A) = -A/λ²`, London's
equation in the form `j = -(q²n/m) A`. A field with a normal component at the surface is not
possible, because `∇·B = 0`. -/
theorem curl_curl_londonPotential {lam : ℝ} (hlam : lam ≠ 0) (B₀ : Space) :
    curl (londonPotential lam B₀)
        = (fun x => Real.exp (-lam⁻¹ * x 2) • ![B₀ 0, B₀ 1, 0]) ∧
      curl (curl (londonPotential lam B₀))
        = fun x => -(lam⁻¹ ^ 2) • londonPotential lam B₀ x := by
  have hd : ∀ (c : ℝ) (j : Fin 3) (x : Space),
      partialDeriv j (fun y : Space => c * Real.exp (-lam⁻¹ * y 2)) x
        = (if (2 : Fin 3) = j then -lam⁻¹ else 0) * (c * Real.exp (-lam⁻¹ * x 2)) := fun c j x =>
    partialDeriv_exp_neg_mul _ _ _ _ _
  have h1 : curl (londonPotential lam B₀)
      = fun x => ![B₀ 0 * Real.exp (-lam⁻¹ * x 2), B₀ 1 * Real.exp (-lam⁻¹ * x 2), 0] := by
    funext x i
    fin_cases i <;> simp only [curl, londonPotential, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, hd, partialDeriv_const, Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero,
      zero_sub, sub_self]
    · field_simp
    · field_simp
  refine ⟨?_, ?_⟩
  · rw [h1]
    funext x i
    fin_cases i <;> simp [mul_comm]
  · rw [h1]
    funext x i
    fin_cases i <;> simp only [curl, londonPotential, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, hd, partialDeriv_const, Fin.reduceEq, ↓reduceIte, zero_mul, sub_zero,
      zero_sub, sub_self, Pi.smul_apply, smul_eq_mul, mul_zero]
    · field_simp
    · field_simp

end PhysicsMath.CondensedMatter.Superconductivity
