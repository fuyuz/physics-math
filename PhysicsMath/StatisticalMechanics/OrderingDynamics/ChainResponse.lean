module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.Chain
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.Response

/-!
# Two-time functions and response of the Ising chain

On the ring the mean of a spin evolved for the time `τ` is `∑_k q_τ(i - k) σ_k`, where `q` is the
distribution of a walk on the ring. Hence the two-time correlation of translation-invariant states,
and the response of a spin to a magnetic field at one site, for every `γ ∈ [0, 1]`.

## Physical assumptions
Those of `Chain.lean` and `Response.lean`. The rates with a field at the site `j`,
`βh = H`, are Glauber's rates, written so that they are also defined at zero temperature
(`fieldRate`).

## Main definitions
- `ringKernel N γ τ k`: `q_τ(k)`
- `fieldRate γ j H i σ`, `fieldRates γ j H`, `fieldRatesDeriv γ j`

## Main results
- `hasDerivAt_ringKernel`: `q' = -q + (γ/2)(q(k-1) + q(k+1))`, `q_0 = δ`
- `transitionOp_spin`: `P_τ σ_i = ∑_k q_τ(i - k) σ_k`
- `twoTime_spin`: `⟨σ_i(t) σ_j(s)⟩ = ∑_k q_{t-s}(i - k) C_{k-j}(s)`
- `glauberRate_field_eq`: `fieldRate` is Glauber's rate with a field
- `responseKernel_spin`: `R_ij(t,s) = q_{t-s}(i - j) (1 - (γ²/2)(1 + C_2(s)))`
- `hasDerivAt_mean_spin_field`: it is the linear response of the mean spin

## References
- R. J. Glauber, *Time-Dependent Statistics of the Ising Model*, J. Math. Phys. **4**, 294 (1963)
- C. Godrèche, J. M. Luck, *Response of non-equilibrium systems at criticality: exact results for
  the Glauber-Ising chain*, J. Phys. A **33**, 1151 (2000)
-/

@[expose] public section

open Finset Filter Set Real
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.OrderingDynamics

open Mathematics Canonical StochasticThermodynamics ExclusionProcesses

variable {N : ℕ} [NeZero N] {γ τ : ℝ}

/-! ### The walk on the ring -/

/-- The distribution `q_τ(k)` of the walk on the ring that satisfies `q' = -q + (γ/2)(q(k-1) +
q(k+1))` and starts at `0`. -/
noncomputable def ringKernel (N : ℕ) [NeZero N] (γ τ : ℝ) (k : ZMod N) : ℝ :=
  (∑ m : ZMod N, (ZMod.stdAddChar (m * k)).re
    * exp (-τ * (1 - γ * (ZMod.stdAddChar m).re))) / N

theorem ringKernel_time_zero (γ : ℝ) (k : ZMod N) :
    ringKernel N γ 0 k = if k = 0 then 1 else 0 := by
  have h := AddChar.sum_mulShift k (ZMod.isPrimitive_stdAddChar N)
  unfold ringKernel
  simp only [neg_zero, zero_mul, exp_zero, mul_one]
  rw [← Complex.re_sum, h, ZMod.card]
  split_ifs
  · rw [Complex.natCast_re, div_self (Nat.cast_ne_zero.2 (NeZero.ne N))]
  · simp

private theorem re_stdAddChar_neighbours (a b : ZMod N) :
    (ZMod.stdAddChar (a - b)).re + (ZMod.stdAddChar (a + b)).re
      = 2 * (ZMod.stdAddChar b).re * (ZMod.stdAddChar a).re := by
  have hconj : ZMod.stdAddChar (-b) = (starRingEnd ℂ) (ZMod.stdAddChar b) :=
    AddChar.map_neg_eq_conj _ _
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hconj, Complex.mul_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem hasDerivAt_ringKernel (γ τ : ℝ) (k : ZMod N) :
    HasDerivAt (fun τ => ringKernel N γ τ k)
      (-ringKernel N γ τ k + γ / 2 * (ringKernel N γ τ (k - 1) + ringKernel N γ τ (k + 1))) τ := by
  have h : ∀ m : ZMod N, HasDerivAt
      (fun τ => (ZMod.stdAddChar (m * k)).re * exp (-τ * (1 - γ * (ZMod.stdAddChar m).re)))
      ((ZMod.stdAddChar (m * k)).re * (exp (-τ * (1 - γ * (ZMod.stdAddChar m).re))
        * -(1 - γ * (ZMod.stdAddChar m).re))) τ := fun m => by
    have he := (((hasDerivAt_id τ).neg).mul_const (1 - γ * (ZMod.stdAddChar m).re)).exp
    simp only [id, Pi.neg_apply, neg_one_mul] at he
    exact he.const_mul _
  unfold ringKernel
  refine ((HasDerivAt.fun_sum fun m _ => h m).div_const _).congr_deriv ?_
  simp only [← add_div, mul_div_assoc', ← neg_div]
  congr 1
  rw [← sum_add_distrib, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  have hn := re_stdAddChar_neighbours (m * k) m
  rw [show m * (k - 1) = m * k - m by ring, show m * (k + 1) = m * k + m by ring]
  linear_combination (-(γ / 2) * exp (-τ * (1 - γ * (ZMod.stdAddChar m).re))) * hn

/-- **The evolved spin**: `P_τ σ_i = ∑_k q_τ(i - k) σ_k`. -/
theorem transitionOp_spin (γ τ : ℝ) (i : ZMod N) :
    transitionOp (chainRates γ) τ (fun σ => spin σ i)
      = fun σ => ∑ k, ringKernel N γ τ (i - k) * spin σ k := by
  refine (transitionOp_unique (r := chainRates (N := N) γ)
    (u := fun τ σ => ∑ k, ringKernel N γ τ (i - k) * spin σ k) ?_ (fun u => ?_) τ).symm
  · funext σ
    simp [ringKernel_time_zero, sub_eq_zero]
  refine hasDerivAt_pi.2 fun σ => ?_
  refine (HasDerivAt.fun_sum fun k _ =>
    (hasDerivAt_ringKernel γ u (i - k)).mul_const (spin σ k)).congr_deriv ?_
  set q := fun k => ringKernel N γ u k with hq
  have hgen : backwardOp (chainRates γ) (fun σ => ∑ k, q (i - k) * spin σ k) σ
      = ∑ k, q (i - k) * (-spin σ k + γ / 2 * (spin σ (k - 1) + spin σ (k + 1))) := by
    have h1 : ∀ k, ∑ τ', chainRates γ σ τ' * (spin τ' k - spin σ k)
        = -spin σ k + γ / 2 * (spin σ (k - 1) + spin σ (k + 1)) := fun k => by
      have h2 : ∑ τ', chainRates γ σ τ' * (spin τ' k - spin σ k)
          = generatorOn flipSpin (chainRate γ) (fun σ => spin σ k) σ := by
        unfold chainRates moveRates generatorOn
        simp only [sum_mul, ite_mul, zero_mul]
        rw [sum_comm]
        exact sum_congr rfl fun m _ => by
          rw [sum_ite_eq univ (flipSpin m σ), ite_eq_left (Finset.mem_univ _)]
      rw [h2, generatorOn_spin, chainRate]
      linear_combination (γ / 2) * (spin σ (k - 1) + spin σ (k + 1)) * spin_mul_self σ k
    rw [backwardOp_apply]
    simp only [← sum_sub_distrib, ← mul_sub, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← h1, mul_sum]
    exact sum_congr rfl fun τ' _ => by ring
  rw [hgen]
  have hshift1 : ∑ k, q (i - k) * spin σ (k - 1) = ∑ k, q (i - k - 1) * spin σ k := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))]
    simp only [Equiv.coe_addRight, add_sub_cancel_right, sub_add_eq_sub_sub]
  have hshift2 : ∑ k, q (i - k) * spin σ (k + 1) = ∑ k, q (i - k + 1) * spin σ k := by
    rw [← Equiv.sum_comp (Equiv.subRight (1 : ZMod N))]
    simp only [Equiv.subRight_apply, sub_add_cancel, sub_sub_eq_add_sub, add_sub_right_comm]
  have e1 : ∑ k, (-q (i - k) + γ / 2 * (q (i - k - 1) + q (i - k + 1))) * spin σ k
      = -(∑ k, q (i - k) * spin σ k)
        + γ / 2 * ((∑ k, q (i - k - 1) * spin σ k) + ∑ k, q (i - k + 1) * spin σ k) := by
    rw [mul_add, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  have e2 : ∑ k, q (i - k) * (-spin σ k + γ / 2 * (spin σ (k - 1) + spin σ (k + 1)))
      = -(∑ k, q (i - k) * spin σ k)
        + γ / 2 * ((∑ k, q (i - k) * spin σ (k - 1)) + ∑ k, q (i - k) * spin σ (k + 1)) := by
    rw [mul_add, mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [e2, hshift1, hshift2, ← e1]

variable {p : ℝ → (ZMod N → ℤˣ) → ℝ}

/-- **The two-time correlation** of a translation-invariant state:
`⟨σ_i(t) σ_j(s)⟩ = ∑_k q_{t-s}(i - k) C_{k-j}(s)`. -/
theorem twoTime_spin (hp : SolvesMasterEquation (fun _ => chainRates γ) p (Ici 0))
    (h0 : IsTranslationInvariant (p 0)) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (i j : ZMod N) :
    twoTime (chainRates γ) p (fun σ => spin σ i) (fun σ => spin σ j) t s
      = ∑ k, ringKernel N γ (t - s) (i - k) * pairCorrelation (p s) (k - j) := by
  have hinv := isTranslationInvariant_of_solves hp h0 hs
  have h : ∀ k, pairCorrelation (p s) (k - j)
      = meanOf (p s) fun σ => spin σ j * spin σ k := fun k =>
    (meanOf_spin_mul_of_invariant hinv j k).symm
  simp only [twoTime, transitionOp_spin, h, meanOf, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun σ _ => by ring

/-! ### A magnetic field at one site -/

/-- **Glauber's rate with the field `βh = H` at the site `j`**:
`½ (1 - σ_j (m + tanh H)/(1 + m tanh H))` with `m = (γ/2)(σ_{j-1} + σ_{j+1})` at `j`, and the rate
without field elsewhere. -/
noncomputable def fieldRate (γ : ℝ) (j : ZMod N) (H : ℝ) (i : ZMod N) (σ : ZMod N → ℤˣ) : ℝ :=
  if i = j then
    (1 - spin σ i * ((γ / 2 * (spin σ (i - 1) + spin σ (i + 1)) + tanh H)
      / (1 + γ / 2 * (spin σ (i - 1) + spin σ (i + 1)) * tanh H))) / 2
  else chainRate γ i σ

/-- The rates between configurations with the field `H` at the site `j`. -/
noncomputable def fieldRates (γ : ℝ) (j : ZMod N) (H : ℝ) :
    (ZMod N → ℤˣ) → (ZMod N → ℤˣ) → ℝ :=
  moveRates flipSpin (fieldRate γ j H)

/-- The derivative of the rates with respect to the field at `H = 0`. -/
noncomputable def fieldRatesDeriv (γ : ℝ) (j : ZMod N) :
    (ZMod N → ℤˣ) → (ZMod N → ℤˣ) → ℝ :=
  moveRates flipSpin fun i σ => if i = j then
    -(spin σ i / 2) * (1 - (γ / 2 * (spin σ (i - 1) + spin σ (i + 1))) ^ 2) else 0

omit [NeZero N] in
private theorem abs_meanField_le (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (i : ZMod N) (σ : ZMod N → ℤˣ) :
    |γ / 2 * (spin σ (i - 1) + spin σ (i + 1))| ≤ 1 := by
  have h : |spin σ (i - 1) + spin σ (i + 1)| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_spin, abs_spin, one_add_one_eq_two]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ / 2)]
  nlinarith [abs_nonneg (spin σ (i - 1) + spin σ (i + 1))]

private theorem one_add_mul_tanh_pos {m : ℝ} (hm : |m| ≤ 1) (H : ℝ) : 0 < 1 + m * tanh H := by
  have h : |m * tanh H| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans_lt (abs_tanh_lt_one _)
  linarith [(abs_lt.1 h).1]

omit [NeZero N] in
theorem fieldRate_nonneg (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (j : ZMod N) (H : ℝ) (i : ZMod N)
    (σ : ZMod N → ℤˣ) : 0 ≤ fieldRate γ j H i σ := by
  unfold fieldRate
  split_ifs
  · set m := γ / 2 * (spin σ (i - 1) + spin σ (i + 1)) with hm
    have hm1 : |m| ≤ 1 := abs_meanField_le h0 h1 i σ
    have hd := one_add_mul_tanh_pos hm1 H
    have hT := abs_lt.1 (abs_tanh_lt_one H)
    have hm2 := abs_le.1 hm1
    have h : |(m + tanh H) / (1 + m * tanh H)| ≤ 1 := by
      rw [abs_div, abs_of_pos hd, div_le_one hd, abs_le]
      constructor <;> nlinarith
    have h' : spin σ i * ((m + tanh H) / (1 + m * tanh H)) ≤ 1 := by
      refine (le_abs_self _).trans ?_
      rwa [abs_mul, abs_spin, one_mul]
    linarith
  · exact chainRate_nonneg h0 h1 i σ

theorem fieldRates_zero (γ : ℝ) (j : ZMod N) : fieldRates γ j 0 = chainRates γ := by
  unfold fieldRates chainRates
  congr 1
  funext i σ
  unfold fieldRate chainRate
  split_ifs
  · rw [tanh_zero, add_zero, mul_zero, add_zero, div_one]
    ring
  · rfl

private theorem tanh_add_eq (x y : ℝ) : tanh (x + y) = (tanh x + tanh y) / (1 + tanh x * tanh y) := by
  have hx := (cosh_pos x).ne'
  have hy := (cosh_pos y).ne'
  have h : cosh x * cosh y + sinh x * sinh y ≠ 0 := by
    rw [← cosh_add]
    exact (cosh_pos _).ne'
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, sinh_add, cosh_add]
  field_simp

/-- **`fieldRate` is Glauber's rate** of the ring of `N ≥ 3` spins with a field `h` at the site
`j`, with `γ = tanh(2βJ)` and `H = βh`. -/
theorem glauberRate_field_eq (hN : 3 ≤ N) (J β h : ℝ) (j i : ZMod N) (σ : ZMod N → ℤˣ) :
    glauberRate (chainCouplings N J) (Pi.single j h) β i σ
      = fieldRate (tanh (2 * (β * J))) j (β * h) i σ := by
  have h0 := glauberRate_chainCouplings hN J β i σ
  have hloc : localField (chainCouplings N J) (Pi.single j h) σ i
      = localField (chainCouplings N J) 0 σ i + if i = j then h else 0 := by
    rw [localField, localField, Pi.zero_apply, add_zero, Pi.single_apply]
  unfold fieldRate
  split_ifs with hij
  swap
  · rw [← h0, glauberRate, glauberRate, hloc, ite_eq_right hij, add_zero]
  have ht : tanh (β * localField (chainCouplings N J) 0 σ i)
      = tanh (2 * (β * J)) / 2 * (spin σ (i - 1) + spin σ (i + 1)) := by
    rw [glauberRate, chainRate] at h0
    have h2 : spin σ i * tanh (β * localField (chainCouplings N J) 0 σ i)
        = spin σ i * (tanh (2 * (β * J)) / 2 * (spin σ (i - 1) + spin σ (i + 1))) := by
      linear_combination (-2 : ℝ) * h0
    refine mul_left_cancel₀ (fun hs => ?_) h2
    have := spin_mul_self σ i
    rw [hs, mul_zero] at this
    exact zero_ne_one this
  rw [glauberRate, hloc, ite_eq_left hij, mul_add, tanh_add_eq, ht]

omit [NeZero N] in
private theorem hasDerivAt_fieldRate (j i : ZMod N)
    (σ : ZMod N → ℤˣ) :
    HasDerivAt (fun H => fieldRate γ j H i σ)
      (if i = j then -(spin σ i / 2) * (1 - (γ / 2 * (spin σ (i - 1) + spin σ (i + 1))) ^ 2)
        else 0) 0 := by
  unfold fieldRate
  split_ifs with h
  swap
  · exact hasDerivAt_const _ _
  set m := γ / 2 * (spin σ (i - 1) + spin σ (i + 1)) with hm
  have ht : HasDerivAt tanh 1 0 := by
    have h := (hasDerivAt_sinh 0).div (hasDerivAt_cosh 0) (cosh_pos 0).ne'
    simp only [cosh_zero, sinh_zero, mul_one, mul_zero, sub_zero, one_pow, div_one] at h
    have e : tanh = fun x => sinh x / cosh x := funext tanh_eq_sinh_div_cosh
    rwa [e]
  have hq := (ht.const_add m).div ((ht.const_mul m).const_add 1)
    (by rw [tanh_zero, mul_zero, add_zero]; exact one_ne_zero)
  have h := ((hq.const_mul (spin σ i)).const_sub 1).div_const 2
  refine h.congr_deriv ?_
  rw [tanh_zero]
  ring

/-- **The linear response** of the mean spin to the field: if the field at the site `j` at the time
`u` is `H φ(u)`, the derivative of `⟨σ_i⟩_t` with respect to `H` at `0` is
`∫_0^t φ(u) R_ij(t, u) du`. -/
theorem hasDerivAt_mean_spin_field (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {φ : ℝ → ℝ} (hφ : Continuous φ)
    {t : ℝ} (ht : 0 ≤ t) (i j : ZMod N) {p : ℝ → ℝ → (ZMod N → ℤˣ) → ℝ}
    (hp : ∀ H, SolvesMasterEquation (fun u => fieldRates γ j (H * φ u)) (p H) (Icc 0 t))
    {p₀ : (ZMod N → ℤˣ) → ℝ} (h0 : ∀ H, p H 0 = p₀) (hp₀ : IsDistribution p₀) :
    HasDerivAt (fun H => meanOf (p H t) fun σ => spin σ i)
      (∫ u in (0 : ℝ)..t, φ u * responseKernel (chainRates γ) (fieldRatesDeriv γ j) (p 0)
        (fun σ => spin σ i) t u) 0 := by
  have hrate : ∀ H, IsRateMatrix (fieldRates γ j H) := fun H =>
    isRateMatrix_moveRates fun k σ => fieldRate_nonneg hγ0 hγ1 j H k σ
  have hc : ∀ (k : ZMod N) (σ : ZMod N → ℤˣ), Continuous fun H => fieldRate γ j H k σ := by
    intro k σ
    unfold fieldRate
    split_ifs
    swap
    · exact continuous_const
    have htc : Continuous tanh := by
      have e : tanh = fun x => sinh x / cosh x := funext tanh_eq_sinh_div_cosh
      rw [e]
      exact continuous_sinh.div continuous_cosh fun x => (cosh_pos x).ne'
    refine (continuous_const.sub (continuous_const.mul
      ((continuous_const.add htc).div (continuous_const.add (continuous_const.mul htc))
        fun H => ?_))).div_const 2
    exact (one_add_mul_tanh_pos (abs_meanField_le hγ0 hγ1 k σ) H).ne'
  have h := hasDerivAt_mean_field (r := fieldRates γ j) (r' := fieldRatesDeriv γ j) ht hrate
    (fun σ τ => by
      unfold fieldRates moveRates
      refine continuous_finsetSum _ fun k _ => ?_
      split_ifs
      exacts [hc k σ, continuous_const])
    (fun σ τ => by
      unfold fieldRates fieldRatesDeriv moveRates
      refine HasDerivAt.fun_sum fun k _ => ?_
      split_ifs
      exacts [hasDerivAt_fieldRate j k σ, hasDerivAt_const _ _])
    hφ hp h0 hp₀ fun σ => spin σ i
  rwa [fieldRates_zero] at h

/-- **The response function of the chain**:
`R_ij(t, s) = q_{t-s}(i - j) (1 - (γ²/2)(1 + C_2(s)))`. -/
theorem responseKernel_spin (hp : SolvesMasterEquation (fun _ => chainRates γ) p (Ici 0))
    (h0 : IsTranslationInvariant (p 0)) {s : ℝ} (hs : 0 ≤ s) (hsum : ∑ σ, p s σ = 1) (t : ℝ)
    (i j : ZMod N) :
    responseKernel (chainRates γ) (fieldRatesDeriv γ j) p (fun σ => spin σ i) t s
      = ringKernel N γ (t - s) (i - j)
        * (1 - γ ^ 2 / 2 * (1 + pairCorrelation (p s) 2)) := by
  have hinv := isTranslationInvariant_of_solves hp h0 hs
  set q := ringKernel N γ (t - s) (i - j) with hq
  have hkey : ∀ σ : ZMod N → ℤˣ, ∑ τ', fieldRatesDeriv γ j σ τ'
        * ((∑ k, ringKernel N γ (t - s) (i - k) * spin τ' k)
          - ∑ k, ringKernel N γ (t - s) (i - k) * spin σ k)
      = q * (1 - γ ^ 2 / 2 * (1 + spin σ (j - 1) * spin σ (j + 1))) := by
    intro σ
    set u : (ZMod N → ℤˣ) → ℝ := fun σ => ∑ k, ringKernel N γ (t - s) (i - k) * spin σ k with hu
    change ∑ τ', fieldRatesDeriv γ j σ τ' * (u τ' - u σ) = _
    have h2 : ∑ τ', fieldRatesDeriv γ j σ τ' * (u τ' - u σ)
        = (-(spin σ j / 2) * (1 - (γ / 2 * (spin σ (j - 1) + spin σ (j + 1))) ^ 2))
          * (u (flipSpin j σ) - u σ) := by
      unfold fieldRatesDeriv moveRates
      simp only [sum_mul, ite_mul, zero_mul]
      rw [sum_comm, sum_eq_single j]
      · simp only [ite_true, sum_ite_eq, Finset.mem_univ]
      · intro m _ hm
        simp only [ite_eq_right hm, ite_self, sum_const_zero]
      · exact fun h => absurd (Finset.mem_univ j) h
    have h3 : u (flipSpin j σ) - u σ = -2 * q * spin σ j := by
      simp only [hu, ← sum_sub_distrib, ← mul_sub]
      rw [sum_eq_single j]
      · rw [spin_flipSpin_self, ← hq]; ring
      · intro m _ hm
        rw [spin_flipSpin_of_ne σ hm, sub_self, mul_zero]
      · exact fun h => absurd (Finset.mem_univ j) h
    rw [h2, h3]
    have hj := spin_mul_self σ j
    have ha := spin_mul_self σ (j - 1)
    have hb := spin_mul_self σ (j + 1)
    linear_combination q * (1 - (γ / 2 * (spin σ (j - 1) + spin σ (j + 1))) ^ 2) * hj
      - q * γ ^ 2 / 4 * (ha + hb)
  have hC : pairCorrelation (p s) 2 = meanOf (p s) fun σ => spin σ (j - 1) * spin σ (j + 1) := by
    rw [meanOf_spin_mul_of_invariant hinv]
    congr 1
    ring
  simp only [responseKernel, transitionOp_spin, hkey]
  rw [hC, meanOf]
  have e : ∀ σ : ZMod N → ℤˣ,
      p s σ * (q * (1 - γ ^ 2 / 2 * (1 + spin σ (j - 1) * spin σ (j + 1))))
        = q * (1 - γ ^ 2 / 2) * p s σ
          - q * (γ ^ 2 / 2) * (p s σ * (spin σ (j - 1) * spin σ (j + 1))) := fun σ => by ring
  simp only [e, sum_sub_distrib, ← mul_sum, hsum]
  ring

end PhysicsMath.StatisticalMechanics.OrderingDynamics
