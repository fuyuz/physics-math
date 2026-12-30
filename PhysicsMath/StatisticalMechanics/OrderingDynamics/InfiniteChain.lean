module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import PhysicsMath.Mathematics.WalkAsymptotics
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.ChainResponse
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.DomainScaling

/-!
# Two-time correlation and response of the infinite chain after a quench

After a quench from infinite to zero temperature the correlation `⟨σ_i(t) σ_i(s)⟩` of the ring is
`q_{t+s}(0) + 2 ∫_0^s q_{t+s-2u}(0) D_1(u) du`, with the walk `q` on the ring. For `N → ∞` it
tends to the same expression with the walk on `ℤ`, and it is `∑_k q_{t-s}(k) (1 - D_{|k|}(s))`.
The response to a field at the same site tends to `½ q_{t-s}(0) D_2(s)`.

## Physical assumptions
Those of `ChainResponse.lean` at `γ = 1`, and the uniform initial distribution of
`DomainGrowth.lean`.

## Main definitions
- `chainCorrelation t s`, `chainResponse t s`: the limits for `N → ∞`

## Main results
- `twoTime_spin_quench`: the formula on the ring
- `tendsto_twoTime_spin`, `tendsto_responseKernel_spin`: the limits
- `hasSum_chainCorrelation`: `C(t,s) = ∑_k q_{t-s}(k) (1 - D_{|k|}(s))`

## References
- C. Godrèche, J. M. Luck, *Response of non-equilibrium systems at criticality: exact results for
  the Glauber-Ising chain*, J. Phys. A **33**, 1151 (2000)
- E. Lippiello, M. Zannetti, *Fluctuation dissipation ratio in the one-dimensional kinetic Ising
  model*, Phys. Rev. E **61**, 3369 (2000)
-/

@[expose] public section

open Finset Filter Set Real MeasureTheory intervalIntegral
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.OrderingDynamics

open Mathematics Canonical StochasticThermodynamics ExclusionProcesses

/-- **The two-time correlation** `⟨σ_i(t) σ_i(s)⟩` of the infinite chain after the quench. -/
noncomputable def chainCorrelation (t s : ℝ) : ℝ :=
  walkKernel (t + s) 0 + 2 * ∫ u in (0 : ℝ)..s, walkKernel (t + s - 2 * u) 0 * limitDefect u 1

/-- **The response** `R(t, s)` of a spin of the infinite chain to a field `βh` at the same site,
after the quench. -/
noncomputable def chainResponse (t s : ℝ) : ℝ := walkKernel (t - s) 0 * limitDefect s 2 / 2

@[fun_prop]
theorem continuous_limitDefect (r : ℕ) : Continuous fun t => limitDefect t r := by
  unfold limitDefect
  refine continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
  unfold Function.uncurry
  fun_prop

/-! ### The ring -/

variable {N : ℕ} [NeZero N]

theorem re_stdAddChar_intCast (z : ℤ) :
    (ZMod.stdAddChar (z : ZMod N)).re = cos (2 * π * z / N) := by
  rw [ZMod.stdAddChar_coe]
  have e : 2 * (π : ℂ) * Complex.I * z / N = ((2 * π * z / N : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.exp_ofReal_mul_I_re]

theorem re_stdAddChar (m : ZMod N) : (ZMod.stdAddChar m).re = cos (2 * π * m.val / N) := by
  have h := re_stdAddChar_intCast (N := N) (m.val : ℤ)
  rwa [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at h

theorem ringKernel_neg (γ τ : ℝ) (k : ZMod N) : ringKernel N γ τ (-k) = ringKernel N γ τ k := by
  unfold ringKernel
  refine congrArg (· / (N : ℝ)) (sum_congr rfl fun m _ => ?_)
  rw [mul_neg, AddChar.map_neg_eq_conj, Complex.conj_re]

theorem ringKernel_nonneg {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) (k : ZMod N) :
    0 ≤ ringKernel N γ τ k := by
  refine nonneg_of_cooperative (K := fun _ => cycleMatrix 1 (γ / 2))
    (q := fun u k => ringKernel N γ u k) (τ := τ) (fun _ _ => continuousOn_const)
    (fun _ _ i j hij => cycleMatrix_nonneg (by positivity) hij) (fun u _ i => ?_) (fun i => ?_)
    τ ⟨hτ, le_rfl⟩ k
  · refine (hasDerivAt_ringKernel γ u i).hasDerivWithinAt.congr_deriv ?_
    rw [sum_cycleMatrix_mul]
    ring
  · rw [ringKernel_time_zero]
    split_ifs <;> norm_num

/-- The Fourier transform of the walk on the ring. -/
theorem sum_ringKernel_mul_re (γ τ : ℝ) (l : ZMod N) :
    ∑ k, ringKernel N γ τ k * (ZMod.stdAddChar (l * k)).re
      = exp (-τ * (1 - γ * (ZMod.stdAddChar l).re)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have horth : ∀ a : ZMod N, ∑ k, (ZMod.stdAddChar (a * k)).re = if a = 0 then (N : ℝ) else 0 := by
    intro a
    have h := AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar N)
    rw [ZMod.card] at h
    simp only [← Complex.re_sum, mul_comm a, h]
    split_ifs <;> simp
  have hprod : ∀ m k : ZMod N, (ZMod.stdAddChar (m * k)).re * (ZMod.stdAddChar (l * k)).re
      = ((ZMod.stdAddChar ((m - l) * k)).re + (ZMod.stdAddChar ((m + l) * k)).re) / 2 := by
    intro m k
    rw [sub_mul, add_mul, re_stdAddChar_neighbours]
    ring
  set e : ZMod N → ℝ := fun m => exp (-τ * (1 - γ * (ZMod.stdAddChar m).re)) with he
  have h1 : ∑ k, ringKernel N γ τ k * (ZMod.stdAddChar (l * k)).re
      = (∑ m, e m * ∑ k, (ZMod.stdAddChar (m * k)).re * (ZMod.stdAddChar (l * k)).re) / N := by
    simp only [ringKernel, div_mul_eq_mul_div, ← sum_div, sum_mul, mul_sum]
    rw [sum_comm]
    refine congrArg (· / (N : ℝ)) (sum_congr rfl fun m _ => sum_congr rfl fun k _ => ?_)
    simp only [he]
    ring
  have hneg : e (-l) = e l := by
    simp only [he, AddChar.map_neg_eq_conj, Complex.conj_re]
  simp only [h1, hprod, ← sum_div, sum_add_distrib, horth, sub_eq_zero, add_eq_zero_iff_eq_neg,
    mul_div_assoc', mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', Finset.mem_univ,
    ite_true, hneg]
  simp only [he]
  field_simp
  ring

theorem sum_ringKernel (τ : ℝ) : ∑ k, ringKernel N 1 τ k = 1 := by
  have h := sum_ringKernel_mul_re (N := N) 1 τ 0
  simpa using h

/-- The walk on the ring spreads diffusively, uniformly in the size of the ring. -/
theorem sum_ringKernel_mul_sq_le {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ k : ZMod N, ringKernel N 1 τ k * (k.valMinAbs : ℝ) ^ 2 ≤ π ^ 2 * τ / 4 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_neZero N)
  have hcos : ∀ k : ZMod N, (ZMod.stdAddChar (1 * k)).re = cos (2 * π * k.valMinAbs / N) := by
    intro k
    rw [one_mul, ← re_stdAddChar_intCast, ZMod.coe_valMinAbs]
  have hlow : ∀ k : ZMod N, 8 * (k.valMinAbs : ℝ) ^ 2 / N ^ 2
      ≤ 1 - cos (2 * π * k.valMinAbs / N) := by
    intro k
    have hb : |(k.valMinAbs : ℝ)| * 2 ≤ N := by
      have h := k.natAbs_valMinAbs_le
      have h2 : k.valMinAbs.natAbs * 2 ≤ N := by omega
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast h2
    have hx : |2 * π * k.valMinAbs / N| ≤ π := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_of_pos hN,
        div_le_iff₀ hN]
      nlinarith [pi_pos]
    have h := cos_le_one_sub_mul_cos_sq hx
    have e : 2 / π ^ 2 * (2 * π * k.valMinAbs / N) ^ 2 = 8 * (k.valMinAbs : ℝ) ^ 2 / N ^ 2 := by
      have := pi_pos.ne'
      field_simp
      ring
    rw [e] at h
    linarith
  have h1 : ∑ k : ZMod N, ringKernel N 1 τ k * (8 * (k.valMinAbs : ℝ) ^ 2 / N ^ 2)
      ≤ 1 - exp (-τ * (1 - cos (2 * π / N))) := by
    refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hlow k)
      (ringKernel_nonneg zero_le_one hτ k)).trans_eq ?_
    simp only [← hcos, mul_sub, mul_one, sum_sub_distrib]
    rw [sum_ringKernel, sum_ringKernel_mul_re, one_mul]
    have h := re_stdAddChar_intCast (N := N) 1
    rw [Int.cast_one, Int.cast_one, mul_one] at h
    rw [h]
    ring_nf
  have h2 : 1 - exp (-τ * (1 - cos (2 * π / N))) ≤ τ * ((2 * π / N) ^ 2 / 2) := by
    have h3 := add_one_le_exp (-τ * (1 - cos (2 * π / N)))
    have h4 := one_sub_sq_div_two_le_cos (x := 2 * π / N)
    have h5 := mul_le_mul_of_nonneg_left (show 1 - cos (2 * π / N) ≤ (2 * π / N) ^ 2 / 2 by
      linarith) hτ
    linarith
  have e : ∑ k : ZMod N, ringKernel N 1 τ k * (8 * (k.valMinAbs : ℝ) ^ 2 / N ^ 2)
      = 8 / N ^ 2 * ∑ k : ZMod N, ringKernel N 1 τ k * (k.valMinAbs : ℝ) ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have e2 : τ * ((2 * π / N) ^ 2 / 2) = 8 / N ^ 2 * (π ^ 2 * τ / 4) := by
    field_simp
    ring
  have h := h1.trans h2
  rw [e, e2] at h
  exact le_of_mul_le_mul_left h (by positivity)

omit [NeZero N] in
theorem ringSolution_sub {n : ℕ} (hn : n ≤ N) (hN : N ≠ 0) (t : ℝ) :
    ringSolution N t (N - n) = ringSolution N t n := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  unfold ringSolution
  refine congrArg (· / (N : ℝ)) (sum_congr rfl fun m _ => ?_)
  have e : ((N - n : ℕ) : ℝ) * oddAngle N m = (2 * m + 1 : ℕ) * π - n * oddAngle N m := by
    rw [Nat.cast_sub hn, sub_mul]
    congr 1
    rw [oddAngle]
    push_cast
    field_simp
  rw [e, sin_nat_mul_pi_sub, Odd.neg_one_pow (odd_two_mul_add_one m), neg_one_mul, neg_neg]

theorem ringSolution_val_neg (t : ℝ) (k : ZMod N) :
    ringSolution N t (-k).val = ringSolution N t k.val := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [neg_zero]
  have : NeZero k := ⟨hk⟩
  rw [ZMod.val_neg_of_ne_zero, ringSolution_sub (ZMod.val_lt k).le (NeZero.ne N)]

/-- The equation of `D` at every site of the ring, as a function of all real times. -/
private theorem hasDerivAt_defect (u : ℝ) (k : ZMod N) :
    HasDerivAt (fun u => ringSolution N u k.val)
      ((-2 * ringSolution N u k.val + (ringSolution N u (k - 1).val
          + ringSolution N u (k + 1).val))
        - if k = 0 then 2 * ringSolution N u (1 : ZMod N).val else 0) u := by
  have hg : ringSolution N u N = ringSolution N u 0 := by
    rw [ringSolution_self, ringSolution_zero]
  split_ifs with hk
  · subst hk
    simp only [ZMod.val_zero, ringSolution_zero, zero_sub, zero_add, mul_zero,
      ringSolution_val_neg]
    refine (hasDerivAt_const u (0 : ℝ)).congr_deriv ?_
    ring
  rw [sub_zero]
  have h0 : k.val ≠ 0 := fun h => hk ((ZMod.val_eq_zero k).1 h)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [val_sub_one hk, apply_val_add_one (g := fun m => ringSolution N u m) hg, hn]
  exact hasDerivAt_ringSolution u n

/-- **The two-time correlation on the ring** after the quench:
`⟨σ_0(t) σ_0(s)⟩ = q_{t+s}(0) + 2 ∫_0^s q_{t+s-2u}(0) D_1(u) du`. -/
theorem twoTime_spin_quench {p : ℝ → (ZMod N → ℤˣ) → ℝ}
    (hp : SolvesMasterEquation (fun _ => chainRates 1) p (Ici 0)) (h0 : p 0 = uniformSpins N)
    {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    twoTime (chainRates 1) p (fun σ => spin σ 0) (fun σ => spin σ 0) t s
        = ∑ k, ringKernel N 1 (t - s) k * (1 - ringSolution N s k.val)
      ∧ ∑ k, ringKernel N 1 (t - s) k * (1 - ringSolution N s k.val)
        = ringKernel N 1 (t + s) 0 + 2 * ∫ u in (0 : ℝ)..s,
          ringKernel N 1 (t + s - 2 * u) 0 * ringSolution N u (1 : ZMod N).val := by
  have hinv : IsTranslationInvariant (p 0) := h0 ▸ isTranslationInvariant_uniformSpins
  constructor
  · rw [twoTime_spin hp hinv hs]
    refine sum_congr rfl fun k _ => ?_
    rw [zero_sub, sub_zero, ringKernel_neg, ← one_sub_pairCorrelation_eq hp h0 hs,
      sub_sub_cancel]
  set D : ℝ → ZMod N → ℝ := fun u k => ringSolution N u k.val with hD
  set q : ℝ → ZMod N → ℝ := fun u k => ringKernel N 1 (t + s - 2 * u) k with hq
  set a : ℝ → ℝ := fun u => ∑ k, q u k * (1 - D u k) with ha
  have hda : ∀ u, HasDerivAt a (2 * (q u 0 * D u 1)) u := by
    intro u
    have hdq : ∀ k, HasDerivAt (fun u => q u k)
        (2 * q u k - (q u (k - 1) + q u (k + 1))) u := fun k => by
      have h := (hasDerivAt_ringKernel 1 (t + s - 2 * u) k).comp u
        (((hasDerivAt_id u).const_mul 2).const_sub (t + s))
      refine h.congr_deriv ?_
      simp only [hq]
      ring
    have hdC : ∀ k, HasDerivAt (fun u => 1 - D u k)
        (-(-2 * D u k + (D u (k - 1) + D u (k + 1)) - if k = 0 then 2 * D u 1 else 0)) u :=
      fun k => (hasDerivAt_defect u k).const_sub 1
    refine (HasDerivAt.fun_sum fun k _ => (hdq k).mul (hdC k)).congr_deriv ?_
    have h1 : ∑ k, q u (k - 1) * (1 - D u k) = ∑ k, q u k * (1 - D u (k + 1)) := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))]
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
    have h2 : ∑ k, q u (k + 1) * (1 - D u k) = ∑ k, q u k * (1 - D u (k - 1)) := by
      rw [← Equiv.sum_comp (Equiv.subRight (1 : ZMod N))]
      simp only [Equiv.subRight_apply, sub_add_cancel]
    have e : ∀ k, (2 * q u k - (q u (k - 1) + q u (k + 1))) * (1 - D u k)
          + q u k * -(-2 * D u k + (D u (k - 1) + D u (k + 1))
            - if k = 0 then 2 * D u 1 else 0)
        = 2 * (q u k * (1 - D u k)) - q u (k - 1) * (1 - D u k) - q u (k + 1) * (1 - D u k)
          - 2 * (q u k * (1 - D u k)) + q u k * (1 - D u (k - 1)) + q u k * (1 - D u (k + 1))
          + (if k = 0 then 2 * (q u k * D u 1) else 0) := fun k => by
      split_ifs <;> ring
    simp only [e, sum_add_distrib, sum_sub_distrib, sum_ite_eq', Finset.mem_univ, ite_true, h1, h2]
    ring
  have hDc : Continuous fun u => ringSolution N u (1 : ZMod N).val :=
    continuous_iff_continuousAt.2 fun u => (hasDerivAt_defect u 1).continuousAt
  have hqc : Continuous fun u => q u 0 :=
    (continuous_iff_continuousAt.2 fun τ =>
      (hasDerivAt_ringKernel (N := N) 1 τ 0).continuousAt).comp (by fun_prop)
  have hint := integral_eq_sub_of_hasDerivAt (a := 0) (b := s) (f := a)
    (f' := fun u => 2 * (q u 0 * D u 1)) (fun u _ => hda u)
    ((continuous_const.mul (hqc.mul hDc)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hint
  have has : a s = ∑ k, ringKernel N 1 (t - s) k * (1 - ringSolution N s k.val) := by
    have e : t + s - 2 * s = t - s := by ring
    simp only [ha, hq, hD, e]
  have ha0 : a 0 = ringKernel N 1 (t + s) 0 := by
    simp only [ha, hq, hD, mul_zero, sub_zero]
    rw [sum_eq_single (0 : ZMod N)]
    · rw [ZMod.val_zero, ringSolution_zero, sub_zero, mul_one]
    · intro k _ hk
      rw [ringSolution_time_zero (fun h => hk ((ZMod.val_eq_zero k).1 h)) (ZMod.val_lt k),
        sub_self, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [← has, ← ha0, hint]
  ring

/-! ### The limit of the infinite chain -/

/-- The walk on the ring tends to the walk on `ℤ`. -/
theorem tendsto_ringKernel (τ : ℝ) (k : ℤ) :
    Tendsto (fun n : ℕ => ringKernel (n + 1) 1 τ k) atTop (𝓝 (walkKernel τ k)) := by
  have h := (tendsto_sum_angles (f := fun θ => cos (k * θ) * exp (-τ * (1 - cos θ)))
    (by fun_prop) fun θ => by
      rw [mul_sub, cos_int_mul_two_pi_sub, cos_two_pi_sub]).comp (tendsto_add_atTop_nat 1)
  have e : π⁻¹ * ∫ θ in (0 : ℝ)..π, cos (k * θ) * exp (-τ * (1 - cos θ)) = walkKernel τ k := rfl
  rw [e] at h
  refine h.congr fun n => ?_
  rw [Function.comp_apply, ringKernel, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine sum_congr rfl fun (m : ZMod (n + 1)) _ => ?_
  have hm : m * (k : ZMod (n + 1)) = ((m.val * k : ℤ) : ZMod (n + 1)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hm, re_stdAddChar_intCast, one_mul, re_stdAddChar]
  have e1 : (k : ℝ) * (2 * π * ((m.val : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
      = 2 * π * (((m.val : ℤ) * k : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  change cos (k * (2 * π * ((m.val : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
    * exp (-τ * (1 - cos (2 * π * ((m.val : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))) = _
  rw [e1]

private theorem ringKernel_le_one {τ : ℝ} (hτ : 0 ≤ τ) : |ringKernel N 1 τ 0| ≤ 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_neZero N)
  rw [abs_of_nonneg (ringKernel_nonneg zero_le_one hτ 0), ringKernel, div_le_one hN]
  refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun m _ => ?_).trans_eq
    (by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one])
  rw [mul_zero, AddChar.map_zero_eq_one, Complex.one_re, one_mul, one_mul, re_stdAddChar]
  exact exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hτ)
    (sub_nonneg.2 (cos_le_one _)))

omit [NeZero N] in
private theorem abs_ringSolution_one_le {u : ℝ} (hu : 0 ≤ u) {n : ℕ} :
    |ringSolution N u n| ≤ 2 * n := by
  rcases Nat.eq_zero_or_pos N with h | h
  · simp [ringSolution, h]
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 h
  rw [ringSolution_eq_sum_wallKernel, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 2 * (n : ℝ))
    fun m _ => ?_).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]))
  have hw : |wallKernel n (oddAngle N m)| ≤ 2 * n := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => (abs_add_le _ _).trans
      (add_le_add (abs_cos_le_one _) (abs_cos_le_one _))).trans_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    ring
  rw [abs_mul, abs_of_pos (exp_pos _)]
  refine (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.2 ?_)).trans hw
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.2 (cos_le_one _))

/-- The formula of the ring tends to `chainCorrelation`. -/
private theorem tendsto_ringCorrelation {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Tendsto (fun n : ℕ => ringKernel (n + 1) 1 (t + s) 0 + 2 * ∫ u in (0 : ℝ)..s,
        ringKernel (n + 1) 1 (t + s - 2 * u) 0 * ringSolution (n + 1) u (1 : ZMod (n + 1)).val)
      atTop (𝓝 (chainCorrelation t s)) := by
  have hq : ∀ τ, Tendsto (fun n : ℕ => ringKernel (n + 1) 1 τ 0) atTop (𝓝 (walkKernel τ 0)) :=
    fun τ => (tendsto_ringKernel τ 0).congr fun n => by rw [Int.cast_zero]
  refine (hq _).add (Tendsto.const_mul 2 ?_)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2)
    (Eventually.of_forall fun n => ?_) ?_ intervalIntegrable_const ?_
  · have h1 : Continuous fun u => ringKernel (n + 1) 1 (t + s - 2 * u) 0 :=
      (continuous_iff_continuousAt.2 fun τ =>
        (hasDerivAt_ringKernel (N := n + 1) 1 τ 0).continuousAt).comp (by fun_prop)
    have h2 : Continuous fun u => ringSolution (n + 1) u (1 : ZMod (n + 1)).val :=
      continuous_iff_continuousAt.2 fun u => (hasDerivAt_defect u 1).continuousAt
    exact (h1.mul h2).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine Eventually.of_forall fun u hu => ?_
    rw [uIoc_of_le hs] at hu
    have : Fact (1 < n + 1) := ⟨by omega⟩
    have hτ : 0 ≤ t + s - 2 * u := by linarith [hu.2]
    rw [norm_mul, ZMod.val_one]
    refine (mul_le_mul (ringKernel_le_one (N := n + 1) hτ)
      (abs_ringSolution_one_le (N := n + 1) hu.1.le (n := 1)) (abs_nonneg _)
      zero_le_one).trans_eq ?_
    rw [Nat.cast_one, mul_one, one_mul]
  · refine Eventually.of_forall fun u _ => (hq _).mul ?_
    refine ((tendsto_ringSolution u 1).comp (tendsto_add_atTop_nat 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : Fact (1 < n + 1) := ⟨by omega⟩
    rw [Function.comp_apply, ZMod.val_one]

variable {p : (n : ℕ) → ℝ → (ZMod (n + 1) → ℤˣ) → ℝ}

/-- **The two-time correlation of the infinite chain** is the limit of that of the rings. -/
theorem tendsto_twoTime_spin
    (hp : ∀ n, SolvesMasterEquation (fun _ => chainRates 1) (p n) (Ici 0))
    (h0 : ∀ n, p n 0 = uniformSpins (n + 1)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Tendsto (fun n => twoTime (chainRates 1) (p n) (fun σ => spin σ 0) (fun σ => spin σ 0) t s)
      atTop (𝓝 (chainCorrelation t s)) := by
  refine (tendsto_ringCorrelation hs hst).congr fun n => ?_
  have h := twoTime_spin_quench (hp n) (h0 n) hs t
  rw [h.1, h.2]

/-- **The response of the infinite chain** is the limit of that of the rings. -/
theorem tendsto_responseKernel_spin
    (hp : ∀ n, SolvesMasterEquation (fun _ => chainRates 1) (p n) (Ici 0))
    (h0 : ∀ n, p n 0 = uniformSpins (n + 1)) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    Tendsto (fun n => responseKernel (chainRates 1) (fieldRatesDeriv 1 0) (p n)
        (fun σ => spin σ 0) t s) atTop (𝓝 (chainResponse t s)) := by
  have hq : Tendsto (fun n : ℕ => ringKernel (n + 1) 1 (t - s) 0) atTop
      (𝓝 (walkKernel (t - s) 0)) :=
    (tendsto_ringKernel (t - s) 0).congr fun n => by rw [Int.cast_zero]
  have hD := (tendsto_ringSolution s 2).comp (tendsto_add_atTop_nat 1)
  have h := (hq.mul hD).div_const 2
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hinv : IsTranslationInvariant (p n 0) := h0 n ▸ isTranslationInvariant_uniformSpins
  have hsum := (isDistribution_of_solves_Ici (isRateMatrix_chainRates zero_le_one le_rfl) (hp n)
    (h0 n ▸ isDistribution_uniformSpins) hs).sum_eq_one
  have h2 : (2 : ZMod (n + 1)).val = 2 := by
    have e : (2 : ZMod (n + 1)) = ((2 : ℕ) : ZMod (n + 1)) := by rw [Nat.cast_ofNat]
    rw [e, ZMod.val_cast_of_lt (by omega)]
  have hD2 := one_sub_pairCorrelation_eq (hp n) (h0 n) hs (2 : ZMod (n + 1))
  rw [h2] at hD2
  rw [responseKernel_spin (hp n) hinv hs hsum, sub_zero, Function.comp_apply, ← hD2]
  ring

/-- **The series of the correlation**:
`C(t,s) = ∑_{k ∈ ℤ} q_{t-s}(k) (1 - D_{|k|}(s))`. -/
theorem hasSum_chainCorrelation {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    HasSum (fun k : ℤ => walkKernel (t - s) k * (1 - limitDefect s k.natAbs))
      (chainCorrelation t s) := by
  set τ := t - s with hτ
  have hτ0 : 0 ≤ τ := sub_nonneg.2 hst
  set f : ℤ → ℝ := fun k => walkKernel τ k * (1 - limitDefect s k.natAbs) with hf
  -- solutions on all rings
  have hex : ∀ n : ℕ, ∃ p : ℝ → (ZMod (n + 1) → ℤˣ) → ℝ, p 0 = uniformSpins (n + 1)
      ∧ SolvesMasterEquation (fun _ => chainRates 1) p (Ici 0) := fun n => by
    obtain ⟨p, h0, hp⟩ := exists_solution (r := fun _ => chainRates (N := n + 1) 1)
      (fun _ _ => continuous_const) (uniformSpins (n + 1))
    exact ⟨p, h0, fun u _ σ => (hp u (mem_univ _) σ).mono (subset_univ _)⟩
  choose p h0 hp using hex
  -- the correlations on the rings are at most `1`
  have hC : ∀ (n : ℕ) (k : ZMod (n + 1)), |1 - ringSolution (n + 1) s k.val| ≤ 1 := by
    intro n k
    have hd := isDistribution_of_solves_Ici (isRateMatrix_chainRates zero_le_one le_rfl) (hp n)
      (h0 n ▸ isDistribution_uniformSpins) hs
    rw [← one_sub_pairCorrelation_eq (hp n) (h0 n) hs, sub_sub_cancel]
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    rw [← hd.sum_eq_one]
    exact sum_congr rfl fun σ _ => by
      rw [abs_mul, abs_mul, abs_spin, abs_spin, mul_one, mul_one, abs_of_nonneg (hd.nonneg σ)]
  -- the window `|k| ≤ K` of the ring
  set W : ℕ → ℕ → ℝ := fun K n => ∑ j ∈ Finset.Icc (-(K : ℤ)) K,
    ringKernel (n + 1) 1 τ (j : ZMod (n + 1))
      * (1 - ringSolution (n + 1) s (j : ZMod (n + 1)).val) with hW
  set A : ℕ → ℝ := fun n => ∑ k : ZMod (n + 1),
    ringKernel (n + 1) 1 τ k * (1 - ringSolution (n + 1) s k.val) with hA
  have hAlim : Tendsto A atTop (𝓝 (chainCorrelation t s)) :=
    (tendsto_ringCorrelation hs hst).congr fun n =>
      (twoTime_spin_quench (hp n) (h0 n) hs t).2.symm
  have hq : ∀ j : ℤ, Tendsto (fun n : ℕ => ringKernel (n + 1) 1 τ (j : ZMod (n + 1))) atTop
      (𝓝 (walkKernel τ j)) := fun j => tendsto_ringKernel τ j
  have hD : ∀ j : ℤ, Tendsto (fun n : ℕ => ringSolution (n + 1) s (j : ZMod (n + 1)).val) atTop
      (𝓝 (limitDefect s j.natAbs)) := by
    intro j
    refine ((tendsto_ringSolution s j.natAbs).comp (tendsto_add_atTop_nat 1)).congr' ?_
    filter_upwards [eventually_ge_atTop j.natAbs] with n hn
    have hm : ringSolution (n + 1) s ((j.natAbs : ZMod (n + 1))).val
        = ringSolution (n + 1) s j.natAbs := by
      rw [ZMod.val_cast_of_lt (by omega)]
    rw [Function.comp_apply, ← hm]
    rcases Int.natAbs_eq j with h | h
    · conv_rhs => rw [h, Int.cast_natCast]
    · conv_rhs => rw [h, Int.cast_neg, Int.cast_natCast, ringSolution_val_neg]
  have hWlim : ∀ K, Tendsto (W K) atTop (𝓝 (∑ j ∈ Finset.Icc (-(K : ℤ)) K, f j)) := fun K =>
    tendsto_finsetSum _ fun j _ => (hq j).mul ((hD j).const_sub 1)
  have htail : ∀ K : ℕ, ∀ᶠ n in atTop, |A n - W K n| ≤ π ^ 2 * τ / 4 / (K + 1) := by
    intro K
    filter_upwards [eventually_ge_atTop (2 * K + 1)] with n hn
    set S := (Finset.Icc (-(K : ℤ)) K).image (fun j : ℤ => (j : ZMod (n + 1))) with hS
    have hinj : Set.InjOn (fun j : ℤ => (j : ZMod (n + 1))) (Finset.Icc (-(K : ℤ)) K) := by
      intro a ha b hb hab
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      have h := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (n + 1)).1 hab
      have h0 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
      omega
    have hWS : W K n = ∑ k ∈ S, ringKernel (n + 1) 1 τ k * (1 - ringSolution (n + 1) s k.val) :=
      (sum_image (f := fun k => ringKernel (n + 1) 1 τ k * (1 - ringSolution (n + 1) s k.val))
        hinj).symm
    have hfar : ∀ k ∈ Finset.univ \ S, ((K : ℝ) + 1) ≤ (k.valMinAbs : ℝ) ^ 2 := by
      intro k hk
      have h : (K : ℤ) + 1 ≤ |k.valMinAbs| := by
        by_contra hc
        have hc' := abs_le.1 (show |k.valMinAbs| ≤ K by omega)
        exact (Finset.mem_sdiff.1 hk).2 (Finset.mem_image.2
          ⟨k.valMinAbs, Finset.mem_Icc.2 hc', ZMod.coe_valMinAbs k⟩)
      have h2 : (K : ℤ) + 1 ≤ k.valMinAbs ^ 2 := by
        rw [← sq_abs]
        exact h.trans (le_self_pow₀ (by omega) two_ne_zero)
      exact_mod_cast h2
    have hsplit : A n - W K n
        = ∑ k ∈ Finset.univ \ S, ringKernel (n + 1) 1 τ k * (1 - ringSolution (n + 1) s k.val) := by
      rw [hWS, hA, sum_sdiff_eq_sub (Finset.subset_univ S)]
    rw [hsplit, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (sum_ringKernel_mul_sq_le (N := n + 1) hτ0)
    refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    rw [sum_mul]
    refine (sum_le_sum fun k hk => ?_).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      fun k _ _ => mul_nonneg (ringKernel_nonneg zero_le_one hτ0 k) (sq_nonneg _))
    rw [abs_mul, abs_of_nonneg (ringKernel_nonneg zero_le_one hτ0 k)]
    exact mul_le_mul (mul_le_of_le_one_right (ringKernel_nonneg zero_le_one hτ0 k) (hC n k))
      (hfar k hk) (by positivity) (ringKernel_nonneg zero_le_one hτ0 k)
  -- the walk on `ℤ` and the bound of the correlation
  have hq0 : ∀ j : ℤ, 0 ≤ walkKernel τ j := fun j =>
    ge_of_tendsto' (hq j) fun n => ringKernel_nonneg zero_le_one hτ0 _
  have hD1 : ∀ j : ℤ, |1 - limitDefect s j.natAbs| ≤ 1 := fun j =>
    le_of_tendsto' ((hD j).const_sub 1).abs fun n => hC n _
  have hqsum : Summable fun j : ℤ => walkKernel τ j := by
    refine summable_of_sum_le (c := 1) (fun j => hq0 j) fun u => ?_
    refine le_of_tendsto (tendsto_finsetSum u fun j _ => hq j) ?_
    filter_upwards [eventually_ge_atTop (2 * u.sup Int.natAbs)] with n hn
    have hinj : Set.InjOn (fun j : ℤ => (j : ZMod (n + 1))) u := by
      intro a ha b hb hab
      have ha' := Finset.le_sup (f := Int.natAbs) ha
      have hb' := Finset.le_sup (f := Int.natAbs) hb
      have h := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (n + 1)).1 hab
      have h0 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
      omega
    rw [← sum_image (f := fun k => ringKernel (n + 1) 1 τ k) hinj]
    refine (sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => ?_).trans_eq
      (sum_ringKernel (N := n + 1) τ)
    exact ringKernel_nonneg zero_le_one hτ0 k
  have hfsum : Summable f := by
    refine Summable.of_norm_bounded hqsum fun j => ?_
    rw [hf, norm_mul, Real.norm_of_nonneg (hq0 j)]
    exact mul_le_of_le_one_right (hq0 j) (hD1 j)
  have hIcc : Tendsto (fun K : ℕ => Finset.Icc (-(K : ℤ)) K) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun a b h => Finset.Icc_subset_Icc (by omega)
      (by omega)) fun j => ⟨j.natAbs, Finset.mem_Icc.2 (by omega)⟩
  have hlim1 := hfsum.hasSum.comp hIcc
  have hlim2 : Tendsto (fun K : ℕ => ∑ j ∈ Finset.Icc (-(K : ℤ)) K, f j) atTop
      (𝓝 (chainCorrelation t s)) := by
    have hbound : ∀ K : ℕ, |chainCorrelation t s - ∑ j ∈ Finset.Icc (-(K : ℤ)) K, f j|
        ≤ π ^ 2 * τ / 4 / (K + 1) := fun K =>
      le_of_tendsto (hAlim.sub (hWlim K)).abs (htail K)
    have h0' : Tendsto (fun K : ℕ => π ^ 2 * τ / 4 / ((K : ℝ) + 1)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (π ^ 2 * τ / 4)
      rw [mul_zero] at h
      exact h.congr fun K => mul_one_div _ _
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun K => ?_) h0')
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hbound K
  have h := tendsto_nhds_unique hlim1 hlim2
  rw [← h]
  exact hfsum.hasSum

end PhysicsMath.StatisticalMechanics.OrderingDynamics
