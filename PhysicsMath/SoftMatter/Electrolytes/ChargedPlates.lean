module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.ConstantOnClosedInterval
public import PhysicsMath.Mathematics.MonotoneBoundaryValue

/-!
# Two charged plates in a salt solution repel

Two parallel plates at `x = ±h` with the same potential `φ₀ ≠ 0` in a solution of two kinds of
ions, `ε φ'' = 2nq sinh(qφ/T)` between them. The force per area on a plate is the excess osmotic
pressure `2nT(cosh(qφ/T) - 1)` minus the stress `ε φ'²/2` of the field. It is the same at all
positions between the plates, and in the middle, where the field vanishes, it is
`2nT(cosh(qφ_m/T) - 1) > 0`: **the plates repel**.

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **Poisson and Boltzmann** (a mean field **approximation**), point ions, a solvent that acts
  only through its permittivity `ε`. Heaviside–Lorentz units, `k_B = 1`.
- The plates are plane, large and held at a fixed potential.
- **The force per area** is the difference of `2nT(cosh(qφ/T) - 1) - ε φ'²/2` to the same
  solution outside, where it vanishes (osmotic pressure and Maxwell stress; an input).

## Main definitions
- `IsPlatePair`, `platePressure`

## Main results
- `IsPlatePair.platePressure_eq`: the pressure is the same everywhere between the plates
- `IsPlatePair.deriv_middle`: the field vanishes in the middle
- `IsPlatePair.potential_middle_ne_zero`, `IsPlatePair.platePressure_pos`: **repulsion**

## Not covered
The existence of the solution.

## References
- E. J. W. Verwey, *Theory of the Stability of Lyophobic Colloids*, J. Phys. Colloid Chem. **51**,
  631 (1947)
-/

@[expose] public section

open Real Set PhysicsMath.Mathematics

namespace PhysicsMath.SoftMatter.Electrolytes

variable {n q T ε h φ0 x : ℝ} {φ φ' : ℝ → ℝ}

/-- **Two plates** at `±h` with the potential `φ₀`, and the Poisson–Boltzmann equation between
them. -/
structure IsPlatePair (n q T ε h φ0 : ℝ) (φ φ' : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn φ (Icc (-h) h)
  continuousOn_deriv : ContinuousOn φ' (Icc (-h) h)
  hasDerivAt : ∀ x ∈ Ioo (-h) h, HasDerivAt φ (φ' x) x
  equation : ∀ x ∈ Ioo (-h) h, HasDerivAt φ' (2 * n * q * sinh (q * φ x / T) / ε) x
  left : φ (-h) = φ0
  right : φ h = φ0

/-- The force per area: the excess osmotic pressure of the ions minus the stress of the field. -/
noncomputable def platePressure (n q T ε : ℝ) (φ φ' : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * n * T * (cosh (q * φ x / T) - 1) - ε * φ' x ^ 2 / 2

private theorem IsPlatePair.hasDerivAt_platePressure (H : IsPlatePair n q T ε h φ0 φ φ')
    (hT : T ≠ 0) (hε : ε ≠ 0) (hx : x ∈ Ioo (-h) h) :
    HasDerivAt (platePressure n q T ε φ φ') 0 x := by
  refine ((((((H.hasDerivAt x hx).const_mul q).div_const T).cosh.sub_const 1).const_mul
    (2 * n * T)).fun_sub ((((H.equation x hx).fun_pow 2).const_mul ε).div_const
      2)).congr_deriv ?_
  push_cast
  field_simp
  ring

/-- The force per area is the same at all positions between the plates. -/
private theorem IsPlatePair.platePressure_const (H : IsPlatePair n q T ε h φ0 φ φ') (hT : T ≠ 0)
    (hε : ε ≠ 0) (hx : x ∈ Icc (-h) h) :
    platePressure n q T ε φ φ' x = platePressure n q T ε φ φ' (-h) := by
  refine eq_left_of_hasDerivAt_zero ?_ (fun y hy => H.hasDerivAt_platePressure hT hε hy) hx
  have h1 := H.continuousOn
  have h2 := H.continuousOn_deriv
  unfold platePressure
  fun_prop

/-- The equation for `u = qφ/T`: `u'' = κ² sinh u`. -/
private theorem IsPlatePair.reduced (H : IsPlatePair n q T ε h φ0 φ φ') (hT : T ≠ 0)
    (hε : ε ≠ 0) (hx : x ∈ Ioo (-h) h) :
    HasDerivAt (fun x => q / T * φ x) (q / T * φ' x) x
      ∧ HasDerivAt (fun x => q / T * φ' x)
        (2 * n * q ^ 2 / (ε * T) * sinh (q / T * φ x)) x := by
  refine ⟨(H.hasDerivAt x hx).const_mul _, ((H.equation x hx).const_mul (q / T)).congr_deriv ?_⟩
  rw [div_mul_eq_mul_div q T (φ x)]
  field_simp

/-- **The potential is symmetric, so the field vanishes in the middle.** -/
theorem IsPlatePair.deriv_middle (H : IsPlatePair n q T ε h φ0 φ φ') (hn : 0 < n) (hq : q ≠ 0)
    (hT : 0 < T) (hε : 0 < ε) (hh : 0 < h) : φ' 0 = 0 := by
  set k : ℝ := 2 * n * q ^ 2 / (ε * T) with hk
  have hk0 : 0 < k :=
    div_pos (mul_pos (mul_pos two_pos hn) (sq_pos_of_ne_zero hq)) (mul_pos hε hT)
  have hmono : StrictMono fun u => k * sinh u := fun a b hab =>
    mul_lt_mul_of_pos_left (sinh_strictMono hab) hk0
  have hneg : ∀ y ∈ Icc (-h) h, -y ∈ Icc (-h) h := fun y hy =>
    ⟨neg_le_neg hy.2, neg_le.1 hy.1⟩
  have hneg' : ∀ y ∈ Ioo (-h) h, -y ∈ Ioo (-h) h := fun y hy =>
    ⟨neg_lt_neg hy.2, neg_lt.1 hy.1⟩
  have hc : ContinuousOn (fun x => q / T * φ x) (Icc (-h) h) :=
    continuousOn_const.mul H.continuousOn
  -- the reflected potential solves the same problem
  have hrefl := eqOn_Icc_of_deriv_deriv_eq (u := fun x => q / T * φ x)
    (u' := fun x => q / T * φ' x) (v := fun x => q / T * φ (-x))
    (v' := fun x => -(q / T * φ' (-x))) (a := -h) (b := h) hmono hc
    (hc.comp continuous_neg.continuousOn hneg)
    (fun y hy => (H.reduced hT.ne' hε.ne' hy).1) (fun y hy => (H.reduced hT.ne' hε.ne' hy).2)
    (fun y hy => by
      refine ((H.reduced hT.ne' hε.ne' (hneg' y hy)).1.comp y
        (hasDerivAt_neg' y)).congr_deriv ?_
      ring)
    (fun y hy => by
      refine (((H.reduced hT.ne' hε.ne' (hneg' y hy)).2.comp y
        (hasDerivAt_neg' y)).fun_neg).congr_deriv ?_
      rw [hk]
      ring)
    (by simp only [neg_neg, H.left, H.right]) (by simp only [H.left, H.right])
  have h0 : (0 : ℝ) ∈ Ioo (-h) h := ⟨neg_neg_of_pos hh, hh⟩
  have h1 := (H.reduced hT.ne' hε.ne' h0).1
  have h2 : HasDerivAt (fun x => q / T * φ x) (-(q / T * φ' 0)) 0 := by
    have h3 : HasDerivAt (fun x => q / T * φ (-x)) (-(q / T * φ' 0)) 0 := by
      have h4 := (H.reduced hT.ne' hε.ne' (hneg' 0 h0)).1
      refine (h4.comp 0 (hasDerivAt_neg' 0)).congr_deriv ?_
      rw [neg_zero]
      ring
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds h0] with y hy
    exact hrefl (Ioo_subset_Icc_self hy)
  have h3 := h1.unique h2
  have h4 : q / T * φ' 0 = 0 := by linarith
  exact (mul_eq_zero.1 h4).resolve_left (div_ne_zero hq hT.ne')

/-- **The force per area is `2nT(cosh(qφ_m/T) - 1)`** with the potential `φ_m` in the middle, at
every position between the plates. -/
theorem IsPlatePair.platePressure_eq (H : IsPlatePair n q T ε h φ0 φ φ') (hn : 0 < n)
    (hq : q ≠ 0) (hT : 0 < T) (hε : 0 < ε) (hh : 0 < h) (hx : x ∈ Icc (-h) h) :
    platePressure n q T ε φ φ' x = 2 * n * T * (cosh (q * φ 0 / T) - 1) := by
  have h0 : (0 : ℝ) ∈ Icc (-h) h := ⟨(neg_neg_of_pos hh).le, hh.le⟩
  rw [H.platePressure_const hT.ne' hε.ne' hx, ← H.platePressure_const hT.ne' hε.ne' h0,
    platePressure, H.deriv_middle hn hq hT hε hh, zero_pow two_ne_zero, mul_zero, zero_div,
    sub_zero]

private theorem sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) : sinh t ≤ t * cosh t := by
  have hmono : MonotoneOn (fun t => t * cosh t - sinh t) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => t * sinh t) (convex_Ici 0)
      (by fun_prop) (fun x _ => ?_) fun x hx => ?_
    · exact ((((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)).congr_deriv
        (by ring)).hasDerivWithinAt
    · rw [interior_Ici] at hx
      exact mul_nonneg (le_of_lt hx) (sinh_nonneg_iff.2 (le_of_lt hx))
  have := hmono self_mem_Ici (mem_Ici.2 ht) ht
  simp only [zero_mul, sinh_zero, sub_zero] at this
  linarith

/-- A solution of `u'' = k sinh u` with `u'(0) = 0`, `u(0) = 0` cannot reach a positive value. -/
private theorem not_middle_zero {u v : ℝ → ℝ} {k a : ℝ} (hk : 0 < k) (ha : 0 < a) (hh : 0 < h)
    (huc : ContinuousOn u (Icc (-h) h)) (hvc : ContinuousOn v (Icc (-h) h))
    (hu : ∀ x ∈ Ioo (-h) h, HasDerivAt u (v x) x)
    (hv : ∀ x ∈ Ioo (-h) h, HasDerivAt v (k * sinh (u x)) x) (hleft : u (-h) = a)
    (hright : u h = a) (hu0 : u 0 = 0) (hv0 : v 0 = 0) : False := by
  have hsub : Icc 0 h ⊆ Icc (-h) h := Icc_subset_Icc_left (neg_nonpos.2 hh.le)
  have hsub' : Ioo 0 h ⊆ Ioo (-h) h := Ioo_subset_Ioo_left (neg_nonpos.2 hh.le)
  have hmono : StrictMono fun u => k * sinh u := fun a b hab =>
    mul_lt_mul_of_pos_left (sinh_strictMono hab) hk
  -- the potential is not negative
  have hnonneg : ∀ x ∈ Icc (-h) h, 0 ≤ u x := fun x hx => by
    have := le_add_of_deriv_deriv_eq (u := fun _ => (0 : ℝ)) (u' := fun _ => 0) (v := u) (v' := v)
      (M := 0) hmono continuousOn_const huc (fun y _ => hasDerivAt_const y 0)
      (fun y _ => (hasDerivAt_const y (0 : ℝ)).congr_deriv (by rw [sinh_zero, mul_zero])) hu hv
      le_rfl (by rw [hleft]; linarith) (by rw [hright]; linarith) hx
    linarith
  have hvmono : MonotoneOn v (Icc 0 h) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => k * sinh (u x)) (convex_Icc 0 h)
      (hvc.mono hsub) (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Icc] at hx
      exact (hv x (hsub' hx)).hasDerivWithinAt
    · rw [interior_Icc] at hx
      exact mul_nonneg hk.le (sinh_nonneg_iff.2 (hnonneg x (hsub (Ioo_subset_Icc_self hx))))
  have h00 : (0 : ℝ) ∈ Icc 0 h := left_mem_Icc.2 hh.le
  have hv_nonneg : ∀ x ∈ Icc 0 h, 0 ≤ v x := fun x hx => by
    rw [← hv0]
    exact hvmono h00 hx hx.1
  have humono : MonotoneOn u (Icc 0 h) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := v) (convex_Icc 0 h) (huc.mono hsub)
      (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Icc] at hx
      exact (hu x (hsub' hx)).hasDerivWithinAt
    · rw [interior_Icc] at hx
      exact hv_nonneg x (Ioo_subset_Icc_self hx)
  have hua : ∀ x ∈ Icc 0 h, u x ≤ a := fun x hx => by
    rw [← hright]
    exact humono hx (right_mem_Icc.2 hh.le) hx.2
  -- the first integral gives `v = 2√k sinh(u/2)`
  have hfirst : ∀ x ∈ Icc 0 h, v x ^ 2 = (2 * √k * sinh (u x / 2)) ^ 2 := by
    set F : ℝ → ℝ := fun x => v x ^ 2 / 2 - k * cosh (u x) with hF
    intro x hx
    have h1 : F x = F 0 := by
      refine eq_left_of_hasDerivAt_zero (b := h) ?_ (fun y hy => ?_) hx
      · exact (((hvc.mono hsub).pow 2).div_const 2).sub (continuousOn_const.mul
          (continuous_cosh.comp_continuousOn (huc.mono hsub)))
      · refine ((((hv y (hsub' hy)).fun_pow 2).div_const 2).fun_sub
          (((hu y (hsub' hy)).cosh).const_mul k)).congr_deriv ?_
        push_cast
        ring
    simp only [hF, hu0, hv0, cosh_zero] at h1
    have h2 : cosh (u x) = 1 + 2 * sinh (u x / 2) ^ 2 := by
      have h3 := cosh_two_mul (u x / 2)
      rw [show 2 * (u x / 2) = u x by ring, cosh_sq] at h3
      linear_combination h3
    rw [mul_pow, mul_pow, sq_sqrt hk.le]
    rw [h2] at h1
    linear_combination 2 * h1
  -- the inequality of Gronwall
  set C := √k * cosh (a / 2) with hC
  have hbound : ∀ x ∈ Icc 0 h, v x ≤ C * u x := fun x hx => by
    have hux := hnonneg x (hsub hx)
    have hs : 0 ≤ sinh (u x / 2) := sinh_nonneg_iff.2 (by linarith)
    have h1 : v x = 2 * √k * sinh (u x / 2) :=
      (sq_eq_sq₀ (hv_nonneg x hx) (by positivity)).1 (hfirst x hx)
    have h2 : sinh (u x / 2) ≤ u x / 2 * cosh (a / 2) := by
      refine (sinh_le_mul_cosh (by linarith)).trans
        (mul_le_mul_of_nonneg_left (cosh_le_cosh.2 ?_) (by linarith))
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      have := hua x hx
      linarith
    rw [h1, hC]
    calc 2 * √k * sinh (u x / 2) ≤ 2 * √k * (u x / 2 * cosh (a / 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = √k * cosh (a / 2) * u x := by ring
  have hanti : AntitoneOn (fun x => u x * exp (-(C * x))) (Icc 0 h) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x => (v x - C * u x) * exp (-(C * x))) (convex_Icc 0 h)
      ((huc.mono hsub).mul (by fun_prop)) (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Icc] at hx
      exact (((hu x (hsub' hx)).mul ((hasDerivAt_id' x).const_mul C).fun_neg.exp).congr_deriv
        (by ring)).hasDerivWithinAt
    · rw [interior_Icc] at hx
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (hbound x (Ioo_subset_Icc_self hx))) (exp_pos _).le
  have h1 := hanti h00 (right_mem_Icc.2 hh.le) hh.le
  simp only [hu0, zero_mul, hright] at h1
  exact h1.not_gt (mul_pos ha (exp_pos _))

/-- **The potential in the middle does not vanish**, if that of the plates does not. -/
theorem IsPlatePair.potential_middle_ne_zero (H : IsPlatePair n q T ε h φ0 φ φ') (hn : 0 < n)
    (hq : q ≠ 0) (hT : 0 < T) (hε : 0 < ε) (hh : 0 < h) (hφ0 : φ0 ≠ 0) : φ 0 ≠ 0 := by
  intro h0
  have hv0 := H.deriv_middle hn hq hT hε hh
  set k : ℝ := 2 * n * q ^ 2 / (ε * T) with hk
  have hk0 : 0 < k :=
    div_pos (mul_pos (mul_pos two_pos hn) (sq_pos_of_ne_zero hq)) (mul_pos hε hT)
  have ha : q / T * φ0 ≠ 0 := mul_ne_zero (div_ne_zero hq hT.ne') hφ0
  -- apply the lemma to `u` or `-u`, whichever is positive at the plates
  have key : ∀ s : ℝ, s ^ 2 = 1 → 0 < s * (q / T * φ0) → False := fun s hs hpos => by
    have hs' : s = 1 ∨ s = -1 := sq_eq_one_iff.1 hs
    refine not_middle_zero (h := h) (u := fun x => s * (q / T * φ x))
      (v := fun x => s * (q / T * φ' x)) hk0 hpos hh
      (continuousOn_const.mul (continuousOn_const.mul H.continuousOn))
      (continuousOn_const.mul (continuousOn_const.mul H.continuousOn_deriv))
      (fun x hx => (H.reduced hT.ne' hε.ne' hx).1.const_mul s)
      (fun x hx => ((H.reduced hT.ne' hε.ne' hx).2.const_mul s).congr_deriv ?_)
      (by rw [H.left]) (by rw [H.right]) (by rw [h0, mul_zero, mul_zero])
      (by rw [hv0, mul_zero, mul_zero])
    rcases hs' with rfl | rfl
    · rw [one_mul, one_mul, hk]
    · rw [neg_one_mul, neg_one_mul, sinh_neg, hk, mul_neg]
  rcases ha.lt_or_gt with h1 | h1
  · exact key (-1) (by norm_num) (by linarith)
  · exact key 1 (by norm_num) (by linarith)

/-- **Equally charged plates repel.** -/
theorem IsPlatePair.platePressure_pos (H : IsPlatePair n q T ε h φ0 φ φ') (hn : 0 < n)
    (hq : q ≠ 0) (hT : 0 < T) (hε : 0 < ε) (hh : 0 < h) (hφ0 : φ0 ≠ 0) (hx : x ∈ Icc (-h) h) :
    0 < platePressure n q T ε φ φ' x := by
  rw [H.platePressure_eq hn hq hT hε hh hx]
  have h1 : 1 < cosh (q * φ 0 / T) := one_lt_cosh.2
    (div_ne_zero (mul_ne_zero hq (H.potential_middle_ne_zero hn hq hT hε hh hφ0)) hT.ne')
  exact mul_pos (mul_pos (mul_pos two_pos hn) hT) (sub_pos.2 h1)

end PhysicsMath.SoftMatter.Electrolytes
