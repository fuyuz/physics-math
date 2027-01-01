module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Order.MonotoneConvergence
public import PhysicsMath.Elasticity.TopologicalFrames.Chain

/-!
# The chain of rotors of Kane and Lubensky and the soliton of Chen, Upadhyaya and Vitelli

Rotors of length `r` turn about points at the distance `a` from each other on a line. The rotor `n`
points up or down alternately and makes the angle `θ n` with the vertical; its end is at
`(n a + r sin (θ n), (-1)ⁿ r cos (θ n))`. Bars join the ends of neighbouring rotors. In the
uniform state all angles are `θ̄`.

To first order the bars keep their length exactly for the zero modes of the chain
`(a + 2r sin θ̄) δθ n = (a - 2r sin θ̄) δθ (n+1)` of `Chain.lean`. Beyond first order, all bars
keep their length exactly if `a (sin θ' - sin θ) = r (cos 2θ̄ - cos (θ + θ'))` for neighbouring
angles `θ, θ'`, and for `0 < θ̄ < π/2` with `2 r sin θ̄ < a` there are walls between `θ̄` and `-θ̄`
that can be placed anywhere without energy.

## Physical assumptions
The rotors turn in a plane on fixed pivots and the bars between their ends are stiff; these are
inputs that describe the system.

## Main definitions
- `rotorEnd a r θ n`: the end of the rotor `n`
- `restLength a r θ₀`: the length of the bars in the uniform state

## Main results
- `norm_rotorEnd_sub_sq`: the lengths of the bars
- `hasDerivAt_length_rotorChain`: their change to first order
- `forall_deriv_length_eq_zero_iff`: the zero modes are those of the chain of `Chain.lean`
- `forall_length_eq_iff`: the equation of the configurations without energy
- `exists_soliton`: **the soliton without energy**

## Not covered
The motion of the soliton in time; rotors that pass each other.

## References
- C. L. Kane, T. C. Lubensky, *Topological boundary modes in isostatic lattices*,
  Nat. Phys. **10**, 39 (2014)
- B. G. Chen, N. Upadhyaya, V. Vitelli, *Nonlinear conduction via solitons in a topological
  mechanical insulator*, Proc. Natl. Acad. Sci. USA **111**, 13004 (2014)
-/

@[expose] public section

open Set Filter
open scoped Real Topology

namespace PhysicsMath.Elasticity.TopologicalFrames

variable {a r θ₀ : ℝ}

/-- The end of the rotor `n` of the chain with the angles `θ`. -/
noncomputable def rotorEnd (a r : ℝ) (θ : ℤ → ℝ) (n : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[n * a + r * Real.sin (θ n), (-1) ^ n * (r * Real.cos (θ n))]

/-- The length of the bars when all rotors have the angle `θ₀`. -/
noncomputable def restLength (a r θ₀ : ℝ) : ℝ := √(a ^ 2 + 4 * r ^ 2 * Real.cos θ₀ ^ 2)

/-- The square of the length of the bar between the rotors `n` and `n + 1`. -/
theorem norm_rotorEnd_sub_sq (a r : ℝ) (θ : ℤ → ℝ) (n : ℤ) :
    ‖rotorEnd a r θ (n + 1) - rotorEnd a r θ n‖ ^ 2
      = (a + r * (Real.sin (θ (n + 1)) - Real.sin (θ n))) ^ 2
        + r ^ 2 * (Real.cos (θ (n + 1)) + Real.cos (θ n)) ^ 2 := by
  have h1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  have h2 : (-1 : ℝ) ^ (n + 1) = -(-1) ^ n := by
    rw [zpow_add_one₀ (by norm_num)]
    ring
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [rotorEnd, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, h2]
  push_cast
  linear_combination (r ^ 2 * (Real.cos (θ (n + 1)) + Real.cos (θ n)) ^ 2) * h1

private theorem restLength_pos (ha : a ≠ 0) (r θ₀ : ℝ) : 0 < restLength a r θ₀ :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (by positivity) (by positivity))

/-- **The change of the lengths of the bars to first order**: it is proportional to
`(a - 2r sin θ₀) δθ (n+1) - (a + 2r sin θ₀) δθ n`, that is to `-(C δθ) n` for the chain with
`q₁ = a + 2r sin θ₀` and `q₂ = a - 2r sin θ₀`. -/
theorem hasDerivAt_length_rotorChain (ha : a ≠ 0) (r θ₀ : ℝ) (δθ : ℤ → ℝ) (n : ℤ) :
    HasDerivAt
      (fun s : ℝ => ‖rotorEnd a r (fun m => θ₀ + s * δθ m) (n + 1)
        - rotorEnd a r (fun m => θ₀ + s * δθ m) n‖)
      (r * Real.cos θ₀ / restLength a r θ₀
        * ((a - 2 * r * Real.sin θ₀) * δθ (n + 1) - (a + 2 * r * Real.sin θ₀) * δθ n)) 0 := by
  have e : (fun s : ℝ => ‖rotorEnd a r (fun m => θ₀ + s * δθ m) (n + 1)
        - rotorEnd a r (fun m => θ₀ + s * δθ m) n‖)
      = fun s => √((a + r * (Real.sin (θ₀ + s * δθ (n + 1)) - Real.sin (θ₀ + s * δθ n))) ^ 2
        + r ^ 2 * (Real.cos (θ₀ + s * δθ (n + 1)) + Real.cos (θ₀ + s * δθ n)) ^ 2) := by
    funext s
    rw [← Real.sqrt_sq (norm_nonneg _), norm_rotorEnd_sub_sq]
  rw [e]
  have ht : ∀ m, HasDerivAt (fun s : ℝ => θ₀ + s * δθ m) (δθ m) 0 := fun m => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δθ m)).const_add θ₀
  have h := ((((ht (n + 1)).sin.fun_sub (ht n).sin).const_mul r).const_add a |>.fun_pow 2).fun_add
    ((((ht (n + 1)).cos.fun_add (ht n).cos).fun_pow 2).const_mul (r ^ 2))
  have value : (a + r * (Real.sin (θ₀ + 0 * δθ (n + 1)) - Real.sin (θ₀ + 0 * δθ n))) ^ 2
      + r ^ 2 * (Real.cos (θ₀ + 0 * δθ (n + 1)) + Real.cos (θ₀ + 0 * δθ n)) ^ 2
      = a ^ 2 + 4 * r ^ 2 * Real.cos θ₀ ^ 2 := by
    simp only [zero_mul, add_zero]
    ring
  have hL := restLength_pos ha r θ₀
  have hne : a ^ 2 + 4 * r ^ 2 * Real.cos θ₀ ^ 2 ≠ 0 := (Real.sqrt_pos.1 hL).ne'
  refine (h.sqrt (by rwa [value])).congr_deriv ?_
  rw [value, ← restLength]
  simp only [zero_mul, add_zero]
  field_simp
  push_cast
  ring

/-- **The zero modes of the finite chain** of `N` bars: to first order all bars keep their length
exactly if `δθ` is a zero mode of the chain with `q₁ = a + 2r sin θ₀` and `q₂ = a - 2r sin θ₀`. -/
theorem forall_deriv_length_eq_zero_iff (ha : a ≠ 0) (hr : r ≠ 0) (hc : Real.cos θ₀ ≠ 0)
    (δθ : ℤ → ℝ) (N : ℕ) :
    (∀ n : Fin N, deriv (fun s : ℝ => ‖rotorEnd a r (fun m => θ₀ + s * δθ m) ((n : ℤ) + 1)
        - rotorEnd a r (fun m => θ₀ + s * δθ m) n‖) 0 = 0) ↔
      (fun i : Fin (N + 1) => δθ (i : ℕ)) ∈ LinearMap.ker
        (chainMap (a + 2 * r * Real.sin θ₀) (a - 2 * r * Real.sin θ₀) N) := by
  rw [LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun n => ?_
  have hL := restLength_pos ha r θ₀
  rw [(hasDerivAt_length_rotorChain ha r θ₀ δθ n).deriv, mul_eq_zero,
    or_iff_right (div_ne_zero (mul_ne_zero hr hc) hL.ne'), Pi.zero_apply]
  have e : chainMap (a + 2 * r * Real.sin θ₀) (a - 2 * r * Real.sin θ₀) N
        (fun i : Fin (N + 1) => δθ (i : ℕ)) n
      = -((a - 2 * r * Real.sin θ₀) * δθ ((n : ℤ) + 1)
          - (a + 2 * r * Real.sin θ₀) * δθ n) := by
    change (a + 2 * r * Real.sin θ₀) * δθ (n.castSucc : ℕ)
      - (a - 2 * r * Real.sin θ₀) * δθ (n.succ : ℕ) = _
    rw [Fin.val_castSucc, Fin.val_succ, Nat.cast_add_one, neg_sub]
  rw [e, neg_eq_zero]

/-- **All bars keep their length** exactly if neighbouring angles satisfy
`a (sin θ' - sin θ) = r (cos 2θ₀ - cos (θ + θ'))`. -/
theorem forall_length_eq_iff (ha : a ≠ 0) (hr : r ≠ 0) (θ₀ : ℝ) (θ : ℤ → ℝ) :
    (∀ n, ‖rotorEnd a r θ (n + 1) - rotorEnd a r θ n‖ = restLength a r θ₀) ↔
      ∀ n, a * (Real.sin (θ (n + 1)) - Real.sin (θ n))
        = r * (Real.cos (2 * θ₀) - Real.cos (θ n + θ (n + 1))) := by
  refine forall_congr' fun n => ?_
  have key : ‖rotorEnd a r θ (n + 1) - rotorEnd a r θ n‖ ^ 2 - restLength a r θ₀ ^ 2
      = 2 * r * (a * (Real.sin (θ (n + 1)) - Real.sin (θ n))
        - r * (Real.cos (2 * θ₀) - Real.cos (θ n + θ (n + 1)))) := by
    rw [norm_rotorEnd_sub_sq, restLength, Real.sq_sqrt (by positivity), Real.cos_two_mul,
      Real.cos_add]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (θ (n + 1))
      + r ^ 2 * Real.sin_sq_add_cos_sq (θ n)
  rw [← sq_eq_sq₀ (norm_nonneg _) (restLength_pos ha r θ₀).le, ← sub_eq_zero, key, mul_eq_zero,
    or_iff_right (mul_ne_zero two_ne_zero hr), sub_eq_zero]

/-! ### The soliton -/

/-- The difference of the two sides of the equation for neighbouring angles `x`, `y`. -/
private noncomputable def bond (a r θ₀ x y : ℝ) : ℝ :=
  a * (Real.sin y - Real.sin x) - r * (Real.cos (2 * θ₀) - Real.cos (x + y))

private theorem bond_self_pos (hr : 0 < r) (h₂ : θ₀ < π / 2) {x : ℝ} (hx : x ∈ Ioo (-θ₀) θ₀) :
    0 < bond a r θ₀ x x := by
  have h : Real.cos (2 * θ₀) < Real.cos (2 * |x|) := by
    have h1 : |x| < θ₀ := abs_lt.2 hx
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  rw [show (2 : ℝ) * |x| = |2 * x| by rw [abs_mul, abs_two], Real.cos_abs, two_mul x] at h
  rw [bond, sub_self, mul_zero, zero_sub, neg_pos]
  exact mul_neg_of_pos_of_neg hr (sub_neg.2 h)

private theorem bond_neg (hr : 0 < r) (h₂ : θ₀ < π / 2) (h : 2 * r * Real.sin θ₀ < a) {x : ℝ}
    (hx : x ∈ Ioo (-θ₀) θ₀) : bond a r θ₀ x (-θ₀) < 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, x = 2 * u - θ₀ := ⟨(x + θ₀) / 2, by ring⟩
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨v, hv⟩ : ∃ v, v = θ₀ - u := ⟨_, rfl⟩
  have hu : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hθ : θ₀ = u + v := by linarith
  have e : bond a r θ₀ (2 * u - θ₀) (-θ₀)
      = 2 * Real.sin u * (r * Real.sin (θ₀ + v) - a * Real.cos v) := by
    have e1 : 2 * u - θ₀ = u - v := by linarith
    have e2 : 2 * u - θ₀ + -θ₀ = -(2 * v) := by linarith
    have hs : Real.sin (-θ₀) - Real.sin (u - v) = -(2 * Real.sin u * Real.cos v) := by
      rw [hθ, Real.sin_neg, Real.sin_add, Real.sin_sub]
      ring
    have hc : Real.cos (2 * θ₀) - Real.cos (-(2 * v)) = -(2 * Real.sin (θ₀ + v) * Real.sin u) := by
      rw [Real.cos_neg, Real.cos_sub_cos, show (2 * θ₀ + 2 * v) / 2 = θ₀ + v by ring,
        show (2 * θ₀ - 2 * v) / 2 = u by linarith]
      ring
    rw [bond, e2, e1, hs, hc]
    ring
  have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu (by linarith [Real.pi_pos])
  have hcv : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsθ : 0 ≤ Real.sin θ₀ :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hcθ : 0 ≤ Real.cos θ₀ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h₂.le⟩
  have key : r * Real.sin (θ₀ + v) ≤ 2 * r * Real.sin θ₀ * Real.cos v := by
    have h1 : 0 ≤ Real.sin (θ₀ - v) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have h2 : Real.sin (θ₀ + v) + Real.sin (θ₀ - v) = 2 * Real.sin θ₀ * Real.cos v := by
      rw [Real.sin_add, Real.sin_sub]
      ring
    nlinarith [mul_nonneg hr.le h1]
  rw [e]
  refine mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 (key.trans_lt ?_))
  exact mul_lt_mul_of_pos_right h hcv

private theorem exists_next (hr : 0 < r) (h₂ : θ₀ < π / 2) (h : 2 * r * Real.sin θ₀ < a) {x : ℝ}
    (hx : x ∈ Ioo (-θ₀) θ₀) : ∃ y ∈ Ioo (-θ₀) x, bond a r θ₀ x y = 0 := by
  have hc : ContinuousOn (bond a r θ₀ x) (Icc (-θ₀) x) := by
    unfold bond
    fun_prop
  exact intermediate_value_Ioo hx.1.le hc ⟨bond_neg hr h₂ h hx, bond_self_pos hr h₂ hx⟩

private theorem bond_neg_neg (x y : ℝ) : bond a r θ₀ (-y) (-x) = bond a r θ₀ x y := by
  rw [bond, bond, Real.sin_neg, Real.sin_neg, ← neg_add, Real.cos_neg, add_comm y x]
  ring

/-- The orbit of the map "next angle": decreasing from `x`, towards `-θ₀`. -/
private theorem exists_orbit (hr : 0 < r) (h₂ : θ₀ < π / 2) (h : 2 * r * Real.sin θ₀ < a)
    {x : ℝ} (hx : x ∈ Ioo (-θ₀) θ₀) :
    ∃ s : ℕ → ℝ, s 0 = x ∧ (∀ n, s n ∈ Ioo (-θ₀) θ₀) ∧ (∀ n, s (n + 1) < s n) ∧
      (∀ n, bond a r θ₀ (s n) (s (n + 1)) = 0) ∧ Tendsto s atTop (𝓝 (-θ₀)) := by
  choose! f hf hb using fun y (hy : y ∈ Ioo (-θ₀) θ₀) => exists_next hr h₂ h hy
  set s : ℕ → ℝ := fun n => f^[n] x with hs
  have hstep : ∀ n, s (n + 1) = f (s n) := fun n => Function.iterate_succ_apply' f n x
  have mem : ∀ n, s n ∈ Ioo (-θ₀) θ₀ := fun n => by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [hstep]
      exact ⟨(hf _ ih).1, (hf _ ih).2.trans ih.2⟩
  have dec : ∀ n, s (n + 1) < s n := fun n => hstep n ▸ (hf _ (mem n)).2
  have zero : ∀ n, bond a r θ₀ (s n) (s (n + 1)) = 0 := fun n => hstep n ▸ hb _ (mem n)
  refine ⟨s, rfl, mem, dec, zero, ?_⟩
  have anti : Antitone s := antitone_nat_of_succ_le fun n => (dec n).le
  have bdd : BddBelow (range s) := ⟨-θ₀, by rintro _ ⟨n, rfl⟩; exact (mem n).1.le⟩
  have lim := tendsto_atTop_ciInf anti bdd
  set L := ⨅ n, s n with hL
  have h1 : bond a r θ₀ L L = 0 := by
    have c : Continuous fun p : ℝ × ℝ => bond a r θ₀ p.1 p.2 := by
      unfold bond
      fun_prop
    have h2 := (c.tendsto (L, L)).comp
      (lim.prodMk_nhds (lim.comp (tendsto_add_atTop_nat 1)))
    exact tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n => (zero n).symm)
  have h3 : -θ₀ ≤ L := le_ciInf fun n => (mem n).1.le
  have h4 : L < θ₀ := (ciInf_le bdd 0).trans_lt (mem 0).2
  rcases h3.eq_or_lt with h5 | h5
  · rwa [← h5] at lim
  · exact absurd h1 (bond_self_pos hr h₂ ⟨h5, h4⟩).ne'

/-- **The soliton without energy**: for `θ₀ < π/2` and `2 r sin θ₀ < a` there is for every
angle `x` between `-θ₀` and `θ₀` a configuration of the infinite chain with all bars at their rest
length, in which the rotor `0` has the angle `x`, the angles decrease strictly, and they tend to
`θ₀` on the left and to `-θ₀` on the right. -/
theorem exists_soliton (hr : 0 < r) (h₂ : θ₀ < π / 2)
    (h : 2 * r * Real.sin θ₀ < a) {x : ℝ} (hx : x ∈ Ioo (-θ₀) θ₀) :
    ∃ θ : ℤ → ℝ, θ 0 = x
      ∧ (∀ n, ‖rotorEnd a r θ (n + 1) - rotorEnd a r θ n‖ = restLength a r θ₀)
      ∧ StrictAnti θ ∧ (∀ n, θ n ∈ Ioo (-θ₀) θ₀)
      ∧ Tendsto θ atBot (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 (-θ₀)) := by
  have h₁ : 0 < θ₀ := by linarith [hx.1, hx.2]
  have ha : 0 < a := lt_of_le_of_lt (mul_nonneg (by positivity)
    (Real.sin_nonneg_of_nonneg_of_le_pi h₁.le (by linarith [Real.pi_pos]))) h
  have hx' : -x ∈ Ioo (-θ₀) θ₀ := ⟨neg_lt_neg hx.2, neg_lt.1 hx.1⟩
  obtain ⟨s, s0, smem, sdec, szero, slim⟩ := exists_orbit hr h₂ h hx
  obtain ⟨t, t0, tmem, tdec, tzero, tlim⟩ := exists_orbit hr h₂ h hx'
  set θ : ℤ → ℝ := fun n => if 0 ≤ n then s n.toNat else -t (-n).toNat with hθ
  have pos : ∀ m : ℕ, θ m = s m := fun m => by simp [hθ]
  have neg : ∀ m : ℕ, θ (-m) = -t m := fun m => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hθ, s0, t0]
    · have : ¬(0 : ℤ) ≤ -(m : ℤ) := by omega
      simp [hθ, hm.ne']
  have step : ∀ n : ℤ, θ (n + 1) < θ n ∧ bond a r θ₀ (θ n) (θ (n + 1)) = 0 := by
    intro n
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rw [← Nat.cast_add_one, pos, pos]
      exact ⟨sdec m, szero m⟩
    · cases m with
      | zero =>
        have h0 := sdec 0
        have h1 := szero 0
        rw [← pos, ← pos] at h0 h1
        simpa using And.intro h0 h1
      | succ m =>
        rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring, neg, neg, bond_neg_neg]
        exact ⟨neg_lt_neg (tdec m), tzero m⟩
  refine ⟨θ, (pos 0).trans s0, ?_, strictAnti_int_of_succ_lt fun n => (step n).1, fun n => ?_,
    ?_, ?_⟩
  · exact (forall_length_eq_iff ha.ne' hr.ne' θ₀ θ).2 fun n => sub_eq_zero.1 (step n).2
  · obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rw [pos]
      exact smem m
    · rw [neg]
      exact ⟨neg_lt_neg (tmem m).2, neg_lt.1 (tmem m).1⟩
  · rw [← tendsto_comp_neg_atTop_iff, ← Nat.map_cast_int_atTop, tendsto_map'_iff]
    have := tlim.neg
    rw [neg_neg] at this
    exact this.congr fun m => (neg m).symm
  · rw [← Nat.map_cast_int_atTop, tendsto_map'_iff]
    exact slim.congr fun m => (pos m).symm

end PhysicsMath.Elasticity.TopologicalFrames
