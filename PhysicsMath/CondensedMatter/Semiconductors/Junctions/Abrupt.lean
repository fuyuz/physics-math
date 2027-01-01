module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Order.Monotone.Union
public import PhysicsMath.CondensedMatter.Semiconductors.Junctions.Equilibrium
public import PhysicsMath.CondensedMatter.Semiconductors.Junctions.Poisson
public import PhysicsMath.Mathematics.InverseBranch

/-!
# The abrupt p–n junction: the potential exists

The doping changes suddenly at `x = 0`: `s = sinh u_n` for `x > 0` (donors) and `sinh u_p` for
`x < 0` (acceptors), with `u_p < u_n`. Poisson's equation `u'' = a (sinh u - s)` has a bounded
solution (at most one by `Poisson.lean`). It increases strictly from `u_p` to `u_n`. On each side
the field has the first integral

`½ u'² = a G(u, u_b)`, `G(u, u_b) = cosh u - cosh u_b - (u - u_b) sinh u_b`,

with `u_b = u_n` on the right and `u_p` on the left, and the potential at the junction is

`u₀ = (cosh u_n - cosh u_p - u_n sinh u_n + u_p sinh u_p)/(sinh u_p - sinh u_n)`,

since the fields of the two sides have to agree there.

## Physical assumptions
- Those of `Poisson.lean`; an abrupt doping profile (an input that describes the system).

## Main definitions
- `junctionEnergy`: `G`
- `abruptDoping`, `junctionValue`

## Main results
- `IsPoissonSolution.isJunctionPotential`: the properties of every bounded potential
- `existsUnique_abruptJunction`: **the potential exists, is unique among the bounded ones,
  increases from `u_p` to `u_n`, has the value `u₀` at the junction and satisfies the first
  integrals**
- `tendsto_abruptJunction_voltage`: the voltage across it is the built-in voltage

## References
- W. Shockley, *The Theory of p-n Junctions in Semiconductors and p-n Junction Transistors*, Bell
  Syst. Tech. J. **28**, 435 (1949)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real MeasureTheory Set Filter PhysicsMath.Mathematics
open scoped Topology

/-- `G(u, u_b) = cosh u - cosh u_b - (u - u_b) sinh u_b`. -/
noncomputable def junctionEnergy (ub u : ℝ) : ℝ := cosh u - cosh ub - (u - ub) * sinh ub

/-- The doping of an abrupt junction, in units of `2 n_i`: `sinh u_n` for `x > 0`, `sinh u_p`
for `x ≤ 0`. -/
noncomputable def abruptDoping (un up : ℝ) (x : ℝ) : ℝ := if 0 < x then sinh un else sinh up

/-- The potential at the junction. -/
noncomputable def junctionValue (un up : ℝ) : ℝ :=
  (cosh un - cosh up - un * sinh un + up * sinh up) / (sinh up - sinh un)

variable {a ub un up : ℝ}

theorem hasDerivAt_junctionEnergy (ub u : ℝ) :
    HasDerivAt (junctionEnergy ub) (sinh u - sinh ub) u := by
  have h := ((hasDerivAt_cosh u).sub_const (cosh ub)).sub
    (((hasDerivAt_id u).sub_const ub).mul_const (sinh ub))
  exact h.congr_deriv (by ring)

theorem continuous_junctionEnergy (ub : ℝ) : Continuous (junctionEnergy ub) :=
  continuous_iff_continuousAt.2 fun u => (hasDerivAt_junctionEnergy ub u).continuousAt

theorem junctionEnergy_self (ub : ℝ) : junctionEnergy ub ub = 0 := by
  simp [junctionEnergy]

theorem junctionEnergy_neg (ub u : ℝ) : junctionEnergy (-ub) (-u) = junctionEnergy ub u := by
  simp only [junctionEnergy, cosh_neg, sinh_neg]
  ring

/-- `G > 0` away from `u_b`. -/
theorem junctionEnergy_pos {u : ℝ} (h : u ≠ ub) : 0 < junctionEnergy ub u := by
  rw [← junctionEnergy_self ub]
  rcases h.lt_or_gt with h | h
  · have anti : StrictAntiOn (junctionEnergy ub) (Iic ub) := by
      refine strictAntiOn_of_deriv_neg (convex_Iic _)
        (continuous_junctionEnergy ub).continuousOn fun x hx => ?_
      rw [interior_Iic] at hx
      rw [(hasDerivAt_junctionEnergy ub x).deriv]
      exact sub_neg.2 (sinh_lt_sinh.2 hx)
    exact anti h.le self_mem_Iic h
  · have mono : StrictMonoOn (junctionEnergy ub) (Ici ub) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici _)
        (continuous_junctionEnergy ub).continuousOn fun x hx => ?_
      rw [interior_Ici] at hx
      rw [(hasDerivAt_junctionEnergy ub x).deriv]
      exact sub_pos.2 (sinh_lt_sinh.2 hx)
    exact mono self_mem_Ici h.le h

/-- `G` grows away from `u_b`. -/
theorem monotoneOn_junctionEnergy (ub : ℝ) : MonotoneOn (junctionEnergy ub) (Ici ub) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => sinh u - sinh ub)
    (convex_Ici _) (continuous_junctionEnergy ub).continuousOn
    (fun x _ => (hasDerivAt_junctionEnergy ub x).hasDerivWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  exact sub_nonneg.2 (sinh_le_sinh.2 (le_of_lt hx))

/-- Below `u_b`, `G` is at most a multiple of `(u_b - u)²`. -/
theorem junctionEnergy_le_sq {lo ub u : ℝ} (hlo : lo ≤ u) (hub : u ≤ ub) :
    junctionEnergy ub u ≤ cosh (max |lo| |ub|) * (ub - u) ^ 2 := by
  have h : lo ≤ ub := hlo.trans hub
  have hu : u ∈ Icc lo ub := ⟨hlo, hub⟩
  set L := cosh (max |lo| |ub|) with hL
  have bound : ∀ t ∈ Icc lo ub, cosh t ≤ L := by
    intro t ht
    rw [hL, cosh_le_cosh, abs_of_nonneg (le_max_of_le_left (abs_nonneg lo))]
    refine abs_le.2 ⟨?_, ht.2.trans (le_max_of_le_right (le_abs_self _))⟩
    exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le lo).trans ht.1)
  have lip : ∀ t ∈ Icc lo ub, ‖sinh t - sinh ub‖ ≤ L * ‖t - ub‖ := fun t ht => by
    refine (convex_Icc lo ub).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := sinh) (f' := cosh) (fun x _ => (hasDerivAt_sinh x).hasDerivWithinAt)
      (fun x hx => ?_) (right_mem_Icc.2 h) ht
    rw [norm_of_nonneg (cosh_pos _).le]
    exact bound x hx
  have main := (convex_Icc u ub).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := junctionEnergy ub) (f' := fun t => sinh t - sinh ub) (C := L * (ub - u))
    (fun x _ => (hasDerivAt_junctionEnergy ub x).hasDerivWithinAt) (fun x hx => ?_)
    (right_mem_Icc.2 hu.2) (left_mem_Icc.2 hu.2)
  · rw [junctionEnergy_self, sub_zero, norm_eq_abs, norm_eq_abs, abs_sub_comm u,
      abs_of_nonneg (sub_nonneg.2 hu.2)] at main
    exact (le_abs_self _).trans (main.trans_eq (by ring))
  · refine (lip x ⟨hu.1.trans hx.1, hx.2⟩).trans
      (mul_le_mul_of_nonneg_left ?_ (cosh_pos _).le)
    rw [norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hx.2)]
    linarith [hx.1]

/-- The potential at the junction lies between the two neutral ends. -/
theorem junctionValue_mem (h : up < un) : junctionValue un up ∈ Ioo up un := by
  have s : sinh up - sinh un < 0 := sub_neg.2 (sinh_lt_sinh.2 h)
  have h1 := junctionEnergy_pos (ub := up) h.ne'
  have h2 := junctionEnergy_pos (ub := un) h.ne
  unfold junctionEnergy at h1 h2
  unfold junctionValue
  constructor
  · rw [lt_div_iff_of_neg s]
    nlinarith
  · rw [div_lt_iff_of_neg s]
    nlinarith

/-- At the junction the two first integrals agree. -/
theorem junctionEnergy_junctionValue (h : up < un) :
    junctionEnergy un (junctionValue un up) = junctionEnergy up (junctionValue un up) := by
  have s : sinh up - sinh un ≠ 0 := (sub_neg.2 (sinh_lt_sinh.2 h)).ne
  have e : junctionValue un up * (sinh up - sinh un)
      = cosh un - cosh up - un * sinh un + up * sinh up := div_mul_cancel₀ _ s
  unfold junctionEnergy
  linear_combination e

/-- The half of the junction on one side: from `u₀` at the junction towards `u_b`. -/
private theorem exists_half {u₀ : ℝ} (ha : 0 < a) (h : u₀ < ub) (lo : ℝ) (hlo : lo < u₀) :
    ∃ w : ℝ → ℝ, ∃ ε > 0, w 0 = u₀
      ∧ (∀ x, -ε < x →
          HasDerivAt w (√(2 * a * junctionEnergy ub (w x))) x ∧ w x ∈ Ioo lo ub)
      ∧ StrictMonoOn w (Ioi (-ε)) ∧ Tendsto w atTop (𝓝 ub) := by
  have L0 := cosh_pos (max |lo| |ub|)
  refine exists_increasing_branch (F := fun u => √(2 * a * junctionEnergy ub u))
    (C := √(2 * a * cosh (max |lo| |ub|))) hlo h (sqrt_pos.2 (by positivity))
    (continuous_const.mul (continuous_junctionEnergy ub)).sqrt.continuousOn (fun y hy => ?_)
    (fun y hy => ?_)
  · exact sqrt_pos.2 (mul_pos (by positivity) (junctionEnergy_pos hy.2.ne))
  · rw [show √(2 * a * cosh (max |lo| |ub|)) * (ub - y)
        = √(2 * a * cosh (max |lo| |ub|) * (ub - y) ^ 2) by
      rw [sqrt_mul' _ (sq_nonneg _), sqrt_sq (sub_nonneg.2 hy.2.le)], mul_assoc (2 * a)]
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (junctionEnergy_le_sq hy.1 hy.2.le)
      (by positivity))

/-- A differentiable function between the two bulk values that obeys the first integral of
Poisson's equation on each half line solves Poisson's equation. -/
private theorem isPoissonSolution_of_deriv_eq (ha : 0 < a) (h : up < un) {u : ℝ → ℝ}
    (diff : Differentiable ℝ u) (bounded : ∀ x, u x ∈ Ioo up un)
    (u0 : u 0 = junctionValue un up)
    (derivR : ∀ x, 0 ≤ x → deriv u x = √(2 * a * junctionEnergy un (u x)))
    (derivL : ∀ x, x ≤ 0 → deriv u x = √(2 * a * junctionEnergy up (u x))) :
    IsPoissonSolution a (abruptDoping un up) u := by
  have join : √(2 * a * junctionEnergy un (junctionValue un up))
      = √(2 * a * junctionEnergy up (junctionValue un up)) := by
    rw [junctionEnergy_junctionValue h]
  -- Gauss's law
  have second : ∀ x, x ≠ 0 →
      HasDerivAt (deriv u) (a * (sinh (u x) - abruptDoping un up x)) x := by
    have half : ∀ b x : ℝ, u x ≠ b → HasDerivAt u (√(2 * a * junctionEnergy b (u x))) x →
        HasDerivAt (fun y => √(2 * a * junctionEnergy b (u y))) (a * (sinh (u x) - sinh b)) x := by
      intro b x hne d
      have pos : 0 < 2 * a * junctionEnergy b (u x) :=
        mul_pos (by positivity) (junctionEnergy_pos hne)
      have inner := ((hasDerivAt_junctionEnergy b (u x)).comp x d).const_mul (2 * a)
      refine (inner.sqrt pos.ne').congr_deriv ?_
      have := (sqrt_pos.2 pos).ne'
      dsimp only [Function.comp_apply]
      field_simp
    intro x hx
    rcases hx.lt_or_gt with hx | hx
    · rw [abruptDoping, ite_eq_right (not_lt.2 hx.le)]
      refine (half up x (bounded x).1.ne'
        (derivL x hx.le ▸ (diff x).hasDerivAt)).congr_of_eventuallyEq
        ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact derivL y (le_of_lt hy)
    · rw [abruptDoping, ite_eq_left hx]
      refine (half un x (bounded x).2.ne
        (derivR x hx.le ▸ (diff x).hasDerivAt)).congr_of_eventuallyEq
        ?_
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact derivR y (le_of_lt hy)
  have cont : Continuous (deriv u) := by
    have c : ∀ b, Continuous fun x => √(2 * a * junctionEnergy b (u x)) := fun b =>
      (continuous_const.mul ((continuous_junctionEnergy b).comp diff.continuous)).sqrt
    have e : deriv u = fun x => if 0 ≤ x then √(2 * a * junctionEnergy un (u x))
        else √(2 * a * junctionEnergy up (u x)) := by
      funext x
      split_ifs with hx
      · exact derivR x hx
      · exact derivL x (not_le.1 hx).le
    rw [e]
    refine Continuous.if_le (c un) (c up) continuous_const continuous_id fun x hx => ?_
    rw [← hx, u0, join]
  have integrable : ∀ x y, IntervalIntegrable (abruptDoping un up) volume x y := by
    intro x y
    have m : Measurable (abruptDoping un up) :=
      Measurable.ite measurableSet_Ioi measurable_const measurable_const
    refine (intervalIntegrable_const (c := max |sinh un| |sinh up|)).mono_fun'
      m.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    dsimp only [abruptDoping]
    split_ifs
    exacts [le_max_left _ _, le_max_right _ _]
  refine ⟨diff, integrable, fun x y => ?_⟩
  refine (integral_eq_of_hasDerivAt_off_countable (deriv u) _ (countable_singleton 0)
    cont.continuousOn (fun t ht => second t ht.2) ?_).symm
  exact (((continuous_sinh.comp diff.continuous).intervalIntegrable x y).sub
    (integrable x y)).const_mul a

/-- The half on the other side, the mirror image of `exists_half`: from `u_b` at `-∞` up to `u₀`
at the junction. -/
private theorem exists_left_half {u₀ : ℝ} (ha : 0 < a) (h : ub < u₀) (hi : ℝ) (hhi : u₀ < hi) :
    ∃ w : ℝ → ℝ, ∃ ε > 0, w 0 = u₀
      ∧ (∀ x, x < ε → HasDerivAt w (√(2 * a * junctionEnergy ub (w x))) x ∧ w x ∈ Ioo ub hi)
      ∧ StrictMonoOn w (Iio ε) ∧ Tendsto w atBot (𝓝 ub) := by
  obtain ⟨w, ε, ε0, w0, wd, wm, wl⟩ :=
    exists_half (a := a) (ub := -ub) ha (neg_lt_neg h) (-hi) (neg_lt_neg hhi)
  refine ⟨fun x => -w (-x), ε, ε0, by simp [w0], fun x hx => ?_, fun x hx y hy hxy => ?_, ?_⟩
  · obtain ⟨d, m1, m2⟩ := wd (-x) (neg_lt_neg hx)
    refine ⟨(d.comp x (hasDerivAt_neg x)).neg.congr_deriv ?_, by linarith, by linarith⟩
    rw [mul_neg_one, neg_neg, ← junctionEnergy_neg (-ub), neg_neg]
  · rw [mem_Iio] at hx hy
    exact neg_lt_neg (wm (by rw [mem_Ioi]; linarith) (by rw [mem_Ioi]; linarith)
      (neg_lt_neg hxy))
  · have := (wl.comp tendsto_neg_atBot_atTop).neg
    rwa [neg_neg] at this

/-- The two halves joined at the junction: a potential between the two bulk values that obeys the
first integral on each side. -/
private theorem exists_glued (ha : 0 < a) (h : up < un) :
    ∃ u : ℝ → ℝ, StrictMono u ∧ (∀ x, u x ∈ Ioo up un) ∧ u 0 = junctionValue un up
      ∧ Tendsto u atTop (𝓝 un) ∧ Tendsto u atBot (𝓝 up)
      ∧ (∀ x, 0 ≤ x → HasDerivAt u (√(2 * a * junctionEnergy un (u x))) x)
      ∧ ∀ x, x ≤ 0 → HasDerivAt u (√(2 * a * junctionEnergy up (u x))) x := by
  set u₀ := junctionValue un up with hu₀
  have mem := junctionValue_mem h
  obtain ⟨wR, εR, εR0, R0, Rd, Rm, Rl⟩ := exists_half ha mem.2 ((up + u₀) / 2)
    (by linarith [mem.1])
  obtain ⟨wL, εL, εL0, L0, Ld, Lm, Ll⟩ := exists_left_half ha mem.1 ((un + u₀) / 2)
    (by linarith [mem.2])
  set u : ℝ → ℝ := fun x => if 0 ≤ x then wR x else wL x with hu
  have uR : ∀ x, 0 ≤ x → u x = wR x := fun x hx => ite_eq_left hx
  have uL : ∀ x, x ≤ 0 → u x = wL x := fun x hx => by
    rcases hx.lt_or_eq with hx | rfl
    · exact ite_eq_right (not_le.2 hx)
    · rw [uR 0 le_rfl, R0, L0]
  have u0 : u 0 = u₀ := (uR 0 le_rfl).trans R0
  -- the derivative on each closed half line
  have dR : ∀ x, 0 ≤ x →
      HasDerivWithinAt u (√(2 * a * junctionEnergy un (u x))) (Ici 0) x := fun x hx => by
    have d := (Rd x (by linarith)).1
    rw [← uR x hx] at d
    exact d.hasDerivWithinAt.congr (fun y hy => uR y hy) (uR x hx)
  have dL : ∀ x, x ≤ 0 →
      HasDerivWithinAt u (√(2 * a * junctionEnergy up (u x))) (Iic 0) x := fun x hx => by
    have d := (Ld x (by linarith)).1
    rw [← uL x hx] at d
    exact d.hasDerivWithinAt.congr (fun y hy => uL y hy) (uL x hx)
  have join : √(2 * a * junctionEnergy un u₀) = √(2 * a * junctionEnergy up u₀) := by
    rw [junctionEnergy_junctionValue h]
  have dzero : HasDerivAt u (√(2 * a * junctionEnergy un u₀)) 0 := by
    have h1 := dR 0 le_rfl
    have h2 := dL 0 le_rfl
    rw [u0] at h1 h2
    rw [← join] at h2
    have := h2.union h1
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  have mR : ∀ x, 0 ≤ x → u x ∈ Ioo up un := fun x hx => by
    have m := (Rd x (by linarith)).2
    rw [← uR x hx] at m
    exact ⟨by linarith [m.1, mem.1], m.2⟩
  have mL : ∀ x, x ≤ 0 → u x ∈ Ioo up un := fun x hx => by
    have m := (Ld x (by linarith)).2
    rw [← uL x hx] at m
    exact ⟨m.1, by linarith [m.2, mem.2]⟩
  have monoR : StrictMonoOn u (Ici 0) :=
    (Rm.mono (Ici_subset_Ioi.2 (by linarith))).congr fun x hx => (uR x hx).symm
  have monoL : StrictMonoOn u (Iic 0) :=
    (Lm.mono (Iic_subset_Iio.2 εL0)).congr fun x hx => (uL x hx).symm
  refine ⟨u, StrictMonoOn.Iic_union_Ici monoL monoR,
    fun x => (le_total 0 x).elim (mR x) (mL x), u0,
    Rl.congr' ((eventually_ge_atTop 0).mono fun x hx => (uR x hx).symm),
    Ll.congr' ((eventually_le_atBot 0).mono fun x hx => (uL x hx).symm),
    fun x hx => ?_, fun x hx => ?_⟩
  · rcases hx.lt_or_eq with hx | rfl
    · exact (dR x hx.le).hasDerivAt (Ici_mem_nhds hx)
    · rwa [u0]
  · rcases hx.lt_or_eq with hx | rfl
    · exact (dL x hx.le).hasDerivAt (Iic_mem_nhds hx)
    · rw [u0, ← join]
      exact dzero

/-- **The abrupt p–n junction**: Poisson's equation has exactly one bounded solution. It increases
strictly from `u_p` to `u_n`, has the value `u₀` at the junction, and `½ u'² = a G(u, u_b)` on
each side. -/
theorem existsUnique_abruptJunction (ha : 0 < a) (h : up < un) :
    ∃ u : ℝ → ℝ, IsPoissonSolution a (abruptDoping un up) u ∧ StrictMono u
      ∧ (∀ x, u x ∈ Ioo up un) ∧ u 0 = junctionValue un up
      ∧ Tendsto u atTop (𝓝 un) ∧ Tendsto u atBot (𝓝 up)
      ∧ (∀ x, 0 ≤ x → deriv u x = √(2 * a * junctionEnergy un (u x)))
      ∧ (∀ x, x ≤ 0 → deriv u x = √(2 * a * junctionEnergy up (u x)))
      ∧ ∀ v, IsPoissonSolution a (abruptDoping un up) v → (∃ M, ∀ x, |v x| ≤ M) → v = u := by
  obtain ⟨u, mono, bounded, u0, top, bot, dR, dL⟩ := exists_glued ha h
  have diff : Differentiable ℝ u := fun x =>
    (le_total 0 x).elim (fun hx => (dR x hx).differentiableAt)
      fun hx => (dL x hx).differentiableAt
  have derivR : ∀ x, 0 ≤ x → deriv u x = √(2 * a * junctionEnergy un (u x)) :=
    fun x hx => (dR x hx).deriv
  have derivL : ∀ x, x ≤ 0 → deriv u x = √(2 * a * junctionEnergy up (u x)) :=
    fun x hx => (dL x hx).deriv
  have sol : IsPoissonSolution a (abruptDoping un up) u :=
    isPoissonSolution_of_deriv_eq ha h diff bounded u0 derivR derivL
  have absle : ∀ x, |u x| ≤ max |up| |un| := fun x =>
    abs_le_max_abs_abs (bounded x).1.le (bounded x).2.le
  exact ⟨u, sol, mono, bounded, u0, top, bot, derivR, derivL,
    fun v hv ⟨M, hM⟩ => hv.eq_of_bounded ha sol hM absle⟩

/-- The properties of the potential of an abrupt junction. -/
structure IsJunctionPotential (a un up : ℝ) (u : ℝ → ℝ) : Prop where
  /-- It rises from the `p` side to the `n` side. -/
  strictMono : StrictMono u
  /-- It lies between the two bulk values. -/
  mem_Ioo : ∀ x, u x ∈ Ioo up un
  /-- Its value at the junction. -/
  apply_zero : u 0 = junctionValue un up
  /-- It tends to the bulk value of the `n` side. -/
  tendsto_atTop : Tendsto u atTop (𝓝 un)
  /-- It tends to the bulk value of the `p` side. -/
  tendsto_atBot : Tendsto u atBot (𝓝 up)
  /-- The first integral on the `n` side: the field there. -/
  deriv_of_nonneg : ∀ x, 0 ≤ x → deriv u x = √(2 * a * junctionEnergy un (u x))
  /-- The first integral on the `p` side. -/
  deriv_of_nonpos : ∀ x, x ≤ 0 → deriv u x = √(2 * a * junctionEnergy up (u x))

/-- **Every bounded potential of the junction** has these properties: there is only one. -/
theorem IsPoissonSolution.isJunctionPotential (ha : 0 < a) (h : up < un) {u : ℝ → ℝ}
    (hu : IsPoissonSolution a (abruptDoping un up) u) (hb : ∃ M, ∀ x, |u x| ≤ M) :
    IsJunctionPotential a un up u := by
  obtain ⟨v, -, mono, mem, zero, top, bot, dR, dL, unique⟩ := existsUnique_abruptJunction ha h
  rw [unique u hu hb]
  exact ⟨mono, mem, zero, top, bot, dR, dL⟩

/-- **The voltage across the junction is the built-in voltage**: with the densities `N_d` of
donors on the right and `N_a` of acceptors on the left, the potential `φ = T u/e` of every bounded
solution differs between the two ends by `V_bi`. -/
theorem tendsto_abruptJunction_voltage (ha : 0 < a) (e T : ℝ) {ni Nd Na : ℝ} (hni : 0 < ni)
    (hNd : 0 < Nd) (hNa : 0 < Na) {u : ℝ → ℝ}
    (hu : IsPoissonSolution a
      (abruptDoping (arsinh (Nd / (2 * ni))) (arsinh (-Na / (2 * ni)))) u)
    (hb : ∃ M, ∀ x, |u x| ≤ M) :
    Tendsto (fun x => T / e * (u x - u (-x))) atTop (𝓝 (builtInVoltage e T ni Nd Na)) := by
  have lt : arsinh (-Na / (2 * ni)) < arsinh (Nd / (2 * ni)) :=
    arsinh_lt_arsinh.2 (div_lt_div_of_pos_right (by linarith) (by positivity))
  have P := hu.isJunctionPotential ha lt hb
  exact (P.tendsto_atTop.sub (P.tendsto_atBot.comp tendsto_neg_atTop_atBot)).const_mul (T / e)

end PhysicsMath.CondensedMatter.Semiconductors
