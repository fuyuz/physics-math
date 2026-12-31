module

public import PhysicsMath.CondensedMatter.Semiconductors.FieldEffect.SubthresholdSwing
public import PhysicsMath.CondensedMatter.Semiconductors.Junctions.Abrupt

/-!
# The charge at the surface of a semiconductor

A semiconductor fills the half space `x ≥ 0`; its surface has the potential `u_s`, its interior the
potential `u_b` of the neutral bulk (`u = eφ/T` measured from the intrinsic level, p-type for
`u_b < 0`). With Boltzmann's carriers Poisson's equation is

`u'' = a (sinh u - sinh u_b)`, `a = 2n_i e²/(εT)`, `u(0) = u_s`.

It has exactly one bounded solution, which is monotone, tends to `u_b` and obeys
`½u'² = a G(u, u_b)`, `G = cosh u - cosh u_b - (u - u_b) sinh u_b`. The semiconductor holds the
charge `(εT/e) u'(0)` per area, and the gate the opposite one, `(εT/e) Q_s(u_s)` with
`Q_s = -u'(0) = ±√(2aG(u_s, u_b))`.

`Q_s` increases with `u_s`, so the limit of Boltzmann of `SubthresholdSwing.lean` applies. The
surface has as many electrons, `n_i e^{u_s}`, as the bulk has holes, `n_i e^{-u_b}`, exactly for
`u_s = -u_b`, the threshold of strong inversion. Far beyond it `Q_s ~ √a e^{u_s/2}`: the surface
potential grows only logarithmically with the charge.

## Physical assumptions
- Those of `Junctions/Poisson.lean`: Poisson's equation and Boltzmann's carriers in equilibrium
  with all dopants ionized; a flat surface without charges of its own: inputs.

## Main definitions
- `IsSurfacePotential`, `surfaceCharge`

## Main results
- `IsSurfacePotential.eq_of_bounded`, `exists_isSurfacePotential`: **one bounded solution**
- `IsSurfacePotential.deriv_surface`, `IsSurfacePotential.sq_deriv_surface`: the field at the
  surface, `u'(0) = -Q_s(u_s)` and `½u'(0)² = a G(u_s, u_b)`
- `monotone_surfaceCharge`, `le_gateVoltage_sub_of_surfaceCharge`
- `surface_electrons_eq_bulk_holes_iff`
- `tendsto_surfaceCharge_div_exp`, `tendsto_surfacePotential_sub_log`: **strong inversion**

## References
- C. T. Sah, *Characteristics of the metal-oxide-semiconductor transistors*, IEEE Trans. Electron
  Devices **11**, 324 (1964), doi 10.1109/T-ED.1964.15336
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real Set Filter PhysicsMath.Mathematics
open scoped Topology

/-- A potential `u` with the derivative `u'` of a semiconductor that fills `x ≥ 0`: Poisson's
equation with the bulk potential `u_b` and the potential `u_s` of the surface. -/
structure IsSurfacePotential (a ub us : ℝ) (u u' : ℝ → ℝ) : Prop where
  /-- `u'` is the derivative of the potential. -/
  hasDeriv : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' x) (Ici 0) x
  /-- Poisson's equation with Boltzmann's carriers. -/
  poisson : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt u' (a * (sinh (u x) - sinh ub)) (Ici 0) x
  /-- The surface. -/
  surface : u 0 = us

/-- `Q_s(u_s) = ±√(2aG(u_s, u_b))`, with the sign of `u_s - u_b`: the charge of the gate in units
of `εT/e`. -/
noncomputable def surfaceCharge (a ub us : ℝ) : ℝ :=
  if ub ≤ us then √(2 * a * junctionEnergy ub us) else -√(2 * a * junctionEnergy ub us)

variable {a ub us : ℝ} {u u' v v' : ℝ → ℝ}

/-- **At most one bounded potential.** -/
theorem IsSurfacePotential.eq_of_bounded (ha : 0 ≤ a) (hu : IsSurfacePotential a ub us u u')
    (hv : IsSurfacePotential a ub us v v') {M M' : ℝ} (hM : ∀ x ∈ Ici (0 : ℝ), |u x| ≤ M)
    (hM' : ∀ x ∈ Ici (0 : ℝ), |v x| ≤ M') {x : ℝ} (hx : 0 ≤ x) : u x = v x := by
  refine sub_eq_zero.1 (eq_zero_of_bounded_of_mul_nonneg_Ici (w := fun y => u y - v y)
    (w' := fun y => u' y - v' y) (g := fun y => a * (sinh (u y) - sinh (v y))) (M := M + M')
    (fun y hy => (hu.hasDeriv y hy).sub (hv.hasDeriv y hy))
    (fun y hy => ((hu.poisson y hy).sub (hv.poisson y hy)).congr_deriv (by ring))
    (fun y _ => ?_) (fun y hy => (abs_sub _ _).trans (add_le_add (hM y hy) (hM' y hy)))
    (by rw [hu.surface, hv.surface, sub_self]) hx)
  have mono : 0 ≤ (u y - v y) * (sinh (u y) - sinh (v y)) := by
    rcases le_total (u y) (v y) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h)
        (sub_nonpos.2 (sinh_le_sinh.2 h))
    · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (sinh_le_sinh.2 h))
  exact (mul_nonneg ha mono).trans_eq (by ring)

/-- `G` vanishes at least quadratically at `u_b`. -/
private theorem junctionEnergy_le_sq {lo y : ℝ} (hlo : lo ≤ y) (hy : y < ub) :
    junctionEnergy ub y ≤ cosh (max |lo| |ub|) * (ub - y) ^ 2 := by
  obtain ⟨c, hc, e1⟩ := exists_hasDerivAt_eq_slope (junctionEnergy ub)
    (fun t => sinh t - sinh ub) hy (continuous_junctionEnergy ub).continuousOn
    fun t _ => hasDerivAt_junctionEnergy ub t
  obtain ⟨c', hc', e2⟩ := exists_hasDerivAt_eq_slope sinh cosh hc.2
    continuous_sinh.continuousOn fun t _ => hasDerivAt_sinh t
  rw [junctionEnergy_self, eq_div_iff (sub_ne_zero.2 hy.ne')] at e1
  rw [eq_div_iff (sub_ne_zero.2 hc.2.ne')] at e2
  have bound : cosh c' ≤ cosh (max |lo| |ub|) := by
    rw [cosh_le_cosh, abs_of_nonneg (le_max_of_le_left (abs_nonneg lo))]
    refine abs_le.2 ⟨?_, hc'.2.le.trans (le_max_of_le_right (le_abs_self _))⟩
    exact (neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le lo).trans (hlo.trans (hc.1.le.trans hc'.1.le)))
  have eq : junctionEnergy ub y = cosh c' * ((ub - c) * (ub - y)) := by
    linear_combination e1 - (ub - y) * e2
  rw [eq, sq]
  exact mul_le_mul bound (mul_le_mul_of_nonneg_right (by linarith [hc.1])
    (sub_nonneg.2 hy.le)) (mul_nonneg (sub_nonneg.2 hc.2.le) (sub_nonneg.2 hy.le))
    (cosh_pos _).le

/-- The solution for a surface below the bulk potential: it rises to `u_b`. -/
private theorem exists_rising (ha : 0 < a) (h : us < ub) :
    ∃ u : ℝ → ℝ, IsSurfacePotential a ub us u (fun x => √(2 * a * junctionEnergy ub (u x)))
      ∧ StrictMonoOn u (Ici 0) ∧ (∀ x ∈ Ici (0 : ℝ), u x ∈ Ioo (us - 1) ub)
      ∧ Tendsto u atTop (𝓝 ub) := by
  set C := cosh (max |us - 1| |ub|) with hC
  have C0 : 0 < C := cosh_pos _
  obtain ⟨w, ε, ε0, w0, wd, wm, wl⟩ := exists_increasing_branch
    (F := fun u => √(2 * a * junctionEnergy ub u)) (lo := us - 1) (C := √(2 * a * C))
    (sub_one_lt us) h (sqrt_pos.2 (by positivity))
    (continuous_const.mul (continuous_junctionEnergy ub)).sqrt.continuousOn
    (fun y hy => sqrt_pos.2 (mul_pos (by positivity) (junctionEnergy_pos hy.2.ne)))
    fun y hy => by
      rw [show √(2 * a * C) * (ub - y) = √(2 * a * C * (ub - y) ^ 2) by
        rw [sqrt_mul' _ (sq_nonneg _), sqrt_sq (sub_nonneg.2 hy.2.le)], mul_assoc (2 * a)]
      exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (junctionEnergy_le_sq hy.1 hy.2)
        (by positivity))
  have mem : ∀ x ∈ Ici (0 : ℝ), -ε < x := fun x (hx : 0 ≤ x) => by linarith
  refine ⟨w, ⟨fun x hx => (wd x (mem x hx)).1.hasDerivWithinAt, fun x hx => ?_, w0⟩,
    wm.mono mem, fun x hx => (wd x (mem x hx)).2, wl⟩
  obtain ⟨d, m⟩ := wd x (mem x hx)
  have pos : 0 < 2 * a * junctionEnergy ub (w x) :=
    mul_pos (by positivity) (junctionEnergy_pos m.2.ne)
  have inner := (((hasDerivAt_junctionEnergy ub (w x)).comp x d).const_mul (2 * a)).sqrt pos.ne'
  refine (inner.congr_deriv ?_).hasDerivWithinAt
  have := (sqrt_pos.2 pos).ne'
  dsimp only [Function.comp_apply]
  field_simp

private theorem IsSurfacePotential.neg (h : IsSurfacePotential a ub us u u') :
    IsSurfacePotential a (-ub) (-us) (fun x => -u x) (fun x => -u' x) :=
  ⟨fun x hx => (h.hasDeriv x hx).neg, fun x hx => (h.poisson x hx).neg.congr_deriv (by
    rw [sinh_neg, sinh_neg]
    ring), congrArg Neg.neg h.surface⟩

/-- **The bounded potential exists** for every `u_s`. It tends to `u_b`, it is monotone, and at
every place `u' = -Q_s(u)`: the first integral `½u'² = a G(u, u_b)`. -/
theorem exists_isSurfacePotential (ha : 0 < a) (ub us : ℝ) :
    ∃ u u', IsSurfacePotential a ub us u u'
      ∧ (∃ M, ∀ x ∈ Ici (0 : ℝ), |u x| ≤ M) ∧ Tendsto u atTop (𝓝 ub)
      ∧ (∀ x ∈ Ici (0 : ℝ), u' x = -surfaceCharge a ub (u x))
      ∧ (us ≤ ub → MonotoneOn u (Ici 0)) ∧ (ub ≤ us → AntitoneOn u (Ici 0)) := by
  rcases lt_trichotomy us ub with h | h | h
  · obtain ⟨w, sol, mono, mem, lim⟩ := exists_rising ha h
    refine ⟨w, _, sol, ⟨_, fun x hx => abs_le_max_abs_abs (mem x hx).1.le (mem x hx).2.le⟩,
      lim, fun x hx => ?_, fun _ => mono.monotoneOn, fun h' => absurd h h'.not_gt⟩
    rw [surfaceCharge, ite_eq_right (not_le.2 (mem x hx).2), neg_neg]
  · subst h
    refine ⟨fun _ => us, fun _ => 0, ⟨fun x _ => hasDerivWithinAt_const _ _ _, fun x _ => ?_,
      rfl⟩, ⟨|us|, fun _ _ => le_rfl⟩, tendsto_const_nhds, fun x _ => ?_,
      fun _ => monotoneOn_const, fun _ => antitoneOn_const⟩
    · rw [sub_self, mul_zero]
      exact hasDerivWithinAt_const _ _ _
    · rw [surfaceCharge, ite_eq_left le_rfl, junctionEnergy_self, mul_zero, sqrt_zero, neg_zero]
  · obtain ⟨w, sol, mono, mem, lim⟩ := exists_rising (ub := -ub) (us := -us) ha (neg_lt_neg h)
    have sol' := sol.neg
    rw [neg_neg, neg_neg] at sol'
    refine ⟨fun x => -w x, _, sol', ?_, ?_, fun x hx => ?_, fun h' => absurd h h'.not_gt,
      fun _ => mono.monotoneOn.neg⟩
    · exact ⟨_, fun x hx => (abs_neg _).trans_le
        (abs_le_max_abs_abs (mem x hx).1.le (mem x hx).2.le)⟩
    · simpa using lim.neg
    · have above : ub < -w x := lt_neg_of_lt_neg (mem x hx).2
      have G : junctionEnergy ub (-w x) = junctionEnergy (-ub) (w x) := by
        rw [← junctionEnergy_neg (-ub), neg_neg]
      rw [surfaceCharge, ite_eq_left above.le, G]

/-- **The field at the surface**: every bounded potential has `u'(0) = -Q_s(u_s)`. -/
theorem IsSurfacePotential.deriv_surface (ha : 0 < a) (h : IsSurfacePotential a ub us u u')
    {M : ℝ} (hM : ∀ x ∈ Ici (0 : ℝ), |u x| ≤ M) : u' 0 = -surfaceCharge a ub us := by
  obtain ⟨w, w', sol, ⟨M', hM'⟩, -, first, -⟩ := exists_isSurfacePotential ha ub us
  have zero : (0 : ℝ) ∈ Ici (0 : ℝ) := self_mem_Ici
  have d1 := h.hasDeriv 0 zero
  have d2 := (sol.hasDeriv 0 zero).congr
    (fun x hx => h.eq_of_bounded ha.le sol hM hM' hx) (h.eq_of_bounded ha.le sol hM hM' le_rfl)
  rw [(uniqueDiffOn_Ici 0 0 zero).eq_deriv _ d1 d2, first 0 zero, sol.surface]

/-- **The first integral at the surface**: `½u'(0)² = a G(u_s, u_b)`. -/
theorem IsSurfacePotential.sq_deriv_surface (ha : 0 < a) (h : IsSurfacePotential a ub us u u')
    {M : ℝ} (hM : ∀ x ∈ Ici (0 : ℝ), |u x| ≤ M) :
    u' 0 ^ 2 / 2 = a * junctionEnergy ub us := by
  have G : 0 ≤ junctionEnergy ub us := by
    rcases eq_or_ne us ub with rfl | hne
    · rw [junctionEnergy_self]
    · exact (junctionEnergy_pos hne).le
  have sq : surfaceCharge a ub us ^ 2 = 2 * a * junctionEnergy ub us := by
    unfold surfaceCharge
    split_ifs <;> (try rw [neg_sq]) <;> exact sq_sqrt (mul_nonneg (by positivity) G)
  rw [h.deriv_surface ha hM, neg_sq, sq]
  ring

/-- `G` grows away from `u_b`. -/
private theorem monotoneOn_junctionEnergy (ub : ℝ) : MonotoneOn (junctionEnergy ub) (Ici ub) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => sinh u - sinh ub)
    (convex_Ici _) (continuous_junctionEnergy ub).continuousOn
    (fun x _ => (hasDerivAt_junctionEnergy ub x).hasDerivWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  exact sub_nonneg.2 (sinh_le_sinh.2 (le_of_lt hx))

/-- **The charge grows with the surface potential.** -/
theorem monotone_surfaceCharge (ha : 0 ≤ a) (ub : ℝ) : Monotone (surfaceCharge a ub) := by
  have up : MonotoneOn (surfaceCharge a ub) (Ici ub) := by
    intro x (hx : ub ≤ x) y (hy : ub ≤ y) hxy
    rw [surfaceCharge, surfaceCharge, ite_eq_left hx, ite_eq_left hy]
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (monotoneOn_junctionEnergy ub hx hy hxy) (by positivity))
  have down : MonotoneOn (surfaceCharge a ub) (Iic ub) := by
    have value : ∀ x ∈ Iic ub, surfaceCharge a ub x = -√(2 * a * junctionEnergy (-ub) (-x)) := by
      intro x (hx : x ≤ ub)
      rw [junctionEnergy_neg, surfaceCharge]
      split_ifs with h
      · rw [le_antisymm hx h, junctionEnergy_self, mul_zero, sqrt_zero, neg_zero]
      · rfl
    intro x hx y hy hxy
    rw [value x hx, value y hy]
    exact neg_le_neg (sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (monotoneOn_junctionEnergy (-ub) (neg_le_neg hy) (neg_le_neg hx) (neg_le_neg hxy))
      (by positivity)))
  exact down.Iic_union_Ici up

/-- **The limit of Boltzmann for this semiconductor**: with the gate charge `(εT/e) Q_s` at the
surface potential `ψ = T(u_s - u_b)/e`, the gate voltage rises at least as much as `ψ`. -/
theorem le_gateVoltage_sub_of_surfaceCharge {e T ϵ C ψ₁ ψ₂ : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (hT : 0 ≤ T) (hϵ : 0 ≤ ϵ) (hC : 0 ≤ C) (h : ψ₁ ≤ ψ₂) :
    ψ₂ - ψ₁ ≤ gateVoltage (fun ψ => ϵ * T / e * surfaceCharge a ub (ub + e * ψ / T)) C ψ₂
      - gateVoltage (fun ψ => ϵ * T / e * surfaceCharge a ub (ub + e * ψ / T)) C ψ₁ := by
  refine sub_le_gateVoltage_sub (fun x y hxy => mul_le_mul_of_nonneg_left ?_ (by positivity))
    hC h
  exact monotone_surfaceCharge ha ub (add_le_add_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy he) hT) _)

/-- **The threshold of strong inversion**: as many electrons at the surface as holes in the bulk
exactly for `u_s = -u_b`. -/
theorem surface_electrons_eq_bulk_holes_iff {ni : ℝ} (hni : ni ≠ 0) :
    ni * exp us = ni * exp (-ub) ↔ us = -ub := by
  rw [mul_right_inj' hni, exp_eq_exp]

/-- **Strong inversion**: `Q_s ~ √a e^{u_s/2}`. -/
theorem tendsto_surfaceCharge_div_exp (a ub : ℝ) :
    Tendsto (fun us => surfaceCharge a ub us / exp (us / 2)) atTop (𝓝 (√a)) := by
  have h0 := tendsto_exp_neg_atTop_nhds_zero
  have h1 : Tendsto (fun u : ℝ => u * exp (-u)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have lim : Tendsto (fun u => a * (1 + exp (-u) ^ 2
      - 2 * ((cosh ub - ub * sinh ub) * exp (-u) + sinh ub * (u * exp (-u))))) atTop
      (𝓝 (a * (1 + 0 ^ 2 - 2 * ((cosh ub - ub * sinh ub) * 0 + sinh ub * 0)))) :=
    (((h0.pow 2).const_add 1).sub (((h0.const_mul _).add (h1.const_mul _)).const_mul 2)).const_mul
      a
  have value : a * (1 + 0 ^ 2 - 2 * ((cosh ub - ub * sinh ub) * 0 + sinh ub * 0)) = a := by ring
  rw [value] at lim
  refine lim.sqrt.congr' ((eventually_ge_atTop ub).mono fun u hu => ?_)
  have half : exp (u / 2) = √(exp u) := exp_half u
  dsimp only
  rw [surfaceCharge, ite_eq_left hu, half, ← sqrt_div' _ (exp_pos u).le]
  congr 1
  have c : cosh u = (exp u + exp (-u)) / 2 := cosh_eq u
  rw [junctionEnergy, c, exp_neg]
  have := (exp_pos u).ne'
  field_simp
  ring

/-- **The surface potential grows only logarithmically with the charge**:
`u_s - 2 ln Q_s → -ln a`. -/
theorem tendsto_surfacePotential_sub_log (ha : 0 < a) (ub : ℝ) :
    Tendsto (fun us => us - 2 * log (surfaceCharge a ub us)) atTop (𝓝 (-log a)) := by
  have sa : 0 < √a := sqrt_pos.2 ha
  have h := tendsto_surfaceCharge_div_exp a ub
  have l := (h.log sa.ne').const_mul (-2)
  rw [log_sqrt ha.le, show -2 * (log a / 2) = -log a by ring] at l
  refine l.congr' ((h.eventually (eventually_gt_nhds sa)).mono fun u hu => ?_)
  have Q : surfaceCharge a ub u ≠ 0 := fun h0 => by
    rw [h0, zero_div] at hu
    exact lt_irrefl 0 hu
  rw [log_div Q (exp_pos _).ne', log_exp]
  ring

end PhysicsMath.CondensedMatter.Semiconductors
