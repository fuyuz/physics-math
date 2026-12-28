module

public import PhysicsMath.Elasticity.FromLattice.Lattice

/-!
# A periodic lattice converges to the elastic continuum

For a periodic `C⁴` solution `U` of the continuum equation `ρ ∂_t² U = ∑ C_ijkl ∂_j ∂_l U_k`, the
solution of the lattice of `Lattice.lean` with the same initial data at the sites differs from `U`
by at most a constant times `a²` in the discrete energy norm.

## Physical assumptions
- None beyond those of `Lattice.lean`.

## Main results
- `norm_latticeForceDensity_sub_le`: consistency of the force
- `sqrt_latticeEnergy_error_le`: the convergence theorem with an explicit constant
- `exists_bound_error`: the constant exists for every periodic `C⁴` solution
- `exists_isLatticeMotion`: the lattice problem has a solution for all initial data

## What is not covered
Nonlinear elasticity (the Cauchy–Born rule), temperature, defects, several atoms in a cell,
boundaries, and displacements that are not smooth on the scale of the whole body, such as waves with
a wavelength comparable to the spacing. Whether the continuum equation has a smooth periodic
solution for given initial data is not shown.

## References
- W. E, P. Ming, *Cauchy–Born rule and the stability of crystalline solids: dynamic problems*,
  Acta Math. Appl. Sin. **23** (2007) 529
-/

@[expose] public section

open Set PhysicsMath.Mathematics
open scoped ContDiff InnerProductSpace

namespace PhysicsMath.Elasticity.FromLattice

variable {d N : ℕ} {β : Type*} [Fintype β] {S : Springs d β} {n : β → Fin d → ℤ}

/-! ### Consistency -/

/-- At the sites the force of the lattice on a periodic field is the difference quotient of the
continuum. -/
theorem latticeForce_sample [NeZero N] (hn : ∀ b j, S.bond b j = n b j)
    {f : (Fin d → ℝ) → Fin d → ℝ} (hf : IsPeriodic f) (x : Site d N) (i : Fin d) :
    latticeForce S n (fun y => f (position y)) x i
      = S.latticeForceDensity (1 / N) f (position x) i := by
  have h : ∀ b, stretch S n (fun y => f (position y)) b x
      = S.along f (position x) b (1 / N) - S.along f (position x) b 0 := by
    intro b
    have e : (fun j => (n b j : ℝ)) = S.bond b := funext fun j => (hn b j).symm
    simp only [stretch, Springs.along, hf.apply_position_shift, e, zero_smul, add_zero,
      mul_sub, Finset.sum_sub_distrib]
  simp only [latticeForce, Springs.latticeForceDensity, h]
  rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]

/-- **Consistency**: the Euclidean length of the difference between the forces per volume of the
lattice and of the continuum is at most `M a² ∑(κ/|r|) / 24`. -/
theorem norm_latticeForceDensity_sub_le (hκ : ∀ b, 0 ≤ S.stiffness b)
    {f : (Fin d → ℝ) → Fin d → ℝ} (hf : ContDiff ℝ 4 f) (x : Fin d → ℝ) {M a : ℝ} (ha : a ≠ 0)
    (hM : ∀ b s, |iteratedDeriv 4 (S.along f x b) s| ≤ M) :
    ‖WithLp.toLp 2 fun i => S.latticeForceDensity a f x i - S.elasticOperator f x i‖
      ≤ M * a ^ 2 * S.weight / 24 := by
  set D : β → ℝ := fun b => (S.along f x b a + S.along f x b (-a) - 2 * S.along f x b 0) / a ^ 2
    - iteratedDeriv 2 (S.along f x b) 0 with hD
  have hDb : ∀ b, |D b| ≤ M * a ^ 2 / 12 := by
    intro b
    have h := abs_second_difference_sub_le (S.contDiff_along hf x b) (hM b) a
    have ha2 : 0 < a ^ 2 := by positivity
    have e : D b = (S.along f x b a + S.along f x b (-a) - 2 * S.along f x b 0
        - a ^ 2 * iteratedDeriv 2 (S.along f x b) 0) / a ^ 2 := by
      simp only [hD]
      field_simp
    rw [e, abs_div, abs_of_pos ha2, div_le_iff₀ ha2]
    exact h.trans_eq (by ring)
  have hsum : (WithLp.toLp 2 fun i => S.latticeForceDensity a f x i - S.elasticOperator f x i)
      = ∑ b, (S.coefficient b / 2 * D b) • WithLp.toLp 2 (S.bond b) := by
    refine PiLp.ext fun i => ?_
    change S.latticeForceDensity a f x i - S.elasticOperator f x i = _
    rw [WithLp.ofLp_sum, Finset.sum_apply, S.latticeForceDensity_eq_symm, Springs.elasticOperator,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hD]
    ring
  rw [hsum, Springs.weight, Finset.mul_sum, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  have hc := coefficient_nonneg hκ b
  have hr : ‖WithLp.toLp 2 (S.bond b)‖ = √(∑ i, S.bond b i ^ 2) := by
    simp [EuclideanSpace.norm_eq]
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hc zero_le_two), hr]
  have hw : S.coefficient b * √(∑ i, S.bond b i ^ 2)
      = S.stiffness b / √(∑ i, S.bond b i ^ 2) := by
    have h0 : 0 ≤ ∑ i, S.bond b i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Springs.coefficient]
    conv_lhs => arg 1; arg 2; rw [← Real.sq_sqrt h0]
    rcases eq_or_ne (√(∑ i, S.bond b i ^ 2)) 0 with h | h
    · simp [h]
    · field_simp
  calc S.coefficient b / 2 * |D b| * √(∑ i, S.bond b i ^ 2)
      ≤ S.coefficient b / 2 * (M * a ^ 2 / 12) * √(∑ i, S.bond b i ^ 2) := by
        gcongr
        exact hDb b
    _ = M * a ^ 2 * (S.stiffness b / √(∑ i, S.bond b i ^ 2)) / 24 := by
        rw [← hw]
        ring

/-! ### Convergence -/

variable {ρ T M : ℝ} {U : ℝ → (Fin d → ℝ) → Fin d → ℝ} {u v : ℝ → Site d N → Fin d → ℝ}

theorem IsContinuumSolution.contDiff_space (hU : IsContinuumSolution S ρ U) (t : ℝ) :
    ContDiff ℝ 4 (U t) :=
  hU.contDiff.comp (contDiff_const.prodMk contDiff_id)

theorem IsContinuumSolution.contDiff_time (hU : IsContinuumSolution S ρ U) (x : Fin d → ℝ)
    (i : Fin d) : ContDiff ℝ 4 fun s => U s x i :=
  contDiff_pi.1 (hU.contDiff.comp (contDiff_id.prodMk contDiff_const)) i

omit [Fintype β] in
/-- A bound for the fourth derivative of `U` along a bond bounds it along the whole line. -/
theorem abs_iteratedDeriv_along_le {f : (Fin d → ℝ) → Fin d → ℝ} {k : ℕ} {M : ℝ} (b : β)
    (hM : ∀ x, |iteratedDeriv k (S.along f x b) 0| ≤ M) (x : Fin d → ℝ) (s : ℝ) :
    |iteratedDeriv k (S.along f x b) s| ≤ M := by
  have e : S.along f (x + s • S.bond b) b = fun τ => S.along f x b (s + τ) := by
    funext τ
    simp only [Springs.along, add_smul, add_assoc]
  have h := hM (x + s • S.bond b)
  rw [e, iteratedDeriv_comp_const_add] at h
  simpa using h

/-- The error of the lattice solution, in the norm of the oscillator equation. -/
theorem sqrt_energy_error_le [NeZero N] (hn : ∀ b j, S.bond b j = n b j)
    (hκ : ∀ b, 0 ≤ S.stiffness b) (hρ : 0 < ρ) (hU : IsContinuumSolution S ρ U)
    (hu : IsLatticeMotion S n ρ u v) (h0 : u 0 = sample U 0) (h0' : v 0 = sampleVelocity U 0)
    (hM : ∀ b, ∀ t ∈ Icc 0 T, ∀ x, |iteratedDeriv 4 (S.along (U t) x b) 0| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    √(‖toVector (v t - sampleVelocity U t)‖ ^ 2
        + ⟪toVector (u t - sample U t),
          latticeOperator S n ρ (toVector (u t - sample U t))⟫_ℝ)
      ≤ √((N : ℝ) ^ d) * (M * (1 / N) ^ 2 * S.weight / 24 / ρ) * t ∧
    ‖toVector (u t - sample U t)‖
      ≤ √((N : ℝ) ^ d) * (M * (1 / N) ^ 2 * S.weight / 24 / ρ) * t ^ 2 / 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  set δ : ℝ := M * (1 / N) ^ 2 * S.weight / 24 / ρ with hδ
  set e : ℝ → EuclideanSpace ℝ (Site d N × Fin d) := fun s => toVector (u s - sample U s) with he
  set e' : ℝ → EuclideanSpace ℝ (Site d N × Fin d) :=
    fun s => toVector (v s - sampleVelocity U s) with he'
  set a : ℝ → Site d N → Fin d → ℝ := fun s x i =>
    latticeForce S n (u s) x i / ρ - iteratedDeriv 2 (fun r => U r (position x) i) s with ha
  have hvec : ∀ (f f' : ℝ → Site d N → Fin d → ℝ),
      (∀ s x i, HasDerivAt (fun r => f r x i) (f' s x i) s) →
      ∀ s, HasDerivAt (fun r => toVector (f r)) (toVector (f' s)) s := by
    intro f f' h s
    have hp : HasDerivAt (fun r => fun p : Site d N × Fin d => f r p.1 p.2)
        (fun p => f' s p.1 p.2) s := hasDerivAt_pi.2 fun p => h s p.1 p.2
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Site d N × Fin d =>
      ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hp
  have d1 : ∀ s, HasDerivAt e (e' s) s := by
    refine hvec (fun r => u r - sample U r) (fun r => v r - sampleVelocity U r) fun s x i => ?_
    exact (hu.hasDerivAt_displacement s x i).sub
      ((hU.contDiff_time (position x) i).differentiable (by norm_num) s).hasDerivAt
  have d2 : ∀ s, HasDerivAt e' (toVector (a s)) s := by
    refine hvec (fun r => v r - sampleVelocity U r) a fun s x i => ?_
    refine (hu.hasDerivAt_velocity s x i).sub ?_
    have h := (hU.contDiff_time (position x) i).differentiable_iteratedDeriv 1 (by norm_num) s
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [iteratedDeriv_one] at h
    exact h.hasDerivAt
  have hτ : ∀ s ∈ Icc 0 T, ‖toVector (a s) + latticeOperator S n ρ (e s)‖
      ≤ √((N : ℝ) ^ d) * δ := by
    intro s hs
    set τ : Site d N → Fin d → ℝ := fun x i =>
      (S.latticeForceDensity (1 / N) (U s) (position x) i
        - S.elasticOperator (U s) (position x) i) / ρ with hτdef
    have hsum : toVector (a s) + latticeOperator S n ρ (e s) = toVector τ := by
      have hlin : latticeForce S n (u s - sample U s)
          = latticeForce S n (u s) - latticeForce S n (sample U s) := by
        rw [sub_eq_add_neg, ← neg_one_smul ℝ (sample U s : Site d N → Fin d → ℝ),
          latticeForce_add, latticeForce_smul, neg_one_smul, ← sub_eq_add_neg]
      refine PiLp.ext fun p => ?_
      rw [he]
      simp only [latticeOperator_toVector, hlin]
      have hs' : latticeForce S n (sample U s) p.1 p.2
          = S.latticeForceDensity (1 / N) (U s) (position p.1) p.2 :=
        latticeForce_sample hn (hU.periodic s) p.1 p.2
      have heq := hU.eq s (position p.1) p.2
      simp only [toVector, PiLp.add_apply, PiLp.smul_apply, Pi.sub_apply, smul_eq_mul, ha, hτdef,
        hs', ← heq]
      field_simp
      ring
    have hsite : ∀ x, ∑ i, τ x i ^ 2 ≤ δ ^ 2 := by
      intro x
      have h := norm_latticeForceDensity_sub_le hκ (hU.contDiff_space s) (position x) (M := M)
        (a := 1 / N) (one_div_ne_zero hN)
        fun b r => abs_iteratedDeriv_along_le b (hM b s hs) (position x) r
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [EuclideanSpace.real_norm_sq_eq] at h2
      have e2 : ∑ i, τ x i ^ 2 = (∑ i, (S.latticeForceDensity (1 / N) (U s) (position x) i
          - S.elasticOperator (U s) (position x) i) ^ 2) / ρ ^ 2 := by
        simp only [hτdef, div_pow, Finset.sum_div]
      rw [e2, hδ, div_pow _ ρ]
      exact div_le_div_of_nonneg_right h2 (sq_nonneg ρ)
    rw [hsum, ← Real.sqrt_sq (norm_nonneg (toVector τ)), norm_toVector_sq]
    have hδ0 : 0 ≤ δ := by
      have hb : 0 ≤ M * (1 / (N : ℝ)) ^ 2 * S.weight / 24 := by
        have h := norm_latticeForceDensity_sub_le hκ (hU.contDiff_space s) (position (0 : Site d N))
          (M := M) (a := 1 / N) (one_div_ne_zero hN)
          fun b r => abs_iteratedDeriv_along_le b (hM b s hs) _ r
        exact (norm_nonneg _).trans h
      exact div_nonneg hb hρ.le
    rw [← Real.sqrt_sq hδ0, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun x _ => hsite x).trans_eq ?_)
    simp [ZMod.card]
  have e0 : e 0 = 0 := by
    simp only [he, h0, sub_self]
    rfl
  have e0' : e' 0 = 0 := by
    simp only [he', h0', sub_self]
    rfl
  have hsym := latticeOperator_symm (N := N) hn ρ
  have hpos := latticeOperator_nonneg (N := N) hn hκ hρ
  exact ⟨sqrt_energy_le hsym hpos d1 d2 hτ e0 e0' ht,
    norm_le_of_energy_estimate hsym hpos d1 d2 hτ e0 e0' ht⟩

/-- **The lattice converges to the elastic continuum**: the difference between the solution of the
lattice and the continuum solution with the same initial data, in the discrete energy norm, is at
most `M t ∑(κ/|r|) a² / (24 √(2ρ))` for `0 ≤ t ≤ T`, where `M` bounds the fourth derivatives of
`r_b · U` along the bonds and `a = 1/N`. -/
theorem sqrt_latticeEnergy_error_le [NeZero N] (hn : ∀ b j, S.bond b j = n b j)
    (hκ : ∀ b, 0 ≤ S.stiffness b) (hρ : 0 < ρ) (hU : IsContinuumSolution S ρ U)
    (hu : IsLatticeMotion S n ρ u v) (h0 : u 0 = sample U 0) (h0' : v 0 = sampleVelocity U 0)
    (hM : ∀ b, ∀ t ∈ Icc 0 T, ∀ x, |iteratedDeriv 4 (S.along (U t) x b) 0| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    √(latticeEnergy S n ρ (u t - sample U t) (v t - sampleVelocity U t))
      ≤ M * t * S.weight / (24 * √(2 * ρ)) * (1 / N) ^ 2 := by
  have h := (sqrt_energy_error_le hn hκ hρ hU hu h0 h0' hM ht).1
  have hNd : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) d
  have hc : √(ρ / 2 / (N : ℝ) ^ d) * √((N : ℝ) ^ d) = ρ / √(2 * ρ) := by
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hNd.ne',
      eq_div_iff (Real.sqrt_pos.2 (by positivity)).ne', ← Real.sqrt_mul (by positivity),
      show ρ / 2 * (2 * ρ) = ρ ^ 2 by ring, Real.sqrt_sq hρ.le]
  rw [latticeEnergy_eq hn hρ.ne', Real.sqrt_mul (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_assoc (√((N : ℝ) ^ d)), ← mul_assoc, hc]
  have : √(2 * ρ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

/-- The mean square of the error of the displacements. -/
theorem sqrt_mean_sq_error_le [NeZero N] (hn : ∀ b j, S.bond b j = n b j)
    (hκ : ∀ b, 0 ≤ S.stiffness b) (hρ : 0 < ρ) (hU : IsContinuumSolution S ρ U)
    (hu : IsLatticeMotion S n ρ u v) (h0 : u 0 = sample U 0) (h0' : v 0 = sampleVelocity U 0)
    (hM : ∀ b, ∀ t ∈ Icc 0 T, ∀ x, |iteratedDeriv 4 (S.along (U t) x b) 0| ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    √((∑ x, ∑ i, (u t x i - sample U t x i) ^ 2) / (N : ℝ) ^ d)
      ≤ M * t ^ 2 * S.weight / (48 * ρ) * (1 / N) ^ 2 := by
  have h := (sqrt_energy_error_le hn hκ hρ hU hu h0 h0' hM ht).2
  have hNd : (0 : ℝ) < √((N : ℝ) ^ d) :=
    Real.sqrt_pos.2 (pow_pos (Nat.cast_pos.2 (NeZero.pos N)) d)
  have e : √((∑ x, ∑ i, (u t x i - sample U t x i) ^ 2) / (N : ℝ) ^ d)
      = ‖toVector (u t - sample U t)‖ / √((N : ℝ) ^ d) := by
    rw [Real.sqrt_div' _ (by positivity), ← Real.sqrt_sq (norm_nonneg (toVector _)),
      norm_toVector_sq]
    rfl
  rw [e, div_le_iff₀ hNd]
  exact h.trans_eq (by ring)

/-- For a periodic `C⁴` solution the fourth derivatives along the bonds are bounded on every time
interval. -/
theorem exists_fourth_derivative_bound (hU : IsContinuumSolution S ρ U) (T : ℝ) :
    ∃ M, ∀ b, ∀ t ∈ Icc 0 T, ∀ x, |iteratedDeriv 4 (S.along (U t) x b) 0| ≤ M := by
  have hb : ∀ b, ∃ M, ∀ t ∈ Icc 0 T, ∀ x, |iteratedDeriv 4 (S.along (U t) x b) 0| ≤ M := by
    intro b
    set g : ℝ × (Fin d → ℝ) → ℝ := fun p => ∑ j, S.bond b j * U p.1 p.2 j with hg
    have hgc : ContDiff ℝ 4 g := ContDiff.sum fun j _ =>
      contDiff_const.mul (contDiff_pi.1 hU.contDiff j)
    set L : ℝ →L[ℝ] ℝ × (Fin d → ℝ) :=
      (0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).smulRight (S.bond b)) with hL
    have e : ∀ (t : ℝ) (x : Fin d → ℝ), iteratedDeriv 4 (S.along (U t) x b) 0
        = iteratedFDeriv ℝ 4 g (t, x) fun _ => (0, S.bond b) := by
      intro t x
      have h1 : S.along (U t) x b = (fun q => g ((t, x) + q)) ∘ L := by
        funext s
        simp [Springs.along, hg, hL]
      have h2 : ContDiff ℝ 4 fun q => g ((t, x) + q) := hgc.comp (contDiff_const.add contDiff_id)
      rw [iteratedDeriv_eq_iteratedFDeriv, h1, L.iteratedFDeriv_comp_right h2 0 le_rfl,
        ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left,
        map_zero, add_zero]
      congr 1
      funext i
      simp [hL]
    have hcont : Continuous fun p => iteratedFDeriv ℝ 4 g p fun _ => (0, S.bond b) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 => ℝ × (Fin d → ℝ)) ℝ
        fun _ => (0, S.bond b)).continuous.comp (hgc.continuous_iteratedFDeriv le_rfl)
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1))
      |>.exists_bound_of_continuousOn (s := Icc 0 T ×ˢ Icc (0 : Fin d → ℝ) 1) hcont.continuousOn)
    refine ⟨M, fun t ht x => ?_⟩
    -- reduce the position to the unit cube by periodicity
    set y : Fin d → ℝ := fun j => Int.fract (x j) with hy
    have hper : S.along (U t) x b = S.along (U t) y b := by
      funext s
      have e' : x + s • S.bond b = (y + s • S.bond b) + fun j => (⌊x j⌋ : ℝ) := by
        funext j
        simp only [hy, Pi.add_apply, Int.fract]
        ring
      have hp : U t ((y + s • S.bond b) + fun j => (⌊x j⌋ : ℝ)) = U t (y + s • S.bond b) :=
        hU.periodic t _ fun j => ⌊x j⌋
      simp only [Springs.along, e', hp]
    have hy1 : y ∈ Icc (0 : Fin d → ℝ) 1 :=
      ⟨fun j => Int.fract_nonneg _, fun j => (Int.fract_lt_one _).le⟩
    rw [hper, e t y, ← Real.norm_eq_abs]
    exact hM (t, y) ⟨ht, hy1⟩
  choose M hM using hb
  exact ⟨∑ b, |M b|, fun b t ht x => (hM b t ht x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun b => |M b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)))⟩

/-- **Convergence of second order**: for every periodic `C⁴` solution of the continuum equation and
every time `T` there is a constant `C` such that, for every `N`, the lattice solutions with the same
initial data differ from it by at most `C a²` on `[0, T]` in the discrete energy norm. -/
theorem exists_bound_error (hn : ∀ b j, S.bond b j = n b j) (hκ : ∀ b, 0 ≤ S.stiffness b)
    (hρ : 0 < ρ) (hU : IsContinuumSolution S ρ U) (T : ℝ) :
    ∃ C, ∀ (N : ℕ) [NeZero N] (u v : ℝ → Site d N → Fin d → ℝ), IsLatticeMotion S n ρ u v →
      u 0 = sample U 0 → v 0 = sampleVelocity U 0 → ∀ t ∈ Icc 0 T,
        √(latticeEnergy S n ρ (u t - sample U t) (v t - sampleVelocity U t))
          ≤ C * (1 / N) ^ 2 := by
  obtain ⟨M, hM⟩ := exists_fourth_derivative_bound hU T
  refine ⟨|M| * T * |S.weight| / (24 * √(2 * ρ)), fun N _ u v hu h0 h0' t ht => ?_⟩
  refine (sqrt_latticeEnergy_error_le hn hκ hρ hU hu h0 h0' (M := |M|)
    (fun b s hs x => (hM b s hs x).trans (le_abs_self M)) ht).trans ?_
  have hw : 0 ≤ S.weight :=
    Finset.sum_nonneg fun b _ => div_nonneg (hκ b) (Real.sqrt_nonneg _)
  have hT : 0 ≤ T := ht.1.trans ht.2
  rw [abs_of_nonneg hw]
  gcongr
  exact ht.2

/-- The equations of motion of the lattice have a solution for all initial data. -/
theorem exists_isLatticeMotion [NeZero N] (ρ : ℝ) (u₀ v₀ : Site d N → Fin d → ℝ) :
    ∃ u v, IsLatticeMotion S n ρ u v ∧ u 0 = u₀ ∧ v 0 = v₀ := by
  obtain ⟨e, e', h1, h2, h3, h4⟩ :=
    exists_oscillator_solution (latticeOperator S n ρ) (toVector u₀) (toVector v₀)
  have proj : ∀ (p : Site d N × Fin d) (f : ℝ → EuclideanSpace ℝ (Site d N × Fin d))
      (f' : EuclideanSpace ℝ (Site d N × Fin d)) (t : ℝ), HasDerivAt f f' t →
      HasDerivAt (fun s => f s p) (f' p) t := fun p f f' t h =>
    (PiLp.proj 2 (fun _ : Site d N × Fin d => ℝ) p).hasFDerivAt.comp_hasDerivAt t h
  refine ⟨fun t x i => e t (x, i), fun t x i => e' t (x, i), ⟨fun t x i => ?_, fun t x i => ?_⟩,
    ?_, ?_⟩
  · exact proj (x, i) e _ t (h1 t)
  · have h := proj (x, i) e' _ t (h2 t)
    have eq : (-latticeOperator S n ρ (e t)) (x, i)
        = latticeForce S n (fun x i => e t (x, i)) x i / ρ := by
      have : latticeOperator S n ρ (e t)
          = (-ρ⁻¹) • toVector (latticeForce S n fun x i => e t (x, i)) := rfl
      rw [this]
      simp [toVector, div_eq_inv_mul]
    rwa [eq] at h
  · funext x i
    change e 0 (x, i) = _
    rw [h3]
    rfl
  · funext x i
    change e' 0 (x, i) = _
    rw [h4]
    rfl

end PhysicsMath.Elasticity.FromLattice
