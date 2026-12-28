module

public import PhysicsMath.Elasticity.FromLattice.Convergence

/-!
# A ring of masses and springs converges to the wave equation

`N` masses `m` on a ring of length one, with the spacing `a = 1/N`, joined to their neighbours by
springs `K`: `m u_j'' = K (u_{j+1} - 2 u_j + u_{j-1})`. With the density `ρ = m/a` and the modulus
`E = K a` held fixed this is `ρ u_j'' = E (u_{j+1} - 2 u_j + u_{j-1}) / a²`, and the solutions tend
to those of `ρ ∂_t² u = E ∂_x² u`.

## Physical assumptions
- None beyond the description of the chain; the equation of motion is Newton's second law.

## Main results
- `sqrt_chainEnergy_error_le`: for a periodic `C⁴` solution `U` of the wave equation with
  `|∂_x⁴ U| ≤ M`, the solution of the chain with the same initial data differs from `U` by at most
  `E M t a² / (12 √(2ρ))` in the discrete energy norm

## What is not covered
Nonlinear springs, dispersion at wavelengths comparable to `a`, temperature, defects and chains with
several masses in a period.

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §22
-/

@[expose] public section

open Set PhysicsMath.Mathematics
open scoped ContDiff

namespace PhysicsMath.Elasticity.FromLattice

variable {N : ℕ}

/-- **Newton's second law** for the ring of `N` masses with `ρ = m N` and `E = K / N`, with
displacements `u` and velocities `v`. -/
structure IsChainMotion (ρ E : ℝ) (u v : ℝ → ZMod N → ℝ) : Prop where
  hasDerivAt_displacement : ∀ t j, HasDerivAt (fun s => u s j) (v t j) t
  hasDerivAt_velocity : ∀ t j, HasDerivAt (fun s => v s j)
    (E * (N : ℝ) ^ 2 * (u t (j + 1) - 2 * u t j + u t (j - 1)) / ρ) t

/-- A `C⁴` solution of the wave equation `ρ ∂_t² U = E ∂_x² U` with period one in `x`. -/
structure IsPeriodicWave (ρ E : ℝ) (U : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 4 fun p : ℝ × ℝ => U p.1 p.2
  periodic : ∀ t x, U t (x + 1) = U t x
  eq : ∀ t x, ρ * iteratedDeriv 2 (fun s => U s x) t = E * iteratedDeriv 2 (U t) x

/-- The energy of the ring per length, `a ∑ (ρ/2 v_j² + E/2 ((u_{j+1} - u_j)/a)²)`. -/
noncomputable def chainEnergy [NeZero N] (ρ E : ℝ) (u v : ZMod N → ℝ) : ℝ :=
  (∑ j, (ρ / 2 * v j ^ 2 + E / 2 * ((N : ℝ) * (u (j + 1) - u j)) ^ 2)) / N

/-- The ring as a lattice in one dimension: springs to the right and to the left. -/
def chainSprings (E : ℝ) : Springs 1 Bool where
  bond b _ := if b then 1 else -1
  stiffness _ := E
  reverse := ⟨not, not, Bool.not_not, Bool.not_not⟩
  bond_reverse b := by
    funext i
    cases b <;> simp
  stiffness_reverse _ := rfl

/-- The integer bond vectors `±1`. -/
def chainStep (b : Bool) : Fin 1 → ℤ := fun _ => if b then 1 else -1

theorem chainSprings_bond (E : ℝ) (b : Bool) (j : Fin 1) :
    (chainSprings E).bond b j = chainStep b j := by
  cases b <;> simp [chainSprings, chainStep]

theorem chainSprings_coefficient (E : ℝ) (b : Bool) : (chainSprings E).coefficient b = E := by
  cases b <;> simp [chainSprings, Springs.coefficient]

theorem chainSprings_weight (E : ℝ) : (chainSprings E).weight = 2 * E := by
  simp [chainSprings, Springs.weight, two_mul]

theorem shift_chainStep_true (x : Site 1 N) : shift x (chainStep true) 0 = x 0 + 1 := by
  simp [shift, chainStep]

theorem shift_chainStep_false (x : Site 1 N) : shift x (chainStep false) 0 = x 0 - 1 := by
  simp [shift, chainStep, sub_eq_add_neg]

/-- The sum over the sites of the one-dimensional lattice is the sum over the ring. -/
theorem sum_site_one [NeZero N] (g : ZMod N → ℝ) : ∑ x : Site 1 N, g (x 0) = ∑ j, g j :=
  Equiv.sum_comp (Equiv.funUnique (Fin 1) (ZMod N)) g

/-- A motion of the ring is a motion of the one-dimensional lattice. -/
theorem IsChainMotion.isLatticeMotion {ρ E : ℝ} {u v : ℝ → ZMod N → ℝ}
    (h : IsChainMotion ρ E u v) :
    IsLatticeMotion (chainSprings E) chainStep ρ (fun t (x : Site 1 N) _ => u t (x 0))
      fun t x _ => v t (x 0) where
  hasDerivAt_displacement t x _ := h.hasDerivAt_displacement t (x 0)
  hasDerivAt_velocity t x i := by
    have e : latticeForce (chainSprings E) chainStep (fun (y : Site 1 N) _ => u t (y 0)) x i
        = E * (N : ℝ) ^ 2 * (u t (x 0 + 1) - 2 * u t (x 0) + u t (x 0 - 1)) := by
      simp only [latticeForce, stretch, Fintype.sum_bool, Fin.sum_univ_one,
        chainSprings_coefficient, shift_chainStep_true, shift_chainStep_false]
      simp [chainSprings]
      ring
    rw [e]
    exact h.hasDerivAt_velocity t (x 0)

theorem contDiff_wave {ρ E : ℝ} {U : ℝ → ℝ → ℝ} (hU : IsPeriodicWave ρ E U) (t : ℝ) :
    ContDiff ℝ 4 (U t) :=
  hU.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- The component along a bond of the displacement `y ↦ U t (y 0)`. -/
theorem chain_along (E : ℝ) (U : ℝ → ℝ → ℝ) (t : ℝ) (x : Fin 1 → ℝ) (b : Bool) :
    (chainSprings E).along (fun y _ => U t (y 0)) x b
      = fun s => (if b then 1 else -1) * U t (x 0 + (if b then 1 else -1) * s) := by
  funext s
  cases b <;> simp [Springs.along, chainSprings, mul_comm]

/-- A periodic wave is a solution of the continuum equation of the one-dimensional lattice. -/
theorem IsPeriodicWave.isContinuumSolution {ρ E : ℝ} {U : ℝ → ℝ → ℝ} (hU : IsPeriodicWave ρ E U) :
    IsContinuumSolution (chainSprings E) ρ fun t y _ => U t (y 0) where
  contDiff := contDiff_pi.2 fun _ => hU.contDiff.comp
    (contDiff_fst.prodMk ((contDiff_pi.1 (contDiff_id (E := Fin 1 → ℝ)) 0).comp contDiff_snd))
  periodic t x k := by
    funext _
    have h : Function.Periodic (U t) 1 := hU.periodic t
    simpa using h.int_mul (k 0) (x 0)
  eq t x i := by
    have h2 : ∀ c : ℝ, c = 1 ∨ c = -1 →
        iteratedDeriv 2 (fun s => c * U t (x 0 + c * s)) 0 = c * iteratedDeriv 2 (U t) (x 0) := by
      intro c hc
      have hg : ContDiff ℝ 2 fun z => U t (x 0 + z) :=
        ((contDiff_wave hU t).comp (contDiff_const.add contDiff_id)).of_le (by norm_num)
      have hsq : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hg c]
      simp only [hsq, one_mul, mul_zero, iteratedDeriv_comp_const_add, add_zero]
    have hop : (chainSprings E).elasticOperator (fun y _ => U t (y 0)) x i
        = E * iteratedDeriv 2 (U t) (x 0) := by
      simp only [Springs.elasticOperator, Fintype.sum_bool, chainSprings_coefficient, chain_along,
        ite_true, Bool.false_eq_true, ite_false]
      rw [h2 1 (Or.inl rfl), h2 (-1) (Or.inr rfl)]
      simp [chainSprings]
      ring
    rw [hop]
    exact hU.eq t (x 0)

theorem chainEnergy_eq [NeZero N] (ρ E : ℝ) (u v : ZMod N → ℝ) :
    latticeEnergy (chainSprings E) chainStep ρ (fun (x : Site 1 N) _ => u (x 0))
        (fun x _ => v (x 0))
      = chainEnergy ρ E u v := by
  have hshift : ∑ j : ZMod N, (u (j - 1) - u j) ^ 2 = ∑ j, (u (j + 1) - u j) ^ 2 := by
    refine (Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) fun j => (u (j - 1) - u j) ^ 2).symm.trans
      (Finset.sum_congr rfl fun j _ => ?_)
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    ring
  have h : ∀ x : Site 1 N, (ρ / 2 * ∑ _i : Fin 1, v (x 0) ^ 2
        + (N : ℝ) ^ 2 / 4 * ∑ b, (chainSprings E).coefficient b
          * stretch (chainSprings E) chainStep (fun (y : Site 1 N) _ => u (y 0)) b x ^ 2)
      = ρ / 2 * v (x 0) ^ 2 + (N : ℝ) ^ 2 * E / 4
          * ((u (x 0 + 1) - u (x 0)) ^ 2 + (u (x 0 - 1) - u (x 0)) ^ 2) := by
    intro x
    simp only [stretch, Fintype.sum_bool, Fin.sum_univ_one, chainSprings_coefficient,
      shift_chainStep_true, shift_chainStep_false]
    simp [chainSprings]
    ring
  rw [latticeEnergy, chainEnergy, pow_one]
  congr 1
  rw [Finset.sum_congr rfl fun x _ => h x,
    sum_site_one fun j => ρ / 2 * v j ^ 2
      + (N : ℝ) ^ 2 * E / 4 * ((u (j + 1) - u j) ^ 2 + (u (j - 1) - u j) ^ 2)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_pow, hshift]
  ring

/-- **The ring converges to the wave equation** with second order in the spacing `a = 1/N`: if `U`
is a periodic `C⁴` wave with `|∂_x⁴ U| ≤ M` for `0 ≤ t ≤ T`, then the motion of the ring with the
same initial data at the points `j/N` satisfies, in the discrete energy norm,
`‖u - U‖ ≤ E M t a² / (12 √(2ρ))`. -/
theorem sqrt_chainEnergy_error_le [NeZero N] {ρ E M T : ℝ} (hρ : 0 < ρ) (hE : 0 ≤ E)
    {U : ℝ → ℝ → ℝ} (hU : IsPeriodicWave ρ E U) {u v : ℝ → ZMod N → ℝ}
    (hu : IsChainMotion ρ E u v) (h0 : ∀ j, u 0 j = U 0 ((j.val : ℝ) / N))
    (h0' : ∀ j, v 0 j = deriv (fun s => U s ((j.val : ℝ) / N)) 0)
    (hM : ∀ t ∈ Icc 0 T, ∀ x, |iteratedDeriv 4 (U t) x| ≤ M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    √(chainEnergy ρ E (fun j => u t j - U t ((j.val : ℝ) / N))
        fun j => v t j - deriv (fun s => U s ((j.val : ℝ) / N)) t)
      ≤ E * M * t / (12 * √(2 * ρ)) * (1 / N) ^ 2 := by
  have h0u : (fun (x : Site 1 N) (_ : Fin 1) => u 0 (x 0))
      = sample (fun t y _ => U t (y 0)) 0 := by
    funext x i
    exact h0 (x 0)
  have h0v : (fun (x : Site 1 N) (_ : Fin 1) => v 0 (x 0))
      = sampleVelocity (fun t y _ => U t (y 0)) 0 := by
    funext x i
    exact h0' (x 0)
  have hbound : ∀ b, ∀ t ∈ Icc 0 T, ∀ x, |iteratedDeriv 4
      ((chainSprings E).along (fun y _ => U t (y 0)) x b) 0| ≤ M := by
    intro b s hs x
    have h4 : ∀ c : ℝ, c = 1 ∨ c = -1 →
        |iteratedDeriv 4 (fun r => c * U s (x 0 + c * r)) 0| ≤ M := by
      intro c hc
      have hg : ContDiff ℝ 4 fun z => U s (x 0 + z) :=
        (contDiff_wave hU s).comp (contDiff_const.add contDiff_id)
      have habs : |c| = 1 := by rcases hc with rfl | rfl <;> norm_num
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hg c]
      simp only [mul_zero, iteratedDeriv_comp_const_add, add_zero]
      rw [abs_mul, abs_mul, abs_pow, habs, one_pow, one_mul, one_mul]
      exact hM s hs (x 0)
    rw [chain_along]
    cases b
    · exact h4 (-1) (Or.inr rfl)
    · exact h4 1 (Or.inl rfl)
  have h := sqrt_latticeEnergy_error_le (N := N) (chainSprings_bond E) (fun _ => hE) hρ
    hU.isContinuumSolution hu.isLatticeMotion h0u h0v hbound ht
  rw [chainSprings_weight] at h
  have e := chainEnergy_eq (N := N) ρ E (fun j => u t j - U t ((j.val : ℝ) / N))
    fun j => v t j - deriv (fun s => U s ((j.val : ℝ) / N)) t
  rw [← e]
  refine h.trans_eq ?_
  have : √(2 * ρ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp
  ring

/-- The equations of motion of the ring have a solution for all initial data. -/
theorem exists_isChainMotion [NeZero N] (ρ E : ℝ) (u₀ v₀ : ZMod N → ℝ) :
    ∃ u v, IsChainMotion ρ E u v ∧ u 0 = u₀ ∧ v 0 = v₀ := by
  obtain ⟨u, v, h, hu, hv⟩ := exists_isLatticeMotion (S := chainSprings E) (n := chainStep) ρ
    (fun (x : Site 1 N) _ => u₀ (x 0)) fun x _ => v₀ (x 0)
  refine ⟨fun t j => u t (fun _ => j) 0, fun t j => v t (fun _ => j) 0, ⟨fun t j => ?_,
    fun t j => ?_⟩, ?_, ?_⟩
  · exact h.hasDerivAt_displacement t (fun _ => j) 0
  · have e : latticeForce (chainSprings E) chainStep (u t) (fun _ => j) 0
        = E * (N : ℝ) ^ 2 * (u t (fun _ => j + 1) 0 - 2 * u t (fun _ => j) 0
          + u t (fun _ => j - 1) 0) := by
      have hp : shift (fun _ => j : Site 1 N) (chainStep true) = fun _ => j + 1 := by
        funext i
        simp [shift, chainStep]
      have hm : shift (fun _ => j : Site 1 N) (chainStep false) = fun _ => j - 1 := by
        funext i
        simp [shift, chainStep, sub_eq_add_neg]
      simp only [latticeForce, stretch, Fintype.sum_bool, Fin.sum_univ_one,
        chainSprings_coefficient, hp, hm]
      simp [chainSprings]
      ring
    have hd := h.hasDerivAt_velocity t (fun _ => j) 0
    rwa [e] at hd
  · funext j
    change u 0 (fun _ => j) 0 = _
    rw [hu]
  · funext j
    change v 0 (fun _ => j) 0 = _
    rw [hv]

end PhysicsMath.Elasticity.FromLattice
