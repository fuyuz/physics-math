module

public import PhysicsMath.Elasticity.Rods.Buckling
public import PhysicsMath.Mathematics.PendulumProfile

/-!
# The bent rod above Euler's load

Above `P_c = π² B / (4 L²)` the equation `B θ'' + P sin θ = 0` of the elastica with `θ(0) = 0`,
`θ'(L) = 0` has a solution that is not zero: `θ = 2 arcsin (k sn(ω s, k))` with `ω = √(P/B)`,
where `k` is the sine of half the angle at the free end and is fixed by `K(k) = ω L`. It is the
same pendulum equation as for the transition of Fréedericksz (`DistortedState.lean`); its solution
is in `Mathematics/PendulumProfile.lean`.

## Physical assumptions
Those of `Buckling.lean`: the energy of the elastica.

## Main results
- `exists_bent_solution`

## Not covered
That this shape minimizes the energy, and shapes with several waves.

## References
- L. Euler, *Methodus inveniendi lineas curvas*, Additamentum I, De curvis elasticis (1744)
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §19, §21
-/

@[expose] public section

open Real Set PhysicsMath.Mathematics

namespace PhysicsMath.Elasticity.Rods

variable {B P L k q : ℝ}

/-- **The bent rod**: for `P > P_c` the equation of the elastica has a solution with `θ(0) = 0`
and `θ'(L) = 0` that is positive along the rod. -/
theorem exists_bent_solution (hB : 0 < B) (hL : 0 < L) (hP : eulerLoad B L < P) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ 2 θ ∧ θ 0 = 0 ∧ deriv θ L = 0
      ∧ (∀ s, B * deriv (deriv θ) s + P * sin (θ s) = 0) ∧ ∀ s ∈ Ioc 0 L, 0 < θ s := by
  have hP0 : 0 < P := lt_trans (by unfold eulerLoad; positivity) hP
  set q := √(P / B) with hq
  have hq0 : 0 < q := sqrt_pos.2 (div_pos hP0 hB)
  have hq2 : q ^ 2 = P / B := sq_sqrt (div_pos hP0 hB).le
  set M := q * L with hM
  have hMπ : π / 2 < M := by
    have h1 : (π / (2 * L)) ^ 2 < q ^ 2 := by
      have h2 : eulerLoad B L = B * (π / (2 * L)) ^ 2 := by
        unfold eulerLoad
        ring
      rw [hq2, lt_div_iff₀ hB, mul_comm, ← h2]
      exact hP
    have h3 := (lt_of_pow_lt_pow_left₀ 2 hq0.le h1)
    rw [div_lt_iff₀ (by positivity)] at h3
    rw [hM]
    linarith
  -- a modulus whose quarter period is `qL`
  obtain ⟨k, hk0, hk, hkM⟩ := exists_modulus_ellipticF_eq hMπ
  have h0 : jacobiAm k 0 = 0 := by
    simpa [ellipticF_zero] using jacobiAm_ellipticF hk 0
  have hL' : jacobiAm k (q * L) = π / 2 := by rw [← hM, ← hkM, jacobiAm_ellipticF hk]
  have hθ' : deriv (fun s => 2 * pendulumProfile k q s)
      = fun x => 2 * (k * q * cos (jacobiAm k (q * x))) :=
    funext fun x => ((hasDerivAt_pendulumProfile hk q x).const_mul 2).deriv
  refine ⟨fun s => 2 * pendulumProfile k q s,
    contDiff_const.mul (contDiff_pendulumProfile hk q), ?_, ?_, fun s => ?_, fun s hs => ?_⟩
  · simp [pendulumProfile, h0]
  · rw [hθ']
    simp [hL']
  · have h2 : deriv (deriv fun s => 2 * pendulumProfile k q s) s
        = 2 * deriv (deriv (pendulumProfile k q)) s := by
      rw [hθ', deriv_const_mul_field', deriv_pendulumProfile hk]
    rw [h2, deriv_deriv_pendulumProfile hk, sin_two_mul, hq2]
    field_simp
    ring
  · have h1 := strictMono_jacobiAm hk (mul_pos hq0 hs.1)
    have h2 := (strictMono_jacobiAm hk).monotone (mul_le_mul_of_nonneg_left hs.2 hq0.le)
    rw [h0] at h1
    rw [hL'] at h2
    refine mul_pos two_pos (arcsin_pos.2 (mul_pos hk0 (sin_pos_of_pos_of_lt_pi h1 ?_)))
    linarith [pi_pos]

end PhysicsMath.Elasticity.Rods
