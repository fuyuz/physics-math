module

public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.Ring

/-!
# The exclusion process as a growing surface

For the exclusion process on a ring of `L` sites (`ExclusionProcesses/Ring.lean`) let the height
go up by one at an empty site and down by one at an occupied site, and subtract the mean slope
`1 - 2ρ`, `ρ = N/L`. In the stationary state the number of particles in `x` sites has the variance
`x (L - x)/(L - 1) ρ (1 - ρ)`. So the height difference over a distance `x ≪ L` has a variance
proportional to `x`: the roughness exponent is `1/2`, for all jump rates `p`, `q > 0`, as for the
surface of Edwards and Wilkinson. For `p ≠ q` the surface grows, and this model belongs to the class
of the equation of Kardar, Parisi and Zhang.

## Physical assumptions
Those of `ExclusionProcesses/Ring.lean`: a Markov jump process of particles that exclude each other.

## Main definitions
- `particlesIn s η`: the number of particles on the sites `s`
- `height η i x`: the height difference between the sites `i + x` and `i`

## Main results
- `meanOf_uniform_particlesIn`, `variance_particlesIn`
- `meanOf_height`, `variance_height`: **the variance `4ρ(1-ρ) x (L - x)/(L - 1)`** in every
  stationary distribution

## Not covered
The membership in the class of Kardar, Parisi and Zhang is a statement about the dynamics, with
the dynamic exponent `z = 3/2` and universal fluctuations; none of this is proved here. Neither is
Burgers' equation derived from the exclusion process.

## References
- M. Kardar, G. Parisi, Y.-C. Zhang, *Dynamic scaling of growing interfaces*, Phys. Rev. Lett.
  **56**, 889 (1986)
-/

@[expose] public section

open Finset
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.ExclusionProcesses
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.InterfaceGrowth

variable {L N : ℕ} [NeZero L] {p q : ℝ}

/-- The number of particles on the sites `s`. -/
def particlesIn (s : Finset (ZMod L)) (η : Sector L N) : ℝ :=
  ∑ i ∈ s, occupation η.1 i

/-- The probability that a site is occupied is the density `N/L`. -/
private theorem meanOf_uniform_occupation (hN : N ≤ L) (i : ZMod L) :
    meanOf (uniform L N) (fun η => occupation η.1 i) = N / L := by
  have := nonempty_sector hN
  have hC : (Fintype.card (Sector L N) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  -- All sites are equivalent.
  have hsite : ∀ j : ZMod L, ∑ η : Sector L N, occupation η.1 j
      = ∑ η : Sector L N, occupation η.1 i := fun j => by
    refine Fintype.sum_bijective (exchange i j) (exchange_involutive i j).bijective _ _
      fun η => ?_
    simp only [occupation, exchange, Function.comp_apply, Equiv.swap_apply_left]
  have htot : (L : ℝ) * ∑ η : Sector L N, occupation η.1 i
      = Fintype.card (Sector L N) * N := by
    have h : ∑ j : ZMod L, ∑ η : Sector L N, occupation η.1 j
        = ∑ _η : Sector L N, (N : ℝ) := by
      rw [sum_comm]
      exact sum_congr rfl fun η _ => by rw [sum_occupation, η.2]
    simpa only [hsite, sum_const, card_univ, ZMod.card, nsmul_eq_mul] using h
  have hmean : meanOf (uniform L N) (fun η => occupation η.1 i)
      = (Fintype.card (Sector L N) : ℝ)⁻¹ * ∑ η : Sector L N, occupation η.1 i := by
    rw [meanOf, mul_sum]
    exact sum_congr rfl fun η _ => by rw [uniform]
  rw [hmean, eq_div_iff hL, inv_mul_eq_div, div_mul_eq_mul_div, div_eq_iff hC]
  linear_combination htot

/-- The probability that two sites are both occupied. -/
private theorem meanOf_uniform_occupation_mul (hL : 2 ≤ L) (hN : N ≤ L) (i j : ZMod L) :
    meanOf (uniform L N) (fun η => occupation η.1 i * occupation η.1 j)
      = (N : ℝ) / L - if i = j then (0 : ℝ) else (N : ℝ) * (L - N) / (L * (L - 1)) := by
  split_ifs with h
  · subst h
    have hsq : (fun η : Sector L N => occupation η.1 i * occupation η.1 i)
        = fun η => occupation η.1 i := by
      funext η
      unfold occupation
      split_ifs <;> simp
    rw [hsq, meanOf_uniform_occupation hN, sub_zero]
  · rw [← meanOf_uniform_occupation hN i, ← mean_particle_hole hL hN h]
    simp only [meanOf, ← sum_sub_distrib]
    exact sum_congr rfl fun η _ => by ring

/-- The mean number of particles on `x` sites is `x N/L`. -/
theorem meanOf_uniform_particlesIn (hN : N ≤ L) (s : Finset (ZMod L)) :
    meanOf (uniform L N) (particlesIn s) = #s * (N / L) := by
  have h : meanOf (uniform L N) (particlesIn s)
      = ∑ i ∈ s, meanOf (uniform L N) (fun η => occupation η.1 i) := by
    simp only [meanOf, particlesIn, mul_sum]
    exact sum_comm
  simp only [h, meanOf_uniform_occupation hN, sum_const, nsmul_eq_mul]

/-- **The fluctuations of the number of particles** on `x` sites:
`x (L - x)/(L - 1) ρ (1 - ρ)`. On a ring of one site there are no fluctuations, and both sides
vanish. -/
theorem variance_particlesIn (hN : N ≤ L) (s : Finset (ZMod L)) :
    meanOf (uniform L N) (fun η => (particlesIn s η - #s * (N / L)) ^ 2)
      = #s * (L - #s) / (L - 1) * (N / L * (1 - N / L)) := by
  have hsum : ∑ η, uniform L N η = 1 := (isDistribution_uniform hN).2
  by_cases hL : 2 ≤ L
  swap
  · obtain rfl : L = 1 := by
      have := NeZero.ne L
      omega
    have h : ∀ η : Sector 1 N, particlesIn s η - #s * (N / (1 : ℕ)) = 0 := fun η => by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp [particlesIn]
      · obtain rfl : s = univ := eq_univ_of_forall fun i => by
          obtain ⟨j, hj⟩ := hs
          rwa [Subsingleton.elim i j]
        have htot := sum_occupation η.1
        rw [Fintype.sum_unique, η.2] at htot
        simp [particlesIn, htot]
    simp only [meanOf, h]
    simp
  have hsq : meanOf (uniform L N) (fun η => particlesIn s η ^ 2)
      = ∑ i ∈ s, ∑ j ∈ s,
        meanOf (uniform L N) (fun η => occupation η.1 i * occupation η.1 j) := by
    simp only [meanOf, particlesIn, sq, sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have hexpand : meanOf (uniform L N) (fun η => (particlesIn s η - #s * (N / L)) ^ 2)
      = meanOf (uniform L N) (fun η => particlesIn s η ^ 2)
        - 2 * (#s * (N / L)) * meanOf (uniform L N) (particlesIn s)
        + (#s * (N / L)) ^ 2 := by
    set c : ℝ := #s * (N / L)
    have h : ∀ η, uniform L N η * (particlesIn s η - c) ^ 2
        = uniform L N η * particlesIn s η ^ 2
          - 2 * c * (uniform L N η * particlesIn s η) + c ^ 2 * uniform L N η := fun η => by ring
    simp only [meanOf, h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, mul_one]
  have hcond : ∀ i ∈ s, ∑ j ∈ s,
      ((N : ℝ) / L - if i = j then (0 : ℝ) else (N : ℝ) * (L - N) / (L * (L - 1)))
        = #s * ((N : ℝ) / L - (N : ℝ) * (L - N) / (L * (L - 1)))
          + (N : ℝ) * (L - N) / (L * (L - 1)) := by
    intro i hi
    have h : ∀ j, ((N : ℝ) / L - if i = j then (0 : ℝ) else (N : ℝ) * (L - N) / (L * (L - 1)))
        = ((N : ℝ) / L - (N : ℝ) * (L - N) / (L * (L - 1)))
          + if i = j then (N : ℝ) * (L - N) / (L * (L - 1)) else 0 := fun j => by
      split_ifs <;> ring
    simp only [h, sum_add_distrib, sum_const, sum_ite_eq, ite_eq_left hi, nsmul_eq_mul]
  rw [hexpand, hsq, meanOf_uniform_particlesIn hN]
  simp only [meanOf_uniform_occupation_mul hL hN]
  rw [sum_congr rfl hcond, sum_const, nsmul_eq_mul]
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have : (L : ℝ) - 1 ≠ 0 := by linarith
  have : (L : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-! ### The height -/

/-- The height difference between the sites `i + x` and `i`: `+1` for each empty and `-1` for each
occupied site in between, minus the mean slope `1 - 2N/L`. -/
noncomputable def height (η : Sector L N) (i : ZMod L) (x : ℕ) : ℝ :=
  ∑ k ∈ range x, (1 - 2 * occupation η.1 (i + k) - (1 - 2 * (N / L)))

/-- The sites `i, i + 1, …, i + x - 1`. -/
private def sites (i : ZMod L) (x : ℕ) : Finset (ZMod L) :=
  (range x).image fun k : ℕ => i + (k : ZMod L)

omit [NeZero L] in
private theorem injOn_sites (i : ZMod L) {x : ℕ} (hx : x ≤ L) :
    Set.InjOn (fun k : ℕ => i + (k : ZMod L)) (range x) := by
  intro a ha b hb h
  rw [coe_range, Set.mem_Iio] at ha hb
  have h' := congrArg ZMod.val (add_left_cancel h)
  rwa [ZMod.val_natCast_of_lt (ha.trans_le hx), ZMod.val_natCast_of_lt (hb.trans_le hx)] at h'

omit [NeZero L] in
private theorem card_sites (i : ZMod L) {x : ℕ} (hx : x ≤ L) : #(sites i x) = x := by
  rw [sites, card_image_of_injOn (injOn_sites i hx), card_range]

private theorem height_eq (η : Sector L N) (i : ZMod L) {x : ℕ} (hx : x ≤ L) :
    height η i x = -2 * (particlesIn (sites i x) η - x * (N / L)) := by
  rw [height, particlesIn, sites, sum_image (injOn_sites i hx)]
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  ring

/-- **The mean height difference vanishes** in every stationary distribution (`p, q > 0`). -/
theorem meanOf_height (hp : 0 < p) (hq : 0 < q) (hN : N ≤ L) {P : Sector L N → ℝ}
    (hP : IsDistribution P) (hstat : IsStationaryDistribution (ringRates p q) P) (i : ZMod L)
    {x : ℕ} (hx : x ≤ L) : meanOf P (fun η => height η i x) = 0 := by
  rw [eq_uniform hp hq hN hP hstat]
  have h : meanOf (uniform L N) (fun η => height η i x)
      = -2 * (meanOf (uniform L N) (particlesIn (sites i x))
        - x * (N / L) * ∑ η, uniform L N η) := by
    simp only [meanOf, height_eq _ i hx, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun η _ => by ring
  rw [h, meanOf_uniform_particlesIn hN, card_sites i hx, (isDistribution_uniform hN).2,
    mul_one, sub_self, mul_zero]

/-- **The roughness of the surface**: in every stationary distribution (`p, q > 0`) the variance of
the height difference over `x` sites is `4ρ(1-ρ) x (L - x)/(L - 1)`. -/
theorem variance_height (hp : 0 < p) (hq : 0 < q) (hN : N ≤ L)
    {P : Sector L N → ℝ} (hP : IsDistribution P)
    (hstat : IsStationaryDistribution (ringRates p q) P) (i : ZMod L) {x : ℕ} (hx : x ≤ L) :
    meanOf P (fun η => height η i x ^ 2)
      = 4 * (N / L * (1 - N / L)) * (x * (L - x) / (L - 1)) := by
  rw [eq_uniform hp hq hN hP hstat]
  have h : meanOf (uniform L N) (fun η => height η i x ^ 2)
      = 4 * meanOf (uniform L N)
        (fun η => (particlesIn (sites i x) η - #(sites i x) * (N / L)) ^ 2) := by
    simp only [meanOf, height_eq _ i hx, card_sites i hx, mul_sum]
    exact sum_congr rfl fun η _ => by ring
  rw [h, variance_particlesIn hN, card_sites i hx]
  ring

end PhysicsMath.StatisticalMechanics.InterfaceGrowth
