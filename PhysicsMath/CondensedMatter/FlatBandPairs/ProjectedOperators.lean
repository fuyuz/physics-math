module

public import PhysicsMath.QuantumFieldTheory.FermionicFock.Relations

/-!
# The operators of the electrons of a flat band

Electrons on a finite set of sites, of which only the states of one flat band are kept. Its
projection for spin up is `P`, for spin down `conj P` (time reversal). The projected operators are
`c̄_{i↑} = ∑ⱼ P i j c_{j↑}` and `c̄_{i↓} = ∑ⱼ conj (P i j) c_{j↓}`: the annihilation operators of
the states of the sites projected onto the band. The operator `η† = ∑ᵢ c̄†_{i↑} c̄†_{i↓}` creates
a pair, and `[n̄_{i↑} - n̄_{i↓}, η†] = 0` at every site.

## Physical assumptions
- Electrons are fermions: the canonical anticommutation relations `IsCAR` of
  `FermionicFock/Postulates.lean`. `FermionicFock/Space.lean` constructs such a representation.
- The band is flat and separated from the other bands by large gaps, which are projected out.

## Main definitions
- `spinUp φ`, `spinDown φ`: the states `φ ↑` and `conj φ ↓`
- `bandNumberUp`, `bandNumberDown`: `n̄_{i↑}`, `n̄_{i↓}`
- `squareHamiltonian`, `attractiveHamiltonian`, `bandParticleNumber`
- `etaBand`, `pairState m`: `η†` and `(η†)ᵐ Ω`

## Main results
- `annihilate_spinUp_site`, `annihilate_spinDown_site`: the projected operators
- `annihilate_up_eta`, `annihilate_down_eta`: `[c_{u}, η†]` for a state `u` of the band
- `commute_numberDiff_eta`: **`η†` commutes with `n̄_{i↑} - n̄_{i↓}`**

## References
- M. Tovmasyan, S. Peotta, P. Törmä, S. D. Huber, *Effective theory and emergent SU(2) symmetry in
  the flat bands of attractive Hubbard models*, Phys. Rev. B **94**, 245149 (2016)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.FlatBandPairs

open Matrix Finset ContinuousLinearMap
open PhysicsMath.QuantumFieldTheory.FermionicFock
open scoped InnerProductSpace ComplexConjugate

variable {Λ : Type*} [Fintype Λ] {U ν : ℝ}
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {a : EuclideanSpace ℂ (Λ × Fin 2) → (K →L[ℂ] K)} {P : Matrix Λ Λ ℂ} {Ω : K}

/-- The single-particle state with the wave function `φ` and spin up. -/
noncomputable def spinUp (φ : Λ → ℂ) : EuclideanSpace ℂ (Λ × Fin 2) :=
  WithLp.toLp 2 fun p => if p.2 = 0 then φ p.1 else 0

/-- The single-particle state with the wave function `conj φ` and spin down, the time reversal of
`spinUp φ`. -/
noncomputable def spinDown (φ : Λ → ℂ) : EuclideanSpace ℂ (Λ × Fin 2) :=
  WithLp.toLp 2 fun p => if p.2 = 1 then conj (φ p.1) else 0

/-- The projection of the state at the site `i` onto the band: the column `i` of `P`. -/
def siteState (P : Matrix Λ Λ ℂ) (i : Λ) : Λ → ℂ := fun j => P j i

/-! ### The single-particle states -/

private theorem inner_toLp (f g : Λ × Fin 2 → ℂ) :
    ⟪(WithLp.toLp 2 f : EuclideanSpace ℂ (Λ × Fin 2)), WithLp.toLp 2 g⟫_ℂ
      = ∑ j, (conj (f (j, 0)) * g (j, 0) + conj (f (j, 1)) * g (j, 1)) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fin.sum_univ_two, RCLike.inner_apply, mul_comm]

/-- The inner product of two spin-up states. -/
theorem inner_spinUp (x y : Λ → ℂ) : ⟪spinUp x, spinUp y⟫_ℂ = star x ⬝ᵥ y := by
  simp [spinUp, inner_toLp, dotProduct]

/-- The inner product of two spin-down states. -/
theorem inner_spinDown (x y : Λ → ℂ) : ⟪spinDown x, spinDown y⟫_ℂ = star y ⬝ᵥ x := by
  simp [spinDown, inner_toLp, dotProduct, mul_comm]

/-- States of opposite spin are orthogonal. -/
theorem inner_spinUp_spinDown (x y : Λ → ℂ) : ⟪spinUp x, spinDown y⟫_ℂ = 0 := by
  simp [spinUp, spinDown, inner_toLp]

private theorem inner_spinDown_spinUp (x y : Λ → ℂ) : ⟪spinDown x, spinUp y⟫_ℂ = 0 := by
  simp [spinUp, spinDown, inner_toLp]

omit [Fintype Λ] in
private theorem spinUp_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (x : ι → Λ → ℂ) :
    spinUp (∑ n ∈ s, c n • x n) = ∑ n ∈ s, c n • spinUp (x n) := by
  ext p
  simp only [spinUp, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Fintype Λ] in
private theorem spinDown_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (x : ι → Λ → ℂ) :
    spinDown (∑ n ∈ s, c n • x n) = ∑ n ∈ s, conj (c n) • spinDown (x n) := by
  ext p
  simp only [spinDown, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem sum_single_smul [DecidableEq Λ] (i : Λ) (M : Matrix Λ Λ ℂ) :
    siteState M i = ∑ j, M j i • (Pi.single j 1 : Λ → ℂ) := by
  funext l
  simp [siteState, Finset.sum_apply, Pi.single_apply]

/-- **The projected operator** `c̄_{i↑} = ∑ⱼ P i j c_{j↑}` is the annihilation operator of the
state of the site, projected onto the band. -/
theorem annihilate_spinUp_site [DecidableEq Λ] (h : IsCAR a) (hP : IsStarProjection P) (i : Λ) :
    a (spinUp (siteState P i)) = ∑ j, P i j • a (spinUp (Pi.single j 1)) := by
  have herm : P.IsHermitian := hP.isSelfAdjoint
  rw [sum_single_smul, spinUp_sum, ← h.toCLM_apply, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smulₛₗ, h.toCLM_apply, starRingEnd_apply, herm.apply i j]

/-- `c̄_{i↓} = ∑ⱼ conj (P i j) c_{j↓}`. -/
theorem annihilate_spinDown_site [DecidableEq Λ] (h : IsCAR a) (hP : IsStarProjection P) (i : Λ) :
    a (spinDown (siteState P i)) = ∑ j, conj (P i j) • a (spinDown (Pi.single j 1)) := by
  have herm : P.IsHermitian := hP.isSelfAdjoint
  rw [sum_single_smul, spinDown_sum, ← h.toCLM_apply, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smulₛₗ, h.toCLM_apply, starRingEnd_apply, starRingEnd_apply, starRingEnd_apply,
    star_star, herm.apply j i]

/-! ### The projection -/

/-- The states of the sites have the inner products `P i j`. -/
theorem dotProduct_siteState (hP : IsStarProjection P) (i j : Λ) :
    star (siteState P i) ⬝ᵥ siteState P j = P i j := by
  have herm : P.IsHermitian := hP.isSelfAdjoint
  have e : (P * P) i j = P i j := by rw [hP.isIdempotentElem.eq]
  rw [← e, Matrix.mul_apply]
  exact sum_congr rfl fun l _ => by
    rw [Pi.star_apply, siteState, siteState, herm.apply i l]

private theorem sum_smul_siteState (u : Λ → ℂ) : ∑ i, u i • siteState P i = P *ᵥ u := by
  funext l
  simp [siteState, mulVec, dotProduct, Finset.sum_apply, mul_comm]

private theorem dotProduct_siteState_left (hP : IsStarProjection P) {u : Λ → ℂ}
    (hu : P *ᵥ u = u) (i : Λ) : star (siteState P i) ⬝ᵥ u = u i := by
  have herm : P.IsHermitian := hP.isSelfAdjoint
  conv_rhs => rw [← hu]
  exact sum_congr rfl fun l _ => by rw [Pi.star_apply, siteState, herm.apply i l]

private theorem dotProduct_siteState_right (hP : IsStarProjection P) {u : Λ → ℂ}
    (hu : P *ᵥ u = u) (i : Λ) : star u ⬝ᵥ siteState P i = conj (u i) := by
  rw [← dotProduct_siteState_left hP hu i, starRingEnd_apply, star_dotProduct]

/-- The state of a site lies in the band. -/
theorem mulVec_siteState (hP : IsStarProjection P) (i : Λ) :
    P *ᵥ siteState P i = siteState P i := by
  funext j
  have e : (P * P) j i = P j i := by rw [hP.isIdempotentElem.eq]
  exact e

/-! ### Operators -/

variable (a) in
/-- `c†_{φ↑} c†_{conj φ' ↓}`, a pair of electrons. -/
noncomputable def pairOperator (φ ψ : Λ → ℂ) : K →L[ℂ] K :=
  star (a (spinUp φ)) * star (a (spinDown ψ))

variable (a P) in
/-- `n̄_{i↑} = c̄†_{i↑} c̄_{i↑}`. -/
noncomputable def bandNumberUp (i : Λ) : K →L[ℂ] K :=
  star (a (spinUp (siteState P i))) * a (spinUp (siteState P i))

variable (a P) in
/-- `n̄_{i↓} = c̄†_{i↓} c̄_{i↓}`. -/
noncomputable def bandNumberDown (i : Λ) : K →L[ℂ] K :=
  star (a (spinDown (siteState P i))) * a (spinDown (siteState P i))

variable (a P) in
/-- `H = (U/2) ∑ᵢ (n̄_{i↑} - n̄_{i↓})²`. -/
noncomputable def squareHamiltonian (U : ℝ) : K →L[ℂ] K :=
  ((U / 2 : ℝ) : ℂ) • ∑ i, (bandNumberUp a P i - bandNumberDown a P i)
    * (bandNumberUp a P i - bandNumberDown a P i)

variable (a P) in
/-- The projected attractive Hubbard model `-U ∑ᵢ n̄_{i↑} n̄_{i↓}`. -/
noncomputable def attractiveHamiltonian (U : ℝ) : K →L[ℂ] K :=
  -(U : ℂ) • ∑ i, bandNumberUp a P i * bandNumberDown a P i

variable (a P) in
/-- The number `N̄` of electrons in the band. -/
noncomputable def bandParticleNumber : K →L[ℂ] K :=
  ∑ i, (bandNumberUp a P i + bandNumberDown a P i)

variable (a P) in
/-- `η† = ∑ᵢ c̄†_{i↑} c̄†_{i↓}`. -/
noncomputable def etaBand : K →L[ℂ] K :=
  ∑ i, pairOperator a (siteState P i) (siteState P i)

variable (a P Ω) in
/-- The state `(η†)ᵐ Ω` of `m` pairs. -/
noncomputable def pairState (m : ℕ) : K := (etaBand a P ^ m) Ω

/-! ### The anticommutation relations -/

variable (h : IsCAR a)
include h

/-- `a(f) a(g)† = ⟪f, g⟫ - a(g)† a(f)`. -/
theorem annihilate_mul_create (f g : EuclideanSpace ℂ (Λ × Fin 2)) :
    a f * star (a g) = ⟪f, g⟫_ℂ • 1 - star (a g) * a f :=
  eq_sub_of_add_eq (h.anticomm_star f g)

private theorem mul_swap (f g : EuclideanSpace ℂ (Λ × Fin 2)) : a f * a g = -(a g * a f) :=
  eq_neg_of_add_eq_zero_left (h.anticomm f g)

/-- Creation operators anticommute. -/
theorem create_anticomm (f g : EuclideanSpace ℂ (Λ × Fin 2)) :
    star (a f) * star (a g) = -(star (a g) * star (a f)) :=
  eq_neg_of_add_eq_zero_left (h.anticomm_star_star f g)

/-- A creation operator commutes with a pair. -/
private theorem commute_star_pair (f : EuclideanSpace ℂ (Λ × Fin 2)) (φ ψ : Λ → ℂ) :
    Commute (star (a f)) (pairOperator a φ ψ) := by
  change star (a f) * (star (a (spinUp φ)) * star (a (spinDown ψ)))
    = star (a (spinUp φ)) * star (a (spinDown ψ)) * star (a f)
  rw [← mul_assoc, create_anticomm h f, neg_mul, mul_assoc,
    create_anticomm h f, mul_neg, neg_neg, mul_assoc]

/-- A creation operator commutes with `η†`. -/
theorem commute_star_eta (f : EuclideanSpace ℂ (Λ × Fin 2)) :
    Commute (star (a f)) (etaBand a P) :=
  Commute.sum_right _ _ _ fun _ _ => commute_star_pair h f _ _

/-- A pair commutes with `η†`. -/
theorem commute_pair_eta (φ ψ : Λ → ℂ) :
    Commute (pairOperator a φ ψ) (etaBand a P) :=
  (commute_star_eta h _).mul_left (commute_star_eta h _)

/-- `c_{u↑}` through a pair. -/
theorem annihilate_up_pair (x φ ψ : Λ → ℂ) :
    a (spinUp x) * pairOperator a φ ψ
      = pairOperator a φ ψ * a (spinUp x) + (star x ⬝ᵥ φ) • star (a (spinDown ψ)) := by
  have e : a (spinUp x) * star (a (spinDown ψ)) = -(star (a (spinDown ψ)) * a (spinUp x)) := by
    rw [annihilate_mul_create h, inner_spinUp_spinDown, zero_smul, zero_sub]
  rw [pairOperator, ← mul_assoc, annihilate_mul_create h, inner_spinUp, sub_mul, smul_one_mul,
    mul_assoc, e, mul_neg, sub_neg_eq_add, ← mul_assoc, add_comm]

/-- `c_{v↓}` through a pair. -/
theorem annihilate_down_pair (y φ ψ : Λ → ℂ) :
    a (spinDown y) * pairOperator a φ ψ
      = pairOperator a φ ψ * a (spinDown y) - (star ψ ⬝ᵥ y) • star (a (spinUp φ)) := by
  have e : a (spinDown y) * star (a (spinUp φ)) = -(star (a (spinUp φ)) * a (spinDown y)) := by
    rw [annihilate_mul_create h, inner_spinDown_spinUp, zero_smul, zero_sub]
  rw [pairOperator, ← mul_assoc, e, neg_mul, mul_assoc, annihilate_mul_create h, inner_spinDown,
    mul_sub, mul_smul_one, ← mul_assoc, neg_sub]

variable (hP : IsStarProjection P)
include hP

/-- `[c_{u↑}, η†] = c†_{conj u ↓}` for a state `u` of the band. -/
theorem annihilate_up_eta {u : Λ → ℂ} (hu : P *ᵥ u = u) :
    a (spinUp u) * etaBand a P
      = etaBand a P * a (spinUp u) + star (a (spinDown u)) := by
  have sum : ∑ i, (star u ⬝ᵥ siteState P i) • star (a (spinDown (siteState P i)))
      = star (a (spinDown u)) := by
    have e : spinDown u = ∑ i, conj (u i) • spinDown (siteState P i) := by
      conv_lhs => rw [← hu, ← sum_smul_siteState]
      rw [spinDown_sum]
    rw [e, ← h.toCLM_apply, map_sum, star_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smulₛₗ, h.toCLM_apply, star_smul, dotProduct_siteState_right hP hu]
    simp only [starRingEnd_apply, star_star]
  rw [etaBand, mul_sum, sum_mul, ← sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => annihilate_up_pair h _ _ _

/-- `[c_{conj v ↓}, η†] = -c†_{v↑}` for a state `v` of the band. -/
theorem annihilate_down_eta {v : Λ → ℂ} (hv : P *ᵥ v = v) :
    a (spinDown v) * etaBand a P
      = etaBand a P * a (spinDown v) - star (a (spinUp v)) := by
  have sum : ∑ i, (star (siteState P i) ⬝ᵥ v) • star (a (spinUp (siteState P i)))
      = star (a (spinUp v)) := by
    have e : spinUp v = ∑ i, v i • spinUp (siteState P i) := by
      conv_lhs => rw [← hv, ← sum_smul_siteState]
      rw [spinUp_sum]
    rw [e, ← h.toCLM_apply, map_sum, star_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smulₛₗ, h.toCLM_apply, star_smul, dotProduct_siteState_left hP hv,
      starRingEnd_apply, star_star]
  rw [etaBand, mul_sum, sum_mul, ← sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => annihilate_down_pair h _ _ _

/-! ### The commutators with the numbers of electrons -/

omit [Fintype Λ] h hP in
private theorem number_commutator (f : EuclideanSpace ℂ (Λ × Fin 2)) {X : K →L[ℂ] K}
    {g : EuclideanSpace ℂ (Λ × Fin 2)} (hX : a f * X = X * a f + star (a g))
    (hc : Commute (star (a f)) X) :
    star (a f) * a f * X = X * (star (a f) * a f) + star (a f) * star (a g) := by
  rw [mul_assoc, hX, mul_add, ← mul_assoc, hc.eq, mul_assoc]

/-- `[n̄_{i↑}, η†] = c̄†_{i↑} c̄†_{i↓}`. -/
theorem bandNumberUp_eta (i : Λ) :
    bandNumberUp a P i * etaBand a P
      = etaBand a P * bandNumberUp a P i
        + pairOperator a (siteState P i) (siteState P i) :=
  number_commutator _ (annihilate_up_eta h hP (mulVec_siteState hP i)) (commute_star_eta h _)

/-- `[n̄_{i↓}, η†] = c̄†_{i↑} c̄†_{i↓}`, the same. -/
theorem bandNumberDown_eta (i : Λ) :
    bandNumberDown a P i * etaBand a P
      = etaBand a P * bandNumberDown a P i
        + pairOperator a (siteState P i) (siteState P i) := by
  have e := annihilate_down_eta h hP (mulVec_siteState hP i)
  rw [bandNumberDown, mul_assoc, e, mul_sub, ← mul_assoc, (commute_star_eta h _).eq, mul_assoc,
    pairOperator, create_anticomm h (spinUp _), sub_eq_add_neg]

/-- **`η†` commutes with `n̄_{i↑} - n̄_{i↓}` at every site.** -/
theorem commute_numberDiff_eta (i : Λ) :
    Commute (bandNumberUp a P i - bandNumberDown a P i) (etaBand a P) := by
  change (_ - _) * _ = _ * (_ - _)
  rw [sub_mul, mul_sub, bandNumberUp_eta h hP, bandNumberDown_eta h hP, add_sub_add_right_eq_sub]

omit h hP in
/-- One more pair. -/
theorem pairState_succ (m : ℕ) :
    pairState a P Ω (m + 1) = etaBand a P (pairState a P Ω m) := by
  rw [pairState, pow_succ', mul_apply_eq_comp, ← pairState]

end PhysicsMath.CondensedMatter.FlatBandPairs
