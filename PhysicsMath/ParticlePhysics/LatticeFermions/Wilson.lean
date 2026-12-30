module

public import PhysicsMath.ParticlePhysics.LatticeFermions.Doubling
public import Mathlib.Algebra.Module.Rat

/-!
# Wilson fermions

The Wilson term adds to the naive lattice operator of `Doubling.lean` a momentum dependent mass,
`D_W(p) = m + (r/a) ∑_μ (1 - cos (a p_μ)) + D(p)`. For `m = 0` and `r ≠ 0` only `p = 0` is left
where the operator is singular. At the corner with `k` components `a p_μ = π` the mass is
`m + 2rk/a`, so the other species become infinitely heavy in the continuum limit. The price is
chiral symmetry: the term does not anticommute with `γ₅`.

## Physical assumptions
Free fermions on a hypercubic lattice with Wilson's action; this choice of action is an input.

## Main definitions
- `wilsonMass m r a p`
- `wilsonDirac γ m r a p`

## Main results
- `conjTranspose_wilsonDirac_mul`
- `singular_wilsonDirac_eq_zero`: **only one species is left**
- `wilsonMass_cornerMomentum`, `tendsto_wilsonMass_corner`
- `gammaFive_anticommutator_wilsonDirac`

## Not covered
The interacting theory and the additive renormalisation of the mass.

## References
- K. G. Wilson, *Confinement of quarks*, Phys. Rev. D **10**, 2445 (1974)
- L. H. Karsten, J. Smit, *Lattice fermions: Species doubling, chiral invariance and the triangle
  anomaly*, Nucl. Phys. B **183**, 103 (1981)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.LatticeFermions

open Matrix Complex Filter Topology
open scoped Real

variable {n : Type*} [Fintype n] [DecidableEq n] {D : ℕ} {γ : Fin D → Matrix n n ℂ}
  {m r a : ℝ}

/-- The momentum dependent mass `m + (r/a) ∑ (1 - cos (a p_μ))`. -/
noncomputable def wilsonMass (m r a : ℝ) (p : Fin D → ℝ) : ℝ :=
  m + r / a * ∑ μ, (1 - Real.cos (a * p μ))

/-- **The Wilson–Dirac operator** at the momentum `p`. -/
noncomputable def wilsonDirac (γ : Fin D → Matrix n n ℂ) (m r a : ℝ) (p : Fin D → ℝ) :
    Matrix n n ℂ :=
  (wilsonMass m r a p : ℂ) • 1 + naiveDirac γ a p

/-- `D_W† D_W = M(p)² + a⁻² ∑ sin² (a p_μ)`. -/
theorem conjTranspose_wilsonDirac_mul (h : IsEuclideanGamma γ) (m r a : ℝ) (p : Fin D → ℝ) :
    (wilsonDirac γ m r a p)ᴴ * wilsonDirac γ m r a p
      = ((wilsonMass m r a p ^ 2 + ∑ μ, (Real.sin (a * p μ) / a) ^ 2 : ℝ) : ℂ) • 1 := by
  have h1 := conjTranspose_naiveDirac_mul h a p
  have h2 : (naiveDirac γ a p)ᴴ = -naiveDirac γ a p := by
    rw [naiveDirac, conjTranspose_smul, conjTranspose_gammaSum h, RCLike.star_def, conj_I, neg_smul]
  rw [h2] at h1
  rw [wilsonDirac, conjTranspose_add, conjTranspose_smul, conjTranspose_one, h2, RCLike.star_def,
    conj_ofReal, add_mul, mul_add, mul_add, h1]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
  push_cast
  module

theorem isUnit_wilsonDirac_iff [Nonempty n] (h : IsEuclideanGamma γ) (ha : a ≠ 0)
    (p : Fin D → ℝ) :
    IsUnit (wilsonDirac γ m r a p)
      ↔ wilsonMass m r a p ≠ 0 ∨ ∃ μ, Real.sin (a * p μ) ≠ 0 := by
  have hs : 0 ≤ ∑ μ, (Real.sin (a * p μ) / a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz : wilsonMass m r a p ^ 2 + ∑ μ, (Real.sin (a * p μ) / a) ^ 2 = 0
      ↔ wilsonMass m r a p = 0 ∧ ∀ μ, Real.sin (a * p μ) = 0 := by
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) hs, sq_eq_zero_iff,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp [ha]
  have e := conjTranspose_wilsonDirac_mul h m r a p
  rw [ne_eq, ← not_forall_not]
  simp only [not_not]
  rw [← not_and_or, ← hz]
  constructor
  · intro hu h0
    rw [h0, ofReal_zero, zero_smul] at e
    exact (((isUnit_conjTranspose _).2 hu).mul hu).ne_zero e
  · intro h0
    refine (isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse
      (B := ((wilsonMass m r a p ^ 2 + ∑ μ, (Real.sin (a * p μ) / a) ^ 2 : ℝ) : ℂ)⁻¹
        • (wilsonDirac γ m r a p)ᴴ) ?_)
    rw [smul_mul_assoc, e, inv_smul_smul₀ (ofReal_ne_zero.2 h0)]

/-- **Only one species is left**: without bare mass and for `r ≠ 0` the Wilson operator is singular
in the zone `0 ≤ p_μ < 2π/a` at `p = 0` only. -/
theorem singular_wilsonDirac_eq_zero [Nonempty n] (h : IsEuclideanGamma γ) (ha : 0 < a)
    (hr : r ≠ 0) :
    {p : Fin D → ℝ | (∀ μ, p μ ∈ Set.Ico 0 (2 * π / a)) ∧ ¬IsUnit (wilsonDirac γ 0 r a p)}
      = {0} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isUnit_wilsonDirac_iff h ha.ne',
    not_or, not_not, not_exists]
  constructor
  · rintro ⟨hz, hm, -⟩
    rw [wilsonMass, zero_add, mul_eq_zero] at hm
    have hs := (Finset.sum_eq_zero_iff_of_nonneg
      (fun μ _ => sub_nonneg.2 (Real.cos_le_one (a * p μ)))).1
      (hm.resolve_left (div_ne_zero hr ha.ne'))
    funext μ
    have hc : Real.cos (a * p μ) = 1 := (sub_eq_zero.1 (hs μ (Finset.mem_univ μ))).symm
    have h1 : a * p μ < 2 * π := (lt_div_iff₀' ha).1 (hz μ).2
    have h0 : 0 ≤ a * p μ := mul_nonneg ha.le (hz μ).1
    have := (Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [Real.two_pi_pos]) h1).1 hc
    exact (mul_eq_zero.1 this).resolve_left ha.ne'
  · rintro rfl
    simp [wilsonMass, ha, Real.pi_pos]

/-- At the corner with `k` components `π` the mass is `m + 2rk/a`. -/
theorem wilsonMass_cornerMomentum (ha : a ≠ 0) (b : Fin D → Bool) :
    wilsonMass m r a (cornerMomentum a b)
      = m + 2 * r * (Finset.univ.filter fun μ => b μ = true).card / a := by
  have h : ∀ μ, 1 - Real.cos (a * cornerMomentum a b μ) = if b μ = true then 2 else 0 := by
    intro μ
    unfold cornerMomentum
    split_ifs
    · rw [mul_div_cancel₀ _ ha, Real.cos_pi]
      ring
    · rw [mul_zero, Real.cos_zero, sub_self]
  rw [wilsonMass, Finset.sum_congr rfl fun μ _ => h μ, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  ring

/-- **The doublers decouple**: their mass diverges in the continuum limit. -/
theorem tendsto_wilsonMass_corner (m : ℝ) (hr : 0 < r) {b : Fin D → Bool}
    (hb : ∃ μ, b μ = true) :
    Tendsto (fun a => wilsonMass m r a (cornerMomentum a b)) (𝓝[>] 0) atTop := by
  obtain ⟨μ, hμ⟩ := hb
  have hk : 0 < (Finset.univ.filter fun μ => b μ = true).card :=
    Finset.card_pos.2 ⟨μ, Finset.mem_filter.2 ⟨Finset.mem_univ μ, hμ⟩⟩
  have h : Tendsto (fun a : ℝ => m + 2 * r * (Finset.univ.filter fun μ => b μ = true).card * a⁻¹)
      (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_inv_nhdsGT_zero.const_mul_atTop
      (mul_pos (mul_pos two_pos hr) (Nat.cast_pos.2 hk)))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [wilsonMass_cornerMomentum (Set.mem_Ioi.1 ha).ne', div_eq_mul_inv]

/-! ### Chiral symmetry is broken -/

theorem gammaFive_anticomm {γ : Fin 4 → Matrix n n ℂ} (h : IsEuclideanGamma γ) (μ : Fin 4) :
    gammaFive γ * γ μ = -(γ μ * gammaFive γ) := by
  have swap : ∀ μ ν, μ ≠ ν → ∀ X, γ μ * (γ ν * X) = -(γ ν * (γ μ * X)) := by
    intro μ ν hμ X
    rw [← mul_assoc, h.anticomm μ ν hμ, neg_mul, mul_assoc]
  have sq : ∀ μ X, γ μ * (γ μ * X) = X := by
    intro μ X
    rw [← mul_assoc, h.mul_self, one_mul]
  have h30 := h.anticomm 3 0 (by decide)
  have h31 := h.anticomm 3 1 (by decide)
  have h32 := h.anticomm 3 2 (by decide)
  have s10 := swap 1 0 (by decide)
  have s20 := swap 2 0 (by decide)
  have s30 := swap 3 0 (by decide)
  have s21 := swap 2 1 (by decide)
  have s31 := swap 3 1 (by decide)
  have s32 := swap 3 2 (by decide)
  unfold gammaFive
  fin_cases μ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_assoc, h30, h31, h32,
      s10, s20, s30, s21, s31, s32, sq, h.mul_self, mul_neg, neg_neg, mul_one]

theorem isUnit_gammaFive {γ : Fin 4 → Matrix n n ℂ} (h : IsEuclideanGamma γ) :
    IsUnit (gammaFive γ) := by
  have hu : ∀ μ, IsUnit (γ μ) := fun μ => IsUnit.of_mul_eq_one _ (h.mul_self μ)
  exact (((hu 0).mul (hu 1)).mul (hu 2)).mul (hu 3)

/-- **The Wilson term breaks chiral symmetry**: `γ₅ D_W + D_W γ₅ = 2 M(p) γ₅`, which vanishes only
where the mass does. -/
theorem gammaFive_anticommutator_wilsonDirac {γ : Fin 4 → Matrix n n ℂ} (h : IsEuclideanGamma γ)
    (m r a : ℝ) (p : Fin 4 → ℝ) :
    gammaFive γ * wilsonDirac γ m r a p + wilsonDirac γ m r a p * gammaFive γ
      = ((2 * wilsonMass m r a p : ℝ) : ℂ) • gammaFive γ := by
  have hn : gammaFive γ * naiveDirac γ a p = -(naiveDirac γ a p * gammaFive γ) := by
    simp only [naiveDirac, gammaSum, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
      gammaFive_anticomm h, smul_neg, Finset.sum_neg_distrib]
  rw [wilsonDirac, mul_add, add_mul, hn, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  push_cast
  module

end PhysicsMath.ParticlePhysics.LatticeFermions
