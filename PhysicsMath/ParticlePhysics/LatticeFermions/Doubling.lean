module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Set.Card

/-!
# The doubling of lattice fermions

The naive discretisation of the Dirac operator on a hypercubic lattice of spacing `a` is, at the
momentum `p`, `D(p) = (i/a) ∑_μ γ_μ sin (a p_μ)`, with Euclidean gamma matrices
`γ_μ γ_ν + γ_ν γ_μ = 2 δ_μν`. It fails to be invertible not only at `p = 0`, but at all the `2^D`
momenta of the zone with `a p_μ ∈ {0, π}`. Around the corner with `cos (a p_μ) = s_μ = ±1`,
`D(p + q)` is the operator of the matrices `s_μ γ_μ`, which tends to `i ∑ s_μ γ_μ q_μ` with an
error of order `a² |q|³`. In four dimensions these matrices have `γ₅' = (∏ s_μ) γ₅`: there are
**eight species of each chirality**, the lattice form of the theorem of Nielsen and Ninomiya.

## Physical assumptions
Free fermions on a hypercubic lattice with the symmetric difference in place of the derivative;
this choice of action is an input.

## Main definitions
- `IsEuclideanGamma γ`
- `naiveDirac γ a p`
- `cornerMomentum a b`

## Main results
- `naiveDirac_mul_self`
- `isUnit_naiveDirac_iff`, `ncard_singular_momenta`: **`2^D` species**
- `naiveDirac_cornerMomentum_add`, `abs_sin_div_sub_le`
- `gammaFive_corner`, `card_corners_even`, `card_corners_odd`: eight of each chirality

## Not covered
The Nielsen–Ninomiya theorem for general lattice actions; staggered and domain wall fermions.

## References
- L. H. Karsten, J. Smit, *Lattice fermions: Species doubling, chiral invariance and the triangle
  anomaly*, Nucl. Phys. B **183**, 103 (1981)
- H. B. Nielsen, M. Ninomiya, *A no-go theorem for regularizing chiral fermions*, Phys. Lett. B
  **105**, 219 (1981)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.LatticeFermions

open Matrix Complex
open scoped Real

variable {n : Type*} [Fintype n] [DecidableEq n] {D : ℕ}

/-- **Euclidean gamma matrices**: `γ_μ γ_ν + γ_ν γ_μ = 2 δ_μν`. -/
structure IsEuclideanGamma (γ : Fin D → Matrix n n ℂ) : Prop where
  /-- `γ_μ² = 1`. -/
  mul_self : ∀ μ, γ μ * γ μ = 1
  /-- Different matrices anticommute. -/
  anticomm : ∀ μ ν, μ ≠ ν → γ μ * γ ν = -(γ ν * γ μ)
  /-- The matrices are Hermitian. -/
  isHermitian : ∀ μ, (γ μ).IsHermitian

/-- `∑ γ_μ c_μ`. -/
def gammaSum (γ : Fin D → Matrix n n ℂ) (c : Fin D → ℝ) : Matrix n n ℂ := ∑ μ, (c μ : ℂ) • γ μ

/-- **The naive lattice Dirac operator** `(i/a) ∑ γ_μ sin (a p_μ)` at the momentum `p`. -/
noncomputable def naiveDirac (γ : Fin D → Matrix n n ℂ) (a : ℝ) (p : Fin D → ℝ) :
    Matrix n n ℂ :=
  I • gammaSum γ fun μ => Real.sin (a * p μ) / a

variable {γ : Fin D → Matrix n n ℂ} {a : ℝ}

theorem gammaSum_mul_self (h : IsEuclideanGamma γ) (c : Fin D → ℝ) :
    gammaSum γ c * gammaSum γ c = ((∑ μ, c μ ^ 2 : ℝ) : ℂ) • 1 := by
  have key : gammaSum γ c * gammaSum γ c + gammaSum γ c * gammaSum γ c
      = ((∑ μ, c μ ^ 2 : ℝ) : ℂ) • 1 + ((∑ μ, c μ ^ 2 : ℝ) : ℂ) • 1 := by
    have e : gammaSum γ c * gammaSum γ c = ∑ μ, ∑ ν, ((c μ : ℂ) * c ν) • (γ μ * γ ν) := by
      simp only [gammaSum, Finset.sum_mul_sum, smul_mul_smul_comm]
    have e' : gammaSum γ c * gammaSum γ c = ∑ μ, ∑ ν, ((c μ : ℂ) * c ν) • (γ ν * γ μ) := by
      rw [e, Finset.sum_comm]
      simp only [mul_comm]
    have hab : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then (1 : Matrix n n ℂ) + 1 else 0 := by
      intro μ ν
      split_ifs with hμ
      · rw [hμ, h.mul_self]
      · rw [h.anticomm μ ν hμ, neg_add_cancel]
    conv_lhs => arg 1; rw [e]
    conv_lhs => arg 2; rw [e']
    simp only [← Finset.sum_add_distrib, ← smul_add, hab, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    push_cast
    simp only [Finset.sum_smul, smul_add, Finset.sum_add_distrib, pow_two]
  rw [← two_smul ℂ, ← two_smul ℂ (((∑ μ, c μ ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ))] at key
  exact smul_right_injective _ two_ne_zero key

theorem conjTranspose_gammaSum (h : IsEuclideanGamma γ) (c : Fin D → ℝ) :
    (gammaSum γ c)ᴴ = gammaSum γ c := by
  simp only [gammaSum, conjTranspose_sum, conjTranspose_smul, (h.isHermitian _).eq, RCLike.star_def,
    conj_ofReal]

/-- `D(p)† D(p) = a⁻² ∑ sin² (a p_μ)`. -/
theorem conjTranspose_naiveDirac_mul (h : IsEuclideanGamma γ) (a : ℝ) (p : Fin D → ℝ) :
    (naiveDirac γ a p)ᴴ * naiveDirac γ a p
      = ((∑ μ, (Real.sin (a * p μ) / a) ^ 2 : ℝ) : ℂ) • 1 := by
  rw [naiveDirac, conjTranspose_smul, conjTranspose_gammaSum h, smul_mul_smul_comm,
    gammaSum_mul_self h, smul_smul, RCLike.star_def, conj_I, neg_mul, I_mul_I, neg_neg, one_mul]

theorem naiveDirac_mul_self (h : IsEuclideanGamma γ) (a : ℝ) (p : Fin D → ℝ) :
    naiveDirac γ a p * naiveDirac γ a p
      = -((∑ μ, (Real.sin (a * p μ) / a) ^ 2 : ℝ) : ℂ) • 1 := by
  rw [naiveDirac, smul_mul_smul_comm, gammaSum_mul_self h, smul_smul, I_mul_I, neg_one_mul]

private theorem isUnit_of_mul_self [Nonempty n] {A : Matrix n n ℂ} {c : ℂ} (h : A * A = c • 1) :
    IsUnit A ↔ c ≠ 0 := by
  constructor
  · rintro hA rfl
    rw [zero_smul] at h
    exact (hA.mul hA).ne_zero h
  · intro hc
    refine (isUnit_iff_isUnit_det A).2 (isUnit_det_of_left_inverse (B := c⁻¹ • A) ?_)
    rw [smul_mul_assoc, h, inv_smul_smul₀ hc]

/-- **The naive operator is singular exactly where all `sin (a p_μ)` vanish.** -/
theorem isUnit_naiveDirac_iff [Nonempty n] (h : IsEuclideanGamma γ) (ha : a ≠ 0)
    (p : Fin D → ℝ) : IsUnit (naiveDirac γ a p) ↔ ∃ μ, Real.sin (a * p μ) ≠ 0 := by
  rw [isUnit_of_mul_self (naiveDirac_mul_self h a p), neg_ne_zero, ofReal_ne_zero, Ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [ha]

/-- The momentum with `a p_μ = π` for the directions with `b μ`, and `0` for the others. -/
noncomputable def cornerMomentum (a : ℝ) (b : Fin D → Bool) : Fin D → ℝ :=
  fun μ => if b μ then π / a else 0

/-- The sign `cos (a p_μ)` at a corner. -/
def cornerSign (b : Fin D → Bool) (μ : Fin D) : ℝ := if b μ then -1 else 1

private theorem sin_eq_zero_iff_of_zone (ha : 0 < a) {x : ℝ} (hx : x ∈ Set.Ico 0 (2 * π / a)) :
    Real.sin (a * x) = 0 ↔ x = 0 ∨ x = π / a := by
  obtain ⟨h0, h1⟩ := hx
  rw [lt_div_iff₀' ha] at h1
  have hpa : a * (π / a) = π := mul_div_cancel₀ _ ha.ne'
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
    have hk0 : (0 : ℝ) ≤ k :=
      nonneg_of_mul_nonneg_left (hk ▸ mul_nonneg ha.le h0) Real.pi_pos
    have hk2 : (k : ℝ) < 2 := lt_of_mul_lt_mul_right (hk ▸ h1) Real.pi_pos.le
    have : k = 0 ∨ k = 1 := by
      have h3 : 0 ≤ k := by exact_mod_cast hk0
      have h4 : k < 2 := by exact_mod_cast hk2
      lia
    rcases this with rfl | rfl
    · left
      rw [Int.cast_zero, zero_mul] at hk
      exact (mul_eq_zero.1 hk.symm).resolve_left ha.ne'
    · right
      rw [Int.cast_one, one_mul] at hk
      exact mul_left_cancel₀ ha.ne' (hk.symm.trans hpa.symm)
  · rintro (rfl | rfl)
    · rw [mul_zero, Real.sin_zero]
    · rw [hpa, Real.sin_pi]

/-- **The doubling**: in the zone `0 ≤ p_μ < 2π/a` the naive operator is singular at exactly `2^D`
momenta. -/
theorem ncard_singular_momenta [Nonempty n] (h : IsEuclideanGamma γ) (ha : 0 < a) :
    {p : Fin D → ℝ | (∀ μ, p μ ∈ Set.Ico 0 (2 * π / a)) ∧ ¬IsUnit (naiveDirac γ a p)}.ncard
      = 2 ^ D := by
  have hpa : 0 < π / a := div_pos Real.pi_pos ha
  have e : {p : Fin D → ℝ | (∀ μ, p μ ∈ Set.Ico 0 (2 * π / a)) ∧ ¬IsUnit (naiveDirac γ a p)}
      = Set.range (cornerMomentum (D := D) a) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_range, isUnit_naiveDirac_iff h ha.ne', not_exists,
      not_not]
    constructor
    · rintro ⟨hz, hs⟩
      refine ⟨fun μ => decide (p μ = π / a), funext fun μ => ?_⟩
      rcases (sin_eq_zero_iff_of_zone ha (hz μ)).1 (hs μ) with h0 | h0
      · simp [cornerMomentum, h0, hpa.ne]
      · simp [cornerMomentum, h0]
    · rintro ⟨b, rfl⟩
      have hz : ∀ μ, cornerMomentum a b μ ∈ Set.Ico 0 (2 * π / a) := by
        intro μ
        unfold cornerMomentum
        rw [mul_div_assoc]
        split_ifs
        · exact ⟨hpa.le, by linarith⟩
        · exact ⟨le_rfl, by positivity⟩
      refine ⟨hz, fun μ => (sin_eq_zero_iff_of_zone ha (hz μ)).2 ?_⟩
      unfold cornerMomentum
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hinj : Function.Injective (cornerMomentum (D := D) a) := by
    intro b c hbc
    funext μ
    have := congrFun hbc μ
    unfold cornerMomentum at this
    cases hb : b μ <;> cases hc : c μ <;> simp [hb, hc, hpa.ne, hpa.ne'] at this ⊢
  rw [e, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

omit [Fintype n] [DecidableEq n] in
/-- **Around a corner** the operator is that of the matrices `s_μ γ_μ` at the momentum `q`. -/
theorem naiveDirac_cornerMomentum_add (ha : a ≠ 0) (b : Fin D → Bool) (q : Fin D → ℝ) :
    naiveDirac γ a (cornerMomentum a b + q)
      = naiveDirac (fun μ => (cornerSign b μ : ℂ) • γ μ) a q := by
  unfold naiveDirac gammaSum
  refine congrArg (I • ·) (Finset.sum_congr rfl fun μ _ => ?_)
  dsimp only
  rw [smul_smul, ← ofReal_mul, Pi.add_apply, mul_add]
  congr 2
  unfold cornerMomentum cornerSign
  split_ifs
  · rw [mul_div_cancel₀ _ ha, add_comm, Real.sin_add_pi]
    ring
  · rw [mul_zero, zero_add, mul_one]

/-- The coefficient `sin (a q)/a` is `q` up to `a² |q|³/6`. -/
theorem abs_sin_div_sub_le (ha : 0 < a) (q : ℝ) :
    |Real.sin (a * q) / a - q| ≤ a ^ 2 * |q| ^ 3 / 6 := by
  have h : |Real.sin (a * q) - a * q| ≤ |a * q| ^ 3 / 6 := by
    have key : ∀ x : ℝ, 0 ≤ x → |Real.sin x - x| ≤ x ^ 3 / 6 := by
      intro x hx
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.sin_le hx))]
      linarith [Real.sin_ge_sub_cube hx]
    rcases le_total 0 (a * q) with h | h
    · rw [abs_of_nonneg h]
      exact key _ h
    · have := key _ (neg_nonneg.2 h)
      rwa [Real.sin_neg, neg_sub_neg, abs_sub_comm, ← abs_of_nonpos h] at this
  have e : Real.sin (a * q) / a - q = (Real.sin (a * q) - a * q) / a := by
    rw [sub_div, mul_div_cancel_left₀ _ ha.ne']
  rw [e, abs_div, abs_of_pos ha, div_le_iff₀ ha]
  refine h.trans (le_of_eq ?_)
  rw [abs_mul, abs_of_pos ha]
  ring

/-! ### Chirality in four dimensions -/

/-- `γ₅ = γ₁ γ₂ γ₃ γ₄`. -/
def gammaFive (γ : Fin 4 → Matrix n n ℂ) : Matrix n n ℂ := γ 0 * γ 1 * γ 2 * γ 3

/-- The matrices `s_μ γ_μ` of a corner are again gamma matrices. -/
theorem IsEuclideanGamma.corner (h : IsEuclideanGamma γ) (b : Fin D → Bool) :
    IsEuclideanGamma fun μ => (cornerSign b μ : ℂ) • γ μ := by
  have hs : ∀ μ, (cornerSign b μ : ℂ) * cornerSign b μ = 1 := by
    intro μ
    unfold cornerSign
    split_ifs <;> simp
  refine ⟨fun μ => ?_, fun μ ν hμ => ?_, fun μ => ?_⟩
  · rw [smul_mul_smul_comm, hs, h.mul_self, one_smul]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, h.anticomm μ ν hμ, smul_neg,
      mul_comm (cornerSign b μ : ℂ)]
  · rw [IsHermitian, conjTranspose_smul, (h.isHermitian μ).eq, RCLike.star_def, conj_ofReal]

/-- **The chirality of a corner** is `∏ s_μ`. -/
theorem gammaFive_corner (γ : Fin 4 → Matrix n n ℂ) (b : Fin 4 → Bool) :
    gammaFive (fun μ => (cornerSign b μ : ℂ) • γ μ)
      = ((∏ μ, cornerSign b μ : ℝ) : ℂ) • gammaFive γ := by
  simp only [gammaFive, smul_mul_smul_comm, Fin.prod_univ_four, ofReal_mul]

private theorem prod_cornerSign (b : Fin 4 → Bool) :
    ∏ μ, cornerSign b μ = ((∏ μ, if b μ then (-1 : ℤ) else 1 : ℤ) : ℝ) := by
  rw [Int.cast_prod]
  refine Finset.prod_congr rfl fun μ _ => ?_
  unfold cornerSign
  split_ifs <;> simp

/-- Eight corners have the chirality of the original fermion. -/
theorem card_corners_even :
    (Finset.univ.filter fun b : Fin 4 → Bool => ∏ μ, cornerSign b μ = 1).card = 8 := by
  simp only [prod_cornerSign, Int.cast_eq_one]
  decide

/-- Eight corners have the opposite chirality. -/
theorem card_corners_odd :
    (Finset.univ.filter fun b : Fin 4 → Bool => ∏ μ, cornerSign b μ = -1).card = 8 := by
  have h : ∀ x : ℤ, (x : ℝ) = -1 ↔ x = -1 := fun x => by exact_mod_cast Iff.rfl
  simp only [prod_cornerSign, h]
  decide

end PhysicsMath.ParticlePhysics.LatticeFermions
