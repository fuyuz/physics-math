module

public import PhysicsMath.CondensedMatter.QuantumSpins.Basic
public import PhysicsMath.QuantumMechanics.Metrology.Probes

/-!
# The exchange of spins one half

For two spins `½` the scalar product is `S_x · S_y = ½ P_xy - ¼`, where `P_xy` exchanges the two
spins. For three spins the sum `R = P_ab + P_bc + P_ac` of the three exchanges is three times the
projector on total spin `3/2`: `R² = 3 R` and `R P_ab = R`, because two of the three spins of a
configuration are equal. Pure mathematics of spin operators; no physical assumption is used.

## Main definitions
- `spinSwap x y`: the operator `P_xy`
- `tripleSwap a b c`: the operator `R`

## Main results
- `spinDot_one_eq_spinSwap`
- `tripleSwap_mul_spinSwap`, `tripleSwap_mul_self`, `star_dotProduct_tripleSwap`
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ValenceBonds

open Matrix Finset Complex Equiv PhysicsMath.QuantumMechanics.ManyBody
  PhysicsMath.QuantumMechanics.Metrology PhysicsMath.Mathematics
  PhysicsMath.CondensedMatter.QuantumSpins

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The operator `P_xy` that exchanges the spins at `x` and `y`. -/
def spinSwap (x y : Λ) : SpinOp Λ 1 := Matrix.of fun σ τ => if τ = σ ∘ swap x y then 1 else 0

theorem spinSwap_mulVec_apply (x y : Λ) (ψ : (Λ → Fin 2) → ℂ) (σ : Λ → Fin 2) :
    (spinSwap x y *ᵥ ψ) σ = ψ (σ ∘ swap x y) := by
  simp [mulVec, dotProduct, spinSwap, ite_mul]

theorem spinSwap_comm (x y : Λ) : spinSwap x y = spinSwap y x := by
  rw [spinSwap, spinSwap, swap_comm]

theorem isHermitian_spinSwap (x y : Λ) : (spinSwap x y).IsHermitian := by
  ext σ τ
  have h : σ = τ ∘ swap x y ↔ τ = σ ∘ swap x y := by
    constructor <;> rintro rfl <;> funext z <;> exact congrArg _ (swap_apply_self _ _ _).symm
  simp only [conjTranspose_apply, spinSwap, of_apply, apply_ite star, star_one, star_zero, h]

private theorem pauli_exchange (p q k l : Fin 2) :
    ∑ a, pauliSigma a p k * pauliSigma a q l
      = 2 * (if l = p ∧ k = q then 1 else 0) - if k = p ∧ l = q then 1 else 0 := by
  rw [Fin.sum_univ_three]
  fin_cases p <;> fin_cases q <;> fin_cases k <;> fin_cases l <;>
    simp [pauliSigma] <;> norm_num

omit [Fintype Λ] in
private theorem update_update_eq_comp_swap {x y : Λ} (h : x ≠ y) (σ : Λ → Fin 2) :
    Function.update (Function.update σ x (σ y)) y (σ x) = σ ∘ swap x y := by
  funext z
  rcases eq_or_ne z y with rfl | hy
  · simp
  rcases eq_or_ne z x with rfl | hx
  · simp [hy]
  · simp [hx, hy, swap_apply_of_ne_of_ne hx hy]

/-- **`S_x · S_y = ½ P_xy - ¼`** for two spins one half. -/
theorem spinDot_one_eq_spinSwap {x y : Λ} (h : x ≠ y) :
    spinDot 1 x y = (2⁻¹ : ℂ) • spinSwap x y - (4⁻¹ : ℂ) • 1 := by
  refine Matrix.toLin'.injective (LinearMap.ext fun ψ => funext fun σ => ?_)
  have hterm : ∀ a, ((spin 1 x a * spin 1 y a) *ᵥ ψ) σ
      = ∑ k, ∑ l, 4⁻¹ * (pauliSigma a (σ x) k * pauliSigma a (σ y) l)
        * ψ (Function.update (Function.update σ x k) y l) := fun a => by
    rw [← mulVec_mulVec, spin, spin, onSite_mulVec_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [onSite_mulVec_apply, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Function.update_of_ne h.symm, spinMatrix_one_eq_pauli]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  simp only [toLin'_apply', mulVecLin_apply, spinDot, sum_mulVec, Finset.sum_apply, hterm,
    sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    spinSwap_mulVec_apply]
  have hswap : ∑ a : Fin 3, ∑ k, ∑ l, 4⁻¹ * (pauliSigma a (σ x) k * pauliSigma a (σ y) l)
        * ψ (Function.update (Function.update σ x k) y l)
      = ∑ k, ∑ l, 4⁻¹ * (2 * (if l = σ x ∧ k = σ y then 1 else 0)
          - if k = σ x ∧ l = σ y then 1 else 0)
        * ψ (Function.update (Function.update σ x k) y l) := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_mul, ← mul_sum, pauli_exchange]
  have h0 : Function.update (Function.update σ x (σ x)) y (σ y) = σ := by
    rw [Function.update_eq_self, Function.update_eq_self]
  simp only [hswap, mul_sub, sub_mul, sum_sub_distrib, ite_and, mul_ite, ite_mul, mul_zero,
    zero_mul, mul_one, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true,
    update_update_eq_comp_swap h, h0]
  ring

/-! ### Three spins -/

/-- The sum of the three exchanges of the spins at `a`, `b`, `c`. -/
def tripleSwap (a b c : Λ) : SpinOp Λ 1 := spinSwap a b + spinSwap b c + spinSwap a c

theorem tripleSwap_mulVec_apply (a b c : Λ) (ψ : (Λ → Fin 2) → ℂ) (σ : Λ → Fin 2) :
    (tripleSwap a b c *ᵥ ψ) σ
      = ψ (σ ∘ swap a b) + ψ (σ ∘ swap b c) + ψ (σ ∘ swap a c) := by
  simp only [tripleSwap, add_mulVec, Pi.add_apply, spinSwap_mulVec_apply]

theorem isHermitian_tripleSwap (a b c : Λ) : (tripleSwap a b c).IsHermitian :=
  ((isHermitian_spinSwap a b).add (isHermitian_spinSwap b c)).add (isHermitian_spinSwap a c)

/-- The three exchanges of a configuration are the three rotations of its values at `a`, `b`,
`c`: two of the three spins are equal. -/
theorem tripleSwap_mulVec_eq_rotations {a b c : Λ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ψ : (Λ → Fin 2) → ℂ) (σ : Λ → Fin 2) :
    (tripleSwap a b c *ᵥ ψ) σ
      = ψ σ + ψ (σ ∘ swap b c ∘ swap a b) + ψ (σ ∘ swap a c ∘ swap a b) := by
  rw [tripleSwap_mulVec_apply]
  have h2 : σ a = σ b ∨ σ b = σ c ∨ σ a = σ c := by
    have h : ∀ p q r : Fin 2, p = q ∨ q = r ∨ p = r := by decide
    exact h _ _ _
  -- evaluate both sides at the three sites
  have ext3 : ∀ f g : Λ → Fin 2, f a = g a → f b = g b → f c = g c
      → (∀ z, z ≠ a → z ≠ b → z ≠ c → f z = g z) → f = g := fun f g h1 h2 h3 h4 => by
    funext z
    by_cases ha : z = a
    · rw [ha, h1]
    by_cases hb : z = b
    · rw [hb, h2]
    by_cases hc : z = c
    · rw [hc, h3]
    exact h4 z ha hb hc
  have key : ∀ f g : Perm Λ, σ (f a) = σ (g a) → σ (f b) = σ (g b) → σ (f c) = σ (g c)
      → (∀ z, z ≠ a → z ≠ b → z ≠ c → f z = g z) → ψ (σ ∘ f) = ψ (σ ∘ g) :=
    fun f g h1 h2 h3 h4 => congrArg ψ (ext3 _ _ h1 h2 h3 fun z x y w => by
      rw [Function.comp_apply, Function.comp_apply, h4 z x y w])
  have fix : ∀ z, z ≠ a → z ≠ b → z ≠ c →
      swap a b z = z ∧ swap b c z = z ∧ swap a c z = z := fun z x y w =>
    ⟨swap_apply_of_ne_of_ne x y, swap_apply_of_ne_of_ne y w, swap_apply_of_ne_of_ne x w⟩
  set p : Perm Λ := swap b c * swap a b with hp
  set q : Perm Λ := swap a c * swap a b with hq
  change _ = _ + ψ (σ ∘ p) + ψ (σ ∘ q)
  have s1 : swap a b a = b := swap_apply_left _ _
  have s2 : swap a b b = a := swap_apply_right _ _
  have s3 : swap a b c = c := swap_apply_of_ne_of_ne hac.symm hbc.symm
  have t1 : swap b c a = a := swap_apply_of_ne_of_ne hab hac
  have t2 : swap b c b = c := swap_apply_left _ _
  have t3 : swap b c c = b := swap_apply_right _ _
  have u1 : swap a c a = c := swap_apply_left _ _
  have u2 : swap a c b = b := swap_apply_of_ne_of_ne hab.symm hbc
  have u3 : swap a c c = a := swap_apply_right _ _
  have pa : p a = c := by rw [hp, Perm.mul_apply, s1, t2]
  have pb : p b = a := by rw [hp, Perm.mul_apply, s2, t1]
  have pc : p c = b := by rw [hp, Perm.mul_apply, s3, t3]
  have qa : q a = b := by rw [hq, Perm.mul_apply, s1, u2]
  have qb : q b = c := by rw [hq, Perm.mul_apply, s2, u1]
  have qc : q c = a := by rw [hq, Perm.mul_apply, s3, u3]
  have pz : ∀ z, z ≠ a → z ≠ b → z ≠ c → p z = z ∧ q z = z := fun z x y w => by
    obtain ⟨f1, f2, f3⟩ := fix z x y w
    rw [hp, hq, Perm.mul_apply, Perm.mul_apply, f1, f2, f3]
    exact ⟨rfl, rfl⟩
  have one : ψ (σ ∘ (1 : Perm Λ)) = ψ σ := rfl
  rcases h2 with h | h | h
  · rw [key (swap a b) 1 (by simp [s1, h]) (by simp [s2, h]) (by simp [s3])
        (fun z x y w => (fix z x y w).1),
      key (swap b c) q (by simp [t1, qa, h]) (by simp [t2, qb]) (by simp [t3, qc, h])
        (fun z x y w => by rw [(fix z x y w).2.1, (pz z x y w).2]),
      key (swap a c) p (by simp [u1, pa]) (by simp [u2, pb, h]) (by simp [u3, pc, h])
        (fun z x y w => by rw [(fix z x y w).2.2, (pz z x y w).1]), one]
    ring
  · rw [key (swap b c) 1 (by simp [t1]) (by simp [t2, h]) (by simp [t3, h])
        (fun z x y w => (fix z x y w).2.1),
      key (swap a b) p (by simp [s1, pa, h]) (by simp [s2, pb]) (by simp [s3, pc, h])
        (fun z x y w => by rw [(fix z x y w).1, (pz z x y w).1]),
      key (swap a c) q (by simp [u1, qa, h]) (by simp [u2, qb, h]) (by simp [u3, qc])
        (fun z x y w => by rw [(fix z x y w).2.2, (pz z x y w).2]), one]
    ring
  · rw [key (swap a c) 1 (by simp [u1, h]) (by simp [u2]) (by simp [u3, h])
        (fun z x y w => (fix z x y w).2.2),
      key (swap a b) q (by simp [s1, qa]) (by simp [s2, qb, h]) (by simp [s3, qc, h])
        (fun z x y w => by rw [(fix z x y w).1, (pz z x y w).2]),
      key (swap b c) p (by simp [t1, pa, h]) (by simp [t2, pb, h]) (by simp [t3, pc])
        (fun z x y w => by rw [(fix z x y w).2.1, (pz z x y w).1]), one]
    ring

/-- **`R P_ab = R`**: `R` sees only the symmetric part. -/
theorem tripleSwap_mul_spinSwap {a b c : Λ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    tripleSwap a b c * spinSwap a b = tripleSwap a b c := by
  refine Matrix.toLin'.injective (LinearMap.ext fun ψ => funext fun σ => ?_)
  simp only [toLin'_apply', mulVecLin_apply, ← mulVec_mulVec]
  conv_rhs => rw [tripleSwap_mulVec_eq_rotations hab hbc hac]
  rw [tripleSwap_mulVec_apply]
  simp only [spinSwap_mulVec_apply]
  have h : (σ ∘ swap a b) ∘ swap a b = σ := by
    funext z
    exact congrArg σ (swap_apply_self _ _ _)
  rw [h]
  rfl

/-- **`R² = 3 R`**: `R / 3` is a projector, the one on total spin `3/2`. -/
theorem tripleSwap_mul_self {a b c : Λ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    tripleSwap a b c * tripleSwap a b c = (3 : ℂ) • tripleSwap a b c := by
  have h1 := tripleSwap_mul_spinSwap hab hbc hac
  have h2 : tripleSwap a b c * spinSwap b c = tripleSwap a b c := by
    have e : tripleSwap b c a = tripleSwap a b c := by
      rw [tripleSwap, tripleSwap, spinSwap_comm c a, spinSwap_comm b a]
      abel
    rw [← e]
    exact tripleSwap_mul_spinSwap hbc hac.symm hab.symm
  have h3 : tripleSwap a b c * spinSwap a c = tripleSwap a b c := by
    have e : tripleSwap a c b = tripleSwap a b c := by
      rw [tripleSwap, tripleSwap, spinSwap_comm c b]
      abel
    rw [← e]
    exact tripleSwap_mul_spinSwap hac hbc.symm hab
  conv_lhs => arg 2; rw [tripleSwap]
  rw [mul_add, mul_add, h1, h2, h3]
  module

/-- The expectation value of `R` is a square. -/
theorem star_dotProduct_tripleSwap {a b c : Λ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ψ : (Λ → Fin 2) → ℂ) :
    star ψ ⬝ᵥ tripleSwap a b c *ᵥ ψ
      = 3⁻¹ * (star (tripleSwap a b c *ᵥ ψ) ⬝ᵥ (tripleSwap a b c *ᵥ ψ)) := by
  rw [star_mulVec, (isHermitian_tripleSwap a b c).eq, ← dotProduct_mulVec, mulVec_mulVec,
    tripleSwap_mul_self hab hbc hac, smul_mulVec, dotProduct_smul, smul_eq_mul,
    inv_mul_cancel_left₀ (three_ne_zero (α := ℂ))]

end PhysicsMath.CondensedMatter.ValenceBonds
