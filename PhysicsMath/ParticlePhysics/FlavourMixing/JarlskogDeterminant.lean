module

public import PhysicsMath.ParticlePhysics.FlavourMixing.CPSymmetry
public import PhysicsMath.ParticlePhysics.FlavourMixing.StandardForm

/-!
# Jarlskog's determinant and the condition for CP violation

With `H_u = M_u M_uᴴ` and `H_d = M_d M_dᴴ`, three generations have
`det [H_u, H_d] = 2 i J Δ_u Δ_d`, where `J` is the Jarlskog invariant of the mixing matrix and
`Δ_u = (m_u² - m_c²)(m_c² - m_t²)(m_t² - m_u²)`. CP is conserved exactly if this determinant
vanishes, that is if `J = 0` or two quarks of the same charge have the same mass.

## Physical assumptions
The form of the mass terms of the quarks and of the CP transformation (`CPConserved`), inputs that
describe the system.

## Main results
- `im_mul_mul_eq_jarlskog`: `Im (H₀₁ H₁₂ H₂₀) = J (E₀-E₁)(E₁-E₂)(E₂-E₀)` for `H = U diag(E) Uᴴ`
- `det_commutator_eq`: Jarlskog's determinant
- `cpConserved_iff_det_eq_zero`: CP is conserved exactly if the determinant vanishes
- `cpConserved_iff_jarlskog_eq_zero`: for different masses, exactly if `J = 0`
- `exists_not_cpConserved`: with three generations CP can be violated

## References
- C. Jarlskog, *Commutator of the quark mass matrices in the standard electroweak model and a
  measure of maximal CP nonconservation*, Phys. Rev. Lett. 55, 1039 (1985)
- J. Bernabéu, G. C. Branco, M. Gronau, *CP restrictions on quark mass matrices*,
  Phys. Lett. B 169, 243 (1986)
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics
open scoped ComplexConjugate

namespace PhysicsMath.ParticlePhysics.FlavourMixing

variable {U : Matrix (Fin 3) (Fin 3) ℂ}

/-- The imaginary part of the product around the three off-diagonal entries of a Hermitian
matrix is the Jarlskog invariant of its eigenvectors times the differences of its eigenvalues. -/
theorem im_mul_mul_eq_jarlskog (hU : U ∈ unitaryGroup (Fin 3) ℂ) (E : Fin 3 → ℝ) :
    let H := U * diagonal (fun i => (E i : ℂ)) * Uᴴ
    (H 0 1 * H 1 2 * H 2 0).im
      = jarlskog U 0 1 0 1 * ((E 0 - E 1) * (E 1 - E 2) * (E 2 - E 0)) := by
  intro H
  -- By unitarity only two differences of the eigenvalues enter the off-diagonal entries.
  have entry : ∀ α β, α ≠ β → H α β = ((E 0 - E 2 : ℝ) : ℂ) * (U α 0 * conj (U β 0))
      + ((E 1 - E 2 : ℝ) : ℂ) * (U α 1 * conj (U β 1)) := by
    intro α β hαβ
    have h := sum_row_mul_conj hU α β
    rw [Fin.sum_univ_three, ite_eq_right hαβ] at h
    simp only [H, Matrix.mul_apply (M := U * diagonal _), mul_diagonal, conjTranspose_apply,
      star_def, Fin.sum_univ_three, ofReal_sub]
    linear_combination (E 2 : ℂ) * h
  have norm : ∀ z w : ℂ, z = ((normSq w : ℝ) : ℂ) → z.im = 0 := fun z w h => by
    rw [h, ofReal_im]
  -- The pure terms are real.
  have pure : ∀ k, (U 0 k * conj (U 1 k) * (U 1 k * conj (U 2 k))
      * (U 2 k * conj (U 0 k))).im = 0 := fun k => by
    refine norm _ (U 0 k * U 1 k * U 2 k) ?_
    rw [← mul_conj]
    simp only [map_mul]
    ring
  -- The mixed terms are quartets times a squared modulus.
  have mixed : ∀ (z q : ℂ) (w : ℂ), z = (normSq w : ℝ) * q → z.im = normSq w * q.im :=
    fun z q w h => by rw [h, im_ofReal_mul]
  have J := fun α i => jarlskog_three hU α i
  have q₁ : (U 0 1 * U 1 0 * conj (U 0 0) * conj (U 1 1)).im = -jarlskog U 0 1 0 1 := by
    rw [← jarlskog_swap_mass]
    rfl
  have q₂ : (U 1 1 * U 2 0 * conj (U 1 0) * conj (U 2 1)).im = -jarlskog U 0 1 0 1 := by
    rw [← J 1 0, ← jarlskog_swap_mass]
    rfl
  have q₃ : (U 2 1 * U 0 0 * conj (U 2 0) * conj (U 0 1)).im = -jarlskog U 0 1 0 1 := by
    rw [← J 2 0, ← jarlskog_swap_mass]
    rfl
  have p₁ : (U 0 0 * U 1 1 * conj (U 0 1) * conj (U 1 0)).im = jarlskog U 0 1 0 1 := rfl
  have p₂ : (U 1 0 * U 2 1 * conj (U 1 1) * conj (U 2 0)).im = jarlskog U 0 1 0 1 := J 1 0
  have p₃ : (U 2 0 * U 0 1 * conj (U 2 1) * conj (U 0 0)).im = jarlskog U 0 1 0 1 := J 2 0
  have col : normSq (U 0 0) + normSq (U 1 0) + normSq (U 2 0) = 1 := by
    have h := sum_col_conj_mul hU 0 0
    simp only [Fin.sum_univ_three, ← normSq_eq_conj_mul_self, ite_true] at h
    exact_mod_cast h
  have col' : normSq (U 0 1) + normSq (U 1 1) + normSq (U 2 1) = 1 := by
    have h := sum_col_conj_mul hU 1 1
    simp only [Fin.sum_univ_three, ← normSq_eq_conj_mul_self, ite_true] at h
    exact_mod_cast h
  set a := E 0 - E 2 with ha
  set b := E 1 - E 2 with hb
  set x : Fin 3 → Fin 3 → Fin 3 → ℂ :=
    fun α β k => U α k * conj (U β k) with hx
  have expand : H 0 1 * H 1 2 * H 2 0
      = ((a ^ 3 : ℝ) : ℂ) * (x 0 1 0 * x 1 2 0 * x 2 0 0)
        + ((b ^ 3 : ℝ) : ℂ) * (x 0 1 1 * x 1 2 1 * x 2 0 1)
        + ((a ^ 2 * b : ℝ) : ℂ) * (x 0 1 1 * x 1 2 0 * x 2 0 0 + x 0 1 0 * x 1 2 1 * x 2 0 0
          + x 0 1 0 * x 1 2 0 * x 2 0 1)
        + ((a * b ^ 2 : ℝ) : ℂ) * (x 0 1 0 * x 1 2 1 * x 2 0 1 + x 0 1 1 * x 1 2 0 * x 2 0 1
          + x 0 1 1 * x 1 2 1 * x 2 0 0) := by
    rw [entry 0 1 (by decide), entry 1 2 (by decide), entry 2 0 (by decide)]
    simp only [hx]
    push_cast
    ring
  have m₁ : (x 0 1 1 * x 1 2 0 * x 2 0 0).im = normSq (U 2 0) * -jarlskog U 0 1 0 1 := by
    rw [← q₁]
    refine mixed _ _ _ ?_
    rw [← mul_conj]
    simp only [hx]
    ring
  have m₂ : (x 0 1 0 * x 1 2 1 * x 2 0 0).im = normSq (U 0 0) * -jarlskog U 0 1 0 1 := by
    rw [← q₂]
    refine mixed _ _ _ ?_
    rw [← mul_conj]
    simp only [hx]
    ring
  have m₃ : (x 0 1 0 * x 1 2 0 * x 2 0 1).im = normSq (U 1 0) * -jarlskog U 0 1 0 1 := by
    rw [← q₃]
    refine mixed _ _ _ ?_
    rw [← mul_conj]
    simp only [hx]
    ring
  have n₁ : (x 0 1 0 * x 1 2 1 * x 2 0 1).im = normSq (U 2 1) * jarlskog U 0 1 0 1 := by
    rw [← p₁]
    refine mixed _ _ _ ?_
    rw [← mul_conj]
    simp only [hx]
    ring
  have n₂ : (x 0 1 1 * x 1 2 0 * x 2 0 1).im = normSq (U 0 1) * jarlskog U 0 1 0 1 := by
    rw [← p₂]
    refine mixed _ _ _ ?_
    rw [← mul_conj]
    simp only [hx]
    ring
  have n₃ : (x 0 1 1 * x 1 2 1 * x 2 0 0).im = normSq (U 1 1) * jarlskog U 0 1 0 1 := by
    rw [← p₃]
    refine mixed _ _ _ ?_
    rw [← mul_conj]
    simp only [hx]
    ring
  have e : (E 0 - E 1) * (E 1 - E 2) * (E 2 - E 0) = -(a * b * (a - b)) := by
    rw [ha, hb]
    ring
  rw [expand, e]
  simp only [add_im, im_ofReal_mul]
  rw [pure 0, pure 1, m₁, m₂, m₃, n₁, n₂, n₃]
  linear_combination (-(a ^ 2 * b * jarlskog U 0 1 0 1)) * col
    + (a * b ^ 2 * jarlskog U 0 1 0 1) * col'

/-- **Jarlskog's determinant** for two Hermitian matrices with the eigenvalues `x` and `y`:
`det [A, B] = 2 i J Δ(x) Δ(y)`, with `J` for the matrix between their eigenvectors. -/
theorem det_commutator_conj_diagonal {U₁ U₂ : Matrix (Fin 3) (Fin 3) ℂ}
    (h₁ : U₁ ∈ unitaryGroup (Fin 3) ℂ) (h₂ : U₂ ∈ unitaryGroup (Fin 3) ℂ) (x y : Fin 3 → ℝ) :
    let A := U₁ * diagonal (fun i => (x i : ℂ)) * U₁ᴴ
    let B := U₂ * diagonal (fun i => (y i : ℂ)) * U₂ᴴ
    (A * B - B * A).det = 2 * I * (jarlskog (U₁ᴴ * U₂) 0 1 0 1
      * ((x 0 - x 1) * (x 1 - x 2) * (x 2 - x 0))
      * ((y 0 - y 1) * (y 1 - y 2) * (y 2 - y 0)) : ℝ) := by
  intro A B
  set V := U₁ᴴ * U₂ with hV
  have hVmem : V ∈ unitaryGroup (Fin 3) ℂ := by
    rw [hV, ← star_eq_conjTranspose]
    exact mul_mem (Unitary.star_mem h₁) h₂
  set X : Matrix (Fin 3) (Fin 3) ℂ := diagonal fun i => (x i : ℂ) with hX
  set K := V * diagonal (fun i => (y i : ℂ)) * Vᴴ with hK
  have h₁' : U₁ * U₁ᴴ = 1 := mem_unitaryGroup_iff.1 h₁
  have h₁'' : U₁ᴴ * U₁ = 1 := mem_unitaryGroup_iff'.1 h₁
  have hA : A = U₁ * X * U₁ᴴ := rfl
  have hB : B = U₁ * K * U₁ᴴ := by
    rw [hK, hV, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [B, Matrix.mul_assoc]
    rw [h₁', Matrix.mul_one, ← Matrix.mul_assoc U₁ U₁ᴴ, h₁', Matrix.one_mul]
  have hmul : ∀ P Q : Matrix (Fin 3) (Fin 3) ℂ,
      U₁ * P * U₁ᴴ * (U₁ * Q * U₁ᴴ) = U₁ * (P * Q) * U₁ᴴ := fun P Q => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₁ᴴ U₁, h₁'', Matrix.one_mul]
  have hC : A * B - B * A = U₁ * (X * K - K * X) * U₁ᴴ := by
    rw [hA, hB, hmul, hmul, Matrix.mul_sub, Matrix.sub_mul]
  have hdet : (A * B - B * A).det = (X * K - K * X).det := by
    rw [hC, det_mul_right_comm, h₁', Matrix.one_mul]
  have hentry : ∀ i j, (X * K - K * X) i j = ((x i : ℂ) - x j) * K i j := fun i j => by
    rw [Matrix.sub_apply, hX, diagonal_mul, mul_diagonal]
    ring
  have hHerm : ∀ i j, K j i = conj (K i j) := by
    have h : K.IsHermitian := by
      rw [hK]
      refine isHermitian_mul_mul_conjTranspose V (isHermitian_diagonal_iff.2 fun i => ?_)
      exact conj_ofReal _
    exact fun i j => (h.apply j i).symm
  have himag := im_mul_mul_eq_jarlskog hVmem y
  simp only [← hK] at himag
  have hsub := sub_conj (K 0 1 * K 1 2 * K 2 0)
  rw [himag, map_mul, map_mul, ← hHerm 0 1, ← hHerm 1 2, ← hHerm 2 0] at hsub
  rw [hdet, det_fin_three]
  simp only [hentry, sub_self, zero_mul, mul_zero, sub_zero, zero_add]
  push_cast at hsub ⊢
  linear_combination (((x 0 : ℂ) - x 1) * ((x 1 : ℂ) - x 2) * ((x 2 : ℂ) - x 0)) * hsub

variable {Mu Md : Matrix (Fin 3) (Fin 3) ℂ}

/-- **Jarlskog's determinant** in terms of the masses and the mixing matrix. -/
theorem det_commutator_eq (Du : MassDiagonalization Mu) (Dd : MassDiagonalization Md) :
    (Mu * Muᴴ * (Md * Mdᴴ) - Md * Mdᴴ * (Mu * Muᴴ)).det
      = 2 * I * (jarlskog (mixingMatrix Du Dd) 0 1 0 1
        * ((Du.mass 0 ^ 2 - Du.mass 1 ^ 2) * (Du.mass 1 ^ 2 - Du.mass 2 ^ 2)
          * (Du.mass 2 ^ 2 - Du.mass 0 ^ 2))
        * ((Dd.mass 0 ^ 2 - Dd.mass 1 ^ 2) * (Dd.mass 1 ^ 2 - Dd.mass 2 ^ 2)
          * (Dd.mass 2 ^ 2 - Dd.mass 0 ^ 2)) : ℝ) := by
  rw [Du.mul_conjTranspose, Dd.mul_conjTranspose]
  exact det_commutator_conj_diagonal Du.left_mem Dd.left_mem _ _

/-- **CP is conserved exactly if `J = 0`**, for three generations with different masses of each
kind. -/
theorem cpConserved_iff_jarlskog_eq_zero (Du : MassDiagonalization Mu)
    (Dd : MassDiagonalization Md) (hu : Function.Injective Du.mass)
    (hd : Function.Injective Dd.mass) :
    CPConserved Mu Md ↔ jarlskog (mixingMatrix Du Dd) 0 1 0 1 = 0 := by
  rw [cpConserved_iff_canBeMadeReal Du Dd hu hd,
    jarlskog_eq_zero_iff_canBeMadeReal (mixingMatrix_mem_unitaryGroup Du Dd)]

/-- If two up quarks have the same mass, the states of definite mass can be chosen so that
`J = 0`. -/
private theorem exists_jarlskog_eq_zero_of_mass_eq (Du : MassDiagonalization Mu)
    (Dd : MassDiagonalization Md) {a b : Fin 3} (hab : a ≠ b) (hm : Du.mass a = Du.mass b) :
    ∃ Du' : MassDiagonalization Mu, jarlskog (mixingMatrix Du' Dd) 0 1 0 1 = 0 := by
  set V := mixingMatrix Du Dd with hV
  have third : ∀ a b : Fin 3, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b ∧ ∀ k, k = a ∨ k = b ∨ k = c := by
    decide
  obtain ⟨c, hca, hcb, hall⟩ := third a b hab
  -- A unit vector in the plane of `a` and `b` that is orthogonal to the first column of `V`.
  obtain ⟨p, q, hpq, horth⟩ : ∃ p q : ℂ, conj p * p + conj q * q = 1 ∧
      conj p * V a 0 + conj q * V b 0 = 0 := by
    set r := √(normSq (V a 0) + normSq (V b 0)) with hr
    by_cases h0 : r = 0
    · have h : normSq (V a 0) + normSq (V b 0) = 0 :=
        (Real.sqrt_eq_zero (add_nonneg (normSq_nonneg _) (normSq_nonneg _))).1 h0
      have ha : V a 0 = 0 := normSq_eq_zero.1
        (by linarith [normSq_nonneg (V a 0), normSq_nonneg (V b 0)])
      have hb : V b 0 = 0 := normSq_eq_zero.1
        (by linarith [normSq_nonneg (V a 0), normSq_nonneg (V b 0)])
      exact ⟨1, 0, by simp, by simp [ha, hb]⟩
    have hr2 : (r : ℂ) * r = conj (V a 0) * V a 0 + conj (V b 0) * V b 0 := by
      rw [← ofReal_mul, hr, Real.mul_self_sqrt (add_nonneg (normSq_nonneg _) (normSq_nonneg _)),
        ofReal_add, normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 h0
    refine ⟨conj (V b 0) / r, -conj (V a 0) / r, ?_, ?_⟩
    · simp only [map_div₀, map_neg, conj_conj, conj_ofReal]
      field_simp
      linear_combination -hr2
    · simp only [map_div₀, map_neg, conj_conj, conj_ofReal]
      field_simp
      ring
  -- The unitary matrix with this vector in the column `a`, which mixes only `a` and `b`.
  set G : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun k l =>
    if l = a then (if k = a then p else if k = b then q else 0)
    else if l = b then (if k = a then -conj q else if k = b then conj p else 0)
    else if k = c then 1 else 0 with hG
  have huniv : (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
    ext k
    simpa using hall k
  have hsum : ∀ f : Fin 3 → ℂ, ∑ k, f k = f a + f b + f c := fun f => by
    rw [huniv, Finset.sum_insert, Finset.sum_pair hcb.symm, add_assoc]
    simp [hab, hca.symm]
  have hGmem : G ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j
    rw [Matrix.mul_apply, hsum]
    simp only [conjTranspose_apply, star_def]
    rcases hall i with rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl <;>
      simp [hG, hab, hab.symm, hca, hcb, hca.symm, hcb.symm] <;>
      first | linear_combination hpq | ring
  have hcomm : G * diagonal (fun i => (Du.mass i : ℂ))
      = diagonal (fun i => (Du.mass i : ℂ)) * G := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    rcases hall i with rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl <;>
      simp [hG, hab.symm, hca, hcb, hca.symm, hcb.symm, hm, mul_comm]
  have hGG : G * Gᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.1 hGmem
  let Du' : MassDiagonalization Mu :=
    { left := Du.left * G
      right := Du.right * G
      left_mem := mul_mem Du.left_mem hGmem
      right_mem := mul_mem Du.right_mem hGmem
      mass := Du.mass
      mass_nonneg := Du.mass_nonneg
      eq := by
        refine Du.eq.trans ?_
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc G, hcomm, Matrix.mul_assoc, ← Matrix.mul_assoc G, hGG,
          Matrix.one_mul] }
  refine ⟨Du', ?_⟩
  have hV' : mixingMatrix Du' Dd = Gᴴ * V := by
    rw [hV, mixingMatrix, mixingMatrix]
    simp only [Du', conjTranspose_mul, Matrix.mul_assoc]
  have hzero : mixingMatrix Du' Dd a 0 = 0 := by
    have hGa : G a a = p ∧ G b a = q ∧ G c a = 0 := by
      simp [hG, hab.symm, hca, hcb]
    rw [hV', Matrix.mul_apply, hsum]
    simp only [conjTranspose_apply, star_def, hGa.1, hGa.2.1, hGa.2.2, map_zero, zero_mul,
      add_zero]
    exact horth
  have h01 : jarlskog (mixingMatrix Du' Dd) a (a + 1) 0 1 = 0 := by
    rw [jarlskog, hzero, zero_mul, zero_mul, zero_mul, zero_im]
  have ha : a ≠ a + 1 := by
    have : ∀ a : Fin 3, a ≠ a + 1 := by decide
    exact this a
  have h := abs_jarlskog_three (mixingMatrix_mem_unitaryGroup Du' Dd) ha
    (show (0 : Fin 3) ≠ 1 by decide)
  rw [h01, abs_zero] at h
  exact abs_eq_zero.1 h.symm

/-- **The condition for CP violation**: three generations of quarks conserve CP exactly if
`det [M_u M_uᴴ, M_d M_dᴴ] = 0`. -/
theorem cpConserved_iff_det_eq_zero (Mu Md : Matrix (Fin 3) (Fin 3) ℂ) :
    CPConserved Mu Md ↔ (Mu * Muᴴ * (Md * Mdᴴ) - Md * Mdᴴ * (Mu * Muᴴ)).det = 0 := by
  refine ⟨det_commutator_eq_zero_of_cpConserved (by decide), fun h => ?_⟩
  obtain ⟨Du⟩ := nonempty_massDiagonalization Mu
  obtain ⟨Dd⟩ := nonempty_massDiagonalization Md
  have real : ∀ {A B : Matrix (Fin 3) (Fin 3) ℂ} (DA : MassDiagonalization A)
      (DB : MassDiagonalization B), jarlskog (mixingMatrix DA DB) 0 1 0 1 = 0 →
      CPConserved A B := fun DA DB hJ => cpConserved_of_canBeMadeReal DA DB
    ((jarlskog_eq_zero_iff_canBeMadeReal (mixingMatrix_mem_unitaryGroup DA DB)).1 hJ)
  -- Either `J = 0`, or two quarks of the same charge have the same mass.
  have degenerate : ∀ m : Fin 3 → ℝ, (∀ i, 0 ≤ m i) →
      (m 0 ^ 2 - m 1 ^ 2) * (m 1 ^ 2 - m 2 ^ 2) * (m 2 ^ 2 - m 0 ^ 2) = 0 →
      ∃ a b, a ≠ b ∧ m a = m b := by
    intro m hm h
    have eq : ∀ a b, m a ^ 2 - m b ^ 2 = 0 → m a = m b := fun a b h =>
      (pow_left_inj₀ (hm a) (hm b) two_ne_zero).1 (sub_eq_zero.1 h)
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact ⟨0, 1, by decide, eq _ _ h⟩
      · exact ⟨1, 2, by decide, eq _ _ h⟩
    · exact ⟨2, 0, by decide, eq _ _ h⟩
  rw [det_commutator_eq Du Dd] at h
  have h' := ofReal_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))
  rcases mul_eq_zero.1 h' with h' | h'
  · rcases mul_eq_zero.1 h' with hJ | hm
    · exact real Du Dd hJ
    · obtain ⟨a, b, hab, e⟩ := degenerate _ Du.mass_nonneg hm
      obtain ⟨Du', hJ⟩ := exists_jarlskog_eq_zero_of_mass_eq Du Dd hab e
      exact real Du' Dd hJ
  · obtain ⟨a, b, hab, e⟩ := degenerate _ Dd.mass_nonneg h'
    obtain ⟨Dd', hJ⟩ := exists_jarlskog_eq_zero_of_mass_eq Dd Du hab e
    exact (real Dd' Du hJ).symm

/-- **With three generations CP can be violated**: there are mass matrices that do not conserve
it. -/
theorem exists_not_cpConserved :
    ∃ Mu Md : Matrix (Fin 3) (Fin 3) ℂ, ¬ CPConserved Mu Md := by
  obtain ⟨V, hV, hJ⟩ := exists_jarlskog_ne_zero
  set m : Fin 3 → ℝ := fun i => (i : ℕ) with hm
  have hpos : ∀ i, 0 ≤ m i := fun i => Nat.cast_nonneg _
  have hinj : Function.Injective m := fun i j h => Fin.ext (Nat.cast_injective h)
  obtain ⟨Du, Dd, hu, hd, e⟩ := exists_mixingMatrix_eq hV hpos hpos
  refine ⟨diagonal fun i => (m i : ℂ), V * diagonal fun i => (m i : ℂ), fun h => hJ ?_⟩
  rw [← e]
  refine (cpConserved_iff_jarlskog_eq_zero Du Dd ?_ ?_).1 h
  · rwa [hu]
  · rwa [hd]

end PhysicsMath.ParticlePhysics.FlavourMixing
