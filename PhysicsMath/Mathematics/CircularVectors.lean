module

public import Mathlib.Analysis.Complex.Basic
public import PhysicsMath.Mathematics.OrthonormalFrame

/-!
# Circular unit vectors of `ℂ³`

A complex vector `ε` is circular about the real unit vector `n`, with the sign `σ = ±1`, if
`n × ε = -iσ ε`; it is a unit vector if `ε† ε = 1`. Such vectors are `(e₁ + iσ e₂)/√2` for a
right-handed frame `e₁, e₂, n`, up to a phase. Pure linear algebra; no physical assumption is used.

## Main definitions
- `ofRealVec`, `IsCircularVec`

## Main results
- `IsCircularVec.mul_star`: the projector `εᵢ ε̄ⱼ = (δᵢⱼ - nᵢnⱼ - iσ εᵢⱼₖnₖ)/2`
- `IsCircularVec.normSq_dotProduct`: **`|ε·ε'| = (1 - σσ' n·n')/2`**
- `IsCircularVec.eq_smul`: two of them for the same `n`, `σ` are proportional
- `isCircularVec_frame`: existence
-/

@[expose] public section

open Matrix Complex
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

/-- A real vector of `ℝ³` as a vector of `ℂ³`. -/
def ofRealVec (v : Fin 3 → ℝ) : Fin 3 → ℂ := fun i => (v i : ℂ)

theorem ofRealVec_zero : ofRealVec 0 = 0 := funext fun _ => ofReal_zero

theorem ofRealVec_smul (a : ℝ) (x : Fin 3 → ℝ) : ofRealVec (a • x) = (a : ℂ) • ofRealVec x :=
  funext fun i => by simp [ofRealVec]

theorem ofRealVec_neg (x : Fin 3 → ℝ) : ofRealVec (-x) = -ofRealVec x :=
  funext fun i => by simp [ofRealVec]

theorem ofRealVec_dotProduct (x y : Fin 3 → ℝ) :
    ofRealVec x ⬝ᵥ ofRealVec y = ((x ⬝ᵥ y : ℝ) : ℂ) := by
  simp [dotProduct, ofRealVec]

/-- The scalar product of two unit vectors lies between `-1` and `1`. -/
theorem dotProduct_mem_Icc_of_unit {n m : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    -1 ≤ n ⬝ᵥ m ∧ n ⬝ᵥ m ≤ 1 := by
  have h0 : ∀ v : Fin 3 → ℝ, 0 ≤ v ⬝ᵥ v := fun v =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
  have h1 := h0 (n - m)
  have h2 := h0 (n + m)
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, hn, hm,
    dotProduct_comm m n] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- `ε` is a **circular unit vector** about the unit vector `n` with the sign `σ`. -/
structure IsCircularVec (n : Fin 3 → ℝ) (σ : ℝ) (ε : Fin 3 → ℂ) : Prop where
  /-- `n` is a unit vector. -/
  unit_dir : n ⬝ᵥ n = 1
  /-- `σ = ±1`. -/
  sign_sq : σ ^ 2 = 1
  /-- `n × ε = -iσ ε`. -/
  cross_eq : ofRealVec n ⨯₃ ε = -(I * σ) • ε
  /-- `ε† ε = 1`. -/
  unit : star ε ⬝ᵥ ε = 1

namespace IsCircularVec

variable {n n' : Fin 3 → ℝ} {σ σ' : ℝ} {ε ε' : Fin 3 → ℂ}

/-- A circular vector is across `n`. -/
theorem dir_dotProduct (h : IsCircularVec n σ ε) : ofRealVec n ⬝ᵥ ε = 0 := by
  have h1 := dot_self_cross (ofRealVec n) ε
  rw [h.cross_eq, dotProduct_smul, smul_eq_mul] at h1
  refine (mul_eq_zero.1 h1).resolve_left (neg_ne_zero.2 (mul_ne_zero I_ne_zero ?_))
  exact ofReal_ne_zero.2 fun h0 => by simpa [h0] using h.sign_sq

/-- **The projector** on a circular unit vector. -/
theorem mul_star (h : IsCircularVec n σ ε) (i j : Fin 3) :
    ε i * conj (ε j) = ((if i = j then 1 else 0) - n i * n j
      - I * σ * (!![0, n 2, -n 1; -n 2, 0, n 0; n 1, -n 0, 0] i j : ℝ)) / 2 := by
  have hσ := h.sign_sq
  set a : Fin 3 → ℝ := fun i => (ε i).re with ha
  set b : Fin 3 → ℝ := fun i => (ε i).im with hb
  have hn := h.unit_dir
  -- the imaginary part is `σ n × a`
  have hc : ∀ k, (ofRealVec n ⨯₃ ε) k = -(I * σ) * ε k := fun k => by
    rw [h.cross_eq, Pi.smul_apply, smul_eq_mul]
  have h0 := congrArg Complex.re (hc 0)
  have h1 := congrArg Complex.re (hc 1)
  have h2 := congrArg Complex.re (hc 2)
  simp [cross_apply, ofRealVec] at h0 h1 h2
  have hba : b = σ • (n ⨯₃ a) := by
    funext k
    fin_cases k <;> simp [cross_apply, ha, hb]
    · linear_combination -σ * h0 - (ε 0).im * hσ
    · linear_combination -σ * h1 - (ε 1).im * hσ
    · linear_combination -σ * h2 - (ε 2).im * hσ
  have hna : n ⬝ᵥ a = 0 := by
    have := congrArg Complex.re h.dir_dotProduct
    simpa [dotProduct, Fin.sum_univ_three, ofRealVec, ha] using this
  have hbb : b ⬝ᵥ b = a ⬝ᵥ a := by
    rw [hba, smul_dotProduct, dotProduct_smul, cross_dot_cross, hn, hna,
      dotProduct_comm a n, hna, smul_eq_mul, smul_eq_mul]
    linear_combination (a ⬝ᵥ a) * hσ
  have haa : a ⬝ᵥ a = 1 / 2 := by
    have h3 := congrArg Complex.re h.unit
    have e : (star ε ⬝ᵥ ε).re = a ⬝ᵥ a + b ⬝ᵥ b := by
      simp [dotProduct, Fin.sum_univ_three, ha, hb]
      ring
    rw [e, hbb, one_re] at h3
    linarith
  have hab : a ⬝ᵥ b = 0 := by
    rw [hba, dotProduct_smul, dot_cross_self, smul_zero]
  have hnb : n ⬝ᵥ b = 0 := by
    rw [hba, dotProduct_smul, dot_self_cross, smul_zero]
  -- completeness of the frame `√2 a`, `√2 b`, `n`
  have hr : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  set f : Fin 3 → Fin 3 → ℝ := ![√2 • a, √2 • b, n] with hf
  have horth : ∀ k l, f k ⬝ᵥ f l = if k = l then 1 else 0 := by
    intro k l
    have e1 : a ⬝ᵥ n = 0 := by rw [dotProduct_comm, hna]
    have e2 : b ⬝ᵥ n = 0 := by rw [dotProduct_comm, hnb]
    have e3 : b ⬝ᵥ a = 0 := by rw [dotProduct_comm, hab]
    fin_cases k <;> fin_cases l <;>
      simp [hf, smul_dotProduct, dotProduct_smul, hna, hnb, hab, e1, e2, e3, hn, haa, hbb] <;>
      linear_combination (1 / 2 : ℝ) * hr
  have hsym : ∀ i j, a i * a j + b i * b j = ((if i = j then 1 else 0) - n i * n j) / 2 := by
    intro i j
    have h3 := sum_mul_of_orthonormal f horth i j
    simp only [Fin.sum_univ_three, hf, cons_val_zero, cons_val_one, cons_val, Pi.smul_apply,
      smul_eq_mul] at h3
    linear_combination (1 / 2 : ℝ) * h3 - (a i * a j + b i * b j) / 2 * hr
  -- the antisymmetric part is `b × a`
  have hx : b ⨯₃ a = -(σ / 2) • n := by
    have e : (n ⨯₃ a) ⨯₃ a = -((1 / 2 : ℝ) • n) := by
      rw [← cross_anticomm, cross_cross_eq_smul_sub_smul', hna, haa,
        zero_smul, sub_zero]
    rw [hba, map_smul, LinearMap.smul_apply, e]
    module
  have hanti : ∀ i j, b i * a j - a i * b j
      = -(σ / 2) * !![0, n 2, -n 1; -n 2, 0, n 0; n 1, -n 0, 0] i j := by
    have k0 := congrFun hx 0
    have k1 := congrFun hx 1
    have k2 := congrFun hx 2
    simp [cross_apply] at k0 k1 k2
    intro i j
    fin_cases i <;> fin_cases j <;> simp
    · ring
    · linear_combination k2
    · linear_combination -k1
    · linear_combination -k2
    · ring
    · linear_combination k0
    · linear_combination k1
    · linear_combination -k0
    · ring
  have e : ε i * conj (ε j)
      = ((a i * a j + b i * b j : ℝ) : ℂ) + I * ((b i * a j - a i * b j : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [ha, hb]
    ring
  have hite : (((if i = j then 1 else 0 : ℝ)) : ℂ) = if i = j then 1 else 0 := by
    split_ifs <;> simp
  rw [e, hsym, hanti, ← hite]
  push_cast
  ring

/-- **The product of two circular unit vectors**: `|ε·ε'|² = ((1 - σσ' n·n')/2)²`. -/
theorem normSq_dotProduct (h : IsCircularVec n σ ε) (h' : IsCircularVec n' σ' ε') :
    normSq (ε ⬝ᵥ ε') = ((1 - σ * σ' * (n ⬝ᵥ n')) / 2) ^ 2 := by
  have e : (normSq (ε ⬝ᵥ ε') : ℂ)
      = ∑ i, ∑ j, (ε i * conj (ε j)) * (ε' i * conj (ε' j)) := by
    rw [← mul_conj, dotProduct, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  have hn : (n 0 : ℂ) * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    have := h.unit_dir
    rw [dotProduct, Fin.sum_univ_three] at this
    exact_mod_cast this
  have hn' : (n' 0 : ℂ) * n' 0 + n' 1 * n' 1 + n' 2 * n' 2 = 1 := by
    have := h'.unit_dir
    rw [dotProduct, Fin.sum_univ_three] at this
    exact_mod_cast this
  have hσ : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast h.sign_sq
  have hσ' : (σ' : ℂ) ^ 2 = 1 := by exact_mod_cast h'.sign_sq
  apply ofReal_injective
  rw [e]
  simp only [h.mul_star, h'.mul_star, Fin.sum_univ_three, dotProduct]
  simp
  ring_nf
  simp only [I_sq, hσ, hσ']
  linear_combination (-(1 / 4 : ℂ)) * hn - (1 / 4 : ℂ) * hn'

/-- The conjugate of a circular unit vector has the opposite sign. -/
theorem conj_vec (h : IsCircularVec n σ ε) : IsCircularVec n (-σ) (star ε) where
  unit_dir := h.unit_dir
  sign_sq := by rw [neg_sq, h.sign_sq]
  cross_eq := by
    have e : ofRealVec n ⨯₃ star ε = star (ofRealVec n ⨯₃ ε) := by
      funext i
      fin_cases i <;> simp [cross_apply, ofRealVec]
    rw [e, h.cross_eq, star_smul]
    simp
  unit := by
    have h1 := h.unit
    rw [star_star, dotProduct_comm]
    exact h1

/-- **Uniqueness up to a factor**: a vector that is circular about `n` with the sign `σ` is a
multiple of a circular unit vector. -/
theorem eq_smul (h : IsCircularVec n σ ε) (h' : IsCircularVec n σ ε') :
    ε' = (star ε ⬝ᵥ ε') • ε := by
  have hσ : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast h.sign_sq
  have hd := h'.dir_dotProduct
  have hc : ∀ k, (ofRealVec n ⨯₃ ε') k = -(I * σ) * ε' k := fun k => by
    rw [h'.cross_eq, Pi.smul_apply, smul_eq_mul]
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp [cross_apply, ofRealVec] at h0 h1 h2
  simp [ofRealVec, dotProduct, Fin.sum_univ_three] at hd
  funext i
  have e : (star ε ⬝ᵥ ε') * ε i = ∑ j, (ε i * conj (ε j)) * ε' j := by
    rw [dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.star_apply, starRingEnd_apply]
    ring
  rw [Pi.smul_apply, smul_eq_mul, e]
  simp only [h.mul_star, Fin.sum_univ_three]
  fin_cases i <;> simp
  · linear_combination (n 0 : ℂ) / 2 * hd - I * σ / 2 * h0
      - ε' 0 / 2 * hσ + ε' 0 * (σ : ℂ) ^ 2 / 2 * I_sq
  · linear_combination (n 1 : ℂ) / 2 * hd - I * σ / 2 * h1
      - ε' 1 / 2 * hσ + ε' 1 * (σ : ℂ) ^ 2 / 2 * I_sq
  · linear_combination (n 2 : ℂ) / 2 * hd - I * σ / 2 * h2
      - ε' 2 / 2 * hσ + ε' 2 * (σ : ℂ) ^ 2 / 2 * I_sq

end IsCircularVec

/-- **`(e₁ + iσ e₂)/√2` is a circular unit vector** about `n = e₃`, for a right-handed frame. -/
theorem isCircularVec_frame {e₁ e₂ n : Fin 3 → ℝ} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hn : n ⬝ᵥ n = 1) (h1 : e₁ ⬝ᵥ e₁ = 1) (h2 : e₂ ⬝ᵥ e₂ = 1) (h12 : e₁ ⬝ᵥ e₂ = 0)
    (hc1 : n ⨯₃ e₁ = e₂) (hc2 : n ⨯₃ e₂ = -e₁) :
    IsCircularVec n σ (((√2 : ℝ) : ℂ)⁻¹ • (ofRealVec e₁ + (I * σ) • ofRealVec e₂)) where
  unit_dir := hn
  sign_sq := hσ
  cross_eq := by
    have hcr : ∀ x : Fin 3 → ℝ, ofRealVec n ⨯₃ ofRealVec x = ofRealVec (n ⨯₃ x) := fun x => by
      funext i
      fin_cases i <;> simp [cross_apply, ofRealVec]
    have hneg : ofRealVec (-e₁) = -ofRealVec e₁ := by
      funext i
      simp [ofRealVec]
    have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    have e : (I * σ) * (I * σ) = -1 := by linear_combination (σ : ℂ) ^ 2 * I_sq - hσ'
    rw [map_smul, map_add, map_smul, hcr, hcr, hc1, hc2, hneg, smul_comm (-(I * σ))]
    congr 1
    rw [smul_add, smul_smul, neg_mul, e, neg_neg, one_smul]
    module
  unit := by
    have hr : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt zero_le_two
    have hσ' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    have hre : ∀ x y : Fin 3 → ℝ, ofRealVec x ⬝ᵥ ofRealVec y = ((x ⬝ᵥ y : ℝ) : ℂ) := fun x y => by
      simp [dotProduct, ofRealVec]
    have hst : ∀ x : Fin 3 → ℝ, star (ofRealVec x) = ofRealVec x := fun x => by
      funext i
      simp [ofRealVec]
    have h21 : e₂ ⬝ᵥ e₁ = 0 := by rw [dotProduct_comm, h12]
    have hs : star (((√2 : ℝ) : ℂ)⁻¹) = ((√2 : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, conj_ofReal]
    have hIσ : star (I * (σ : ℂ)) = -(I * σ) := by simp
    rw [star_smul, star_add, star_smul, hst, hst, hs, hIσ]
    simp only [smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, hre, h1, h2,
      h12, h21, smul_eq_mul, ofReal_one, ofReal_zero, mul_zero, add_zero, zero_add, mul_one]
    have hr0 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
    field_simp
    rw [hr]
    linear_combination hσ' - (σ : ℂ) ^ 2 * I_sq

/-- **Circular unit vectors exist** about every unit vector, for both signs. -/
theorem exists_isCircularVec {n : Fin 3 → ℝ} {σ : ℝ} (hn : n ⬝ᵥ n = 1) (hσ : σ ^ 2 = 1) :
    ∃ ε, IsCircularVec n σ ε := by
  obtain ⟨e, h2, -, h12, h20, horth⟩ := exists_rightHandedFrame n hn
  subst h2
  refine ⟨_, isCircularVec_frame (e₁ := e 0) (e₂ := e 1) hσ hn (by rw [horth, ite_eq_left rfl])
    (by rw [horth, ite_eq_left rfl]) (by rw [horth, ite_eq_right (by decide)]) h20 ?_⟩
  rw [← cross_anticomm, h12]

end PhysicsMath.Mathematics
