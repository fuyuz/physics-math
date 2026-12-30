module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import PhysicsMath.Mathematics.PauliExchange

/-!
# The sum of many spins ½

The states of `N` spins ½ with a further degree of freedom in a complex inner product space `V` are
the families `ψ s ∈ V` indexed by the words `s` of spins. The components `J_k = ∑_i σ_k(i)/2` of
the total spin are symmetric, and `J_x² + J_y² + J_z² ≤ (N/2)(N/2 + 1)`: the product `S_i·S_j` of
two spins is `P_ij/2 - 1/4` with the exchange `P_ij`, which does not change the norm. No physical
assumption is used.

## Main definitions
- `spinAt k i`, `totalSpinAt k`

## Main results
- `inner_totalSpinAt`: the components of the total spin are symmetric
- `sum_norm_sq_totalSpinAt_le`: **`J² ≤ (N/2)(N/2 + 1)`**
- `totalSpinAt_two`: `J_z` is diagonal
- `inner_spinAt_product`: the mean values in a product state
-/

@[expose] public section

open Matrix Complex
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℂ V]

/-- The states of the spins at the sites `ι` with values in `V`. -/
abbrev SpinWords (ι V : Type*) := PiLp 2 fun _ : ι → Fin 2 => V

/-- The component `k` of the spin `σ_k/2` at the site `i`. -/
noncomputable def spinAt (k : Fin 3) (i : ι) : SpinWords ι V →ₗ[ℂ] SpinWords ι V where
  toFun ψ := WithLp.toLp 2 fun s =>
    ∑ x, (pauliSigma k (s i) x / 2) • ψ (Function.update s i x)
  map_add' ψ φ := by
    ext s
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext s
    simp [smul_comm c]

omit [Fintype ι] in
theorem spinAt_apply (k : Fin 3) (i : ι) (ψ : SpinWords ι V) (s : ι → Fin 2) :
    spinAt k i ψ s = ∑ x, (pauliSigma k (s i) x / 2) • ψ (Function.update s i x) := rfl

/-- The component `k` of the total spin. -/
noncomputable def totalSpinAt (k : Fin 3) : SpinWords ι V →ₗ[ℂ] SpinWords ι V :=
  ∑ i, spinAt k i

omit [Fintype ι] in
/-- Exchanging the value of the spin at `i` with a given value. -/
private def flipEquiv (i : ι) : (ι → Fin 2) × Fin 2 ≃ (ι → Fin 2) × Fin 2 :=
  Function.Involutive.toPerm (fun p => (Function.update p.1 i p.2, p.1 i)) fun p => by
    simp [Function.update_idem, Function.update_eq_self]

theorem inner_spinAt (k : Fin 3) (i : ι) (ψ φ : SpinWords ι V) :
    ⟪spinAt k i ψ, φ⟫_ℂ = ⟪ψ, spinAt k i φ⟫_ℂ := by
  simp only [PiLp.inner_apply, spinAt_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (flipEquiv i) _ _ fun p => ?_
  have h : conj (pauliSigma k (p.1 i) p.2) = pauliSigma k p.2 (p.1 i) := by
    rw [starRingEnd_apply]
    exact (isHermitian_pauliSigma k).apply p.2 (p.1 i)
  change conj (pauliSigma k (p.1 i) p.2 / 2) * ⟪ψ (Function.update p.1 i p.2), φ p.1⟫_ℂ
    = pauliSigma k (Function.update p.1 i p.2 i) (p.1 i) / 2
      * ⟪ψ (Function.update p.1 i p.2), φ (Function.update (Function.update p.1 i p.2) i (p.1 i))⟫_ℂ
  rw [Function.update_self, Function.update_idem, Function.update_eq_self, map_div₀, h,
    map_ofNat]

/-- The components of the total spin are symmetric. -/
theorem inner_totalSpinAt (k : Fin 3) (ψ φ : SpinWords ι V) :
    ⟪totalSpinAt k ψ, φ⟫_ℂ = ⟪ψ, totalSpinAt k φ⟫_ℂ := by
  simp only [totalSpinAt, LinearMap.sum_apply, sum_inner, inner_sum, inner_spinAt]

omit [Fintype ι] in
/-- `S_i·S_i = 3/4`. -/
private theorem sum_spinAt_sq (i : ι) (ψ : SpinWords ι V) :
    ∑ k, spinAt k i (spinAt k i ψ) = (3 / 4 : ℂ) • ψ := by
  have h : ∀ k : Fin 3, spinAt k i (spinAt k i ψ) = (1 / 4 : ℂ) • ψ := by
    intro k
    ext s
    have sq : ∀ a b : Fin 2, ∑ x, pauliSigma k a x * pauliSigma k x b
        = if a = b then 1 else 0 := by
      intro a b
      fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [pauliSigma, Fin.sum_univ_two]
    simp only [spinAt_apply, Function.update_self, Function.update_idem, Finset.smul_sum,
      smul_smul, PiLp.smul_apply]
    rw [Finset.sum_comm]
    have e : ∀ y, ∑ x, (pauliSigma k (s i) x / 2 * (pauliSigma k x y / 2))
        • ψ (Function.update s i y)
        = ((if s i = y then 1 else 0) / 4 : ℂ) • ψ (Function.update s i y) := by
      intro y
      rw [← Finset.sum_smul, ← sq, Finset.sum_div]
      exact congrArg (· • _) (Finset.sum_congr rfl fun x _ => by ring)
    simp only [e, ite_div, zero_div, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, Function.update_eq_self]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul]
  norm_num

/-- The exchange of the spins `i` and `j`. -/
noncomputable def exchangeSpins (i j : ι) (ψ : SpinWords ι V) : SpinWords ι V :=
  WithLp.toLp 2 fun s => ψ (s ∘ Equiv.swap i j)

omit [InnerProductSpace ℂ V] in
theorem norm_exchangeSpins (i j : ι) (ψ : SpinWords ι V) : ‖exchangeSpins i j ψ‖ = ‖ψ‖ := by
  have h : ‖exchangeSpins i j ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Equiv.sum_comp ((Equiv.swap i j).arrowCongr (Equiv.refl (Fin 2)))
      fun s => ‖ψ s‖ ^ 2
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

omit [Fintype ι] in
/-- `S_i·S_j = P_ij/2 - 1/4` for two different spins. -/
private theorem sum_spinAt_mul {i j : ι} (hij : i ≠ j) (ψ : SpinWords ι V) :
    ∑ k, spinAt k i (spinAt k j ψ) = (1 / 2 : ℂ) • exchangeSpins i j ψ - (1 / 4 : ℂ) • ψ := by
  ext s
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun f => ?_
  have h := spinSpin_eq_swap hij (fun t => f (ψ t)) s
  have e : f ((∑ k, spinAt k i (spinAt k j ψ)) s) = spinSpin i j (fun t => f (ψ t)) s := by
    simp only [spinSpin, Finset.mul_sum, WithLp.ofLp_sum, Finset.sum_apply, spinAt_apply,
      map_sum, map_smul, smul_eq_mul, Function.update_of_ne hij.symm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [map_sub, e, h]
  simp only [exchangeSpins, PiLp.sub_apply, PiLp.smul_apply, map_sub, map_smul, smul_eq_mul]
  ring

/-- **The total spin of `N` spins ½** obeys `J² ≤ (N/2)(N/2 + 1)`. -/
theorem sum_norm_sq_totalSpinAt_le (ψ : SpinWords ι V) :
    ∑ k, ‖totalSpinAt k ψ‖ ^ 2
      ≤ (Fintype.card ι / 2) * (Fintype.card ι / 2 + 1) * ‖ψ‖ ^ 2 := by
  set N := Fintype.card ι with hN
  have expand : ∑ k, ‖totalSpinAt k ψ‖ ^ 2
      = ∑ i, ∑ j, (⟪ψ, ∑ k, spinAt k i (spinAt k j ψ)⟫_ℂ).re := by
    have h : ∀ k, ‖totalSpinAt k ψ‖ ^ 2
        = ∑ i, ∑ j, (⟪ψ, spinAt k i (spinAt k j ψ)⟫_ℂ).re := by
      intro k
      rw [@norm_sq_eq_re_inner ℂ]
      simp only [totalSpinAt, LinearMap.sum_apply, sum_inner, inner_sum, inner_spinAt]
      rw [map_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => map_sum _ _ _
    simp only [h, inner_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hψ : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := (@norm_sq_eq_re_inner ℂ _ _ _ _ ψ).symm
  have term : ∀ i j, (⟪ψ, ∑ k, spinAt k i (spinAt k j ψ)⟫_ℂ).re
      ≤ (if i = j then 1 / 2 * ‖ψ‖ ^ 2 else 0) + 1 / 4 * ‖ψ‖ ^ 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, sum_spinAt_sq, inner_smul_right]
      have e : (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by norm_num
      rw [e, Complex.re_ofReal_mul, hψ]
      linarith
    · rw [ite_eq_right hij, sum_spinAt_mul hij, inner_sub_right, inner_smul_right,
        inner_smul_right]
      have e1 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      have e2 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
      rw [e1, e2, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hψ]
      have h : (⟪ψ, exchangeSpins i j ψ⟫_ℂ).re ≤ ‖ψ‖ ^ 2 := by
        refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq ?_)
        rw [norm_exchangeSpins, sq]
      linarith
  rw [expand]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => term i j).trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, ← hN, nsmul_eq_mul]
  ring

/-- The third component of the total spin of the word `s`. -/
noncomputable def wordSpin (s : ι → Fin 2) : ℝ :=
  ∑ i, if s i = 0 then 1 / 2 else -(1 / 2)

omit [DecidableEq ι] in
theorem abs_wordSpin_le (s : ι → Fin 2) : |wordSpin s| ≤ Fintype.card ι / 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ i : ι, |if s i = 0 then (1 / 2 : ℝ) else -(1 / 2)| = 1 / 2 := fun i => by
    split_ifs <;> norm_num
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

theorem totalSpinAt_two (ψ : SpinWords ι V) (s : ι → Fin 2) :
    totalSpinAt 2 ψ s = (wordSpin s : ℂ) • ψ s := by
  have h : ∀ i, spinAt 2 i ψ s
      = ((if s i = 0 then 1 / 2 else -(1 / 2) : ℝ) : ℂ) • ψ s := by
    intro i
    rw [spinAt_apply, Fin.sum_univ_two]
    have hu : Function.update s i (s i) = s := Function.update_eq_self i s
    rcases Fin.exists_fin_two.1 ⟨s i, rfl⟩ with h | h
    all_goals
      rw [h] at hu ⊢
      rw [hu]
      simp [pauliSigma, neg_div]
  simp only [totalSpinAt, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, h, wordSpin,
    Complex.ofReal_sum, Finset.sum_smul]

/-! ### Product states -/

/-- The product state `ψ s = (∏_i u(s i)) v`. -/
noncomputable def productState (u : Fin 2 → ℂ) (v : V) : SpinWords ι V :=
  WithLp.toLp 2 fun s => (∏ i, u (s i)) • v

theorem sum_prod_word (f : ι → Fin 2 → ℂ) : ∑ s : ι → Fin 2, ∏ i, f i (s i) = ∏ i, ∑ x, f i x :=
  (Fintype.prod_sum f).symm

theorem inner_productState (u : Fin 2 → ℂ) (hu : ∑ x, conj (u x) * u x = 1) (v w : V) :
    ⟪productState (ι := ι) u v, productState u w⟫_ℂ = ⟪v, w⟫_ℂ := by
  have h : ∑ s : ι → Fin 2, ∏ i, conj (u (s i)) * u (s i) = 1 := by
    rw [sum_prod_word fun _ x => conj (u x) * u x]
    simp only [hu, Finset.prod_const_one]
  simp only [productState, PiLp.inner_apply, inner_smul_left, inner_smul_right, map_prod,
    ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.sum_mul]
  rw [show ∑ s : ι → Fin 2, ∏ i, u (s i) * conj (u (s i)) = 1 by
    simpa only [mul_comm] using h, one_mul]

/-- The mean value of a spin component in a normalized product state is `⟨u, σ_k u⟩/2`. -/
theorem inner_spinAt_product (u : Fin 2 → ℂ) (hu : ∑ x, conj (u x) * u x = 1) (v w : V)
    (k : Fin 3) (i : ι) :
    ⟪productState u v, spinAt k i (productState u w)⟫_ℂ
      = (∑ x, ∑ y, conj (u x) * pauliSigma k x y / 2 * u y) * ⟪v, w⟫_ℂ := by
  set f : ι → Fin 2 → ℂ := fun j x =>
    if j = i then conj (u x) * ∑ y, pauliSigma k x y / 2 * u y else conj (u x) * u x with hf
  have key : ∀ s : ι → Fin 2,
      ⟪productState u v s, spinAt k i (productState u w) s⟫_ℂ = (∏ j, f j (s j)) * ⟪v, w⟫_ℂ := by
    intro s
    have upd : ∀ y, ∏ j, u (Function.update s i y j)
        = u y * ∏ j ∈ Finset.univ.erase i, u (s j) := by
      intro y
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
      refine congrArg _ (Finset.prod_congr rfl fun j hj => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have split : ∏ j, f j (s j) = (conj (u (s i)) * ∑ y, pauliSigma k (s i) y / 2 * u y)
        * ∏ j ∈ Finset.univ.erase i, conj (u (s j)) * u (s j) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      refine congrArg₂ (· * ·) (by simp only [hf, ite_true])
        (Finset.prod_congr rfl fun j hj => ?_)
      simp only [hf, ite_eq_right (Finset.ne_of_mem_erase hj)]
    have val : spinAt k i (productState u w) s
        = ((∑ y, pauliSigma k (s i) y / 2 * u y) * ∏ j ∈ Finset.univ.erase i, u (s j)) • w := by
      simp only [spinAt_apply, productState, smul_smul, upd, Finset.sum_mul, Finset.sum_smul,
        mul_assoc]
    have val' : productState u v s
        = (u (s i) * ∏ j ∈ Finset.univ.erase i, u (s j)) • v :=
      congrArg (· • v) (Finset.mul_prod_erase _ (fun j => u (s j)) (Finset.mem_univ i)).symm
    rw [val, val', inner_smul_left, inner_smul_right, split, map_mul, map_prod,
      Finset.prod_mul_distrib]
    ring
  rw [PiLp.inner_apply]
  simp only [key, ← Finset.sum_mul]
  rw [sum_prod_word f, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have rest : ∏ j ∈ Finset.univ.erase i, ∑ x, f j x = 1 :=
    Finset.prod_eq_one fun j hj => by
      simp only [hf, ite_eq_right (Finset.ne_of_mem_erase hj)]
      exact hu
  rw [rest, mul_one]
  refine congrArg (· * _) (Finset.sum_congr rfl fun x _ => ?_)
  simp only [hf, ite_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

end PhysicsMath.Mathematics
