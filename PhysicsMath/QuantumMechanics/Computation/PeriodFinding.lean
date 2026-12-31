module

public import PhysicsMath.Mathematics.FractionSeparation
public import PhysicsMath.QuantumMechanics.Computation.Fourier

/-!
# Finding the period of a function

The quantum part of Shor's algorithm in the case that the period `r` divides the size `N` of the
first register. The function `f : ZMod N → β` takes equal values exactly at arguments that agree
modulo `r`. It is called into a second register on the uniform superposition of the first one, the
first register is transformed with the Fourier transform and measured. The outcome is one of the
`r` multiples `y` of `N/r`, each with the probability `1/r`; so `y/N = c/r` for a uniformly random
`c`.

## Physical assumptions
None beyond the postulates of quantum mechanics. That `f` can be called as the unitary operator
`callOracle f` is an input that describes the system.

## Main definitions
- `callOracle f`: `|a, b⟩ ↦ |a, b + f a⟩`
- `periodState f`: the state before the measurement

## Main results
- `born_periodState`: **the outcome `y` has the probability `1/r` if `r y = 0` and zero otherwise**
- `natCast_mul_eq_zero_iff_dvd`, `card_filter_natCast_mul_eq_zero`: these are the `r` multiples of
  `N/r`
- `pow_val_eq_pow_val_iff`: the function `a ↦ uᵃ` of Shor's algorithm has the period `orderOf u`

Reading `c/r` off an approximate value, which is needed when `r` does not divide `N`, uses
`Mathematics.eq_of_abs_sub_le` and `Mathematics.exists_eq_convergent_of_abs_sub_le`.

## Not covered
The probabilities when `r` does not divide `N`, the number of repetitions that are needed, and the
number of elementary gates.

## References
- P. W. Shor, *Polynomial-Time Algorithms for Prime Factorization and Discrete Logarithms on a
  Quantum Computer*, SIAM J. Comput. 26, 1484 (1997), doi 10.1137/S0097539795293172
-/

@[expose] public section

open scoped ComplexConjugate

namespace PhysicsMath.QuantumMechanics.Computation

open Foundations Mathematics

variable {N r : ℕ} [NeZero N] {β : Type*} [AddCommGroup β] [Fintype β] [DecidableEq β]

/-- Calling `f` into the second register, `|a, b⟩ ↦ |a, b + f a⟩`. -/
noncomputable def callOracle (f : ZMod N → β) :
    EuclideanSpace ℂ (ZMod N × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod N × β) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    { toFun := fun q => (q.1, q.2 + f q.1)
      invFun := fun q => (q.1, q.2 - f q.1)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }

omit [DecidableEq β] in
/-- The components after the call. -/
theorem callOracle_apply (f : ZMod N → β) (ψ : EuclideanSpace ℂ (ZMod N × β)) (a : ZMod N)
    (b : β) : callOracle f ψ (a, b) = ψ (a, b - f a) := rfl

variable (N β) in
/-- The uniform superposition in the first register, and `0` in the second one. -/
noncomputable def periodStart : State (EuclideanSpace ℂ (ZMod N × β)) :=
  ⟨WithLp.toLp 2 fun q => if q.2 = 0 then (((√N)⁻¹ : ℝ) : ℂ) else 0, by
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have hsq : ‖(WithLp.toLp 2 fun q : ZMod N × β =>
        if q.2 = 0 then (((√N)⁻¹ : ℝ) : ℂ) else 0)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right, Finset.sum_eq_single 0]
      · simp only [ite_true, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg N), Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul]
        exact mul_inv_cancel₀ hN
      · intro b _ hb
        simp [hb]
      · simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq⟩

/-- The state after calling `f` and transforming the first register. -/
noncomputable def periodState (f : ZMod N → β) : State (EuclideanSpace ℂ (ZMod N × β)) :=
  ⟨unitaryOnFirst (fourierUnitary N) (callOracle f (periodStart N β).vec), by
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, State.norm_vec]⟩

/-- The amplitude of `(y, b)` is the sum of the phases over the arguments with `f a = b`. -/
theorem periodState_apply (f : ZMod N → β) (y : ZMod N) (b : β) :
    (periodState f).vec (y, b)
      = (N : ℂ)⁻¹ * ∑ a, if f a = b then ZMod.stdAddChar (a * y) else 0 := by
  change unitaryOnFirst (fourierUnitary N) _ (y, b) = _
  rw [unitaryOnFirst_apply, fourierUnitary_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (if b - f a = 0 then (((√N)⁻¹ : ℝ) : ℂ) else 0) * _ = _
  by_cases h : f a = b
  · rw [ite_eq_left (sub_eq_zero.mpr h.symm), ite_eq_left h, ← mul_assoc,
      inv_sqrt_natCast_mul_self]
  · rw [ite_eq_right (mt sub_eq_zero.mp (Ne.symm h)), ite_eq_right h, zero_mul, mul_zero]

/-- The squared amplitudes summed over the second register: a sum over pairs of arguments with the
same value. -/
theorem sum_norm_sq_periodState (f : ZMod N → β) (y : ZMod N) :
    ((∑ b, ‖(periodState f).vec (y, b)‖ ^ 2 : ℝ) : ℂ) = ((N : ℂ)⁻¹) ^ 2
      * ∑ a, ∑ d, if f (a + d) = f a then ZMod.stdAddChar (d * y) else 0 := by
  have h : ∀ b, ((‖(periodState f).vec (y, b)‖ ^ 2 : ℝ) : ℂ) = ((N : ℂ)⁻¹) ^ 2
      * ∑ a, ∑ a', if f a = b then
          (if f a' = b then ZMod.stdAddChar ((a' - a) * y) else 0) else 0 := fun b => by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', periodState_apply, map_mul, map_inv₀,
      Complex.conj_natCast, mul_mul_mul_comm, ← sq, map_sum, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [sub_mul, sub_eq_neg_add, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    split_ifs <;> simp
  rw [Complex.ofReal_sum]
  simp only [h]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, ← Equiv.sum_comp (Equiv.addLeft a)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [add_sub_cancel_left]

/-- The kernel of the reduction `ZMod N → ZMod r` has `N/r` elements. -/
private theorem card_ker_castHom (hr : r ∣ N) :
    Nat.card (ZMod.castHom hr (ZMod r)).toAddMonoidHom.ker = N / r := by
  have hr0 : r ≠ 0 := fun h => NeZero.ne N (Nat.eq_zero_of_zero_dvd (h ▸ hr))
  have : NeZero r := ⟨hr0⟩
  set g := (ZMod.castHom hr (ZMod r)).toAddMonoidHom with hg
  have h := g.ker.card_mul_index
  rw [AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top_of_surjective g (ZMod.castHom_surjective hr),
    AddSubgroup.card_top, Nat.card_zmod, Nat.card_zmod] at h
  exact (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hr0) h.symm).symm

/-- The character `d ↦ e^(2πidy/N)` is trivial on the multiples of `r` exactly if `r y = 0`. -/
private theorem forall_stdAddChar_eq_one_iff (hr : r ∣ N) (y : ZMod N) :
    (∀ d : ZMod N, ZMod.castHom hr (ZMod r) d = 0 → ZMod.stdAddChar (d * y) = 1)
      ↔ (r : ZMod N) * y = 0 := by
  have : NeZero r := ⟨fun h => NeZero.ne N (Nat.eq_zero_of_zero_dvd (h ▸ hr))⟩
  constructor
  · intro h
    refine ZMod.injective_stdAddChar ?_
    rw [h r (by rw [map_natCast, ZMod.natCast_self]), AddChar.map_zero_eq_one]
  · intro h d hd
    have hdvd : r ∣ d.val := by
      rwa [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom hr (ZMod r)),
        ZMod.natCast_zmod_val]
    obtain ⟨c, hc⟩ := hdvd
    have hd' : d = r * c := by rw [← ZMod.natCast_zmod_val d, hc, Nat.cast_mul]
    rw [hd', mul_right_comm, h, zero_mul, AddChar.map_zero_eq_one]

/-- The sum of the characters over the multiples of `r`. -/
private theorem sum_stdAddChar_castHom (hr : r ∣ N) (y : ZMod N) :
    (∑ d, if ZMod.castHom hr (ZMod r) d = 0 then ZMod.stdAddChar (d * y) else 0)
      = if (r : ZMod N) * y = 0 then ((N / r : ℕ) : ℂ) else 0 := by
  classical
  set K := (ZMod.castHom hr (ZMod r)).toAddMonoidHom.ker with hK
  set χ : AddChar K ℂ := ZMod.stdAddChar.compAddMonoidHom
    ((AddMonoidHom.mulRight y).comp K.subtype) with hχ
  have h0 : χ = 0 ↔ (r : ZMod N) * y = 0 := by
    rw [← forall_stdAddChar_eq_one_iff hr y, AddChar.eq_zero_iff]
    exact ⟨fun h d hd => h ⟨d, hd⟩, fun h d => h d.1 d.2⟩
  have hsum : (∑ d, if ZMod.castHom hr (ZMod r) d = 0 then ZMod.stdAddChar (d * y) else 0)
      = ∑ d : K, χ d := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _
      (fun d => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ d))) _
  have hc : Nat.card K = N / r := card_ker_castHom hr
  rw [hsum, AddChar.sum_eq_ite, ← Nat.card_eq_fintype_card, hc]
  exact if_congr h0 rfl rfl

/-- **Period finding**: if `f a = f b` exactly for `a ≡ b mod r`, the measurement of the first
register gives the outcome `y` with the probability `1/r` if `r y = 0`, and never otherwise. -/
theorem born_periodState (hr : r ∣ N) {f : ZMod N → β}
    (hf : ∀ a b, f a = f b ↔ ZMod.castHom hr (ZMod r) a = ZMod.castHom hr (ZMod r) b)
    {p : ZMod N → ℝ} (hp : IsBornDistribution (readRegister Prod.fst) (periodState f) p)
    (y : ZMod N) : p y = if (r : ZMod N) * y = 0 then 1 / (r : ℝ) else 0 := by
  have hp' : p y = ∑ b, ‖(periodState f).vec (y, b)‖ ^ 2 := by
    rw [hp.readRegister_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  have hin : ∀ a, (∑ d, if f (a + d) = f a then ZMod.stdAddChar (d * y) else 0)
      = if (r : ZMod N) * y = 0 then ((N / r : ℕ) : ℂ) else 0 := fun a => by
    rw [← sum_stdAddChar_castHom hr]
    exact Finset.sum_congr rfl fun d _ => if_congr (by rw [hf, map_add, add_eq_left]) rfl rfl
  refine Complex.ofReal_injective ?_
  rw [hp', sum_norm_sq_periodState]
  simp only [hin, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hr0 : r ≠ 0 := fun h => NeZero.ne N (Nat.eq_zero_of_zero_dvd (h ▸ hr))
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  split_ifs
  · rw [Nat.cast_div hr (by exact_mod_cast hr0)]
    push_cast
    field_simp
  · simp

/-- The outcomes with `r y = 0` are the multiples of `N/r`. -/
theorem natCast_mul_eq_zero_iff_dvd (hr : r ∣ N) (y : ZMod N) :
    (r : ZMod N) * y = 0 ↔ N / r ∣ y.val := by
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => NeZero.ne N (Nat.eq_zero_of_zero_dvd (h ▸ hr))
  have h : (r : ZMod N) * y = ((r * y.val : ℕ) : ZMod N) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [h, ZMod.natCast_eq_zero_iff]
  have h2 : N ∣ r * y.val ↔ r * (N / r) ∣ r * y.val := by rw [Nat.mul_div_cancel' hr]
  exact h2.trans (Nat.mul_dvd_mul_iff_left hr0)

/-- For such an outcome `y/N = c/r` with some `c < r`. -/
theorem exists_val_div_eq (hr : r ∣ N) {y : ZMod N} (hy : (r : ZMod N) * y = 0) :
    ∃ c < r, (y.val : ℚ) / N = c / r := by
  obtain ⟨c, hc⟩ := (natCast_mul_eq_zero_iff_dvd hr y).mp hy
  have hN : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hr0 : r ≠ 0 := fun h => NeZero.ne N (Nat.eq_zero_of_zero_dvd (h ▸ hr))
  have hmul : N / r * r = N := Nat.div_mul_cancel hr
  refine ⟨c, ?_, ?_⟩
  · have h := ZMod.val_lt y
    rw [hc] at h
    exact Nat.lt_of_mul_lt_mul_left (h.trans_eq hmul.symm)
  · rw [div_eq_div_iff hN (by exact_mod_cast hr0), hc]
    exact_mod_cast show N / r * c * r = c * N by rw [mul_right_comm, hmul, mul_comm]

/-- There are exactly `r` such outcomes. -/
theorem card_filter_natCast_mul_eq_zero (hr : r ∣ N) :
    (Finset.univ.filter fun y : ZMod N => (r : ZMod N) * y = 0).card = r := by
  have hr0 : r ≠ 0 := fun h => NeZero.ne N (Nat.eq_zero_of_zero_dvd (h ▸ hr))
  have : NeZero r := ⟨hr0⟩
  have h := IsBornDistribution.sum_eq_one (M := readRegister Prod.fst)
    (ψ := periodState (ZMod.castHom hr (ZMod r)))
    (p := fun y => ‖(readRegister Prod.fst).proj y
      (periodState (ZMod.castHom hr (ZMod r))).vec‖ ^ 2) ⟨fun _ => rfl⟩
  simp only [born_periodState hr (fun _ _ => Iff.rfl) (p := fun y => ‖(readRegister Prod.fst).proj y
      (periodState (ZMod.castHom hr (ZMod r))).vec‖ ^ 2) ⟨fun _ => rfl⟩] at h
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one_div, div_eq_one_iff_eq (by exact_mod_cast hr0)] at h
  exact_mod_cast h

/-- The function `a ↦ uᵃ` for a unit `u` whose order divides `N`, as in Shor's algorithm, has the
period `orderOf u`. -/
theorem pow_val_eq_pow_val_iff {G : Type*} [Monoid G] (u : Gˣ)
    (hr : orderOf u ∣ N) (a b : ZMod N) :
    u ^ a.val = u ^ b.val
      ↔ ZMod.castHom hr (ZMod (orderOf u)) a = ZMod.castHom hr (ZMod (orderOf u)) b := by
  rw [pow_eq_pow_iff_modEq, ← ZMod.natCast_eq_natCast_iff, ← map_natCast
    (ZMod.castHom hr (ZMod (orderOf u))) a.val, ← map_natCast
    (ZMod.castHom hr (ZMod (orderOf u))) b.val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

end PhysicsMath.QuantumMechanics.Computation
