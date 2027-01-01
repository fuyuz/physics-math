module

public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import PhysicsMath.CondensedMatter.QuantumHall.FilledLevel

/-!
# Laughlin's states

Laughlin's trial state `∏_{i<j} (z_i - z_j)^m ∏_i e^{-|z_i|²/4ℓ²}` puts every electron into the
lowest level, has angular momentum `m N(N-1)/2` and occupies `m (N-1) + 1` orbitals: the filling is
`1/m`. It is the densest state of the lowest level that vanishes to order `m` whenever two
electrons meet.

## Physical assumptions
Those of `Basic.lean`; spinless electrons restricted to the lowest level. The statement about the
ground state is one about a **model** interaction that is repulsive exactly for states that do not
vanish to order `m`. The energy gap, the fractional Hall conductance and the fractional charge of
the Coulomb problem are not derived.

## Main definitions
- `laughlinPolynomial N m`: `∏_{i<j} (z_j - z_i)^m`
- `laughlinState p m`: with the Gaussian factor

## Main results
- `laughlinState_one`: for `m = 1` it is the Slater determinant of the filled level
- `laughlinState_lowest_level`: it is in the lowest level in each variable
- `rename_laughlinPolynomial`: the exchange of electrons gives the sign `(sgn σ)^m`
- `laughlinState_rotate`: it has the total angular momentum `m N(N-1)/2`
- `degreeOf_laughlinPolynomial`: the largest angular momentum of one electron is `m (N-1)`
- `tendsto_filling`: the number of electrons per orbital tends to `1/m`
- `laughlinPolynomial_dvd`: **every polynomial divisible by all `(z_j - z_i)^m` is a multiple**
- `eq_smul_laughlinPolynomial`: **the densest such state is Laughlin's**

## References
- R. B. Laughlin, *Anomalous quantum Hall effect: An incompressible quantum fluid with fractionally
  charged excitations*, Phys. Rev. Lett. **50**, 1395 (1983)
- F. D. M. Haldane, *Fractional quantization of the Hall effect: A hierarchy of incompressible
  quantum fluid states*, Phys. Rev. Lett. **51**, 605 (1983)
- S. A. Trugman, S. Kivelson, *Exact results for the fractional quantum Hall effect with general
  interactions*, Phys. Rev. B **31**, 5280 (1985)
-/

@[expose] public section

open Complex MvPolynomial Filter Matrix
open scoped Real Topology

namespace PhysicsMath.CondensedMatter.QuantumHall

variable (p : ChargedParticle) (N m : ℕ)

/-- The polynomial `∏_{i<j} (z_j - z_i)^m`. -/
noncomputable def laughlinPolynomial : MvPolynomial (Fin N) ℂ :=
  (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (X j - X i)) ^ m

/-- **Laughlin's state** `∏_{i<j} (z_j - z_i)^m ∏_i e^{-|z_i|²/4ℓ²}`. -/
noncomputable def laughlinState {N : ℕ} (m : ℕ) (z : Fin N → ℂ) : ℂ :=
  eval z (laughlinPolynomial N m)
    * ∏ i, (Real.exp (-(‖z i‖ ^ 2 / (4 * p.magneticLength ^ 2))) : ℂ)

theorem eval_laughlinPolynomial (z : Fin N → ℂ) :
    eval z (laughlinPolynomial N m) = (∏ i, ∏ j ∈ Finset.Ioi i, (z j - z i)) ^ m := by
  simp [laughlinPolynomial]

/-- For `m = 1` Laughlin's state is the Slater determinant of the first `N` orbitals. -/
theorem laughlinState_one (z : Fin N → ℂ) :
    laughlinState p 1 z = (Matrix.of fun i k : Fin N => orbital p k (z i)).det := by
  rw [det_orbital, laughlinState, eval_laughlinPolynomial, pow_one]

/-- As a function of one electron, Laughlin's state is in the lowest level. -/
theorem laughlinState_lowest_level (z : Fin N → ℂ) (i : Fin N) (r : ℝ × ℝ) :
    let ψ := fun r : ℝ × ℝ => laughlinState p m (Function.update z i (r.1 + r.2 * I))
    kineticX p (linearGauge p (1 / 2)).toFun ψ r
      + I * kineticY p (linearGauge p (1 / 2)).toFun ψ r = 0 := by
  intro ψ
  set c : ℂ := ∏ j ∈ Finset.univ.erase i,
    (Real.exp (-(‖z j‖ ^ 2 / (4 * p.magneticLength ^ 2))) : ℂ) with hc
  set f : ℂ → ℂ := fun w => eval (Function.update z i w) (laughlinPolynomial N m) * c with hf
  have hfd : Differentiable ℂ f := by
    have hu : ∀ j, Differentiable ℂ fun w => Function.update z i w j := by
      intro j
      rcases eq_or_ne j i with rfl | h
      · simp only [Function.update_self]
        exact differentiable_id
      · simp only [Function.update_of_ne h]
        exact differentiable_const _
    refine Differentiable.mul_const ?_ c
    simp only [eval_laughlinPolynomial]
    exact (Differentiable.fun_finsetProd fun a _ =>
      Differentiable.fun_finsetProd fun b _ => (hu b).sub (hu a)).pow m
  have e : ψ = fun r : ℝ × ℝ => f (r.1 + r.2 * I)
      * (Real.exp (-(‖(r.1 : ℂ) + r.2 * I‖ ^ 2 / (4 * p.magneticLength ^ 2))) : ℂ) := by
    funext r
    simp only [ψ, laughlinState, hf, hc]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
    ring
  rw [e]
  exact lowest_level_of_differentiable p hfd r

theorem laughlinPolynomial_eq_det_pow :
    laughlinPolynomial N m
      = (vandermonde (fun i => (X i : MvPolynomial (Fin N) ℂ))).det ^ m := by
  rw [laughlinPolynomial, det_vandermonde]

/-- **Exchange statistics**: a permutation of the electrons multiplies the state by
`(sgn σ)^m`, so it is antisymmetric for odd `m`. -/
theorem rename_laughlinPolynomial (σ : Equiv.Perm (Fin N)) :
    rename σ (laughlinPolynomial N m)
      = ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin N) ℂ) ^ m * laughlinPolynomial N m := by
  have h : (rename σ).toRingHom.mapMatrix
        (vandermonde fun i => (X i : MvPolynomial (Fin N) ℂ))
      = (vandermonde fun i => (X i : MvPolynomial (Fin N) ℂ)).submatrix σ id := by
    ext i j
    simp [vandermonde_apply]
  rw [laughlinPolynomial_eq_det_pow, map_pow, ← mul_pow]
  congr 1
  change (rename σ).toRingHom (det _) = _
  rw [RingHom.map_det, h, det_permute]

private theorem isHomogeneous_sub (i j : Fin N) :
    (X j - X i : MvPolynomial (Fin N) ℂ).IsHomogeneous 1 :=
  (isHomogeneous_X ℂ j).sub (isHomogeneous_X ℂ i)

private theorem sum_card_Ioi : ∑ i : Fin N, (Finset.Ioi i).card = N.choose 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => N - 1 - i), Finset.sum_range_reflect (fun i => i),
    Finset.sum_range_id, Nat.choose_two_right]

theorem isHomogeneous_laughlinPolynomial :
    (laughlinPolynomial N m).IsHomogeneous (N.choose 2 * m) := by
  refine IsHomogeneous.pow ?_ m
  rw [← sum_card_Ioi]
  refine IsHomogeneous.prod _ _ _ fun i _ => ?_
  rw [Finset.card_eq_sum_ones]
  exact IsHomogeneous.prod _ _ _ fun j _ => isHomogeneous_sub N i j

/-- **Total angular momentum** `m N(N-1)/2`: a rotation of all electrons multiplies the state by
the phase `e^{iα m N(N-1)/2}`. -/
theorem laughlinState_rotate (α : ℝ) (z : Fin N → ℂ) :
    laughlinState p m (fun i => exp (I * α) * z i)
      = exp (I * α) ^ (N.choose 2 * m) * laughlinState p m z := by
  have h : ∀ c : ℂ, eval (fun i => c * z i) (laughlinPolynomial N m)
      = c ^ (N.choose 2 * m) * eval z (laughlinPolynomial N m) := by
    intro c
    rw [eval_laughlinPolynomial, eval_laughlinPolynomial, ← sum_card_Ioi, pow_mul,
      ← mul_pow, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (mul_sub _ _ _).symm
  have hn : ∀ w : ℂ, ‖exp (I * α) * w‖ = ‖w‖ := fun w => by
    rw [norm_mul, norm_exp_I_mul_ofReal, one_mul]
  simp only [laughlinState, h, hn, mul_assoc]

private theorem sub_ne_zero_of_lt {i j : Fin N} (h : i < j) :
    (X j - X i : MvPolynomial (Fin N) ℂ) ≠ 0 :=
  sub_ne_zero.2 fun e => h.ne' (X_injective e)

theorem laughlinPolynomial_ne_zero : laughlinPolynomial N m ≠ 0 :=
  pow_ne_zero _ <| Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ hj =>
    sub_ne_zero_of_lt N (Finset.mem_Ioi.1 hj)

private theorem degreeOf_sub {i j : Fin N} (h : i < j) (k : Fin N) :
    degreeOf k (X j - X i : MvPolynomial (Fin N) ℂ)
      = (if k = i then 1 else 0) + if k = j then 1 else 0 := by
  have hX : ∀ a b : Fin N, degreeOf a (X b : MvPolynomial (Fin N) ℂ)
      = if a = b then 1 else 0 := fun a b => degreeOf_X a b
  rcases eq_or_ne k j with rfl | hj
  · rw [sub_eq_add_neg, degreeOf_add_eq_of_degreeOf_lt] <;> simp [hX, degreeOf_neg, h.ne']
  rcases eq_or_ne k i with rfl | hi
  · rw [sub_eq_add_neg, add_comm, degreeOf_add_eq_of_degreeOf_lt] <;>
      simp [hX, degreeOf_neg, h.ne]
  have h0 := degreeOf_sub_le k (X j : MvPolynomial (Fin N) ℂ) (X i)
  rw [hX, hX, ite_eq_right hj, ite_eq_right hi] at h0
  rw [ite_eq_right hi, ite_eq_right hj]
  exact Nat.le_zero.1 h0

/-- **The largest angular momentum of one electron** is `m (N - 1)`. -/
theorem degreeOf_laughlinPolynomial (k : Fin N) :
    degreeOf k (laughlinPolynomial N m) = (N - 1) * m := by
  have h1 : ∀ i : Fin N, ∀ j ∈ Finset.Ioi i, (X j - X i : MvPolynomial (Fin N) ℂ) ≠ 0 :=
    fun i j hj => sub_ne_zero_of_lt N (Finset.mem_Ioi.1 hj)
  have h : degreeOf k (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (X j - X i : MvPolynomial (Fin N) ℂ))
      = N - 1 := by
    rw [degreeOf_prod_eq _ _ fun i _ => Finset.prod_ne_zero_iff.2 (h1 i)]
    have h2 : ∀ i : Fin N, degreeOf k (∏ j ∈ Finset.Ioi i, (X j - X i : MvPolynomial (Fin N) ℂ))
        = (if k = i then (Finset.Ioi i).card else 0) + if i < k then 1 else 0 := by
      intro i
      rw [degreeOf_prod_eq _ _ (h1 i), Finset.sum_congr rfl fun j hj =>
        degreeOf_sub N (Finset.mem_Ioi.1 hj) k, Finset.sum_add_distrib, Finset.sum_const,
        Finset.sum_ite_eq]
      simp only [Finset.mem_Ioi, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ k), Finset.sum_boole, Fin.card_Ioi]
    have : Finset.univ.filter (fun i => i < k) = Finset.Iio k := by
      ext i
      simp
    rw [this, Fin.card_Iio, Nat.cast_id]
    omega
  induction m with
  | zero => simp [laughlinPolynomial]
  | succ m ih =>
    have e : laughlinPolynomial N (m + 1) = laughlinPolynomial N m
        * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (X j - X i) := pow_succ _ _
    rw [e, degreeOf_mul_eq (laughlinPolynomial_ne_zero N m)
      (Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 (h1 i)), ih, h,
      Nat.mul_succ]

/-- **The filling is `1/m`**: `N` electrons use the orbitals `0, …, m (N - 1)`. -/
theorem tendsto_filling (hm : m ≠ 0) :
    Tendsto (fun N : ℕ => (N : ℝ) / (((N : ℝ) - 1) * m + 1)) atTop (𝓝 (1 / m)) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have h : Tendsto (fun N : ℕ => 1 / ((m : ℝ) + (1 - m) * (N : ℝ)⁻¹)) atTop (𝓝 (1 / m)) := by
    have h0 : Tendsto (fun N : ℕ => (m : ℝ) + (1 - m) * (N : ℝ)⁻¹) atTop (𝓝 (m + (1 - m) * 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_nhds_zero_nat.const_mul _)
    rw [mul_zero, add_zero] at h0
    exact tendsto_const_nhds.div h0 hm'
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have e : (m : ℝ) + (1 - m) * (N : ℝ)⁻¹ = (((N : ℝ) - 1) * m + 1) / N := by
    field_simp
    ring
  rw [e, one_div_div]

private theorem irreducible_sub {i j : Fin N} (h : i < j) :
    Irreducible (X j - X i : MvPolynomial (Fin N) ℂ) := by
  have h0 := sub_ne_zero_of_lt N h
  refine irreducible_of_totalDegree_eq_one
    ((isHomogeneous_sub N i j).totalDegree h0) fun c hc => ?_
  refine isUnit_iff_ne_zero.2 fun e => ?_
  have h1 := hc (Finsupp.single j 1)
  rw [e, zero_dvd_iff] at h1
  have hne : Finsupp.single i 1 ≠ Finsupp.single j (1 : ℕ) := fun e' =>
    h.ne (Finsupp.single_left_injective one_ne_zero e')
  have h2 : (X j - X i : MvPolynomial (Fin N) ℂ).coeff (Finsupp.single j 1)
      = 1 - 0 := by
    rw [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_X, coeff_X, ite_eq_left rfl,
      ite_eq_right hne.symm]
  rw [h2, sub_zero] at h1
  exact one_ne_zero h1

/-- A difference `z_j - z_i` divides another difference only if both are of the same pair. -/
private theorem eq_of_sub_dvd_sub {i j k l : Fin N} (h : i < j) (h' : k < l)
    (hd : (X j - X i : MvPolynomial (Fin N) ℂ) ∣ X l - X k) : i = k ∧ j = l := by
  -- evaluate where `z_j = z_i`
  have key : ∀ z : Fin N → ℂ, z j = z i → z l = z k := by
    intro z hz
    have := map_dvd (eval z) hd
    rw [map_sub, map_sub, eval_X, eval_X, eval_X, eval_X, hz, sub_self, zero_dvd_iff,
      sub_eq_zero] at this
    exact this
  set z : Fin N → ℂ := fun a => if a = j then (i : ℕ) else (a : ℕ) with hz
  have hzji : z j = z i := by simp [hz]
  have h1 := key z hzji
  have hf : ∀ a : Fin N, z a = ((if a = j then i else a : Fin N) : ℕ) := fun a => by
    simp only [hz]
    split_ifs <;> rfl
  rw [hf, hf, Nat.cast_inj, Fin.val_inj] at h1
  split_ifs at h1 with hl hk hk
  · omega
  · exact ⟨h1, hl.symm⟩
  · omega
  · exact absurd h1 h'.ne'

/-- **Zeros of order `m` force Laughlin's factor**: a polynomial divisible by `(z_j - z_i)^m` for
every pair `i < j` is a multiple of `∏_{i<j} (z_j - z_i)^m`. -/
theorem laughlinPolynomial_dvd {Q : MvPolynomial (Fin N) ℂ}
    (h : ∀ i j : Fin N, i < j → (X j - X i) ^ m ∣ Q) : laughlinPolynomial N m ∣ Q := by
  have e : laughlinPolynomial N m = ∏ s ∈ Finset.univ.sigma fun i : Fin N => Finset.Ioi i,
      (X s.2 - X s.1) ^ m := by
    rw [laughlinPolynomial, ← Finset.prod_pow, Finset.prod_sigma]
    exact Finset.prod_congr rfl fun i _ => (Finset.prod_pow _ _ _).symm
  rw [e]
  refine Finset.prod_dvd_of_isRelPrime (fun s hs t ht hst => ?_) fun s hs => ?_
  · rw [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_Ioi] at hs ht
    refine IsRelPrime.pow ((irreducible_sub N hs.2).isRelPrime_iff_not_dvd.2 fun hd => hst ?_)
    obtain ⟨h1, h2⟩ := eq_of_sub_dvd_sub N hs.2 ht.2 hd
    exact Sigma.ext h1 (heq_of_eq h2)
  · rw [Finset.mem_sigma, Finset.mem_Ioi] at hs
    exact h _ _ hs.2

/-- **The densest state with zeros of order `m` is Laughlin's**: if moreover no electron has an
angular momentum above `m (N - 1)`, the polynomial is a constant times Laughlin's. -/
theorem eq_smul_laughlinPolynomial {Q : MvPolynomial (Fin N) ℂ}
    (h : ∀ i j : Fin N, i < j → (X j - X i) ^ m ∣ Q)
    (hd : ∀ k, degreeOf k Q ≤ (N - 1) * m) : ∃ c : ℂ, Q = c • laughlinPolynomial N m := by
  obtain ⟨R, hR⟩ := laughlinPolynomial_dvd N m h
  rcases eq_or_ne R 0 with rfl | h0
  · exact ⟨0, by rw [hR, mul_zero, zero_smul]⟩
  have hR0 : ∀ k, degreeOf k R = 0 := by
    intro k
    have := hd k
    rw [hR, degreeOf_mul_eq (laughlinPolynomial_ne_zero N m) h0,
      degreeOf_laughlinPolynomial] at this
    omega
  have hc : R.totalDegree = 0 := by
    rw [totalDegree_eq_zero_iff]
    intro d hd' k
    exact Nat.le_zero.1 (degreeOf_le_iff.1 (hR0 k).le d hd')
  obtain ⟨c, hc'⟩ : ∃ c, R = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 hc⟩
  exact ⟨c, by rw [hR, hc', smul_eq_C_mul, mul_comm]⟩

end PhysicsMath.CondensedMatter.QuantumHall
