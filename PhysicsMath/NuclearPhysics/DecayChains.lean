module

public import Mathlib.LinearAlgebra.Lagrange
public import PhysicsMath.Mathematics.DecayChain
public import PhysicsMath.Mathematics.ExponentialDecay

/-!
# Chains of radioactive decays

A nucleus decays into another one, which decays again: with the decay constants `λ_i = w i`,

`p_0' = -λ_0 p_0`, `p_i' = λ_{i-1} p_{i-1} - λ_i p_i`

(the equations `IsDecayChain` of `Mathematics/DecayChain.lean`, whose last member is stable). If
initially only the first member is there and the decay constants of the members up to `n` differ,
**Bateman's formula** holds:

`p_n(t) = p_0(0) (∏_{i<n} λ_i) ∑_{i ≤ n} e^(-λ_i t) / ∏_{j ≠ i} (λ_j - λ_i)`.

If the first member is the slowest, the ratio of the activities `λ_n p_n / (λ_0 p_0)` tends to
`∏_{0<j≤n} λ_j/(λ_j - λ_0)`, which is close to one for a parent of very long life: in the
equilibrium of a radioactive series all members have the same activity.

## Physical assumptions
**Input**: each nucleus decays with a constant probability per time, independent of the others, and
the numbers of nuclei are so large that they obey the equations above.

## Main definitions
- `batemanSum w n t`

## Main results
- `bateman_formula`: Bateman's formula, for every solution of the equations
- `tendsto_activity_ratio`
- `tendsto_prod_activity_ratio_one`: the limit for a long-lived parent

## Not covered
Equal decay constants (the formula then contains powers of `t`), branching of the chain,
production of the first member, fluctuations of small numbers.

## References
- H. Bateman, *The solution of a system of differential equations occurring in the theory of
  radioactive transformations*, Proc. Camb. Phil. Soc. **15**, 423 (1910)
-/

@[expose] public section

open Filter Finset Polynomial PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.NuclearPhysics

variable {N : ℕ} {w : Fin (N + 1) → ℝ} {p : ℝ → Fin (N + 1) → ℝ} {n : Fin (N + 1)} {t : ℝ}

/-- `∑_{i ≤ n} e^(-λ_i t) / ∏_{j ≤ n, j ≠ i} (λ_j - λ_i)`. -/
noncomputable def batemanSum (w : Fin (N + 1) → ℝ) (n : Fin (N + 1)) (t : ℝ) : ℝ :=
  ∑ i ∈ Iic n, Real.exp (-(w i) * t) / ∏ j ∈ (Iic n).erase i, (w j - w i)

private theorem batemanSum_bot (w : Fin (N + 1) → ℝ) (t : ℝ) :
    batemanSum w 0 t = Real.exp (-(w 0) * t) := by
  have h : Iic (0 : Fin (N + 1)) = {0} := by
    ext i
    simp
  rw [batemanSum, h, sum_singleton, erase_singleton, prod_empty, div_one]

/-- The initial value vanishes: the highest coefficient of the interpolation of a constant. -/
private theorem batemanSum_zero (hn : n ≠ 0) (hw : Set.InjOn w (Iic n)) : batemanSum w n 0 = 0 := by
  have h0 : 0 < (n : ℕ) := Nat.pos_of_ne_zero fun h => hn (Fin.ext h)
  have hcard : (Iic n).card = n + 1 := Fin.card_Iic n
  have h := Lagrange.coeff_eq_sum (s := Iic n) (v := fun i => -w i) (P := (1 : ℝ[X]))
    (fun a ha b hb h => hw ha hb (neg_injective h))
    (by rw [degree_one, hcard]; exact_mod_cast Nat.succ_pos _)
  rw [hcard, coeff_one, ite_eq_right (by omega)] at h
  rw [batemanSum]
  refine (sum_congr rfl fun i _ => ?_).trans h.symm
  rw [mul_zero, Real.exp_zero, eval_one]
  refine congrArg _ (prod_congr rfl fun j _ => ?_)
  ring

/-- The derivative of the sum for the member after `m`. -/
private theorem hasDerivAt_batemanSum {m : Fin (N + 1)} (hmn : (n : ℕ) = m + 1)
    (hw : Set.InjOn w (Iic n)) (t : ℝ) :
    HasDerivAt (batemanSum w n) (batemanSum w m t - w n * batemanSum w n t) t := by
  have hIic : Iic n = insert n (Iic m) := by
    ext i
    simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff]
    omega
  have hnm : n ∉ Iic m := by
    simp only [mem_Iic, Fin.le_def]
    omega
  have hd : HasDerivAt (batemanSum w n) (∑ i ∈ Iic n,
      Real.exp (-(w i) * t) * -(w i) / ∏ j ∈ (Iic n).erase i, (w j - w i)) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.div_const ?_ _
    simpa using ((hasDerivAt_id t).const_mul (-(w i))).exp
  refine hd.congr_deriv ?_
  rw [eq_sub_iff_add_eq, batemanSum, batemanSum, mul_sum, ← sum_add_distrib, hIic,
    sum_insert hnm]
  have hlast : Real.exp (-(w n) * t) * -(w n) / (∏ j ∈ (insert n (Iic m)).erase n, (w j - w n))
      + w n * (Real.exp (-(w n) * t) / ∏ j ∈ (insert n (Iic m)).erase n, (w j - w n)) = 0 := by
    ring
  rw [hlast, zero_add]
  refine sum_congr rfl fun i hi => ?_
  have hin : i ≠ n := fun h => hnm (h ▸ hi)
  have hsplit : ∏ j ∈ (insert n (Iic m)).erase i, (w j - w i)
      = (w n - w i) * ∏ j ∈ (Iic m).erase i, (w j - w i) := by
    rw [erase_insert_of_ne hin.symm, prod_insert fun h => hnm (mem_of_mem_erase h)]
  have h1 : w n - w i ≠ 0 := by
    refine sub_ne_zero.2 fun h => hin (hw ?_ ?_ h.symm)
    · rw [hIic]
      exact mem_insert_of_mem hi
    · exact mem_Iic.2 le_rfl
  have h2 : ∏ j ∈ (Iic m).erase i, (w j - w i) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun h => ne_of_mem_erase hj (hw ?_ ?_ h)
    · rw [hIic]
      exact mem_insert_of_mem (mem_of_mem_erase hj)
    · rw [hIic]
      exact mem_insert_of_mem hi
  rw [hsplit]
  field_simp
  ring

/-- **Bateman's formula**: the members of a chain that starts with its first member alone, with
different decay constants. -/
theorem bateman_formula (h : IsDecayChain w p) (h0 : ∀ k, k ≠ 0 → p 0 k = 0)
    (hn : (n : ℕ) < N) (hw : Set.InjOn w (Iic n)) (ht : 0 ≤ t) :
    p t n = p 0 0 * (∏ i ∈ Iio n, w i) * batemanSum w n t := by
  induction n using Fin.induction generalizing t with
  | zero =>
    have hd : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun t => p t 0) (-(w 0) * p t 0) (Set.Ici 0) t := by
      intro t ht
      have := hasDerivWithinAt_pi.1 (h.deriv t ht) 0
      simpa [decayChainField] using this
    have hb : Iio (0 : Fin (N + 1)) = ∅ := by
      ext i
      simp
    rw [eq_mul_exp_neg_of_hasDerivWithinAt hd ht, batemanSum_bot, hb, prod_empty, mul_one]
  | succ m ih =>
    set q : ℝ → ℝ := fun t => p 0 0 * (∏ i ∈ Iio m.succ, w i) * batemanSum w m.succ t with hq
    have hmn : (m.succ : ℕ) = m.castSucc + 1 := by simp
    have hsub : Set.InjOn w (Iic m.castSucc) := hw.mono fun i hi => by
      simp only [coe_Iic] at hi ⊢
      exact hi.trans (Fin.castSucc_lt_succ).le
    have hIio : Iio m.succ = insert m.castSucc (Iio m.castSucc) := by
      ext i
      simp only [mem_Iio, mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      omega
    have hprod : ∏ i ∈ Iio m.succ, w i = w m.castSucc * ∏ i ∈ Iio m.castSucc, w i := by
      rw [hIio, prod_insert (by simp)]
    have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun t => p t m.succ - q t)
        (-(w m.succ) * (p t m.succ - q t)) (Set.Ici 0) t := by
      intro t ht
      have h1 : HasDerivWithinAt (fun t => p t m.succ)
          (w m.castSucc * p t m.castSucc - w m.succ * p t m.succ) (Set.Ici 0) t := by
        have := hasDerivWithinAt_pi.1 (h.deriv t ht) m.succ
        refine this.congr_deriv ?_
        rw [decayChainField, dite_eq_right (by simp)]
        congr 3
      have h2 := ((hasDerivAt_batemanSum hmn hw t).const_mul
        (p 0 0 * ∏ i ∈ Iio m.succ, w i)).hasDerivWithinAt (s := (Set.Ici 0))
      refine (h1.sub h2).congr_deriv ?_
      rw [ih (by simp) hsub ht]
      simp only [hq, hprod]
      ring
    have h3 := eq_mul_exp_neg_of_hasDerivWithinAt hd ht
    have h4 : p 0 m.succ - q 0 = 0 := by
      rw [h0 _ (Fin.succ_ne_zero m)]
      simp only [hq, batemanSum_zero (Fin.succ_ne_zero m) hw, mul_zero, sub_zero]
    rw [h4, zero_mul, sub_eq_zero] at h3
    exact h3

/-- Multiplied by the slowest exponential, only the first term survives. -/
private theorem tendsto_batemanSum_mul_exp (hslow : ∀ j ∈ Ioc 0 n, w 0 < w j) :
    Tendsto (fun t => batemanSum w n t * Real.exp (w 0 * t)) atTop
      (𝓝 (∏ j ∈ Ioc 0 n, (w j - w 0))⁻¹) := by
  have h0 : (0 : Fin (N + 1)) ∈ Iic n := mem_Iic.2 (Fin.zero_le _)
  have herase : (Iic n).erase 0 = Ioc 0 n := by
    ext i
    simp [Fin.pos_iff_ne_zero]
  have hterm : ∀ i ∈ Iic n, Tendsto
      (fun t => Real.exp (-(w i) * t) / (∏ j ∈ (Iic n).erase i, (w j - w i))
        * Real.exp (w 0 * t)) atTop
      (𝓝 (if i = 0 then (∏ j ∈ Ioc 0 n, (w j - w 0))⁻¹ else 0)) := by
    intro i hi
    have e : ∀ t, Real.exp (-(w i) * t) / (∏ j ∈ (Iic n).erase i, (w j - w i))
        * Real.exp (w 0 * t)
          = Real.exp (-((w i - w 0) * t)) * (∏ j ∈ (Iic n).erase i, (w j - w i))⁻¹ := by
      intro t
      rw [div_mul_eq_mul_div, ← Real.exp_add, div_eq_mul_inv]
      ring_nf
    simp only [e]
    split_ifs with h
    · subst h
      simp only [sub_self, zero_mul, neg_zero, Real.exp_zero, one_mul, herase]
      exact tendsto_const_nhds
    · have hlt : w 0 < w i :=
        hslow i (mem_Ioc.2 ⟨Fin.pos_iff_ne_zero.2 h, mem_Iic.1 hi⟩)
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (sub_pos.2 hlt))
      simpa using this.mul_const (∏ j ∈ (Iic n).erase i, (w j - w i))⁻¹
  have h := tendsto_finsetSum (Iic n) hterm
  rw [sum_ite_eq' (Iic n) 0, ite_eq_left h0] at h
  exact h.congr fun t => by rw [batemanSum, sum_mul]

/-- **The ratio of the activities** `λ_n p_n / (λ_0 p_0)`, if the first member is the slowest. -/
theorem tendsto_activity_ratio (h : IsDecayChain w p) (h0 : ∀ k, k ≠ 0 → p 0 k = 0)
    (hp : p 0 0 ≠ 0) (hn : (n : ℕ) < N) (hw : Set.InjOn w (Iic n))
    (hslow : ∀ j ∈ Ioc 0 n, w 0 < w j) :
    Tendsto (fun t => w n * p t n / (w 0 * p t 0)) atTop
      (𝓝 (∏ j ∈ Ioc 0 n, w j / (w j - w 0))) := by
  have h00 : ∀ t, 0 ≤ t → p t 0 = p 0 0 * Real.exp (-(w 0) * t) := by
    intro t ht
    have hb : Iio (0 : Fin (N + 1)) = ∅ := by
      ext i
      simp
    have := bateman_formula h h0 (n := 0) (by simp only [Fin.val_zero]; omega)
      (fun a ha b hb' _ => by
        simp only [coe_Iic, Set.mem_Iic, Fin.le_zero_iff] at ha hb'
        rw [ha, hb']) ht
    rwa [hb, prod_empty, mul_one, batemanSum_bot] at this
  have hw0 : w 0 ≠ 0 := (h.rate_pos 0 (by simp only [Fin.val_zero]; omega)).ne'
  have hprod : w n * ∏ i ∈ Iio n, w i = w 0 * ∏ j ∈ Ioc 0 n, w j := by
    have h1 : w n * ∏ i ∈ Iio n, w i = ∏ i ∈ Iic n, w i := by
      rw [← insert_Iio, prod_insert (by simp)]
    have h2 : insert 0 (Ioc 0 n) = Iic n := by
      ext i
      simp only [mem_insert, mem_Ioc, mem_Iic]
      constructor
      · rintro (rfl | h)
        exacts [Fin.zero_le _, h.2]
      · intro hi
        rcases eq_or_ne i 0 with h | h
        exacts [Or.inl h, Or.inr ⟨Fin.pos_iff_ne_zero.2 h, hi⟩]
    rw [h1, ← h2, prod_insert (by simp)]
  rw [prod_div_distrib, div_eq_mul_inv]
  refine ((tendsto_batemanSum_mul_exp hslow).const_mul (∏ j ∈ Ioc 0 n, w j)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [bateman_formula h h0 hn hw ht, h00 t ht, neg_mul, Real.exp_neg]
  have he := (Real.exp_pos (w 0 * t)).ne'
  field_simp
  linear_combination -batemanSum w n t * hprod

/-- **Secular equilibrium**: the ratio of the activities tends to one for a long-lived parent,
`λ_0 → 0`. -/
theorem tendsto_prod_activity_ratio_one (s : Finset (Fin (N + 1))) (hw : ∀ j ∈ s, w j ≠ 0) :
    Tendsto (fun x => ∏ j ∈ s, w j / (w j - x)) (𝓝 0) (𝓝 1) := by
  have h : ∀ j ∈ s, Tendsto (fun x => w j / (w j - x)) (𝓝 0) (𝓝 1) := by
    intro j hj
    have h1 : Tendsto (fun x => w j - x) (𝓝 0) (𝓝 (w j)) := by
      simpa using tendsto_const_nhds.sub (tendsto_id (x := 𝓝 (0 : ℝ)))
    have h2 := (tendsto_const_nhds (x := w j) (f := 𝓝 (0 : ℝ))).div h1 (hw j hj)
    rwa [div_self (hw j hj)] at h2
  simpa using tendsto_finsetProd s h

end PhysicsMath.NuclearPhysics
