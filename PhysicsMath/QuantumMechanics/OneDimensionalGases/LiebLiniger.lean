module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhysicsMath.Mathematics.ExponentialSums

/-!
# Lieb and Liniger's gas: bosons with a contact interaction, and Bethe's state

`N` bosons on a ring with `H = -∑∂_i² + 2c ∑_{i<j} δ(x_i - x_j)`, `c > 0`: in the sector
`x₁ < … < x_N` the equation `-∑∂_i²ψ = Eψ`, with the condition `(∂_{j+1} - ∂_j)ψ = cψ` where two
neighbours meet. **Bethe's state**

`ψ = ∑_P sgn(P) ∏_{j<l} (k_{P(l)} - k_{P(j)} - ic) e^{i ∑ k_{P(j)} x_j}`

satisfies both for all numbers `k_j`, with `E = ∑k_j²`: the terms of `P` and of `P` with `j`,
`j+1` exchanged cancel. It is periodic on the ring if `k` solves Bethe's equations
`e^{ik_jL} = ∏_{l≠j} (k_j - k_l + ic)/(k_j - k_l - ic)`, for even and odd `N`.

## Physical assumptions
- Schrödinger's equation; the **contact potential** is an input, stated as the jump of the
  derivative which a delta function produces (as for one particle in
  `QuantumMechanics/OneDimension/PointInteraction.lean`).
- Bosons: the state is given in the sector `x₁ < … < x_N` and continued symmetrically; periodicity
  is the condition `ψ(0, x₂, …, x_N) = ψ(x₂, …, x_N, L)` with the same for the derivative.

## Main results
- `betheState_schrodinger`, `betheState_contact`: the equation and the condition at a collision
- `betheState_periodic`, `betheState_periodic_deriv`: periodicity from Bethe's equations
- `betheState_ne_zero`: the state does not vanish if the `k_j` are different and `c ≠ 0`

## Not covered
Completeness of Bethe's states; their norm. The solution of Bethe's equations is in
`YangYang.lean`.

## References
- E. H. Lieb, W. Liniger, *Exact Analysis of an Interacting Bose Gas. I. The General Solution and
  the Ground State*, Phys. Rev. **130**, 1605 (1963)
-/

@[expose] public section

open Complex Finset Equiv PhysicsMath.Mathematics

namespace PhysicsMath.QuantumMechanics.OneDimensionalGases

variable {N n : ℕ} {c L : ℝ} {k x : Fin N → ℝ}

/-- The amplitude `sgn(P) ∏_{j<l} (k_{P(l)} - k_{P(j)} - ic)` of the plane wave of the permutation
`P`. -/
noncomputable def betheAmplitude (c : ℝ) (k : Fin N → ℝ) (P : Perm (Fin N)) : ℂ :=
  ((P.sign : ℤ) : ℂ) * ∏ j, ∏ l ∈ Ioi j, ((k (P l) : ℂ) - k (P j) - I * c)

/-- **Bethe's state** in the sector `x₁ < … < x_N`. -/
noncomputable def betheState (c : ℝ) (k : Fin N → ℝ) : (Fin N → ℝ) → ℂ :=
  exponentialSum (betheAmplitude c k) (fun P j => k (P j))

/-- Bethe's equations, `e^{ik_jL} ∏_{l≠j} (k_j - k_l - ic) = ∏_{l≠j} (k_j - k_l + ic)`. -/
def IsBetheSolution (c L : ℝ) (k : Fin N → ℝ) : Prop :=
  ∀ j, exp (I * (k j * L : ℝ)) * ∏ l ∈ univ.erase j, ((k j : ℂ) - k l - I * c)
    = ∏ l ∈ univ.erase j, ((k j : ℂ) - k l + I * c)

/-- **The free equation**: `-∑∂_i²ψ = (∑k_j²) ψ`. -/
theorem betheState_schrodinger (c : ℝ) (k x : Fin N → ℝ) :
    -∑ i, partialDeriv i (partialDeriv i (betheState c k)) x
      = ((∑ j, k j ^ 2 : ℝ) : ℂ) * betheState c k x :=
  neg_sum_partialDeriv_sq_exponentialSum (fun P => Equiv.sum_comp P fun j => k j ^ 2) x

/-! ### The condition at a collision -/

private theorem prod_pairs (f : Fin N → Fin N → ℂ) :
    ∏ j, ∏ l ∈ Ioi j, f j l = ∏ p ∈ univ.filter (fun p : Fin N × Fin N => p.1 < p.2), f p.1 p.2 :=
  (prod_finset_product' _ _ _ fun p => by simp).symm

private theorem swap_lt_swap {j j' a b : Fin N} (hj : (j' : ℕ) = j + 1) (hab : a < b)
    (h : (a, b) ≠ (j, j')) : swap j j' a < swap j j' b := by
  rw [Ne, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff] at h
  rw [Fin.lt_def] at hab ⊢
  simp only [swap_apply_def, Fin.ext_iff]
  split_ifs <;> omega

/-- The amplitude of `P` with the neighbours `j`, `j+1` exchanged. -/
private theorem amplitude_mul_swap (c : ℝ) (k : Fin N → ℝ) (P : Perm (Fin N)) {j j' : Fin N}
    (hj : (j' : ℕ) = j + 1) :
    betheAmplitude c k (P * swap j j') * ((k (P j') : ℂ) - k (P j) - I * c)
      = -betheAmplitude c k P * ((k (P j) : ℂ) - k (P j') - I * c) := by
  have hlt : j < j' := Fin.lt_def.2 (by omega)
  set S := univ.filter (fun p : Fin N × Fin N => p.1 < p.2) with hS
  have hmem : (j, j') ∈ S := by simp [hS, hlt]
  set g : Fin N × Fin N → ℂ := fun p => (k (P p.2) : ℂ) - k (P p.1) - I * c with hg
  have hmaps : ∀ p ∈ S.erase (j, j'),
      (swap j j' p.1, swap j j' p.2) ∈ S.erase (j, j') := by
    intro p hp
    rw [mem_erase] at hp
    have h := swap_lt_swap hj (mem_filter.1 hp.2).2 hp.1
    refine mem_erase.2 ⟨fun e => ?_, mem_filter.2 ⟨mem_univ _, h⟩⟩
    rw [Prod.mk.injEq] at e
    have h1 : p.1 = j' := by rw [← swap_apply_self j j' p.1, e.1, swap_apply_left]
    have h2 : p.2 = j := by rw [← swap_apply_self j j' p.2, e.2, swap_apply_right]
    have := (mem_filter.1 hp.2).2
    rw [h1, h2] at this
    exact lt_asymm this hlt
  have hrest : ∏ p ∈ S.erase (j, j'), g (swap j j' p.1, swap j j' p.2)
      = ∏ p ∈ S.erase (j, j'), g p := by
    refine prod_nbij' (fun p => (swap j j' p.1, swap j j' p.2))
      (fun p => (swap j j' p.1, swap j j' p.2)) hmaps hmaps (fun p _ => ?_) (fun p _ => ?_)
      fun _ _ => rfl
    all_goals simp only [swap_apply_self]
  have hsplit : ∏ p ∈ S, g (swap j j' p.1, swap j j' p.2)
      = g (j', j) * ∏ p ∈ S.erase (j, j'), g p := by
    rw [← mul_prod_erase _ _ hmem, hrest]
    simp only [swap_apply_left, swap_apply_right]
  have hsign : (((P * swap j j').sign : ℤ) : ℂ) = -((P.sign : ℤ) : ℂ) := by
    rw [Perm.sign_mul, Perm.sign_swap hlt.ne]
    simp
  have h1 : ∏ j₁, ∏ l ∈ Ioi j₁, ((k ((P * swap j j') l) : ℂ) - k ((P * swap j j') j₁) - I * c)
      = ∏ p ∈ S, g (swap j j' p.1, swap j j' p.2) := prod_pairs _
  have h2 : ∏ j₁, ∏ l ∈ Ioi j₁, ((k (P l) : ℂ) - k (P j₁) - I * c) = ∏ p ∈ S, g p :=
    prod_pairs _
  rw [betheAmplitude, betheAmplitude, h1, h2, hsplit, hsign, ← mul_prod_erase _ _ hmem]
  simp only [hg]
  ring

/-- **The condition of the contact interaction**: `(∂_{j+1} - ∂_j)ψ = cψ` at `x_j = x_{j+1}`. -/
theorem betheState_contact (c : ℝ) (k : Fin N → ℝ) {j j' : Fin N} (hj : (j' : ℕ) = j + 1)
    (hx : x j = x j') :
    partialDeriv j' (betheState c k) x - partialDeriv j (betheState c k) x
      = c * betheState c k x := by
  have hlt : j < j' := Fin.lt_def.2 (by omega)
  set ph : Perm (Fin N) → ℂ := fun P => exp (I * ∑ l, ((k (P l) : ℝ) : ℂ) * x l) with hph
  set f : Perm (Fin N) → ℂ := fun P =>
    betheAmplitude c k P * (I * ((k (P j') : ℂ) - k (P j)) - c) * ph P with hf
  have hxs : ∀ l, x (swap j j' l) = x l := by
    intro l
    rw [swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hx]
    · rw [h2, hx]
    · rfl
  have hphase : ∀ P, ph (P * swap j j') = ph P := by
    intro P
    simp only [hph]
    congr 2
    rw [← Equiv.sum_comp (swap j j') fun l => ((k (P l) : ℝ) : ℂ) * x l]
    exact sum_congr rfl fun l _ => by rw [Perm.mul_apply, hxs]
  have hodd : ∀ P, f (P * swap j j') = -f P := by
    intro P
    have h := amplitude_mul_swap c k P hj
    simp only [hf, hphase, Perm.mul_apply, swap_apply_left, swap_apply_right]
    have e1 : I * ((k (P j) : ℂ) - k (P j')) - c = I * ((k (P j) : ℂ) - k (P j') + I * c) := by
      linear_combination (-(c : ℂ)) * I_mul_I
    have e2 : I * ((k (P j') : ℂ) - k (P j)) - c = I * ((k (P j') : ℂ) - k (P j) + I * c) := by
      linear_combination (-(c : ℂ)) * I_mul_I
    have e3 : (k (P j) : ℂ) - k (P j') + I * c = -((k (P j') : ℂ) - k (P j) - I * c) := by ring
    have e4 : (k (P j') : ℂ) - k (P j) + I * c = -((k (P j) : ℂ) - k (P j') - I * c) := by ring
    rw [e1, e2, e3, e4]
    linear_combination (-I * ph P) * h
  have hsum : ∑ P, f P = 0 := by
    have h : ∑ P, f P = -∑ P, f P := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight (swap j j')) f]
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun P _ => hodd P
    rw [eq_neg_iff_add_eq_zero, ← two_mul] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  have e : ∀ P, f P = betheAmplitude c k P * (I * k (P j')) * ph P
      - betheAmplitude c k P * (I * k (P j)) * ph P - c * (betheAmplitude c k P * ph P) := by
    intro P
    simp only [hf]
    ring
  simp only [e, sum_sub_distrib, ← mul_sum] at hsum
  rw [betheState, partialDeriv_exponentialSum, partialDeriv_exponentialSum]
  exact sub_eq_zero.1 hsum

/-! ### Periodicity -/

private theorem prod_erase_eq_succ (f : Fin (n + 1) → ℂ) (P : Perm (Fin (n + 1))) :
    ∏ l ∈ univ.erase (P 0), f l = ∏ a : Fin n, f (P a.succ) := by
  have h : univ.erase (P 0) = (univ : Finset (Fin n)).image fun a => P a.succ := by
    ext l
    simp only [mem_erase, mem_univ, and_true, mem_image, true_and]
    constructor
    · intro hl
      have h0 : P.symm l ≠ 0 := fun h => hl (by rw [← h, apply_symm_apply])
      exact ⟨(P.symm l).pred h0, by rw [Fin.succ_pred, apply_symm_apply]⟩
    · rintro ⟨a, rfl⟩
      exact fun h => Fin.succ_ne_zero a (P.injective h)
  rw [h, prod_image fun a _ b _ h => Fin.succ_injective _ (P.injective h)]

/-- The amplitude of the cyclically shifted permutation. -/
private theorem amplitude_rotate {k : Fin (n + 1) → ℝ} (h : IsBetheSolution c L k)
    (P : Perm (Fin (n + 1))) :
    betheAmplitude c k (P * finRotate (n + 1)) * exp (I * (k (P 0) * L : ℝ))
      = betheAmplitude c k P := by
  set g : Fin (n + 1) → Fin (n + 1) → ℂ := fun a b => (k (P b) : ℂ) - k (P a) - I * c with hg
  set M : ℂ := ∏ a : Fin n, ∏ b : Fin n, if a < b then g a.succ b.succ else 1 with hM
  have hite : ∀ f : Fin (n + 1) → Fin (n + 1) → ℂ,
      ∏ a, ∏ b ∈ Ioi a, f a b = ∏ a, ∏ b, if a < b then f a b else 1 := by
    intro f
    refine prod_congr rfl fun a _ => ?_
    rw [← prod_filter]
    exact prod_congr (by ext; simp) fun _ _ => rfl
  have h1 : ∏ a, ∏ b ∈ Ioi a, g a b = (∏ a : Fin n, g 0 a.succ) * M := by
    rw [hite, Fin.prod_univ_succ]
    congr 1
    · rw [Fin.prod_univ_succ]
      simp [Fin.succ_pos]
    · refine prod_congr rfl fun a _ => ?_
      rw [Fin.prod_univ_succ]
      simp [Fin.succ_lt_succ_iff]
  have h2 : ∏ a, ∏ b ∈ Ioi a, g (finRotate (n + 1) a) (finRotate (n + 1) b)
      = M * ∏ a : Fin n, g a.succ 0 := by
    have hr : ∀ a : Fin n, finRotate (n + 1) a.castSucc = a.succ := fun a => by
      rw [finRotate_apply, Fin.coeSucc_eq_succ]
    rw [hite fun a b => g (finRotate (n + 1) a) (finRotate (n + 1) b), Fin.prod_univ_castSucc,
      hM, ← prod_mul_distrib]
    have hl : ∏ b : Fin (n + 1), (if Fin.last n < b then
        g (finRotate (n + 1) (Fin.last n)) (finRotate (n + 1) b) else 1) = 1 :=
      prod_eq_one fun b _ => ite_eq_right (not_lt.2 (Fin.le_last b))
    rw [hl, mul_one]
    refine prod_congr rfl fun a _ => ?_
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, ite_eq_left, hr,
      finRotate_last]
  have hbe := h (P 0)
  rw [prod_erase_eq_succ (fun l => (k (P 0) : ℂ) - k l - I * c),
    prod_erase_eq_succ (fun l => (k (P 0) : ℂ) - k l + I * c)] at hbe
  have e1 : ∏ a : Fin n, g a.succ 0 = ∏ a : Fin n, ((k (P 0) : ℂ) - k (P a.succ) - I * c) := rfl
  have e2 : ∏ a : Fin n, g 0 a.succ
      = (-1) ^ n * ∏ a : Fin n, ((k (P 0) : ℂ) - k (P a.succ) + I * c) := by
    have e : ∀ a : Fin n, g 0 a.succ = -((k (P 0) : ℂ) - k (P a.succ) + I * c) := fun a => by
      simp only [hg]
      ring
    simp only [e, prod_neg, card_univ, Fintype.card_fin]
  have hsign : (((P * finRotate (n + 1)).sign : ℤ) : ℂ) = ((P.sign : ℤ) : ℂ) * (-1) ^ n := by
    rw [Perm.sign_mul, sign_finRotate]
    push_cast
    ring
  have h3 : ∏ j, ∏ l ∈ Ioi j,
        ((k ((P * finRotate (n + 1)) l) : ℂ) - k ((P * finRotate (n + 1)) j) - I * c)
      = M * ∏ a : Fin n, g a.succ 0 := h2
  have h4 : ∏ j, ∏ l ∈ Ioi j, ((k (P l) : ℂ) - k (P j) - I * c)
      = (∏ a : Fin n, g 0 a.succ) * M := h1
  rw [betheAmplitude, betheAmplitude, h3, h4, hsign, e1, e2, ← hbe]
  ring

/-- Periodicity of a sum of plane waves with a factor `m(k)` which depends on the momentum of the
particle that is moved around the ring. -/
private theorem sum_periodic {k : Fin (n + 1) → ℝ} (h : IsBetheSolution c L k) (m : ℝ → ℂ)
    (y : Fin n → ℝ) :
    ∑ P, betheAmplitude c k P * m (k (P 0))
        * exp (I * ∑ l, ((k (P l) : ℝ) : ℂ) * (Fin.cons 0 y : Fin (n + 1) → ℝ) l)
      = ∑ P, betheAmplitude c k P * m (k (P (Fin.last n)))
        * exp (I * ∑ l, ((k (P l) : ℝ) : ℂ) * (Fin.snoc y L : Fin (n + 1) → ℝ) l) := by
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight (finRotate (n + 1)))]
  refine sum_congr rfl fun P _ => ?_
  have hr : ∀ a : Fin n, finRotate (n + 1) a.castSucc = a.succ := fun a => by
    rw [finRotate_apply, Fin.coeSucc_eq_succ]
  have hph : ∑ l, ((k (P (finRotate (n + 1) l)) : ℝ) : ℂ) * (Fin.snoc y L : Fin (n + 1) → ℝ) l
      = (∑ l, ((k (P l) : ℝ) : ℂ) * (Fin.cons 0 y : Fin (n + 1) → ℝ) l)
        + ((k (P 0) * L : ℝ) : ℂ) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ, hr,
      finRotate_last, ofReal_zero, mul_zero, zero_add, ofReal_mul]
  simp only [Equiv.coe_mulRight, Perm.mul_apply, finRotate_last]
  rw [hph, mul_add, exp_add, ← amplitude_rotate h P]
  ring

/-- **Periodicity**: `ψ(0, x₂, …, x_N) = ψ(x₂, …, x_N, L)` if `k` solves Bethe's equations. -/
theorem betheState_periodic {k : Fin (n + 1) → ℝ} (h : IsBetheSolution c L k) (y : Fin n → ℝ) :
    betheState c k (Fin.cons 0 y) = betheState c k (Fin.snoc y L) := by
  simpa only [betheState, exponentialSum, mul_one] using sum_periodic h (fun _ => 1) y

/-- The derivative with respect to the particle that is moved around the ring is periodic too. -/
theorem betheState_periodic_deriv {k : Fin (n + 1) → ℝ} (h : IsBetheSolution c L k)
    (y : Fin n → ℝ) :
    partialDeriv 0 (betheState c k) (Fin.cons 0 y)
      = partialDeriv (Fin.last n) (betheState c k) (Fin.snoc y L) := by
  rw [betheState, partialDeriv_exponentialSum, partialDeriv_exponentialSum]
  exact sum_periodic h (fun q => I * q) y

/-! ### The state does not vanish -/

/-- **Bethe's state is not the zero function** if the momenta are different and `c ≠ 0`. -/
theorem betheState_ne_zero (hc : c ≠ 0) (hk : Function.Injective k) : betheState c k ≠ 0 := by
  intro h0
  -- the plane waves are different characters
  let χ : Perm (Fin N) → Multiplicative (Fin N → ℝ) →* ℂ := fun P =>
    { toFun := fun y => exp (I * ∑ l, ((k (P l) : ℝ) : ℂ) * Multiplicative.toAdd y l)
      map_one' := by simp
      map_mul' := fun y z => by
        simp only [toAdd_mul, Pi.add_apply, ofReal_add, mul_add, sum_add_distrib, exp_add] }
  have hinj : Function.Injective χ := by
    intro P Q hPQ
    refine Equiv.ext fun j => hk (by_contra fun hne => ?_)
    have hd : k (P j) - k (Q j) ≠ 0 := sub_ne_zero.2 hne
    have hval : ∀ R : Perm (Fin N), χ R (Multiplicative.ofAdd
          (Pi.single j (Real.pi / (k (P j) - k (Q j)))))
        = exp (I * (k (R j) * (Real.pi / (k (P j) - k (Q j))) : ℝ)) := by
      intro R
      change exp (I * ∑ l, ((k (R l) : ℝ) : ℂ)
        * ((Pi.single j (Real.pi / (k (P j) - k (Q j))) : Fin N → ℝ) l : ℂ)) = _
      rw [sum_eq_single j (fun l _ hl => by simp [hl]) (by simp), Pi.single_eq_same,
        ofReal_mul]
    have h := congrArg (fun φ : Multiplicative (Fin N → ℝ) →* ℂ => φ (Multiplicative.ofAdd
      (Pi.single j (Real.pi / (k (P j) - k (Q j)))))) hPQ
    simp only [hval] at h
    have e : I * (k (P j) * (Real.pi / (k (P j) - k (Q j))) : ℝ)
        = I * (k (Q j) * (Real.pi / (k (P j) - k (Q j))) : ℝ) + Real.pi * I := by
      have hr : k (P j) * (Real.pi / (k (P j) - k (Q j)))
          = k (Q j) * (Real.pi / (k (P j) - k (Q j))) + Real.pi := by
        field_simp
        ring
      rw [hr, ofReal_add]
      ring
    rw [e, exp_add, exp_pi_mul_I, mul_neg_one] at h
    have h2 := neg_eq_self.1 h
    exact exp_ne_zero _ h2
  have hli := (linearIndependent_monoidHom (Multiplicative (Fin N → ℝ)) ℂ).comp χ hinj
  have hsum : ∑ P, betheAmplitude c k P • ((χ P : Multiplicative (Fin N → ℝ) →* ℂ) :
      Multiplicative (Fin N → ℝ) → ℂ) = 0 := by
    funext y
    rw [Finset.sum_apply]
    exact congrFun h0 (Multiplicative.toAdd y)
  have h1 := Fintype.linearIndependent_iff.1 hli _ hsum 1
  refine mul_ne_zero ?_ (prod_ne_zero_iff.2 fun j _ => prod_ne_zero_iff.2 fun l _ => ?_) h1
  · simp
  · intro h
    have := congrArg im h
    simp [hc] at this

end PhysicsMath.QuantumMechanics.OneDimensionalGases
