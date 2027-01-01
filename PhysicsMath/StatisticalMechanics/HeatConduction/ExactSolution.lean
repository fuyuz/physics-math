module

public import PhysicsMath.StatisticalMechanics.HeatConduction.ExactMoments

/-!
# The exact second moments of a harmonic chain between two baths (Rieder, Lebowitz, Lieb)

The formulas of `ExactMoments.lean` solve the equations of the second moments of a harmonic chain
of `N ≥ 2` particles between two baths without reversals, and they are the only solution.

## Physical assumptions
As in `Basic.lean`, with `λ = 0`.

## Main results
- `BathsAtEnds.isStationaryMoments_exactMoments`, `BathsAtEnds.eq_exactMoments`

## References
- Z. Rieder, J. L. Lebowitz, E. Lieb, *Properties of a harmonic crystal in a stationary
  nonequilibrium state*, J. Math. Phys. **8**, 1073 (1967)
-/

@[expose] public section

open Matrix

namespace PhysicsMath.StatisticalMechanics.HeatConduction

private theorem wall_comp_succ {N : ℕ} (f : ℕ → ℝ) {m : ℕ} (hm : m ≤ N + 1) :
    wall (fun l : Fin N => f (l + 1)) m
      = f m - (if m = 0 then f 0 else 0) - (if m = N + 1 then f (N + 1) else 0) := by
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · simp
  rcases hm.eq_or_lt with rfl | h
  · rw [wall_of_lt _ (Nat.lt_succ_self N), ite_eq_right (Nat.succ_ne_zero N), ite_eq_left rfl]
    ring
  · obtain ⟨i, rfl⟩ : ∃ i : Fin N, m = i + 1 := ⟨⟨m - 1, by omega⟩, by simp; omega⟩
    rw [wall_apply, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, sub_zero]

/-- The entries of `K M` for a matrix `M` with entries `f a b`, sites counted from `1`. -/
private theorem springMatrix_mul_of {N : ℕ} (k : ℝ) (f : ℕ → ℕ → ℝ) (i j : Fin N) :
    (springMatrix N k * of fun i j : Fin N => f (i + 1) (j + 1)) i j
      = k * (2 * f (i + 1) (j + 1) - f i (j + 1) - f (i + 2) (j + 1)
        + (if i.val + 1 = 1 then f 0 (j + 1) else 0)
        + (if i.val + 1 = N then f (N + 1) (j + 1) else 0)) := by
  have h : (springMatrix N k * of fun i j : Fin N => f (i + 1) (j + 1)) i j
      = (springMatrix N k *ᵥ fun l : Fin N => f (l + 1) (j + 1)) i := rfl
  rw [h, springMatrix_mulVec,
    wall_comp_succ (fun a => f a (j + 1)) (show i.val + 1 ≤ N + 1 by omega),
    wall_comp_succ (fun a => f a (j + 1)) (show i.val ≤ N + 1 by omega),
    wall_comp_succ (fun a => f a (j + 1)) (show i.val + 2 ≤ N + 1 by omega)]
  have h0 : i.val + 1 ≠ 0 := by omega
  have h1 : i.val + 1 ≠ N + 1 := by omega
  have h2 : i.val ≠ N + 1 := by omega
  have h3 : i.val + 2 ≠ 0 := by omega
  have e1 : (if i.val = 0 then f 0 (j + 1) else 0)
      = if i.val + 1 = 1 then f 0 (j + 1) else 0 := if_congr (by omega) rfl rfl
  have e2 : (if i.val + 2 = N + 1 then f (N + 1) (j + 1) else 0)
      = if i.val + 1 = N then f (N + 1) (j + 1) else 0 := if_congr (by omega) rfl rfl
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, e1, e2]
  ring

namespace BathsAtEnds

variable {P : BathsAtEnds} {N : ℕ}

private theorem friction_mul_velVelExact (hN : 2 ≤ N) {a b : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) :
    (if a = 1 ∨ a = N then P.friction else 0) * P.velVelExact N a b
      = (if a = 1 then P.friction * (if b = 1 then P.hot else 0)
            - (P.hot - P.cold) / 2 * P.stiffness * P.profile N b else 0)
        + (if a = N then P.friction * (if b = N then P.cold else 0)
            + (P.hot - P.cold) / 2 * P.stiffness * P.profile N (N + 1 - b) else 0) := by
  have hγ := P.friction_pos.ne'
  have h1 : (1 : ℕ) ≠ N := by omega
  rcases eq_or_ne a 1 with rfl | h
  · rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl, ite_eq_right h1, velVelExact_one hN, add_zero]
    field_simp
  rcases eq_or_ne a N with rfl | h'
  · rw [ite_eq_left (Or.inr rfl), ite_eq_right h, ite_eq_left rfl, velVelExact_length hN,
      zero_add]
    field_simp
  · rw [ite_eq_right (not_or.2 ⟨h, h'⟩), ite_eq_right h, ite_eq_right h', zero_mul, add_zero]

/-- `K ⟨qp⟩` in terms of the entries. -/
private theorem springMatrix_mul_posVelMatrix (i j : Fin N) :
    (springMatrix N P.stiffness * P.posVelMatrix N) i j
      = P.stiffness * (2 * P.posVelExact N (i + 1) (j + 1) - P.posVelExact N i (j + 1)
        - P.posVelExact N (i + 2) (j + 1)
        + (if i.val + 1 = 1 then P.posVelExact N 0 (j + 1) else 0)
        + (if i.val + 1 = N then P.posVelExact N (N + 1) (j + 1) else 0)) :=
  springMatrix_mul_of _ (P.posVelExact N) i j

/-- The equation of the block `⟨pp⟩`: `⟨qp⟩K - K⟨qp⟩ = Γ⟨pp⟩ + ⟨pp⟩Γ - D`. -/
private theorem velVel_equation (hN : 2 ≤ N) :
    -(springMatrix N P.stiffness * P.posVelMatrix N)
        - (springMatrix N P.stiffness * P.posVelMatrix N)ᵀ
        - diagonal (P.chain N).friction * P.velVelMatrix N
        - P.velVelMatrix N * diagonal (P.chain N).friction
        + diagonal (fun i => 2 * (P.chain N).friction i * (P.chain N).temperature i) = 0 := by
  ext i j
  have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ N := by omega
  have hj : 1 ≤ j.val + 1 ∧ j.val + 1 ≤ N := by omega
  have hY : P.velVelMatrix N i j = P.velVelExact N (i + 1) (j + 1) := rfl
  -- boundary values of `⟨qp⟩`
  have h0 : ∀ b : ℕ, 1 ≤ b → P.posVelExact N 0 b = (P.hot - P.cold) / 2 * P.profile N b := by
    intro b hb
    rw [posVelExact, Nat.cast_zero, sub_zero, oddProfile_of_pos (by omega)]
  have hl : ∀ b : ℕ, b ≤ N → P.posVelExact N (N + 1) b
      = -((P.hot - P.cold) / 2 * P.profile N (N + 1 - b)) := by
    intro b hb
    rw [posVelExact, show (b : ℤ) - ((N + 1 : ℕ) : ℤ) = -((N : ℤ) + 1 - b) by push_cast; ring,
      oddProfile_neg, oddProfile_of_pos (by omega), mul_neg]
  -- the bulk terms cancel by antisymmetry
  have hanti : ∀ a b c d : ℕ, (b : ℤ) - a = -((d : ℤ) - c) →
      P.posVelExact N a b + P.posVelExact N c d = 0 := by
    intro a b c d h
    rw [posVelExact, posVelExact, h, oddProfile_neg]
    ring
  have e1 := hanti (i + 1) (j + 1) (j + 1) (i + 1) (by push_cast; ring)
  have e2 := hanti i (j + 1) (j + 2) (i + 1) (by push_cast; ring)
  have e3 := hanti (i + 2) (j + 1) j (i + 1) (by push_cast; ring)
  have hd : diagonal (fun i => 2 * (P.chain N).friction i * (P.chain N).temperature i) i j
      = (if i.val + 1 = 1 then 2 * P.friction * (if j.val + 1 = 1 then P.hot else 0) else 0)
        + (if i.val + 1 = N then 2 * P.friction * (if j.val + 1 = N then P.cold else 0)
          else 0) := by
    rcases eq_or_ne i j with rfl | h
    · rw [diagonal_apply_eq]
      change 2 * (if i.val = 0 ∨ i.val + 1 = N then P.friction else 0)
        * (if i.val = 0 then P.hot else P.cold) = _
      by_cases h1 : i.val = 0
      · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_left (by omega : i.val + 1 = 1),
          ite_eq_left (by omega : i.val + 1 = 1), ite_eq_right (by omega : i.val + 1 ≠ N), add_zero]
      by_cases h2 : i.val + 1 = N
      · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_right (by omega : i.val + 1 ≠ 1),
          ite_eq_left h2, ite_eq_left h2, zero_add]
      · rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), ite_eq_right (by omega : i.val + 1 ≠ 1),
          ite_eq_right h2, mul_zero, zero_mul, add_zero]
    · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
      rw [diagonal_apply_ne _ h]
      split_ifs <;> first | omega | ring
  have hfi : ∀ i : Fin N, (P.chain N).friction i
      = if i.val + 1 = 1 ∨ i.val + 1 = N then P.friction else 0 := fun i =>
    if_congr (by omega) rfl rfl
  have hf1 := friction_mul_velVelExact (P := P) hN (b := j + 1) hi.1 hi.2
  have hf2 := friction_mul_velVelExact (P := P) hN (b := i + 1) hj.1 hj.2
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.neg_apply,
    transpose_apply,
    diagonal_mul, mul_diagonal, hY, hd, Matrix.zero_apply,
    springMatrix_mul_posVelMatrix, springMatrix_mul_posVelMatrix, h0 _ hj.1, h0 _ hi.1,
    hl _ hj.2, hl _ hi.2, hfi, hfi]
  have hj1 : (if j.val + 1 = 1 then 2 * P.friction * (if i.val + 1 = 1 then P.hot else 0) else 0)
      = if i.val + 1 = 1 then 2 * P.friction * (if j.val + 1 = 1 then P.hot else 0) else 0 := by
    split_ifs <;> simp
  have hjN : (if j.val + 1 = N then 2 * P.friction * (if i.val + 1 = N then P.cold else 0) else 0)
      = if i.val + 1 = N then 2 * P.friction * (if j.val + 1 = N then P.cold else 0) else 0 := by
    split_ifs <;> simp
  have hsw : ∀ (c : Prop) [Decidable c] (x y : ℝ),
      (if c then x - y else 0) = (if c then x else 0) - (if c then y else 0) := fun c _ x y => by
    split_ifs <;> simp
  have hsw' : ∀ (c : Prop) [Decidable c] (x y : ℝ),
      (if c then x + y else 0) = (if c then x else 0) + (if c then y else 0) := fun c _ x y => by
    split_ifs <;> simp
  have hm : ∀ (c : Prop) [Decidable c] (x y : ℝ),
      (if c then 2 * x * y else 0) = 2 * (if c then x * y else 0) := fun c _ x y => by
    split_ifs <;> ring
  have hn : ∀ (c : Prop) [Decidable c] (x : ℝ),
      (if c then -x else 0) = -(if c then x else 0) := fun c _ x => by split_ifs <;> simp
  rw [hm, hm] at hj1 hjN ⊢
  rw [hsw, hsw'] at hf1 hf2
  rw [velVelExact_comm (j + 1) (i + 1)] at hf2
  rw [hn, hn]
  have h1N : ¬(1 : ℕ) = N := by omega
  have hN1' : ¬N = 1 := by omega
  by_cases a : i.val + 1 = 1 <;> by_cases b : i.val + 1 = N <;> by_cases c : j.val + 1 = 1
    <;> by_cases d : j.val + 1 = N <;> first
    | omega
    | (simp only [a, b, c, d, h1N, hN1', ite_true, ite_false, true_or, or_true, or_self, mul_zero,
         zero_mul] at hf1 hf2 e1 e2 e3 ⊢
       linear_combination (-P.stiffness * 2) * e1 + P.stiffness * e2 + P.stiffness * e3
         - hf1 - hf2)

/-- The column of `K⟨qp⟩` at the first particle. -/
private theorem friction_mul_spring_first (hN : 2 ≤ N) {i j : Fin N} (hj : j.val = 0)
    (hi : i.val ≠ 0) :
    P.friction * (springMatrix N P.stiffness * P.posVelMatrix N) i j
      = (P.hot - P.cold) / 2 * P.stiffness * (P.stiffness / P.friction * P.profile N i
        - if i.val = 1 then 1 else 0) := by
  have hγ := P.friction_pos.ne'
  have hv : ∀ a : ℕ, 2 ≤ a →
      P.posVelExact N a 1 = -((P.hot - P.cold) / 2 * P.profile N ((a : ℤ) - 1)) := by
    intro a ha
    rw [posVelExact, show ((1 : ℕ) : ℤ) - a = -((a : ℤ) - 1) by push_cast; ring,
      oddProfile_neg, oddProfile_of_pos (by omega), mul_neg]
  have hlast : P.posVelExact N (N + 1) 1 = 0 := by
    rw [hv _ (by omega), show ((N + 1 : ℕ) : ℤ) - 1 = N by push_cast; ring]
    simp
  have hprev : P.posVelExact N i 1 = -((P.hot - P.cold) / 2
      * (P.profile N ((i : ℤ) - 1) - if i.val = 1 then 1 / P.friction else 0)) := by
    by_cases h1 : i.val = 1
    · rw [ite_eq_left h1, h1, posVelExact, Nat.cast_one, sub_self, oddProfile_zero,
        profile_zero (by omega), sub_self]
      simp
    · rw [ite_eq_right h1, sub_zero, hv _ (by omega)]
  have hrec := P.profile_add (N := N) (i : ℤ)
  rw [springMatrix_mul_posVelMatrix, hj, zero_add, hlast, ite_eq_right (by omega : i.val + 1 ≠ 1),
    ite_self, add_zero, add_zero, hv (i + 1) (by omega), hv (i + 2) (by omega), hprev,
    show ((i.val + 1 : ℕ) : ℤ) - 1 = i by push_cast; ring,
    show ((i.val + 2 : ℕ) : ℤ) - 1 = (i : ℤ) + 1 by push_cast; ring,
    eq_sub_of_add_eq hrec]
  split_ifs <;> (field_simp; ring)

/-- The column of `K⟨qp⟩` at the last particle. -/
private theorem friction_mul_spring_last (hN : 2 ≤ N) {i j : Fin N} (hj : j.val + 1 = N)
    (hi : i.val + 1 ≠ N) :
    P.friction * (springMatrix N P.stiffness * P.posVelMatrix N) i j
      = (P.hot - P.cold) / 2 * P.stiffness
        * ((if i.val + 2 = N then 1 else 0)
          - P.stiffness / P.friction * P.profile N ((N : ℤ) - i - 1)) := by
  have hγ := P.friction_pos.ne'
  have hv : ∀ a : ℕ, a < N → P.posVelExact N a N
      = (P.hot - P.cold) / 2 * P.profile N ((N : ℤ) - a) := by
    intro a ha
    rw [posVelExact, oddProfile_of_pos (by omega)]
  have hfirst : P.posVelExact N 0 N = 0 := by
    rw [hv _ (by omega), Nat.cast_zero, sub_zero, profile_length, mul_zero]
  have hnext : P.posVelExact N (i + 2) N = (P.hot - P.cold) / 2
      * (P.profile N ((N : ℤ) - i - 2) - if i.val + 2 = N then 1 / P.friction else 0) := by
    by_cases h1 : i.val + 2 = N
    · rw [ite_eq_left h1, h1, posVelExact, sub_self, oddProfile_zero,
        show (N : ℤ) - i - 2 = 0 by omega, profile_zero (by omega), sub_self]
    · rw [ite_eq_right h1, sub_zero, hv _ (by omega)]
      congr 2
      push_cast
      ring
  have hrec := P.profile_add (N := N) ((N : ℤ) - i - 1)
  rw [show (N : ℤ) - i - 1 + 1 = N - i by ring, show (N : ℤ) - i - 1 - 1 = N - i - 2 by ring]
    at hrec
  rw [springMatrix_mul_posVelMatrix, hj, hfirst, ite_eq_right hi, ite_self, add_zero, add_zero,
    hv (i + 1) (by omega), hv i (by omega), hnext,
    show (N : ℤ) - ((i.val + 1 : ℕ) : ℤ) = N - i - 1 by push_cast; ring,
    eq_sub_of_add_eq hrec]
  split_ifs <;> (field_simp; ring)

/-- The part of the diagonal of `⟨pp⟩` that depends on the site. -/
private noncomputable def diagValue (P : BathsAtEnds) (N c : ℕ) : ℝ :=
  (P.hot + P.cold) / 2
    + (P.hot - P.cold) / 2 * ((if c = 1 then 1 else 0) - (if c = N then 1 else 0))

/-- The part of the entries of `⟨pp⟩` that decays with the distance from the ends. -/
private noncomputable def endValue (P : BathsAtEnds) (N : ℕ) (m : ℤ) : ℝ :=
  (P.hot - P.cold) / 2 * (P.stiffness / P.friction) * P.profile N m

private theorem velVelExact_eq (c d : ℕ) : P.velVelExact N c d
    = (if c = d then diagValue P N d else 0) - endValue P N ((c : ℤ) + d - 1) := by
  rw [velVelExact, diagValue, endValue]
  by_cases h : c = d
  · subst h
    simp only [ite_true, and_self]
    ring
  · have e1 : ¬(c = 1 ∧ d = 1) := by omega
    have eN : ¬(c = N ∧ d = N) := by omega
    simp only [h, e1, eN, ite_false]
    ring

/-- `K⟨pp⟩` away from the diagonal. -/
private theorem springMatrix_mul_velVelMatrix_apply {a b : Fin N} (hab : a ≠ b) :
    (springMatrix N P.stiffness * P.velVelMatrix N) a b
      = P.stiffness * (endValue P N ((a : ℤ) + b) + endValue P N ((a : ℤ) + b + 2)
        - 2 * endValue P N ((a : ℤ) + b + 1)
        - ((if a.val = b.val + 1 then diagValue P N (b + 1) else 0)
          + (if a.val + 2 = b.val + 1 then diagValue P N (b + 1) else 0))
        - (if a.val = 0 then endValue P N b else 0)
        + (if a.val + 1 = N then endValue P N ((N : ℤ) - b - 1) else 0)) := by
  have hKY : (springMatrix N P.stiffness * P.velVelMatrix N) a b
      = P.stiffness * (2 * P.velVelExact N (a + 1) (b + 1) - P.velVelExact N a (b + 1)
        - P.velVelExact N (a + 2) (b + 1)
        + (if a.val + 1 = 1 then P.velVelExact N 0 (b + 1) else 0)
        + (if a.val + 1 = N then P.velVelExact N (N + 1) (b + 1) else 0)) :=
    springMatrix_mul_of _ (P.velVelExact N) a b
  set g : ℕ → ℝ := diagValue P N with hg
  set q : ℤ → ℝ := endValue P N with hq
  have hy : ∀ c d : ℕ, P.velVelExact N c d
      = (if c = d then g d else 0) - q ((c : ℤ) + d - 1) := velVelExact_eq
  have hF : ∀ a b : Fin N, a ≠ b → P.velVelExact N (a + 1) (b + 1)
      = -q ((a : ℤ) + b + 1) := by
    intro a b hab
    have hab' : a.val ≠ b.val := fun e => hab (Fin.ext e)
    rw [hy, ite_eq_right (by omega), zero_sub,
      show ((a.val + 1 : ℕ) : ℤ) + (b.val + 1 : ℕ) - 1 = a + b + 1 by push_cast; ring]
  have hqN : ∀ m : ℤ, q (N + m) = -q (N - m) := fun m => by
    simp only [hq, endValue, profile_length_add, mul_neg]
  have hN1 : ∀ a : Fin N, q (((N + 1 : ℕ) : ℤ) + (a.val + 1 : ℕ) - 1)
      = -q ((N : ℤ) - a - 1) := fun a => by
    rw [show ((N + 1 : ℕ) : ℤ) + (a.val + 1 : ℕ) - 1 = N + ((a : ℤ) + 1) by push_cast; ring, hqN,
      sub_add_eq_sub_sub]
  have h0 : ∀ a : Fin N, q (((0 : ℕ) : ℤ) + (a.val + 1 : ℕ) - 1) = q a := fun a => by
    congr 1
    push_cast
    ring
  have hm : ∀ a b : ℕ, q ((a : ℤ) + (b + 1 : ℕ) - 1) = q ((a : ℤ) + b) := fun a b => by
    congr 1
    push_cast
    ring
  have hbd : ∀ a b : Fin N, (if a.val + 1 = 1 then P.velVelExact N 0 (b + 1) else 0)
        = -(if a.val = 0 then q b else 0)
      ∧ (if a.val + 1 = N then P.velVelExact N (N + 1) (b + 1) else 0)
        = (if a.val + 1 = N then q ((N : ℤ) - b - 1) else 0) := by
    intro a b
    have hb := b.isLt
    constructor
    · rw [hy, h0, ite_eq_right (by omega : ¬0 = b.val + 1), zero_sub]
      by_cases h : a.val = 0
      · rw [ite_eq_left (by omega : a.val + 1 = 1), ite_eq_left h]
      · rw [ite_eq_right (by omega : ¬a.val + 1 = 1), ite_eq_right h, neg_zero]
    · rw [hy, hN1, ite_eq_right (by omega : ¬N + 1 = b.val + 1), zero_sub, neg_neg]
  have hab' : a.val ≠ b.val := fun e => hab (Fin.ext e)
  rw [hKY, (hbd a b).1, (hbd a b).2, hF a b hab, hy a (b + 1), hy (a + 2) (b + 1), hm, hm,
    show ((a.val + 2 : ℕ) : ℤ) + b.val = (a : ℤ) + b + 2 by push_cast; ring]
  ring

/-- The entries of `K⟨qp⟩Γ` away from the diagonal: only the columns of the ends. -/
private theorem springMatrix_mul_posVelMatrix_mul_friction (hN : 2 ≤ N) {a b : Fin N}
    (hab : a ≠ b) :
    (springMatrix N P.stiffness * P.posVelMatrix N) a b * (P.chain N).friction b
      = (P.hot - P.cold) / 2 * P.stiffness
        * ((if b.val = 0 then P.stiffness / P.friction * P.profile N a
              - (if a.val = 1 then 1 else 0) else 0)
          + (if b.val + 1 = N then (if a.val + 2 = N then 1 else 0)
              - P.stiffness / P.friction * P.profile N ((N : ℤ) - a - 1) else 0)) := by
  have hab' : a.val ≠ b.val := fun e => hab (Fin.ext e)
  change _ * (if b.val = 0 ∨ b.val + 1 = N then P.friction else 0) = _
  by_cases h1 : b.val = 0
  · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right (by omega : b.val + 1 ≠ N),
      add_zero, mul_comm, friction_mul_spring_first hN h1 (by omega)]
  by_cases h2 : b.val + 1 = N
  · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add, mul_comm,
      friction_mul_spring_last hN h2 (by omega)]
  · rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2, mul_zero, add_zero,
      mul_zero]

/-- The terms of `K⟨pp⟩` on the diagonal of `⟨pp⟩`, which only neighbours see. -/
private theorem diagValue_neighbours (hN : 2 ≤ N) (i j : Fin N) :
    ((if i.val = j.val + 1 then diagValue P N (j + 1) else 0)
        + (if i.val + 2 = j.val + 1 then diagValue P N (j + 1) else 0))
      - ((if j.val = i.val + 1 then diagValue P N (i + 1) else 0)
        + (if j.val + 2 = i.val + 1 then diagValue P N (i + 1) else 0))
      = (P.hot - P.cold) / 2 * (((if j.val = 0 then if i.val = 1 then 1 else 0 else 0)
          - (if j.val + 1 = N then if i.val + 2 = N then 1 else 0 else 0))
        - ((if i.val = 0 then if j.val = 1 then 1 else 0 else 0)
          - (if i.val + 1 = N then if j.val + 2 = N then 1 else 0 else 0))) := by
  set g : ℕ → ℝ := diagValue P N with hg
  have key : ∀ i j : ℕ, i < N → j < N → j = i + 1 →
      g (j + 1) - g (i + 1) = (P.hot - P.cold) / 2
        * (((if j = 0 then if i = 1 then 1 else 0 else 0)
            - (if j + 1 = N then if i + 2 = N then 1 else 0 else 0))
          - ((if i = 0 then if j = 1 then 1 else 0 else 0)
            - (if i + 1 = N then if j + 2 = N then 1 else 0 else 0))) := by
    rintro i j hi hj rfl
    have e1 : ¬i + 1 + 1 = 1 := by omega
    have e2 : ¬i + 1 = N := by omega
    have e3 : ¬i + 1 = 0 := by omega
    simp only [hg, diagValue, e1, e2, e3, ite_false,
      show (i + 1 + 1 = N) = (i + 2 = N) from rfl, show (i + 1 = 1) = (i = 0) by simp]
    split_ifs <;> first | omega | ring
  by_cases h1 : i.val = j.val + 1
  · have e1 : ¬i.val + 2 = j.val + 1 := by omega
    have e2 : ¬j.val = i.val + 1 := by omega
    have e3 : j.val + 2 = i.val + 1 := by omega
    rw [ite_eq_left h1, ite_eq_right e1, ite_eq_right e2, ite_eq_left e3, add_zero, zero_add,
      ← neg_sub, key j i j.isLt i.isLt h1]
    ring
  by_cases h2 : j.val = i.val + 1
  · have e1 : i.val + 2 = j.val + 1 := by omega
    have e3 : ¬j.val + 2 = i.val + 1 := by omega
    rw [ite_eq_right h1, ite_eq_left e1, ite_eq_left h2, ite_eq_right e3, add_zero, zero_add,
      key i j i.isLt j.isLt h2]
  have e1 : ¬i.val + 2 = j.val + 1 := by omega
  have e3 : ¬j.val + 2 = i.val + 1 := by omega
  rw [ite_eq_right h1, ite_eq_right e1, ite_eq_right h2, ite_eq_right e3]
  have := i.isLt
  have := j.isLt
  split_ifs <;> first | omega | ring

/-- The symmetry of `⟨qq⟩`: `K⟨pp⟩ - ⟨pp⟩K = K⟨qp⟩Γ + Γ⟨qp⟩K`. -/
private theorem spring_velVel_sub (hN : 2 ≤ N) :
    springMatrix N P.stiffness * P.velVelMatrix N - P.velVelMatrix N * springMatrix N P.stiffness
      = springMatrix N P.stiffness * P.posVelMatrix N * diagonal (P.chain N).friction
        - diagonal (P.chain N).friction
          * (springMatrix N P.stiffness * P.posVelMatrix N)ᵀ := by
  have hYK : P.velVelMatrix N * springMatrix N P.stiffness
      = (springMatrix N P.stiffness * P.velVelMatrix N)ᵀ := by
    rw [transpose_mul, velVelMatrix_transpose, springMatrix_transpose]
  rw [hYK]
  ext i j
  rw [Matrix.sub_apply, Matrix.sub_apply, transpose_apply, mul_diagonal, diagonal_mul,
    transpose_apply]
  rcases eq_or_ne i j with rfl | hij
  · ring
  rw [mul_comm ((P.chain N).friction i), springMatrix_mul_posVelMatrix_mul_friction hN hij,
    springMatrix_mul_posVelMatrix_mul_friction hN hij.symm,
    springMatrix_mul_velVelMatrix_apply hij, springMatrix_mul_velVelMatrix_apply hij.symm,
    show ((j : ℤ) + i) = (i : ℤ) + j by ring]
  have hsplit : ∀ (c d : Prop) [Decidable c] [Decidable d] (m : ℤ),
      (P.hot - P.cold) / 2 * P.stiffness
          * (if c then P.stiffness / P.friction * P.profile N m - (if d then 1 else 0) else 0)
        = P.stiffness * ((if c then endValue P N m else 0)
          - (P.hot - P.cold) / 2 * (if c then if d then 1 else 0 else 0)) := fun c d _ _ m => by
    by_cases h : c <;> simp only [h, ite_true, ite_false, mul_zero, sub_zero, endValue]
    ring
  have hsplit' : ∀ (c d : Prop) [Decidable c] [Decidable d] (m : ℤ),
      (P.hot - P.cold) / 2 * P.stiffness
          * (if c then (if d then 1 else 0) - P.stiffness / P.friction * P.profile N m else 0)
        = P.stiffness * ((P.hot - P.cold) / 2 * (if c then if d then 1 else 0 else 0)
          - (if c then endValue P N m else 0)) := fun c d _ _ m => by
    by_cases h : c <;> simp only [h, ite_true, ite_false, mul_zero, sub_zero, endValue]
    ring
  rw [mul_add ((P.hot - P.cold) / 2 * P.stiffness), mul_add ((P.hot - P.cold) / 2 * P.stiffness),
    hsplit, hsplit, hsplit', hsplit']
  linear_combination (-P.stiffness) * diagValue_neighbours (P := P) hN i j

/-- The exact formulas solve the equations of the second moments. -/
theorem isStationaryMoments_exactMoments (hN : 2 ≤ N) (hl : P.rate = 0) :
    (P.chain N).IsStationaryMoments (P.exactMoments N) := by
  have hKG := springMatrix_mul_greenMatrix (N := N) P.stiffness_pos.ne'
  have hGK : greenMatrix N P.stiffness * springMatrix N P.stiffness = 1 := mul_eq_one_comm.1 hKG
  set K := springMatrix N P.stiffness with hK
  set Γ := diagonal (P.chain N).friction with hΓ
  set Y := P.velVelMatrix N with hY
  set Z := P.posVelMatrix N with hZ
  set X := P.posPosMatrix N with hX
  have hZt : Zᵀ = -Z := posVelMatrix_transpose
  have hYt : Yᵀ = Y := velVelMatrix_transpose
  have hXK : X * K = Y - Z * Γ := by
    rw [hX, posPosMatrix, Matrix.mul_assoc, hGK, Matrix.mul_one]
  have hXt : Xᵀ = X := by
    have hsym : K * (Y - Z * Γ) = (Y - Z * Γ)ᵀ * K := by
      have h := spring_velVel_sub (P := P) (N := N) hN
      rw [transpose_mul, springMatrix_transpose, hZt] at h
      have hG : Γᵀ = Γ := diagonal_transpose _
      rw [transpose_sub, transpose_mul, hYt, hG, hZt, Matrix.mul_sub, Matrix.sub_mul,
        ← sub_eq_zero]
      have h' : K * Y - Y * K - (K * Z * Γ - Γ * (-Z * K)) = 0 := sub_eq_zero.2 h
      rw [← h']
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      abel
    have hXG : X = (Y - Z * Γ) * greenMatrix N P.stiffness := rfl
    calc Xᵀ = greenMatrix N P.stiffness * (Y - Z * Γ)ᵀ := by
          rw [hXG, transpose_mul, greenMatrix_transpose]
      _ = greenMatrix N P.stiffness * ((Y - Z * Γ)ᵀ * K) * greenMatrix N P.stiffness := by
          simp only [Matrix.mul_assoc, hKG, Matrix.mul_one]
      _ = X := by
          rw [← hsym, ← Matrix.mul_assoc, hGK, Matrix.one_mul, ← hXG]
  have hsymm : (P.exactMoments N).IsSymm := by
    change (fromBlocks X Z Zᵀ Y)ᵀ = fromBlocks X Z Zᵀ Y
    rw [fromBlocks_transpose, hXt, hYt, transpose_transpose]
  refine ⟨hsymm, ?_⟩
  have hA : (P.chain N).momentMatrix = fromBlocks 0 1 (-K) (-Γ) := by
    have : (fun i => (P.chain N).friction i + 2 * (P.chain N).rate) = (P.chain N).friction := by
      funext i
      change _ + 2 * P.rate = _
      rw [hl, mul_zero, add_zero]
    rw [Chain.momentMatrix, this]
    rfl
  have hD : (P.chain N).momentSource (P.exactMoments N) = fromBlocks 0 0 0
      (diagonal fun i => 2 * (P.chain N).friction i * (P.chain N).temperature i) := by
    have h0 : ∀ d : Fin N → ℝ, fromBlocks 0 0 0 (diagonal d)
        = diagonal (Sum.elim (0 : Fin N → ℝ) d) := fun d => by
      rw [← fromBlocks_diagonal]
      congr 1
      exact diagonal_zero.symm
    rw [h0, Chain.momentSource]
    refine congrArg diagonal (funext fun a => ?_)
    rcases a with i | i
    · rfl
    · change _ + 4 * P.rate * _ = _
      rw [hl, mul_zero, zero_mul, add_zero]
      rfl
  have hC : P.exactMoments N = fromBlocks X Z Zᵀ Y := rfl
  have hAC : (P.chain N).momentMatrix * P.exactMoments N
      = fromBlocks Zᵀ Y (-(K * X) - Γ * Zᵀ) (-(K * Z) - Γ * Y) := by
    rw [hA, hC, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.one_mul, zero_add, Matrix.neg_mul, ← sub_eq_add_neg]
  have hCA : P.exactMoments N * (P.chain N).momentMatrixᵀ
      = ((P.chain N).momentMatrix * P.exactMoments N)ᵀ := by
    rw [transpose_mul, hsymm.eq]
  have h12 : Y - X * K - Z * Γ = 0 := by
    rw [hXK]
    abel
  have hKt : Kᵀ = K := springMatrix_transpose _
  have hΓt : Γᵀ = Γ := diagonal_transpose _
  rw [hCA, hAC, hD, fromBlocks_transpose, fromBlocks_add, fromBlocks_add, ← fromBlocks_zero]
  congr 1
  · rw [transpose_transpose, hZt]
    abel
  · rw [transpose_sub, transpose_neg, transpose_mul, transpose_mul, transpose_transpose, hXt, hKt,
      hΓt, add_zero, ← h12]
    abel
  · rw [hYt, add_zero]
    have := congrArg transpose h12
    rw [transpose_sub, transpose_sub, transpose_mul, transpose_mul, transpose_zero, hXt, hYt, hKt,
      hΓt] at this
    rw [← this, hZt, Matrix.mul_neg]
    abel
  · rw [transpose_sub, transpose_neg, transpose_mul, transpose_mul, hYt, hΓt]
    have h := velVel_equation (P := P) (N := N) hN
    rw [← h, transpose_mul, hKt]
    abel

/-- Every solution of the equations of the second moments is the exact one. -/
theorem eq_exactMoments {C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
    (h : (P.chain N).IsStationaryMoments C) (hN : 2 ≤ N) (hl : P.rate = 0) :
    C = P.exactMoments N :=
  h.eq P.hasFirstBath (isStationaryMoments_exactMoments hN hl)

end BathsAtEnds

end PhysicsMath.StatisticalMechanics.HeatConduction
