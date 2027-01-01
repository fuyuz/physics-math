module

public import PhysicsMath.QuantumMechanics.Nonlocality.CHSH

/-!
# Fine's theorem

For two settings and two outcomes on each side, the CHSH inequalities are not only necessary for a
local model but, together with no-signalling, sufficient.

## Main results
- `isLocal_iff_noSignalling_and_chsh`: a local model exists exactly if `p` consists of probability
  distributions, satisfies no-signalling and all eight CHSH inequalities

The first half of Fine's theorem, local model ↔ joint distribution of all four outcomes, is
`isLocal_iff_exists_joint_distribution` in `Local`.

## Idea of the proof
Write the outcomes as `±1`, with `a₀, a₁` for the first party and `b₀, b₁` for the second. One
first chooses the correlation `t = ⟨b₀ b₁⟩`, which no experiment observes; the CHSH inequalities
are what makes a consistent choice possible (`exists_common_correlation`). Then, for each setting
`x` of the first party, one finds a distribution of `(a_x, b₀, b₁)` (`exists_triple`), and glues
the two along `(b₀, b₁)`.

## References
- A. Fine, *Hidden variables, joint probability, and the Bell inequalities*, Phys. Rev. Lett. 48,
  291 (1982)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.Nonlocality

/-- `|x| + |y| ≤ 2` is the conjunction of four linear inequalities. -/
theorem abs_add_abs_le_two {x y : ℝ} (h₁ : x + y ≤ 2) (h₂ : x - y ≤ 2) (h₃ : -x + y ≤ 2)
    (h₄ : -x - y ≤ 2) : |x| + |y| ≤ 2 := by
  rcases abs_cases x with ⟨hx, -⟩ | ⟨hx, -⟩ <;> rcases abs_cases y with ⟨hy, -⟩ | ⟨hy, -⟩ <;>
    rw [hx, hy] <;> linarith

/-- Three pairs of intervals `[|u + v| - 1, 1 - |u - v|]` have a common point if every lower end is
below every upper end. -/
theorem exists_common_correlation (u v : Fin 3 → ℝ)
    (h : ∀ i j, |u i + v i| + |u j - v j| ≤ 2) :
    ∃ t : ℝ, ∀ i, |u i + v i| - 1 ≤ t ∧ t ≤ 1 - |u i - v i| := by
  refine ⟨Finset.univ.sup' Finset.univ_nonempty fun i => |u i + v i| - 1, fun j =>
    ⟨Finset.le_sup' (fun i => |u i + v i| - 1) (Finset.mem_univ j),
      Finset.sup'_le _ _ fun i _ => by linarith [h i j]⟩⟩

/-- `1 + b u + c v + b c t ≥ 0` for all signs `b`, `c` if `t` lies in the interval of `u`, `v`. -/
theorem sign_form_nonneg {u v t : ℝ} (h₁ : |u + v| - 1 ≤ t) (h₂ : t ≤ 1 - |u - v|)
    (b c : Fin 2) : 0 ≤ 1 + sign b * u + sign c * v + sign b * sign c * t := by
  have := le_abs_self (u + v)
  have := neg_le_abs (u + v)
  have := le_abs_self (u - v)
  have := neg_le_abs (u - v)
  fin_cases b <;> fin_cases c <;> simp <;> linarith

/-- A distribution of three `±1` variables `(a, b, c)` with prescribed distributions of the three
pairs. It exists if these are nonnegative and `b`, `c` satisfy the condition with `E₀`, `E₁`. -/
theorem exists_triple (α β₀ β₁ E₀ E₁ t : ℝ)
    (h₀ : ∀ a b : Fin 2, 0 ≤ 1 + sign a * α + sign b * β₀ + sign a * sign b * E₀)
    (h₁ : ∀ a c : Fin 2, 0 ≤ 1 + sign a * α + sign c * β₁ + sign a * sign c * E₁)
    (hβ : ∀ b c : Fin 2, 0 ≤ 1 + sign b * β₀ + sign c * β₁ + sign b * sign c * t)
    (hE : ∀ b c : Fin 2, 0 ≤ 1 + sign b * E₀ + sign c * E₁ + sign b * sign c * t) :
    ∃ r : Fin 2 → Fin 2 → Fin 2 → ℝ, (∀ a b c, 0 ≤ r a b c)
      ∧ (∀ a b, ∑ c, r a b c = (1 + sign a * α + sign b * β₀ + sign a * sign b * E₀) / 4)
      ∧ (∀ a c, ∑ b, r a b c = (1 + sign a * α + sign c * β₁ + sign a * sign c * E₁) / 4)
      ∧ (∀ b c, ∑ a, r a b c = (1 + sign b * β₀ + sign c * β₁ + sign b * sign c * t) / 4) := by
  let L : Fin 2 → Fin 2 → Fin 2 → ℝ := fun a b c =>
    1 + sign a * α + sign b * β₀ + sign c * β₁ + sign a * sign b * E₀ + sign a * sign c * E₁
      + sign b * sign c * t
  let u := max (max (-L 0 0 0) (-L 0 1 1)) (max (-L 1 0 1) (-L 1 1 0))
  have hu : ∀ a b c : Fin 2, 0 ≤ L a b c + sign a * sign b * sign c * u := by
    have even : -L 0 0 0 ≤ u ∧ -L 0 1 1 ≤ u ∧ -L 1 0 1 ≤ u ∧ -L 1 1 0 ≤ u :=
      ⟨le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
        le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
    have odd : u ≤ L 0 0 1 ∧ u ≤ L 0 1 0 ∧ u ≤ L 1 0 0 ∧ u ≤ L 1 1 1 := by
      have a00 := h₀ 0 0
      have a01 := h₀ 0 1
      have a10 := h₀ 1 0
      have a11 := h₀ 1 1
      have b00 := h₁ 0 0
      have b01 := h₁ 0 1
      have b10 := h₁ 1 0
      have b11 := h₁ 1 1
      have c00 := hβ 0 0
      have c01 := hβ 0 1
      have c10 := hβ 1 0
      have c11 := hβ 1 1
      have d00 := hE 0 0
      have d01 := hE 0 1
      have d10 := hE 1 0
      have d11 := hE 1 1
      simp only [sign_zero, sign_one] at a00 a01 a10 a11 b00 b01 b10 b11
      simp only [sign_zero, sign_one] at c00 c01 c10 c11 d00 d01 d10 d11
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
        simp only [L, sign_zero, sign_one] <;> linarith
    intro a b c
    obtain ⟨e1, e2, e3, e4⟩ := even
    obtain ⟨o1, o2, o3, o4⟩ := odd
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp <;> linarith
  refine ⟨fun a b c => (L a b c + sign a * sign b * sign c * u) / 8,
    fun a b c => div_nonneg (hu a b c) (by norm_num), fun a b => ?_, fun a c => ?_,
    fun b c => ?_⟩ <;>
    simp only [L, Fin.sum_univ_two, sign_zero, sign_one] <;> ring

/-- A behaviour with two settings and two outcomes that satisfies no-signalling is determined by
the expectation values `α x`, `β y` of the single outcomes and the correlators. -/
theorem IsNoSignalling.eq_moments {p : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2)}
    (hp : IsBehaviour p) (h : IsNoSignalling p) (a b x y : Fin 2) :
    p a b x y = (1 + sign a * (∑ a', sign a' * marginalFst p a' x 0)
      + sign b * (∑ b', sign b' * marginalSnd p b' 0 y)
      + sign a * sign b * correlator p x y) / 4 := by
  have f0 := h.fst 0 x y 0
  have f1 := h.fst 1 x y 0
  have g0 := h.snd 0 x 0 y
  have g1 := h.snd 1 x 0 y
  have n1 := hp.sum_eq_one x y
  have n2 := hp.sum_eq_one x 0
  have n3 := hp.sum_eq_one 0 y
  simp only [marginalFst, marginalSnd, correlator, Fin.sum_univ_two, sign_zero, sign_one]
    at f0 f1 g0 g1 n1 n2 n3 ⊢
  fin_cases a <;> fin_cases b <;> simp <;> linarith

/-- A sum over the functions on `Fin 2` is a double sum over their two values. -/
theorem sum_fin_two_arrow {α M : Type*} [Fintype α] [AddCommMonoid M]
    (F : α → α → M) : ∑ f : Fin 2 → α, F (f 0) (f 1) = ∑ a₀, ∑ a₁, F a₀ a₁ := by
  rw [← Fintype.sum_prod_type fun k : α × α => F k.1 k.2]
  exact Fintype.sum_equiv (finTwoArrowEquiv α) _ _ fun _ => rfl

/-- No-signalling and the CHSH inequalities suffice for a local model. -/
theorem isLocal_of_chsh {p : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2)} (hp : IsBehaviour p)
    (hns : IsNoSignalling p) (hchsh : ∀ x y, |chshAt p x y| ≤ 2) : IsLocal p := by
  let α : Fin 2 → ℝ := fun x => ∑ a, sign a * marginalFst p a x 0
  let β : Fin 2 → ℝ := fun y => ∑ b, sign b * marginalSnd p b 0 y
  let E := correlator p
  have hm : ∀ a b x y, p a b x y
      = (1 + sign a * α x + sign b * β y + sign a * sign b * E x y) / 4 :=
    fun a b x y => hns.eq_moments hp a b x y
  have hpos : ∀ a b x y, 0 ≤ 1 + sign a * α x + sign b * β y + sign a * sign b * E x y :=
    fun a b x y => by linarith [hm a b x y, hp.nonneg a b x y]
  -- the common correlation `t` of the two outcomes of the second party
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ i : Fin 3,
      |![β 0, E 0 0, E 1 0] i + ![β 1, E 0 1, E 1 1] i| - 1 ≤ t
        ∧ t ≤ 1 - |![β 0, E 0 0, E 1 0] i - ![β 1, E 0 1, E 1 1] i| := by
    refine exists_common_correlation _ _ fun i j => ?_
    have c00 := abs_le.mp (hchsh 0 0)
    have c01 := abs_le.mp (hchsh 0 1)
    have c10 := abs_le.mp (hchsh 1 0)
    have c11 := abs_le.mp (hchsh 1 1)
    simp [chshAt, Fin.sum_univ_two] at c00 c01 c10 c11
    change -2 ≤ -E 0 0 + E 0 1 + (E 1 0 + E 1 1) ∧ -E 0 0 + E 0 1 + (E 1 0 + E 1 1) ≤ 2 at c00
    change -2 ≤ E 0 0 + -E 0 1 + (E 1 0 + E 1 1) ∧ E 0 0 + -E 0 1 + (E 1 0 + E 1 1) ≤ 2 at c01
    change -2 ≤ E 0 0 + E 0 1 + (-E 1 0 + E 1 1) ∧ E 0 0 + E 0 1 + (-E 1 0 + E 1 1) ≤ 2 at c10
    change -2 ≤ E 0 0 + E 0 1 + (E 1 0 + -E 1 1) ∧ E 0 0 + E 0 1 + (E 1 0 + -E 1 1) ≤ 2 at c11
    have q : ∀ x : Fin 2, ∀ a b b' : Fin 2,
        0 ≤ 1 + sign a * α x + sign b * β 0 + sign a * sign b * E x 0
          ∧ 0 ≤ 1 + sign a * α x + sign b' * β 1 + sign a * sign b' * E x 1 :=
      fun x a b b' => ⟨hpos a b x 0, hpos a b' x 1⟩
    have q000 := q 0 0 0 0
    have q001 := q 0 0 0 1
    have q010 := q 0 0 1 0
    have q011 := q 0 0 1 1
    have q100 := q 0 1 0 0
    have q101 := q 0 1 0 1
    have q110 := q 0 1 1 0
    have q111 := q 0 1 1 1
    have r000 := q 1 0 0 0
    have r001 := q 1 0 0 1
    have r010 := q 1 0 1 0
    have r011 := q 1 0 1 1
    have r100 := q 1 1 0 0
    have r101 := q 1 1 0 1
    have r110 := q 1 1 1 0
    have r111 := q 1 1 1 1
    simp only [sign_zero, sign_one] at q000 q001 q010 q011 q100 q101 q110 q111
    simp only [sign_zero, sign_one] at r000 r001 r010 r011 r100 r101 r110 r111
    fin_cases i <;> fin_cases j <;> simp <;>
      refine abs_add_abs_le_two ?_ ?_ ?_ ?_ <;>
      linarith
  have hβ := fun b c => sign_form_nonneg (ht 0).1 (ht 0).2 b c
  have hE : ∀ x : Fin 2, ∀ b c : Fin 2,
      0 ≤ 1 + sign b * E x 0 + sign c * E x 1 + sign b * sign c * t := by
    intro x b c
    fin_cases x
    · exact sign_form_nonneg (ht 1).1 (ht 1).2 b c
    · exact sign_form_nonneg (ht 2).1 (ht 2).2 b c
  choose r hr0 hr₀ hr₁ hrbc using fun x => exists_triple (α x) (β 0) (β 1) (E x 0) (E x 1) t
    (fun a b => hpos a b x 0) (fun a c => hpos a c x 1) hβ (hE x)
  -- glue the two distributions along the outcomes of the second party
  let m : Fin 2 → Fin 2 → ℝ := fun b c =>
    (1 + sign b * β 0 + sign c * β 1 + sign b * sign c * t) / 4
  have hglue : ∀ x x' a b c, r x a b c * (∑ a', r x' a' b c) / m b c = r x a b c := by
    intro x x' a b c
    rw [show ∑ a', r x' a' b c = m b c from hrbc x' b c]
    by_cases h0 : m b c = 0
    · have hz : ∑ a', r x a' b c = 0 := by rw [hrbc x b c]; exact h0
      rw [(Finset.sum_eq_zero_iff_of_nonneg fun a' _ => hr0 x a' b c).mp hz a
        (Finset.mem_univ a), zero_mul, zero_div]
    · exact mul_div_cancel_right₀ _ h0
  let g : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun a₀ a₁ b₀ b₁ =>
    r 0 a₀ b₀ b₁ * r 1 a₁ b₀ b₁ / m b₀ b₁
  have hg0 : ∀ a b c, ∑ a₁, g a a₁ b c = r 0 a b c := fun a b c => by
    simp only [g]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    exact hglue 0 1 a b c
  have hg1 : ∀ a b c, ∑ a₀, g a₀ a b c = r 1 a b c := fun a b c => by
    simp only [g, mul_comm (r 0 _ _ _)]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    exact hglue 1 0 a b c
  -- the joint distribution of all four outcomes
  let w : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) → ℝ := fun s => g (s.1 0) (s.1 1) (s.2 0) (s.2 1)
  have hw : ∀ a b x y, p a b x y = ∑ s, w s * deterministic s.1 s.2 a b x y := by
    intro a b x y
    have hsum : ∑ s, w s * deterministic s.1 s.2 a b x y
        = ∑ a₀, ∑ a₁, ∑ b₀, ∑ b₁, g a₀ a₁ b₀ b₁
          * ((if ![a₀, a₁] x = a then 1 else 0) * (if ![b₀, b₁] y = b then 1 else 0)) := by
      let F : (Fin 2 → Fin 2) → (Fin 2 → Fin 2) → ℝ := fun f k =>
        g (f 0) (f 1) (k 0) (k 1)
          * ((if ![f 0, f 1] x = a then 1 else 0) * (if ![k 0, k 1] y = b then 1 else 0))
      have hF : ∀ f k : Fin 2 → Fin 2, w (f, k) * deterministic f k a b x y = F f k := by
        intro f k
        have hf : ![f 0, f 1] = f := by
          ext i
          fin_cases i <;> rfl
        have hk : ![k 0, k 1] = k := by
          ext i
          fin_cases i <;> rfl
        simp only [F, w, hf, hk, deterministic]
      rw [Fintype.sum_prod_type]
      simp only [hF, F]
      rw [sum_fin_two_arrow fun a₀ a₁ => ∑ k : Fin 2 → Fin 2, g a₀ a₁ (k 0) (k 1)
        * ((if ![a₀, a₁] x = a then 1 else 0) * (if ![k 0, k 1] y = b then 1 else 0))]
      refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun a₁ _ => ?_
      exact sum_fin_two_arrow fun b₀ b₁ => g a₀ a₁ b₀ b₁
        * ((if ![a₀, a₁] x = a then 1 else 0) * (if ![b₀, b₁] y = b then 1 else 0))
    have A : ∀ a b, ∑ c, r 0 a b c = p a b 0 0 := fun a b => by rw [hr₀, hm]
    have B : ∀ a c, ∑ b, r 0 a b c = p a c 0 1 := fun a c => by rw [hr₁, hm]
    have C : ∀ a b, ∑ c, r 1 a b c = p a b 1 0 := fun a b => by rw [hr₀, hm]
    have D : ∀ a c, ∑ b, r 1 a b c = p a c 1 1 := fun a c => by rw [hr₁, hm]
    rw [hsum]
    simp only [← hg0, ← hg1, Fin.sum_univ_two] at A B C D
    have A' := A a b
    have B' := B a b
    have C' := C a b
    have D' := D a b
    fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_two] at A' B' C' D' ⊢ <;> linarith
  refine isLocal_iff_exists_weights.mpr ⟨w, fun s => ?_, ?_, hw⟩
  · refine div_nonneg (mul_nonneg (hr0 _ _ _ _) (hr0 _ _ _ _)) ?_
    change 0 ≤ (1 + sign _ * β 0 + sign _ * β 1 + sign _ * sign _ * t) / 4
    exact div_nonneg (hβ _ _) (by norm_num)
  · calc ∑ s, w s = ∑ s, w s * ∑ a, ∑ b, deterministic s.1 s.2 a b 0 0 := by
          simp [deterministic]
      _ = ∑ a, ∑ b, ∑ s, w s * deterministic s.1 s.2 a b 0 0 := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = 1 := by
          simp only [← hw]
          exact hp.sum_eq_one 0 0

/-- **Fine's theorem**: for two settings and two outcomes, a local model exists exactly if `p`
consists of probability distributions, satisfies no-signalling and all eight CHSH inequalities. -/
theorem isLocal_iff_noSignalling_and_chsh
    {p : Behaviour (Fin 2) (Fin 2) (Fin 2) (Fin 2)} :
    IsLocal p ↔ IsBehaviour p ∧ IsNoSignalling p ∧ ∀ x y, |chshAt p x y| ≤ 2 :=
  ⟨fun h => ⟨h.isBehaviour, h.isNoSignalling, h.abs_chshAt_le_two⟩,
    fun ⟨h₁, h₂, h₃⟩ => isLocal_of_chsh h₁ h₂ h₃⟩

end PhysicsMath.QuantumMechanics.Nonlocality
