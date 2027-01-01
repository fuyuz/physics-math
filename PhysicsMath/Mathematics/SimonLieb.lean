module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.RandomCurrents

/-!
# The inequality of Simon and Lieb

The correlation of two spins of a finite graph with nonnegative couplings is bounded by
correlations in a set around one of them times correlations from its boundary. It is derived from
the random current representation. No physical assumption is used.

Below `⟨x y⟩` stands for `⟨σ_{{x} ∆ {y}}⟩`, the correlation of the two spins.

## Main results
- `simon_lieb`: `⟨a z⟩ ≤ ∑ tanh (J e) ⟨a x⟩_S ⟨y z⟩` over the edges `e = {x, y}` that leave a set
  `S` with `a ∈ S`, `z ∉ S`

## References
- B. Simon, *Correlation inequalities and the decay of correlations in ferromagnets*, Commun. Math.
  Phys. **77**, 111 (1980); E. H. Lieb, *A refinement of Simon's correlation inequality*, Commun.
  Math. Phys. **77**, 127 (1980)
-/

@[expose] public section

open Finset Real
open scoped ENNReal NNReal symmDiff

namespace PhysicsMath.Mathematics

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {J : E → ℝ≥0}

/-! ### Tools -/

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem restrictCoupling_univ [DecidableEq E] : restrictCoupling univ J = J := by
  funext e; simp [restrictCoupling]

omit [DecidableEq E] in
/-- The sum over two currents, the second of which has sources `B`, contains currents with sources
`B` in their sum. -/
theorem pairSum_sourced (J J' : E → ℝ≥0) (A B : Finset V) (G : (E → ℕ) → ℝ≥0∞)
    [DecidablePred fun N => Sourced ends univ N B] :
    pairSum ends J J' A B G
      = pairSum ends J J' A B (fun N => if Sourced ends univ N B then G N else 0) := by
  refine tsum_congr fun p => ?_
  split_ifs with h
  swap
  · rfl
  change _ = currentWeight J p.1 * currentWeight J' p.2
    * (if Sourced ends univ (p.1 + p.2) B then G (p.1 + p.2) else 0)
  have hB : Sourced ends univ (p.1 + p.2) B := ⟨p.2, le_add_self, fun _ _ => mem_univ _, h.2⟩
  rw [ite_eq_left hB]

omit [DecidableEq E] in
/-- The switching lemma for two currents with the same couplings and two vertices. -/
theorem switching_pair (J : E → ℝ≥0) (A : Finset V) (a b : V) (G : (E → ℕ) → ℝ≥0∞)
    [DecidablePred fun N => Connected ends univ N a b] :
    pairSum ends J J A ({a} ∆ {b}) G
      = pairSum ends J J (A ∆ ({a} ∆ {b})) ∅
          (fun N => if Connected ends univ N a b then G N else 0) := by
  classical
  classical
  have h := switching ends univ J A ({a} ∆ {b}) G
  rw [restrictCoupling_univ] at h
  rw [h]
  exact pairSum_congr ends _ _ _ _ fun N _ =>
    ite_congr (propext (sourced_iff_connected univ N a b)) (fun _ => rfl) fun _ => rfl

omit [DecidableEq E] in
/-- The sum of the weights of pairs of currents, in terms of correlations. -/
theorem pairSum_one_eq (J J' : E → ℝ≥0) (A B : Finset V) :
    pairSum ends J J' A B (fun _ => 1)
      = ENNReal.ofReal (currentCorr ends J A * currentCorr ends J' B)
        * (currentSum ends J ∅ * currentSum ends J' ∅) := by
  rw [pairSum_one, currentSum_eq_currentCorr ends J A, currentSum_eq_currentCorr ends J' B,
    ENNReal.ofReal_mul (currentCorr_nonneg ends J A)]
  ring

omit [DecidableEq E] in
/-- A product of two partition sums does not vanish. -/
theorem sum_mul_ne_zero (J J' : E → ℝ≥0) :
    currentSum ends J ∅ * currentSum ends J' ∅ ≠ 0 :=
  mul_ne_zero (currentSum_empty_ne_zero ends J) (currentSum_empty_ne_zero ends J')

omit [DecidableEq E] in
/-- A product of two partition sums is finite. -/
theorem sum_mul_ne_top (J J' : E → ℝ≥0) :
    currentSum ends J ∅ * currentSum ends J' ∅ ≠ ⊤ :=
  ENNReal.mul_ne_top (currentSum_ne_top ends J ∅) (currentSum_ne_top ends J' ∅)

/-! ### The inequality of Simon and Lieb -/

/-- The edge `e` has exactly one end in `S`. -/
def Crosses (ends : E → V × V) (S : Finset V) (e : E) : Prop :=
  ¬((ends e).1 ∈ S ↔ (ends e).2 ∈ S)

instance (S : Finset V) : DecidablePred (Crosses ends S) := fun _ => by
  unfold Crosses; infer_instance

/-- The end of `e` in `S`, for an edge that leaves `S`. -/
def innerEnd (ends : E → V × V) (S : Finset V) (e : E) : V :=
  if (ends e).1 ∈ S then (ends e).1 else (ends e).2

/-- The end of `e` outside `S`, for an edge that leaves `S`. -/
def outerEnd (ends : E → V × V) (S : Finset V) (e : E) : V :=
  if (ends e).1 ∈ S then (ends e).2 else (ends e).1

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem edgeSet_eq_inner_outer (S : Finset V) (e : E) :
    edgeSet ends e = {innerEnd ends S e} ∆ {outerEnd ends S e} := by
  unfold edgeSet innerEnd outerEnd
  split_ifs
  exacts [rfl, symmDiff_comm _ _]

private theorem hasSum_parity (x : ℝ) (s : ℝ) :
    HasSum (fun k : ℕ => (x ^ k / k.factorial + s * ((-x) ^ k / k.factorial)) / 2)
      ((Real.exp x + s * Real.exp (-x)) / 2) := by
  have h : ∀ y : ℝ, HasSum (fun k : ℕ => y ^ k / k.factorial) (Real.exp y) := fun y => by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y
  exact ((h x).add ((h (-x)).mul_left s)).div_const 2

/-- The odd terms of the exponential series are `tanh x` times the even ones. -/
private theorem tsum_odd_eq (x : ℝ≥0) :
    (∑' k : ℕ, if Odd k then (x : ℝ≥0∞) ^ k / k.factorial else 0)
      = ENNReal.ofReal (tanh x)
        * ∑' k : ℕ, if Odd k then 0 else (x : ℝ≥0∞) ^ k / k.factorial := by
  have hterm : ∀ k : ℕ, (x : ℝ≥0∞) ^ k / k.factorial
      = ENNReal.ofReal ((x : ℝ) ^ k / k.factorial) := fun k => by
    have h : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    rw [ENNReal.ofReal_div_of_pos h, ENNReal.ofReal_pow x.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_natCast]
  have hsinh : HasSum (fun k : ℕ => if Odd k then (x : ℝ) ^ k / k.factorial else 0)
      (sinh x) := by
    have h := hasSum_parity x (-1)
    rw [neg_one_mul, ← sub_eq_add_neg, ← sinh_eq] at h
    refine h.congr_fun fun k => ?_
    split_ifs with hk
    · rw [hk.neg_pow]; ring
    · rw [(Nat.not_odd_iff_even.mp hk).neg_pow]; ring
  have hcosh : HasSum (fun k : ℕ => if Odd k then 0 else (x : ℝ) ^ k / k.factorial)
      (cosh x) := by
    have h := hasSum_parity x 1
    rw [one_mul, ← cosh_eq] at h
    refine h.congr_fun fun k => ?_
    split_ifs with hk
    · rw [hk.neg_pow]; ring
    · rw [(Nat.not_odd_iff_even.mp hk).neg_pow]; ring
  have hofReal : ∀ (f : ℕ → ℝ) (a : ℝ), (∀ k, 0 ≤ f k) → HasSum f a →
      ∑' k, ENNReal.ofReal (f k) = ENNReal.ofReal a := fun f a hf h => by
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hf h.summable]
  have h1 : (∑' k : ℕ, if Odd k then (x : ℝ≥0∞) ^ k / k.factorial else 0)
      = ENNReal.ofReal (sinh x) := by
    rw [← hofReal _ _ (fun k => by split <;> positivity) hsinh]
    exact tsum_congr fun k => by split <;> simp [hterm]
  have h2 : (∑' k : ℕ, if Odd k then 0 else (x : ℝ≥0∞) ^ k / k.factorial)
      = ENNReal.ofReal (cosh x) := by
    rw [← hofReal _ _ (fun k => by split <;> positivity) hcosh]
    exact tsum_congr fun k => by split <;> simp [hterm]
  rw [h1, h2, ← ENNReal.ofReal_mul (by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr x.coe_nonneg) (cosh_pos _).le), tanh_eq_sinh_div_cosh,
    div_mul_cancel₀ _ (cosh_pos _).ne']

/-- A sum over currents, split according to the value on one edge. -/
private theorem tsum_split_edge (J : E → ℝ≥0) (b : E) (f : (E → ℕ) → ℝ≥0∞) :
    ∑' n : E → ℕ, currentWeight J n * f n
      = ∑' k : ℕ, (J b : ℝ≥0∞) ^ k / k.factorial
        * ∑' m : E → ℕ, currentWeight (Function.update J b 0) m * f (m + Pi.single b k) := by
  have hw : ∀ (k : ℕ) (m : E → ℕ), m b = 0 →
      currentWeight J (m + Pi.single b k)
        = (J b : ℝ≥0∞) ^ k / k.factorial * currentWeight (Function.update J b 0) m := by
    intro k m hm
    simp only [currentWeight]
    rw [← mul_prod_erase _ _ (mem_univ b), ← mul_prod_erase _ _ (mem_univ b)]
    have h1 : (∏ e ∈ univ.erase b, (J e : ℝ≥0∞) ^ (m + Pi.single b k : E → ℕ) e
          / ((m + Pi.single b k : E → ℕ) e).factorial)
        = ∏ e ∈ univ.erase b, (Function.update J b 0 e : ℝ≥0∞) ^ m e / (m e).factorial :=
      prod_congr rfl fun e he => by
        have := ne_of_mem_erase he
        rw [Function.update_of_ne this, Pi.add_apply, Pi.single_eq_of_ne this, add_zero]
    rw [h1, Pi.add_apply, Pi.single_eq_same, hm, zero_add]
    simp
  have h0 : ∀ m : E → ℕ, currentWeight (Function.update J b 0) m ≠ 0 → m b = 0 := fun m h => by
    by_contra hm
    exact h (prod_eq_zero (mem_univ b) (by simp [hm]))
  simp only [← ENNReal.tsum_mul_left]
  refine Eq.trans ?_ (tsum_prod' (f := fun p : ℕ × (E → ℕ) => (J b : ℝ≥0∞) ^ p.1 / p.1.factorial
    * (currentWeight (Function.update J b 0) p.2 * f (p.2 + Pi.single b p.1))))
  refine tsum_eq_tsum_of_ne_zero_bij (fun p => p.1.2 + Pi.single b p.1.1) ?_ ?_ ?_
  · rintro ⟨⟨k, m⟩, h⟩ ⟨⟨k', m'⟩, h'⟩ heq
    have hm := h0 m (left_ne_zero_of_mul (right_ne_zero_of_mul h))
    have hm' := h0 m' (left_ne_zero_of_mul (right_ne_zero_of_mul h'))
    dsimp only at heq
    have hk : k = k' := by simpa [hm, hm'] using congrFun heq b
    subst hk
    have : m = m' := add_right_cancel heq
    subst this
    rfl
  · intro n hn
    set m := Function.update n b 0 with hm
    have hmb : m b = 0 := Function.update_self ..
    have hn' : m + Pi.single b (n b) = n := by
      funext e
      by_cases he : e = b
      · subst he; simp [hmb]
      · simp [hm, he]
    refine ⟨⟨(n b, m), ?_⟩, hn'⟩
    change (J b : ℝ≥0∞) ^ n b / (n b).factorial
      * (currentWeight (Function.update J b 0) m * f (m + Pi.single b (n b))) ≠ 0
    rw [hn', ← mul_assoc, ← hw _ _ hmb, hn']
    exact hn
  · rintro ⟨⟨k, m⟩, h⟩
    have hm := h0 m (left_ne_zero_of_mul (right_ne_zero_of_mul h))
    dsimp only
    rw [hw k m hm, mul_assoc]

omit [DecidableEq E] in
private theorem sources_single [DecidableEq E] (b : E) (k : ℕ) :
    sources ends (Pi.single b k) = if Odd k then edgeSet ends b else ∅ := by
  ext w
  rw [mem_sources, sum_eq_single b (fun f _ hf => by simp [hf]) (by simp), Pi.single_eq_same]
  by_cases hw : w ∈ edgeSet ends b <;> by_cases hk : Odd k <;> simp [hw, hk]

/-- **An edge of odd current costs a factor `tanh`**: if `b` carries no current of the second kind
and the summand does not depend on it, the currents that are odd on `b` weigh at most `tanh (J b)`
times all currents with the sources moved to the ends of `b`. -/
private theorem pairSum_odd_le (J J' : E → ℝ≥0) (A : Finset V) (b : E) (hb : J' b = 0)
    (H : (E → ℕ) → ℝ≥0∞) (hH : ∀ N k, H (N + Pi.single b k) = H N) :
    pairSum ends J J' A ∅ (fun N => if Odd (N b) then H N else 0)
      ≤ ENNReal.ofReal (tanh (J b)) * pairSum ends J J' (A ∆ edgeSet ends b) ∅ H := by
  set J₀ := Function.update J b 0 with hJ₀
  set X : Finset V → ℝ≥0∞ := fun B => ∑' m : E → ℕ, currentWeight J₀ m
    * (if sources ends m = B then
        ∑' n : E → ℕ, if sources ends n = ∅ then currentWeight J' n * H (m + n) else 0 else 0)
    with hX
  -- Both sides as sums over the value `k` of the first current on `b`.
  have key : ∀ (B : Finset V) (G : (E → ℕ) → ℝ≥0∞) (p : ℕ → Prop) [DecidablePred p],
      (∀ (m n : E → ℕ) (k : ℕ), m b = 0 → n b = 0 →
        G (m + Pi.single b k + n) = if p k then H (m + n) else 0) →
      pairSum ends J J' B ∅ G = ∑' k : ℕ, (J b : ℝ≥0∞) ^ k / k.factorial
        * if p k then X (B ∆ (if Odd k then edgeSet ends b else ∅)) else 0 := by
    intro B G p _ hG
    have h1 : pairSum ends J J' B ∅ G = ∑' n₁ : E → ℕ, currentWeight J n₁
        * (if sources ends n₁ = B then
          ∑' n : E → ℕ, if sources ends n = ∅ then currentWeight J' n * G (n₁ + n) else 0
          else 0) := by
      rw [pairSum, tsum_prod']
      refine tsum_congr fun n₁ => ?_
      split_ifs with h
      · rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun n => ?_
        by_cases hn : sources ends n = ∅ <;> simp [h, hn, mul_assoc]
      · simp [h]
    rw [h1, tsum_split_edge J b]
    refine tsum_congr fun k => congrArg _ ?_
    have hterm : ∀ m : E → ℕ, currentWeight J₀ m
        * (if sources ends (m + Pi.single b k) = B then
          ∑' n : E → ℕ, if sources ends n = ∅ then
            currentWeight J' n * G (m + Pi.single b k + n) else 0 else 0)
        = if p k then currentWeight J₀ m
          * (if sources ends m = B ∆ (if Odd k then edgeSet ends b else ∅) then
            ∑' n : E → ℕ, if sources ends n = ∅ then currentWeight J' n * H (m + n) else 0
            else 0) else 0 := by
      intro m
      rcases eq_or_ne (currentWeight J₀ m) 0 with h0 | h0
      · simp [h0]
      have hm : m b = 0 := by
        by_contra hm
        exact h0 (prod_eq_zero (mem_univ b) (by simp [hJ₀, hm]))
      have hs : sources ends (m + Pi.single b k) = B
          ↔ sources ends m = B ∆ (if Odd k then edgeSet ends b else ∅) := by
        rw [sources_add, sources_single]
        constructor
        · rintro rfl
          rw [symmDiff_symmDiff_cancel_right]
        · intro h
          rw [h, symmDiff_symmDiff_cancel_right]
      have hsum : (∑' n : E → ℕ, if sources ends n = ∅ then
            currentWeight J' n * G (m + Pi.single b k + n) else 0)
          = if p k then ∑' n : E → ℕ, if sources ends n = ∅ then
              currentWeight J' n * H (m + n) else 0 else 0 := by
        have hn : ∀ n : E → ℕ, (if sources ends n = ∅ then
              currentWeight J' n * G (m + Pi.single b k + n) else 0)
            = if p k then (if sources ends n = ∅ then currentWeight J' n * H (m + n) else 0)
              else 0 := fun n => by
          rcases eq_or_ne (currentWeight J' n) 0 with h | h
          · simp [h]
          have hnb : n b = 0 := by
            by_contra hnb
            exact h (prod_eq_zero (mem_univ b) (by simp [hb, hnb]))
          rw [hG m n k hm hnb]
          split_ifs <;> simp
        rw [tsum_congr hn]
        split_ifs <;> simp
      rw [ite_congr (propext hs) (fun _ => hsum) fun _ => rfl]
      split_ifs <;> simp
    rw [tsum_congr hterm]
    by_cases hp : p k
    · rw [ite_eq_left hp]
      exact tsum_congr fun m => ite_eq_left hp
    · simp [hp]
  have hHmn : ∀ (m n : E → ℕ) (k : ℕ), H (m + Pi.single b k + n) = H (m + n) := fun m n k => by
    rw [add_right_comm, hH]
  have hL := key A (fun N => if Odd (N b) then H N else 0) (fun k => Odd k) fun m n k hm hn => by
    rw [hHmn]
    exact ite_congr (by simp [hm, hn]) (fun _ => rfl) fun _ => rfl
  have hR := key (A ∆ edgeSet ends b) H (fun _ => True) fun m n k _ _ => by
    rw [hHmn, ite_eq_left trivial]
  set c : ℕ → ℝ≥0∞ := fun k => (J b : ℝ≥0∞) ^ k / k.factorial with hc
  have hL' : pairSum ends J J' A ∅ (fun N => if Odd (N b) then H N else 0)
      = (∑' k, if Odd k then c k else 0) * X (A ∆ edgeSet ends b) := by
    rw [hL, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    by_cases hk : Odd k <;> simp [hk, hc]
  have hR' : (∑' k, if Odd k then 0 else c k) * X (A ∆ edgeSet ends b)
      ≤ pairSum ends J J' (A ∆ edgeSet ends b) ∅ H := by
    rw [hR, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun k => ?_
    by_cases hk : Odd k
    · simp [hk]
    · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_left trivial, ← bot_eq_empty, symmDiff_bot]
  rw [hL', tsum_odd_eq, mul_assoc]
  exact mul_le_mul_right hR' _

omit [Fintype V] in
omit [DecidableEq E] in
/-- A path that leaves `S` does so through an edge that leaves `S`. -/
private theorem exists_crossing_of_connected {S : Finset V} {m : E → ℕ} {a z : V} (ha : a ∈ S)
    (hz : z ∉ S) (h : Connected ends univ m a z) :
    ∃ e, Crosses ends S e ∧ m e ≠ 0
      ∧ Connected ends (innerEdges ends S) m a (innerEnd ends S e) := by
  have key : ∀ v, Connected ends univ m a v →
      (v ∈ S ∧ Connected ends (innerEdges ends S) m a v)
      ∨ ∃ e, Crosses ends S e ∧ m e ≠ 0
        ∧ Connected ends (innerEdges ends S) m a (innerEnd ends S e) := by
    intro v hv
    induction hv with
    | refl => exact .inl ⟨ha, .refl⟩
    | @tail u w _ huw ih =>
      rcases ih with ⟨huS, hu⟩ | h
      swap
      · exact .inr h
      obtain ⟨e, -, h0, hends⟩ := huw
      by_cases hw : w ∈ S
      · refine .inl ⟨hw, hu.tail ⟨e, ?_, h0, hends⟩⟩
        rcases hends with h | h <;> simp [innerEdges, h, huS, hw]
      · have hcross : Crosses ends S e := by
          rcases hends with h | h <;> simp [Crosses, h, huS, hw]
        have hin : innerEnd ends S e = u := by
          rcases hends with h | h <;> simp [innerEnd, h, huS, hw]
        exact .inr ⟨e, hcross, h0, hin ▸ hu⟩
  exact (key z h).resolve_left fun h => hz h.1

/-- **The inequality of Simon and Lieb**: for a set of vertices `S` that contains `a` but not `z`,
`⟨a z⟩ ≤ ∑ tanh (J e) ⟨a x⟩_S ⟨y z⟩`, the sum running over the edges `e` from `x ∈ S` to
`y ∉ S`. Here `⟨·⟩_S` is the state with the couplings of the edges inside `S` only. -/
theorem simon_lieb {S : Finset V} {a z : V} (ha : a ∈ S) (hz : z ∉ S) :
    currentCorr ends J ({a} ∆ {z})
      ≤ ∑ e ∈ univ.filter (Crosses ends S), tanh (J e)
          * currentCorr ends (innerCoupling ends S J) ({a} ∆ {innerEnd ends S e})
          * currentCorr ends J ({outerEnd ends S e} ∆ {z}) := by
  classical
  set F := innerEdges ends S with hF
  set J' := innerCoupling ends S J with hJ'
  have htanh : ∀ e, 0 ≤ tanh (J e) := fun e => by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr (J e).2) (cosh_pos _).le
  set H : E → (E → ℕ) → ℝ≥0∞ := fun e N =>
    if Connected ends F N a (innerEnd ends S e) then 1 else 0 with hH
  -- Some edge of odd current leaves `S`, and its inner end is connected to `a` inside `S`.
  have h1 : pairSum ends J J' ({a} ∆ {z}) ∅ (fun _ => 1)
      ≤ ∑ e ∈ univ.filter (Crosses ends S),
          pairSum ends J J' ({a} ∆ {z}) ∅ (fun N => if Odd (N e) then H e N else 0) := by
    rw [← pairSum_finsetSum]
    refine pairSum_mono ends _ _ _ _ fun N hN => ?_
    rw [← bot_eq_empty, symmDiff_bot] at hN
    set m : E → ℕ := fun e => N e % 2 with hm
    have hsm : sources ends m = {a} ∆ {z} := by
      rw [← hN]
      have h : N = m + ((fun e => N e / 2) + fun e => N e / 2) := by
        funext e; simp only [hm, Pi.add_apply]; lia
      conv_rhs => rw [h]
      rw [sources_add, sources_add, symmDiff_self, symmDiff_bot]
    have hconn : Connected ends univ m a z :=
      (sourced_iff_connected univ m a z).mp ⟨m, le_rfl, fun _ _ => mem_univ _, hsm⟩
    obtain ⟨e, he, h0, hc⟩ := exists_crossing_of_connected ha hz hconn
    have hodd : Odd (N e) := Nat.odd_iff.mpr (by simp only [hm] at h0; lia)
    have hc' : Connected ends F N a (innerEnd ends S e) :=
      hc.mono subset_rfl fun f _ hf => by simp only [hm] at hf; lia
    refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_filter.mpr ⟨mem_univ _, he⟩))
    simp [hodd, hH, hc']
  -- Move the sources to the ends of the edge, and switch.
  have h2 : ∀ e ∈ univ.filter (Crosses ends S),
      pairSum ends J J' ({a} ∆ {z}) ∅ (fun N => if Odd (N e) then H e N else 0)
        ≤ ENNReal.ofReal (tanh (J e) * currentCorr ends J' ({a} ∆ {innerEnd ends S e})
            * currentCorr ends J ({outerEnd ends S e} ∆ {z}))
          * (currentSum ends J ∅ * currentSum ends J' ∅) := by
    intro e he
    have he := (mem_filter.mp he).2
    have heF : e ∉ F := fun h => by
      rw [hF, innerEdges, mem_filter] at h
      exact he (iff_of_true h.2.1 h.2.2)
    have hind : ∀ (N : E → ℕ) (k : ℕ), H e (N + Pi.single e k) = H e N := fun N k => by
      have hiff : Connected ends F (N + Pi.single e k) a (innerEnd ends S e)
          ↔ Connected ends F N a (innerEnd ends S e) := by
        have h : ∀ f ∈ F, (N + Pi.single e k : E → ℕ) f = N f := fun f hf => by
          have : f ≠ e := fun h => heF (h ▸ hf)
          simp [this]
        exact ⟨fun c => c.mono subset_rfl fun f hf h0 => by rwa [h f hf] at h0,
          fun c => c.mono subset_rfl fun f hf h0 => by rwa [h f hf]⟩
      exact ite_congr (propext hiff) (fun _ => rfl) fun _ => rfl
    refine (pairSum_odd_le J J' _ e (by simp [hJ', innerCoupling, restrictCoupling, ← hF, heF])
      _ hind).trans_eq ?_
    have h3 := switching ends F J ({outerEnd ends S e} ∆ {z}) ({a} ∆ {innerEnd ends S e})
      (fun _ => 1)
    change pairSum ends J J' ({outerEnd ends S e} ∆ {z}) ({a} ∆ {innerEnd ends S e})
        (fun _ => 1) = _ at h3
    have hsets : ({a} ∆ {z} : Finset V) ∆ edgeSet ends e
        = ({outerEnd ends S e} ∆ {z}) ∆ ({a} ∆ {innerEnd ends S e}) := by
      rw [edgeSet_eq_inner_outer S]
      ac_rfl
    have h4 : pairSum ends J J' ({a} ∆ {z} ∆ edgeSet ends e) ∅ (H e)
        = pairSum ends J J' ({outerEnd ends S e} ∆ {z}) ({a} ∆ {innerEnd ends S e})
          (fun _ => 1) := by
      rw [h3, hsets]
      exact pairSum_congr ends _ _ _ _ fun N _ => (ite_congr
        (propext (sourced_iff_connected F N a (innerEnd ends S e))) (fun _ => rfl)
        fun _ => rfl).symm
    rw [h4, pairSum_one_eq, ← mul_assoc, ← ENNReal.ofReal_mul (htanh e)]
    congr 2
    ring
  have h := h1.trans (sum_le_sum h2)
  rw [pairSum_one_eq, currentCorr_empty, mul_one, ← sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg fun e _ => mul_nonneg (mul_nonneg (htanh e)
      (currentCorr_nonneg ends _ _)) (currentCorr_nonneg ends _ _),
    ENNReal.mul_le_mul_iff_left (sum_mul_ne_zero J J') (sum_mul_ne_top J J'),
    ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun e _ => mul_nonneg (mul_nonneg (htanh e)
      (currentCorr_nonneg ends _ _)) (currentCorr_nonneg ends _ _))] at h
  exact h

end PhysicsMath.Mathematics
