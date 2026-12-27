module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.RandomCurrents

/-!
# Inequalities from the switching lemma

Correlation inequalities for a finite graph with nonnegative couplings, derived from the random
current representation. A boundary condition or a magnetic field is included by adding a vertex,
the *ghost* `g`, whose spin multiplies the fixed spins. No physical assumption is used.

Below `⟨x y⟩` stands for `⟨σ_{{x} ∆ {y}}⟩`, the correlation of the two spins.

## Main results
- `simon_lieb`: `⟨a z⟩ ≤ ∑ tanh (J e) ⟨a x⟩_S ⟨y z⟩` over the edges `e = {x, y}` that leave a set
  `S` with `a ∈ S`, `z ∉ S`
- `griffiths_hurst_sherman`: the third truncated correlation of three spins and the ghost is not
  positive
- `sum_clusterProb_le_deriv`: the differential inequality of Duminil-Copin and Tassion
- `hasDerivAt_currentCorr`: the derivative of a correlation with respect to the coupling

## References
- B. Simon, Commun. Math. Phys. **77**, 111 (1980); E. H. Lieb, Commun. Math. Phys. **77**, 127
  (1980)
- R. B. Griffiths, C. A. Hurst, S. Sherman, J. Math. Phys. **11**, 790 (1970)
- H. Duminil-Copin, V. Tassion, Commun. Math. Phys. **343**, 725 (2016), arXiv:1502.03050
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

/-- The switching lemma for two currents with the same couplings and two vertices. -/
theorem switching_pair (J : E → ℝ≥0) (A : Finset V) (a b : V) (G : (E → ℕ) → ℝ≥0∞)
    [DecidablePred fun N => Connected ends univ N a b] :
    pairSum ends J J A ({a} ∆ {b}) G
      = pairSum ends J J (A ∆ ({a} ∆ {b})) ∅
          (fun N => if Connected ends univ N a b then G N else 0) := by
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
private theorem sum_mul_ne_zero (J J' : E → ℝ≥0) :
    currentSum ends J ∅ * currentSum ends J' ∅ ≠ 0 :=
  mul_ne_zero (currentSum_empty_ne_zero ends J) (currentSum_empty_ne_zero ends J')

omit [DecidableEq E] in
private theorem sum_mul_ne_top (J J' : E → ℝ≥0) :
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
    (hz : z ∉ S) (h : Connected ends univ m a z) [Fintype V] :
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

/-! ### Sums over the clusters -/

private theorem indicator_le {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (if P then 1 else 0 : ℝ≥0∞) ≤ if Q then 1 else 0 := by
  split_ifs with h1 h2
  exacts [le_rfl, absurd (h h1) h2, zero_le, le_rfl]

omit [Fintype V] in
private theorem even_card_symmDiff_inter (A B C : Finset V) :
    Even ((A ∆ B) ∩ C).card ↔ (Even (A ∩ C).card ↔ Even (B ∩ C).card) := by
  have h : (A ∆ B) ∩ C = (A ∩ C) ∆ (B ∩ C) := by
    ext v; simp only [mem_inter, mem_symmDiff]; tauto
  have h1 : ((A ∩ C) ∆ (B ∩ C)).card + ((A ∩ C) ∩ (B ∩ C)).card
      = ((A ∩ C) ∪ (B ∩ C)).card := by
    rw [← card_union_of_disjoint (disjoint_symmDiff_inf _ _)]
    exact congrArg _ (symmDiff_sup_inf _ _)
  have h2 := card_union_add_card_inter (A ∩ C) (B ∩ C)
  rw [h, ← Nat.even_add]
  simp only [Nat.even_iff]
  lia

omit [Fintype V] in
private theorem even_card_singleton_inter (a : V) (C : Finset V) :
    Even ({a} ∩ C).card ↔ a ∉ C := by
  by_cases h : a ∈ C <;> simp [h]

omit [Fintype V] in
private theorem symmDiff_through (a g z : V) :
    (({a} : Finset V) ∆ {z}) ∆ ({z} ∆ {g}) = {a} ∆ {g} := by
  rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left]

omit [DecidableEq E] in
open Classical in
private theorem pairSum_mem_cluster (J J' : E → ℝ≥0) (A B : Finset V) (z : V)
    (T : Finset (Finset V)) :
    pairSum ends J J' A B (fun N => if cluster ends N z ∈ T then 1 else 0)
      = ∑ C ∈ T, pairSum ends J J' A B (fun N => if cluster ends N z = C then 1 else 0) := by
  rw [← pairSum_finsetSum]
  exact pairSum_congr ends _ _ _ _ fun N _ => (sum_ite_eq T _ fun _ => (1 : ℝ≥0∞)).symm

/-- A correlation with the couplings of the edges inside `C` is at most the full correlation. -/
private theorem currentCorr_inner_le (C A : Finset V) :
    currentCorr ends (innerCoupling ends C J) A ≤ currentCorr ends J A :=
  currentCorr_mono ends (fun e => by
    unfold innerCoupling restrictCoupling; split
    exacts [le_rfl, zero_le]) A

open Classical in
/-- Two vertices `x`, `x'` of the cluster `C` of `z`, two vertices `y`, `y'` outside: the sum over
two currents with the sources `{x} ∆ {x'} ∆ {y} ∆ {y'}` and none, restricted to this cluster, is
`⟨y y'⟩` outside `C` times the sum with the sources `{x} ∆ {x'}`. -/
private theorem pairSum_cluster_split {C : Finset V} {z x x' y y' : V} (hz : z ∈ C) (hx : x ∈ C)
    (hx' : x' ∈ C) (hy : y ∉ C) (hy' : y' ∉ C) :
    pairSum ends J J (({x} ∆ {x'}) ∆ ({y} ∆ {y'})) ∅
        (fun N => if cluster ends N z = C then 1 else 0)
      = ENNReal.ofReal (currentCorr ends (innerCoupling ends Cᶜ J) ({y} ∆ {y'}))
        * pairSum ends J J ({x} ∆ {x'}) ∅ (fun N => if cluster ends N z = C then 1 else 0) := by
  have h1 : (({x} ∆ {x'} : Finset V) ∆ ({y} ∆ {y'})) ∩ C = {x} ∆ {x'} := by
    ext v; simp only [mem_inter, mem_symmDiff, mem_singleton]; grind
  have h2 : (({x} ∆ {x'} : Finset V) ∆ ({y} ∆ {y'})) \ C = {y} ∆ {y'} := by
    ext v; simp only [mem_sdiff, mem_symmDiff, mem_singleton]; grind
  have h3 : ({x} ∆ {x'} : Finset V) ∩ C = {x} ∆ {x'} := by
    ext v; simp only [mem_inter, mem_symmDiff, mem_singleton]; grind
  have h4 : ({x} ∆ {x'} : Finset V) \ C = ∅ := by
    ext v; simp only [mem_sdiff, mem_symmDiff, mem_singleton, notMem_empty]; grind
  rw [pairSum_cluster J _ _ hz, pairSum_cluster J _ _ hz, h1, h2, h3, h4, empty_inter,
    empty_sdiff, currentSum_eq_currentCorr ends (innerCoupling ends Cᶜ J) ({y} ∆ {y'})]
  ring

/-! ### The inequality of Griffiths, Hurst and Sherman -/

omit [DecidableEq E] in
private theorem mem_cluster_iff_of_sources {N : E → ℕ} {x y z g : V}
    (hN : sources ends N = ({x} ∆ {y}) ∆ ({z} ∆ {g})) (hg : g ∉ cluster ends N z) :
    x ∈ cluster ends N z ↔ y ∉ cluster ends N z := by
  classical
  have hz : z ∈ cluster ends N z := mem_cluster.mpr .refl
  have h : Even (sources ends N ∩ cluster ends N z).card := by
    convert even_card_sources_cluster (ends := ends) N z using 3
    ext v
    simp [mem_cluster]
  rw [hN] at h
  set C := cluster ends N z
  simp only [even_card_symmDiff_inter, even_card_singleton_inter, hz, hg, not_true_eq_false,
    not_false_eq_true, iff_true] at h
  tauto

open Classical in
/-- One of the two ways to pair the sources in the proof of the inequality of Griffiths, Hurst and
Sherman. -/
private theorem pairSum_ghs_le (x y z g : V) :
    pairSum ends J J (({x} ∆ {y}) ∆ ({z} ∆ {g})) ∅
        (fun N => if x ∈ cluster ends N z ∧ g ∉ cluster ends N z then 1 else 0)
      ≤ ENNReal.ofReal (currentCorr ends J ({y} ∆ {g}))
        * pairSum ends J J ({x} ∆ {z}) ∅ (fun N => if g ∉ cluster ends N z then 1 else 0) := by
  set T : Finset (Finset V) := univ.filter fun C => z ∈ C ∧ x ∈ C ∧ y ∉ C ∧ g ∉ C with hT
  have hsets : (({x} ∆ {y}) ∆ ({z} ∆ {g}) : Finset V) = ({x} ∆ {z}) ∆ ({y} ∆ {g}) :=
    symmDiff_symmDiff_symmDiff_comm _ _ _ _
  have h1 : pairSum ends J J (({x} ∆ {y}) ∆ ({z} ∆ {g})) ∅
        (fun N => if x ∈ cluster ends N z ∧ g ∉ cluster ends N z then 1 else 0)
      ≤ pairSum ends J J (({x} ∆ {y}) ∆ ({z} ∆ {g})) ∅
        (fun N => if cluster ends N z ∈ T then 1 else 0) := by
    refine pairSum_mono ends _ _ _ _ fun N hN => ?_
    rw [← bot_eq_empty, symmDiff_bot] at hN
    exact indicator_le fun h => mem_filter.mpr ⟨mem_univ _, mem_cluster.mpr .refl, h.1,
      (mem_cluster_iff_of_sources hN h.2).mp h.1, h.2⟩
  refine h1.trans ?_
  have h2 : pairSum ends J J ({x} ∆ {z}) ∅ (fun N => if cluster ends N z ∈ T then 1 else 0)
      ≤ pairSum ends J J ({x} ∆ {z}) ∅ (fun N => if g ∉ cluster ends N z then 1 else 0) := by
    exact pairSum_mono ends _ _ _ _ fun N _ => indicator_le fun h => (mem_filter.mp h).2.2.2.2
  refine le_trans ?_ (mul_le_mul_right h2 _)
  rw [pairSum_mem_cluster, pairSum_mem_cluster, mul_sum]
  refine sum_le_sum fun C hC => ?_
  obtain ⟨-, hz, hx, hy, hg⟩ := mem_filter.mp hC
  rw [hsets, pairSum_cluster_split hz hx hz hy hg]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (currentCorr_inner_le _ _)) _

/-- **The inequality of Griffiths, Hurst and Sherman**: with a ghost vertex `g`,
`⟨x y z g⟩ - ⟨x y⟩ ⟨z g⟩ ≤ ⟨y g⟩ (⟨x z⟩ - ⟨x g⟩ ⟨z g⟩) + ⟨x g⟩ (⟨y z⟩ - ⟨y g⟩ ⟨z g⟩)`.
The difference of the two sides is the third derivative of the free energy with respect to the
fields at `x`, `y` and `z`, so that the magnetization is a concave function of the fields. -/
theorem griffiths_hurst_sherman (J : E → ℝ≥0) (x y z g : V) :
    currentCorr ends J (({x} ∆ {y}) ∆ ({z} ∆ {g}))
        - currentCorr ends J ({x} ∆ {y}) * currentCorr ends J ({z} ∆ {g})
      ≤ currentCorr ends J ({y} ∆ {g})
          * (currentCorr ends J ({x} ∆ {z})
            - currentCorr ends J ({x} ∆ {g}) * currentCorr ends J ({z} ∆ {g}))
        + currentCorr ends J ({x} ∆ {g})
          * (currentCorr ends J ({y} ∆ {z})
            - currentCorr ends J ({y} ∆ {g}) * currentCorr ends J ({z} ∆ {g})) := by
  classical
  set c : V → V → ℝ := fun a b => currentCorr ends J ({a} ∆ {b}) with hc
  set W := currentSum ends J ∅ * currentSum ends J ∅ with hW
  have hc0 : ∀ a b, 0 ≤ c a b := fun a b => currentCorr_nonneg ends _ _
  -- The sum over two sourceless-type currents in which `z` is not connected to `g`.
  set D : Finset V → ℝ≥0∞ := fun A =>
    pairSum ends J J A ∅ (fun N => if g ∉ cluster ends N z then 1 else 0) with hD
  set I : Finset V → ℝ≥0∞ := fun A =>
    pairSum ends J J A ∅ (fun N => if Connected ends univ N z g then 1 else 0) with hI
  have hsplit : ∀ A, pairSum ends J J A ∅ (fun _ => 1) = I A + D A := by
    intro A
    rw [hI, hD, ← pairSum_add]
    refine pairSum_congr ends _ _ _ _ fun N _ => ?_
    by_cases h : Connected ends univ N z g
    · rw [ite_eq_left h, ite_eq_right (not_not.mpr (mem_cluster.mpr h)), add_zero]
    · rw [ite_eq_right h, ite_eq_left (mt mem_cluster.mp h), zero_add]
  have hswitch : ∀ A, pairSum ends J J A ({z} ∆ {g}) (fun _ => 1) = I (A ∆ ({z} ∆ {g})) :=
    fun A => switching_pair J A z g _
  have hcorr : ∀ A, pairSum ends J J A ∅ (fun _ => 1)
      = ENNReal.ofReal (currentCorr ends J A) * W := fun A => by
    rw [pairSum_one_eq, currentCorr_empty, mul_one]
  have hprod : ∀ A, I (A ∆ ({z} ∆ {g}))
      = ENNReal.ofReal (currentCorr ends J A * c z g) * W := fun A => by
    rw [← hswitch, pairSum_one_eq]
  have hWne : W ≠ 0 := sum_mul_ne_zero J J
  have hWtop : W ≠ ⊤ := sum_mul_ne_top J J
  have htrunc : ∀ A B : Finset V, B = A ∆ ({z} ∆ {g}) →
      D A = ENNReal.ofReal (currentCorr ends J A - currentCorr ends J B * c z g) * W := by
    intro A B hB
    have hA : I A = ENNReal.ofReal (currentCorr ends J B * c z g) * W := by
      rw [← hprod, hB, symmDiff_symmDiff_cancel_right]
    have h := hsplit A
    rw [hcorr, hA] at h
    rw [ENNReal.ofReal_sub _ (mul_nonneg (currentCorr_nonneg ends _ _) (hc0 _ _)),
      ENNReal.sub_mul fun _ _ => hWtop]
    exact ENNReal.eq_sub_of_add_eq (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWtop)
      (by rw [add_comm]; exact h.symm)
  have hxz : ({x} ∆ {g} : Finset V) = ({x} ∆ {z}) ∆ ({z} ∆ {g}) :=
    (symmDiff_through _ _ _).symm
  have hyz : ({y} ∆ {g} : Finset V) = ({y} ∆ {z}) ∆ ({z} ∆ {g}) :=
    (symmDiff_through _ _ _).symm
  have hfour : ({x} ∆ {y} : Finset V) = (({x} ∆ {y}) ∆ ({z} ∆ {g})) ∆ ({z} ∆ {g}) :=
    (symmDiff_symmDiff_cancel_right _ _).symm
  -- The sources can be paired in two ways.
  have key : D (({x} ∆ {y}) ∆ ({z} ∆ {g}))
      ≤ ENNReal.ofReal (c y g) * D ({x} ∆ {z}) + ENNReal.ofReal (c x g) * D ({y} ∆ {z}) := by
    have h1 := pairSum_ghs_le (ends := ends) (J := J) x y z g
    have h2 := pairSum_ghs_le (ends := ends) (J := J) y x z g
    rw [symmDiff_comm ({y} : Finset V) {x}] at h2
    refine le_trans ?_ (add_le_add h1 h2)
    rw [← pairSum_add]
    refine pairSum_mono ends _ _ _ _ fun N hN => ?_
    rw [← bot_eq_empty, symmDiff_bot] at hN
    by_cases hg : g ∈ cluster ends N z
    · simp [hg]
    have h := mem_cluster_iff_of_sources hN hg
    by_cases hx : x ∈ cluster ends N z
    · simp [hg, hx, h.mp hx]
    · have hy : y ∈ cluster ends N z := by tauto
      simp [hg, hx, hy]
  rw [htrunc _ _ hfour, htrunc _ _ hxz, htrunc _ _ hyz] at key
  clear_value W
  rw [← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (hc0 _ _), ← ENNReal.ofReal_mul (hc0 _ _), ← add_mul] at key
  -- The truncated correlations are nonnegative by the second Griffiths inequality.
  have htr : ∀ a b : V, c a g * c b g ≤ c a b := by
    intro a b
    have h := characterExpect_mul_le (K := fun e => (J e : ℝ))
      (χ := fun e => setChar (edgeSet ends e)) (fun e => (J e).2) (setChar ({a} ∆ {g}))
      (setChar ({b} ∆ {g}))
    have hmul : ∀ σ : V → ℤˣ, signValue (setChar ({a} ∆ {g}) σ) * signValue (setChar ({b} ∆ {g}) σ)
        = signValue (setChar ({a} ∆ {b}) σ) := fun σ => by
      rw [← map_mul, ← MonoidHom.mul_apply, setChar_mul]
      congr 3
      rw [symmDiff_comm ({b} : Finset V), symmDiff_through]
    simp only [hmul] at h
    exact h
  have hnonneg : ∀ a b : V, 0 ≤ c b g * (c a z - c a g * c z g) := fun a b =>
    mul_nonneg (hc0 _ _) (sub_nonneg.mpr (htr a z))
  rw [← ENNReal.ofReal_add (hnonneg x y) (hnonneg y x), ENNReal.mul_le_mul_iff_left hWne hWtop,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (hnonneg x y) (hnonneg y x))] at key
  exact key

/-! ### The differential inequality -/

/-- The probability that the cluster of `g` in the sum of two sourceless currents is `C`. -/
noncomputable def clusterProb (ends : E → V × V) (J : E → ℝ≥0) (g : V) (C : Finset V) : ℝ := by
  classical
  exact (pairSum ends J J ∅ ∅ (fun N => if cluster ends N g = C then 1 else 0)
    / (currentSum ends J ∅ * currentSum ends J ∅)).toReal

omit [DecidableEq E] in
theorem clusterProb_nonneg (g : V) (C : Finset V) : 0 ≤ clusterProb ends J g C :=
  ENNReal.toReal_nonneg

omit [DecidableEq E] in
open Classical in
private theorem pairSum_ne_top_of_le_one (A B : Finset V) (G : (E → ℕ) → ℝ≥0∞)
    (hG : ∀ N, G N ≤ 1) : pairSum ends J J A B G ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (pairSum_mono ends J J A B fun N _ => hG N)
  rw [pairSum_one]
  exact ENNReal.mul_ne_top (currentSum_ne_top ends J A) (currentSum_ne_top ends J B)

omit [DecidableEq E] in
open Classical in
private theorem ofReal_clusterProb (g : V) (C : Finset V) :
    pairSum ends J J ∅ ∅ (fun N => if cluster ends N g = C then 1 else 0)
      = ENNReal.ofReal (clusterProb ends J g C) * (currentSum ends J ∅ * currentSum ends J ∅) := by
  have h : pairSum ends J J ∅ ∅ (fun N => if cluster ends N g = C then 1 else 0) ≠ ⊤ :=
    pairSum_ne_top_of_le_one _ _ _ fun N => by split <;> simp
  unfold clusterProb
  rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top h (sum_mul_ne_zero J J)),
    ENNReal.div_mul_cancel (sum_mul_ne_zero J J) (sum_mul_ne_top J J)]

open Classical in
/-- Sources `{o} ∆ {x}` outside the cluster of `g` weigh `⟨o x⟩` outside the cluster times the
weight of the cluster. -/
private theorem pairSum_outside_cluster {C : Finset V} {g o x : V} (hg : g ∈ C) (ho : o ∉ C)
    (hx : x ∉ C) :
    pairSum ends J J ({o} ∆ {x}) ∅ (fun N => if cluster ends N g = C then 1 else 0)
      = ENNReal.ofReal (currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {x})
          * clusterProb ends J g C) * (currentSum ends J ∅ * currentSum ends J ∅) := by
  have h := pairSum_cluster_split (ends := ends) (J := J) (z := g) (x := g) (x' := g) (y := o)
    (y' := x) hg hg hg ho hx
  rw [symmDiff_self, bot_symmDiff] at h
  rw [h, bot_eq_empty, ofReal_clusterProb, ENNReal.ofReal_mul (currentCorr_nonneg ends _ _),
    mul_assoc]

/-- The sets that contain `g` but not `o`. -/
def separating (g o : V) : Finset (Finset V) := univ.filter fun C => g ∈ C ∧ o ∉ C

omit [Fintype E] [DecidableEq E] in
theorem mem_separating {g o : V} {C : Finset V} : C ∈ separating g o ↔ g ∈ C ∧ o ∉ C := by
  simp [separating]

/-- The clusters of `g` that avoid `o` have total probability `1 - ⟨o g⟩²`. -/
theorem sum_clusterProb (g o : V) :
    ∑ C ∈ separating g o, clusterProb ends J g C = 1 - currentCorr ends J ({o} ∆ {g}) ^ 2 := by
  classical
  set c := currentCorr ends J ({o} ∆ {g}) with hc
  set W := currentSum ends J ∅ * currentSum ends J ∅ with hW
  have hc1 : c ^ 2 ≤ 1 := pow_le_one₀ (currentCorr_nonneg ends _ _) (currentCorr_le_one ends _ _)
  have hsplit : W = pairSum ends J J ∅ ∅ (fun N => if Connected ends univ N o g then 1 else 0)
      + pairSum ends J J ∅ ∅ (fun N => if cluster ends N g ∈ separating g o then 1 else 0) := by
    rw [hW, ← pairSum_one ends, ← pairSum_add]
    refine pairSum_congr ends _ _ _ _ fun N _ => ?_
    have hiff : cluster ends N g ∈ separating g o ↔ ¬Connected ends univ N o g := by
      rw [mem_separating]
      exact ⟨fun h c => h.2 (mem_cluster.mpr c.symm),
        fun h => ⟨mem_cluster.mpr .refl, fun c => h (mem_cluster.mp c).symm⟩⟩
    by_cases h : Connected ends univ N o g
    · rw [ite_eq_left h, ite_eq_right fun h' => hiff.mp h' h, add_zero]
    · rw [ite_eq_right h, ite_eq_left (hiff.mpr h), zero_add]
  have hconn : pairSum ends J J ∅ ∅ (fun N => if Connected ends univ N o g then 1 else 0)
      = ENNReal.ofReal (c ^ 2) * W := by
    have h := switching_pair (ends := ends) J ({o} ∆ {g}) o g (fun _ => 1)
    rw [symmDiff_self, bot_eq_empty] at h
    rw [← h, pairSum_one_eq, sq]
  have hsum : pairSum ends J J ∅ ∅
        (fun N => if cluster ends N g ∈ separating g o then 1 else 0)
      = ENNReal.ofReal (∑ C ∈ separating g o, clusterProb ends J g C) * W := by
    rw [pairSum_mem_cluster, ENNReal.ofReal_sum_of_nonneg fun C _ => clusterProb_nonneg _ _,
      sum_mul]
    exact sum_congr rfl fun C _ => ofReal_clusterProb _ _
  rw [hconn, hsum, ← add_mul, ← ENNReal.ofReal_add (sq_nonneg c)
    (sum_nonneg fun C _ => clusterProb_nonneg _ _)] at hsplit
  have h : (1 : ℝ≥0∞) * W = ENNReal.ofReal (c ^ 2
      + ∑ C ∈ separating g o, clusterProb ends J g C) * W := by rw [one_mul]; exact hsplit
  rw [ENNReal.mul_left_inj (sum_mul_ne_zero J J) (sum_mul_ne_top J J), eq_comm,
    ENNReal.ofReal_eq_one] at h
  linarith

/-- The clusters of `g` that avoid `o` and `x`, weighted by `⟨o x⟩` outside, add up to at most the
truncated correlation of `o` and `x`. -/
theorem sum_clusterProb_mul_corr_le (g o x : V) :
    ∑ C ∈ separating g o with x ∉ C,
        currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {x}) * clusterProb ends J g C
      ≤ currentCorr ends J ({o} ∆ {x})
        - currentCorr ends J ({o} ∆ {g}) * currentCorr ends J ({x} ∆ {g}) := by
  classical
  set W := currentSum ends J ∅ * currentSum ends J ∅ with hW
  set T := (separating g o).filter (fun C => x ∉ C) with hT
  have hsets : ({o} ∆ {g} : Finset V) ∆ ({x} ∆ {g}) = {o} ∆ {x} := by
    rw [symmDiff_comm ({x} : Finset V), symmDiff_through]
  have hsplit : pairSum ends J J ({o} ∆ {x}) ∅ (fun _ => 1)
      = pairSum ends J J ({o} ∆ {x}) ∅ (fun N => if Connected ends univ N x g then 1 else 0)
        + pairSum ends J J ({o} ∆ {x}) ∅
          (fun N => if Connected ends univ N x g then 0 else 1) := by
    rw [← pairSum_add]
    exact pairSum_congr ends _ _ _ _ fun N _ => by split <;> simp
  have hconn : pairSum ends J J ({o} ∆ {x}) ∅ (fun N => if Connected ends univ N x g then 1 else 0)
      = ENNReal.ofReal (currentCorr ends J ({o} ∆ {g}) * currentCorr ends J ({x} ∆ {g})) * W := by
    have h := switching_pair (ends := ends) J ({o} ∆ {g}) x g (fun _ => 1)
    rw [hsets] at h
    rw [← h, pairSum_one_eq]
  have hle : ∑ C ∈ T, pairSum ends J J ({o} ∆ {x}) ∅
        (fun N => if cluster ends N g = C then 1 else 0)
      ≤ pairSum ends J J ({o} ∆ {x}) ∅ (fun N => if Connected ends univ N x g then 0 else 1) := by
    rw [← pairSum_mem_cluster]
    refine pairSum_mono ends _ _ _ _ fun N _ => ?_
    split_ifs with h h'
    exacts [absurd (mem_cluster.mpr h'.symm) (mem_filter.mp h).2, le_rfl, zero_le, zero_le]
  have hsum : ∑ C ∈ T, pairSum ends J J ({o} ∆ {x}) ∅
        (fun N => if cluster ends N g = C then 1 else 0)
      = ENNReal.ofReal (∑ C ∈ T, currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {x})
          * clusterProb ends J g C) * W := by
    rw [ENNReal.ofReal_sum_of_nonneg fun C _ => mul_nonneg (currentCorr_nonneg ends _ _)
      (clusterProb_nonneg _ _), sum_mul]
    refine sum_congr rfl fun C hC => ?_
    obtain ⟨hC, hx⟩ := mem_filter.mp hC
    rw [mem_separating] at hC
    exact pairSum_outside_cluster hC.1 hC.2 hx
  have h := add_le_add_right (hsum ▸ hle) (pairSum ends J J ({o} ∆ {x}) ∅
    (fun N => if Connected ends univ N x g then 1 else 0))
  rw [← hsplit, pairSum_one_eq, currentCorr_empty, mul_one, hconn, ← add_mul,
    ← ENNReal.ofReal_add (mul_nonneg (currentCorr_nonneg ends _ _) (currentCorr_nonneg ends _ _))
      (sum_nonneg fun C _ => mul_nonneg (currentCorr_nonneg ends _ _) (clusterProb_nonneg _ _)),
    ENNReal.mul_le_mul_iff_left (sum_mul_ne_zero J J) (sum_mul_ne_top J J),
    ENNReal.ofReal_le_ofReal_iff (currentCorr_nonneg ends _ _)] at h
  linarith

open Classical in
/-- One orientation of the edge `e = {x, y}` in the differential inequality. -/
private theorem pairSum_oriented_le {g o x y : V} {c : ℝ}
    (hc : currentCorr ends J ({y} ∆ {g}) ≤ c) :
    ∑ C ∈ separating g o with o ∉ C ∧ x ∉ C ∧ y ∈ C, pairSum ends J J ({o} ∆ {x}) ∅
        (fun N => if cluster ends N g = C then 1 else 0)
      ≤ ENNReal.ofReal c * pairSum ends J J (({o} ∆ {g}) ∆ ({x} ∆ {y})) ∅
          (fun N => if x ∈ cluster ends N o ∧ y ∉ cluster ends N o then 1 else 0) := by
  have hsets : (({o} ∆ {g}) ∆ ({x} ∆ {y}) : Finset V) = ({o} ∆ {x}) ∆ ({y} ∆ {g}) := by
    rw [symmDiff_comm ({y} : Finset V) {g}]
    exact symmDiff_symmDiff_symmDiff_comm _ _ _ _
  set G : (E → ℕ) → ℝ≥0∞ := fun N =>
    if y ∈ cluster ends N g ∧ g ∉ cluster ends N o then 1 else 0 with hG
  -- The sum over the clusters of `g` is at most the sum over the event.
  have h1 : ∑ C ∈ separating g o with o ∉ C ∧ x ∉ C ∧ y ∈ C, pairSum ends J J ({o} ∆ {x}) ∅
        (fun N => if cluster ends N g = C then 1 else 0)
      ≤ pairSum ends J J ({o} ∆ {x}) ∅ G := by
    rw [← pairSum_mem_cluster]
    refine pairSum_mono ends _ _ _ _ fun N _ => ?_
    split_ifs with h
    swap
    · exact zero_le
    obtain ⟨hsep, -, -, hy⟩ := mem_filter.mp h
    rw [mem_separating] at hsep
    have hgo : g ∉ cluster ends N o := fun hg =>
      hsep.2 (mem_cluster.mpr (mem_cluster.mp hg).symm)
    simp only [hG, hy, hgo, not_false_eq_true, and_self, ↓reduceIte, le_refl]
  -- Switch the sources `{y} ∆ {g}` to the second current.
  have h2 : pairSum ends J J ({o} ∆ {x}) ∅ G
      = pairSum ends J J (({o} ∆ {g}) ∆ ({x} ∆ {y})) ({y} ∆ {g})
          (fun N => if g ∉ cluster ends N o then 1 else 0) := by
    rw [switching_pair J _ y g, hsets, symmDiff_symmDiff_cancel_right]
    refine pairSum_congr ends _ _ _ _ fun N _ => ?_
    have hiff : Connected ends univ N y g ↔ y ∈ cluster ends N g :=
      ⟨fun h => mem_cluster.mpr h.symm, fun h => (mem_cluster.mp h).symm⟩
    by_cases hy : y ∈ cluster ends N g <;> simp [hG, hiff, hy]
  set T : Finset (Finset V) := univ.filter fun C => o ∈ C ∧ x ∈ C ∧ y ∉ C ∧ g ∉ C with hT
  have h3 : pairSum ends J J (({o} ∆ {g}) ∆ ({x} ∆ {y})) ({y} ∆ {g})
        (fun N => if g ∉ cluster ends N o then 1 else 0)
      ≤ ∑ C ∈ T, pairSum ends J J (({o} ∆ {g}) ∆ ({x} ∆ {y})) ({y} ∆ {g})
        (fun N => if cluster ends N o = C then 1 else 0) := by
    rw [← pairSum_mem_cluster, pairSum_sourced, pairSum_sourced J J _ _
      (fun N => if cluster ends N o ∈ T then 1 else 0)]
    refine pairSum_mono ends _ _ _ _ fun N hN => ?_
    by_cases hs : Sourced ends univ N ({y} ∆ {g})
    swap
    · rw [ite_eq_right hs, ite_eq_right hs]
    · rw [ite_eq_left hs, ite_eq_left hs]
      refine indicator_le fun hg => mem_filter.mpr ⟨mem_univ _, ?_⟩
      have ho : o ∈ cluster ends N o := mem_cluster.mpr .refl
      have hconn : Connected ends univ N y g := (sourced_iff_connected univ N y g).mp hs
      have hy : y ∉ cluster ends N o := fun h =>
        hg (mem_cluster.mpr ((mem_cluster.mp h).trans hconn))
      have hN' : sources ends N = {o} ∆ {x} := by
        rw [hN, hsets, symmDiff_symmDiff_cancel_right]
      have heven : Even (sources ends N ∩ cluster ends N o).card := by
        convert even_card_sources_cluster (ends := ends) N o using 3
        ext v
        simp [mem_cluster]
      have hx : x ∈ cluster ends N o := by
        by_contra hx
        have hodd : (({o} ∆ {x}) : Finset V) ∩ cluster ends N o = {o} := by
          ext v; simp only [mem_inter, mem_symmDiff, mem_singleton]; grind
        rw [hN', hodd, card_singleton] at heven
        exact Nat.not_even_one heven
      exact ⟨ho, hx, hy, hg⟩
  -- Inside a cluster, removing the sources of the second current costs `⟨y g⟩`.
  have h4 : ∀ C ∈ T, pairSum ends J J (({o} ∆ {g}) ∆ ({x} ∆ {y})) ({y} ∆ {g})
        (fun N => if cluster ends N o = C then 1 else 0)
      ≤ ENNReal.ofReal c * pairSum ends J J (({o} ∆ {g}) ∆ ({x} ∆ {y})) ∅
        (fun N => if cluster ends N o = C then 1 else 0) := by
    intro C hC
    obtain ⟨-, ho, hx, hy, hg⟩ := mem_filter.mp hC
    have e1 : (({o} ∆ {x}) ∆ ({y} ∆ {g}) : Finset V) ∩ C = {o} ∆ {x} := by
      ext v; simp only [mem_inter, mem_symmDiff, mem_singleton]; grind
    have e2 : (({o} ∆ {x}) ∆ ({y} ∆ {g}) : Finset V) \ C = {y} ∆ {g} := by
      ext v; simp only [mem_sdiff, mem_symmDiff, mem_singleton]; grind
    have e3 : ({y} ∆ {g} : Finset V) ∩ C = ∅ := by
      ext v; simp only [mem_inter, mem_symmDiff, mem_singleton, notMem_empty]; grind
    have e4 : ({y} ∆ {g} : Finset V) \ C = {y} ∆ {g} := by
      ext v; simp only [mem_sdiff, mem_symmDiff, mem_singleton]; grind
    rw [hsets, pairSum_cluster J _ _ ho, pairSum_cluster J _ _ ho, e1, e2, e3, e4, empty_inter,
      empty_sdiff,
      currentSum_eq_currentCorr ends (innerCoupling ends Cᶜ J) ({y} ∆ {g})]
    have hle : ENNReal.ofReal (currentCorr ends (innerCoupling ends Cᶜ J) ({y} ∆ {g}))
        ≤ ENNReal.ofReal c :=
      ENNReal.ofReal_le_ofReal ((currentCorr_inner_le _ _).trans hc)
    set a := pairSum ends (innerCoupling ends C J) (innerCoupling ends C J) ({o} ∆ {x}) ∅
      (fun N => if ∀ v ∈ C, Connected ends univ N o v then 1 else 0)
    set r := ENNReal.ofReal (currentCorr ends (innerCoupling ends Cᶜ J) ({y} ∆ {g}))
    set Z := currentSum ends (innerCoupling ends Cᶜ J) ∅
    calc a * (r * Z * (r * Z)) = r * (a * (r * Z * Z)) := by ring
      _ ≤ ENNReal.ofReal c * (a * (r * Z * Z)) := mul_le_mul_left hle _
  have h5 : ∑ C ∈ T, pairSum ends J J (({o} ∆ {g}) ∆ ({x} ∆ {y})) ∅
        (fun N => if cluster ends N o = C then 1 else 0)
      ≤ pairSum ends J J (({o} ∆ {g}) ∆ ({x} ∆ {y})) ∅
        (fun N => if x ∈ cluster ends N o ∧ y ∉ cluster ends N o then 1 else 0) := by
    rw [← pairSum_mem_cluster]
    exact pairSum_mono ends _ _ _ _ fun N _ => indicator_le fun h =>
      ⟨(mem_filter.mp h).2.2.1, (mem_filter.mp h).2.2.2.1⟩
  refine h1.trans (h2.trans_le (h3.trans ((sum_le_sum h4).trans ?_)))
  rw [← mul_sum]
  exact mul_le_mul_right h5 _

/-- The truncated correlation of the two spins of the ghost `g` and `o` with the edge `e`: the sum
over two currents in which the ends of `e` are not connected. -/
private theorem pairSum_not_connected (g o : V) (e : E)
    [DecidablePred fun N => Connected ends univ N (ends e).1 (ends e).2] :
    pairSum ends J J (({o} ∆ {g}) ∆ edgeSet ends e) ∅
        (fun N => if Connected ends univ N (ends e).1 (ends e).2 then 0 else 1)
      = ENNReal.ofReal (currentCorr ends J (({o} ∆ {g}) ∆ edgeSet ends e)
          - currentCorr ends J ({o} ∆ {g}) * currentCorr ends J (edgeSet ends e))
        * (currentSum ends J ∅ * currentSum ends J ∅) := by
  set W := currentSum ends J ∅ * currentSum ends J ∅ with hW
  have hWtop : W ≠ ⊤ := sum_mul_ne_top J J
  set A := ({o} ∆ {g} : Finset V) ∆ edgeSet ends e with hA
  set a := currentCorr ends J ({o} ∆ {g}) * currentCorr ends J (edgeSet ends e) with ha
  have ha0 : 0 ≤ a := mul_nonneg (currentCorr_nonneg ends _ _) (currentCorr_nonneg ends _ _)
  have hsplit : pairSum ends J J A ∅ (fun _ => 1)
      = pairSum ends J J A ∅
          (fun N => if Connected ends univ N (ends e).1 (ends e).2 then 1 else 0)
        + pairSum ends J J A ∅
          (fun N => if Connected ends univ N (ends e).1 (ends e).2 then 0 else 1) := by
    rw [← pairSum_add]
    exact pairSum_congr ends _ _ _ _ fun N _ => by split <;> simp
  have hconn : pairSum ends J J A ∅
        (fun N => if Connected ends univ N (ends e).1 (ends e).2 then 1 else 0)
      = ENNReal.ofReal a * W := by
    have h := switching_pair (ends := ends) J ({o} ∆ {g}) (ends e).1 (ends e).2 (fun _ => 1)
    rw [show ({(ends e).1} ∆ {(ends e).2} : Finset V) = edgeSet ends e from rfl] at h
    rw [← hA] at h
    rw [← h, pairSum_one_eq]
  rw [pairSum_one_eq, currentCorr_empty, mul_one, hconn, ← hW] at hsplit
  rw [ENNReal.ofReal_sub _ ha0, ENNReal.sub_mul fun _ _ => hWtop]
  exact ENNReal.eq_sub_of_add_eq (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWtop)
    (by rw [add_comm]; exact hsplit.symm)

open Classical in
/-- The differential inequality for one edge. -/
private theorem sum_edge_le (g o : V) (e : E) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ v, v = (ends e).1 ∨ v = (ends e).2 → currentCorr ends J ({v} ∆ {g}) ≤ c) :
    ∑ C ∈ separating g o with Crosses ends C e,
        currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {innerEnd ends Cᶜ e})
          * clusterProb ends J g C
      ≤ c * (currentCorr ends J (({o} ∆ {g}) ∆ edgeSet ends e)
        - currentCorr ends J ({o} ∆ {g}) * currentCorr ends J (edgeSet ends e)) := by
  set W := currentSum ends J ∅ * currentSum ends J ∅ with hW
  set p := (ends e).1 with hp
  set q := (ends e).2 with hq
  have hnc := pairSum_not_connected (ends := ends) (J := J) g o e
  rw [← hp, ← hq, ← hW] at hnc
  have hW0 : W ≠ 0 := sum_mul_ne_zero J J
  have hWtop : W ≠ ⊤ := sum_mul_ne_top J J
  clear_value W
  -- One orientation of the edge.
  have hor : ∀ x y : V, edgeSet ends e = {x} ∆ {y} → currentCorr ends J ({y} ∆ {g}) ≤ c →
      ENNReal.ofReal (∑ C ∈ separating g o with o ∉ C ∧ x ∉ C ∧ y ∈ C,
          currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {x}) * clusterProb ends J g C) * W
        ≤ ENNReal.ofReal c * pairSum ends J J (({o} ∆ {g}) ∆ edgeSet ends e) ∅
          (fun N => if x ∈ cluster ends N o ∧ y ∉ cluster ends N o then 1 else 0) := by
    intro x y hxy hy
    rw [hxy, hW]
    refine le_of_eq_of_le ?_ (pairSum_oriented_le hy)
    rw [ENNReal.ofReal_sum_of_nonneg fun C _ => mul_nonneg (currentCorr_nonneg ends _ _)
      (clusterProb_nonneg _ _), sum_mul]
    refine sum_congr rfl fun C hC => ?_
    obtain ⟨hC, ho, hx, -⟩ := mem_filter.mp hC
    exact (pairSum_outside_cluster (mem_separating.mp hC).1 ho hx).symm
  have h1 := hor p q rfl (hc q (.inr rfl))
  have h2 := hor q p (symmDiff_comm _ _) (hc p (.inl rfl))
  -- The two orientations are disjoint events, contained in "`p` and `q` are not connected".
  have h3 : pairSum ends J J (({o} ∆ {g}) ∆ edgeSet ends e) ∅
        (fun N => if p ∈ cluster ends N o ∧ q ∉ cluster ends N o then 1 else 0)
      + pairSum ends J J (({o} ∆ {g}) ∆ edgeSet ends e) ∅
        (fun N => if q ∈ cluster ends N o ∧ p ∉ cluster ends N o then 1 else 0)
      ≤ pairSum ends J J (({o} ∆ {g}) ∆ edgeSet ends e) ∅
        (fun N => if Connected ends univ N p q then 0 else 1) := by
    rw [← pairSum_add]
    refine pairSum_mono ends _ _ _ _ fun N _ => ?_
    by_cases h : Connected ends univ N p q
    · have hiff : p ∈ cluster ends N o ↔ q ∈ cluster ends N o := by
        simp only [mem_cluster]
        exact ⟨fun hp => hp.trans h, fun hq => hq.trans h.symm⟩
      simp [h, hiff]
    · rw [ite_eq_right h]
      split_ifs with a b
      · exact absurd a.1 b.2
      all_goals simp
  have h4 := (add_le_add h1 h2).trans_eq (mul_add _ _ _).symm
  have h5 := h4.trans (mul_le_mul_right h3 _)
  rw [hnc, ← add_mul, ← mul_assoc, ← ENNReal.ofReal_mul hc0,
    ENNReal.mul_le_mul_iff_left hW0 hWtop] at h5
  have hnn : ∀ x y : V, 0 ≤ ∑ C ∈ separating g o with o ∉ C ∧ x ∉ C ∧ y ∈ C,
      currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {x}) * clusterProb ends J g C :=
    fun x y => sum_nonneg fun C _ => mul_nonneg (currentCorr_nonneg ends _ _)
      (clusterProb_nonneg _ _)
  have htr : 0 ≤ currentCorr ends J (({o} ∆ {g}) ∆ edgeSet ends e)
      - currentCorr ends J ({o} ∆ {g}) * currentCorr ends J (edgeSet ends e) := by
    refine sub_nonneg.mpr ?_
    have h := characterExpect_mul_le (K := fun e => (J e : ℝ))
      (χ := fun e => setChar (edgeSet ends e)) (fun e => (J e).2) (setChar ({o} ∆ {g}))
      (setChar (edgeSet ends e))
    have hmul : ∀ σ : V → ℤˣ, signValue (setChar ({o} ∆ {g}) σ)
        * signValue (setChar (edgeSet ends e) σ)
        = signValue (setChar (({o} ∆ {g}) ∆ edgeSet ends e) σ) := fun σ => by
      rw [← map_mul, ← MonoidHom.mul_apply, setChar_mul]
    simp only [hmul] at h
    exact h
  rw [← ENNReal.ofReal_add (hnn p q) (hnn q p),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc0 htr)] at h5
  refine le_trans ?_ h5
  -- The crossing edge has exactly one of the two orientations.
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun C hC => ?_
  have ho := (mem_separating.mp hC).2
  have hnn' : ∀ x : V, 0 ≤ currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {x})
      * clusterProb ends J g C :=
    fun x => mul_nonneg (currentCorr_nonneg ends _ _) (clusterProb_nonneg _ _)
  simp only [Crosses, innerEnd, ← hp, ← hq]
  by_cases h1 : p ∈ C <;> by_cases h2 : q ∈ C <;> simp [h1, h2, ho]

/-- **The differential inequality** of Duminil-Copin and Tassion, before the infimum over sets is
taken. The edges in `F` are those whose coupling is varied, and `c` bounds the mean spin `⟨v g⟩` at
their ends. The left side is the mean, over the cluster `C` of the ghost in two sourceless
currents, of the sum of `⟨o x⟩` outside `C` over the edges of `F` from `x ∉ C` into `C`. -/
theorem sum_clusterProb_le_deriv (g o : V) (F : Finset E) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ e ∈ F, ∀ v, v = (ends e).1 ∨ v = (ends e).2 → currentCorr ends J ({v} ∆ {g}) ≤ c) :
    ∑ C ∈ separating g o, (∑ e ∈ F with Crosses ends C e,
        currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {innerEnd ends Cᶜ e}))
          * clusterProb ends J g C
      ≤ c * ∑ e ∈ F, (currentCorr ends J (({o} ∆ {g}) ∆ edgeSet ends e)
        - currentCorr ends J ({o} ∆ {g}) * currentCorr ends J (edgeSet ends e)) := by
  rw [mul_sum]
  have h : ∑ e ∈ F, ∑ C ∈ separating g o with Crosses ends C e,
        currentCorr ends (innerCoupling ends Cᶜ J) ({o} ∆ {innerEnd ends Cᶜ e})
          * clusterProb ends J g C
      ≤ ∑ e ∈ F, c * (currentCorr ends J (({o} ∆ {g}) ∆ edgeSet ends e)
        - currentCorr ends J ({o} ∆ {g}) * currentCorr ends J (edgeSet ends e)) :=
    Finset.sum_le_sum fun e he => sum_edge_le g o e hc0 (hc e he)
  refine le_trans (le_of_eq ?_) h
  simp only [sum_filter, sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]

/-! ### The derivative -/

/-- The couplings equal to `t` on the edges in `F`, and `J` elsewhere. -/
noncomputable def couplingAt (F : Finset E) (J : E → ℝ≥0) (t : ℝ) : E → ℝ≥0 :=
  fun e => if e ∈ F then t.toNNReal else J e

/-- **The derivative of a correlation** with respect to the common coupling `t > 0` of the edges in
`F` is the sum of the truncated correlations with these edges. -/
theorem hasDerivAt_currentCorr (F : Finset E) (J : E → ℝ≥0) (A : Finset V) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => currentCorr ends (couplingAt F J s) A)
      (∑ e ∈ F, (currentCorr ends (couplingAt F J t) (A ∆ edgeSet ends e)
        - currentCorr ends (couplingAt F J t) A
          * currentCorr ends (couplingAt F J t) (edgeSet ends e))) t := by
  set χ : E → (V → ℤˣ) →* ℤˣ := fun e => setChar (edgeSet ends e) with hχ
  set w : ℝ → (V → ℤˣ) → ℝ := fun s σ =>
    Real.exp (∑ e, (if e ∈ F then s else (J e : ℝ)) * signValue (χ e σ)) with hw
  have hcorr : ∀ s, 0 < s → ∀ B : Finset V, currentCorr ends (couplingAt F J s) B
      = (∑ σ, signValue (setChar B σ) * w s σ) / ∑ σ, w s σ := by
    intro s hs B
    have h : ∀ e, (couplingAt F J s e : ℝ) = if e ∈ F then s else (J e : ℝ) := fun e => by
      unfold couplingAt; split
      exacts [Real.coe_toNNReal s hs.le, rfl]
    simp only [currentCorr, characterExpect, characterWeight, h, hw, hχ]
  have hderiv : ∀ σ, HasDerivAt (fun s => w s σ) (w t σ * ∑ e ∈ F, signValue (χ e σ)) t := by
    intro σ
    refine HasDerivAt.exp ?_
    have h : HasDerivAt (fun s => ∑ e, (if e ∈ F then s else (J e : ℝ)) * signValue (χ e σ))
        (∑ e, if e ∈ F then signValue (χ e σ) else 0) t := by
      refine HasDerivAt.fun_sum fun e _ => ?_
      by_cases he : e ∈ F
      · simp only [ite_eq_left he]
        simpa using (hasDerivAt_id t).mul_const (signValue (χ e σ))
      · simp only [ite_eq_right he]
        exact hasDerivAt_const _ _
    rwa [sum_ite_mem, univ_inter] at h
  have hZ : 0 < ∑ σ, w t σ := sum_pos (fun σ _ => Real.exp_pos _) univ_nonempty
  have hN := HasDerivAt.fun_sum (u := univ) fun σ (_ : σ ∈ univ) =>
    (hderiv σ).const_mul (signValue (setChar A σ))
  have hD := HasDerivAt.fun_sum (u := univ) fun σ (_ : σ ∈ univ) => hderiv σ
  have h := hN.div hD hZ.ne'
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_gt_nhds ht] with s hs
    exact hcorr s hs A
  have hsum1 : ∑ σ, signValue (setChar A σ) * (w t σ * ∑ e ∈ F, signValue (χ e σ))
      = ∑ e ∈ F, ∑ σ, signValue (setChar (A ∆ edgeSet ends e) σ) * w t σ := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => sum_congr rfl fun σ _ => ?_
    rw [← setChar_mul, MonoidHom.mul_apply, map_mul, hχ]
    ring
  have hsum2 : ∑ σ, w t σ * ∑ e ∈ F, signValue (χ e σ)
      = ∑ e ∈ F, ∑ σ, signValue (setChar (edgeSet ends e) σ) * w t σ := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => sum_congr rfl fun σ _ => mul_comm _ _
  simp only [hcorr t ht, hsum1, hsum2]
  set Z := ∑ σ, w t σ
  set M := ∑ σ, signValue (setChar A σ) * w t σ
  rw [sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_div]
  field_simp [hZ.ne']

end PhysicsMath.Mathematics
