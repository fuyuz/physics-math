module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Subadditive
public import PhysicsMath.Mathematics.LatticeWalk

/-!
# Self-avoiding chains

A polymer on the lattice `ℤ^d` that cannot occupy a site twice is a self-avoiding walk. The number
`c_n` of walks of `n` steps from the origin satisfies `c_{m+n} ≤ c_m c_n`, so `c_n^{1/n}`
converges to the connective constant `μ`, with `μ^n ≤ c_n` and `d ≤ μ ≤ 2d - 1`; in one
dimension `μ = 1`. The entropy per link of a long chain is `ln μ`. The estimate of Flory for the
size of the chain balances the elasticity of the coil against the repulsion of the links: its
only minimum is at `R ∝ N^{3/(d+2)}`, that is, `N`, `N^{3/4}`, `N^{3/5}` for `d = 1, 2, 3`.

## Physical assumptions
- A chain with excluded volume is modelled by a self-avoiding walk, all walks with the same
  weight (**an input**).
- **The free energy of Flory**, `F(R)/T = 3R²/(2Nb²) + vN²/(2R^d)`, is an input and an
  **approximation** (it combines the entropy of an ideal chain with a mean field repulsion). That
  the size of the walks grows like `N^{3/(d+2)}` is not proved here, and is known not to be exact
  in general.

## Main definitions
- `IsSelfAvoiding`, `sawCount`, `connectiveConstant`
- `floryFreeEnergy`, `floryRadius`

## Main results
- `submultiplicative_sawCount`, `tendsto_sawCount_rpow`, `pow_connectiveConstant_le`
- `connectiveConstant_mem_Icc`, `connectiveConstant_one`
- `tendsto_log_sawCount_div`: **the entropy per link**
- `floryFreeEnergy_floryRadius_lt`: **the estimate of Flory**

## References
- J. M. Hammersley, K. W. Morton, *Poor Man's Monte Carlo*, J. R. Stat. Soc. B **16**, 23 (1954)
- P. J. Flory, *The Configuration of Real Polymer Chains*, J. Chem. Phys. **17**, 303 (1949)
-/

@[expose] public section

open Finset Filter Real PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.SoftMatter.Polymers

variable {d n : ℕ}

/-- The position of the walk with the steps `w` after `k` of them. -/
def walkPosition (w : List (Fin d × Bool)) (k : ℕ) : Fin d → ℤ :=
  ((w.take k).map latticeStep).sum

/-- A walk that visits no site twice. -/
def IsSelfAvoiding (w : List (Fin d × Bool)) : Prop :=
  ∀ i ≤ w.length, ∀ j ≤ w.length, walkPosition w i = walkPosition w j → i = j

open Classical in
/-- The self-avoiding walks of `n` steps from the origin. -/
noncomputable def selfAvoidingWalks (d n : ℕ) : Finset (Fin n → Fin d × Bool) :=
  univ.filter fun f => IsSelfAvoiding (List.ofFn f)

/-- **The number `c_n` of self-avoiding walks** of `n` steps. -/
noncomputable def sawCount (d n : ℕ) : ℕ :=
  (selfAvoidingWalks d n).card

private theorem mem_selfAvoidingWalks {f : Fin n → Fin d × Bool} :
    f ∈ selfAvoidingWalks d n ↔ IsSelfAvoiding (List.ofFn f) := by
  simp [selfAvoidingWalks]

/-! ### Cutting walks -/

private theorem walkPosition_append_left {a b : List (Fin d × Bool)} {i : ℕ} (hi : i ≤ a.length) :
    walkPosition (a ++ b) i = walkPosition a i := by
  rw [walkPosition, walkPosition, List.take_append_of_le_length hi]

private theorem walkPosition_append_right (a b : List (Fin d × Bool)) (i : ℕ) :
    walkPosition (a ++ b) (a.length + i) = (a.map latticeStep).sum + walkPosition b i := by
  rw [walkPosition, walkPosition, List.take_length_add_append, List.map_append, List.sum_append]

private theorem IsSelfAvoiding.of_append_left {a b : List (Fin d × Bool)}
    (h : IsSelfAvoiding (a ++ b)) : IsSelfAvoiding a := fun i hi j hj he => by
  refine h i (by rw [List.length_append]; omega) j (by rw [List.length_append]; omega) ?_
  rwa [walkPosition_append_left hi, walkPosition_append_left hj]

private theorem IsSelfAvoiding.of_append_right {a b : List (Fin d × Bool)}
    (h : IsSelfAvoiding (a ++ b)) : IsSelfAvoiding b := fun i hi j hj he => by
  have := h (a.length + i) (by rw [List.length_append]; omega) (a.length + j)
    (by rw [List.length_append]; omega)
    (by rw [walkPosition_append_right, walkPosition_append_right, he])
  omega

/-- **The number of walks is submultiplicative**, `c_{m+n} ≤ c_m c_n`: both pieces of a
self-avoiding walk are self-avoiding. -/
theorem sawCount_add_le (d m n : ℕ) : sawCount d (m + n) ≤ sawCount d m * sawCount d n := by
  rw [sawCount, sawCount, sawCount, ← card_product]
  refine card_le_card_of_injOn
    (fun f => (fun i => f (Fin.castAdd n i), fun i => f (Fin.natAdd m i))) (fun f hf => ?_)
    fun f _ g _ h => ?_
  · rw [mem_coe, mem_selfAvoidingWalks, List.ofFn_add] at hf
    rw [mem_coe, mem_product, mem_selfAvoidingWalks, mem_selfAvoidingWalks]
    exact ⟨hf.of_append_left, hf.of_append_right⟩
  · rw [Prod.mk.injEq] at h
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact congrFun h.1 j
    · exact congrFun h.2 j

theorem submultiplicative_sawCount (d : ℕ) : Submultiplicative fun n => (sawCount d n : ℝ) :=
  fun m n => by
  dsimp only
  exact_mod_cast sawCount_add_le d m n

/-! ### Bounds -/

/-- The walks that only go forwards are self-avoiding: `d^n ≤ c_n`. -/
theorem pow_le_sawCount (d n : ℕ) : d ^ n ≤ sawCount d n := by
  have h : d ^ n = (univ : Finset (Fin n → Fin d)).card := by simp
  rw [h, sawCount]
  refine card_le_card_of_injOn (fun g i => (g i, true)) (fun g _ => ?_)
    fun g _ g' _ h => funext fun i => congrArg Prod.fst (congrFun h i)
  rw [mem_coe, mem_selfAvoidingWalks]
  -- the sum of the coordinates counts the steps
  have hsum : ∀ k ≤ n,
      ∑ a, walkPosition (List.ofFn fun i => (g i, true)) k a = (k : ℤ) := by
    intro k hk
    set w := List.ofFn fun i => (g i, true) with hw
    have h1 : ∀ l : List (Fin d × Bool), (∀ e ∈ l, e.2 = true) →
        ∑ a, (l.map latticeStep).sum a = (l.length : ℤ) := by
      intro l
      induction l with
      | nil => simp
      | cons e l ih =>
        intro he
        have h2 : ∑ a, latticeStep e a = 1 := by
          rw [latticeStep, he e List.mem_cons_self, sum_pi_single']
          simp
        simp only [List.map_cons, List.sum_cons, Pi.add_apply, sum_add_distrib, h2,
          ih fun x hx => he x (List.mem_cons_of_mem _ hx), List.length_cons]
        push_cast
        ring
    rw [walkPosition, h1, List.length_take, hw, List.length_ofFn, min_eq_left hk]
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take he)
    rfl
  intro i hi j hj he
  rw [List.length_ofFn] at hi hj
  have := (hsum i hi).symm.trans ((congrArg (fun x => ∑ a, x a) he).trans (hsum j hj))
  exact_mod_cast this

private theorem latticeStep_add_reverse (e : Fin d × Bool) :
    latticeStep e + latticeStep (e.1, !e.2) = 0 := by
  obtain ⟨i, b⟩ := e
  cases b <;> simp [latticeStep, ← Pi.single_add]

/-- A self-avoiding walk never turns back at once. -/
private theorem IsSelfAvoiding.ne_reverse {a : List (Fin d × Bool)} {e e' : Fin d × Bool}
    (h : IsSelfAvoiding (a ++ [e, e'])) : e' ≠ (e.1, !e.2) := by
  rintro rfl
  have h1 := h a.length (by simp) (a.length + 2) (by simp) ?_
  · omega
  have h2 := walkPosition_append_right a [e, (e.1, !e.2)] 0
  rw [add_zero] at h2
  rw [h2, walkPosition_append_right]
  simp [walkPosition, latticeStep_add_reverse]

private theorem sawCount_one_le (d : ℕ) : sawCount d 1 ≤ 2 * d := by
  refine (card_le_univ _).trans_eq ?_
  simp [mul_comm]

private theorem sawCount_succ_le (d n : ℕ) :
    sawCount d (n + 2) ≤ (2 * d - 1) * sawCount d (n + 1) := by
  refine card_le_mul_card_image_of_maps_to (f := Fin.init) (fun w hw => ?_) _ fun a _ => ?_
  · rw [mem_selfAvoidingWalks] at hw ⊢
    rw [List.ofFn_succ', List.concat_eq_append] at hw
    exact hw.of_append_left
  · set e := a (Fin.last n) with he
    refine (card_le_card_of_injOn (fun w => w (Fin.last (n + 1))) (t := univ.erase (e.1, !e.2))
      (fun w hw => ?_) fun w hw w' hw' h => ?_).trans_eq ?_
    · rw [mem_coe, mem_filter, mem_selfAvoidingWalks] at hw
      rw [mem_coe, mem_erase]
      refine ⟨?_, mem_univ _⟩
      have h1 : List.ofFn w = List.ofFn (fun i : Fin n => w i.castSucc.castSucc)
          ++ [e, w (Fin.last (n + 1))] := by
        rw [he, ← hw.2, List.ofFn_succ', List.ofFn_succ', List.concat_eq_append,
          List.concat_eq_append, List.append_assoc]
        rfl
      rw [h1] at hw
      exact hw.1.ne_reverse
    · rw [mem_coe, mem_filter] at hw hw'
      rw [← Fin.snoc_init_self w, ← Fin.snoc_init_self w', hw.2, hw'.2]
      exact congrArg _ h
    · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, mul_comm]

/-- At most `2d (2d - 1)^n` walks of `n + 1` steps are self-avoiding. -/
theorem sawCount_succ_le_pow (d n : ℕ) : sawCount d (n + 1) ≤ 2 * d * (2 * d - 1) ^ n := by
  induction n with
  | zero => simpa using sawCount_one_le d
  | succ n ih =>
    refine (sawCount_succ_le d n).trans ((Nat.mul_le_mul_left _ ih).trans_eq ?_)
    ring

/-! ### The connective constant -/

/-- **The connective constant** `μ = lim c_n^{1/n}`. -/
noncomputable def connectiveConstant (d : ℕ) : ℝ :=
  (submultiplicative_sawCount d).lim

/-- **The limit exists**: `c_n^{1/n} → μ`. -/
theorem tendsto_sawCount_rpow (d : ℕ) :
    Tendsto (fun n : ℕ => (sawCount d n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 (connectiveConstant d)) :=
  (submultiplicative_sawCount d).tendsto_lim fun _ => Nat.cast_nonneg _

/-- `μ^n ≤ c_n`. -/
theorem pow_connectiveConstant_le (d : ℕ) (hn : n ≠ 0) :
    connectiveConstant d ^ n ≤ sawCount d n := by
  have h0 : 0 ≤ connectiveConstant d :=
    ge_of_tendsto' (tendsto_sawCount_rpow d) fun _ => rpow_nonneg (Nat.cast_nonneg _) _
  have h := (submultiplicative_sawCount d).lim_le_rpow (fun _ => Nat.cast_nonneg _) hn
  refine (pow_le_pow_left₀ h0 h n).trans_eq ?_
  exact rpow_inv_natCast_pow (Nat.cast_nonneg _) hn

/-- **The bounds `d ≤ μ ≤ 2d - 1`.** -/
theorem connectiveConstant_mem_Icc (hd : 1 ≤ d) :
    connectiveConstant d ∈ Set.Icc (d : ℝ) (2 * d - 1) := by
  have hb : (1 : ℝ) ≤ 2 * d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcast : (((2 * d - 1 : ℕ)) : ℝ) = 2 * d - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  constructor
  · refine ge_of_tendsto (tendsto_sawCount_rpow d) ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have h : (d : ℝ) ^ n ≤ sawCount d n := by exact_mod_cast pow_le_sawCount d n
    have h2 := rpow_le_rpow (pow_nonneg (Nat.cast_nonneg d) n) h
      (inv_nonneg.2 (Nat.cast_nonneg n))
    rwa [pow_rpow_inv_natCast (Nat.cast_nonneg d) hn] at h2
  · -- `μ^(n+1) ≤ 2d (2d-1)^n` for every `n`
    by_contra hlt
    rw [not_le] at hlt
    set b : ℝ := 2 * d - 1 with hbdef
    have hb0 : 0 < b := one_pos.trans_le hb
    have h : ∀ n : ℕ, (connectiveConstant d / b) ^ (n + 1) ≤ 2 * d / b := fun n => by
      have h1 := pow_connectiveConstant_le d (Nat.succ_ne_zero n)
      have h2 : (sawCount d (n + 1) : ℝ) ≤ 2 * d * b ^ n := by
        have : (sawCount d (n + 1) : ℝ) ≤ ((2 * d * (2 * d - 1) ^ n : ℕ) : ℝ) := by
          exact_mod_cast sawCount_succ_le_pow d n
        rwa [Nat.cast_mul, Nat.cast_pow, hcast, Nat.cast_mul, Nat.cast_ofNat] at this
      rw [div_pow, div_le_iff₀ (pow_pos hb0 _)]
      refine (h1.trans h2).trans_eq ?_
      rw [pow_succ]
      field_simp
    have h1 : 1 < connectiveConstant d / b := (one_lt_div hb0).2 hlt
    have h2 := (tendsto_pow_atTop_atTop_of_one_lt h1).comp (tendsto_add_atTop_nat 1)
    obtain ⟨n, hn⟩ := (h2.eventually_gt_atTop (2 * d / b)).exists
    exact hn.not_ge (h n)

/-- In one dimension `μ = 1`: the walk can only go on. -/
theorem connectiveConstant_one : connectiveConstant 1 = 1 := by
  have h := connectiveConstant_mem_Icc (d := 1) le_rfl
  rw [Nat.cast_one, mul_one] at h
  exact le_antisymm (h.2.trans_eq (by norm_num)) h.1

/-- **The entropy per link** of a long self-avoiding chain is `ln μ`. -/
theorem tendsto_log_sawCount_div (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => log (sawCount d n) / n) atTop (𝓝 (log (connectiveConstant d))) := by
  have hμ : 0 < connectiveConstant d :=
    (Nat.cast_pos.2 (by omega : 0 < d)).trans_le (connectiveConstant_mem_Icc hd).1
  refine ((tendsto_sawCount_rpow d).log hμ.ne').congr fun n => ?_
  have h : (0 : ℝ) < sawCount d n :=
    Nat.cast_pos.2 ((pow_pos (by omega : 0 < d) n).trans_le (pow_le_sawCount d n))
  rw [log_rpow h, inv_mul_eq_div]

/-! ### The estimate of Flory -/

variable {N b v R : ℝ}

/-- **The free energy of Flory** divided by `T`, `3R²/(2Nb²) + vN²/(2R^d)`. -/
noncomputable def floryFreeEnergy (d : ℕ) (N b v R : ℝ) : ℝ :=
  3 * R ^ 2 / (2 * N * b ^ 2) + v * N ^ 2 / (2 * R ^ d)

/-- The size `(d v b²/6)^{1/(d+2)} N^{3/(d+2)}` that the estimate of Flory gives. -/
noncomputable def floryRadius (d : ℕ) (N b v : ℝ) : ℝ :=
  (d * v * b ^ 2 / 6) ^ ((d : ℝ) + 2)⁻¹ * N ^ (3 / ((d : ℝ) + 2))

private theorem floryRadius_pow (hd : 1 ≤ d) (hN : 0 < N) (hb : b ≠ 0) (hv : 0 < v) :
    floryRadius d N b v ^ (d + 2) = d * v * b ^ 2 / 6 * N ^ 3 := by
  have h1 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have h2 : (0 : ℝ) ≤ d * v * b ^ 2 / 6 := by positivity
  have h3 : ((d + 2 : ℕ) : ℝ) = (d : ℝ) + 2 := by push_cast; ring
  rw [floryRadius, mul_pow, ← h3, rpow_inv_natCast_pow h2 (by omega), ← rpow_natCast (N ^ _),
    ← rpow_mul hN.le, div_mul_cancel₀ _ (by rw [h3]; positivity), rpow_ofNat]

/-- **The only minimum of the free energy of Flory** is at `floryRadius`, proportional to
`N^{3/(d+2)}`. -/
theorem floryFreeEnergy_floryRadius_lt (hd : 1 ≤ d) (hN : 0 < N) (hb : b ≠ 0) (hv : 0 < v)
    (hR : 0 < R) (hne : R ≠ floryRadius d N b v) :
    floryFreeEnergy d N b v (floryRadius d N b v) < floryFreeEnergy d N b v R := by
  set r := floryRadius d N b v with hr
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hr0 : 0 < r := by
    rw [hr, floryRadius]
    exact mul_pos (rpow_pos_of_pos (by positivity) _) (rpow_pos_of_pos hN _)
  have hrp : r ^ (d + 2) = d * v * b ^ 2 / 6 * N ^ 3 := floryRadius_pow hd hN hb hv
  set D : ℝ → ℝ := fun x => 3 * (x ^ (d + 2) - r ^ (d + 2)) / (N * b ^ 2 * x ^ (d + 1)) with hD
  have hderiv : ∀ x, 0 < x → HasDerivAt (floryFreeEnergy d N b v) (D x) x := fun x hx => by
    have h1 := ((hasDerivAt_pow 2 x).const_mul 3).div_const (2 * N * b ^ 2)
    have h2 := (hasDerivAt_const x (v * N ^ 2)).fun_div ((hasDerivAt_pow d x).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero d hx.ne'))
    refine (h1.fun_add h2).congr_deriv ?_
    have h3 : (d : ℝ) * x ^ (d - 1) = d * x ^ d / x := by
      rw [eq_div_iff hx.ne', mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
    have := hx.ne'
    have := hN.ne'
    have := (pow_pos hx d).ne'
    simp only [hD]
    rw [hrp, h3, pow_add, pow_add, pow_one]
    push_cast
    field_simp
    ring
  have hcont : ∀ s : Set ℝ, s ⊆ Set.Ioi 0 → ContinuousOn (floryFreeEnergy d N b v) s :=
    fun s hs x hx => (hderiv x (hs hx)).continuousAt.continuousWithinAt
  have hden : ∀ x : ℝ, 0 < x → 0 < N * b ^ 2 * x ^ (d + 1) := fun x hx => by positivity
  rcases hne.lt_or_gt with h | h
  · have hanti : StrictAntiOn (floryFreeEnergy d N b v) (Set.Icc R r) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (f' := D) (convex_Icc R r)
        (hcont _ fun x hx => hR.trans_le hx.1) (fun x hx => ?_) fun x hx => ?_
      all_goals rw [interior_Icc] at hx
      · exact (hderiv x (hR.trans hx.1)).hasDerivWithinAt
      · have hx0 := hR.trans hx.1
        refine div_neg_of_neg_of_pos ?_ (hden x hx0)
        have := pow_lt_pow_left₀ hx.2 hx0.le (show d + 2 ≠ 0 by omega)
        linarith
    exact hanti ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h
  · have hmono : StrictMonoOn (floryFreeEnergy d N b v) (Set.Icc r R) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (f' := D) (convex_Icc r R)
        (hcont _ fun x hx => hr0.trans_le hx.1) (fun x hx => ?_) fun x hx => ?_
      all_goals rw [interior_Icc] at hx
      · exact (hderiv x (hr0.trans hx.1)).hasDerivWithinAt
      · have hx0 := hr0.trans hx.1
        refine div_pos ?_ (hden x hx0)
        have := pow_lt_pow_left₀ hx.1 hr0.le (show d + 2 ≠ 0 by omega)
        linarith
    exact hmono ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h

end PhysicsMath.SoftMatter.Polymers
