module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Tactic.LinearCombination
public import PhysicsMath.Electromagnetism.Circuits.Network

/-!
# The cube of resistors and the infinite ladder

Twelve equal resistances `R` on the edges of a cube have the resistance `5R/6` between opposite
corners. A ladder of `n` sections, each a resistance `R` in series and one to the return line, has
a resistance that tends to `(1 + √5) R/2` for `n → ∞`.

## Physical assumptions
- The networks of `Network.lean`: Ohm's law and Kirchhoff's rules.

## Main definitions
- `cubeNetwork`, `ladderNetwork`, `ladderResistance`

## Main results
- `effectiveResistance_cube`
- `effectiveResistance_ladder`, `tendsto_ladderResistance`

## References
- G. Kirchhoff, *Ueber die Auflösung der Gleichungen, auf welche man bei der Untersuchung der
  linearen Vertheilung galvanischer Ströme geführt wird*, Ann. Phys. **148**, 497 (1847),
  doi 10.1002/andp.18471481202
-/

@[expose] public section

open Finset Filter
open scoped Topology goldenRatio

namespace PhysicsMath.Electromagnetism.Circuits

open ResistorNetwork

variable {R : ℝ}

/-! ### The cube -/

/-- The corner of the cube that differs from `v` in the coordinate `i`. -/
def flipBit (v : Fin 3 → Bool) (i : Fin 3) : Fin 3 → Bool :=
  Function.update v i (!v i)

/-- `u` and `v` are the ends of an edge of the cube. -/
def CubeAdj (u v : Fin 3 → Bool) : Prop :=
  ∃ i, v = flipBit u i

instance : DecidableRel CubeAdj := fun u v =>
  inferInstanceAs (Decidable (∃ i, v = flipBit u i))

/-- The twelve edges of the cube, each with the resistance `R`. -/
noncomputable def cubeNetwork (hR : 0 < R) : ResistorNetwork (Fin 3 → Bool) where
  c u v := if CubeAdj u v then R⁻¹ else 0
  symm u v := by
    have : CubeAdj u v ↔ CubeAdj v u := by
      revert u v
      decide
    simp only [this]
  nonneg u v := by
    split_ifs
    exacts [inv_nonneg.2 hR.le, le_rfl]
  connected u v := by
    have h : ∀ u v : Fin 3 → Bool, Relation.ReflTransGen CubeAdj u v := by
      have step : ∀ (u v : Fin 3 → Bool) (i : Fin 3),
          Relation.ReflTransGen CubeAdj u (Function.update u i (v i)) := by
        intro u v i
        by_cases h : v i = u i
        · rw [h, Function.update_eq_self]
        · refine .single ⟨i, ?_⟩
          rw [flipBit, Bool.eq_not.2 h]
      intro u v
      have e : Function.update (Function.update (Function.update u 0 (v 0)) 1 (v 1)) 2 (v 2)
          = v := by
        funext i
        fin_cases i <;> simp
      refine ((step u v 0).trans ((step _ v 1).trans (step _ v 2))).trans ?_
      rw [e]
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ (h u v)
    rw [ite_eq_left hab]
    exact inv_pos.2 hR

/-- The potential of a unit current from the corner `000` to the opposite one. -/
noncomputable def cubePotential (R : ℝ) (v : Fin 3 → Bool) : ℝ :=
  match (univ.filter fun i => v i).card with
  | 0 => 5 * R / 6
  | 1 => R / 2
  | 2 => R / 3
  | _ => 0

/-- **The cube of resistors**: between opposite corners the resistance is `5R/6`. -/
theorem effectiveResistance_cube (hR : 0 < R) :
    (cubeNetwork hR).effectiveResistance (fun _ => false) (fun _ => true) = 5 * R / 6 := by
  have hsum : ∀ (v : Fin 3 → Bool) (g : (Fin 3 → Bool) → ℝ),
      ∑ w, (if CubeAdj v w then R⁻¹ else 0) * g w = ∑ i, R⁻¹ * g (flipBit v i) := by
    intro v g
    have himg : univ.filter (CubeAdj v) = univ.image (flipBit v) := by
      ext w
      simp [CubeAdj, eq_comm]
    have hinj : ∀ v : Fin 3 → Bool, Function.Injective (flipBit v) := by
      decide
    simp only [ite_mul, zero_mul]
    rw [← sum_filter, himg, sum_image fun a _ b _ h => hinj v h]
  have h : (cubeNetwork hR).IsSolution (unitSource (fun _ => false) fun _ => true)
      (cubePotential R) := by
    intro v
    simp only [current, cubeNetwork]
    rw [hsum v fun w => cubePotential R v - cubePotential R w, Fin.sum_univ_three]
    have hv : ∃ a b c, v = ![a, b, c] := ⟨v 0, v 1, v 2, by
      funext i
      fin_cases i <;> rfl⟩
    obtain ⟨a, b, c, rfl⟩ := hv
    have hf : ∀ a b c : Bool, flipBit ![a, b, c] 0 = ![!a, b, c] ∧
        flipBit ![a, b, c] 1 = ![a, !b, c] ∧ flipBit ![a, b, c] 2 = ![a, b, !c] := by
      decide
    have hn : ∀ a b c : Bool, (univ.filter fun i => ![a, b, c] i).card
        = a.toNat + b.toNat + c.toNat := by
      decide
    have hs : ∀ a b c : Bool, unitSource (fun _ => false) (fun _ => true) ![a, b, c]
        = (if a.toNat + b.toNat + c.toNat = 0 then 1 else 0)
          - if a.toNat + b.toNat + c.toNat = 3 then 1 else 0 := by
      have h0 : ∀ a b c : Bool,
          (![a, b, c] = fun _ => false) ↔ a.toNat + b.toNat + c.toNat = 0 := by
        decide
      have h3 : ∀ a b c : Bool,
          (![a, b, c] = fun _ => true) ↔ a.toNat + b.toNat + c.toNat = 3 := by
        decide
      intro a b c
      simp only [unitSource, Pi.sub_apply, Pi.single_apply, h0, h3]
    rw [(hf a b c).1, (hf a b c).2.1, (hf a b c).2.2, hs]
    have := hR.ne'
    cases a <;> cases b <;> cases c <;>
      simp only [cubePotential, hn, Bool.not_false, Bool.not_true, Bool.toNat_false,
        Bool.toNat_true, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte, one_ne_zero,
        OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero] <;>
      field_simp <;> ring
  have e1 : cubePotential R (fun _ => false) = 5 * R / 6 := by
    have : (univ.filter fun i : Fin 3 => (fun _ => false : Fin 3 → Bool) i).card = 0 := by decide
    simp only [cubePotential, this]
  have e2 : cubePotential R (fun _ => true) = 0 := by
    have : (univ.filter fun i : Fin 3 => (fun _ => true : Fin 3 → Bool) i).card = 3 := by decide
    unfold cubePotential
    rw [this]
    rfl
  rw [(cubeNetwork hR).effectiveResistance_eq h, e1, e2, sub_zero]

/-! ### The ladder -/

/-- The resistance of a ladder with `n + 1` sections, by adding sections at the input: a section
in front of a ladder of resistance `r` gives `R + R r/(R + r)`. -/
noncomputable def ladderResistance (R : ℝ) : ℕ → ℝ
  | 0 => 2 * R
  | n + 1 => R + R * ladderResistance R n / (R + ladderResistance R n)

theorem ladderResistance_ge (hR : 0 < R) (n : ℕ) : R ≤ ladderResistance R n := by
  induction n with
  | zero => simp only [ladderResistance]; linarith
  | succ n ih =>
    have : 0 < ladderResistance R n := hR.trans_le ih
    exact le_add_of_nonneg_right (by positivity)

/-- The ladder with `n + 1` sections: the nodes `0, …, n + 1` of the upper line and the return
line `none`. -/
noncomputable def ladderNetwork (hR : 0 < R) (n : ℕ) : ResistorNetwork (Option (Fin (n + 2))) where
  c u v := match u, v with
    | some i, some j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then R⁻¹ else 0
    | some i, none => if i.val = 0 then 0 else R⁻¹
    | none, some i => if i.val = 0 then 0 else R⁻¹
    | none, none => 0
  symm u v := by
    rcases u with _ | i <;> rcases v with _ | j <;> simp only [or_comm]
  nonneg u v := by
    have := inv_nonneg.2 hR.le
    rcases u with _ | i <;> rcases v with _ | j <;> dsimp only <;> (try split_ifs) <;>
      first | exact this | exact le_rfl
  connected u v := by
    set c : Option (Fin (n + 2)) → Option (Fin (n + 2)) → ℝ := fun u v => match u, v with
      | some i, some j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then R⁻¹ else 0
      | some i, none => if i.val = 0 then 0 else R⁻¹
      | none, some i => if i.val = 0 then 0 else R⁻¹
      | none, none => 0 with hc
    change Relation.ReflTransGen (fun a b => 0 < c a b) u v
    have hsym : ∀ a b, c a b = c b a := fun a b => by
      rcases a with _ | i <;> rcases b with _ | j <;> simp only [hc, or_comm]
    have hs : Std.Symm fun a b => 0 < c a b := ⟨fun a b h => by rwa [hsym]⟩
    -- every node is joined to the input
    have h0 : ∀ i : Fin (n + 2), Relation.ReflTransGen (fun a b => 0 < c a b)
        (some 0) (some i) := by
      intro i
      induction i using Fin.induction with
      | zero => exact .refl
      | succ i ih =>
        have h1 : Relation.ReflTransGen (fun a b => 0 < c a b) (some 0) (some i.castSucc) := ih
        refine h1.tail ?_
        simp [hc, hR]
    have hall : ∀ u, Relation.ReflTransGen (fun a b => 0 < c a b) (some 0) u := fun u => by
      rcases u with _ | i
      · refine (h0 1).tail ?_
        simp [hc, hR]
      · exact h0 i
    exact (Std.Symm.symm _ _ (hall u)).trans (hall v)

/-- The current in the series resistor from the node `i` to the node `i + 1`, for a unit current
into the ladder with `n + 1` sections. -/
noncomputable def ladderCurrent (R : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => ladderCurrent R n i * R / (R + ladderResistance R (n - i - 1))

/-- The potential of the node `i` of the upper line. -/
noncomputable def ladderPotential (R : ℝ) (n i : ℕ) : ℝ :=
  if i ≤ n then ladderCurrent R n i * ladderResistance R (n - i) else ladderCurrent R n n * R

private theorem sum_neighbours {m i : ℕ} (hi : i < m) (f : ℕ → ℝ) :
    (∑ j : Fin m, if i + 1 = j.val ∨ j.val + 1 = i then f j.val else 0)
      = (if i + 1 < m then f (i + 1) else 0) + if 0 < i then f (i - 1) else 0 := by
  rw [Fin.sum_univ_eq_sum_range fun j => if i + 1 = j ∨ j + 1 = i then f j else 0]
  have e : ∀ j, (if i + 1 = j ∨ j + 1 = i then f j else 0)
      = (if i + 1 = j then f j else 0) + if j + 1 = i then f j else 0 := by
    intro j
    by_cases h1 : i + 1 = j
    · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right (by omega), add_zero]
    · by_cases h2 : j + 1 = i
      · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, zero_add]
      · rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2, add_zero]
  simp only [e, sum_add_distrib, sum_ite_eq, mem_range]
  congr 1
  rcases i with _ | k
  · simp
  · simp only [Nat.add_right_cancel_iff, sum_ite_eq', mem_range, Nat.add_sub_cancel]
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]

private theorem add_ladderResistance_pos (hR : 0 < R) (k : ℕ) : 0 < R + ladderResistance R k :=
  add_pos hR (hR.trans_le (ladderResistance_ge hR k))

/-- The potential falls along the series resistor after the node `i` by `R` times its current. -/
private theorem ladderPotential_succ (hR : 0 < R) {n i : ℕ} (hi : i ≤ n) :
    ladderPotential R n (i + 1) = ladderPotential R n i - R * ladderCurrent R n i := by
  rcases lt_or_eq_of_le hi with h | rfl
  · have e : n - i = (n - i - 1) + 1 := by omega
    have e' : n - (i + 1) = n - i - 1 := by omega
    rw [ladderPotential, ladderPotential, ite_eq_left (by omega : i + 1 ≤ n), ite_eq_left hi,
      e', ladderCurrent]
    conv_rhs => rw [e, ladderResistance]
    have := (add_ladderResistance_pos hR (n - i - 1)).ne'
    field_simp
    ring
  · rw [ladderPotential, ladderPotential, ite_eq_right (by omega : ¬i + 1 ≤ i),
      ite_eq_left le_rfl, Nat.sub_self, ladderResistance]
    ring
/-- **The balance of the currents** at every node of the upper line. -/
private theorem sum_current_ladder (hR : 0 < R) (n : ℕ) (i : Fin (n + 2)) :
    ∑ w, (ladderNetwork hR n).current (fun u => u.elim 0 fun i => ladderPotential R n i.val)
        (some i) w
      = unitSource (some (0 : Fin (n + 2))) none (some i) := by
  set V : Option (Fin (n + 2)) → ℝ := fun u => u.elim 0 fun i => ladderPotential R n i.val with hV0
  have hsum : ∑ j : Fin (n + 2), (ladderNetwork hR n).current V (some i) (some j)
      = ∑ j : Fin (n + 2), if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        R⁻¹ * (ladderPotential R n i.val - ladderPotential R n j.val) else 0 := by
    refine sum_congr rfl fun j _ => ?_
    simp only [current, ladderNetwork, hV0, Option.elim_some, ite_mul, zero_mul]
  have hsrc : unitSource (some (0 : Fin (n + 2))) none (some i)
      = if i.val = 0 then 1 else 0 := by
    simp only [unitSource, Pi.sub_apply, Pi.single_apply, Option.some.injEq, reduceCtorEq,
      ↓reduceIte, sub_zero, Fin.ext_iff, Fin.val_zero]
  have hret : (ladderNetwork hR n).current V (some i) none
      = if i.val = 0 then 0 else R⁻¹ * ladderPotential R n i.val := by
    simp only [current, ladderNetwork, hV0, Option.elim_some, Option.elim_none, sub_zero,
      ite_mul, zero_mul]
  rw [Fintype.sum_option, hsum, hsrc, hret,
    sum_neighbours i.isLt fun j => R⁻¹ * (ladderPotential R n i.val - ladderPotential R n j)]
  have hR0 := hR.ne'
  obtain ⟨k, hk⟩ := i
  dsimp only
  rcases k with _ | k
  · rw [ite_eq_left rfl, ite_eq_left (by omega : 0 + 1 < n + 2), ite_eq_right (lt_irrefl 0),
      ite_eq_left rfl, ladderPotential_succ hR n.zero_le, ladderCurrent]
    field_simp
    ring
  · have hk' : k ≤ n := by omega
    rw [ite_eq_right k.succ_ne_zero, ite_eq_left k.succ_pos, ite_eq_right k.succ_ne_zero,
      Nat.add_sub_cancel]
    have h1 := ladderPotential_succ hR hk'
    rcases lt_or_eq_of_le hk' with h | rfl
    · rw [ite_eq_left (by omega : k + 1 + 1 < n + 2),
        ladderPotential_succ hR (by omega : k + 1 ≤ n)]
      have hVk : ladderPotential R n (k + 1)
          = ladderCurrent R n (k + 1) * ladderResistance R (n - (k + 1)) := by
        rw [ladderPotential, ite_eq_left (by omega : k + 1 ≤ n)]
      have hJ : ladderCurrent R n (k + 1)
          = ladderCurrent R n k * R / (R + ladderResistance R (n - (k + 1))) := by
        rw [ladderCurrent, Nat.sub_sub]
      have h2 : ladderPotential R n k = ladderPotential R n (k + 1)
          + R * ladderCurrent R n k := by
        rw [h1]
        ring
      rw [h2, hVk, hJ]
      have := (add_ladderResistance_pos hR (n - (k + 1))).ne'
      field_simp
      ring
    · rw [ite_eq_right (by omega : ¬k + 1 + 1 < k + 2)]
      have hVk : ladderPotential R k (k + 1) = ladderCurrent R k k * R := by
        rw [ladderPotential, ite_eq_right (by omega : ¬k + 1 ≤ k)]
      have h2 : ladderPotential R k k = ladderPotential R k (k + 1)
          + R * ladderCurrent R k k := by
        rw [h1]
        ring
      rw [h2, hVk]
      field_simp
      ring
/-- **The ladder**: the resistance between the input and the return line of `n + 1` sections is
`ladderResistance R n`. -/
theorem effectiveResistance_ladder (hR : 0 < R) (n : ℕ) :
    (ladderNetwork hR n).effectiveResistance (some 0) none = ladderResistance R n := by
  set V : Option (Fin (n + 2)) → ℝ := fun u => u.elim 0 fun i => ladderPotential R n i.val with hV0
  have h : (ladderNetwork hR n).IsSolution (unitSource (some 0) none) V := by
    rintro (_ | i)
    · have h1 := sum_balance_eq_zero _ ((ladderNetwork hR n).isFlow_current
        (ι := fun v => ∑ w, (ladderNetwork hR n).current V v w) fun _ => rfl)
      have h2 := sum_unitSource (some (0 : Fin (n + 2))) none
      rw [Fintype.sum_option] at h1 h2
      simp only [V, sum_current_ladder] at h1
      exact add_right_cancel (h1.trans h2.symm)
    · exact sum_current_ladder hR n i
  rw [(ladderNetwork hR n).effectiveResistance_eq h]
  simp only [hV0, Option.elim_some, Option.elim_none, sub_zero, ladderPotential, Fin.val_zero,
    Nat.zero_le, ↓reduceIte, ladderCurrent, one_mul, Nat.sub_zero]

/-- **The infinite ladder**: the resistance of `n + 1` sections tends to
`(1 + √5) R/2 = φ R`. -/
theorem tendsto_ladderResistance (hR : 0 < R) :
    Tendsto (ladderResistance R) atTop (𝓝 (φ * R)) := by
  have hφ1 := Real.one_lt_goldenRatio
  have hsq := Real.goldenRatio_sq
  generalize Real.goldenRatio = g at hφ1 hsq ⊢
  have hφ : 0 < g := one_pos.trans hφ1
  have hfix : g * R = R + R * (g * R) / (R + g * R) := by
    have : R + g * R ≠ 0 := (add_pos hR (mul_pos hφ hR)).ne'
    field_simp
    linear_combination hsq
  have hle : ∀ n, |ladderResistance R n - g * R|
      ≤ (1 / 4) ^ n * |ladderResistance R 0 - g * R| := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_mul]
    | succ n ih =>
      have hrn := ladderResistance_ge hR n
      have hφR : R ≤ g * R := le_mul_of_one_le_left hR.le hφ1.le
      have hd1 : 0 < R + ladderResistance R n := by linarith
      have hd2 : 0 < R + g * R := by linarith
      have e : ladderResistance R (n + 1) - g * R
          = R ^ 2 / ((R + ladderResistance R n) * (R + g * R))
            * (ladderResistance R n - g * R) := by
        have h : ladderResistance R (n + 1) - g * R
            = R + R * ladderResistance R n / (R + ladderResistance R n)
              - (R + R * (g * R) / (R + g * R)) := by
          rw [← hfix, ladderResistance]
        rw [h, add_sub_add_left_eq_sub, div_sub_div _ _ hd1.ne' hd2.ne', div_mul_eq_mul_div]
        congr 1
        ring
      have hq : R ^ 2 / ((R + ladderResistance R n) * (R + g * R)) ≤ 1 / 4 := by
        rw [div_le_iff₀ (mul_pos hd1 hd2)]
        have : (2 * R) * (2 * R) ≤ (R + ladderResistance R n) * (R + g * R) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) hd1.le
        linarith
      rw [e, abs_mul, abs_of_nonneg (by positivity), pow_succ' (1 / 4 : ℝ), mul_assoc]
      exact mul_le_mul hq ih (abs_nonneg _) (by norm_num)
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ => abs_nonneg _) hle ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
    (by norm_num)).mul_const |ladderResistance R 0 - g * R|

end PhysicsMath.Electromagnetism.Circuits
