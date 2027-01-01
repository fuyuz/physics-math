module

public import PhysicsMath.CondensedMatter.SpinIce.Tetrahedron
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Spin ice on a tree of tetrahedra

A tree is built from one tetrahedron by attaching further ones, each of which shares one spin with
those already there. A tree of `N = k + 1` tetrahedra has `3k + 4` spins. On such a tree the model
of `Tetrahedron.lean` is solved exactly at every temperature. Pauling's argument, which treats the
`N` constraints as independent, is exact here: `2^(3k+4)` states times `6/16` for every tetrahedron
gives the `6 · 3^k` ice states, and `Z = 2^(3k+4) (z/16)^N` with
`z = 6 + 8 e^{-2βK/3} + 2 e^{-8βK/3}`. (In a closed crystal every tetrahedron brings two spins,
and the same argument gives `(3/2)^N`; see `ResidualEntropy.lean`.) Every tetrahedron is charged
with the probability `p = (8x + 2x⁴)/(6 + 8x + 2x⁴)`, `x = e^{-Δ/T}`, `Δ = 2K/3`, so that at low
temperature the density of charges is `(4/3) e^{-Δ/T}`.

The attaching spin need not be a free one; the results do not use that.

## Physical assumptions
Those of `Tetrahedron.lean`, and the canonical distribution
(`StatisticalMechanics/Canonical/`) with `k_B = 1`.

## Main results
- `partitionFunction_treeEnergy`: the partition function
- `card_treeIce`: there are `6 · 3^k` ice states
- `tendsto_entropy_tree`: the entropy at zero temperature is `log (6 · 3^k)`
- `meanEnergy_numCharged`: the mean number of charged tetrahedra is `(k + 1) p`
- `tendsto_chargedProbability_div`: `p / e^{-Δ/T} → 4/3`

## References
- L. Pauling, *The structure and entropy of ice and of other crystals with some randomness of
  atomic arrangement*, J. Am. Chem. Soc. **57**, 2680 (1935)
- C. Castelnovo, R. Moessner, S. L. Sondhi, *Magnetic monopoles in spin ice*, Nature **451**, 42
  (2008)
-/

@[expose] public section

open Real Finset Filter
open PhysicsMath.StatisticalMechanics.Canonical
open scoped Topology

namespace PhysicsMath.CondensedMatter.SpinIce

/-- A tree of `k + 1` tetrahedra with `3k + 4` spins: a single one, or a tree with one more
tetrahedron which consists of the spin `j` of the tree and three new spins. -/
inductive TetraTree : ℕ → Type
  | single : TetraTree 0
  | glue {k : ℕ} (t : TetraTree k) (j : Fin (3 * k + 4)) : TetraTree (k + 1)

/-- The sum over the tetrahedra of the tree of a function of their four spins. -/
def treeTotal {M : Type*} [AddCommMonoid M] (f : TetraState → M) :
    ∀ {k : ℕ}, TetraTree k → (Fin (3 * k + 4) → Bool) → M
  | _, .single, σ => f σ
  | _, .glue (k := k) t j, σ =>
    treeTotal f t (fun i => σ (Fin.castAdd 3 i))
      + f (Fin.cons (σ (Fin.castAdd 3 j)) fun m => σ (Fin.natAdd (3 * k + 4) m))

/-- The product over the tetrahedra of the tree of a function of their four spins. -/
def treeProd (w : TetraState → ℝ) :
    ∀ {k : ℕ}, TetraTree k → (Fin (3 * k + 4) → Bool) → ℝ
  | _, .single, σ => w σ
  | _, .glue (k := k) t j, σ =>
    treeProd w t (fun i => σ (Fin.castAdd 3 i))
      * w (Fin.cons (σ (Fin.castAdd 3 j)) fun m => σ (Fin.natAdd (3 * k + 4) m))

/-- The state of the enlarged tree: the old spins `τ` followed by the three new ones `ν`. -/
private def glueState {k : ℕ} (τ : Fin (3 * k + 4) → Bool) (ν : Fin 3 → Bool) :
    Fin (3 * (k + 1) + 4) → Bool :=
  (Fin.append τ ν :)

private theorem sum_append (n : ℕ) (F : (Fin (n + 3) → Bool) → ℝ) :
    ∑ σ, F σ = ∑ τ : Fin n → Bool, ∑ ν : Fin 3 → Bool, F (Fin.append τ ν) := by
  rw [← (Fin.appendEquiv n 3).sum_comp F, Fintype.sum_prod_type]
  rfl

private theorem sum_cons (F : TetraState → ℝ) :
    ∑ σ, F σ = ∑ b : Bool, ∑ ν : Fin 3 → Bool, F (Fin.cons b ν) := by
  rw [← (Fin.consEquiv fun _ : Fin 4 => Bool).sum_comp F, Fintype.sum_prod_type]
  rfl

section Transfer

variable {w f : TetraState → ℝ} {c d : ℝ}

/-- If the sum of the weights of a tetrahedron over three of its spins is the same number `c` for
both values of the fourth, every further tetrahedron multiplies the sum over states by `c`. -/
theorem sum_treeProd (hc : ∀ b, ∑ ν : Fin 3 → Bool, w (Fin.cons b ν) = c) {k : ℕ}
    (t : TetraTree k) : ∑ σ, treeProd w t σ = 2 * c ^ (k + 1) := by
  induction t with
  | single =>
    change ∑ σ : TetraState, w σ = _
    simp only [sum_cons w, hc, Fintype.sum_bool]
    ring
  | @glue k t j ih =>
    refine (sum_append (3 * k + 4) _).trans ?_
    simp only [treeProd, Fin.append_left, Fin.append_right, ← mul_sum, hc]
    rw [← sum_mul, ih]
    ring

/-- The sum over states of the weight times an additive quantity. -/
theorem sum_treeProd_mul_treeTotal (hc : ∀ b, ∑ ν : Fin 3 → Bool, w (Fin.cons b ν) = c)
    (hd : ∀ b, ∑ ν : Fin 3 → Bool, w (Fin.cons b ν) * f (Fin.cons b ν) = d) {k : ℕ}
    (t : TetraTree k) :
    ∑ σ, treeProd w t σ * treeTotal f t σ = 2 * (k + 1) * d * c ^ k := by
  induction t with
  | single =>
    change ∑ σ : TetraState, w σ * f σ = _
    rw [sum_cons fun σ => w σ * f σ]
    simp only [hd, Fintype.sum_bool, CharP.cast_eq_zero]
    ring
  | @glue k t j ih =>
    refine (sum_append (3 * k + 4) _).trans ?_
    have h : ∀ τ : Fin (3 * k + 4) → Bool,
        ∑ ν : Fin 3 → Bool, treeProd w (.glue t j) (glueState τ ν)
          * treeTotal f (.glue t j) (glueState τ ν)
        = treeProd w t τ * treeTotal f t τ * c + treeProd w t τ * d := fun τ => by
      rw [← hc (τ j), ← hd (τ j), mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun ν _ => ?_
      simp only [treeProd, treeTotal, glueState, Fin.append_left, Fin.append_right]
      ring
    refine (sum_congr rfl fun τ _ => h τ).trans ?_
    rw [sum_add_distrib, ← sum_mul, ← sum_mul, ih,
      sum_treeProd hc t]
    push_cast
    ring

end Transfer

/-- With one spin of a tetrahedron given, the states of the other three are half of all states. -/
theorem sum_cons_chargeSq (g : ℤ → ℝ) (b : Bool) :
    ∑ ν : Fin 3 → Bool, g (tetraCharge (Fin.cons b ν) ^ 2) = 3 * g 0 + 4 * g 1 + g 4 := by
  have hflip : ∀ (b : Bool) (ν : Fin 3 → Bool),
      tetraCharge (Fin.cons (!b) fun i => !ν i) ^ 2 = tetraCharge (Fin.cons b ν) ^ 2 := by
    decide
  have h : ∀ b : Bool, ∑ ν : Fin 3 → Bool, g (tetraCharge (Fin.cons (!b) ν) ^ 2)
      = ∑ ν : Fin 3 → Bool, g (tetraCharge (Fin.cons b ν) ^ 2) := fun b => by
    rw [← (Equiv.piCongrRight fun _ : Fin 3 => Bool.involutive_not.toPerm).sum_comp
      fun ν => g (tetraCharge (Fin.cons (!b) ν) ^ 2)]
    exact sum_congr rfl fun ν _ => congrArg g (hflip b ν)
  have htot := sum_cons fun σ => g (tetraCharge σ ^ 2)
  rw [sum_tetraState_of_chargeSq, Fintype.sum_bool] at htot
  have h' : ∑ ν : Fin 3 → Bool, g (tetraCharge (Fin.cons false ν) ^ 2)
      = ∑ ν : Fin 3 → Bool, g (tetraCharge (Fin.cons true ν) ^ 2) := h true
  rw [h'] at htot
  cases b
  · rw [h']
    linarith
  · linarith

/-- The exchange energy of the tree: the sum over its tetrahedra. -/
noncomputable def treeEnergy (K : ℝ) {k : ℕ} (t : TetraTree k)
    (σ : Fin (3 * k + 4) → Bool) : ℝ :=
  treeTotal (exchangeEnergy K) t σ

/-- The number of tetrahedra of the tree which carry a charge. -/
def numCharged {k : ℕ} (t : TetraTree k) (σ : Fin (3 * k + 4) → Bool) : ℝ :=
  treeTotal (fun τ => if tetraCharge τ = 0 then 0 else 1) t σ

/-- A state of the tree obeys the ice rule: the sum of the squared charges vanishes. -/
def IsTreeIce {k : ℕ} (t : TetraTree k) (σ : Fin (3 * k + 4) → Bool) : Prop :=
  treeTotal (fun τ => tetraCharge τ ^ 2) t σ = 0

instance {k : ℕ} (t : TetraTree k) : DecidablePred (IsTreeIce t) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

private theorem treeTotal_nonneg {k : ℕ} (t : TetraTree k) (σ : Fin (3 * k + 4) → Bool) :
    0 ≤ treeTotal (fun τ => tetraCharge τ ^ 2) t σ := by
  induction t with
  | single => exact sq_nonneg _
  | glue t j ih => exact add_nonneg (ih _) (sq_nonneg _)

private theorem treeProd_ice {k : ℕ} (t : TetraTree k) (σ : Fin (3 * k + 4) → Bool) :
    treeProd (fun τ => if tetraCharge τ ^ 2 = 0 then 1 else 0) t σ
      = if IsTreeIce t σ then 1 else 0 := by
  induction t with
  | single => rfl
  | @glue k t j ih =>
    have h : IsTreeIce (.glue t j) σ ↔ IsTreeIce t (fun i => σ (Fin.castAdd 3 i))
        ∧ tetraCharge (Fin.cons (σ (Fin.castAdd 3 j))
          fun m => σ (Fin.natAdd (3 * k + 4) m)) ^ 2 = 0 :=
      add_eq_zero_iff_of_nonneg (treeTotal_nonneg t _) (sq_nonneg _)
    rw [treeProd, ih, if_congr h rfl rfl, ite_and]
    split_ifs <;> simp

/-- **A tree of `k + 1` tetrahedra has `6 · 3^k` ice states.** -/
theorem card_treeIce {k : ℕ} (t : TetraTree k) :
    (univ.filter (IsTreeIce t)).card = 6 * 3 ^ k := by
  have h := sum_treeProd (w := fun τ => if tetraCharge τ ^ 2 = 0 then (1 : ℝ) else 0) (c := 3)
    (fun b => by
      rw [sum_cons_chargeSq (fun n => if n = 0 then (1 : ℝ) else 0)]
      norm_num) t
  simp only [treeProd_ice, sum_boole] at h
  have h' : ((univ.filter (IsTreeIce t)).card : ℝ) = ((6 * 3 ^ k : ℕ) : ℝ) := by
    rw [h]
    push_cast
    ring
  exact_mod_cast h'

private theorem treeProd_boltzmann (K β : ℝ) {k : ℕ} (t : TetraTree k)
    (σ : Fin (3 * k + 4) → Bool) :
    treeProd (fun τ => exp (-β * exchangeEnergy K τ)) t σ = exp (-β * treeEnergy K t σ) := by
  induction t with
  | single => rfl
  | glue t j ih => rw [treeProd, ih, ← exp_add, ← mul_add]; rfl

/-- The weight of a tetrahedron, measured from the ground state:
`z = 6 + 8 e^{-2βK/3} + 2 e^{-8βK/3}`. -/
noncomputable def tetraWeight (K β : ℝ) : ℝ :=
  6 + 8 * exp (-(2 * β * K / 3)) + 2 * exp (-(8 * β * K / 3))

theorem tetraWeight_pos (K β : ℝ) : 0 < tetraWeight K β := by
  unfold tetraWeight
  positivity

private theorem sum_cons_boltzmann (K β : ℝ) (b : Bool) :
    ∑ ν : Fin 3 → Bool, exp (-β * exchangeEnergy K (Fin.cons b ν))
      = exp (2 * β * K / 3) * tetraWeight K β / 2 := by
  have h : ∀ σ, exp (-β * exchangeEnergy K σ)
      = (fun c : ℤ => exp (-β * (2 * K / 3 * ((c : ℝ) - 1)))) (tetraCharge σ ^ 2) := fun σ => by
    rw [exchangeEnergy_eq]
    push_cast
    rfl
  have htot := partitionFunction_exchangeEnergy K β
  rw [partitionFunction, sum_congr rfl fun σ _ => h σ,
    sum_tetraState_of_chargeSq (fun c : ℤ => exp (-β * (2 * K / 3 * ((c : ℝ) - 1))))] at htot
  rw [sum_congr rfl fun ν _ => h (Fin.cons b ν),
    sum_cons_chargeSq (fun c : ℤ => exp (-β * (2 * K / 3 * ((c : ℝ) - 1)))), tetraWeight, ← htot]
  ring

/-- **The partition function of the tree**: `Z = 2^(spins) ∏ (z/16)`, with the energy of the
ground state separated. -/
theorem partitionFunction_treeEnergy (K β : ℝ) {k : ℕ} (t : TetraTree k) :
    partitionFunction (treeEnergy K t) β
      = exp (2 * β * K / 3) ^ (k + 1) * (2 ^ (3 * k + 4) * (tetraWeight K β / 16) ^ (k + 1)) := by
  rw [partitionFunction, sum_congr rfl fun σ _ => (treeProd_boltzmann K β t σ).symm,
    sum_treeProd (sum_cons_boltzmann K β) t]
  have e : (2 : ℝ) ^ (3 * k + 4) * (tetraWeight K β / 16) ^ (k + 1)
      = 2 * (tetraWeight K β / 2) ^ (k + 1) := by
    have e1 : (2 : ℝ) ^ (3 * k + 4) = 2 * 8 ^ (k + 1) := by
      rw [show 3 * k + 4 = 3 * (k + 1) + 1 by ring, pow_succ, pow_mul]
      ring
    rw [e1, mul_assoc, ← mul_pow]
    ring
  rw [e, mul_div_assoc, mul_pow]
  ring

private theorem treeEnergy_eq (K : ℝ) {k : ℕ} (t : TetraTree k) (σ : Fin (3 * k + 4) → Bool) :
    treeEnergy K t σ
      = 2 * K / 3 * ((treeTotal (fun τ => tetraCharge τ ^ 2) t σ : ℤ) - (k + 1)) := by
  induction t with
  | single =>
    change exchangeEnergy K σ = 2 * K / 3 * (((tetraCharge σ ^ 2 : ℤ) : ℝ) - _)
    rw [exchangeEnergy_eq]
    push_cast
    ring
  | @glue k t j ih =>
    change treeEnergy K t _ + exchangeEnergy K _ = _
    rw [ih, exchangeEnergy_eq, treeTotal]
    push_cast
    ring

/-- **The entropy of the tree at zero temperature** is `log (6 · 3^k)`. -/
theorem tendsto_entropy_tree {K : ℝ} (hK : 0 < K) {k : ℕ} (t : TetraTree k) :
    Tendsto (fun β => entropy (canonical (treeEnergy K t) β)) atTop
      (𝓝 (log (6 * 3 ^ k))) := by
  have hg : groundStates (treeEnergy K t) = univ.filter (IsTreeIce t) := by
    have h : ∀ σ τ, treeEnergy K t σ ≤ treeEnergy K t τ
        ↔ treeTotal (fun τ => tetraCharge τ ^ 2) t σ
          ≤ treeTotal (fun τ => tetraCharge τ ^ 2) t τ := fun σ τ => by
      rw [treeEnergy_eq, treeEnergy_eq,
        mul_le_mul_iff_of_pos_left (by positivity : 0 < 2 * K / 3), sub_le_sub_iff_right]
      exact Int.cast_le
    obtain ⟨σ0, hσ0⟩ : (univ.filter (IsTreeIce t)).Nonempty := by
      rw [← card_pos, card_treeIce]
      positivity
    have h0 : treeTotal (fun τ => tetraCharge τ ^ 2) t σ0 = 0 := (mem_filter.1 hσ0).2
    ext σ
    simp only [mem_groundStates, h, mem_filter, mem_univ, true_and]
    constructor
    · exact fun hs => le_antisymm (h0 ▸ hs σ0) (treeTotal_nonneg t σ)
    · intro hs τ
      rw [show treeTotal (fun τ => tetraCharge τ ^ 2) t σ = 0 from hs]
      exact treeTotal_nonneg t τ
  have h := tendsto_entropy_canonical_atTop (treeEnergy K t)
  rw [hg, card_treeIce] at h
  exact_mod_cast h

/-- The probability that a tetrahedron of the tree carries a charge. -/
noncomputable def chargedProbability (K β : ℝ) : ℝ :=
  (8 * exp (-(2 * β * K / 3)) + 2 * exp (-(8 * β * K / 3))) / tetraWeight K β

/-- **The density of charges**: the mean number of charged tetrahedra in the canonical
distribution is the number of tetrahedra times the probability for a single one. -/
theorem meanEnergy_numCharged (K β : ℝ) {k : ℕ} (t : TetraTree k) :
    meanEnergy (numCharged t) (canonical (treeEnergy K t) β)
      = (k + 1) * chargedProbability K β := by
  have hd : ∀ b, ∑ ν : Fin 3 → Bool, exp (-β * exchangeEnergy K (Fin.cons b ν))
        * (if tetraCharge (Fin.cons b ν) = 0 then 0 else 1)
      = exp (2 * β * K / 3)
        * (8 * exp (-(2 * β * K / 3)) + 2 * exp (-(8 * β * K / 3))) / 2 := fun b => by
    have h : ∀ σ, exp (-β * exchangeEnergy K σ) * (if tetraCharge σ = 0 then (0 : ℝ) else 1)
        = (fun c : ℤ => exp (-β * (2 * K / 3 * ((c : ℝ) - 1))) * (if c = 0 then 0 else 1))
          (tetraCharge σ ^ 2) := fun σ => by
      simp only [exchangeEnergy_eq, sq_eq_zero_iff, Int.cast_pow]
    rw [sum_congr rfl fun ν _ => h (Fin.cons b ν),
      sum_cons_chargeSq
        (fun c : ℤ => exp (-β * (2 * K / 3 * ((c : ℝ) - 1))) * (if c = 0 then 0 else 1))]
    have e1 : -β * (2 * K / 3 * (((1 : ℤ) : ℝ) - 1))
        = 2 * β * K / 3 + -(2 * β * K / 3) := by push_cast; ring
    have e4 : -β * (2 * K / 3 * (((4 : ℤ) : ℝ) - 1))
        = 2 * β * K / 3 + -(8 * β * K / 3) := by push_cast; ring
    rw [e1, e4, exp_add, exp_add, ite_eq_left rfl, ite_eq_right one_ne_zero,
      ite_eq_right four_ne_zero]
    ring
  have hsum := sum_treeProd_mul_treeTotal (w := fun τ => exp (-β * exchangeEnergy K τ))
    (f := fun τ => if tetraCharge τ = 0 then 0 else 1) (sum_cons_boltzmann K β) hd t
  simp only [treeProd_boltzmann] at hsum
  have hZ : partitionFunction (treeEnergy K t) β
      = 2 * (exp (2 * β * K / 3) * tetraWeight K β / 2) ^ (k + 1) := by
    rw [partitionFunction, sum_congr rfl fun σ _ => (treeProd_boltzmann K β t σ).symm,
      sum_treeProd (sum_cons_boltzmann K β) t]
  have h : meanEnergy (numCharged t) (canonical (treeEnergy K t) β)
      = (∑ σ, exp (-β * treeEnergy K t σ) * numCharged t σ)
        / partitionFunction (treeEnergy K t) β := by
    rw [meanEnergy, sum_div]
    exact sum_congr rfl fun σ _ => by rw [canonical, div_mul_eq_mul_div]
  rw [h, hZ]
  unfold numCharged chargedProbability
  rw [hsum]
  have := (tetraWeight_pos K β).ne'
  have := (exp_pos (2 * β * K / 3)).ne'
  rw [pow_succ]
  field_simp

/-- **At low temperature the density of charges is `(4/3) e^{-Δ/T}`**, with the energy
`Δ = 2K/3` of a single charge. -/
theorem tendsto_chargedProbability_div {K : ℝ} (hK : 0 < K) :
    Tendsto (fun β => chargedProbability K β / exp (-(2 * β * K / 3))) atTop (𝓝 (4 / 3)) := by
  have hx : Tendsto (fun β => exp (-(2 * β * K / 3))) atTop (𝓝 0) := by
    refine tendsto_exp_neg_atTop_nhds_zero.comp ?_
    exact ((tendsto_id.const_mul_atTop two_pos).atTop_mul_const hK).atTop_div_const three_pos
  have h4 : ∀ β, exp (-(8 * β * K / 3)) = exp (-(2 * β * K / 3)) ^ 4 := fun β => by
    rw [← exp_natCast_mul]
    push_cast
    ring_nf
  have h : Tendsto (fun x : ℝ => (8 + 2 * x ^ 3) / (6 + 8 * x + 2 * x ^ 4)) (𝓝 0)
      (𝓝 ((8 + 2 * 0 ^ 3) / (6 + 8 * 0 + 2 * 0 ^ 4))) := by
    refine Tendsto.div ?_ ?_ (by norm_num)
    · exact (by fun_prop : Continuous fun x : ℝ => 8 + 2 * x ^ 3).tendsto 0
    · exact (by fun_prop : Continuous fun x : ℝ => 6 + 8 * x + 2 * x ^ 4).tendsto 0
  have e : ((8 : ℝ) + 2 * 0 ^ 3) / (6 + 8 * 0 + 2 * 0 ^ 4) = 4 / 3 := by norm_num
  rw [e] at h
  refine (h.comp hx).congr fun β => ?_
  have hx0 := (exp_pos (-(2 * β * K / 3))).ne'
  rw [Function.comp_apply, chargedProbability, tetraWeight, h4]
  field_simp

end PhysicsMath.CondensedMatter.SpinIce
