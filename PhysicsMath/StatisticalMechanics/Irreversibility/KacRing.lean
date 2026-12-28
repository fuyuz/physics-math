module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Data.ZMod.Basic

/-!
# The ring of Kac: reversible motion that returns

`N` balls sit on the sites of a ring, each black or white (`±1`). Some of the links between
neighbouring sites carry a marker (`-1`). In one step every ball moves by one site in the same
direction and changes its colour if it passes a marker. The motion is deterministic and
reversible, and **after `2N` steps every state returns**. Boltzmann's assumption that the balls
in front of the markers are a representative sample leads to relaxation of the mean colour, which
therefore cannot hold for all times. `KacRingAverage` shows in which sense it holds.

## Physical assumptions
The ring is a model, not derived from mechanics. Time is discrete. The markers do not move.

## Main definitions
- `kacStep`: one step of the motion
- `magnetization`: the mean colour `Δ = (1/N) ∑ η i`
- `windowProduct`: the product of the markers passed by a ball

## Main results
- `iterate_kacStep_apply`: the state after `t` steps
- `kacStep_mirror`: reversibility
- `iterate_kacStep_ring`, `iterate_kacStep_two_ring`: after `N` steps the colours are multiplied
  by the product of the markers; after `2N` steps the state returns
- `magnetization_of_stosszahlansatz`: Boltzmann's assumption gives `Δ t = (1 - 2μ)^t Δ 0`
- `not_forall_magnetization_relaxes`: this cannot hold for all times in a single ring

## References
- G. A. Gottwald, M. Oliver, *Boltzmann's dilemma: an introduction to statistical mechanics via
  the Kac ring*, SIAM Rev. **51**, 613 (2009)
-/

@[expose] public section

open Finset

namespace PhysicsMath.StatisticalMechanics.Irreversibility

variable {N : ℕ}

/-- One step of the ring of Kac with markers `ε`: the ball at site `i` moves to `i + 1` and its
colour is multiplied by the marker `ε i` of the link it passes. -/
def kacStep (ε : ZMod N → ℤˣ) : Equiv.Perm (ZMod N → ℤˣ) where
  toFun η i := ε (i - 1) * η (i - 1)
  invFun η i := ε i * η (i + 1)
  left_inv η := by
    funext i
    simp only [add_sub_cancel_right, ← mul_assoc, Int.units_mul_self, one_mul]
  right_inv η := by
    funext i
    simp only [sub_add_cancel, ← mul_assoc, Int.units_mul_self, one_mul]

theorem kacStep_apply (ε η : ZMod N → ℤˣ) (i : ZMod N) :
    kacStep ε η i = ε (i - 1) * η (i - 1) := rfl

/-- The product of the `t` markers passed by the ball that starts at the site `j`. -/
def windowProduct (ε : ZMod N → ℤˣ) (t : ℕ) (j : ZMod N) : ℤˣ :=
  ∏ k ∈ range t, ε (j + k)

/-- **The state after `t` steps**: the ball that started at `j` is at `j + t`, and its colour has
been multiplied by all markers that it has passed. -/
theorem iterate_kacStep_apply (ε η : ZMod N → ℤˣ) (t : ℕ) (j : ZMod N) :
    (kacStep ε)^[t] η (j + t) = windowProduct ε t j * η j := by
  induction t with
  | zero => simp [windowProduct]
  | succ t ih =>
    have h : j + ((t + 1 : ℕ) : ZMod N) - 1 = j + t := by push_cast; ring
    rw [Function.iterate_succ_apply', kacStep_apply, h, ih, windowProduct, windowProduct,
      prod_range_succ]
    ac_rfl

/-- The reflection of the colours, `i ↦ -i`. -/
def mirrorColours (η : ZMod N → ℤˣ) (i : ZMod N) : ℤˣ := η (-i)

/-- The reflection of the markers: the link from `i` to `i + 1` goes to the link from `-i - 1`
to `-i`. -/
def mirrorMarkers (ε : ZMod N → ℤˣ) (i : ZMod N) : ℤˣ := ε (-i - 1)

/-- **The motion is reversible**: the reflected state, moved by the reflected ring, goes back. -/
theorem kacStep_mirror (ε η : ZMod N → ℤˣ) :
    kacStep (mirrorMarkers ε) (mirrorColours (kacStep ε η)) = mirrorColours η := by
  funext i
  have h1 : -(i - 1) - 1 = -i := by ring
  simp only [kacStep_apply, mirrorColours, mirrorMarkers, h1]
  rw [← mul_assoc, Int.units_mul_self, one_mul]

variable [NeZero N]

/-- A ball that goes once round the ring passes every marker once. -/
theorem windowProduct_ring (ε : ZMod N → ℤˣ) (j : ZMod N) :
    windowProduct ε N j = ∏ i, ε i := by
  refine prod_bij (fun k _ => j + (k : ZMod N)) (fun _ _ => mem_univ _) ?_ ?_ fun _ _ => rfl
  · intro a ha b hb h
    have h' := congrArg ZMod.val (add_left_cancel h)
    rwa [ZMod.val_natCast_of_lt (mem_range.1 ha),
      ZMod.val_natCast_of_lt (mem_range.1 hb)] at h'
  · intro i _
    refine ⟨(i - j).val, mem_range.2 (ZMod.val_lt _), ?_⟩
    rw [ZMod.natCast_zmod_val]
    ring

/-- After `N` steps every ball is back at its site, and all colours have been multiplied by the
product of all markers. -/
theorem iterate_kacStep_ring (ε η : ZMod N → ℤˣ) :
    (kacStep ε)^[N] η = fun i => (∏ k, ε k) * η i := by
  funext i
  have h := iterate_kacStep_apply ε η N i
  rwa [ZMod.natCast_self, add_zero, windowProduct_ring] at h

/-- **Recurrence**: after `2N` steps every state of the ring of Kac returns. -/
theorem iterate_kacStep_two_ring (ε η : ZMod N → ℤˣ) : (kacStep ε)^[2 * N] η = η := by
  rw [two_mul, Function.iterate_add_apply, iterate_kacStep_ring, iterate_kacStep_ring]
  funext i
  rw [← mul_assoc, Int.units_mul_self, one_mul]

/-- A colour or marker as a real number. -/
def signValue (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

@[simp] theorem signValue_one : signValue 1 = 1 := by simp [signValue]

@[simp] theorem signValue_neg_one : signValue (-1) = -1 := by simp [signValue]

theorem signValue_mul (u v : ℤˣ) : signValue (u * v) = signValue u * signValue v := by
  simp [signValue]

theorem abs_signValue (u : ℤˣ) : |signValue u| = 1 := by
  obtain rfl | rfl := Int.units_eq_one_or u <;> simp

/-- The mean colour `Δ = (1/N) ∑ η i`. -/
noncomputable def magnetization (η : ZMod N → ℤˣ) : ℝ := (∑ i, signValue (η i)) / N

/-- The mean colour after `t` steps, in terms of the initial colours. -/
theorem magnetization_iterate (ε η : ZMod N → ℤˣ) (t : ℕ) :
    magnetization ((kacStep ε)^[t] η)
      = (∑ j, signValue (windowProduct ε t j) * signValue (η j)) / N := by
  rw [magnetization, ← Equiv.sum_comp (Equiv.addRight (t : ZMod N))]
  simp only [Equiv.coe_addRight, iterate_kacStep_apply, signValue_mul]

/-- **Boltzmann's assumption implies relaxation**: if at every time the balls in front of the
marked links carry the fraction `μ` of the total colour, then `Δ t = (1 - 2μ)^t Δ 0`. -/
theorem magnetization_of_stosszahlansatz (ε η : ZMod N → ℤˣ) (μ : ℝ)
    (h : ∀ t, ∑ i with ε i = -1, signValue ((kacStep ε)^[t] η i)
      = μ * ∑ i, signValue ((kacStep ε)^[t] η i)) (t : ℕ) :
    magnetization ((kacStep ε)^[t] η) = (1 - 2 * μ) ^ t * magnetization η := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : magnetization ((kacStep ε)^[t + 1] η)
        = (1 - 2 * μ) * magnetization ((kacStep ε)^[t] η) := by
      set ξ := (kacStep ε)^[t] η with hξ
      have hsum : ∑ i, signValue (kacStep ε ξ i)
          = ∑ i, signValue (ξ i) - 2 * ∑ i with ε i = -1, signValue (ξ i) := by
        have hflip : ∀ i, signValue (ε i) * signValue (ξ i)
            = signValue (ξ i) - 2 * if ε i = -1 then signValue (ξ i) else 0 := by
          intro i
          obtain h1 | h1 := Int.units_eq_one_or (ε i)
          · simp [h1, show (1 : ℤˣ) ≠ -1 by decide]
          · simp only [h1, signValue_neg_one, ite_true]
            ring
        rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))]
        simp only [Equiv.coe_addRight, kacStep_apply, add_sub_cancel_right, signValue_mul, hflip,
          sum_sub_distrib, ← mul_sum, sum_filter]
      rw [Function.iterate_succ_apply', ← hξ, magnetization, magnetization, hsum,
        show ∑ i with ε i = -1, signValue (ξ i) = μ * ∑ i, signValue (ξ i) from h t]
      ring
    rw [hstep, ih, pow_succ]
    ring

/-- **A single ring cannot relax for all times**: for `0 < μ < 1` and `Δ 0 ≠ 0` the law
`Δ t = (1 - 2μ)^t Δ 0` contradicts the recurrence after `2N` steps. -/
theorem not_forall_magnetization_relaxes (ε η : ZMod N → ℤˣ) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hη : magnetization η ≠ 0) :
    ¬ ∀ t, magnetization ((kacStep ε)^[t] η) = (1 - 2 * μ) ^ t * magnetization η := by
  intro h
  have h2 := h (2 * N)
  rw [iterate_kacStep_two_ring] at h2
  have hq : |1 - 2 * μ| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hlt : |(1 - 2 * μ) ^ (2 * N)| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hq (mul_ne_zero two_ne_zero (NeZero.ne N))
  have h1 : (1 - 2 * μ) ^ (2 * N) = 1 :=
    mul_right_cancel₀ hη (h2.symm.trans (one_mul _).symm)
  rw [h1, abs_one] at hlt
  exact lt_irrefl _ hlt

end PhysicsMath.StatisticalMechanics.Irreversibility
