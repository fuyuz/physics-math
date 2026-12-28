module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Set.Card
public import PhysicsMath.QuantumMechanics.AngularMomentum.Addition

/-!
# The magic numbers of the nuclear shell model

Nucleons move independently in the potential of a harmonic oscillator, with a spin–orbit force:

`H/ħω = N - 2κ l·s/ħ²`,

where the zero-point energy is left out. The oscillator shell `N = 0, 1, 2, …` contains the
orbital angular momenta `l = N, N-2, …`; with the spin, `j = l ± 1/2`, and `2 l·s/ħ² = l` for
`j = l + 1/2` and `-(l+1)` for `j = l - 1/2`, each level `2j + 1` times.

Without the spin–orbit force, filled shells contain `2, 8, 20, 40, 70, 112` nucleons of one kind.
The measured magic numbers are `2, 8, 20, 28, 50, 82, 126`. The force pushes the level
`j = N + 3/2` of the shell `N + 1` down towards the shell `N`, which explains them.

## Physical assumptions
- A model: the potential and the spin–orbit force are inputs, with one strength `κ` for all
  shells. Which states exist and how often follows the standard theory of the oscillator and of
  angular momentum, and is part of the model here; `coupling_apply_of_eigen` derives the values
  of `l·s`.
- Pauli's principle: each state holds one nucleon.

## Main definitions
- `ShellState`, `shellEnergy κ`
- `IsShellClosure κ n`: there is a gap with exactly `n` states below it

## Main results
- `isShellClosure_oscillator`: `(N+1)(N+2)(N+3)/3` for `0 ≤ κ < 1/(2(N+1))`
- `setOf_shellEnergy_lt_eq_intruder`, `isShellClosure_intruder`: **28, 50, 82, 126**, for
  `N ≥ 2` and `0 < κ < 1/(2N)`; the size of the gap is `min (2κ) (1 - 2κN)`
- `not_isShellClosure_oscillator`: the numbers `40, 70, 112` are not magic for
  `1/(2(N+1)) ≤ κ < 1/(2N)`

## Not covered
The degeneracies of the oscillator derived from its Hamiltonian in three dimensions; the term
`l²` of Nilsson's model; residual interactions and pairing; deformed nuclei; the origin of the
spin–orbit force.

## References
- M. Goeppert Mayer, *On closed shells in nuclei. II*, Phys. Rev. **75**, 1969 (1949)
- O. Haxel, J. H. D. Jensen, H. E. Suess, *On the "magic numbers" in nuclear structure*,
  Phys. Rev. **75**, 1766 (1949)
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct
open Finset

namespace PhysicsMath.NuclearPhysics

open PhysicsMath.QuantumMechanics.AngularMomentum

/-- **The eigenvalues of `l·s`**: if a vector of the composite system has `J² = ħ² j(j+1)`,
`L² = ħ² l(l+1)` and `S² = ħ² s(s+1)`, then `l·s` acts on it as
`ħ²/2 (j(j+1) - l(l+1) - s(s+1))`. For `s = 1/2` and `j = l ± 1/2` this is `ħ² l/2` and
`-ħ² (l+1)/2`. -/
theorem coupling_apply_of_eigen {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂] [CompleteSpace H₂]
    {ħ : ℝ} (A : Triple ħ H₁) (B : Triple ħ H₂) {v : H₁ ⊗[ℂ] H₂} {j l s : ℂ}
    (hJ : (A.add B).sq v = (ħ ^ 2 * (j * (j + 1))) • v)
    (hL : A.sq.rTensor H₂ v = (ħ ^ 2 * (l * (l + 1))) • v)
    (hS : B.sq.lTensor H₁ v = (ħ ^ 2 * (s * (s + 1))) • v) :
    A.coupling B v = (ħ ^ 2 / 2 * (j * (j + 1) - l * (l + 1) - s * (s + 1))) • v := by
  have h := congrArg (fun T : H₁ ⊗[ℂ] H₂ →L[ℂ] H₁ ⊗[ℂ] H₂ => T v) (Triple.sq_add A B)
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply] at h
  rw [hJ, hL, hS] at h
  have e : (2 : ℂ) • A.coupling B v
      = (ħ ^ 2 * (j * (j + 1)) - ħ ^ 2 * (l * (l + 1)) - ħ ^ 2 * (s * (s + 1)) : ℂ) • v := by
    rw [sub_smul, sub_smul, h]
    abel
  have := congrArg (fun w => (2 : ℂ)⁻¹ • w) e
  simp only [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul] at this
  rw [this]
  congr 1
  ring

/-- The states of one nucleon in the oscillator shell `N`: `l = N - 2k`, then either
`j = l + 1/2` with `2l + 2` states or `j = l - 1/2` with `2l` states. -/
abbrev ShellLevel (N : ℕ) : Type :=
  Σ k : Fin (N / 2 + 1), Fin (2 * (N - 2 * k.val) + 2) ⊕ Fin (2 * (N - 2 * k.val))

/-- The states of one nucleon. -/
abbrev ShellState : Type := Σ N : ℕ, ShellLevel N

/-- The energy `H/ħω = N - κ (2 l·s/ħ²)` of a state: `N - κl` for `j = l + 1/2`, and
`N + κ(l+1)` for `j = l - 1/2`. -/
def shellEnergy (κ : ℝ) (x : ShellState) : ℝ :=
  Sum.elim (fun _ => (x.1 : ℝ) - κ * ((x.1 - 2 * x.2.1.val : ℕ) : ℝ))
    (fun _ => (x.1 : ℝ) + κ * (((x.1 - 2 * x.2.1.val : ℕ) : ℝ) + 1)) x.2.2

/-- **A shell closure** with `n` nucleons: an energy `μ` that is not a level, with exactly `n`
states below it. -/
def IsShellClosure (κ : ℝ) (n : ℕ) : Prop :=
  ∃ μ : ℝ, (∀ x, shellEnergy κ x ≠ μ) ∧ {x | shellEnergy κ x < μ}.ncard = n

/-- The shell `N` holds `(N+1)(N+2)` nucleons. -/
theorem card_shellLevel (N : ℕ) : Fintype.card (ShellLevel N) = (N + 1) * (N + 2) := by
  have sum : ∀ N : ℕ, ∑ k ∈ range (N / 2 + 1), (4 * (N - 2 * k) + 2) = (N + 1) * (N + 2) := by
    intro N
    induction N using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more n ih _ =>
      have e : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
      have s : ∀ k, n + 2 - 2 * (k + 1) = n - 2 * k := fun k => by omega
      rw [e, sum_range_succ']
      simp only [s, ih, mul_zero, Nat.sub_zero]
      ring
  rw [Fintype.card_sigma, ← sum N, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- The states of the shells `0, …, N`. -/
def closedShells (N : ℕ) : Finset ShellState := (range (N + 1)).sigma fun _ => univ

/-- **The numbers of the oscillator**: the shells up to `N` hold `(N+1)(N+2)(N+3)/3`
nucleons, that is `2, 8, 20, 40, 70, 112, …`. -/
theorem three_mul_card_closedShells (N : ℕ) :
    3 * (closedShells N).card = (N + 1) * (N + 2) * (N + 3) := by
  have c : ∀ N, (closedShells N).card = ∑ M ∈ range (N + 1), (M + 1) * (M + 2) := fun N => by
    rw [closedShells, card_sigma]
    exact sum_congr rfl fun M _ => card_shellLevel M
  rw [c]
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

theorem card_closedShells (N : ℕ) :
    (closedShells N).card = (N + 1) * (N + 2) * (N + 3) / 3 := by
  rw [← three_mul_card_closedShells, Nat.mul_div_cancel_left _ three_pos]

theorem mem_closedShells {N : ℕ} {x : ShellState} : x ∈ closedShells N ↔ x.1 ≤ N := by
  simp [closedShells]

/-- The **intruder level** `j = N + 3/2` of the shell `N + 1`, with `2N + 4` states. -/
def intruder (N : ℕ) : Finset ShellState :=
  (univ : Finset (Fin (2 * (N + 1 - 2 * 0) + 2))).image
    fun m => ⟨N + 1, ⟨0, Nat.succ_pos _⟩, Sum.inl m⟩

theorem card_intruder (N : ℕ) : (intruder N).card = 2 * N + 4 := by
  rw [intruder, card_image_of_injective, card_univ, Fintype.card_fin]
  · simp only [mul_zero, Nat.sub_zero]
    ring
  · intro a b h
    have := eq_of_heq (Sigma.mk.inj h).2
    exact Sum.inl_injective (eq_of_heq (Sigma.mk.inj this).2)

private theorem shellEnergy_of_mem_intruder {κ : ℝ} {N : ℕ} {x : ShellState}
    (h : x ∈ intruder N) : shellEnergy κ x = N + 1 - κ * (N + 1) := by
  obtain ⟨m, -, rfl⟩ := mem_image.1 h
  simp [shellEnergy]

private theorem disjoint_closed_intruder (N : ℕ) : Disjoint (closedShells N) (intruder N) := by
  rw [disjoint_left]
  intro x hx hi
  obtain ⟨m, -, rfl⟩ := mem_image.1 hi
  exact Nat.not_succ_le_self N (mem_closedShells.1 hx)

private theorem card_closed_union_intruder (N : ℕ) :
    (closedShells N ∪ intruder N).card = (closedShells N).card + (2 * N + 4) := by
  rw [card_union_of_disjoint (disjoint_closed_intruder N), card_intruder]

/-- Every state is of one of the two kinds `j = l ± 1/2`. -/
private theorem cases_state (x : ShellState) :
    ∃ l : ℕ, l = x.1 - 2 * x.2.1.val ∧ l ≤ x.1 ∧
      ((∃ m, x.2.2 = Sum.inl m) ∨ (∃ m, x.2.2 = Sum.inr m) ∧ 1 ≤ l) := by
  refine ⟨_, rfl, Nat.sub_le _ _, ?_⟩
  rcases x with ⟨M, k, m | m⟩
  · exact Or.inl ⟨m, rfl⟩
  · exact Or.inr ⟨⟨m, rfl⟩, by have := m.pos; change 1 ≤ M - 2 * k.val; omega⟩

private theorem shellEnergy_inl (κ : ℝ) {x : ShellState} {m} (h : x.2.2 = Sum.inl m) :
    shellEnergy κ x = x.1 - κ * ((x.1 - 2 * x.2.1.val : ℕ) : ℝ) := by
  rw [shellEnergy, h, Sum.elim_inl]

private theorem shellEnergy_inr (κ : ℝ) {x : ShellState} {m} (h : x.2.2 = Sum.inr m) :
    shellEnergy κ x = x.1 + κ * (((x.1 - 2 * x.2.1.val : ℕ) : ℝ) + 1) := by
  rw [shellEnergy, h, Sum.elim_inr]

/-- The states of the shells up to `N` lie below `N + κ(N+1)`. -/
private theorem shellEnergy_le {κ : ℝ} (hκ : 0 ≤ κ) {N : ℕ} {x : ShellState} (h : x.1 ≤ N) :
    shellEnergy κ x ≤ N + κ * (N + 1) := by
  obtain ⟨l, hl, hle, ⟨m, hm⟩ | ⟨⟨m, hm⟩, -⟩⟩ := cases_state x
  all_goals
    have h1 : (x.1 : ℝ) ≤ N := Nat.cast_le.2 h
    have h2 : (l : ℝ) ≤ N := Nat.cast_le.2 (hle.trans h)
  · rw [shellEnergy_inl κ hm, ← hl]
    have := mul_nonneg hκ (Nat.cast_nonneg (α := ℝ) l)
    have := mul_nonneg hκ (by positivity : (0 : ℝ) ≤ N + 1)
    linarith
  · rw [shellEnergy_inr κ hm, ← hl]
    have := mul_le_mul_of_nonneg_left (add_le_add h2 (le_refl (1 : ℝ))) hκ
    linarith

/-- A state of a higher shell is at least `M(1-κ)`, with `M` its shell. -/
private theorem le_shellEnergy {κ : ℝ} (hκ : 0 ≤ κ) (x : ShellState) :
    x.1 * (1 - κ) ≤ shellEnergy κ x := by
  obtain ⟨l, hl, hle, ⟨m, hm⟩ | ⟨⟨m, hm⟩, -⟩⟩ := cases_state x
  · rw [shellEnergy_inl κ hm, ← hl]
    have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.2 hle) hκ
    linarith
  · rw [shellEnergy_inr κ hm, ← hl]
    have := mul_nonneg hκ (by positivity : (0 : ℝ) ≤ x.1)
    have := mul_nonneg hκ (by positivity : (0 : ℝ) ≤ l + 1)
    linarith

/-- The states that are neither in the shells up to `N` nor intruders lie above
`N + 1 - κ(N-1)`. -/
private theorem le_shellEnergy_of_notMem {κ : ℝ} (hκ : 0 ≤ κ) (hκ3 : κ ≤ 1 / 3) {N : ℕ}
    (hN : 1 ≤ N) {x : ShellState} (h : x ∉ closedShells N ∪ intruder N) :
    N + 1 - κ * (N - 1) ≤ shellEnergy κ x := by
  rw [mem_union, not_or, mem_closedShells, not_le] at h
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 := mul_nonneg hκ (sub_nonneg.2 hN')
  rcases (Nat.succ_le_of_lt h.1).eq_or_lt with e | hgt
  · have e' : x.1 = N + 1 := e.symm
    obtain ⟨M, ⟨k, hk⟩, s⟩ := x
    obtain rfl : M = N + 1 := e'
    rcases s with m | m
    · have hk0 : k ≠ 0 := by
        rintro rfl
        exact h.2 (mem_image.2 ⟨m, mem_univ _, rfl⟩)
      have hl : (N + 1 - 2 * k : ℕ) ≤ N - 1 := by omega
      have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.2 hl) hκ
      rw [Nat.cast_sub hN, Nat.cast_one] at this
      rw [shellEnergy_inl κ (m := m) rfl]
      push_cast at this ⊢
      linarith
    · rw [shellEnergy_inr κ (m := m) rfl]
      have := mul_nonneg hκ (by positivity :
        (0 : ℝ) ≤ ((N + 1 - 2 * k : ℕ) : ℝ) + 1)
      push_cast at this ⊢
      linarith
  · have h1 : (N : ℝ) + 2 ≤ x.1 := by exact_mod_cast hgt
    refine le_trans ?_ (le_shellEnergy hκ x)
    have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 - κ)
    linarith

private theorem isShellClosure_of_finset {κ μ : ℝ} (T : Finset ShellState)
    (lt : ∀ x ∈ T, shellEnergy κ x < μ) (gt : ∀ x ∉ T, μ < shellEnergy κ x) :
    (∀ x, shellEnergy κ x ≠ μ) ∧ {x | shellEnergy κ x < μ} = T := by
  refine ⟨fun x => ?_, Set.ext fun x => ?_⟩
  · by_cases h : x ∈ T
    · exact (lt x h).ne
    · exact (gt x h).ne'
  · refine ⟨fun hx => ?_, lt x⟩
    by_contra h
    exact lt_asymm hx (gt x h)

/-- **The gaps of the oscillator** persist for a weak spin–orbit force: `2, 8, 20, …` -/
theorem isShellClosure_oscillator {κ : ℝ} (hκ : 0 ≤ κ) (N : ℕ) (h : κ < 1 / (2 * (N + 1))) :
    IsShellClosure κ ((N + 1) * (N + 2) * (N + 3) / 3) := by
  have h1 : κ * (2 * (N + 1)) < 1 := (lt_div_iff₀ (by positivity)).1 h
  have hκ1 : κ ≤ 1 := by
    have := mul_nonneg hκ (Nat.cast_nonneg (α := ℝ) N)
    linarith
  set μ : ℝ := (N + κ * (N + 1) + (N + 1 - κ * (N + 1))) / 2 with hμ
  obtain ⟨ne, set⟩ := isShellClosure_of_finset (κ := κ) (μ := μ) (closedShells N)
    (fun x hx => by
      have := shellEnergy_le hκ (mem_closedShells.1 hx)
      rw [hμ]
      linarith)
    fun x hx => by
      rw [mem_closedShells, not_le] at hx
      have low : (N : ℝ) + 1 - κ * (N + 1) ≤ shellEnergy κ x := by
        rcases (Nat.succ_le_of_lt hx).eq_or_lt with e | hgt
        · have e' : (x.1 : ℝ) = N + 1 := by exact_mod_cast e.symm
          obtain ⟨l, hl, hle, ⟨m, hm⟩ | ⟨⟨m, hm⟩, -⟩⟩ := cases_state x
          · have : (l : ℝ) ≤ N + 1 := by rw [← e']; exact_mod_cast hle
            have := mul_le_mul_of_nonneg_left this hκ
            rw [shellEnergy_inl κ hm, ← hl, e']
            linarith
          · have := mul_nonneg hκ (by positivity : (0 : ℝ) ≤ l + 1)
            have := mul_nonneg hκ (by positivity : (0 : ℝ) ≤ N + 1)
            rw [shellEnergy_inr κ hm, ← hl, e']
            linarith
        · have h2 : (N : ℝ) + 2 ≤ x.1 := by exact_mod_cast hgt
          refine le_trans ?_ (le_shellEnergy hκ x)
          have := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hκ1)
          linarith
      rw [hμ]
      linarith
  exact ⟨μ, ne, by rw [set, Set.ncard_coe_finset, card_closedShells]⟩

section SpinOrbit

variable {κ : ℝ} {N : ℕ}

private theorem spinOrbit_bounds (hN : 2 ≤ N) (hκ : 0 < κ) (h : κ < 1 / (2 * N)) :
    κ * (2 * N) < 1 ∧ κ * 4 < 1 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : κ * (2 * N) < 1 := (lt_div_iff₀ (by positivity)).1 h
  exact ⟨h1, (mul_le_mul_of_nonneg_left (by linarith) hκ.le).trans_lt h1⟩

/-- **The new shell closures**: for `N ≥ 2` and `0 < κ < 1/(2N)` the states below every energy
of the gap are those of the shells up to `N` and the intruder level. The gap reaches from
`max (N+1-κ(N+1)) (N+κ(N+1))` to `N+1-κ(N-1)`. -/
theorem setOf_shellEnergy_lt_eq_intruder (hN : 2 ≤ N) (hκ : 0 < κ) (h : κ < 1 / (2 * N))
    {μ : ℝ} (hlo : max (N + 1 - κ * (N + 1)) (N + κ * (N + 1)) < μ)
    (hhi : μ < N + 1 - κ * (N - 1)) :
    (∀ x, shellEnergy κ x ≠ μ) ∧
      {x | shellEnergy κ x < μ} = ↑(closedShells N ∪ intruder N) := by
  have hκ4 := (spinOrbit_bounds hN hκ h).2
  rw [max_lt_iff] at hlo
  refine isShellClosure_of_finset _ (fun x hx => ?_) fun x hx =>
    hhi.trans_le (le_shellEnergy_of_notMem hκ.le (by linarith) (by omega) hx)
  rcases mem_union.1 hx with hx | hx
  · exact (shellEnergy_le hκ.le (mem_closedShells.1 hx)).trans_lt hlo.2
  · rw [shellEnergy_of_mem_intruder hx]
    exact hlo.1

/-- **The size of the gap** is `min (2κ) (1 - 2κN)`, and it is positive. -/
theorem gap_intruder (hN : 2 ≤ N) (hκ : 0 < κ) (h : κ < 1 / (2 * N)) :
    (N + 1 - κ * (N - 1)) - max (N + 1 - κ * (N + 1)) (N + κ * (N + 1))
        = min (2 * κ) (1 - 2 * κ * N) ∧ 0 < min (2 * κ) (1 - 2 * κ * N) := by
  have := (spinOrbit_bounds hN hκ h).1
  refine ⟨?_, lt_min (by linarith) (by linarith)⟩
  rw [← min_sub_sub_left]
  congr 1 <;> ring

/-- **The magic numbers 28, 50, 82, 126**: for `N = 2, 3, 4, 5` and `0 < κ < 1/(2N)` there is a
shell closure at `(N+1)(N+2)(N+3)/3 + 2(N+2)`. -/
theorem isShellClosure_intruder (hN : 2 ≤ N) (hκ : 0 < κ) (h : κ < 1 / (2 * N)) :
    IsShellClosure κ ((N + 1) * (N + 2) * (N + 3) / 3 + (2 * N + 4)) := by
  obtain ⟨e, pos⟩ := gap_intruder hN hκ h
  have lt : max (N + 1 - κ * (N + 1)) (N + κ * (N + 1)) < N + 1 - κ * (N - 1) :=
    sub_pos.1 (e ▸ pos)
  obtain ⟨μ, h1, h2⟩ := exists_between lt
  obtain ⟨ne, set⟩ := setOf_shellEnergy_lt_eq_intruder hN hκ h h1 h2
  exact ⟨μ, ne, by rw [set, Set.ncard_coe_finset, card_closed_union_intruder,
    card_closedShells]⟩

/-- **The oscillator numbers 40, 70, 112 are not magic**: the gap at
`(N+1)(N+2)(N+3)/3` closes at `κ = 1/(2(N+1))`. -/
theorem not_isShellClosure_oscillator (hN : 2 ≤ N) (hlo : 1 / (2 * (N + 1)) ≤ κ)
    (h : κ < 1 / (2 * N)) : ¬IsShellClosure κ ((N + 1) * (N + 2) * (N + 3) / 3) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hκ : 0 < κ := lt_of_lt_of_le (by positivity) hlo
  have h1 : 1 ≤ κ * (2 * (N + 1)) := (div_le_iff₀ (by positivity)).1 hlo
  obtain ⟨h2, h4⟩ := spinOrbit_bounds hN hκ h
  rintro ⟨μ, ne, hc⟩
  rw [← card_closedShells] at hc
  set C := (closedShells N).card with hC
  have hC0 : 0 < C := card_pos.2 ⟨⟨0, ⟨0, Nat.one_pos⟩, Sum.inl 0⟩,
    mem_closedShells.2 (Nat.zero_le _)⟩
  have fin : {x | shellEnergy κ x < μ}.Finite := Set.finite_of_ncard_ne_zero (by omega)
  set T := fin.toFinset with hT
  have memT : ∀ x, x ∈ T ↔ shellEnergy κ x < μ := fun x => fin.mem_toFinset
  have cardT : T.card = C := by rw [← hc, Set.ncard_eq_toFinset_card _ fin]
  -- the highest states of the shell `N`, with `j = N - 1/2`
  set D : Finset ShellState := (univ : Finset (Fin (2 * (N - 2 * 0)))).image
    fun m => ⟨N, ⟨0, Nat.succ_pos _⟩, Sum.inr m⟩ with hD
  have cardD : D.card ≤ 2 * N := card_image_le.trans (by rw [card_univ, Fintype.card_fin]; omega)
  have int_le : (N : ℝ) + 1 - κ * (N + 1) ≤ N + κ * (N + 1) := by linarith
  by_cases all : ∀ x ∈ closedShells N, shellEnergy κ x < μ
  · have top : (N : ℝ) + κ * (N + 1) < μ := by
      have m0 : 0 < 2 * (N - 2 * 0) := by omega
      have := all ⟨N, ⟨0, Nat.succ_pos _⟩, Sum.inr ⟨0, m0⟩⟩ (mem_closedShells.2 le_rfl)
      rw [shellEnergy_inr κ (m := ⟨0, m0⟩) rfl] at this
      simpa using this
    have sub : closedShells N ∪ intruder N ⊆ T := fun x hx => by
      rcases mem_union.1 hx with hx | hx
      · exact (memT x).2 (all x hx)
      · rw [memT, shellEnergy_of_mem_intruder hx]
        exact int_le.trans_lt top
    have := card_le_card sub
    rw [card_closed_union_intruder, cardT] at this
    omega
  · push Not at all
    obtain ⟨c, hcm, hcμ⟩ := all
    have top : μ < N + κ * (N + 1) :=
      (lt_of_le_of_ne hcμ (ne c).symm).trans_le (shellEnergy_le hκ.le (mem_closedShells.1 hcm))
    have sub : T ⊆ closedShells N ∪ intruder N := fun x hx => by
      by_contra hn
      have := le_shellEnergy_of_notMem hκ.le (by linarith) (by omega) hn
      have := (memT x).1 hx
      linarith
    have notsub : ¬T ⊆ closedShells N := fun hs => by
      have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hs, fun e =>
        absurd ((memT c).1 (e ▸ hcm)) (not_lt.2 hcμ)⟩)
      omega
    obtain ⟨i, hiT, hic⟩ := not_subset.1 notsub
    have hi : i ∈ intruder N := (mem_union.1 (sub hiT)).resolve_left hic
    have ilt : (N : ℝ) + 1 - κ * (N + 1) < μ := by
      rw [← shellEnergy_of_mem_intruder (κ := κ) hi]
      exact (memT i).1 hiT
    -- only the states `D` of the shells up to `N` can lie above the intruder level
    have rest : (closedShells N \ D) ∪ intruder N ⊆ T := by
      intro x hx
      rcases mem_union.1 hx with hx | hx
      swap
      · rw [memT, shellEnergy_of_mem_intruder hx]
        exact ilt
      rw [mem_sdiff, mem_closedShells] at hx
      refine (memT x).2 (lt_of_le_of_lt ?_ ilt)
      obtain ⟨hxN, hxD⟩ := hx
      rcases hxN.lt_or_eq with hlt | heq
      · have hM : x.1 ≤ N - 1 := by omega
        have := shellEnergy_le hκ.le hM
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at this
        linarith
      · obtain ⟨M, ⟨k, hk⟩, s⟩ := x
        obtain rfl : M = N := heq
        rcases s with m | m
        · rw [shellEnergy_inl κ (m := m) rfl]
          have := mul_nonneg hκ.le
            (Nat.cast_nonneg (α := ℝ) (M - 2 * k))
          have : κ * (M + 1) ≤ 1 := by
            have := mul_le_mul_of_nonneg_left (by linarith : (M : ℝ) + 1 ≤ 2 * M) hκ.le
            linarith
          linarith
        · have hk0 : k ≠ 0 := by
            rintro rfl
            exact hxD (mem_image.2 ⟨m, mem_univ _, rfl⟩)
          have hl : (M - 2 * k : ℕ) + 2 ≤ M := by
            have := m.pos
            omega
          have hl' : ((M - 2 * k : ℕ) : ℝ) + 2 ≤ M := by exact_mod_cast hl
          have := mul_le_mul_of_nonneg_left
            (by linarith : ((M - 2 * k : ℕ) : ℝ) + 1 ≤ M - 1) hκ.le
          rw [shellEnergy_inr κ (m := m) rfl]
          change (M : ℝ) + κ * (((M - 2 * k : ℕ) : ℝ) + 1) ≤ M + 1 - κ * (M + 1)
          linarith
    have := card_le_card rest
    rw [card_union_of_disjoint ((disjoint_closed_intruder N).mono_left sdiff_subset),
      card_intruder, cardT] at this
    have := le_card_sdiff D (closedShells N)
    omega

end SpinOrbit

end PhysicsMath.NuclearPhysics
