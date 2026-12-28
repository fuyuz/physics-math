module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.LinearCombination

/-!
# The scattering matrix of a chain

An electron hops with the amplitude `-J` between the neighbouring sites of the chain `ℤ`, with
site energies `ε n` that vanish for `|n| > M`: the **scatterer**. A stationary state of the energy
`E` solves `-J (ψ (n+1) + ψ (n-1)) + ε n ψ n = E ψ n`. For `E = -2J cos k` with `0 < k < π` the
solutions outside the scatterer are the waves `e^{ikn}` and `e^{-ikn}`; for `J > 0` the first one
moves to the right.

For every such energy there is exactly one solution with a wave of amplitude `1` coming in from
the left, `r` reflected and `t` transmitted, and one for a wave from the right, `r'`, `t'`. The
current is conserved (the Wronskian is constant), so the **scattering matrix** `[[r, t'], [t, r']]`
is unitary and symmetric.

## Physical assumptions
The stationary Schrödinger equation of the tight-binding chain; the chain and the site energies
describe the system.

Not covered: energies outside the band and at its edges, bound states, interactions, disorder in
an infinite chain, and more than two leads or more than one channel per lead. The scattering
matrix is not turned into a `ScatteringSystem` of `WavePackets` here (that needs its
measurability in the energy).

## Main definitions
- `IsChainSolution J ε E ψ`, `HasAmplitudes k M ψ A B C D`
- `IsLeftScattering`, `IsRightScattering`, `chainScatteringMatrix`

## Main results
- `exists_isLeftScattering`, `isLeftScattering_unique` (and on the right)
- `normSq_add_normSq_of_isLeftScattering`: `|r|² + |t|² = 1`
- `transmission_eq_of_isScattering`: `t = t'`
- `chainScatteringMatrix_unitary`, `chainScatteringMatrix_transpose`
- `normSq_transmission_one_site`: one impurity, `𝒯 = v² / (v² + ε²)` with `v = 2J sin k`
- `transmission_eq_one_of_free`: no scatterer, `t = 1`

## References
- R. Landauer, *Spatial variation of currents and fields due to localized scatterers in metallic
  conduction*, IBM J. Res. Dev. **1**, 223 (1957)
-/

@[expose] public section

open Complex Matrix
open scoped Real ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.QuantumTransport

variable {J k : ℝ} {M : ℕ} {ε : ℤ → ℝ} {ψ φ : ℤ → ℂ} {A B C D r t r' t' : ℂ}

/-- The stationary Schrödinger equation of the chain. -/
def IsChainSolution (J : ℝ) (ε : ℤ → ℝ) (E : ℝ) (ψ : ℤ → ℂ) : Prop :=
  ∀ n, -(J : ℂ) * (ψ (n + 1) + ψ (n - 1)) + (ε n : ℂ) * ψ n = (E : ℂ) * ψ n

/-- The energy `-2J cos k` of the waves with the wave number `k`. -/
noncomputable def chainEnergy (J k : ℝ) : ℝ := -(2 * J * Real.cos k)

/-- The wave `e^{ikn}`. -/
noncomputable def chainWave (k : ℝ) (n : ℤ) : ℂ := Complex.exp (k * n * Complex.I)

/-- `ψ = A e^{ikn} + B e^{-ikn}` to the left of the scatterer, `n ≤ -M`, and
`ψ = C e^{ikn} + D e^{-ikn}` to the right, `n ≥ M`. -/
structure HasAmplitudes (k : ℝ) (M : ℕ) (ψ : ℤ → ℂ) (A B C D : ℂ) : Prop where
  /-- The waves on the left. -/
  left : ∀ n : ℤ, n ≤ -(M : ℤ) → ψ n = A * chainWave k n + B * chainWave (-k) n
  /-- The waves on the right. -/
  right : ∀ n : ℤ, (M : ℤ) ≤ n → ψ n = C * chainWave k n + D * chainWave (-k) n

/-- A wave comes in from the left with amplitude `1`, is reflected with `r` and transmitted
with `t`. -/
def IsLeftScattering (J : ℝ) (ε : ℤ → ℝ) (k : ℝ) (M : ℕ) (ψ : ℤ → ℂ) (r t : ℂ) : Prop :=
  IsChainSolution J ε (chainEnergy J k) ψ ∧ HasAmplitudes k M ψ 1 r t 0

/-- A wave comes in from the right with amplitude `1`, is reflected with `r'` and transmitted
with `t'`. -/
def IsRightScattering (J : ℝ) (ε : ℤ → ℝ) (k : ℝ) (M : ℕ) (ψ : ℤ → ℂ) (r' t' : ℂ) : Prop :=
  IsChainSolution J ε (chainEnergy J k) ψ ∧ HasAmplitudes k M ψ 0 t' r' 1

/-! ### Waves -/

theorem chainWave_add (k : ℝ) (m n : ℤ) :
    chainWave k (m + n) = chainWave k m * chainWave k n := by
  rw [chainWave, chainWave, chainWave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem chainWave_neg (k : ℝ) (n : ℤ) : chainWave (-k) n = chainWave k (-n) := by
  rw [chainWave, chainWave]
  push_cast
  ring_nf

@[simp] theorem chainWave_zero (k : ℝ) : chainWave k 0 = 1 := by simp [chainWave]

theorem chainWave_ne_zero (k : ℝ) (n : ℤ) : chainWave k n ≠ 0 := Complex.exp_ne_zero _

theorem conj_chainWave (k : ℝ) (n : ℤ) : conj (chainWave k n) = chainWave (-k) n := by
  rw [chainWave, chainWave, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  push_cast
  ring

/-- `e^{ik} ≠ e^{-ik}` inside the band. -/
private theorem chainWave_one_sub_ne (hk : k ∈ Set.Ioo 0 π) :
    chainWave k 1 - chainWave (-k) 1 ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [chainWave, Int.cast_one, mul_one, Complex.sub_im, Complex.exp_ofReal_mul_I_im,
    Real.sin_neg, sub_neg_eq_add, Complex.zero_im] at him
  have := Real.sin_pos_of_mem_Ioo hk
  linarith

private theorem chainEnergy_eq (J k : ℝ) :
    (chainEnergy J k : ℂ) = -(J : ℂ) * (chainWave k 1 + chainWave (-k) 1) := by
  have h : chainWave k 1 + chainWave (-k) 1 = 2 * (Real.cos k : ℂ) := by
    rw [Complex.ofReal_cos, Complex.two_cos, chainWave, chainWave]
    simp
  rw [h, chainEnergy]
  push_cast
  ring

/-- The waves solve the equation where there is no potential. -/
private theorem free_wave (J k : ℝ) (A B : ℂ) (n : ℤ) :
    -(J : ℂ) * ((A * chainWave k (n + 1) + B * chainWave (-k) (n + 1))
        + (A * chainWave k (n - 1) + B * chainWave (-k) (n - 1)))
      = (chainEnergy J k : ℂ) * (A * chainWave k n + B * chainWave (-k) n) := by
  have h1 : ∀ q : ℝ, chainWave q (n - 1) = chainWave q n * chainWave (-q) 1 := fun q => by
    rw [sub_eq_add_neg, chainWave_add, chainWave_neg]
  simp only [chainWave_add, h1, neg_neg, chainEnergy_eq]
  ring

/-! ### Solutions of the recursion -/

/-- A solution that vanishes to the right of the scatterer vanishes everywhere. -/
theorem eq_zero_of_right_eq_zero (hJ : J ≠ 0) {E : ℝ} (hψ : IsChainSolution J ε E ψ) {N : ℤ}
    (h : ∀ n, N ≤ n → ψ n = 0) : ψ = 0 := by
  have key : ∀ m : ℕ, ∀ n, N - m ≤ n → ψ n = 0 := by
    intro m
    induction m with
    | zero => simpa using h
    | succ m ih =>
      intro n hn
      rcases eq_or_lt_of_le hn with hn | hn
      · have he := hψ (n + 1)
        rw [ih (n + 1) (by omega), ih (n + 1 + 1) (by omega), add_sub_cancel_right] at he
        simp only [zero_add, mul_zero, add_zero, neg_mul, neg_eq_zero, mul_eq_zero,
          Complex.ofReal_eq_zero] at he
        exact he.resolve_left hJ
      · exact ih n (by omega)
  funext n
  exact key (N - n).toNat n (by omega)

/-- To the left of the scatterer every solution is a sum of the two waves. -/
private theorem exists_left_amplitudes (hJ : J ≠ 0) (hk : k ∈ Set.Ioo 0 π)
    (hε : ∀ n : ℤ, (M : ℤ) < |n| → ε n = 0) (hψ : IsChainSolution J ε (chainEnergy J k) ψ) :
    ∃ A B : ℂ, ∀ n : ℤ, n ≤ -(M : ℤ) → ψ n = A * chainWave k n + B * chainWave (-k) n := by
  set N : ℤ := -(M : ℤ) with hN
  have hd := chainWave_one_sub_ne hk
  set p : ℂ := ψ N
  set q : ℂ := ψ (N - 1)
  -- the amplitudes follow from the values at two neighbouring sites
  set a : ℂ := (p * chainWave k 1 - q) / (chainWave k 1 - chainWave (-k) 1) with ha
  set b : ℂ := (q - p * chainWave (-k) 1) / (chainWave k 1 - chainWave (-k) 1) with hb
  refine ⟨a * chainWave (-k) N, b * chainWave k N, ?_⟩
  have h1 : chainWave k 1 * chainWave (-k) 1 = 1 := by
    rw [chainWave_neg, ← chainWave_add, add_neg_cancel, chainWave_zero]
  have hinv : ∀ (q' : ℝ) (n : ℤ), chainWave q' n * chainWave (-q') n = 1 := fun q' n => by
    rw [chainWave_neg, ← chainWave_add, add_neg_cancel, chainWave_zero]
  set w : ℤ → ℂ := fun n => a * chainWave (-k) N * chainWave k n
    + b * chainWave k N * chainWave (-k) n with hw
  have hwN : w N = p := by
    have h2 := hinv k N
    have hab : a + b = p := by
      rw [ha, hb, ← add_div, div_eq_iff hd]
      ring
    simp only [hw]
    linear_combination (a + b) * h2 + hab
  have hwN1 : w (N - 1) = q := by
    have h2 := hinv k N
    have h3 : ∀ q' : ℝ, chainWave q' (N - 1) = chainWave q' N * chainWave (-q') 1 := fun q' => by
      rw [sub_eq_add_neg, chainWave_add, chainWave_neg]
    have hab : a * chainWave (-k) 1 + b * chainWave k 1 = q := by
      rw [ha, hb, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
      ring
    simp only [hw, h3, neg_neg]
    linear_combination (a * chainWave (-k) 1 + b * chainWave k 1) * h2 + hab
  have key : ∀ m : ℕ, ψ (N - m) = w (N - m) ∧ ψ (N - m - 1) = w (N - m - 1) := by
    intro m
    induction m with
    | zero => simpa using ⟨hwN.symm, hwN1.symm⟩
    | succ m ih =>
      have hstep : N - ((m + 1 : ℕ) : ℤ) = N - m - 1 := by push_cast; ring
      rw [hstep]
      refine ⟨ih.2, ?_⟩
      have hε0 : ε (N - m - 1) = 0 := hε _ (by
        have h : N - (m : ℤ) - 1 < 0 := by omega
        rw [abs_of_neg h]
        omega)
      have he := hψ (N - m - 1)
      have hf := free_wave J k (a * chainWave (-k) N) (b * chainWave k N) (N - m - 1)
      rw [sub_add_cancel, ih.1, ih.2, hε0, Complex.ofReal_zero, zero_mul, add_zero] at he
      rw [sub_add_cancel] at hf
      have hJ' : -(J : ℂ) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hJ)
      have h := he.trans hf.symm
      exact add_left_cancel (mul_left_cancel₀ hJ' h)
  intro n hn
  have h := (key (N - n).toNat).1
  have e : N - ((N - n).toNat : ℤ) = n := by omega
  rwa [e] at h

/-- There is a solution with any given waves on the right. -/
private theorem exists_of_right_amplitudes (hJ : J ≠ 0) (hk : k ∈ Set.Ioo 0 π)
    (hε : ∀ n : ℤ, (M : ℤ) < |n| → ε n = 0) (C D : ℂ) :
    ∃ (ψ : ℤ → ℂ) (A B : ℂ), IsChainSolution J ε (chainEnergy J k) ψ ∧
      HasAmplitudes k M ψ A B C D := by
  set E := chainEnergy J k with hE
  set w : ℤ → ℂ := fun n => C * chainWave k n + D * chainWave (-k) n with hw
  -- recursion towards the left, starting at the right edge of the scatterer
  set g : ℕ → ℂ × ℂ := fun m => Nat.rec (motive := fun _ => ℂ × ℂ) (w M, w (M + 1))
    (fun m p => (((ε ((M : ℤ) - m) : ℂ) - E) / J * p.1 - p.2, p.1)) m with hg
  set ψ : ℤ → ℂ := fun n => if (M : ℤ) ≤ n then w n else (g ((M : ℤ) - n).toNat).1 with hψ
  have hright : ∀ n : ℤ, (M : ℤ) ≤ n → ψ n = w n := fun n hn => ite_eq_left hn
  have hval : ∀ m : ℕ, ψ ((M : ℤ) - m) = (g m).1 ∧ ψ ((M : ℤ) - m + 1) = (g m).2 := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, sub_zero]
      exact ⟨hright _ le_rfl, hright _ (by omega)⟩
    | succ m ih =>
      have hstep : (M : ℤ) - ((m + 1 : ℕ) : ℤ) = M - m - 1 := by push_cast; ring
      rw [hstep, sub_add_cancel]
      refine ⟨?_, ih.1⟩
      have hlt : ¬ (M : ℤ) ≤ M - m - 1 := by omega
      have e : ((M : ℤ) - (M - m - 1)).toNat = m + 1 := by omega
      simp only [hψ, ite_eq_right hlt, e]
  have hsol : IsChainSolution J ε E ψ := by
    intro n
    have hJ' : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hJ
    by_cases hn : (M : ℤ) < n
    · have hε0 : ε n = 0 := hε n (by rw [abs_of_pos (by omega)]; exact hn)
      rw [hright n hn.le, hright (n + 1) (by omega), hright (n - 1) (by omega), hε0,
        Complex.ofReal_zero, zero_mul, add_zero]
      exact free_wave J k C D n
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = M - m := ⟨((M : ℤ) - n).toNat, by omega⟩
      have h1 := (hval (m + 1)).1
      have hstep : (M : ℤ) - ((m + 1 : ℕ) : ℤ) = M - m - 1 := by push_cast; ring
      rw [hstep] at h1
      have h2 : (g (m + 1)).1
          = ((ε ((M : ℤ) - m) : ℂ) - E) / J * (g m).1 - (g m).2 := rfl
      rw [h1, h2, (hval m).1, (hval m).2]
      field_simp
      ring
  obtain ⟨A, B, hAB⟩ := exists_left_amplitudes hJ hk hε hsol
  exact ⟨ψ, A, B, hsol, hAB, hright⟩

/-! ### Conservation of current -/

/-- The **Wronskian** of two solutions does not depend on the site. -/
private theorem wronskian_const (hJ : J ≠ 0) {E : ℝ} (hψ : IsChainSolution J ε E ψ)
    (hφ : IsChainSolution J ε E φ) (m n : ℤ) :
    ψ m * φ (m + 1) - ψ (m + 1) * φ m = ψ n * φ (n + 1) - ψ (n + 1) * φ n := by
  have hJ' : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hJ
  have hstep : ∀ n : ℤ, ψ (n + 1) * φ (n + 1 + 1) - ψ (n + 1 + 1) * φ (n + 1)
      = ψ n * φ (n + 1) - ψ (n + 1) * φ n := by
    intro n
    have h1 := hψ (n + 1)
    have h2 := hφ (n + 1)
    rw [add_sub_cancel_right] at h1 h2
    refine mul_left_cancel₀ hJ' ?_
    linear_combination φ (n + 1) * h1 - ψ (n + 1) * h2
  have h : Function.Periodic (fun n => ψ n * φ (n + 1) - ψ (n + 1) * φ n) 1 := hstep
  have h0 : ∀ n : ℤ, ψ n * φ (n + 1) - ψ (n + 1) * φ n = ψ 0 * φ (0 + 1) - ψ (0 + 1) * φ 0 := by
    intro n
    simpa using h.int_mul_eq n
  rw [h0 m, h0 n]

/-- The current through the left side equals that through the right side: a bilinear identity of
the amplitudes of two solutions. -/
theorem amplitudes_wronskian (hJ : J ≠ 0) (hk : k ∈ Set.Ioo 0 π) {E : ℝ}
    (hψ : IsChainSolution J ε E ψ) (hφ : IsChainSolution J ε E φ) {A' B' C' D' : ℂ}
    (h : HasAmplitudes k M ψ A B C D) (h' : HasAmplitudes k M φ A' B' C' D') :
    A * B' - B * A' = C * D' - D * C' := by
  have key : ∀ (a b a' b' : ℂ) (n : ℤ),
      (a * chainWave k n + b * chainWave (-k) n)
          * (a' * chainWave k (n + 1) + b' * chainWave (-k) (n + 1))
        - (a * chainWave k (n + 1) + b * chainWave (-k) (n + 1))
          * (a' * chainWave k n + b' * chainWave (-k) n)
      = -((a * b' - b * a') * (chainWave k 1 - chainWave (-k) 1)) := by
    intro a b a' b' n
    have h1 : chainWave k n * chainWave (-k) n = 1 := by
      rw [chainWave_neg, ← chainWave_add, add_neg_cancel, chainWave_zero]
    simp only [chainWave_add]
    linear_combination (-((a * b' - b * a') * (chainWave k 1 - chainWave (-k) 1))) * h1
  have hw := wronskian_const hJ hψ hφ (-(M : ℤ) - 1) M
  rw [h.left _ (by omega), h.left _ (by omega), h'.left _ (by omega), h'.left _ (by omega),
    h.right _ le_rfl, h.right _ (by omega), h'.right _ le_rfl, h'.right _ (by omega),
    key, key, neg_inj] at hw
  exact mul_right_cancel₀ (chainWave_one_sub_ne hk) hw

/-- The complex conjugate of a solution is a solution, with the waves exchanged. -/
theorem conj_solution {E : ℝ} (hψ : IsChainSolution J ε E ψ) (h : HasAmplitudes k M ψ A B C D) :
    IsChainSolution J ε E (fun n => conj (ψ n)) ∧
      HasAmplitudes k M (fun n => conj (ψ n)) (conj B) (conj A) (conj D) (conj C) := by
  refine ⟨fun n => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · have := congrArg conj (hψ n)
    simpa only [map_add, map_mul, map_neg, Complex.conj_ofReal] using this
  · rw [h.left n hn]
    simp only [map_add, map_mul, conj_chainWave, neg_neg]
    ring
  · rw [h.right n hn]
    simp only [map_add, map_mul, conj_chainWave, neg_neg]
    ring

/-- **Conservation of the current**: `|A|² - |B|² = |C|² - |D|²`. -/
theorem normSq_sub_eq_of_hasAmplitudes (hJ : J ≠ 0) (hk : k ∈ Set.Ioo 0 π) {E : ℝ}
    (hψ : IsChainSolution J ε E ψ) (h : HasAmplitudes k M ψ A B C D) :
    Complex.normSq A - Complex.normSq B = Complex.normSq C - Complex.normSq D := by
  have hc := conj_solution hψ h
  have hw := amplitudes_wronskian hJ hk hψ hc.1 h hc.2
  rw [Complex.mul_conj, Complex.mul_conj, Complex.mul_conj, Complex.mul_conj] at hw
  exact_mod_cast hw

/-! ### The scattering matrix -/

/-- The equation on the reflected chain. -/
private theorem reflect {E : ℝ} (hψ : IsChainSolution J ε E ψ) (h : HasAmplitudes k M ψ A B C D) :
    IsChainSolution J (fun n => ε (-n)) E (fun n => ψ (-n)) ∧
      HasAmplitudes k M (fun n => ψ (-n)) D C B A := by
  refine ⟨fun n => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · have he := hψ (-n)
    have e1 : -(n + 1) = -n - 1 := by ring
    have e2 : -(n - 1) = -n + 1 := by ring
    simp only [e1, e2]
    linear_combination he
  · rw [h.right _ (by omega), chainWave_neg, chainWave_neg, neg_neg]
    ring
  · rw [h.left _ (by omega), chainWave_neg, chainWave_neg, neg_neg]
    ring

/-- **A scattering solution from the left exists.** -/
theorem exists_isLeftScattering (hJ : J ≠ 0) (hk : k ∈ Set.Ioo 0 π)
    (hε : ∀ n : ℤ, (M : ℤ) < |n| → ε n = 0) :
    ∃ (ψ : ℤ → ℂ) (r t : ℂ), IsLeftScattering J ε k M ψ r t := by
  obtain ⟨u, A, B, hu, hamp⟩ := exists_of_right_amplitudes hJ hk hε 1 0
  have hflux := normSq_sub_eq_of_hasAmplitudes hJ hk hu hamp
  rw [Complex.normSq_one, Complex.normSq_zero, sub_zero] at hflux
  have hA : A ≠ 0 := by
    intro h
    rw [h, Complex.normSq_zero, zero_sub] at hflux
    linarith [Complex.normSq_nonneg B]
  refine ⟨fun n => A⁻¹ * u n, A⁻¹ * B, A⁻¹, fun n => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · linear_combination A⁻¹ * hu n
  · rw [hamp.left n hn, mul_add, inv_mul_cancel_left₀ hA, one_mul, ← mul_assoc]
  · rw [hamp.right n hn]
    ring

/-- **A scattering solution from the right exists.** -/
theorem exists_isRightScattering (hJ : J ≠ 0) (hk : k ∈ Set.Ioo 0 π)
    (hε : ∀ n : ℤ, (M : ℤ) < |n| → ε n = 0) :
    ∃ (ψ : ℤ → ℂ) (r' t' : ℂ), IsRightScattering J ε k M ψ r' t' := by
  obtain ⟨ψ, r, t, hψ, hamp⟩ := exists_isLeftScattering (ε := fun n => ε (-n)) hJ hk
    fun n hn => hε (-n) (by rwa [abs_neg])
  have h := reflect hψ hamp
  simp only [neg_neg] at h
  exact ⟨fun n => ψ (-n), r, t, h⟩

private theorem solution_sub {E : ℝ} (hψ : IsChainSolution J ε E ψ)
    (hφ : IsChainSolution J ε E φ) : IsChainSolution J ε E (ψ - φ) := fun n => by
  simp only [Pi.sub_apply]
  linear_combination hψ n - hφ n

/-- **The scattering solution from the left is unique**, with its amplitudes. -/
theorem isLeftScattering_unique (hJ : J ≠ 0) (hk : k ∈ Set.Ioo 0 π) {r₂ t₂ : ℂ}
    (h : IsLeftScattering J ε k M ψ r t) (h₂ : IsLeftScattering J ε k M φ r₂ t₂) :
    ψ = φ ∧ r = r₂ ∧ t = t₂ := by
  have hsol := solution_sub h.1 h₂.1
  have hamp : HasAmplitudes k M (ψ - φ) 0 (r - r₂) (t - t₂) 0 := by
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · rw [Pi.sub_apply, h.2.left n hn, h₂.2.left n hn]
      ring
    · rw [Pi.sub_apply, h.2.right n hn, h₂.2.right n hn]
      ring
  have hflux := normSq_sub_eq_of_hasAmplitudes hJ hk hsol hamp
  rw [Complex.normSq_zero, zero_sub, sub_zero] at hflux
  have hr : r - r₂ = 0 := Complex.normSq_eq_zero.1
    (by linarith [Complex.normSq_nonneg (r - r₂), Complex.normSq_nonneg (t - t₂)])
  have ht : t - t₂ = 0 := Complex.normSq_eq_zero.1
    (by linarith [Complex.normSq_nonneg (r - r₂), Complex.normSq_nonneg (t - t₂)])
  have h0 : ψ - φ = 0 := eq_zero_of_right_eq_zero hJ hsol (N := M) fun n hn => by
    rw [hamp.right n hn, ht, zero_mul, zero_mul, add_zero]
  exact ⟨sub_eq_zero.1 h0, sub_eq_zero.1 hr, sub_eq_zero.1 ht⟩

/-- **The scattering solution from the right is unique**, with its amplitudes. -/
theorem isRightScattering_unique (hJ : J ≠ 0) (hk : k ∈ Set.Ioo 0 π) {r₂ t₂ : ℂ}
    (h : IsRightScattering J ε k M ψ r' t') (h₂ : IsRightScattering J ε k M φ r₂ t₂) :
    ψ = φ ∧ r' = r₂ ∧ t' = t₂ := by
  have h1 := reflect h.1 h.2
  have h2 := reflect h₂.1 h₂.2
  obtain ⟨hf, hr, ht⟩ := isLeftScattering_unique (ε := fun n => ε (-n)) hJ hk h1 h2
  refine ⟨funext fun n => ?_, hr, ht⟩
  simpa using congrFun hf (-n)

/-- **Reflection and transmission add up to one**: `|r|² + |t|² = 1`. -/
theorem normSq_add_normSq_of_isLeftScattering (hJ : J ≠ 0) (hk : k ∈ Set.Ioo 0 π)
    (h : IsLeftScattering J ε k M ψ r t) : Complex.normSq r + Complex.normSq t = 1 := by
  have hflux := normSq_sub_eq_of_hasAmplitudes hJ hk h.1 h.2
  rw [Complex.normSq_one, Complex.normSq_zero, sub_zero] at hflux
  linarith

/-- **The transmission is the same from both sides**: `t = t'`. -/
theorem transmission_eq_of_isScattering (hJ : J ≠ 0) (hk : k ∈ Set.Ioo 0 π)
    (h : IsLeftScattering J ε k M ψ r t) (h' : IsRightScattering J ε k M φ r' t') : t = t' := by
  have hw := amplitudes_wronskian hJ hk h.1 h'.1 h.2 h'.2
  linear_combination -hw

/-- The **scattering matrix** `[[r, t'], [t, r']]`. -/
def chainScatteringMatrix (r t r' t' : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![r, t'; t, r']

/-- **The scattering matrix is unitary.** -/
theorem chainScatteringMatrix_unitary (hJ : J ≠ 0) (hk : k ∈ Set.Ioo 0 π)
    (h : IsLeftScattering J ε k M ψ r t) (h' : IsRightScattering J ε k M φ r' t') :
    (chainScatteringMatrix r t r' t')ᴴ * chainScatteringMatrix r t r' t' = 1 := by
  have h1 := normSq_add_normSq_of_isLeftScattering hJ hk h
  have h2 := normSq_sub_eq_of_hasAmplitudes hJ hk h'.1 h'.2
  rw [Complex.normSq_zero, Complex.normSq_one, zero_sub] at h2
  have hc := conj_solution h.1 h.2
  have h3 := amplitudes_wronskian hJ hk hc.1 h'.1 hc.2 h'.2
  rw [map_one, map_zero, mul_zero, zero_mul, zero_sub] at h3
  have e1 : conj r * r + conj t * t = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast h1
  have e2 : conj t' * t' + conj r' * r' = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]
    exact_mod_cast (show Complex.normSq t' + Complex.normSq r' = 1 by linarith)
  have e3 : conj r * t' + conj t * r' = 0 := by linear_combination h3
  have e4 : conj t' * r + conj r' * t = 0 := by
    have := congrArg conj e3
    simp only [map_add, map_mul, Complex.conj_conj, map_zero] at this
    linear_combination this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chainScatteringMatrix, Matrix.mul_apply, Fin.sum_univ_two, e1, e2, e3, e4]

/-- **The scattering matrix is symmetric.** -/
theorem chainScatteringMatrix_transpose (hJ : J ≠ 0) (hk : k ∈ Set.Ioo 0 π)
    (h : IsLeftScattering J ε k M ψ r t) (h' : IsRightScattering J ε k M φ r' t') :
    (chainScatteringMatrix r t r' t')ᵀ = chainScatteringMatrix r t r' t' := by
  rw [transmission_eq_of_isScattering hJ hk h h']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chainScatteringMatrix]

/-! ### Examples -/

/-- **One impurity** of the energy `v` at the site `0`:
`t (v - 2iJ sin k) = -2iJ sin k`. -/
theorem transmission_one_site {v : ℝ}
    (h : IsLeftScattering J (fun n => if n = 0 then v else 0) k 0 ψ r t) :
    t * ((v : ℂ) - J * (chainWave k 1 - chainWave (-k) 1))
      = -(J * (chainWave k 1 - chainWave (-k) 1)) := by
  have h0 : ψ 0 = t := by
    have := h.2.right 0 (by simp)
    simpa using this
  have h0' : ψ 0 = 1 + r := by
    have := h.2.left 0 (by simp)
    simpa using this
  have h1 : ψ 1 = t * chainWave k 1 := by
    have := h.2.right 1 (by simp)
    simpa using this
  have hm : ψ (-1) = chainWave (-k) 1 + r * chainWave k 1 := by
    have := h.2.left (-1) (by simp)
    rwa [chainWave_neg k (-1), neg_neg, ← chainWave_neg, one_mul] at this
  have he := h.1 0
  simp only [ite_true, zero_add, zero_sub, chainEnergy_eq, h0, h1, hm] at he
  have hr : r = t - 1 := by linear_combination h0.symm.trans h0' |>.symm
  rw [hr] at he
  linear_combination he

/-- **One impurity** transmits with the probability `𝒯 = (2J sin k)² / ((2J sin k)² + v²)`. -/
theorem normSq_transmission_one_site (hJ : J ≠ 0) (hk : k ∈ Set.Ioo 0 π) {v : ℝ}
    (h : IsLeftScattering J (fun n => if n = 0 then v else 0) k 0 ψ r t) :
    Complex.normSq t = (2 * J * Real.sin k) ^ 2 / ((2 * J * Real.sin k) ^ 2 + v ^ 2) := by
  set s : ℝ := 2 * J * Real.sin k with hs
  have hs0 : s ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hJ) (Real.sin_pos_of_mem_Ioo hk).ne'
  have hw : (J : ℂ) * (chainWave k 1 - chainWave (-k) 1) = (s : ℂ) * Complex.I := by
    have h : chainWave k 1 - chainWave (-k) 1 = 2 * (Real.sin k : ℂ) * Complex.I := by
      rw [chainWave, chainWave, Complex.ofReal_sin, Complex.two_sin]
      simp only [Int.cast_one, mul_one, Complex.ofReal_neg]
      linear_combination (Complex.exp (k * Complex.I) - Complex.exp (-(k : ℂ) * Complex.I))
        * Complex.I_mul_I
    rw [h, hs]
    push_cast
    ring
  have he := congrArg Complex.normSq (transmission_one_site h)
  have h1 : Complex.normSq ((v : ℂ) - s * Complex.I) = s ^ 2 + v ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have h2 : Complex.normSq (-((s : ℂ) * Complex.I)) = s ^ 2 := by
    rw [Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one,
      sq]
  rw [hw, Complex.normSq_mul, h1, h2] at he
  have hpos : 0 < s ^ 2 + v ^ 2 :=
    add_pos_of_pos_of_nonneg (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hs0).symm) (sq_nonneg _)
  rw [eq_div_iff hpos.ne']
  exact he

/-- **Without a scatterer** everything is transmitted: `t = 1`. -/
theorem transmission_eq_one_of_free (hJ : J ≠ 0) (hk : k ∈ Set.Ioo 0 π)
    (h : IsLeftScattering J 0 k 0 ψ r t) : t = 1 := by
  have h' : IsLeftScattering J (fun n => if n = 0 then (0 : ℝ) else 0) k 0 ψ r t := by
    have e : (fun n : ℤ => if n = 0 then (0 : ℝ) else 0) = 0 := by
      funext n
      simp
    rwa [e]
  have he := transmission_one_site h'
  rw [Complex.ofReal_zero, zero_sub, mul_neg, neg_inj] at he
  exact (mul_eq_right₀ (mul_ne_zero (Complex.ofReal_ne_zero.2 hJ)
    (chainWave_one_sub_ne hk))).1 he

end PhysicsMath.StatisticalMechanics.QuantumTransport
