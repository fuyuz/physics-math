module

public import PhysicsMath.CondensedMatter.TopologicalChains.EdgeStates
public import PhysicsMath.Mathematics.DecayingRecurrence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Edge states of graphene: the zigzag and the armchair edge

The honeycomb lattice has in each cell `(m, n)` a site `A` and a site `B`; the site `A` of the cell
`(m, n)` is joined to the sites `B` of the cells `(m, n)`, `(m - 1, n)` and `(m, n - 1)`.

* **Zigzag edge** (Fujita and others): keep the half plane `n ≥ 0`. A wave `e^{ikm}` along the edge
  turns the half plane into a chain of Su, Schrieffer and Heeger with the hoppings `1 + e^{-ik}`,
  of modulus `2 |cos (k/2)|`, and `1`. Hence there is a square summable state of energy zero exactly
  if `2 |cos (k/2)| < 1`, that is `2π/3 < |k| ≤ π`: between the projections of the two Dirac
  points. It is unique up to a factor, lives on the sublattice `A` and falls like `(2 cos (k/2))ⁿ`.
* **Armchair edge**: keep the cells `(t + s, t)` with `s ≥ 0`. There is no such state for any
  momentum `k` along the edge.

## Physical assumptions
Non-interacting electrons, one orbital per site, hopping between nearest neighbours with the same
amplitude `1` also at the edge: the Hamiltonian is an input that describes the system.

## Main definitions
- `zigzagA`, `zigzagB`, `armchairA`, `armchairB`: the Schrödinger operator of the two half planes
- `edgeWave k a`: `e^{ikm} a n`

## Main results
- `zigzag_zeroEnergy_iff`: the reduction to a chain
- `exists_zigzag_edgeState_iff`, `two_mul_abs_cos_half_lt_one_iff`
- `zigzag_edgeState_apply`, `norm_zigzag_edgeState`
- `armchair_no_edgeState`

## Not covered
Hopping to second neighbours and potentials at the edge, which give the band a width; ribbons.

## References
- M. Fujita, K. Wakabayashi, K. Nakada, K. Kusakabe, *Peculiar Localized State at Zigzag Graphite
  Edge*, J. Phys. Soc. Jpn. **65**, 1920 (1996)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.GrapheneLayers

open Complex Filter
open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics
open scoped Real ComplexConjugate Topology

/-- The wave `e^{ikm} a n` along an edge. -/
noncomputable def edgeWave (k : ℝ) (a : ℕ → ℂ) (m : ℤ) (n : ℕ) : ℂ := exp (k * m * I) * a n

private theorem exp_shift (k : ℝ) (m j : ℤ) :
    exp (k * ((m + j : ℤ) : ℂ) * I) = exp (k * m * I) * exp (k * j * I) := by
  rw [← Complex.exp_add]
  push_cast
  ring_nf

/-! ### The zigzag edge -/

/-- `(Hψ)_A` of the half plane `n ≥ 0`, as a function of the amplitudes `ψ_B`. -/
def zigzagA (ψ : ℤ → ℕ → ℂ) (m : ℤ) : ℕ → ℂ
  | 0 => ψ m 0 + ψ (m - 1) 0
  | n + 1 => ψ m (n + 1) + ψ (m - 1) (n + 1) + ψ m n

/-- `(Hψ)_B` of the half plane `n ≥ 0`, as a function of the amplitudes `ψ_A`. -/
def zigzagB (ψ : ℤ → ℕ → ℂ) (m : ℤ) (n : ℕ) : ℂ := ψ m n + ψ (m + 1) n + ψ m (n + 1)

/-- The hopping inside a cell of the chain into which the wave `e^{ikm}` turns the half plane. -/
noncomputable def zigzagHopping (k : ℝ) : ℂ := 1 + exp (-(k * I))

private theorem conj_zigzagHopping (k : ℝ) : conj (zigzagHopping k) = 1 + exp (k * I) := by
  rw [zigzagHopping, map_add, map_one, ← exp_conj, map_neg, map_mul, conj_ofReal, conj_I]
  ring_nf

private theorem zigzagA_edgeWave (k : ℝ) (x : ChainSpace) (m : ℤ) (n : ℕ) :
    zigzagA (edgeWave k x.snd) m n = edgeWave k
      (halfHamiltonian (constHopping (zigzagHopping k)) (constHopping 1) x).fst m n := by
  have h : exp (k * ((m - 1 : ℤ) : ℂ) * I) = exp (k * m * I) * exp (-(k * I)) := by
    rw [sub_eq_add_neg, exp_shift]
    push_cast
    ring_nf
  cases n with
  | zero =>
    simp only [zigzagA, edgeWave, halfHamiltonian_apply_A_zero, constHopping_apply, zigzagHopping,
      h]
    ring
  | succ n =>
    simp only [zigzagA, edgeWave, halfHamiltonian_apply_A_succ, constHopping_apply, zigzagHopping,
      h]
    ring

private theorem zigzagB_edgeWave (k : ℝ) (x : ChainSpace) (m : ℤ) (n : ℕ) :
    zigzagB (edgeWave k x.fst) m n = edgeWave k
      (halfHamiltonian (constHopping (zigzagHopping k)) (constHopping 1) x).snd m n := by
  have h : exp (k * ((m + 1 : ℤ) : ℂ) * I) = exp (k * m * I) * exp (k * I) := by
    rw [exp_shift]
    push_cast
    ring_nf
  simp only [zigzagB, edgeWave, halfHamiltonian_apply_B, constHopping_apply, conj_zigzagHopping,
    map_one, h]
  ring

private theorem forall_edgeWave_eq_zero (k : ℝ) (a : ℕ → ℂ) :
    (∀ m n, edgeWave k a m n = 0) ↔ ∀ n, a n = 0 := by
  refine ⟨fun h n => ?_, fun h m n => by rw [edgeWave, h, mul_zero]⟩
  exact (mul_eq_zero.1 (h 0 n)).resolve_left (Complex.exp_ne_zero _)

/-- **The reduction to a chain**: a wave along the zigzag edge has the energy zero exactly if its
transverse amplitudes are a state of energy zero of the chain with the hoppings `1 + e^{-ik}` and
`1`. -/
theorem zigzag_zeroEnergy_iff (k : ℝ) (a b : Seq) :
    ((∀ m n, zigzagA (edgeWave k b) m n = 0) ∧ ∀ m n, zigzagB (edgeWave k a) m n = 0) ↔
      halfHamiltonian (constHopping (zigzagHopping k)) (constHopping 1) (WithLp.toLp 2 (a, b))
        = 0 := by
  set H := halfHamiltonian (constHopping (zigzagHopping k)) (constHopping 1) with hH
  set x : ChainSpace := WithLp.toLp 2 (a, b) with hx
  have hA : ∀ m n, zigzagA (edgeWave k b) m n = edgeWave k (H x).fst m n :=
    zigzagA_edgeWave k x
  have hB : ∀ m n, zigzagB (edgeWave k a) m n = edgeWave k (H x).snd m n :=
    zigzagB_edgeWave k x
  simp only [hA, hB, forall_edgeWave_eq_zero]
  refine ⟨fun h => ?_, fun h => by rw [h]; exact ⟨fun _ => rfl, fun _ => rfl⟩⟩
  exact chainSpace_ext (lp.ext (funext h.1)) (lp.ext (funext h.2))

theorem norm_one_add_exp_mul_I (k : ℝ) : ‖1 + exp (k * I)‖ = 2 * |Real.cos (k / 2)| := by
  have h : 1 + exp (k * I) = exp ((k / 2 : ℝ) * I) * (2 * Real.cos (k / 2) : ℝ) := by
    have e : exp (k * I) = exp ((k / 2 : ℝ) * I) * exp ((k / 2 : ℝ) * I) := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    have c : exp ((k / 2 : ℝ) * I) * exp (-((k / 2 : ℝ) : ℂ) * I) = 1 := by
      rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    rw [ofReal_mul, ofReal_ofNat, ofReal_cos, two_cos, e, mul_add, c, add_comm]
  rw [h, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_two]

private theorem norm_zigzagHopping (k : ℝ) : ‖zigzagHopping k‖ = 2 * |Real.cos (k / 2)| := by
  rw [← RCLike.norm_conj, conj_zigzagHopping, norm_one_add_exp_mul_I]

/-- **The zigzag edge has a state of energy zero** with the momentum `k` along the edge exactly if
`2 |cos (k/2)| < 1`. -/
theorem exists_zigzag_edgeState_iff (k : ℝ) :
    (∃ a b : Seq, (a ≠ 0 ∨ b ≠ 0) ∧ (∀ m n, zigzagA (edgeWave k b) m n = 0)
        ∧ ∀ m n, zigzagB (edgeWave k a) m n = 0) ↔ 2 * |Real.cos (k / 2)| < 1 := by
  rw [← norm_zigzagHopping, ← norm_one (α := ℂ), ← exists_zeroMode_iff one_ne_zero]
  constructor
  · rintro ⟨a, b, h0, h⟩
    refine ⟨_, fun e => ?_, (zigzag_zeroEnergy_iff k a b).1 h⟩
    have ha : a = 0 := congrArg (fun y : ChainSpace => y.fst) e
    have hb : b = 0 := congrArg (fun y : ChainSpace => y.snd) e
    exact h0.elim (absurd ha) (absurd hb)
  · rintro ⟨x, x0, hx⟩
    refine ⟨x.fst, x.snd, ?_, (zigzag_zeroEnergy_iff k x.fst x.snd).2 hx⟩
    by_contra! h
    exact x0 (chainSpace_ext h.1 h.2)

/-- In the zone `(-π, π]` the condition is `2π/3 < |k|`. -/
theorem two_mul_abs_cos_half_lt_one_iff {k : ℝ} (hk : |k| ≤ π) :
    2 * |Real.cos (k / 2)| < 1 ↔ 2 * π / 3 < |k| := by
  have π0 := Real.pi_pos
  have h0 : 0 ≤ |k| / 2 := by positivity
  have h1 : |k| / 2 ≤ π / 2 := by linarith
  have c : Real.cos (k / 2) = Real.cos (|k| / 2) := by
    rw [← Real.cos_abs, abs_div, abs_two]
  have c0 : 0 ≤ Real.cos (|k| / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have key := Real.strictAntiOn_cos.lt_iff_gt (a := |k| / 2) (b := π / 3)
    ⟨h0, by linarith⟩ ⟨by positivity, by linarith⟩
  rw [Real.cos_pi_div_three] at key
  rw [c, abs_of_nonneg c0, show 2 * Real.cos (|k| / 2) < 1 ↔ Real.cos (|k| / 2) < 1 / 2 by
    constructor <;> intro h <;> linarith, key]
  constructor <;> intro h <;> linarith

/-- **The edge state**: it lives on the sublattice `A`, and `a n = a 0 (-(1 + e^{ik}))ⁿ`. So it is
unique up to a factor. -/
theorem zigzag_edgeState_apply {k : ℝ} (hk : 2 * |Real.cos (k / 2)| < 1) {a b : Seq}
    (hA : ∀ m n, zigzagA (edgeWave k b) m n = 0) (hB : ∀ m n, zigzagB (edgeWave k a) m n = 0) :
    b = 0 ∧ ∀ n, a n = a 0 * (-(1 + exp (k * I))) ^ n := by
  have h := (zigzag_zeroEnergy_iff k a b).1 ⟨hA, hB⟩
  have lt : ‖zigzagHopping k‖ < ‖(1 : ℂ)‖ := by rwa [norm_zigzagHopping, norm_one]
  refine ⟨zeroMode_snd lt h, fun n => ?_⟩
  have := zeroMode_apply one_ne_zero h n
  rwa [conj_zigzagHopping, map_one, div_one] at this

/-- The weight of the edge state falls like `(2 cos (k/2))^{2n}`. -/
theorem norm_zigzag_edgeState {k : ℝ} (hk : 2 * |Real.cos (k / 2)| < 1) {a b : Seq}
    (hA : ∀ m n, zigzagA (edgeWave k b) m n = 0) (hB : ∀ m n, zigzagB (edgeWave k a) m n = 0)
    (n : ℕ) : ‖a n‖ = ‖a 0‖ * (2 * |Real.cos (k / 2)|) ^ n := by
  rw [(zigzag_edgeState_apply hk hA hB).2 n, norm_mul, norm_pow, norm_neg, norm_one_add_exp_mul_I]

/-! ### The armchair edge -/

/-- `(Hψ)_A` of the half plane of the cells `(t + s, t)`, `s ≥ 0`, as a function of the
amplitudes `ψ_B` (the first argument is `t`, the second `s`). -/
def armchairA (ψ : ℤ → ℕ → ℂ) (t : ℤ) : ℕ → ℂ
  | 0 => ψ t 0 + ψ (t - 1) 1
  | s + 1 => ψ t (s + 1) + ψ t s + ψ (t - 1) (s + 2)

/-- `(Hψ)_B` of the same half plane, as a function of the amplitudes `ψ_A`. -/
def armchairB (ψ : ℤ → ℕ → ℂ) (t : ℤ) : ℕ → ℂ
  | 0 => ψ t 0 + ψ t 1
  | s + 1 => ψ t (s + 1) + ψ t (s + 2) + ψ (t + 1) s

private theorem tendsto_seq (a : Seq) : Tendsto (a : ℕ → ℂ) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  have := (summable_norm_sq a).tendsto_atTop_zero.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using this

private theorem eq_zero_of_recurrence {p q : ℂ} {x : ℕ → ℂ}
    (h : ∀ n, x (n + 2) = p * x (n + 1) + q * x n) (h0 : x 0 = 0) (h1 : x 1 = 0) (n : ℕ) :
    x n = 0 := by
  have both : x n = 0 ∧ x (n + 1) = 0 := by
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih => exact ⟨ih.2, by rw [h, ih.1, ih.2, mul_zero, mul_zero, add_zero]⟩
  exact both.1

/-- **The armchair edge has no state of energy zero**, for any momentum `k` along the edge. -/
theorem armchair_no_edgeState (k : ℝ) (a b : Seq)
    (hA : ∀ t s, armchairA (edgeWave k b) t s = 0)
    (hB : ∀ t s, armchairB (edgeWave k a) t s = 0) : a = 0 ∧ b = 0 := by
  set w : ℂ := exp (k * I) with hw
  have w0 : w ≠ 0 := Complex.exp_ne_zero _
  have wn : ‖w‖ = 1 := norm_exp_ofReal_mul_I k
  have ep : exp (k * ((1 : ℤ) : ℂ) * I) = w := by
    rw [hw, Int.cast_one, mul_one]
  have em : exp (k * ((-1 : ℤ) : ℂ) * I) = w⁻¹ := by
    rw [hw, ← Complex.exp_neg]
    push_cast
    ring_nf
  have z : exp (k * ((0 : ℤ) : ℂ) * I) = 1 := by simp
  have a1 : a 1 = -a 0 := by
    have h := hB 0 0
    simp only [armchairB, edgeWave, z, one_mul] at h
    linear_combination h
  have arec : ∀ n, a (n + 2) = -1 * a (n + 1) + -w * a n := fun n => by
    have h := hB 0 (n + 1)
    simp only [armchairB, edgeWave, zero_add, z, ep, one_mul] at h
    linear_combination h
  have b1 : b 1 = -w * b 0 := by
    have h := hA 0 0
    simp only [armchairA, edgeWave, zero_sub, z, em, one_mul] at h
    have e : w * (w⁻¹ * b 1) = b 1 := by rw [← mul_assoc, mul_inv_cancel₀ w0, one_mul]
    linear_combination w * h - e
  have brec : ∀ n, b (n + 2) = -w * b (n + 1) + -w * b n := fun n => by
    have h := hA 0 (n + 1)
    simp only [armchairA, edgeWave, zero_sub, z, em, one_mul] at h
    have e : w * (w⁻¹ * b (n + 2)) = b (n + 2) := by
      rw [← mul_assoc, mul_inv_cancel₀ w0, one_mul]
    linear_combination w * h - e
  have q : ‖-w‖ = 1 := by rw [norm_neg, wn]
  have a0 : a 0 = 0 := by
    have h := sq_eq_mul_of_recurrence_of_tendsto_zero q arec (tendsto_seq a)
    rw [arec 0, zero_add, a1] at h
    have : w * a 0 ^ 2 = 0 := by linear_combination h
    exact (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 this).resolve_left w0)
  have b0 : b 0 = 0 := by
    have h := sq_eq_mul_of_recurrence_of_tendsto_zero q brec (tendsto_seq b)
    rw [brec 0, zero_add, b1] at h
    have : w * b 0 ^ 2 = 0 := by linear_combination h
    exact (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 this).resolve_left w0)
  exact ⟨lp.ext (funext (eq_zero_of_recurrence arec a0 (by rw [a1, a0, neg_zero]))),
    lp.ext (funext (eq_zero_of_recurrence brec b0 (by rw [b1, b0, mul_zero])))⟩

end PhysicsMath.CondensedMatter.GrapheneLayers
