module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import PhysicsMath.CondensedMatter.LuttingerLiquid.Liquid

/-!
# The ground state of a pair of modes, and the instability

The two oscillators `b`, `d` of `Liquid.lean` are represented on the functions of their occupation
numbers `(n, m)`. For `|g₂| < v + g₄` the state `√(1 - t²) ∑ tⁿ |n, n⟩` with `t = -V/U` is
normalized and annihilated by `B` and `D`; it is an eigenstate of `H_q` with the energy
`q (u - v - g₄)`. It contains `(K + 1/K - 2)/4` bosons `b`, and its overlap with the ground state
without `g₂` is `4K/(1 + K)²`: for many modes the overlap vanishes.

For `|g₂| > v + g₄` the same states with `t → ∓1` have expectation values of the energy below any
bound: the liquid is unstable.

## Physical assumptions
Those of `Liquid.lean`.

## Main results
- `isTwoModes_number`: the representation
- `hasSum_normSq_squeezedState`, `mixed_annihilation_squeezedState`: the state
- `pairHamiltonian_squeezedState`: it is an eigenstate of `H_q`
- `hasSum_normSq_annihilation_groundState`: `⟨b'b⟩ = (K + 1/K - 2)/4`
- `normSq_groundState_vacuum`, `tendsto_overlap_pow`: the overlap `4K/(1 + K)²`, and its powers
- `hasSum_energy_squeezedState`, `exists_energy_lt_of_unstable`: **no lower bound** for
  `|g₂| > v + g₄`

## Not covered
That `q (u - v - g₄)` is the lowest energy among all states; the adjoints of the operators; the
product state of many modes (only the product of the overlaps is taken).

## References
- D. C. Mattis, E. H. Lieb, *Exact Solution of a Many-Fermion System and Its Associated Boson
  Field*, J. Math. Phys. **6**, 304 (1965)
- F. D. M. Haldane, *'Luttinger liquid theory' of one-dimensional quantum fluids. I*, J. Phys. C
  **14**, 2585 (1981)
-/

@[expose] public section

open Real Filter PhysicsMath.CondensedMatter.Superfluidity
open scoped Topology ComplexConjugate

namespace PhysicsMath.CondensedMatter.LuttingerLiquid

/-- Amplitudes of the states of two oscillators, as functions of the occupation numbers. -/
abbrev TwoModeSpace : Type := ℕ × ℕ → ℂ

/-- The annihilation operator of the first oscillator. -/
noncomputable def lowerFirst : Module.End ℂ TwoModeSpace where
  toFun f p := (√(p.1 + 1) : ℝ) * f (p.1 + 1, p.2)
  map_add' f g := by
    funext p
    simp only [Pi.add_apply, mul_add]
  map_smul' z f := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]

/-- The creation operator of the first oscillator. -/
noncomputable def raiseFirst : Module.End ℂ TwoModeSpace where
  toFun f p := (√p.1 : ℝ) * f (p.1 - 1, p.2)
  map_add' f g := by
    funext p
    simp only [Pi.add_apply, mul_add]
  map_smul' z f := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]

/-- The annihilation operator of the second oscillator. -/
noncomputable def lowerSecond : Module.End ℂ TwoModeSpace where
  toFun f p := (√(p.2 + 1) : ℝ) * f (p.1, p.2 + 1)
  map_add' f g := by
    funext p
    simp only [Pi.add_apply, mul_add]
  map_smul' z f := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]

/-- The creation operator of the second oscillator. -/
noncomputable def raiseSecond : Module.End ℂ TwoModeSpace where
  toFun f p := (√p.2 : ℝ) * f (p.1, p.2 - 1)
  map_add' f g := by
    funext p
    simp only [Pi.add_apply, mul_add]
  map_smul' z f := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]

@[simp]
theorem lowerFirst_apply (f : TwoModeSpace) (p : ℕ × ℕ) :
    lowerFirst f p = (√(p.1 + 1) : ℝ) * f (p.1 + 1, p.2) := rfl

@[simp]
theorem raiseFirst_apply (f : TwoModeSpace) (p : ℕ × ℕ) :
    raiseFirst f p = (√p.1 : ℝ) * f (p.1 - 1, p.2) := rfl

@[simp]
theorem lowerSecond_apply (f : TwoModeSpace) (p : ℕ × ℕ) :
    lowerSecond f p = (√(p.2 + 1) : ℝ) * f (p.1, p.2 + 1) := rfl

@[simp]
theorem raiseSecond_apply (f : TwoModeSpace) (p : ℕ × ℕ) :
    raiseSecond f p = (√p.2 : ℝ) * f (p.1, p.2 - 1) := rfl

private theorem ofReal_sqrt_mul_self {x : ℝ} (hx : 0 ≤ x) : (√x : ℂ) * (√x : ℂ) = x := by
  rw [← Complex.ofReal_mul, mul_self_sqrt hx]

private theorem sqrt_mul_sqrt_shift (n : ℕ) (g : ℕ → ℂ) :
    (√n : ℂ) * ((√((n - 1 : ℕ) + 1 : ℝ) : ℂ) * g (n - 1 + 1)) = n * g n := by
  rcases n with - | n
  · simp
  · rw [Nat.add_sub_cancel, ← Nat.cast_add_one, ← mul_assoc,
      ofReal_sqrt_mul_self (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- The operators satisfy the canonical commutation relations of two modes. -/
theorem isTwoModes_number : IsTwoModes lowerFirst raiseFirst lowerSecond raiseSecond := by
  have h1 : ∀ n : ℕ, (0 : ℝ) ≤ n + 1 := fun n => by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun f => funext fun p => ?_
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self, Pi.sub_apply,
      lowerFirst_apply, raiseFirst_apply, Nat.add_sub_cancel, Nat.cast_add_one]
    rw [← mul_assoc, ofReal_sqrt_mul_self (h1 _),
      sqrt_mul_sqrt_shift p.1 fun k => f (k, p.2)]
    push_cast
    ring
  · refine LinearMap.ext fun f => funext fun p => ?_
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self, Pi.sub_apply,
      lowerSecond_apply, raiseSecond_apply, Nat.add_sub_cancel, Nat.cast_add_one]
    rw [← mul_assoc, ofReal_sqrt_mul_self (h1 _),
      sqrt_mul_sqrt_shift p.2 fun k => f (p.1, k)]
    push_cast
    ring
  all_goals
    refine LinearMap.ext fun f => funext fun p => ?_
    simp only [mul_apply_eq_comp, lowerFirst_apply, raiseFirst_apply, lowerSecond_apply,
      raiseSecond_apply, mul_left_comm]

/-- The state `√(1 - t²) ∑ tⁿ |n, n⟩`, for `|t| < 1`. -/
noncomputable def squeezedState (t : ℝ) : TwoModeSpace := fun p =>
  if p.1 = p.2 then (√(1 - t ^ 2) : ℝ) * (t : ℂ) ^ p.1 else 0

private theorem hasSum_diagonal {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : ℕ × ℕ → α} {s : α} (hf : ∀ p : ℕ × ℕ, p.1 ≠ p.2 → f p = 0)
    (h : HasSum (fun n => f (n, n)) s) : HasSum f s := by
  have hinj : Function.Injective fun n : ℕ => (n, n) := fun a b hab => (Prod.ext_iff.1 hab).1
  refine (hinj.hasSum_iff fun p hp => hf p fun e => hp ⟨p.1, ?_⟩).1 h
  exact Prod.ext rfl e

private theorem sq_lt_one {t : ℝ} (ht : |t| < 1) : ‖t ^ 2‖ < 1 := by
  rw [norm_pow, norm_eq_abs]
  exact pow_lt_one₀ (abs_nonneg t) ht two_ne_zero

private theorem one_sub_sq_pos {t : ℝ} (ht : |t| < 1) : 0 < 1 - t ^ 2 :=
  sub_pos.2 ((sq_lt_one_iff_abs_lt_one t).2 ht)

private theorem normSq_squeezedState_diagonal {t : ℝ} (ht : |t| < 1) (n : ℕ) :
    ‖squeezedState t (n, n)‖ ^ 2 = (1 - t ^ 2) * (t ^ 2) ^ n := by
  rw [squeezedState, ite_eq_left rfl, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    mul_pow, norm_eq_abs, norm_eq_abs, sq_abs, sq_sqrt (one_sub_sq_pos ht).le, ← pow_mul,
    mul_comm n 2, pow_mul, sq_abs]

/-- The state is normalized. -/
theorem hasSum_normSq_squeezedState {t : ℝ} (ht : |t| < 1) :
    HasSum (fun p => ‖squeezedState t p‖ ^ 2) 1 := by
  refine hasSum_diagonal (fun p hp => by simp [squeezedState, hp]) ?_
  simp only [normSq_squeezedState_diagonal ht]
  have h := (hasSum_geometric_of_norm_lt_one (sq_lt_one ht)).mul_left (1 - t ^ 2)
  rwa [mul_inv_cancel₀ (one_sub_sq_pos ht).ne'] at h

/-- `(U b + V d') |t⟩ = 0` and `(U d + V b') |t⟩ = 0` if `U t + V = 0`. -/
theorem mixed_annihilation_squeezedState {U V t : ℝ} (h : U * t + V = 0) :
    (U • lowerFirst + V • raiseSecond : Module.End ℂ TwoModeSpace) (squeezedState t) = 0
      ∧ (U • lowerSecond + V • raiseFirst : Module.End ℂ TwoModeSpace) (squeezedState t) = 0 := by
  have hz : (U : ℂ) * t + V = 0 := by exact_mod_cast h
  constructor
  · funext p
    obtain ⟨n, m⟩ := p
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
      lowerFirst_apply, raiseSecond_apply, squeezedState, Complex.real_smul, Pi.zero_apply]
    by_cases hm : m = n + 1
    · subst hm
      rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.cast_add_one, pow_succ (t : ℂ)]
      linear_combination ((√(n + 1) : ℝ) : ℂ) * ((√(1 - t ^ 2) : ℝ) : ℂ) * (t : ℂ) ^ n * hz
    · rw [ite_eq_right (Ne.symm hm)]
      rcases m with - | m
      · simp
      · rw [ite_eq_right (by omega), mul_zero, mul_zero, mul_zero, mul_zero, add_zero]
  · funext p
    obtain ⟨n, m⟩ := p
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
      lowerSecond_apply, raiseFirst_apply, squeezedState, Complex.real_smul, Pi.zero_apply]
    by_cases hn : n = m + 1
    · subst hn
      rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.cast_add_one, Nat.add_sub_cancel,
          pow_succ (t : ℂ)]
      linear_combination ((√(m + 1) : ℝ) : ℂ) * ((√(1 - t ^ 2) : ℝ) : ℂ) * (t : ℂ) ^ m * hz
    · rw [ite_eq_right hn]
      rcases n with - | n
      · simp
      · rw [ite_eq_right (by omega), mul_zero, mul_zero, mul_zero, mul_zero, add_zero]

/-! ### The ground state -/

variable {v g₄ g₂ q : ℝ}

/-- The ground state of `H_q`: `t = -V/U`. -/
noncomputable def groundState (v g₄ g₂ : ℝ) : TwoModeSpace :=
  squeezedState (-(mixingV v g₄ g₂ / mixingU v g₄ g₂))

private theorem mixingU_facts (hg : |g₂| < v + g₄) :
    mixingU v g₄ g₂ ≠ 0 ∧
      |(-(mixingV v g₄ g₂ / mixingU v g₄ g₂))| < 1 ∧
      1 - (-(mixingV v g₄ g₂ / mixingU v g₄ g₂)) ^ 2 = (mixingU v g₄ g₂ ^ 2)⁻¹ := by
  have h := sq_mixingU_sub_sq_mixingV hg
  have hU : mixingU v g₄ g₂ ≠ 0 := fun h0 => by
    rw [h0] at h
    nlinarith [sq_nonneg (mixingV v g₄ g₂)]
  have e : 1 - (-(mixingV v g₄ g₂ / mixingU v g₄ g₂)) ^ 2 = (mixingU v g₄ g₂ ^ 2)⁻¹ := by
    field_simp
    linear_combination h
  refine ⟨hU, (sq_lt_one_iff_abs_lt_one _).1 (sub_pos.1 ?_), e⟩
  rw [e]
  positivity

/-- **The ground state is an eigenstate**: `H_q ψ = q (u - v - g₄) ψ`. -/
theorem pairHamiltonian_squeezedState (hg : |g₂| < v + g₄) :
    pairHamiltonian v g₄ g₂ q lowerFirst raiseFirst lowerSecond raiseSecond (groundState v g₄ g₂)
      = (q * (luttingerVelocity v g₄ g₂ - (v + g₄))) • groundState v g₄ g₂ := by
  obtain ⟨hU, -, -⟩ := mixingU_facts hg
  have h := mixed_annihilation_squeezedState (U := mixingU v g₄ g₂) (V := mixingV v g₄ g₂)
    (t := -(mixingV v g₄ g₂ / mixingU v g₄ g₂)) (by field_simp; ring)
  rw [pairHamiltonian_eq_diagonal isTwoModes_number hg, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    groundState, h.1, h.2, map_zero, map_zero, add_zero, smul_zero, zero_add,
    Module.algebraMap_end_apply]

/-- **The ground state contains `(K + 1/K - 2)/4` bosons** `b`: `‖b ψ‖² = ⟨ψ, b'b ψ⟩`. -/
theorem hasSum_normSq_annihilation_groundState (hg : |g₂| < v + g₄) :
    HasSum (fun p => ‖lowerFirst (groundState v g₄ g₂) p‖ ^ 2)
      ((luttingerK v g₄ g₂ + (luttingerK v g₄ g₂)⁻¹ - 2) / 4) := by
  obtain ⟨hU, ht, he⟩ := mixingU_facts hg
  have hval : (luttingerK v g₄ g₂ + (luttingerK v g₄ g₂)⁻¹ - 2) / 4
      = mixingV v g₄ g₂ ^ 2 := by
    have h1 := sq_mixingU_add_sq_mixingV hg
    have h2 := sq_mixingU_sub_sq_mixingV hg
    rw [div_luttingerVelocity_eq hg] at h1
    linear_combination (-1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h2
  set t := -(mixingV v g₄ g₂ / mixingU v g₄ g₂) with htdef
  have htV : t ^ 2 / (1 - t ^ 2) = mixingV v g₄ g₂ ^ 2 := by
    rw [he, htdef]
    field_simp
  rw [hval, ← htV]
  -- the amplitudes of `b ψ` lie on `(n, n + 1)`
  have hinj : Function.Injective fun n : ℕ => (n, n + 1) := fun a b hab => (Prod.ext_iff.1 hab).1
  refine (hinj.hasSum_iff fun p hp => ?_).1 ?_
  · have h : p.1 + 1 ≠ p.2 := fun h => hp ⟨p.1, Prod.ext rfl h⟩
    simp [groundState, squeezedState, h]
  have h := ((hasSum_coe_mul_geometric_of_norm_lt_one (sq_lt_one ht)).add
    (hasSum_geometric_of_norm_lt_one (sq_lt_one ht))).mul_left (t ^ 2 * (1 - t ^ 2))
  have hs := (one_sub_sq_pos ht).ne'
  have ev : t ^ 2 * (1 - t ^ 2) * (t ^ 2 / (1 - t ^ 2) ^ 2 + (1 - t ^ 2)⁻¹)
      = t ^ 2 / (1 - t ^ 2) := by
    field_simp
    ring
  rw [ev] at h
  refine h.congr_fun fun n => ?_
  have e : lowerFirst (groundState v g₄ g₂) (n, n + 1)
      = (√(n + 1) : ℝ) * squeezedState t (n + 1, n + 1) := rfl
  rw [Function.comp_apply, e, norm_mul, mul_pow, normSq_squeezedState_diagonal ht,
    Complex.norm_real, norm_eq_abs, sq_abs, sq_sqrt (by positivity)]
  ring

/-- **The overlap with the ground state without `g₂`** (the state without bosons):
`|⟨0|ψ⟩|² = 4K/(1 + K)²`. -/
theorem normSq_groundState_vacuum (hg : |g₂| < v + g₄) :
    ‖groundState v g₄ g₂ (0, 0)‖ ^ 2
      = 4 * luttingerK v g₄ g₂ / (1 + luttingerK v g₄ g₂) ^ 2 := by
  obtain ⟨hU, ht, he⟩ := mixingU_facts hg
  have hK := luttingerK_pos hg
  have hsum : mixingU v g₄ g₂ ^ 2 = (1 + luttingerK v g₄ g₂) ^ 2 / (4 * luttingerK v g₄ g₂) := by
    have h1 := sq_mixingU_add_sq_mixingV hg
    have h2 := sq_mixingU_sub_sq_mixingV hg
    rw [div_luttingerVelocity_eq hg] at h1
    have e : (1 + luttingerK v g₄ g₂) ^ 2 / (4 * luttingerK v g₄ g₂)
        = ((luttingerK v g₄ g₂ + (luttingerK v g₄ g₂)⁻¹) / 2 + 1) / 2 := by
      field_simp
      ring
    rw [e]
    linear_combination (1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h2
  rw [groundState, normSq_squeezedState_diagonal ht, pow_zero, mul_one, he, hsum, inv_div]

/-- **For many modes with the same `K ≠ 1` the overlap vanishes**:
`(4K/(1 + K)²)^M → 0`. -/
theorem tendsto_overlap_pow {K : ℝ} (hK : 0 < K) (h1 : K ≠ 1) :
    Tendsto (fun M : ℕ => (4 * K / (1 + K) ^ 2) ^ M) atTop (𝓝 0) := by
  refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
  rw [div_lt_one (by positivity)]
  have h : 0 < (1 - K) ^ 2 := by
    have : 1 - K ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    positivity
  nlinarith

/-! ### The instability -/

/-- The expectation value of `H_q` in the state `|t⟩` is `q (2(v + g₄)t² + 2 g₂ t)/(1 - t²)`. -/
theorem hasSum_energy_squeezedState {t : ℝ} (ht : |t| < 1) :
    HasSum (fun p => conj (squeezedState t p)
        * pairHamiltonian v g₄ g₂ q lowerFirst raiseFirst lowerSecond raiseSecond
          (squeezedState t) p)
      ((q * (2 * (v + g₄) * t ^ 2 + 2 * g₂ * t) / (1 - t ^ 2) : ℝ) : ℂ) := by
  refine hasSum_diagonal (fun p hp => by simp [squeezedState, hp]) ?_
  have hs := one_sub_sq_pos ht
  have hr := hasSum_coe_mul_geometric_of_norm_lt_one (sq_lt_one ht)
  have hg := hasSum_geometric_of_norm_lt_one (sq_lt_one ht)
  -- the diagonal terms
  have hterm : ∀ n : ℕ, conj (squeezedState t (n, n))
      * pairHamiltonian v g₄ g₂ q lowerFirst raiseFirst lowerSecond raiseSecond
          (squeezedState t) (n, n)
      = ((q * (1 - t ^ 2) * (2 * (v + g₄) * ((n : ℝ) * (t ^ 2) ^ n)
          + g₂ * t * ((n : ℝ) * (t ^ 2) ^ n + (t ^ 2) ^ n)) : ℝ) : ℂ)
        + ((q * (1 - t ^ 2) * g₂ : ℝ) : ℂ)
          * (conj ((t : ℂ) ^ n) * ((n : ℂ) * (t : ℂ) ^ (n - 1))) := by
    intro n
    have hH : pairHamiltonian v g₄ g₂ q lowerFirst raiseFirst lowerSecond raiseSecond
          (squeezedState t) (n, n)
        = (q : ℂ) * (((v + g₄ : ℝ) : ℂ) * (2 * n * squeezedState t (n, n))
          + (g₂ : ℂ) * ((n : ℂ) * squeezedState t (n - 1, n - 1)
            + ((n : ℂ) + 1) * squeezedState t (n + 1, n + 1))) := by
      have h1 : (0 : ℝ) ≤ n + 1 := by positivity
      have e1 : (√n : ℂ) * ((√(((n - 1 : ℕ) : ℝ) + 1) : ℂ)
          * squeezedState t (n - 1 + 1, n)) = n * squeezedState t (n, n) :=
        sqrt_mul_sqrt_shift n fun k => squeezedState t (k, n)
      have e2 : (√n : ℂ) * ((√(((n - 1 : ℕ) : ℝ) + 1) : ℂ)
          * squeezedState t (n, n - 1 + 1)) = n * squeezedState t (n, n) :=
        sqrt_mul_sqrt_shift n fun k => squeezedState t (n, k)
      have e3 : (√n : ℂ) * ((√n : ℂ) * squeezedState t (n - 1, n - 1))
          = n * squeezedState t (n - 1, n - 1) := by
        rw [← mul_assoc, ofReal_sqrt_mul_self (Nat.cast_nonneg n), Complex.ofReal_natCast]
      have e4 : (√(n + 1) : ℂ) * ((√(n + 1) : ℂ) * squeezedState t (n + 1, n + 1))
          = ((n : ℂ) + 1) * squeezedState t (n + 1, n + 1) := by
        rw [← mul_assoc, ofReal_sqrt_mul_self h1]
        push_cast
        ring
      simp only [pairHamiltonian, LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp,
        Pi.smul_apply, Pi.add_apply, Complex.real_smul, lowerFirst_apply, raiseFirst_apply,
        lowerSecond_apply, raiseSecond_apply, e1, e2, e3, e4]
      ring
    rw [hH]
    simp only [squeezedState, ite_eq_left, map_mul, map_pow, Complex.conj_ofReal]
    have hsq : ((√(1 - t ^ 2) : ℝ) : ℂ) * (√(1 - t ^ 2) : ℝ) = 1 - (t : ℂ) ^ 2 := by
      rw [ofReal_sqrt_mul_self hs.le]
      push_cast
      ring
    have hp : ((t : ℂ) ^ 2) ^ n = (t : ℂ) ^ n * (t : ℂ) ^ n := by
      rw [← pow_mul, two_mul, pow_add]
    push_cast
    rw [hp, pow_succ (t : ℂ) n]
    linear_combination ((q : ℂ) * (t : ℂ) ^ n * (((v : ℂ) + g₄) * (2 * n * (t : ℂ) ^ n)
      + (g₂ : ℂ) * ((n : ℂ) * (t : ℂ) ^ (n - 1)
        + ((n : ℂ) + 1) * ((t : ℂ) ^ n * t)))) * hsq
  have hshift : ∀ n : ℕ, (t : ℂ) ^ n * ((n : ℂ) * (t : ℂ) ^ (n - 1))
      = (t : ℂ)⁻¹ * ((n : ℂ) * ((t : ℂ) ^ 2) ^ n) ∨ t = 0 := by
    intro n
    rcases eq_or_ne t 0 with h0 | h0
    · exact Or.inr h0
    have h0' : (t : ℂ) ≠ 0 := by exact_mod_cast h0
    refine Or.inl ?_
    rcases n with - | n
    · simp
    · rw [Nat.add_sub_cancel, eq_inv_mul_iff_mul_eq₀ h0']
      ring
  have h2 : HasSum (fun n : ℕ => (t : ℂ) ^ n * ((n : ℂ) * (t : ℂ) ^ (n - 1)))
      ((t / (1 - t ^ 2) ^ 2 : ℝ) : ℂ) := by
    rcases eq_or_ne t 0 with h0 | h0
    · subst h0
      have hz : (fun n : ℕ => ((0 : ℝ) : ℂ) ^ n * ((n : ℂ) * ((0 : ℝ) : ℂ) ^ (n - 1))) = 0 := by
        funext n
        rcases n with - | n <;> simp
      rw [hz, zero_div, Complex.ofReal_zero]
      exact hasSum_zero
    have h3 := (Complex.hasSum_ofReal.2 hr).mul_left ((t : ℂ)⁻¹)
    have ev2 : (t : ℂ)⁻¹ * ((t ^ 2 / (1 - t ^ 2) ^ 2 : ℝ) : ℂ)
        = ((t / (1 - t ^ 2) ^ 2 : ℝ) : ℂ) := by
      have h0' : (t : ℂ) ≠ 0 := by exact_mod_cast h0
      push_cast
      field_simp
    rw [ev2] at h3
    refine h3.congr_fun fun n => ?_
    rw [(hshift n).resolve_right h0]
    push_cast
    ring
  have h1 := Complex.hasSum_ofReal.2 (((hr.mul_left (2 * (v + g₄))).add
    ((hr.add hg).mul_left (g₂ * t))).mul_left (q * (1 - t ^ 2)))
  have h4 := h1.add (h2.mul_left ((q * (1 - t ^ 2) * g₂ : ℝ) : ℂ))
  have ev3 : q * (1 - t ^ 2) * (2 * (v + g₄) * (t ^ 2 / (1 - t ^ 2) ^ 2)
        + g₂ * t * (t ^ 2 / (1 - t ^ 2) ^ 2 + (1 - t ^ 2)⁻¹))
        + q * (1 - t ^ 2) * g₂ * (t / (1 - t ^ 2) ^ 2)
      = q * (2 * (v + g₄) * t ^ 2 + 2 * g₂ * t) / (1 - t ^ 2) := by
    have := hs.ne'
    field_simp
    ring
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ev3] at h4
  refine h4.congr_fun fun n => ?_
  rw [hterm n, map_pow, Complex.conj_ofReal]

/-- **For `|g₂| > v + g₄` the energy has no lower bound**: there are normalized states `|t⟩` whose
expectation value of `H_q`, given by `hasSum_energy_squeezedState`, is below any number. -/
theorem exists_energy_lt_of_unstable (hq : 0 < q) (hg : v + g₄ < |g₂|) (E : ℝ) :
    ∃ t : ℝ, |t| < 1 ∧ q * (2 * (v + g₄) * t ^ 2 + 2 * g₂ * t) / (1 - t ^ 2) < E := by
  set σ : ℝ := if 0 ≤ g₂ then 1 else -1 with hσ
  have hσ2 : σ ^ 2 = 1 := by
    rw [hσ]
    split_ifs <;> norm_num
  have hσg : g₂ * σ = |g₂| := by
    rw [hσ]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (not_le.1 h)]
  have hlim : Tendsto (fun s : ℝ => q * (2 * (v + g₄) * s ^ 2 - 2 * |g₂| * s) * (1 - s ^ 2)⁻¹)
      (𝓝[<] 1) atBot := by
    have hnum : Tendsto (fun s : ℝ => q * (2 * (v + g₄) * s ^ 2 - 2 * |g₂| * s)) (𝓝[<] 1)
        (𝓝 (q * (2 * (v + g₄) * 1 ^ 2 - 2 * |g₂| * 1))) :=
      (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
    refine hnum.neg_mul_atTop (mul_neg_of_pos_of_neg hq (by linarith))
      (Tendsto.inv_tendsto_nhdsGT_zero ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Tendsto (fun s : ℝ => 1 - s ^ 2) (𝓝[<] 1) (𝓝 (1 - 1 ^ 2)) :=
        (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
      simpa using h
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
      exact sub_pos.2 (pow_lt_one₀ hs.1.le hs.2 two_ne_zero)
  obtain ⟨s, hsE, hs⟩ := ((hlim.eventually_lt_atBot E).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  have habs : |(-(σ * s))| = s := by
    rw [abs_neg, abs_mul, (sq_eq_sq_iff_abs_eq_abs σ 1).1 (by rw [hσ2, one_pow]), abs_one,
      one_mul, abs_of_pos hs.1]
  refine ⟨-(σ * s), habs.trans_lt hs.2, ?_⟩
  have e1 : (-(σ * s)) ^ 2 = s ^ 2 := by rw [neg_sq, mul_pow, hσ2, one_mul]
  have e2 : 2 * g₂ * -(σ * s) = -(2 * |g₂| * s) := by rw [← hσg]; ring
  rw [e1, e2, ← sub_eq_add_neg, div_eq_mul_inv]
  exact hsE

end PhysicsMath.CondensedMatter.LuttingerLiquid
