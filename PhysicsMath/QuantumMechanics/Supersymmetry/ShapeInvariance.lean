module

public import PhysicsMath.QuantumMechanics.Supersymmetry.Line
public import PhysicsMath.ClassicalFieldTheory.KortewegDeVries.Reflectionless
public import PhysicsMath.Mathematics.FreeDecayingSolution
public import PhysicsMath.Mathematics.SechDerivatives

/-!
# Shape invariance: the potentials `-n (n + 1) / cosh² x`

For the superpotential `W = n tanh x` the two partner potentials are
`W² ∓ W' = n² - n (n ± 1) / cosh² x`: the potential for `n` and the one for `n - 1` are partners.
So the operator `A† = -d/dx + n tanh x` takes solutions for `n - 1` to solutions for `n` with the
same energy. Starting from a particle without potential this gives the scattering solutions, which
have no reflected wave, and, starting from `cosh^(-k) x`, the bound states with the energies `-k²`,
`k = 1, …, n`. There are no others. Units are `ħ² / 2m = 1`.

## Physical assumptions
The time-independent Schrödinger equation with this potential (Pöschl and Teller), an input that
describes the system. It is the equation of `KortewegDeVries/Reflectionless.lean`, which treats
`n = 1, 2`.

## Main definitions
- `SolvesPoschlTeller n E ψ`: `-ψ'' - n (n + 1) ψ / cosh² x = E ψ`
- `wave k n`: the solution obtained from `e^(ikx)`
- `boundState k j`: the state obtained from `cosh^(-k) x` in `j` steps

## Main results
- `SolvesPoschlTeller.raise`, `SolvesPoschlTeller.lower`
- `solvesPoschlTeller_wave`, `tendsto_wave_atTop`, `tendsto_wave_atBot`,
  `transmission_eq`, `norm_transmission`: **no reflection**, and
  `T = ∏_(j ≤ n) (j - ik)/(-j - ik)`
- `isPoschlTellerBoundState_boundState`: the bound states
- `exists_isPoschlTellerBoundState_iff`: **the energies of the bound states are exactly** `-k²`,
  `k = 1, …, n`

## Not covered
The uniqueness of each eigenfunction, the completeness of the eigenfunctions, potentials with other
coefficients than `n (n + 1)`, other shape invariant potentials.

## References
- E. Witten, *Dynamical breaking of supersymmetry*, Nucl. Phys. B **188**, 513 (1981),
  doi 10.1016/0550-3213(81)90006-7
- F. Cooper, A. Khare, U. Sukhatme, *Supersymmetry and quantum mechanics*, Phys. Rep. **251**, 267
  (1995), doi 10.1016/0370-1573(94)00080-M
-/

@[expose] public noncomputable section

namespace PhysicsMath.QuantumMechanics.Supersymmetry

open Real Filter Polynomial PhysicsMath.Mathematics
open PhysicsMath.ClassicalFieldTheory.KortewegDeVries
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : ℝ} {n : ℕ}

/-- The superpotential `n tanh x`. -/
def tanhPotential (n : ℕ) (x : ℝ) : ℝ := n * tanh x

theorem hasDerivAt_tanhPotential (n : ℕ) (x : ℝ) :
    HasDerivAt (tanhPotential n) (n * (cosh x)⁻¹ ^ 2) x :=
  (hasDerivAt_tanh_inv_cosh_sq x).const_mul _

theorem differentiable_tanhPotential (n : ℕ) : Differentiable ℝ (tanhPotential n) :=
  fun x => (hasDerivAt_tanhPotential n x).differentiableAt

/-- `ψ` solves `-ψ'' - n (n + 1) ψ / cosh² x = E ψ`. -/
structure SolvesPoschlTeller (n : ℕ) (E : ℝ) (ψ : ℝ → F) : Prop where
  diff : Differentiable ℝ ψ
  diff_deriv : Differentiable ℝ (deriv ψ)
  eq : ∀ x, -deriv (deriv ψ) x - ((n : ℝ) * (n + 1) * (cosh x)⁻¹ ^ 2) • ψ x = E • ψ x

private theorem potential_minus (n : ℕ) (x : ℝ) :
    tanhPotential n x ^ 2 - deriv (tanhPotential n) x
      = (n : ℝ) ^ 2 - n * (n + 1) * (cosh x)⁻¹ ^ 2 := by
  rw [(hasDerivAt_tanhPotential n x).deriv, tanhPotential, mul_pow, inv_cosh_sq]
  ring

private theorem potential_plus (n : ℕ) (x : ℝ) :
    tanhPotential (n + 1) x ^ 2 + deriv (tanhPotential (n + 1)) x
      = ((n : ℝ) + 1) ^ 2 - n * (n + 1) * (cosh x)⁻¹ ^ 2 := by
  rw [(hasDerivAt_tanhPotential (n + 1) x).deriv, tanhPotential, mul_pow, inv_cosh_sq]
  push_cast
  ring

/-- `H₋` of `W = n tanh x` is the operator with the potential for `n`, shifted by `n²`. -/
theorem solvesMinus_iff {ψ : ℝ → F} :
    SolvesMinus (tanhPotential n) (E + (n : ℝ) ^ 2) ψ ↔ SolvesPoschlTeller n E ψ := by
  have key : ∀ x, (-deriv (deriv ψ) x
      + (tanhPotential n x ^ 2 - deriv (tanhPotential n) x) • ψ x = (E + (n : ℝ) ^ 2) • ψ x
      ↔ -deriv (deriv ψ) x - ((n : ℝ) * (n + 1) * (cosh x)⁻¹ ^ 2) • ψ x = E • ψ x) := by
    intro x
    rw [potential_minus, sub_smul, add_smul, ← add_sub_assoc, add_sub_right_comm,
      add_left_inj]
  exact ⟨fun h => ⟨h.diff, h.diff_deriv, fun x => (key x).1 (h.eq x)⟩,
    fun h => ⟨h.diff, h.diff_deriv, fun x => (key x).2 (h.eq x)⟩⟩

/-- `H₊` of `W = (n + 1) tanh x` is the operator with the potential for `n`. -/
theorem solvesPlus_iff {ψ : ℝ → F} :
    SolvesPlus (tanhPotential (n + 1)) (E + ((n : ℝ) + 1) ^ 2) ψ ↔ SolvesPoschlTeller n E ψ := by
  have key : ∀ x, (-deriv (deriv ψ) x
      + (tanhPotential (n + 1) x ^ 2 + deriv (tanhPotential (n + 1)) x) • ψ x
        = (E + ((n : ℝ) + 1) ^ 2) • ψ x
      ↔ -deriv (deriv ψ) x - ((n : ℝ) * (n + 1) * (cosh x)⁻¹ ^ 2) • ψ x = E • ψ x) := by
    intro x
    rw [potential_plus, sub_smul, add_smul, ← add_sub_assoc, add_sub_right_comm,
      add_left_inj]
  exact ⟨fun h => ⟨h.diff, h.diff_deriv, fun x => (key x).1 (h.eq x)⟩,
    fun h => ⟨h.diff, h.diff_deriv, fun x => (key x).2 (h.eq x)⟩⟩

/-- **The step up**: `A† = -d/dx + (n + 1) tanh x` takes solutions for `n` to solutions for
`n + 1` with the same energy. -/
theorem SolvesPoschlTeller.raise {ψ : ℝ → F} (h : SolvesPoschlTeller n E ψ) :
    SolvesPoschlTeller (n + 1) E (raiseOp (tanhPotential (n + 1)) ψ) := by
  rw [← solvesMinus_iff, Nat.cast_add_one]
  exact (solvesPlus_iff.2 h).raiseOp (differentiable_tanhPotential _)

/-- **The step down**: `A = d/dx + (n + 1) tanh x`. -/
theorem SolvesPoschlTeller.lower {ψ : ℝ → F} (h : SolvesPoschlTeller (n + 1) E ψ) :
    SolvesPoschlTeller n E (lowerOp (tanhPotential (n + 1)) ψ) := by
  rw [← solvesPlus_iff]
  have m := solvesMinus_iff.2 h
  rw [Nat.cast_add_one] at m
  exact m.lowerOp (differentiable_tanhPotential _)

/-! ### Scattering: no reflection -/

/-- The solution obtained from the plane wave `e^(ikx)` by `n` steps. -/
def wave (k : ℝ) : ℕ → ℝ → ℂ
  | 0 => fun x => Complex.exp (k * x * Complex.I)
  | n + 1 => raiseOp (tanhPotential (n + 1)) (wave k n)

private theorem hasDerivAt_expWave (k x : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (k * x * Complex.I))
      (Complex.exp (k * x * Complex.I) * (k * Complex.I)) x := by
  have h : HasDerivAt (fun x : ℝ => (k : ℂ) * x * Complex.I) (k * Complex.I) x := by
    simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (k : ℂ)).mul_const Complex.I
  exact h.cexp

/-- `ψ = wave k n` solves the equation for `n` with the energy `k²`. -/
theorem solvesPoschlTeller_wave (k : ℝ) (n : ℕ) : SolvesPoschlTeller n (k ^ 2) (wave k n) := by
  induction n with
  | zero =>
    have d1 := hasDerivAt_expWave k
    have e1 : deriv (wave k 0)
        = fun x : ℝ => Complex.exp (k * x * Complex.I) * (k * Complex.I) :=
      funext fun x => (d1 x).deriv
    have d2 := fun x => (d1 x).mul_const (k * Complex.I)
    refine ⟨fun x => (d1 x).differentiableAt, e1 ▸ fun x => (d2 x).differentiableAt,
      fun x => ?_⟩
    rw [e1, (d2 x).deriv, Nat.cast_zero, zero_mul, zero_mul, zero_smul, sub_zero,
      Complex.real_smul, wave, Complex.ofReal_pow]
    linear_combination (-(Complex.exp (k * x * Complex.I) * (k : ℂ) ^ 2)) * Complex.I_sq
  | succ n ih => exact ih.raise

/-- The polynomial in `tanh x` that multiplies `e^(ikx)`. -/
def wavePoly (k : ℝ) : ℕ → ℂ[X]
  | 0 => 1
  | n + 1 => (C ((n : ℂ) + 1) * X - C (k * Complex.I)) * wavePoly k n
      - (1 - X ^ 2) * derivative (wavePoly k n)

private theorem hasDerivAt_eval_tanh (P : ℂ[X]) (x : ℝ) :
    HasDerivAt (fun x : ℝ => P.eval (tanh x : ℂ))
      ((1 - (tanh x : ℂ) ^ 2) * (derivative P).eval (tanh x : ℂ)) x := by
  have t : HasDerivAt (fun x : ℝ => (tanh x : ℂ)) (1 - (tanh x : ℂ) ^ 2) x := by
    refine (hasDerivAt_tanh_inv_cosh_sq x).ofReal_comp.congr_deriv ?_
    rw [inv_cosh_sq]
    push_cast
    ring
  exact ((P.hasDerivAt (tanh x : ℂ)).comp x t).congr_deriv (mul_comm _ _)

theorem wave_eq (k : ℝ) (n : ℕ) (x : ℝ) :
    wave k n x = Complex.exp (k * x * Complex.I) * (wavePoly k n).eval (tanh x : ℂ) := by
  induction n generalizing x with
  | zero => rw [wave, wavePoly, eval_one, mul_one]
  | succ n ih =>
    have d := ((hasDerivAt_expWave k x).mul (hasDerivAt_eval_tanh (wavePoly k n) x))
    have e : wave k n = (fun x : ℝ => Complex.exp (k * x * Complex.I))
        * fun x : ℝ => (wavePoly k n).eval (tanh x : ℂ) := funext ih
    rw [wave, raiseOp, e, d.deriv, Pi.mul_apply, Complex.real_smul, tanhPotential, wavePoly]
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_one, eval_pow]
    push_cast [-Complex.ofReal_tanh]
    ring

private theorem eval_wavePoly (k : ℝ) (n : ℕ) {s : ℂ} (hs : s ^ 2 = 1) :
    (wavePoly k n).eval s = ∏ j ∈ Finset.range n, (((j : ℂ) + 1) * s - k * Complex.I) := by
  induction n with
  | zero => rw [wavePoly, eval_one, Finset.prod_range_zero]
  | succ n ih =>
    rw [wavePoly, Finset.prod_range_succ, ← ih]
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_one, eval_pow, hs, sub_self, zero_mul,
      sub_zero]
    ring

private theorem tendsto_wave {l : Filter ℝ} {s : ℝ} (ht : Tendsto tanh l (𝓝 s))
    (hs : s ^ 2 = 1) (k : ℝ) (n : ℕ) :
    Tendsto (fun x : ℝ => wave k n x * Complex.exp (-(k * x * Complex.I))) l
      (𝓝 (∏ j ∈ Finset.range n, (((j : ℂ) + 1) * s - k * Complex.I))) := by
  have h := (((wavePoly k n).continuous.comp Complex.continuous_ofReal).tendsto s).comp ht
  rw [Function.comp_apply, eval_wavePoly k n (by exact_mod_cast hs)] at h
  refine h.congr fun x => ?_
  rw [Function.comp_apply, Function.comp_apply, wave_eq, mul_right_comm, ← Complex.exp_add,
    add_neg_cancel, Complex.exp_zero, one_mul]

/-- Far to the right the wave is `∏ (j - ik) e^(ikx)`. -/
theorem tendsto_wave_atTop (k : ℝ) (n : ℕ) :
    Tendsto (fun x : ℝ => wave k n x * Complex.exp (-(k * x * Complex.I))) atTop
      (𝓝 (∏ j ∈ Finset.range n, (((j : ℂ) + 1) - k * Complex.I))) := by
  simpa using tendsto_wave PhysicsMath.Mathematics.tendsto_tanh_atTop (one_pow 2) k n

/-- Far to the left it is `∏ (-j - ik) e^(ikx)`: a single wave, so **nothing is reflected**. -/
theorem tendsto_wave_atBot (k : ℝ) (n : ℕ) :
    Tendsto (fun x : ℝ => wave k n x * Complex.exp (-(k * x * Complex.I))) atBot
      (𝓝 (∏ j ∈ Finset.range n, (-((j : ℂ) + 1) - k * Complex.I))) := by
  simpa using tendsto_wave PhysicsMath.Mathematics.tendsto_tanh_atBot (neg_one_sq (R := ℝ)) k n

/-- The **transmission coefficient** `∏_(j = 1)^n (j - ik)/(-j - ik)`. -/
def transmission (k : ℝ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (((j : ℂ) + 1) - k * Complex.I) / (-((j : ℂ) + 1) - k * Complex.I)

private theorem incoming_ne_zero (k : ℝ) (j : ℕ) : -((j : ℂ) + 1) - k * Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith [j.cast_nonneg (α := ℝ)]

/-- `transmission k n` is the ratio of the amplitudes on the right and on the left. -/
theorem transmission_eq (k : ℝ) (n : ℕ) :
    transmission k n = (∏ j ∈ Finset.range n, (((j : ℂ) + 1) - k * Complex.I))
        / ∏ j ∈ Finset.range n, (-((j : ℂ) + 1) - k * Complex.I) ∧
      ∏ j ∈ Finset.range n, (-((j : ℂ) + 1) - k * Complex.I) ≠ 0 :=
  ⟨Finset.prod_div_distrib _ _, Finset.prod_ne_zero_iff.2 fun j _ => incoming_ne_zero k j⟩

/-- **The wave is transmitted completely.** -/
theorem norm_transmission (k : ℝ) (n : ℕ) : ‖transmission k n‖ = 1 := by
  rw [transmission, norm_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  have h : ‖((j : ℂ) + 1) - k * Complex.I‖ = ‖-((j : ℂ) + 1) - k * Complex.I‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    congr 1
    simp [Complex.normSq_apply]
    ring
  rw [norm_div, h, div_self (norm_ne_zero_iff.2 (incoming_ne_zero k j))]

/-! ### Bound states -/

/-- The state obtained from `cosh^(-k) x` by `j` steps; it belongs to `n = k + j`. -/
def boundState (k : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun x => (cosh x)⁻¹ ^ k
  | j + 1 => raiseOp (tanhPotential (k + j + 1)) (boundState k j)

private theorem hasDerivAt_inv_cosh_pow_mul (k : ℕ) (P : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun x => (cosh x)⁻¹ ^ k * P.eval (tanh x))
      ((cosh x)⁻¹ ^ k
        * (C (-(k : ℝ)) * X * P + (1 - X ^ 2) * derivative P).eval (tanh x)) x := by
  refine ((hasDerivAt_eval_tanh_mul_inv_cosh_pow P k x).congr_of_eventuallyEq
    (Eventually.of_forall fun y => by rw [inv_pow, mul_comm])).congr_deriv ?_
  rw [inv_pow]
  simp only [eval_add, eval_sub, eval_mul, eval_X, eval_one, eval_pow, map_neg,
    eval_neg, map_natCast, eval_natCast]
  ring

private theorem exists_boundState_eq (k j : ℕ) :
    ∃ P : ℝ[X], boundState k j = fun x => (cosh x)⁻¹ ^ k * P.eval (tanh x) := by
  induction j with
  | zero => exact ⟨1, funext fun x => by rw [boundState, eval_one, mul_one]⟩
  | succ j ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨C ((k + j + 1 : ℕ) : ℝ) * X * P
      - (C (-(k : ℝ)) * X * P + (1 - X ^ 2) * derivative P), funext fun x => ?_⟩
    rw [boundState, raiseOp, hP, (hasDerivAt_inv_cosh_pow_mul k P x).deriv, tanhPotential,
      smul_eq_mul]
    simp only [eval_sub, eval_mul, eval_C, eval_X]
    ring

private theorem tendsto_inv_cosh_pow_mul {k : ℕ} (hk : k ≠ 0) (P : ℝ[X]) :
    Tendsto (fun x => (cosh x)⁻¹ ^ k * P.eval (tanh x)) (cocompact ℝ) (𝓝 0) := by
  have h : Tendsto (fun x => (cosh x)⁻¹ ^ k) (cocompact ℝ) (𝓝 0) := by
    have := tendsto_inv_cosh_cocompact.pow k
    rwa [zero_pow hk] at this
  obtain ⟨M, _, hM⟩ := exists_abs_eval_tanh_le P
  exact h.zero_mul_isBoundedUnder_le
    (isBoundedUnder_of ⟨M, fun x => (Real.norm_eq_abs _).trans_le (hM x)⟩)

private theorem solvesPoschlTeller_inv_cosh_pow (k : ℕ) :
    SolvesPoschlTeller k (-(k : ℝ) ^ 2) (fun x => (cosh x)⁻¹ ^ k) := by
  have d1 : ∀ x, HasDerivAt (fun x => (cosh x)⁻¹ ^ k)
      (-(tanhPotential k x * (cosh x)⁻¹ ^ k)) x := fun x => by
    refine ((hasDerivAt_inv_cosh x).pow k).congr_deriv ?_
    rcases k with _ | m
    · simp [tanhPotential]
    · rw [Nat.add_sub_cancel, tanhPotential, pow_succ]
      ring
  have e1 : deriv (fun x => (cosh x)⁻¹ ^ k)
      = fun x => -(tanhPotential k x * (cosh x)⁻¹ ^ k) := funext fun x => (d1 x).deriv
  have d2 : ∀ x, HasDerivAt (fun x => -(tanhPotential k x * (cosh x)⁻¹ ^ k))
      (-(k * (cosh x)⁻¹ ^ 2 * (cosh x)⁻¹ ^ k
        + tanhPotential k x * -(tanhPotential k x * (cosh x)⁻¹ ^ k))) x := fun x =>
    ((hasDerivAt_tanhPotential k x).mul (d1 x)).neg
  refine ⟨fun x => (d1 x).differentiableAt, e1 ▸ fun x => (d2 x).differentiableAt, fun x => ?_⟩
  rw [e1, (d2 x).deriv, tanhPotential, smul_eq_mul, smul_eq_mul]
  linear_combination (-((k : ℝ) ^ 2 * (cosh x)⁻¹ ^ k)) * inv_cosh_sq x

/-- A solution of `A† ψ = 0` that vanishes far away is zero. -/
private theorem eq_zero_of_raiseOp_eq_zero {m : ℕ} {ψ : ℝ → ℝ} (h : Differentiable ℝ ψ)
    (eq : raiseOp (tanhPotential m) ψ = 0) (l : Tendsto ψ atTop (𝓝 0)) : ψ = 0 := by
  have d : ∀ x, HasDerivAt (fun x => ψ x * (cosh x)⁻¹ ^ m) 0 x := fun x => by
    have z := congrFun eq x
    rw [raiseOp, smul_eq_mul, Pi.zero_apply, neg_add_eq_zero] at z
    refine ((h x).hasDerivAt.mul ((hasDerivAt_inv_cosh x).pow m)).congr_deriv ?_
    rw [z, tanhPotential, Pi.pow_apply]
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]
      ring
  have const : ∀ x y, ψ x * (cosh x)⁻¹ ^ m = ψ y * (cosh y)⁻¹ ^ m :=
    is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) fun x => (d x).deriv
  funext x
  have le : ∀ y, |ψ y * (cosh y)⁻¹ ^ m| ≤ |ψ y| := fun y => by
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_of_nonneg (pow_nonneg (inv_nonneg.2 (cosh_pos y).le) m)]
    exact pow_le_one₀ (inv_nonneg.2 (cosh_pos y).le) (inv_le_one_of_one_le₀ (one_le_cosh y))
  have z : ψ x * (cosh x)⁻¹ ^ m = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun y => const x y)
      (squeeze_zero_norm le (by simpa using l.abs))
  exact (mul_eq_zero.1 z).resolve_right (pow_ne_zero _ (inv_ne_zero (cosh_pos x).ne'))

/-- **The bound states**: for `k ≥ 1` the state `boundState k j` belongs to the potential with
`n = k + j` and has the energy `-k²`. -/
theorem isPoschlTellerBoundState_boundState {k : ℕ} (hk : k ≠ 0) (j : ℕ) :
    IsPoschlTellerBoundState (k + j) (-(k : ℝ) ^ 2) (boundState k j) := by
  have solves : ∀ j, SolvesPoschlTeller (k + j) (-(k : ℝ) ^ 2) (boundState k j) := by
    intro j
    induction j with
    | zero => exact solvesPoschlTeller_inv_cosh_pow k
    | succ j ih => exact ih.raise
  have decay : ∀ j, Tendsto (boundState k j) (cocompact ℝ) (𝓝 0) := fun j => by
    obtain ⟨P, hP⟩ := exists_boundState_eq k j
    exact hP ▸ tendsto_inv_cosh_pow_mul hk P
  have nonzero : ∀ j, boundState k j ≠ 0 := by
    intro j
    induction j with
    | zero =>
      intro h
      have := congrFun h 0
      simp [boundState] at this
    | succ j ih =>
      intro h
      exact ih (eq_zero_of_raiseOp_eq_zero (solves j).diff h
        ((decay j).mono_left atTop_le_cocompact))
  obtain ⟨P, hP⟩ := exists_boundState_eq k j
  have h := solves j
  refine ⟨h.diff, h.diff_deriv, fun x => ?_, decay j, ?_, nonzero j⟩
  · have := h.eq x
    rwa [smul_eq_mul, smul_eq_mul, inv_pow, ← div_eq_mul_inv] at this
  · have e : deriv (boundState k j) = fun x => (cosh x)⁻¹ ^ k
        * (C (-(k : ℝ)) * X * P + (1 - X ^ 2) * derivative P).eval (tanh x) := by
      rw [hP]
      exact funext fun x => (hasDerivAt_inv_cosh_pow_mul k P x).deriv
    rw [e]
    exact tendsto_inv_cosh_pow_mul hk _

private theorem solves_of_boundState {ψ : ℝ → ℝ} (h : IsPoschlTellerBoundState n E ψ) :
    SolvesPoschlTeller n E ψ :=
  ⟨h.diff, h.diff_deriv, fun x => by
    rw [smul_eq_mul, smul_eq_mul, inv_pow, ← div_eq_mul_inv]
    exact h.eq x⟩

/-- `A ψ` of a bound state vanishes far away together with its derivative. -/
private theorem tendsto_lowerOp {ψ : ℝ → ℝ} (h : IsPoschlTellerBoundState (n + 1) E ψ) :
    Tendsto (lowerOp (tanhPotential (n + 1)) ψ) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (deriv (lowerOp (tanhPotential (n + 1)) ψ)) (cocompact ℝ) (𝓝 0) := by
  have m := solvesMinus_iff.2 (solves_of_boundState h)
  have d := m.hasDerivAt_lowerOp (differentiable_tanhPotential _)
  have bound : ∀ x, ‖tanhPotential (n + 1) x‖ ≤ ((n + 1 : ℕ) : ℝ) := fun x => by
    rw [Real.norm_eq_abs, tanhPotential, abs_mul, Nat.abs_cast]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_tanh_lt_one x).le
  have W : ∀ {f : ℝ → ℝ}, Tendsto f (cocompact ℝ) (𝓝 0) →
      Tendsto (fun x => tanhPotential (n + 1) x * f x) (cocompact ℝ) (𝓝 0) := fun hf =>
    isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of ⟨_, bound⟩) hf
  refine ⟨?_, ?_⟩
  · have := h.decay_deriv.add (W h.decay)
    rw [add_zero] at this
    refine this.congr fun x => ?_
    rw [lowerOp, smul_eq_mul]
  · have e : deriv (lowerOp (tanhPotential (n + 1)) ψ) = fun x =>
        tanhPotential (n + 1) x * (tanhPotential (n + 1) x * ψ x)
          - (E + ((n + 1 : ℕ) : ℝ) ^ 2) * ψ x + tanhPotential (n + 1) x * deriv ψ x :=
      funext fun x => by
        rw [(d x).deriv, smul_eq_mul, smul_eq_mul]
        ring
    rw [e]
    have := ((W (W h.decay)).sub (h.decay.const_mul (E + ((n + 1 : ℕ) : ℝ) ^ 2))).add
      (W h.decay_deriv)
    rwa [mul_zero, sub_zero, add_zero] at this

/-- **There are no other energies**: a bound state for `n` has the energy `-k²` with
`1 ≤ k ≤ n`. -/
theorem IsPoschlTellerBoundState.energy_eq {ψ : ℝ → ℝ} (h : IsPoschlTellerBoundState n E ψ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ E = -(k : ℝ) ^ 2 := by
  induction n generalizing ψ with
  | zero =>
    refine absurd (eq_zero_of_free_of_tendsto (E := E) (fun x => (h.diff x).hasDerivAt)
      (fun x => ?_) h.decay h.decay_deriv) h.ne_zero
    refine (h.diff_deriv x).hasDerivAt.congr_deriv ?_
    have := h.eq x
    rw [Nat.cast_zero, zero_mul, zero_div, zero_mul, sub_zero] at this
    rw [neg_mul, ← this, neg_neg]
  | succ n ih =>
    have s := solves_of_boundState h
    by_cases z : lowerOp (tanhPotential (n + 1)) ψ = 0
    · refine ⟨n + 1, Nat.le_add_left _ _, le_rfl, ?_⟩
      have e := (solvesMinus_iff.2 s).raise_lowerOp (differentiable_tanhPotential _)
      have zero : raiseOp (tanhPotential (n + 1)) (0 : ℝ → ℝ) = 0 := funext fun x => by
        simp [raiseOp]
      rw [z, zero, eq_comm, smul_eq_zero] at e
      exact eq_neg_of_add_eq_zero_left (e.resolve_right h.ne_zero)
    · have l := s.lower
      have t := tendsto_lowerOp h
      obtain ⟨k, k1, k2, e⟩ := ih (ψ := lowerOp (tanhPotential (n + 1)) ψ)
        ⟨l.diff, l.diff_deriv, fun x => by
          have := l.eq x
          rwa [smul_eq_mul, smul_eq_mul, inv_pow, ← div_eq_mul_inv] at this, t.1, t.2, z⟩
      exact ⟨k, k1, k2.trans (Nat.le_succ n), e⟩

/-- **The spectrum of bound states** of `-n (n + 1) / cosh² x` is `-1, -4, …, -n²`. -/
theorem exists_isPoschlTellerBoundState_iff (n : ℕ) (E : ℝ) :
    (∃ ψ, IsPoschlTellerBoundState n E ψ) ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ E = -(k : ℝ) ^ 2 := by
  constructor
  · rintro ⟨ψ, h⟩
    exact IsPoschlTellerBoundState.energy_eq h
  · rintro ⟨k, k1, k2, rfl⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le k2
    exact ⟨_, isPoschlTellerBoundState_boundState (by omega) j⟩

end PhysicsMath.QuantumMechanics.Supersymmetry
