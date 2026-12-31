module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Real.Sqrt
public import PhysicsMath.Mathematics.DecayBound

/-!
# Rolls and hexagons

The amplitudes `A₀, A₁, A₂` of three families of rolls at angles of `60°` obey
`A_i' = μ A_i + a Ā_j Ā_k - (|A_i|² + g (|A_j|² + |A_k|²)) A_i`, with `a > 0` and `g > 1`. The
equations are a model that describes the system (an input). They are the descent along a
potential. Rolls, one amplitude `√μ`, are stable exactly for `μ > a²/(g-1)²`; hexagons, three
equal amplitudes `H`, exist from `μ = -a²/(4(1+2g))` on, below the threshold `μ = 0`, and the
larger one is stable exactly for `-a²/(4(1+2g)) < μ < a²(g+2)/(g-1)²`. Between the two limits
both are stable: hysteresis.

## Physical assumptions
None. Stability is that of the **linearized** equation, up to the shifts of the pattern
`A_i → e^{iφ_i} A_i`, `φ₀ + φ₁ + φ₂ = 0`.

## Main definitions
- `IsRollHexagonSolution`, `hexagonRate`, `hexagonLinearization`, `hexagonPotential`
- `IsStablePattern`

## Main results
- `IsRollHexagonSolution.hasDerivAt_potential`: `dV/dt = -2 ∑ |A_i'|²`
- `hasDerivAt_hexagonRate`, `hexagonLinearization_symmetric`
- `rolls_eigenvalue_iff`, `rolls_stable_iff`
- `isStationary_hexagon_iff`, `exists_hexagon_iff`, `hexagon_eigenvalue_iff`,
  `largerHexagon_stable_iff`
- `rolls_and_hexagons_stable`, `zero_stable`
- `IsRollHexagonSolution.tendsto_zero`: below `-a²/(4(1+2g))` all solutions die out

## Not covered
The derivation of the equations from a system with a hexagonal symmetry; fronts between the
states; the other stationary solutions.

## References
- S. Ciliberto, P. Coullet, J. Lega, E. Pampaloni, C. Perez-Garcia, *Defects in roll-hexagon
  competition*, Phys. Rev. Lett. **65**, 2370 (1990), doi 10.1103/PhysRevLett.65.2370
- M. C. Cross, P. C. Hohenberg, *Pattern formation outside of equilibrium*,
  Rev. Mod. Phys. **65**, 851 (1993), doi 10.1103/RevModPhys.65.851
-/

@[expose] public section

open Complex Filter Set
open scoped ComplexConjugate Topology

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

variable {μ a g H lam t : ℝ} {A : ℝ → Fin 3 → ℂ} {z w v : Fin 3 → ℂ}

/-- The right-hand side `μ z_i + a z̄_j z̄_k - (|z_i|² + g (|z_j|² + |z_k|²)) z_i`. -/
noncomputable def hexagonRate (μ a g : ℝ) (z : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  μ * z i + a * conj (z (i + 1)) * conj (z (i + 2))
    - (normSq (z i) + g * (normSq (z (i + 1)) + normSq (z (i + 2)))) * z i

/-- `A(t)` solves the three amplitude equations from the time `0` on. -/
def IsRollHexagonSolution (μ a g : ℝ) (A : ℝ → Fin 3 → ℂ) : Prop :=
  ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => A s i) (hexagonRate μ a g (A t) i) t

/-- The potential whose descent the equations are. -/
noncomputable def hexagonPotential (μ a g : ℝ) (z : Fin 3 → ℂ) : ℝ :=
  -μ * (normSq (z 0) + normSq (z 1) + normSq (z 2)) - 2 * a * (z 0 * z 1 * z 2).re
    + (normSq (z 0) ^ 2 + normSq (z 1) ^ 2 + normSq (z 2) ^ 2) / 2
    + g * (normSq (z 0) * normSq (z 1) + normSq (z 1) * normSq (z 2)
      + normSq (z 2) * normSq (z 0))

private theorem hasDerivAt_normSq {f : ℝ → ℂ} {f' : ℂ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => normSq (f s)) (2 * ((f t).re * f'.re + (f t).im * f'.im)) t := by
  have hr := reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hi := imCLM.hasFDerivAt.comp_hasDerivAt t h
  have := (hr.fun_mul hr).fun_add (hi.fun_mul hi)
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply] at this
  simp only [normSq_apply]
  exact this.congr_deriv (by ring)

/-- **The equations are the descent along the potential**: `dV/dt = -2 ∑ |A_i'|²`. -/
theorem IsRollHexagonSolution.hasDerivAt_potential (h : IsRollHexagonSolution μ a g A)
    (ht : 0 ≤ t) :
    HasDerivAt (fun s => hexagonPotential μ a g (A s))
      (-(2 * ∑ i, normSq (hexagonRate μ a g (A t) i))) t := by
  have d0 := h t ht 0
  have d1 := h t ht 1
  have d2 := h t ht 2
  have n0 := hasDerivAt_normSq d0
  have n1 := hasDerivAt_normSq d1
  have n2 := hasDerivAt_normSq d2
  have c := reCLM.hasFDerivAt.comp_hasDerivAt t ((d0.fun_mul d1).fun_mul d2)
  have := ((((n0.fun_add n1).fun_add n2).const_mul (-μ)).fun_sub
    (c.const_mul (2 * a))).fun_add ((((n0.fun_pow 2).fun_add (n1.fun_pow 2)).fun_add
    (n2.fun_pow 2)).div_const 2) |>.fun_add
    ((((n0.fun_mul n1).fun_add (n1.fun_mul n2)).fun_add (n2.fun_mul n0)).const_mul g)
  refine this.congr_deriv ?_
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (1 : Fin 3) + 2 = 0 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  have e4 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [Fin.sum_univ_three, hexagonRate, zero_add, e1, e2, e3, e4, reCLM_apply, normSq_apply,
    add_re, add_im, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
  push_cast
  ring

/-- **The potential does not increase.** -/
theorem IsRollHexagonSolution.antitoneOn_potential (h : IsRollHexagonSolution μ a g A) :
    AntitoneOn (fun t => hexagonPotential μ a g (A t)) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun s hs => (h.hasDerivAt_potential hs).continuousAt.continuousWithinAt)
    (fun s hs => (h.hasDerivAt_potential (interior_subset hs)).hasDerivWithinAt)
    fun s _ => ?_
  exact neg_nonpos.2 (mul_nonneg zero_le_two
    (Finset.sum_nonneg fun _ _ => normSq_nonneg _))

/-! ### Linearization -/

/-- The derivative of the right-hand side at `z` in the direction `w`. -/
noncomputable def hexagonLinearization (μ a g : ℝ) (z w : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  μ * w i + a * (conj (w (i + 1)) * conj (z (i + 2)) + conj (z (i + 1)) * conj (w (i + 2)))
    - (normSq (z i) + g * (normSq (z (i + 1)) + normSq (z (i + 2)))) * w i
    - (2 * ((conj (z i) * w i).re + g * ((conj (z (i + 1)) * w (i + 1)).re
      + (conj (z (i + 2)) * w (i + 2)).re)) : ℝ) * z i

/-- `hexagonLinearization` is the derivative of `hexagonRate`. -/
theorem hasDerivAt_hexagonRate (μ a g : ℝ) (z w : Fin 3 → ℂ) (i : Fin 3) :
    HasDerivAt (fun ε : ℝ => hexagonRate μ a g (fun j => z j + ε * w j) i)
      (hexagonLinearization μ a g z w i) 0 := by
  have d : ∀ j, HasDerivAt (fun ε : ℝ => z j + ε * w j) (w j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (w j)).const_add (z j)
  have dc : ∀ j, HasDerivAt (fun ε : ℝ => conj (z j + ε * w j)) (conj (w j)) 0 := fun j =>
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (d j)
  have dn : ∀ j, HasDerivAt (fun ε : ℝ => (normSq (z j + ε * w j) : ℂ))
      ((2 * (conj (z j) * w j).re : ℝ)) 0 := fun j => by
    refine (hasDerivAt_normSq (d j)).ofReal_comp.congr_deriv ?_
    simp [mul_re]
  have := (((d i).const_mul (μ : ℂ)).fun_add
    (((dc (i + 1)).const_mul (a : ℂ)).fun_mul (dc (i + 2)))).fun_sub
    (((dn i).fun_add (((dn (i + 1)).fun_add (dn (i + 2))).const_mul (g : ℂ))).fun_mul (d i))
  refine this.congr_deriv ?_
  simp only [hexagonLinearization, ofReal_zero, zero_mul, add_zero]
  push_cast
  ring

/-- **The linearization is symmetric**, so its eigenvalues are real. -/
theorem hexagonLinearization_symmetric (μ a g : ℝ) (z v w : Fin 3 → ℂ) :
    ∑ i, (conj (v i) * hexagonLinearization μ a g z w i).re
      = ∑ i, (conj (hexagonLinearization μ a g z v i) * w i).re := by
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (1 : Fin 3) + 2 = 0 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  have e4 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [Fin.sum_univ_three, hexagonLinearization, zero_add, e1, e2, e3, e4, normSq_apply,
    map_add, map_sub, map_mul, add_re, add_im, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im,
    ofReal_re, ofReal_im]
  ring

/-- A stationary state is **linearly stable** if every eigenvector of the linearization with an
eigenvalue `≥ 0` is a shift of the pattern, `w_i = i φ_i z_i` with `∑ φ_i = 0`, and then the
eigenvalue is zero. -/
def IsStablePattern (μ a g : ℝ) (z : Fin 3 → ℂ) : Prop :=
  ∀ (lam : ℝ) (w : Fin 3 → ℂ), hexagonLinearization μ a g z w = (fun i => (lam : ℂ) * w i) →
    w ≠ 0 → 0 ≤ lam → lam = 0 ∧ ∃ φ : Fin 3 → ℝ, ∑ i, φ i = 0 ∧ w = fun i => I * φ i * z i

/-- The linearization at a state with real amplitudes does not mix real and imaginary parts. -/
private theorem eigen_iff_real (x : Fin 3 → ℝ) (w : Fin 3 → ℂ) :
    hexagonLinearization μ a g (fun i => x i) w = (fun i => (lam : ℂ) * w i) ↔
      ∀ i, μ * (w i).re + a * ((w (i + 1)).re * x (i + 2) + x (i + 1) * (w (i + 2)).re)
          - (x i ^ 2 + g * (x (i + 1) ^ 2 + x (i + 2) ^ 2)) * (w i).re
          - 2 * (x i * (w i).re + g * (x (i + 1) * (w (i + 1)).re
            + x (i + 2) * (w (i + 2)).re)) * x i = lam * (w i).re ∧
        μ * (w i).im - a * ((w (i + 1)).im * x (i + 2) + x (i + 1) * (w (i + 2)).im)
          - (x i ^ 2 + g * (x (i + 1) ^ 2 + x (i + 2) ^ 2)) * (w i).im = lam * (w i).im := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [Complex.ext_iff]
  refine and_congr (Eq.congr ?_ ?_) (Eq.congr ?_ ?_)
  all_goals simp [hexagonLinearization, normSq_ofReal, pow_two]
  · ring

/-! ### Rolls -/

/-- The rolls `(√μ, 0, 0)`. -/
noncomputable def rollState (μ : ℝ) : Fin 3 → ℂ := fun i => (![√μ, 0, 0] i : ℝ)

/-- The rolls are a stationary state. -/
theorem hexagonRate_rollState (hμ : 0 ≤ μ) (a g : ℝ) (i : Fin 3) :
    hexagonRate μ a g (rollState μ) i = 0 := by
  have s : ((√μ : ℝ) : ℂ) ^ 2 = μ := by exact_mod_cast Real.sq_sqrt hμ
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (1 : Fin 3) + 2 = 0 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  have e4 : (2 : Fin 3) + 2 = 1 := rfl
  fin_cases i <;> simp [hexagonRate, rollState, e1, e2, e3, e4, normSq_ofReal]
  rw [← pow_two, s]
  ring

private theorem rolls_eigen_iff (hμ : 0 ≤ μ) (w : Fin 3 → ℂ) :
    hexagonLinearization μ a g (rollState μ) w = (fun i => (lam : ℂ) * w i) ↔
      (-(2 * μ) * (w 0).re = lam * (w 0).re ∧ 0 = lam * (w 0).im) ∧
      ((1 - g) * μ * (w 1).re + a * √μ * (w 2).re = lam * (w 1).re ∧
        (1 - g) * μ * (w 1).im - a * √μ * (w 2).im = lam * (w 1).im) ∧
      ((1 - g) * μ * (w 2).re + a * √μ * (w 1).re = lam * (w 2).re ∧
        (1 - g) * μ * (w 2).im - a * √μ * (w 1).im = lam * (w 2).im) := by
  have s := Real.sq_sqrt hμ
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (1 : Fin 3) + 2 = 0 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  have e4 : (2 : Fin 3) + 2 = 1 := rfl
  have h := eigen_iff_real (μ := μ) (a := a) (g := g) (lam := lam) ![√μ, 0, 0] w
  change hexagonLinearization μ a g (fun i => (![√μ, 0, 0] i : ℝ)) w = _ ↔ _
  rw [h, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, zero_add, e1, e2, e3, e4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  refine and_congr (and_congr (Eq.congr ?_ rfl) (Eq.congr ?_ rfl))
    (and_congr (and_congr (Eq.congr ?_ rfl) (Eq.congr ?_ rfl))
      (and_congr (Eq.congr ?_ rfl) (Eq.congr ?_ rfl)))
  · linear_combination (-3 * (w 0).re) * s
  · linear_combination (-(w 0).im) * s
  · linear_combination (-g * (w 1).re) * s
  · linear_combination (-g * (w 1).im) * s
  · linear_combination (-g * (w 2).re) * s
  · linear_combination (-g * (w 2).im) * s

private theorem pair_eq_zero {d o x y : ℝ} (h1 : d * x + o * y = lam * x)
    (h2 : d * y + o * x = lam * y) (hp : lam ≠ d + o) (hm : lam ≠ d - o) : x = 0 ∧ y = 0 := by
  have s : (lam - (d + o)) * (x + y) = 0 := by linear_combination -h1 - h2
  have df : (lam - (d - o)) * (x - y) = 0 := by linear_combination -h1 + h2
  have s' := (mul_eq_zero.1 s).resolve_left (sub_ne_zero.2 hp)
  have d' := (mul_eq_zero.1 df).resolve_left (sub_ne_zero.2 hm)
  exact ⟨by linarith, by linarith⟩

/-- **The eigenvalues of the rolls**: `0` (the shift), `-2μ`, and `(1 - g)μ ± a √μ`. -/
theorem rolls_eigenvalue_iff (hμ : 0 < μ) :
    (∃ w, w ≠ 0 ∧ hexagonLinearization μ a g (rollState μ) w = fun i => (lam : ℂ) * w i)
      ↔ lam = 0 ∨ lam = -(2 * μ) ∨ lam = (1 - g) * μ + a * √μ
        ∨ lam = (1 - g) * μ - a * √μ := by
  simp only [rolls_eigen_iff hμ.le]
  constructor
  · rintro ⟨w, hw, ⟨h0r, h0i⟩, ⟨h1r, h1i⟩, ⟨h2r, h2i⟩⟩
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨c0, c1, c2, c3⟩ := hc
    have r0 : (w 0).re = 0 := by
      have : (lam + 2 * μ) * (w 0).re = 0 := by linear_combination -h0r
      exact (mul_eq_zero.1 this).resolve_left fun h => c1 (by linear_combination h)
    have i0 : (w 0).im = 0 := (mul_eq_zero.1 h0i.symm).resolve_left c0
    have pr := pair_eq_zero h1r h2r c2 c3
    have pi := pair_eq_zero (lam := lam) (d := (1 - g) * μ) (o := -(a * √μ))
      (x := (w 1).im) (y := (w 2).im) (by linear_combination h1i) (by linear_combination h2i)
      (fun h => c3 (by linear_combination h)) (fun h => c2 (by linear_combination h))
    refine hw (funext fun i => ?_)
    fin_cases i
    exacts [Complex.ext r0 i0, Complex.ext pr.1 pi.1, Complex.ext pr.2 pi.2]
  · have mk : ∀ w : Fin 3 → ℂ, ∀ i, w i ≠ 0 → w ≠ 0 := fun w i h e => h (by rw [e]; rfl)
    rintro (h | h | h | h)
    · refine ⟨![I, 0, 0], mk _ 0 I_ne_zero, ?_⟩
      simp [h]
    · refine ⟨![1, 0, 0], mk _ 0 one_ne_zero, ?_⟩
      simp [h]
    · refine ⟨![0, 1, 1], mk _ 1 one_ne_zero, ?_⟩
      simp [h]
    · refine ⟨![0, 1, -1], mk _ 1 one_ne_zero, ?_⟩
      simp [h, sub_eq_add_neg]
      ring

private theorem rolls_stable_iff_rate (hμ : 0 < μ) (ha : 0 < a) :
    IsStablePattern μ a g (rollState μ) ↔ (1 - g) * μ + a * √μ < 0 := by
  have s0 : 0 < √μ := Real.sqrt_pos.2 hμ
  have as : 0 < a * √μ := mul_pos ha s0
  constructor
  · intro h
    by_contra hc
    rw [not_lt] at hc
    obtain ⟨-, φ, -, hw⟩ := h ((1 - g) * μ + a * √μ) ![0, 1, 1]
      ((rolls_eigen_iff hμ.le _).2 (by simp))
      (fun e => one_ne_zero (α := ℂ) (congrFun e 1)) hc
    have := congrArg Complex.re (congrFun hw 1)
    simp [rollState] at this
  · intro h lam w hw hw0 hlam
    obtain ⟨⟨h0r, h0i⟩, ⟨h1r, h1i⟩, ⟨h2r, h2i⟩⟩ := (rolls_eigen_iff hμ.le w).1 hw
    have c2 : lam ≠ (1 - g) * μ + a * √μ := by
      intro e
      linarith
    have c3 : lam ≠ (1 - g) * μ - a * √μ := by
      intro e
      linarith
    have r0 : (w 0).re = 0 := by
      have : (lam + 2 * μ) * (w 0).re = 0 := by linear_combination -h0r
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    have pr := pair_eq_zero h1r h2r c2 c3
    have pi := pair_eq_zero (lam := lam) (d := (1 - g) * μ) (o := -(a * √μ))
      (x := (w 1).im) (y := (w 2).im) (by linear_combination h1i) (by linear_combination h2i)
      (fun h => c3 (by linear_combination h)) (fun h => c2 (by linear_combination h))
    have w1 : w 1 = 0 := Complex.ext pr.1 pi.1
    have w2 : w 2 = 0 := Complex.ext pr.2 pi.2
    have i0 : (w 0).im ≠ 0 := fun i0 => hw0 (funext fun i => by
      fin_cases i
      exacts [Complex.ext r0 i0, w1, w2])
    refine ⟨(mul_eq_zero.1 h0i.symm).resolve_right i0,
      ![(w 0).im / √μ, -((w 0).im / √μ), 0], by simp [Fin.sum_univ_three], funext fun i => ?_⟩
    have s0' : (√μ : ℂ) ≠ 0 := ofReal_ne_zero.2 s0.ne'
    fin_cases i
    · have : w 0 = I * (w 0).im := Complex.ext (by simp [r0]) (by simp)
      simp only [rollState, Fin.zero_eta, Matrix.cons_val_zero, ofReal_div]
      rw [mul_assoc, div_mul_cancel₀ _ s0']
      exact this
    · simpa [rollState] using w1
    · simpa [rollState] using w2

/-- **The rolls are stable exactly for `μ > a²/(g - 1)²`.** -/
theorem rolls_stable_iff (hμ : 0 < μ) (ha : 0 < a) (hg : 1 < g) :
    IsStablePattern μ a g (rollState μ) ↔ a ^ 2 / (g - 1) ^ 2 < μ := by
  have g0 : 0 < g - 1 := sub_pos.2 hg
  have s0 : 0 < √μ := Real.sqrt_pos.2 hμ
  have e : (1 - g) * μ + a * √μ = √μ * (a - (g - 1) * √μ) := by
    linear_combination (g - 1) * Real.sq_sqrt hμ.le
  rw [rolls_stable_iff_rate hμ ha, e,
    show ∀ y, √μ * y < 0 ↔ y < 0 from fun y =>
      ⟨fun h => neg_of_mul_neg_right h s0.le, mul_neg_of_pos_of_neg s0⟩, sub_neg,
    ← div_lt_iff₀' g0, Real.lt_sqrt (div_pos ha g0).le, div_pow]

/-! ### Hexagons -/

/-- **The hexagons** `(H, H, H)` are stationary exactly if `H = 0` or
`μ + a H = (1 + 2g) H²`. -/
theorem isStationary_hexagon_iff :
    (∀ i, hexagonRate μ a g (fun _ => (H : ℂ)) i = 0)
      ↔ H = 0 ∨ μ + a * H = (1 + 2 * g) * H ^ 2 := by
  have e : ∀ i, hexagonRate μ a g (fun _ => (H : ℂ)) i
      = ((H * (μ + a * H - (1 + 2 * g) * H ^ 2) : ℝ) : ℂ) := fun i => by
    simp only [hexagonRate, conj_ofReal, normSq_ofReal]
    push_cast
    ring
  simp only [e, ofReal_eq_zero, forall_const, mul_eq_zero, sub_eq_zero]

/-- The larger root `H` of `μ + a H = (1 + 2g) H²`. -/
noncomputable def largerHexagon (μ a g : ℝ) : ℝ :=
  (a + √(a ^ 2 + 4 * (1 + 2 * g) * μ)) / (2 * (1 + 2 * g))

private theorem largerHexagon_spec (hg : 0 < 1 + 2 * g) (hμ : -(a ^ 2 / (4 * (1 + 2 * g))) ≤ μ) :
    μ + a * largerHexagon μ a g = (1 + 2 * g) * largerHexagon μ a g ^ 2 ∧
      2 * (1 + 2 * g) * largerHexagon μ a g - a = √(a ^ 2 + 4 * (1 + 2 * g) * μ) ∧
      0 ≤ a ^ 2 + 4 * (1 + 2 * g) * μ := by
  have d : 0 ≤ a ^ 2 + 4 * (1 + 2 * g) * μ := by
    have h := mul_le_mul_of_nonneg_left hμ (show 0 ≤ 4 * (1 + 2 * g) by positivity)
    rw [mul_neg, mul_div_cancel₀ _ (show 4 * (1 + 2 * g) ≠ 0 by positivity)] at h
    linarith
  have s := Real.sq_sqrt d
  have e : 2 * (1 + 2 * g) * largerHexagon μ a g - a = √(a ^ 2 + 4 * (1 + 2 * g) * μ) := by
    rw [largerHexagon, mul_div_cancel₀ _ (by positivity)]
    ring
  refine ⟨?_, e, d⟩
  rw [← e] at s
  refine mul_left_cancel₀ (show 4 * (1 + 2 * g) ≠ 0 by positivity) ?_
  linear_combination -s

/-- **Hexagons exist exactly for `μ ≥ -a²/(4(1 + 2g))`**, so already below the threshold
`μ = 0`. -/
theorem exists_hexagon_iff (ha : 0 < a) (hg : 0 < 1 + 2 * g) :
    (∃ H : ℝ, H ≠ 0 ∧ ∀ i, hexagonRate μ a g (fun _ => (H : ℂ)) i = 0)
      ↔ -(a ^ 2 / (4 * (1 + 2 * g))) ≤ μ := by
  simp only [isStationary_hexagon_iff]
  constructor
  · rintro ⟨H, h0, h⟩
    have h := h.resolve_left h0
    rw [neg_le, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * (1 + 2 * g) * H - a)]
  · intro h
    obtain ⟨e, d, -⟩ := largerHexagon_spec hg h
    refine ⟨largerHexagon μ a g, ?_, Or.inr e⟩
    have := Real.sqrt_nonneg (a ^ 2 + 4 * (1 + 2 * g) * μ)
    intro h0
    rw [h0, mul_zero] at d
    linarith

private theorem hexagon_eigen_iff (hH : μ + a * H = (1 + 2 * g) * H ^ 2) (w : Fin 3 → ℂ) :
    hexagonLinearization μ a g (fun _ => (H : ℂ)) w = (fun i => (lam : ℂ) * w i) ↔
      ∀ i, (-(a * H) - 2 * H ^ 2) * (w i).re
          + (a * H - 2 * g * H ^ 2) * ((w (i + 1)).re + (w (i + 2)).re) = lam * (w i).re ∧
        -(a * H) * ((w i).im + (w (i + 1)).im + (w (i + 2)).im) = lam * (w i).im := by
  rw [eigen_iff_real (fun _ => H) w]
  refine forall_congr' fun i => and_congr (Eq.congr ?_ rfl) (Eq.congr ?_ rfl)
  · linear_combination (w i).re * hH
  · linear_combination (w i).im * hH

private theorem sum_shift (f : Fin 3 → ℝ) (i : Fin 3) :
    f i + f (i + 1) + f (i + 2) = ∑ j, f j := by
  rw [Fin.sum_univ_three]
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (1 : Fin 3) + 2 = 0 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  have e4 : (2 : Fin 3) + 2 = 1 := rfl
  fin_cases i <;> simp [e1, e2, e3, e4] <;> ring

private theorem hexagon_modes {w : Fin 3 → ℂ} (hH : μ + a * H = (1 + 2 * g) * H ^ 2)
    (hw : hexagonLinearization μ a g (fun _ => (H : ℂ)) w = fun i => (lam : ℂ) * w i)
    (h1 : lam ≠ a * H - 2 * (1 + 2 * g) * H ^ 2) (h2 : lam ≠ 2 * (g - 1) * H ^ 2 - 2 * a * H)
    (h3 : lam ≠ -(3 * a * H)) :
    (∀ i, (w i).re = 0) ∧ ∑ i, (w i).im = 0 ∧ ∀ i, lam * (w i).im = 0 := by
  rw [hexagon_eigen_iff hH] at hw
  have re : ∀ i, (lam - (2 * (g - 1) * H ^ 2 - 2 * a * H)) * (w i).re
      = (a * H - 2 * g * H ^ 2) * ∑ j, (w j).re := fun i => by
    have := sum_shift (fun j => (w j).re) i
    linear_combination -(hw i).1 + (a * H - 2 * g * H ^ 2) * this
  have im : ∀ i, -(a * H) * ∑ j, (w j).im = lam * (w i).im := fun i => by
    rw [← sum_shift (fun j => (w j).im) i]
    exact (hw i).2
  have sr : ∑ j, (w j).re = 0 := by
    have r0 := re 0
    have r1 := re 1
    have r2 := re 2
    have : (lam - (a * H - 2 * (1 + 2 * g) * H ^ 2)) * ∑ j, (w j).re = 0 := by
      rw [Fin.sum_univ_three] at r0 r1 r2 ⊢
      linear_combination r0 + r1 + r2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)
  have si : ∑ j, (w j).im = 0 := by
    have r0 := im 0
    have r1 := im 1
    have r2 := im 2
    have : (lam + 3 * a * H) * ∑ j, (w j).im = 0 := by
      rw [Fin.sum_univ_three] at r0 r1 r2 ⊢
      linear_combination -r0 - r1 - r2
    exact (mul_eq_zero.1 this).resolve_left fun h => h3 (by linear_combination h)
  refine ⟨fun i => ?_, si, fun i => ?_⟩
  · have := re i
    rw [sr, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h2)
  · rw [← im i, si, mul_zero]

private theorem hexagon_mode_mk (hH : μ + a * H = (1 + 2 * g) * H ^ 2) :
    (hexagonLinearization μ a g (fun _ => (H : ℂ)) ![1, 1, 1]
        = fun i => ((a * H - 2 * (1 + 2 * g) * H ^ 2 : ℝ) : ℂ) * ![1, 1, 1] i) ∧
      (hexagonLinearization μ a g (fun _ => (H : ℂ)) ![1, -1, 0]
        = fun i => ((2 * (g - 1) * H ^ 2 - 2 * a * H : ℝ) : ℂ) * ![1, -1, 0] i) ∧
      (hexagonLinearization μ a g (fun _ => (H : ℂ)) ![I, I, I]
        = fun i => ((-(3 * a * H) : ℝ) : ℂ) * ![I, I, I] i) ∧
      (hexagonLinearization μ a g (fun _ => (H : ℂ)) ![I, -I, 0]
        = fun i => ((0 : ℝ) : ℂ) * ![I, -I, 0] i) := by
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (1 : Fin 3) + 2 = 0 := rfl
  have e3 : (2 : Fin 3) + 1 = 0 := rfl
  have e4 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [hexagon_eigen_iff hH]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;> simp [e1, e2, e3, e4] <;> ring

/-- **The eigenvalues of the hexagons**: `aH - 2(1 + 2g)H²`, `2(g - 1)H² - 2aH`, `-3aH`, and
`0` (the shifts of the pattern). -/
theorem hexagon_eigenvalue_iff (hH : μ + a * H = (1 + 2 * g) * H ^ 2) :
    (∃ w, w ≠ 0 ∧
        hexagonLinearization μ a g (fun _ => (H : ℂ)) w = fun i => (lam : ℂ) * w i)
      ↔ lam = a * H - 2 * (1 + 2 * g) * H ^ 2 ∨ lam = 2 * (g - 1) * H ^ 2 - 2 * a * H
        ∨ lam = -(3 * a * H) ∨ lam = 0 := by
  constructor
  · rintro ⟨w, hw0, hw⟩
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨c1, c2, c3, c4⟩ := hc
    obtain ⟨hr, -, hi⟩ := hexagon_modes hH hw c1 c2 c3
    exact hw0 (funext fun i => Complex.ext (hr i) ((mul_eq_zero.1 (hi i)).resolve_left c4))
  · obtain ⟨m1, m2, m3, m4⟩ := hexagon_mode_mk (μ := μ) (a := a) (g := g) hH
    have mk : ∀ w : Fin 3 → ℂ, w 0 ≠ 0 → w ≠ 0 := fun w h e => h (by rw [e]; rfl)
    rintro (h | h | h | h) <;> subst h
    exacts [⟨_, mk _ one_ne_zero, m1⟩, ⟨_, mk _ one_ne_zero, m2⟩, ⟨_, mk _ I_ne_zero, m3⟩,
      ⟨_, mk _ I_ne_zero, m4⟩]

private theorem hexagon_stable_iff_rate (ha : 0 < a) (hH0 : 0 < H)
    (hH : μ + a * H = (1 + 2 * g) * H ^ 2) :
    IsStablePattern μ a g (fun _ => (H : ℂ))
      ↔ a * H - 2 * (1 + 2 * g) * H ^ 2 < 0 ∧ 2 * (g - 1) * H ^ 2 - 2 * a * H < 0 := by
  have aH : 0 < a * H := mul_pos ha hH0
  obtain ⟨m1, m2, -, -⟩ := hexagon_mode_mk (μ := μ) (a := a) (g := g) hH
  have notShift : ∀ w : Fin 3 → ℂ, w 0 = 1 → ∀ φ : Fin 3 → ℝ,
      w ≠ fun i => I * φ i * (H : ℂ) := fun w h φ e => by
    have := congrArg Complex.re (congrFun e 0)
    simp [h] at this
  have ne : ∀ w : Fin 3 → ℂ, w 0 = 1 → w ≠ 0 := fun w h e => by
    rw [e] at h
    exact zero_ne_one h
  constructor
  · intro h
    refine ⟨?_, ?_⟩ <;> by_contra hc <;> rw [not_lt] at hc
    · obtain ⟨-, φ, -, e⟩ := h _ _ m1 (ne _ rfl) hc
      exact notShift _ rfl φ e
    · obtain ⟨-, φ, -, e⟩ := h _ _ m2 (ne _ rfl) hc
      exact notShift _ rfl φ e
  · rintro ⟨h1, h2⟩ lam w hw hw0 hlam
    obtain ⟨hr, hs, hi⟩ := hexagon_modes hH hw (by intro e; linarith) (by intro e; linarith)
      (by intro e; linarith)
    refine ⟨?_, fun i => (w i).im / H, ?_, funext fun i => ?_⟩
    · by_contra hl
      exact hw0 (funext fun i =>
        Complex.ext (hr i) ((mul_eq_zero.1 (hi i)).resolve_left hl))
    · simp only [div_eq_mul_inv, ← Finset.sum_mul, hs, zero_mul]
    · have H0 : (H : ℂ) ≠ 0 := ofReal_ne_zero.2 hH0.ne'
      have : w i = I * (w i).im := Complex.ext (by simp [hr i]) (by simp)
      rw [ofReal_div, mul_assoc, div_mul_cancel₀ _ H0]
      exact this

/-- **The larger hexagon is stable exactly for
`-a²/(4(1 + 2g)) < μ < a²(g + 2)/(g - 1)²`.** -/
theorem largerHexagon_stable_iff (ha : 0 < a) (hg : 1 < g)
    (hμ : -(a ^ 2 / (4 * (1 + 2 * g))) ≤ μ) :
    IsStablePattern μ a g (fun _ => (largerHexagon μ a g : ℂ))
      ↔ -(a ^ 2 / (4 * (1 + 2 * g))) < μ ∧ μ < a ^ 2 * (g + 2) / (g - 1) ^ 2 := by
  have g0 : 0 < g - 1 := sub_pos.2 hg
  have g2 : 0 < 1 + 2 * g := by linarith
  obtain ⟨e, d, dnn⟩ := largerHexagon_spec g2 hμ
  set H := largerHexagon μ a g with hHdef
  have s0 := Real.sqrt_nonneg (a ^ 2 + 4 * (1 + 2 * g) * μ)
  have H0 : 0 < H := by
    have : 0 < 2 * (1 + 2 * g) * H := by linarith
    exact pos_of_mul_pos_right this (by positivity)
  have first : a * H - 2 * (1 + 2 * g) * H ^ 2 < 0 ↔ -(a ^ 2 / (4 * (1 + 2 * g))) < μ := by
    have r : a * H - 2 * (1 + 2 * g) * H ^ 2
        = -(H * √(a ^ 2 + 4 * (1 + 2 * g) * μ)) := by
      rw [← d]
      ring
    have q : -(a ^ 2 / (4 * (1 + 2 * g))) < μ ↔ 0 < a ^ 2 + 4 * (1 + 2 * g) * μ := by
      rw [← neg_div, div_lt_iff₀ (by positivity)]
      constructor <;> intro h <;> linarith
    rw [r, neg_neg_iff_pos, mul_pos_iff_of_pos_left H0, Real.sqrt_pos, q]
  have second : 2 * (g - 1) * H ^ 2 - 2 * a * H < 0 ↔ μ < a ^ 2 * (g + 2) / (g - 1) ^ 2 := by
    have r : 2 * (g - 1) * H ^ 2 - 2 * a * H = 2 * H * ((g - 1) * H - a) := by ring
    have h2H : 0 < 2 * H := by positivity
    rw [r, show ∀ y, 2 * H * y < 0 ↔ y < 0 from fun y =>
      ⟨fun h => neg_of_mul_neg_right h h2H.le, mul_neg_of_pos_of_neg h2H⟩, sub_neg, lt_div_iff₀ (pow_pos g0 2)]
    set b := (g - 1) * H with hb
    have b0 : 0 < b := mul_pos g0 H0
    -- `μ (g-1)² - a² (g+2) = (b - a) ((1+2g) (b+a) - a (g-1))`
    have key : μ * (g - 1) ^ 2 - a ^ 2 * (g + 2)
        = (b - a) * ((1 + 2 * g) * b + a * (g + 2)) := by
      rw [hb]
      linear_combination (g - 1) ^ 2 * e
    have pos : 0 < (1 + 2 * g) * b + a * (g + 2) := by
      have : 0 < g + 2 := by linarith
      positivity
    rw [← sub_neg (a := μ * (g - 1) ^ 2), key, ← sub_neg (a := b)]
    exact ⟨fun h => mul_neg_of_neg_of_pos h pos, fun h => neg_of_mul_neg_left h pos.le⟩
  rw [hexagon_stable_iff_rate ha H0 e, first, second]

/-- **Hysteresis**: for `a²/(g - 1)² < μ < a²(g + 2)/(g - 1)²` both the rolls and the hexagons
are stable. -/
theorem rolls_and_hexagons_stable (ha : 0 < a) (hg : 1 < g) (h1 : a ^ 2 / (g - 1) ^ 2 < μ)
    (h2 : μ < a ^ 2 * (g + 2) / (g - 1) ^ 2) :
    IsStablePattern μ a g (rollState μ) ∧
      IsStablePattern μ a g (fun _ => (largerHexagon μ a g : ℂ)) := by
  have μ0 : 0 < μ := lt_of_le_of_lt (by positivity) h1
  have fold : -(a ^ 2 / (4 * (1 + 2 * g))) < μ := by
    have : 0 < 4 * (1 + 2 * g) := by linarith
    have : 0 ≤ a ^ 2 / (4 * (1 + 2 * g)) := by positivity
    linarith
  exact ⟨(rolls_stable_iff μ0 ha hg).2 h1,
    (largerHexagon_stable_iff ha hg fold.le).2 ⟨fold, h2⟩⟩

/-- Below the threshold, `μ < 0`, the state without pattern is stable; with
`exists_hexagon_iff` and `largerHexagon_stable_iff` it coexists with stable hexagons. -/
theorem zero_stable (hμ : μ < 0) (a g : ℝ) : IsStablePattern μ a g 0 := by
  intro lam w hw hw0 hlam
  refine absurd (funext fun i => ?_) hw0
  have h := congrFun hw i
  simp only [hexagonLinearization, Pi.zero_apply, map_zero, mul_zero, add_zero, zero_mul,
    ofReal_zero, sub_zero] at h
  have : ((μ - lam : ℝ) : ℂ) * w i = 0 := by
    push_cast
    linear_combination h
  exact (mul_eq_zero.1 this).resolve_left (ofReal_ne_zero.2 (by linarith))

/-! ### Below the fold -/

private theorem cubic_le (hg : 0 ≤ g) (a p q r : ℝ) :
    3 * a * (p * q * r) ≤ a ^ 2 / (4 * (1 + 2 * g)) * (p ^ 2 + q ^ 2 + r ^ 2)
      + ((p ^ 2) ^ 2 + (q ^ 2) ^ 2 + (r ^ 2) ^ 2
        + 2 * g * (p ^ 2 * q ^ 2 + q ^ 2 * r ^ 2 + r ^ 2 * p ^ 2)) := by
  set x := p ^ 2 with hx
  set y := q ^ 2 with hy
  set z := r ^ 2 with hz
  have x0 : 0 ≤ x := sq_nonneg _
  have y0 : 0 ≤ y := sq_nonneg _
  have z0 : 0 ≤ z := sq_nonneg _
  set S := x + y + z with hS
  set Q := x ^ 2 + y ^ 2 + z ^ 2 + 2 * g * (x * y + y * z + z * x) with hQ
  have S0 : 0 ≤ S := by positivity
  have Q0 : 0 ≤ Q := by positivity
  have c : 0 < 4 * (1 + 2 * g) := by linarith
  have one : 9 * (x * y * z) ≤ S * (x ^ 2 + y ^ 2 + z ^ 2) := by
    nlinarith [mul_nonneg x0 (sq_nonneg (y - z)), mul_nonneg y0 (sq_nonneg (z - x)),
      mul_nonneg z0 (sq_nonneg (x - y)), mul_nonneg S0 (sq_nonneg (x - y)),
      mul_nonneg S0 (sq_nonneg (y - z)), mul_nonneg S0 (sq_nonneg (z - x))]
  have two : 9 * (x * y * z) ≤ S * (x * y + y * z + z * x) := by
    nlinarith [mul_nonneg x0 (sq_nonneg (y - z)), mul_nonneg y0 (sq_nonneg (z - x)),
      mul_nonneg z0 (sq_nonneg (x - y))]
  have prod : 9 * (1 + 2 * g) * (x * y * z) ≤ S * Q := by
    rw [hQ]
    linear_combination one + 2 * g * two
  set U := a ^ 2 / (4 * (1 + 2 * g)) * S with hU
  have U0 : 0 ≤ U := by positivity
  have sq : (3 * a * (p * q * r)) ^ 2 ≤ 4 * U * Q := by
    have e1 : (3 * a * (p * q * r)) ^ 2
        = a ^ 2 / (1 + 2 * g) * (9 * (1 + 2 * g) * (x * y * z)) := by
      rw [hx, hy, hz]
      field_simp
      ring
    have e2 : 4 * U * Q = a ^ 2 / (1 + 2 * g) * (S * Q) := by
      rw [hU]
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left prod (div_nonneg (sq_nonneg _) (by linarith))
  refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (add_nonneg U0 Q0))
  nlinarith [sq_nonneg (U - Q)]

/-- **Below the fold the pattern dies out**: for `μ < -a²/(4(1 + 2g))` the sum `∑ |A_i|²`
decays exponentially. -/
theorem IsRollHexagonSolution.sum_normSq_le (h : IsRollHexagonSolution μ a g A) (hg : 0 ≤ g)
    (ht : 0 ≤ t) :
    ∑ i, normSq (A t i) ≤ (∑ i, normSq (A 0 i))
      * Real.exp (2 * (μ + a ^ 2 / (4 * (1 + 2 * g))) * t) := by
  have d : ∀ s, 0 ≤ s → HasDerivAt (fun s => ∑ i, normSq (A s i))
      (∑ i, 2 * ((A s i).re * (hexagonRate μ a g (A s) i).re
        + (A s i).im * (hexagonRate μ a g (A s) i).im)) s := fun s hs =>
    HasDerivAt.fun_sum fun i _ => hasDerivAt_normSq (h s hs i)
  have main := le_mul_exp_neg_of_hasDerivAt (T := t)
    (c := -(2 * (μ + a ^ 2 / (4 * (1 + 2 * g))))) (fun s hs => d s hs.1) (fun s _ => ?_)
    (t := t) ⟨ht, le_rfl⟩
  · rwa [neg_neg] at main
  set z := A s
  have key := cubic_le hg |a| ‖z 0‖ ‖z 1‖ ‖z 2‖
  simp only [← normSq_eq_norm_sq, sq_abs] at key
  have re : a * (z 0 * z 1 * z 2).re ≤ |a| * (‖z 0‖ * ‖z 1‖ * ‖z 2‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans_eq ?_) (abs_nonneg _)
    rw [norm_mul, norm_mul]
  have id : ∑ i, 2 * ((z i).re * (hexagonRate μ a g z i).re
        + (z i).im * (hexagonRate μ a g z i).im)
      = 2 * (μ * (normSq (z 0) + normSq (z 1) + normSq (z 2)) + 3 * (a * (z 0 * z 1 * z 2).re)
        - (normSq (z 0) ^ 2 + normSq (z 1) ^ 2 + normSq (z 2) ^ 2
          + 2 * g * (normSq (z 0) * normSq (z 1) + normSq (z 1) * normSq (z 2)
            + normSq (z 2) * normSq (z 0)))) := by
    have e1 : (1 : Fin 3) + 1 = 2 := rfl
    have e2 : (1 : Fin 3) + 2 = 0 := rfl
    have e3 : (2 : Fin 3) + 1 = 0 := rfl
    have e4 : (2 : Fin 3) + 2 = 1 := rfl
    simp only [Fin.sum_univ_three, hexagonRate, zero_add, e1, e2, e3, e4, normSq_apply, add_re,
      add_im, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
    ring
  rw [id, Fin.sum_univ_three]
  linarith

/-- **Below the fold all solutions tend to zero.** -/
theorem IsRollHexagonSolution.tendsto_zero (h : IsRollHexagonSolution μ a g A) (hg : 0 ≤ g)
    (hμ : μ < -(a ^ 2 / (4 * (1 + 2 * g)))) (i : Fin 3) :
    Tendsto (fun t => A t i) atTop (𝓝 0) := by
  have rate : 2 * (μ + a ^ 2 / (4 * (1 + 2 * g))) < 0 := by linarith
  have lim : Tendsto (fun t => (∑ i, normSq (A 0 i))
      * Real.exp (2 * (μ + a ^ 2 / (4 * (1 + 2 * g))) * t)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg rate)
    simpa using this.const_mul (∑ i, normSq (A 0 i))
  have sq : Tendsto (fun t => normSq (A t i)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => normSq_nonneg _) ?_ lim
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (Finset.single_le_sum (fun j _ => normSq_nonneg (A t j)) (Finset.mem_univ i)).trans
      (h.sum_normSq_le hg ht)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have := sq.sqrt
  rw [Real.sqrt_zero] at this
  refine this.congr fun t => ?_
  rw [normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

end PhysicsMath.StatisticalMechanics.SelfOrganization
