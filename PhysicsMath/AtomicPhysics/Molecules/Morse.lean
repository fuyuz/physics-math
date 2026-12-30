module

public import PhysicsMath.Mathematics.LaguerreRealIndex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Vibration of a diatomic molecule: the Morse potential

The potential `V(x) = D((1 - e^{-ax})² - 1)` of the distance `x` from equilibrium has a minimum of
depth `D` and tends to `0` when the molecule dissociates. With `λ = √(2mD)/(aħ)` and
`ξ = 2λ e^{-ax}` the functions `ξ^{λ-n-1/2} e^{-ξ/2} L_n^{(2λ-2n-1)}(ξ)` with `n < λ - 1/2` are
square integrable solutions of the Schrödinger equation with the energies
`E_n = -(ħ²a²/2m)(λ - n - 1/2)² = -D + ħω(n + 1/2) - (ħω(n + 1/2))²/(4D)`, `ω = a √(2D/m)`.

The rule of Bohr and Sommerfeld gives the same levels, see
`QuantumMechanics/Semiclassics/ExactQuantization.lean`.

## Physical assumptions
The potential and the reduction of the two nuclei to one particle of mass `m` on the whole line are
inputs that describe a system; no postulate is added.

## Main results
- `morse_schroedinger`: **the functions solve `-ħ²ψ''/(2m) + Vψ = E_n ψ`**
- `memLp_morseState`, `morseState_ne_zero`: they are square integrable and not zero
- `morseEnergy_eq`: the levels as the harmonic ones with a quadratic correction
- `finite_morseLevels`: **there are only finitely many of these levels**

## Not covered
That there are no other square integrable solutions with `E < 0`, orthogonality and
normalization, the continuum `E ≥ 0`, rotation–vibration coupling.

## References
- P. M. Morse, *Diatomic Molecules According to the Wave Mechanics. II. Vibrational Levels*,
  Phys. Rev. **34**, 57 (1929)
-/

@[expose] public section

open MeasureTheory Set Polynomial Real

namespace PhysicsMath.AtomicPhysics.Molecules

open Mathematics

/-- The **Morse potential** `D((1 - e^{-ax})² - 1)`. -/
noncomputable def morsePotential (D a x : ℝ) : ℝ := D * ((1 - exp (-a * x)) ^ 2 - 1)

/-- The parameter `λ = √(2mD)/(aħ)`. -/
noncomputable def morseParameter (ħ m D a : ℝ) : ℝ := √(2 * m * D) / (a * ħ)

/-- The level `E_n = -(ħ²a²/2m)(λ - n - 1/2)²`. -/
noncomputable def morseEnergy (ħ m D a : ℝ) (n : ℕ) : ℝ :=
  -(ħ ^ 2 * a ^ 2 / (2 * m)) * (morseParameter ħ m D a - n - 1 / 2) ^ 2

/-- The function `ξ^s e^{-ξ/2} L_n^{(2s)}(ξ)`. -/
noncomputable def morseProfile (n : ℕ) (s ξ : ℝ) : ℝ :=
  ξ ^ s * exp (-ξ / 2) * (realLaguerre n (2 * s)).eval ξ

/-- The **state** `ψ_n(x) = ξ^s e^{-ξ/2} L_n^{(2s)}(ξ)` with `ξ = 2λ e^{-ax}` and
`s = λ - n - 1/2`. -/
noncomputable def morseState (ħ m D a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  morseProfile n (morseParameter ħ m D a - n - 1 / 2)
    (2 * morseParameter ħ m D a * exp (-a * x))

private theorem hasDerivAt_xi (lam a x : ℝ) :
    HasDerivAt (fun x => 2 * lam * exp (-a * x)) (-a * (2 * lam * exp (-a * x))) x := by
  have h := (((hasDerivAt_id x).const_mul (-a)).exp).const_mul (2 * lam)
  refine h.congr_deriv ?_
  simp only [id_eq]
  ring

/-- With `θ = ξ d/dξ`: `θ(ξ^s e^{-ξ/2} q) = ξ^s e^{-ξ/2} ((s - ξ/2) q + ξ q')`. -/
private theorem hasDerivAt_weighted (q : ℝ[X]) (s : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (fun ξ => ξ ^ s * exp (-ξ / 2) * q.eval ξ)
      (ξ ^ s * exp (-ξ / 2) * ((C s - C (1 / 2) * X) * q + X * derivative q).eval ξ / ξ) ξ := by
  have h := ((hasDerivAt_rpow_const (p := s) (Or.inl hξ.ne')).mul
    ((hasDerivAt_neg ξ).div_const 2).exp).mul (q.hasDerivAt ξ)
  refine h.congr_deriv ?_
  have e : ξ ^ (s - 1) = ξ ^ s / ξ := by rw [rpow_sub hξ, rpow_one]
  have := hξ.ne'
  simp only [Pi.mul_apply, eval_add, eval_mul, eval_sub, eval_C, eval_X, e]
  field_simp
  ring

/-- **The Schrödinger equation of the Morse oscillator**: `-ħ²ψ''/(2m) + Vψ = E_n ψ`, for
`n < λ - 1/2`. -/
theorem morse_schroedinger {ħ m D a : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hD : 0 < D) (ha : 0 < a)
    {n : ℕ} (hn : (n : ℝ) < morseParameter ħ m D a - 1 / 2) :
    ∃ ψ' ψ'' : ℝ → ℝ,
      (∀ x, HasDerivAt (morseState ħ m D a n) (ψ' x) x) ∧
      (∀ x, HasDerivAt ψ' (ψ'' x) x) ∧
      ∀ x, -(ħ ^ 2 / (2 * m)) * ψ'' x + morsePotential D a x * morseState ħ m D a n x
        = morseEnergy ħ m D a n * morseState ħ m D a n x := by
  set lam := morseParameter ħ m D a with hlam
  set s := lam - n - 1 / 2 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hlam0 : 0 < lam := by
    rw [hlam, morseParameter]
    exact div_pos (sqrt_pos.2 (by positivity)) (mul_pos ha hħ)
  set L := realLaguerre n (2 * s) with hL
  set L1 := (C s - C (1 / 2) * X) * L + X * derivative L with hL1
  set L2 := (C s - C (1 / 2) * X) * L1 + X * derivative L1 with hL2
  set ξ : ℝ → ℝ := fun x => 2 * lam * exp (-a * x) with hξ
  have hξ0 : ∀ x, 0 < ξ x := fun x => mul_pos (mul_pos two_pos hlam0) (exp_pos _)
  set w : ℝ → ℝ := fun t => t ^ s * exp (-t / 2) with hw
  have hstep : ∀ (q : ℝ[X]) (x : ℝ), HasDerivAt (fun x => w (ξ x) * q.eval (ξ x))
      (-a * (w (ξ x) * ((C s - C (1 / 2) * X) * q + X * derivative q).eval (ξ x))) x := by
    intro q x
    have h := (hasDerivAt_weighted q s (hξ0 x)).comp x (hasDerivAt_xi lam a x)
    refine h.congr_deriv ?_
    have := (hξ0 x).ne'
    change _ / ξ x * (-a * ξ x) = _
    simp only [hw]
    field_simp
  have hstate : morseState ħ m D a n = fun x => w (ξ x) * L.eval (ξ x) := rfl
  refine ⟨fun x => -a * (w (ξ x) * L1.eval (ξ x)),
    fun x => -a * (-a * (w (ξ x) * L2.eval (ξ x))), fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [hstate]
    exact hstep L x
  · exact (hstep L1 x).const_mul (-a)
  have hode := congrArg (fun p : ℝ[X] => p.eval (ξ x))
    (realLaguerre_equation n (α := 2 * s) (by linarith))
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_zero, ← hL] at hode
  have key : L2.eval (ξ x) = (ξ x ^ 2 / 4 - lam * ξ x + s ^ 2) * L.eval (ξ x) := by
    have hlam' : lam = s + n + 1 / 2 := by rw [hs]; ring
    simp only [hL2, hL1, derivative_add, derivative_mul, derivative_sub, derivative_C,
      derivative_X, eval_add, eval_mul, eval_sub, eval_C, eval_X, zero_mul,
      zero_add, zero_sub, eval_neg, mul_one, one_mul]
    rw [hlam']
    linear_combination (ξ x) * hode
  have hV : morsePotential D a x = ħ ^ 2 * a ^ 2 / (2 * m) * (ξ x ^ 2 / 4 - lam * ξ x) := by
    have hD' : D = ħ ^ 2 * a ^ 2 / (2 * m) * lam ^ 2 := by
      rw [hlam, morseParameter, div_pow, sq_sqrt (by positivity)]
      have := hħ.ne'
      have := hm.ne'
      have := ha.ne'
      field_simp
    have e : exp (-a * x) = ξ x / (2 * lam) := by
      rw [hξ]
      have := hlam0.ne'
      field_simp
    rw [morsePotential, e]
    have := hlam0.ne'
    conv_lhs => rw [hD']
    field_simp
    ring
  rw [hstate, hV, morseEnergy, ← hlam, ← hs]
  dsimp only
  rw [key]
  ring

/-- **The states with `n < λ - 1/2` are square integrable.** -/
theorem memLp_morseState {ħ m D a : ℝ} (ha : 0 < a) {n : ℕ}
    (hn : (n : ℝ) < morseParameter ħ m D a - 1 / 2) :
    MemLp (morseState ħ m D a n) 2 := by
  set lam := morseParameter ħ m D a with hlam
  set s := lam - n - 1 / 2 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hlam0 : 0 < lam := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  set ξ : ℝ → ℝ := fun x => 2 * lam * exp (-a * x) with hξ
  have hξ0 : ∀ x, 0 < ξ x := fun x => mul_pos (mul_pos two_pos hlam0) (exp_pos _)
  set L := realLaguerre n (2 * s) with hL
  have hcont : Continuous (morseState ħ m D a n) := by
    have hc : Continuous ξ := by fun_prop
    exact ((hc.rpow_const fun x => Or.inr hs0.le).mul
      (continuous_exp.comp (hc.neg.div_const 2))).mul (L.continuous.comp hc)
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  -- the integral in the variable `ξ`
  have hint : IntegrableOn (fun t => t ^ (2 * s - 1) * exp (-t) * (L ^ 2).eval t / a)
      (Ioi 0) := by
    have hq : ∀ q : ℝ[X], IntegrableOn (fun t => t ^ (2 * s - 1) * exp (-t) * q.eval t)
        (Ioi 0) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [eval_add, mul_add]
        exact hp.add hq
      | monomial k c =>
        have hk : 0 < 2 * s + k := by
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith
        refine IntegrableOn.congr_fun ((GammaIntegral_convergent hk).const_mul c)
          (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
        rw [eval_monomial, show 2 * s + k - 1 = (2 * s - 1) + k by ring, rpow_add ht,
          rpow_natCast]
        ring
    exact (hq (L ^ 2)).div_const a
  have himg : ξ '' univ = Ioi 0 := by
    rw [image_univ]
    ext t
    constructor
    · rintro ⟨x, rfl⟩
      exact hξ0 x
    · intro (ht : 0 < t)
      refine ⟨-log (t / (2 * lam)) / a, ?_⟩
      have h2 : 0 < 2 * lam := by positivity
      have e : -a * (-log (t / (2 * lam)) / a) = log (t / (2 * lam)) := by
        have := ha.ne'
        field_simp
      simp only [hξ, e, exp_log (div_pos ht h2)]
      field_simp
  have hinj : InjOn ξ univ := by
    intro x _ y _ h
    have h' := exp_injective (mul_left_cancel₀ (by positivity : (2 : ℝ) * lam ≠ 0) h)
    exact mul_left_cancel₀ (neg_ne_zero.2 ha.ne') h'
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hasDerivAt_xi lam a x).hasDerivWithinAt) hinj
    (fun t => t ^ (2 * s - 1) * exp (-t) * (L ^ 2).eval t / a)).1 (by rwa [himg])
  rw [integrableOn_univ] at h
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  have h0 := hξ0 x
  have e1 : ξ x ^ (2 * s - 1) = (ξ x ^ s) ^ 2 / ξ x := by
    rw [rpow_sub h0, rpow_one, mul_comm, rpow_mul h0.le, rpow_two]
  have e2 : exp (-ξ x) = exp (-ξ x / 2) ^ 2 := by
    rw [sq, ← exp_add]
    congr 1
    ring
  have e3 : morseState ħ m D a n x = ξ x ^ s * exp (-ξ x / 2) * L.eval (ξ x) := rfl
  have e4 : |-a * (2 * lam * exp (-a * x))| = a * ξ x := by
    change |-a * ξ x| = a * ξ x
    rw [neg_mul, abs_neg, abs_of_pos (mul_pos ha h0)]
  change |-a * (2 * lam * exp (-a * x))| * (ξ x ^ (2 * s - 1) * exp (-ξ x)
    * (L ^ 2).eval (ξ x) / a) = morseState ħ m D a n x ^ 2
  rw [e4, e1, e2, e3, eval_pow]
  have := h0.ne'
  have := ha.ne'
  field_simp

/-- The states are not zero. -/
theorem morseState_ne_zero {ħ m D a : ℝ} (ha : a ≠ 0) {n : ℕ}
    (hn : (n : ℝ) < morseParameter ħ m D a - 1 / 2) : morseState ħ m D a n ≠ 0 := by
  intro h
  set lam := morseParameter ħ m D a with hlam
  set s := lam - n - 1 / 2 with hs
  have hlam0 : 0 < lam := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  set L := realLaguerre n (2 * s) with hL
  have hL0 : ∀ t ∈ Ioi (0 : ℝ), L.eval t = 0 := by
    intro t (ht : 0 < t)
    have h2 : 0 < 2 * lam := by positivity
    have h' := congrFun h (-log (t / (2 * lam)) / a)
    have e : -a * (-log (t / (2 * lam)) / a) = log (t / (2 * lam)) := by field_simp
    have e' : 2 * lam * (t / (2 * lam)) = t := by field_simp
    rw [morseState, ← hlam, ← hs, e, exp_log (div_pos ht h2), e', morseProfile,
      Pi.zero_apply] at h'
    exact (mul_eq_zero.1 h').resolve_left
      (mul_ne_zero (rpow_pos_of_pos ht _).ne' (exp_pos _).ne')
  have hL' : L = 0 := eq_zero_of_infinite_isRoot L
    ((Ioi_infinite (0 : ℝ)).mono fun t ht => hL0 t ht)
  have h0 := eval_zero_realLaguerre n (2 * s)
  rw [← hL, hL', eval_zero] at h0
  exact zero_ne_one h0

/-- **The levels** are those of the harmonic oscillator with `ω = a√(2D/m)` with a quadratic
correction: `E_n = -D + ħω(n + 1/2) - (ħω(n + 1/2))²/(4D)`. -/
theorem morseEnergy_eq {ħ m D a : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hD : 0 < D) (ha : 0 < a)
    (n : ℕ) :
    morseEnergy ħ m D a n = -D + ħ * (a * √(2 * D / m)) * (n + 1 / 2)
      - (ħ * (a * √(2 * D / m)) * (n + 1 / 2)) ^ 2 / (4 * D) := by
  set lam := morseParameter ħ m D a with hlam
  have hlam0 : 0 < lam := by
    rw [hlam, morseParameter]
    exact div_pos (sqrt_pos.2 (by positivity)) (mul_pos ha hħ)
  have hω : ħ * (a * √(2 * D / m)) = 2 * D / lam := by
    rw [eq_div_iff hlam0.ne', hlam, morseParameter]
    have h : √(2 * D / m) * √(2 * m * D) = 2 * D := by
      rw [← sqrt_mul (by positivity), show 2 * D / m * (2 * m * D) = (2 * D) ^ 2 by
        have := hm.ne'
        field_simp,
        sqrt_sq (by positivity)]
    have := hħ.ne'
    have := ha.ne'
    field_simp
    rw [show 2 * D * m = 2 * m * D by ring]
    linear_combination h
  have hK : ħ ^ 2 * a ^ 2 / (2 * m) = D / lam ^ 2 := by
    rw [hlam, morseParameter, div_pow, sq_sqrt (by positivity)]
    have := hħ.ne'
    have := hm.ne'
    have := ha.ne'
    have := hD.ne'
    field_simp
  rw [morseEnergy, ← hlam, hω, hK]
  have := hlam0.ne'
  have := hD.ne'
  field_simp
  ring

/-- **There are only finitely many levels** with `n < λ - 1/2`. -/
theorem finite_morseLevels (ħ m D a : ℝ) :
    {n : ℕ | (n : ℝ) < morseParameter ħ m D a - 1 / 2}.Finite := by
  refine (Set.finite_Iic ⌊morseParameter ħ m D a⌋₊).subset fun n (hn : (n : ℝ) < _) => ?_
  exact Nat.le_floor (by linarith)

end PhysicsMath.AtomicPhysics.Molecules
