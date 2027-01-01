module

public import PhysicsMath.AtomicPhysics.Molecules.Morse
public import PhysicsMath.ClassicalMechanics.Kepler.Period
public import PhysicsMath.Mathematics.SecondOrderLinear
public import PhysicsMath.Mathematics.SemicircleIntegral
public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Eigenfunctions
public import PhysicsMath.QuantumMechanics.Hydrogen.ExcitedStates

/-!
# Where the rule of Bohr and Sommerfeld is exact

For the harmonic oscillator, the Morse potential and the Coulomb potential the integral
`∫ p dx` between the turning points is elementary, and the rule `∫ p dx = πħ(n + 1/2)` gives
exactly the energy levels of the Schrödinger equation. For the Coulomb potential this needs
Langer's replacement of `l(l + 1)` by `(l + 1/2)²` in the centrifugal term.

In the three cases the derivative of `2 ∫ p dx` with respect to the energy is the period of the
classical motion.

## Physical assumptions
- The rule `∫ p dx = πħ(n + 1/2)` is a quantization rule, taken as a definition of the
  semiclassical levels; it is an approximation in general. That it is exact here is a theorem.
- Langer's replacement `L = ħ(l + 1/2)` is an input.
- The potentials are inputs that describe the systems. Their classical motion obeys Newton's
  equation; for the inverse-square law, the principle of stationary action
  (`Lagrangian/Postulates.lean`).

## Main definitions
- `oscillatorAction`, `morseAction`, `coulombAction`: `∫ p dx` between the turning points
- `morseOrbit`: the bounded classical motion in the Morse potential

## Main results
- `oscillatorAction_eq_iff`: the levels of the oscillator
- `morseAction_eq_iff`, `setOf_morseAction_eq`: the levels of the Morse potential and their number
- `coulombAction_langer_eq_iff`: the levels of hydrogen
- `coulombAction_ne_of_sqrt`: with `L = ħ√(l(l + 1))` they are not obtained
- `hasDerivAt_oscillatorAction`, `periodic_of_oscillator`
- `hasDerivAt_morseAction`, `morseOrbit_newton`, `periodic_morseOrbit`
- `hasDerivAt_coulombAction`, `periodic_of_coulombAction`: Kepler's third law

## References
- A. Sommerfeld, *Zur Quantentheorie der Spektrallinien*, Ann. Phys. **356**, 1 (1916)
- H. A. Kramers, *Wellenmechanik und halbzahlige Quantisierung*, Z. Phys. **39**, 828 (1926)
- R. E. Langer, *On the Connection Formulas and the Solutions of the Wave Equation*, Phys. Rev.
  **51**, 669 (1937)
-/

@[expose] public section

open Real Set intervalIntegral

namespace PhysicsMath.QuantumMechanics.Semiclassics

open Mathematics HarmonicOscillator Hydrogen AtomicPhysics.Molecules
  ClassicalMechanics.Kepler ClassicalMechanics.Lagrangian

/-! ### The harmonic oscillator -/

/-- `∫ p dx` between the turning points `±√(2E/(mω²))` of the harmonic oscillator. -/
noncomputable def oscillatorAction (m ω E : ℝ) : ℝ :=
  ∫ x in (-√(2 * E / (m * ω ^ 2)))..√(2 * E / (m * ω ^ 2)),
    √(2 * m * (E - m * ω ^ 2 * x ^ 2 / 2))

theorem oscillatorAction_eq {m ω E : ℝ} (hm : 0 < m) (hω : 0 < ω) (hE : 0 ≤ E) :
    oscillatorAction m ω E = π * E / ω := by
  set A := √(2 * E / (m * ω ^ 2)) with hA
  have A2 : A ^ 2 = 2 * E / (m * ω ^ 2) := sq_sqrt (by positivity)
  have e : (fun x => √(2 * m * (E - m * ω ^ 2 * x ^ 2 / 2)))
      = fun x => m * ω * √(A ^ 2 - x ^ 2) := funext fun x => by
    have : 2 * m * (E - m * ω ^ 2 * x ^ 2 / 2) = (m * ω) ^ 2 * (A ^ 2 - x ^ 2) := by
      rw [A2]
      field_simp
    rw [this, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  rw [oscillatorAction, ← hA, e, intervalIntegral.integral_const_mul,
    integral_sqrt_sq_sub_sq (sqrt_nonneg _), ← hA, A2]
  field_simp

/-- **The oscillator**: `∫ p dx = πħ(n + 1/2)` exactly at the energies `ħω(n + 1/2)`. -/
theorem oscillatorAction_eq_iff (o : Oscillator) {E : ℝ} (hE : 0 ≤ E) (n : ℕ) :
    oscillatorAction o.mass o.freq E = π * o.hbar * (n + 1 / 2) ↔ E = energy o n := by
  have hω := o.freq_pos
  rw [oscillatorAction_eq o.mass_pos hω hE, HarmonicOscillator.energy, div_eq_iff hω.ne',
    show π * o.hbar * (n + 1 / 2) * o.freq = π * (o.hbar * o.freq * (n + 1 / 2)) by ring]
  exact mul_right_inj' pi_ne_zero

/-- `d(2∫p dx)/dE = 2π/ω`. -/
theorem hasDerivAt_oscillatorAction {m ω E : ℝ} (hm : 0 < m) (hω : 0 < ω) (hE : 0 < E) :
    HasDerivAt (fun e => 2 * oscillatorAction m ω e) (2 * π / ω) E := by
  have h : HasDerivAt (fun e => 2 * (π * e / ω)) (2 * π / ω) E := by
    refine ((((hasDerivAt_id E).const_mul π).div_const ω).const_mul 2).congr_deriv ?_
    rw [mul_one, mul_div_assoc]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hE] with e he
  rw [oscillatorAction_eq hm hω (le_of_lt he)]

/-- Every motion `x'' = -ω² x` has the period `2π/ω`. -/
theorem periodic_of_oscillator {ω : ℝ} (hω : 0 < ω) {x v : ℝ → ℝ}
    (h : IsSecondOrderSolution (fun _ => -ω ^ 2) x v) : Function.Periodic x (2 * π / ω) := by
  have hω' := hω.ne'
  have d : ∀ t, HasDerivAt (fun t => x 0 * cos (ω * t) + v 0 / ω * sin (ω * t))
      (-(x 0 * ω) * sin (ω * t) + v 0 * cos (ω * t)) t := fun t => by
    have l : HasDerivAt (fun t => ω * t) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    refine ((l.cos.const_mul (x 0)).add (l.sin.const_mul (v 0 / ω))).congr_deriv ?_
    field_simp
  have d' : ∀ t, HasDerivAt (fun t => -(x 0 * ω) * sin (ω * t) + v 0 * cos (ω * t))
      ((-ω ^ 2) • (x 0 * cos (ω * t) + v 0 / ω * sin (ω * t))) t := fun t => by
    have l : HasDerivAt (fun t => ω * t) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    refine ((l.sin.const_mul (-(x 0 * ω))).add (l.cos.const_mul (v 0))).congr_deriv ?_
    rw [smul_eq_mul]
    field_simp
    ring
  have e : IsSecondOrderSolution (fun _ => -ω ^ 2)
      (fun t => x 0 * cos (ω * t) + v 0 / ω * sin (ω * t))
      (fun t => -(x 0 * ω) * sin (ω * t) + v 0 * cos (ω * t)) :=
    ⟨d, by fun_prop, ∅, countable_empty, fun t _ => d' t⟩
  have eq := (h.ext e (isRegularCoefficient_of_continuous continuous_const) (x₀ := 0)
    (by simp) (by simp)).1
  intro t
  have s : ω * (t + 2 * π / ω) = ω * t + 2 * π := by
    rw [mul_add, mul_div_cancel₀ _ hω']
  rw [congrFun eq (t + 2 * π / ω), congrFun eq t, s, cos_add_two_pi, sin_add_two_pi]

/-! ### The Morse potential -/

/-- `∫ p dx` between the turning points of `morsePotential D a`, which are
`-log(1 ± s)/a` with `s = √(1 + E/D)`. -/
noncomputable def morseAction (m D a E : ℝ) : ℝ :=
  ∫ x in (-log (1 + √(1 + E / D)) / a)..(-log (1 - √(1 + E / D)) / a),
    √(2 * m * (E - morsePotential D a x))

private theorem morse_s {D E : ℝ} (hD : 0 < D) (hE : E ∈ Ioo (-D) 0) :
    0 < 1 + E / D ∧ √(1 + E / D) ^ 2 = 1 + E / D ∧ √(1 + E / D) < 1 := by
  have h1 : -1 < E / D := by
    rw [lt_div_iff₀ hD]
    linarith [hE.1]
  have h2 : E / D < 0 := div_neg_of_neg_of_pos hE.2 hD
  have p : 0 < 1 + E / D := by linarith
  refine ⟨p, sq_sqrt p.le, ?_⟩
  rw [sqrt_lt' one_pos]
  linarith

theorem morseAction_eq {m D a E : ℝ} (hm : 0 < m) (hD : 0 < D) (ha : 0 < a)
    (hE : E ∈ Ioo (-D) 0) :
    morseAction m D a E = π * √(2 * m) / a * (√D - √(-E)) := by
  obtain ⟨p, s2, s1⟩ := morse_s hD hE
  set s := √(1 + E / D) with hs
  have s0 : 0 ≤ s := sqrt_nonneg _
  have c : ContinuousOn (fun u => √(s ^ 2 - u ^ 2) / (1 - u))
      ((fun x => 1 - exp (-a * x)) '' uIcc (-log (1 + s) / a) (-log (1 - s) / a)) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    rintro _ ⟨x, -, rfl⟩
    rw [sub_sub_cancel]
    exact (exp_pos _).ne'
  have h := integral_comp_mul_deriv' (a := -log (1 + s) / a) (b := -log (1 - s) / a)
    (f := fun x => 1 - exp (-a * x)) (f' := fun x => a * exp (-a * x))
    (g := fun u => √(s ^ 2 - u ^ 2) / (1 - u))
    (fun x _ => by
      refine (((hasDerivAt_id x).const_mul (-a)).exp.const_sub 1).congr_deriv ?_
      simp only [id_eq]
      ring) (by fun_prop) c
  have end1 : 1 - exp (-a * (-log (1 + s) / a)) = -s := by
    have : -a * (-log (1 + s) / a) = log (1 + s) := by
      field_simp
    rw [this, exp_log (by linarith)]
    ring
  have end2 : 1 - exp (-a * (-log (1 - s) / a)) = s := by
    have : -a * (-log (1 - s) / a) = log (1 - s) := by
      field_simp
    rw [this, exp_log (by linarith)]
    ring
  simp only [end1, end2] at h
  rw [integral_sqrt_div_one_sub s0 s1] at h
  have e : (fun x => √(2 * m * (E - morsePotential D a x))) = fun x => √(2 * m * D) / a
      * (((fun u => √(s ^ 2 - u ^ 2) / (1 - u)) ∘ fun x => 1 - exp (-a * x)) x
        * (a * exp (-a * x))) := funext fun x => by
    have i : 2 * m * (E - morsePotential D a x)
        = (2 * m * D) * (s ^ 2 - (1 - exp (-a * x)) ^ 2) := by
      rw [s2, morsePotential]
      field_simp
      ring
    have ex := (exp_pos (-a * x)).ne'
    rw [i, sqrt_mul (by positivity), Function.comp_apply, sub_sub_cancel]
    field_simp
  have root : √D * √(1 - s ^ 2) = √(-E) := by
    rw [← sqrt_mul hD.le, s2]
    congr 1
    field_simp
    ring
  rw [morseAction, ← hs, e, intervalIntegral.integral_const_mul, h, ← root,
    sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * m)]
  ring

/-- **The Morse potential**: `∫ p dx = πħ(n + 1/2)` exactly at the levels of the Schrödinger
equation. -/
theorem morseAction_eq_iff {ħ m D a E : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hD : 0 < D) (ha : 0 < a)
    (hE : E ∈ Ioo (-D) 0) (n : ℕ) :
    morseAction m D a E = π * ħ * (n + 1 / 2)
      ↔ (n : ℝ) < morseParameter ħ m D a - 1 / 2 ∧ E = morseEnergy ħ m D a n := by
  set lam := morseParameter ħ m D a with hlam
  set k := a * ħ / √(2 * m) with hk
  have r2 : 0 < √(2 * m) := sqrt_pos.2 (by positivity)
  have k0 : 0 < k := div_pos (mul_pos ha hħ) r2
  have sD : √D = k * lam := by
    rw [hk, hlam, morseParameter, sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * m)]
    field_simp
  have en : morseEnergy ħ m D a n = -(k * (lam - n - 1 / 2)) ^ 2 := by
    rw [morseEnergy, ← hlam, hk, mul_pow, div_pow, sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * m)]
    ring
  have key : morseAction m D a E = π * ħ * (n + 1 / 2) ↔ √(-E) = k * (lam - n - 1 / 2) := by
    have e : morseAction m D a E - π * ħ * (n + 1 / 2)
        = π * ħ / k * (k * (lam - n - 1 / 2) - √(-E)) := by
      have i : π * √(2 * m) / a = π * ħ / k := by
        rw [hk]
        field_simp
      have := k0.ne'
      rw [morseAction_eq hm hD ha hE, i, sD]
      field_simp
      ring
    rw [← sub_eq_zero, e, mul_eq_zero, sub_eq_zero]
    rw [or_iff_right (div_pos (mul_pos pi_pos hħ) k0).ne', eq_comm]
  have w : 0 < √(-E) := sqrt_pos.2 (neg_pos.2 hE.2)
  have w2 : √(-E) ^ 2 = -E := sq_sqrt (neg_pos.2 hE.2).le
  rw [key, en]
  constructor
  · intro h
    have : 0 < lam - n - 1 / 2 := pos_of_mul_pos_right (h ▸ w) k0.le
    refine ⟨by linarith, ?_⟩
    rw [← h, w2, neg_neg]
  · rintro ⟨h, e⟩
    have p : 0 < k * (lam - n - 1 / 2) := mul_pos k0 (by linarith)
    rw [e, neg_neg, sqrt_sq p.le]

/-- The quantum numbers that the rule gives for the Morse potential are those below
`λ - 1/2`. -/
theorem setOf_morseAction_eq {ħ m D a : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hD : 0 < D)
    (ha : 0 < a) :
    {n : ℕ | ∃ E ∈ Ioo (-D) 0, morseAction m D a E = π * ħ * (n + 1 / 2)}
      = {n : ℕ | (n : ℝ) < morseParameter ħ m D a - 1 / 2} := by
  ext n
  constructor
  · rintro ⟨E, hE, h⟩
    exact ((morseAction_eq_iff hħ hm hD ha hE n).1 h).1
  · intro (hn : (n : ℝ) < _)
    set lam := morseParameter ħ m D a with hlam
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have l0 : 0 < lam := by linarith
    have val : morseEnergy ħ m D a n = -D * ((lam - n - 1 / 2) / lam) ^ 2 := by
      have i : ħ ^ 2 * a ^ 2 / (2 * m) = D / lam ^ 2 := by
        rw [hlam, morseParameter, div_pow, sq_sqrt (by positivity)]
        field_simp
      rw [morseEnergy, ← hlam, i]
      ring
    have q0 : 0 < (lam - n - 1 / 2) / lam := div_pos (by linarith) l0
    have q1 : (lam - n - 1 / 2) / lam < 1 := (div_lt_one l0).2 (by linarith)
    have hE : morseEnergy ħ m D a n ∈ Ioo (-D) 0 := by
      rw [val, neg_mul]
      exact ⟨neg_lt_neg (mul_lt_of_lt_one_right hD (by nlinarith)),
        neg_neg_of_pos (mul_pos hD (pow_pos q0 2))⟩
    exact ⟨_, hE, (morseAction_eq_iff hħ hm hD ha hE n).2 ⟨hn, rfl⟩⟩

/-- `d(2∫p dx)/dE = π√(2m)/(a√(-E))`. -/
theorem hasDerivAt_morseAction {m D a E : ℝ} (hm : 0 < m) (hD : 0 < D) (ha : 0 < a)
    (hE : E ∈ Ioo (-D) 0) :
    HasDerivAt (fun e => 2 * morseAction m D a e) (π * √(2 * m) / (a * √(-E))) E := by
  have w : 0 < -E := neg_pos.2 hE.2
  have h : HasDerivAt (fun e => 2 * (π * √(2 * m) / a * (√D - √(-e))))
      (π * √(2 * m) / (a * √(-E))) E := by
    refine (((((hasDerivAt_id E).neg.sqrt w.ne').const_sub √D).const_mul
      (π * √(2 * m) / a)).const_mul 2).congr_deriv ?_
    have := (sqrt_pos.2 w).ne'
    simp only [Pi.neg_apply, id_eq]
    field_simp
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hE.1 hE.2] with e he
  rw [morseAction_eq hm hD ha he]

/-- The bounded motion in the Morse potential with energy `E`:
`e^{ax} = (1 + s cos Ωt)/(1 - s²)` with `s = √(1 + E/D)` and `Ω = a√(-2E/m)`. -/
noncomputable def morseOrbit (m D a E t : ℝ) : ℝ :=
  log ((1 + √(1 + E / D) * cos (a * √(-(2 * E) / m) * t)) / (1 - √(1 + E / D) ^ 2)) / a

/-- **The motion in the Morse potential** obeys Newton's equation with the energy `E`. -/
theorem morseOrbit_newton {m D a E : ℝ} (hm : 0 < m) (hD : 0 < D) (ha : 0 < a)
    (hE : E ∈ Ioo (-D) 0) :
    ∃ v : ℝ → ℝ, ∀ t, HasDerivAt (morseOrbit m D a E) (v t) t ∧
      HasDerivAt v (-(2 * D * a * (1 - exp (-a * morseOrbit m D a E t))
        * exp (-a * morseOrbit m D a E t)) / m) t ∧
      m * v t ^ 2 / 2 + morsePotential D a (morseOrbit m D a E t) = E := by
  obtain ⟨p, s2, s1⟩ := morse_s hD hE
  set s := √(1 + E / D) with hs
  set Ω := a * √(-(2 * E) / m) with hΩ
  have s0 : 0 ≤ s := sqrt_nonneg _
  have E0 : E < 0 := hE.2
  have Ω2 : Ω ^ 2 = a ^ 2 * (-(2 * E) / m) := by
    rw [hΩ, mul_pow, sq_sqrt (div_nonneg (by linarith) hm.le)]
  have Es : E = -D * (1 - s ^ 2) := by
    rw [s2]
    field_simp
    ring
  have q : 0 < 1 - s ^ 2 := by nlinarith
  have u0 : ∀ t, 0 < 1 + s * cos (Ω * t) := fun t => by
    nlinarith [cos_le_one (Ω * t), neg_one_le_cos (Ω * t)]
  have l : ∀ t, HasDerivAt (fun t => Ω * t) Ω t := fun t => by
    simpa using (hasDerivAt_id t).const_mul Ω
  refine ⟨fun t => -(s * Ω * sin (Ω * t)) / (a * (1 + s * cos (Ω * t))), fun t => ?_⟩
  have ex : exp (-a * morseOrbit m D a E t) = (1 - s ^ 2) / (1 + s * cos (Ω * t)) := by
    have : -a * morseOrbit m D a E t = -log ((1 + s * cos (Ω * t)) / (1 - s ^ 2)) := by
      rw [morseOrbit, ← hs, ← hΩ]
      field_simp
    rw [this, exp_neg, exp_log (div_pos (u0 t) q), inv_div]
  have u := (u0 t).ne'
  have a0 := ha.ne'
  have c2 := sin_sq_add_cos_sq (Ω * t)
  refine ⟨?_, ?_, ?_⟩
  · have h := ((((l t).cos.const_mul s).const_add 1).div_const (1 - s ^ 2)).log
      (div_pos (u0 t) q).ne' |>.div_const a
    refine h.congr_deriv ?_
    have := q.ne'
    field_simp
  · have h := (((l t).sin.const_mul (s * Ω)).neg).div
      ((((l t).cos.const_mul s).const_add 1).const_mul a) (mul_ne_zero a0 u)
    refine h.congr_deriv ?_
    have m0 := hm.ne'
    have key : m * Ω ^ 2 = 2 * a ^ 2 * D * (1 - s ^ 2) := by
      rw [Ω2, Es]
      field_simp
    rw [ex, Pi.neg_apply]
    field_simp
    linear_combination (-s * (cos (Ω * t) + s)) * key - s ^ 2 * m * Ω ^ 2 * c2
  · have m0 := hm.ne'
    have key : m * Ω ^ 2 = 2 * a ^ 2 * D * (1 - s ^ 2) := by
      rw [Ω2, Es]
      field_simp
    rw [morsePotential, ex, Es]
    field_simp
    linear_combination s ^ 2 * sin (Ω * t) ^ 2 * key
      + 2 * a ^ 2 * D * (1 - s ^ 2) * s ^ 2 * c2

/-- The period of the motion is `d(2∫p dx)/dE`. -/
theorem periodic_morseOrbit {m D a E : ℝ} (hm : 0 < m) (ha : 0 < a) (hE : E < 0) :
    Function.Periodic (morseOrbit m D a E) (π * √(2 * m) / (a * √(-E))) := by
  intro t
  have w : 0 < √(-E) := sqrt_pos.2 (neg_pos.2 hE)
  have rm : 0 < √m := sqrt_pos.2 hm
  have e : a * √(-(2 * E) / m) * (t + π * √(2 * m) / (a * √(-E)))
      = a * √(-(2 * E) / m) * t + 2 * π := by
    have h1 : √(-(2 * E) / m) = √2 * √(-E) / √m := by
      rw [sqrt_div' _ hm.le, ← mul_neg, sqrt_mul zero_le_two]
    have h2 : √(2 * m) = √2 * √m := sqrt_mul zero_le_two m
    have t2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
    rw [h1, h2]
    field_simp
    linear_combination π * √m * t2
  rw [morseOrbit, morseOrbit, e, cos_add_two_pi]

/-! ### The inverse-square law -/

/-- `∫ p dr` between the turning points `(k ∓ √(k² + 2EL²/m))/(-2E)` of the radial motion in
`-k/r + L²/(2mr²)`. -/
noncomputable def coulombAction (m k L E : ℝ) : ℝ :=
  ∫ r in ((k - √(k ^ 2 + 2 * E * L ^ 2 / m)) / (-2 * E))..
      ((k + √(k ^ 2 + 2 * E * L ^ 2 / m)) / (-2 * E)),
    √(2 * m * (E + k / r - L ^ 2 / (2 * m * r ^ 2)))

theorem coulombAction_eq {m k L E : ℝ} (hm : 0 < m) (hk : 0 < k) (hL : 0 < L) (hE : E < 0)
    (h : 0 ≤ k ^ 2 + 2 * E * L ^ 2 / m) :
    coulombAction m k L E = π * (m * k / √(-(2 * m * E)) - L) := by
  set d := √(k ^ 2 + 2 * E * L ^ 2 / m) with hd
  have d0 : 0 ≤ d := sqrt_nonneg _
  have d2 : d ^ 2 = k ^ 2 + 2 * E * L ^ 2 / m := sq_sqrt h
  have E2 : 0 < -2 * E := by linarith
  have dk : d < k := by
    have : 2 * E * L ^ 2 / m < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (pow_pos hL 2)) hm
    exact lt_of_pow_lt_pow_left₀ 2 hk.le (by linarith)
  set r₁ := (k - d) / (-2 * E) with h1
  set r₂ := (k + d) / (-2 * E) with h2
  have p1 : 0 < r₁ := div_pos (sub_pos.2 dk) E2
  have le : r₁ ≤ r₂ := div_le_div_of_nonneg_right (by linarith) E2.le
  set κ := √(-(2 * m * E)) with hκ
  have κ0 : 0 < κ := sqrt_pos.2 (by nlinarith)
  have κ2 : κ ^ 2 = -(2 * m * E) := sq_sqrt (by nlinarith)
  have prod : r₁ * r₂ = (L / κ) ^ 2 := by
    have e : (k - d) * (k + d) = k ^ 2 - d ^ 2 := by ring
    have := hE.ne
    have := hm.ne'
    rw [h1, h2, div_mul_div_comm, e, d2, div_pow, κ2]
    field_simp
    ring
  have sum : r₁ + r₂ = k / (-E) := by
    have := hE.ne
    rw [h1, h2]
    field_simp
    ring
  have e : EqOn (fun r => √(2 * m * (E + k / r - L ^ 2 / (2 * m * r ^ 2))))
      (fun r => κ * (√((r - r₁) * (r₂ - r)) / r)) (uIcc r₁ r₂) := fun r hr => by
    rw [uIcc_of_le le] at hr
    have r0 : 0 < r := p1.trans_le hr.1
    have i : 2 * m * (E + k / r - L ^ 2 / (2 * m * r ^ 2))
        = (κ / r) ^ 2 * ((r - r₁) * (r₂ - r)) := by
      have ex : (r - r₁) * (r₂ - r) = -r ^ 2 + (r₁ + r₂) * r - r₁ * r₂ := by ring
      have := r0.ne'
      have := hm.ne'
      have := hE.ne
      have := κ0.ne'
      rw [ex, sum, prod, div_pow, div_pow, κ2]
      field_simp
      ring
    simp only
    rw [i, sqrt_mul (sq_nonneg _), sqrt_sq (div_nonneg κ0.le r0.le)]
    ring
  rw [coulombAction, ← hd, ← h1, ← h2, intervalIntegral.integral_congr e,
    intervalIntegral.integral_const_mul, integral_sqrt_mul_sub_div p1 le, sum, prod,
    sqrt_sq (div_nonneg hL.le κ0.le)]
  have val : κ * (k / -E / 2) = m * k / κ := by
    have := hE.ne
    have := κ0.ne'
    field_simp
    linear_combination -κ2
  have := κ0.ne'
  rw [← val]
  field_simp

/-- Below the energy `-mk²/(2L²)` of the circular orbit there is no motion and no turning point; the
formula for the action then has the value zero. -/
theorem coulombAction_of_neg {m k L E : ℝ} (h : k ^ 2 + 2 * E * L ^ 2 / m < 0) :
    coulombAction m k L E = 0 := by
  rw [coulombAction, sqrt_eq_zero_of_nonpos h.le, sub_zero, add_zero, integral_same]

/-- The rule at `L > 0` holds exactly if `mk/√(-2mE) = L + ħ(n + 1/2)`. -/
private theorem coulombAction_eq_iff {ħ m k L E : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hk : 0 < k)
    (hL : 0 < L) (hE : E < 0) (n : ℕ) :
    coulombAction m k L E = π * ħ * (n + 1 / 2)
      ↔ m * k / √(-(2 * m * E)) = L + ħ * (n + 1 / 2) := by
  have rhs : 0 < π * ħ * (n + 1 / 2) := mul_pos (mul_pos pi_pos hħ) (by positivity)
  have κ0 : 0 < √(-(2 * m * E)) := sqrt_pos.2 (by nlinarith)
  have κ2 : √(-(2 * m * E)) ^ 2 = -(2 * m * E) := sq_sqrt (by nlinarith)
  have main : 0 ≤ k ^ 2 + 2 * E * L ^ 2 / m →
      (coulombAction m k L E = π * ħ * (n + 1 / 2)
        ↔ m * k / √(-(2 * m * E)) = L + ħ * (n + 1 / 2)) := fun h => by
    rw [coulombAction_eq hm hk hL hE h, mul_assoc π, mul_right_inj' pi_ne_zero,
      sub_eq_iff_eq_add']
  rcases lt_or_ge (k ^ 2 + 2 * E * L ^ 2 / m) 0 with h | h
  · rw [coulombAction_of_neg h]
    refine iff_of_false rhs.ne fun e => ?_
    have gt : L < m * k / √(-(2 * m * E)) := by
      rw [e]
      exact lt_add_of_pos_right _ (mul_pos hħ (by positivity))
    rw [lt_div_iff₀ κ0] at gt
    have sq := pow_lt_pow_left₀ gt (mul_pos hL κ0).le two_ne_zero
    rw [mul_pow, κ2, mul_pow] at sq
    have i : k ^ 2 + 2 * E * L ^ 2 / m = (m ^ 2 * k ^ 2 - L ^ 2 * -(2 * m * E)) / m ^ 2 := by
      field_simp
      ring
    rw [i] at h
    exact h.not_ge (div_nonneg (by linarith) (sq_nonneg _))
  · exact main h

private theorem coulomb_level (o : HydrogenAtom) (hκ : 0 < o.coupling) {E : ℝ} (hE : E < 0)
    {N : ℕ} (hN : 0 < N) :
    o.mass * o.coupling / √(-(2 * o.mass * E)) = o.hbar * N ↔ E = o.energyLevel N := by
  have hm := o.mass_pos
  have hħ := o.hbar_pos
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have κ0 : 0 < √(-(2 * o.mass * E)) := sqrt_pos.2 (by nlinarith)
  have κ2 : √(-(2 * o.mass * E)) ^ 2 = -(2 * o.mass * E) := sq_sqrt (by nlinarith)
  have lv : -(2 * o.mass * o.energyLevel N) = (o.mass * o.coupling / (o.hbar * N)) ^ 2 := by
    rw [HydrogenAtom.energyLevel, HydrogenAtom.groundStateEnergy]
    field_simp
  have q : 0 < o.mass * o.coupling / (o.hbar * N) :=
    div_pos (mul_pos hm hκ) (mul_pos hħ hN')
  have iff : o.mass * o.coupling / √(-(2 * o.mass * E)) = o.hbar * N
      ↔ √(-(2 * o.mass * E)) = o.mass * o.coupling / (o.hbar * N) := by
    rw [div_eq_iff κ0.ne', eq_div_iff (mul_pos hħ hN').ne', eq_comm,
      mul_comm (o.hbar * N)]
  rw [iff]
  constructor
  · intro h
    have e := congrArg (· ^ 2) h
    rw [κ2, ← lv] at e
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hm.ne') (neg_injective e)
  · intro h
    rw [h, lv, sqrt_sq q.le]

/-- **Hydrogen**: with Langer's `L = ħ(l + 1/2)` the rule `∫ p dr = πħ(n_r + 1/2)` holds exactly
at the levels `E_n` with `n = n_r + l + 1`. -/
theorem coulombAction_langer_eq_iff (o : HydrogenAtom) (hκ : 0 < o.coupling) {E : ℝ}
    (hE : E < 0) (nr l : ℕ) :
    coulombAction o.mass o.coupling (o.hbar * (l + 1 / 2)) E = π * o.hbar * (nr + 1 / 2)
      ↔ E = o.energyLevel (nr + l + 1) := by
  rw [coulombAction_eq_iff o.hbar_pos o.mass_pos hκ
      (mul_pos o.hbar_pos (by positivity)) hE, ← coulomb_level o hκ hE (by omega)]
  have e : o.hbar * (l + 1 / 2) + o.hbar * (nr + 1 / 2) = o.hbar * ((nr + l + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [e]

/-- With `L = ħ√(l(l + 1))` in place of Langer's value, `l ≥ 1`, the rule holds at none of the
levels of hydrogen. -/
theorem coulombAction_ne_of_sqrt (o : HydrogenAtom) (hκ : 0 < o.coupling) {l : ℕ} (hl : 1 ≤ l)
    (nr : ℕ) {N : ℕ} (hN : 0 < N) :
    coulombAction o.mass o.coupling (o.hbar * √(l * (l + 1))) (o.energyLevel N)
      ≠ π * o.hbar * (nr + 1 / 2) := by
  have hħ := o.hbar_pos
  have l0 : (0 : ℝ) < l := by exact_mod_cast hl
  have L0 : 0 < o.hbar * √(l * (l + 1)) :=
    mul_pos hħ (sqrt_pos.2 (by positivity))
  have E0 : o.energyLevel N < 0 := by
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    have := o.mass_pos
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  intro h
  rw [coulombAction_eq_iff hħ o.mass_pos hκ L0 E0, (coulomb_level o hκ E0 hN).2 rfl,
    ← mul_add, mul_right_inj' hħ.ne'] at h
  have r : √((l : ℝ) * (l + 1)) = N - nr - 1 / 2 := by linarith
  have sq := congrArg (· ^ 2) r
  rw [sq_sqrt (by positivity)] at sq
  have int : ((4 * (l * (l + 1)) : ℤ) : ℝ) = (((2 * ((N : ℤ) - nr) - 1) ^ 2 : ℤ) : ℝ) := by
    push_cast
    linear_combination 4 * sq
  have odd : Odd ((2 * ((N : ℤ) - nr) - 1) ^ 2) :=
    Odd.pow ⟨(N : ℤ) - nr - 1, by ring⟩
  rw [← Int.cast_injective int] at odd
  exact Int.not_odd_iff_even.2 ⟨2 * (l * (l + 1)), by ring⟩ odd

/-- **Kepler's third law** from the action: `d(2∫p dr)/dE = 2π√(m a³/k)` with `a = k/(-2E)`. -/
theorem hasDerivAt_coulombAction {m k L E : ℝ} (hm : 0 < m) (hk : 0 < k) (hL : 0 < L)
    (hE : E < 0) (h : 0 < k ^ 2 + 2 * E * L ^ 2 / m) :
    HasDerivAt (fun e => 2 * coulombAction m k L e)
      (2 * π * √(m * (k / (-2 * E)) ^ 3 / k)) E := by
  have w : 0 < -(2 * m * E) := by nlinarith
  have κ0 : 0 < √(-(2 * m * E)) := sqrt_pos.2 w
  have κ2 : √(-(2 * m * E)) ^ 2 = -(2 * m * E) := sq_sqrt w.le
  have d : HasDerivAt (fun e => 2 * (π * (m * k / √(-(2 * m * e)) - L)))
      (2 * π * (m ^ 2 * k / √(-(2 * m * E)) ^ 3)) E := by
    have s := (((hasDerivAt_id E).const_mul (2 * m)).neg).sqrt w.ne'
    refine ((((s.inv κ0.ne').const_mul (m * k)).sub_const L).const_mul π
      |>.const_mul 2).congr_deriv ?_
    have := κ0.ne'
    simp only [Pi.neg_apply, id_eq]
    field_simp
  have val : √(m * (k / (-2 * E)) ^ 3 / k) = m ^ 2 * k / √(-(2 * m * E)) ^ 3 := by
    have q : 0 ≤ m ^ 2 * k / √(-(2 * m * E)) ^ 3 := by positivity
    rw [← sqrt_sq q]
    congr 1
    have i : (m ^ 2 * k / √(-(2 * m * E)) ^ 3) ^ 2
        = (m ^ 2 * k) ^ 2 / (√(-(2 * m * E)) ^ 2) ^ 3 := by ring
    have := hE.ne
    have := hm.ne'
    have := hk.ne'
    rw [i, κ2]
    field_simp
  rw [val]
  refine d.congr_of_eventuallyEq ?_
  have c : ContinuousAt (fun e => k ^ 2 + 2 * e * L ^ 2 / m) E := by fun_prop
  filter_upwards [Iio_mem_nhds hE, c.eventually_const_lt h] with e he he'
  rw [coulombAction_eq hm hk hL he he'.le]

/-- A bound motion in the potential `-k/‖x‖` with energy `E` has the period `d(2∫p dr)/dE`,
with the angular momentum `L` of the motion, for eccentric orbits. -/
theorem periodic_of_coulombAction {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {m k t₁ : ℝ} {hm : 0 < m} {x : ℝ → F}
    (hx : IsStationary (keplerLagrangian F m k hm) x)
    (hE : energy m k (x t₁) (deriv x t₁) < 0)
    (hℓ : angularMomentumNorm m (x t₁) (deriv x t₁) ≠ 0)
    (h : 0 < k ^ 2 + 2 * energy m k (x t₁) (deriv x t₁)
      * angularMomentumNorm m (x t₁) (deriv x t₁) ^ 2 / m) :
    Function.Periodic x (deriv (fun e => 2 * coulombAction m k
      (angularMomentumNorm m (x t₁) (deriv x t₁)) e) (energy m k (x t₁) (deriv x t₁))) := by
  have l0 : 0 ≤ angularMomentumNorm m (x t₁) (deriv x t₁) := mul_nonneg hm.le (sqrt_nonneg _)
  -- a negative energy needs an attractive potential
  have hk : 0 < k := by
    by_contra hk
    refine hE.not_ge ?_
    rw [ClassicalMechanics.Kepler.energy, sub_nonneg]
    exact (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hk) (norm_nonneg _)).trans
      (mul_nonneg (by positivity) (sq_nonneg _))
  rw [(hasDerivAt_coulombAction hm hk (l0.lt_of_ne' hℓ) hE h).deriv]
  exact periodic_of_isStationary hx hE hℓ

end PhysicsMath.QuantumMechanics.Semiclassics
