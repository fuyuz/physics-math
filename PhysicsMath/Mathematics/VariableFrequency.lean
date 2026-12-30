module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The equation `u'' + q u = 0` with a coefficient that depends on the variable

Solutions on a set, the constancy of the Wronskian, and, for a real coefficient, the
representation of every complex solution by one solution and its complex conjugate. Pure
analysis; no physical assumption is used.

## Main definitions
- `IsOscillatorSolutionOn q I u v`: `u' = v` and `v' = -q u` on `I`
- `modeWronskian u v`: `u v̄ - ū v`

## Main results
- `IsOscillatorSolutionOn.wronskian_eq`
- `IsOscillatorSolutionOn.exists_eq_combination`: `w = α u + β ū` if `u v̄ - ū v = i`
- `IsOscillatorSolutionOn.eqOn_of_tendsto_sub`: a solution on `(-∞, 0)` is determined by its
  difference from `b e^(-ikx)` tending to zero
- `eq_zero_of_tendsto_exp_add_exp`: `c e^(-ikx) + d e^(ikx) → 0` at `-∞` only if `c = d = 0`
-/

@[expose] public section

open Set Filter
open scoped Topology ComplexConjugate

namespace PhysicsMath.Mathematics

/-- `(u, v)` solves `u'' + q u = 0` on `I`: `v` is the derivative of `u` and `v' = -q u`. -/
structure IsOscillatorSolutionOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ → ℝ) (I : Set ℝ) (u v : ℝ → E) : Prop where
  /-- `v` is the derivative of `u`. -/
  hasDerivAt : ∀ x ∈ I, HasDerivAt u (v x) x
  /-- The differential equation. -/
  hasDerivAt_deriv : ∀ x ∈ I, HasDerivAt v (-(q x) • u x) x

namespace IsOscillatorSolutionOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q p : ℝ → ℝ} {I J : Set ℝ}
  {u v w z : ℝ → E}

theorem mono (h : IsOscillatorSolutionOn q I u v) (hJ : J ⊆ I) :
    IsOscillatorSolutionOn q J u v :=
  ⟨fun x hx => h.hasDerivAt x (hJ hx), fun x hx => h.hasDerivAt_deriv x (hJ hx)⟩

theorem congr_coeff (h : IsOscillatorSolutionOn q I u v) (hqp : EqOn q p I) :
    IsOscillatorSolutionOn p I u v :=
  ⟨h.hasDerivAt, fun x hx => hqp hx ▸ h.hasDerivAt_deriv x hx⟩

/-- A continuous linear image of a solution is a solution. -/
theorem map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    (h : IsOscillatorSolutionOn q I u v) :
    IsOscillatorSolutionOn q I (fun x => L (u x)) fun x => L (v x) := by
  refine ⟨fun x hx => L.hasFDerivAt.comp_hasDerivAt x (h.hasDerivAt x hx), fun x hx => ?_⟩
  rw [← map_smul]
  exact L.hasFDerivAt.comp_hasDerivAt x (h.hasDerivAt_deriv x hx)

theorem add (h : IsOscillatorSolutionOn q I u v) (h' : IsOscillatorSolutionOn q I w z) :
    IsOscillatorSolutionOn q I (u + w) (v + z) := by
  refine ⟨fun x hx => (h.hasDerivAt x hx).add (h'.hasDerivAt x hx), fun x hx => ?_⟩
  rw [Pi.add_apply, smul_add]
  exact (h.hasDerivAt_deriv x hx).add (h'.hasDerivAt_deriv x hx)

theorem sub (h : IsOscillatorSolutionOn q I u v) (h' : IsOscillatorSolutionOn q I w z) :
    IsOscillatorSolutionOn q I (u - w) (v - z) := by
  refine ⟨fun x hx => (h.hasDerivAt x hx).sub (h'.hasDerivAt x hx), fun x hx => ?_⟩
  rw [Pi.sub_apply, smul_sub]
  exact (h.hasDerivAt_deriv x hx).sub (h'.hasDerivAt_deriv x hx)

theorem const_mul {u v : ℝ → ℂ} (h : IsOscillatorSolutionOn q I u v) (c : ℂ) :
    IsOscillatorSolutionOn q I (fun x => c * u x) fun x => c * v x := by
  refine ⟨fun x hx => (h.hasDerivAt x hx).const_mul c, fun x hx => ?_⟩
  refine ((h.hasDerivAt_deriv x hx).const_mul c).congr_deriv ?_
  rw [mul_smul_comm]

/-- The complex conjugate of a solution is a solution, as the coefficient is real. -/
theorem conjugate {u v : ℝ → ℂ} (h : IsOscillatorSolutionOn q I u v) :
    IsOscillatorSolutionOn q I (fun x => (starRingEnd ℂ) (u x))
      fun x => (starRingEnd ℂ) (v x) :=
  h.map (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-- Rescaling the variable: `x ↦ u (k x)` solves the equation with the coefficient
`k² q (k x)`. -/
theorem comp_mul (h : IsOscillatorSolutionOn q I u v) (k : ℝ) :
    IsOscillatorSolutionOn (fun x => k ^ 2 * q (k * x)) ((k * ·) ⁻¹' I)
      (fun x => u (k * x)) fun x => k • v (k * x) := by
  have hk : ∀ x : ℝ, HasDerivAt (fun x => k * x) k x := fun x => by
    simpa using (hasDerivAt_id x).const_mul k
  refine ⟨fun x hx => (h.hasDerivAt _ hx).scomp x (hk x), fun x hx => ?_⟩
  refine (((h.hasDerivAt_deriv _ hx).scomp x (hk x)).const_smul k).congr_deriv ?_
  module

/-- **The Wronskian of two solutions is constant** on an open connected set. -/
theorem wronskian_eq {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] {u v w z : ℝ → A}
    (h : IsOscillatorSolutionOn q I u v) (h' : IsOscillatorSolutionOn q I w z) (hI : IsOpen I)
    (hI' : IsPreconnected I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    u x * z x - v x * w x = u y * z y - v y * w y := by
  have key : ∀ t ∈ I, HasDerivAt (fun t => u t * z t - v t * w t) 0 t := by
    intro t ht
    refine (((h.hasDerivAt t ht).mul (h'.hasDerivAt_deriv t ht)).sub
      ((h.hasDerivAt_deriv t ht).mul (h'.hasDerivAt t ht))).congr_deriv ?_
    rw [mul_smul_comm, smul_mul_assoc]
    abel
  exact hI.is_const_of_deriv_eq_zero hI'
    (fun t ht => (key t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (key t ht).deriv) hx hy

end IsOscillatorSolutionOn

/-- The Wronskian `u v̄ - ū v` of a complex solution `(u, v)` with its conjugate. -/
noncomputable def modeWronskian (u v : ℝ → ℂ) (x : ℝ) : ℂ :=
  u x * conj (v x) - conj (u x) * v x

variable {q : ℝ → ℝ} {I : Set ℝ} {u v w z : ℝ → ℂ}

theorem IsOscillatorSolutionOn.modeWronskian_eq (h : IsOscillatorSolutionOn q I u v)
    (hI : IsOpen I) (hI' : IsPreconnected I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    modeWronskian u v x = modeWronskian u v y := by
  have := h.wronskian_eq h.conjugate hI hI' hx hy
  simp only [modeWronskian]
  linear_combination this

/-- **Every solution is a combination of a solution and its conjugate**: if `u v̄ - ū v = i` on
`I`, then `w = α u + β ū` and `w' = α u' + β ū'` with constants `α` and `β`, which are Wronskians
of `w` with `ū` and `u`. -/
theorem IsOscillatorSolutionOn.exists_eq_combination (h : IsOscillatorSolutionOn q I u v)
    (h' : IsOscillatorSolutionOn q I w z) (hI : IsOpen I) (hI' : IsPreconnected I)
    (hW : ∀ x ∈ I, modeWronskian u v x = Complex.I) {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    ∀ x ∈ I,
      w x = -Complex.I * (w x₀ * conj (v x₀) - z x₀ * conj (u x₀)) * u x
          + -Complex.I * (u x₀ * z x₀ - v x₀ * w x₀) * conj (u x) ∧
      z x = -Complex.I * (w x₀ * conj (v x₀) - z x₀ * conj (u x₀)) * v x
          + -Complex.I * (u x₀ * z x₀ - v x₀ * w x₀) * conj (v x) := by
  intro x hx
  have h1 := h'.wronskian_eq h.conjugate hI hI' hx₀ hx
  have h2 := h.wronskian_eq h' hI hI' hx₀ hx
  have hw := hW x hx
  rw [modeWronskian] at hw
  rw [h1, h2]
  constructor
  · linear_combination (Complex.I * w x) * hw + (w x) * Complex.I_mul_I
  · linear_combination (Complex.I * z x) * hw + (z x) * Complex.I_mul_I

/-- The Wronskian of `c u + d ū` is `|c|² - |d|²` times the one of `u`. -/
theorem modeWronskian_combination {c d : ℂ} (x : ℝ) :
    modeWronskian (fun x => c * u x + d * conj (u x)) (fun x => c * v x + d * conj (v x)) x
      = (Complex.normSq c - Complex.normSq d : ℝ) * modeWronskian u v x := by
  simp only [modeWronskian, map_add, map_mul, Complex.conj_conj, Complex.ofReal_sub,
    Complex.normSq_eq_conj_mul_self]
  ring

/-- `c e^(-ikx) + d e^(ikx) → 0` for `x → -∞` only if `c = d = 0`. -/
theorem eq_zero_of_tendsto_exp_add_exp {k : ℝ} (hk : k ≠ 0) {c d : ℂ}
    (h : Tendsto (fun x : ℝ => c * Complex.exp (-(Complex.I * (k * x)))
      + d * Complex.exp (Complex.I * (k * x))) atBot (𝓝 0)) : c = 0 ∧ d = 0 := by
  have key : ∀ θ : ℝ, c * Complex.exp (-(Complex.I * θ)) + d * Complex.exp (Complex.I * θ) = 0 := by
    intro θ
    -- the sequence `x n = (θ - n · 2π · sign) / k` tends to `-∞` and has the same phase
    set x : ℕ → ℝ := fun n => θ / k - n * (2 * Real.pi / |k|) with hx
    have hpos : 0 < 2 * Real.pi / |k| := div_pos (by positivity) (abs_pos.2 hk)
    have hlim : Tendsto x atTop atBot :=
      tendsto_atBot_add_const_left _ (θ / k)
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hpos))
    have hphase : ∀ n : ℕ, ∃ m : ℤ, (k * x n : ℂ) = θ + m * (2 * Real.pi) := by
      intro n
      rcases lt_or_gt_of_ne hk with hk' | hk'
      · refine ⟨n, ?_⟩
        have : k * x n = θ + n * (2 * Real.pi) := by
          rw [hx]
          simp only [abs_of_neg hk']
          field_simp
          ring
        exact_mod_cast this
      · refine ⟨-n, ?_⟩
        have : k * x n = θ + (-n : ℝ) * (2 * Real.pi) := by
          rw [hx]
          simp only [abs_of_pos hk']
          field_simp
          ring
        exact_mod_cast this
    have hconst : ∀ n, c * Complex.exp (-(Complex.I * (k * x n)))
        + d * Complex.exp (Complex.I * (k * x n))
        = c * Complex.exp (-(Complex.I * θ)) + d * Complex.exp (Complex.I * θ) := by
      intro n
      obtain ⟨m, hm⟩ := hphase n
      have h1 : Complex.exp (Complex.I * (k * x n)) = Complex.exp (Complex.I * θ) := by
        rw [hm]
        exact Complex.exp_eq_exp_iff_exists_int.2 ⟨m, by ring⟩
      rw [Complex.exp_neg, Complex.exp_neg, h1]
    have := h.comp hlim
    simp only [Function.comp_def, hconst] at this
    exact tendsto_nhds_unique tendsto_const_nhds this
  have h0 := key 0
  have h1 := key (Real.pi / 2)
  have e : Complex.exp (Complex.I * (Real.pi / 2 : ℝ)) = Complex.I := by
    rw [mul_comm]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rw [Complex.exp_neg, e, Complex.inv_I] at h1
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h0
  have h2 : c - d = 0 := by
    have : (c - d) * Complex.I = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 this).resolve_right Complex.I_ne_zero
  exact ⟨by linear_combination (h0 + h2) / 2, by linear_combination (h0 - h2) / 2⟩

/-- **A solution is determined by its asymptotic form**: two solutions on `(-∞, 0)` whose
difference tends to zero at `-∞` agree, if there is a normalized solution `u ≈ b e^(-ikx)`. -/
theorem IsOscillatorSolutionOn.eqOn_of_tendsto_sub {w' z' : ℝ → ℂ} {b : ℂ} {k : ℝ}
    (h : IsOscillatorSolutionOn q (Iio 0) u v) (h₁ : IsOscillatorSolutionOn q (Iio 0) w z)
    (h₂ : IsOscillatorSolutionOn q (Iio 0) w' z')
    (hW : ∀ x ∈ Iio (0 : ℝ), modeWronskian u v x = Complex.I) (hk : k ≠ 0) (hb : b ≠ 0)
    (hu : Tendsto (fun x : ℝ => u x - b * Complex.exp (-(Complex.I * (k * x)))) atBot (𝓝 0))
    (hw : Tendsto (fun x => w x - w' x) atBot (𝓝 0)) :
    EqOn w w' (Iio 0) ∧ EqOn z z' (Iio 0) := by
  have hmem : (-1 : ℝ) ∈ Iio (0 : ℝ) := by norm_num
  obtain ⟨c, d, hcd⟩ : ∃ c d : ℂ, ∀ x ∈ Iio (0 : ℝ),
      (w - w') x = c * u x + d * conj (u x) ∧ (z - z') x = c * v x + d * conj (v x) :=
    ⟨_, _, h.exists_eq_combination (h₁.sub h₂) isOpen_Iio isPreconnected_Iio hW hmem⟩
  have hconj : Tendsto (fun x : ℝ => conj (u x)
      - conj b * Complex.exp (Complex.I * (k * x))) atBot (𝓝 0) := by
    have := (Complex.continuous_conj.tendsto 0).comp hu
    rw [map_zero] at this
    refine this.congr fun x => ?_
    simp only [Function.comp_apply, map_sub, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, neg_neg]
  have h0 : Tendsto (fun x : ℝ => c * b * Complex.exp (-(Complex.I * (k * x)))
      + d * conj b * Complex.exp (Complex.I * (k * x))) atBot (𝓝 0) := by
    have := (hw.sub (hu.const_mul c)).sub (hconj.const_mul d)
    rw [mul_zero, mul_zero, sub_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [Iio_mem_atBot (0 : ℝ)] with x hx
    have := (hcd x hx).1
    rw [Pi.sub_apply] at this
    rw [this]
    ring
  obtain ⟨hc, hd⟩ := eq_zero_of_tendsto_exp_add_exp hk h0
  have hc' : c = 0 := (mul_eq_zero.1 hc).resolve_right hb
  have hd' : d = 0 := (mul_eq_zero.1 hd).resolve_right ((map_ne_zero _).2 hb)
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have := (hcd x hx).1
    rwa [hc', hd', zero_mul, zero_mul, add_zero, Pi.sub_apply, sub_eq_zero] at this
  · have := (hcd x hx).2
    rwa [hc', hd', zero_mul, zero_mul, add_zero, Pi.sub_apply, sub_eq_zero] at this

end PhysicsMath.Mathematics
