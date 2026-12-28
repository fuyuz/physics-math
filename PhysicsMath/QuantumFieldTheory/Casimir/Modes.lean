module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The modes of the wave equation between two walls

A standing wave `f(x) cos(ωt)` solves the wave equation `∂ₜ²u = ∂ₓ²u` (`c = 1`) if
`f'' = -ω² f`. Between two walls at `0` and `a` with the Dirichlet condition `f = 0` the
frequencies are `πn/a`, `n ≥ 1`; with the Neumann condition `f' = 0` they are `πn/a`, `n ≥ 0`.

## Physical assumptions
- The wave equation for the field, and ideal walls, described by a boundary condition that holds
  at all frequencies.

## Main definitions
- `IsMode a ω f`, `dirichletFrequencies a`, `neumannFrequencies a`

## Main results
- `standingWave_solves`
- `dirichletFrequencies_eq`, `neumannFrequencies_eq`

## References
- H. B. G. Casimir, *On the attraction between two perfectly conducting plates*,
  Proc. K. Ned. Akad. Wet. **51**, 793 (1948)
-/

@[expose] public section

open Real Set

namespace PhysicsMath.QuantumFieldTheory.Casimir

/-- `f` is the spatial profile of a mode of frequency `ω`: a `C²` solution of `f'' = -ω² f`. -/
structure IsMode (ω : ℝ) (f : ℝ → ℝ) : Prop where
  /-- The profile is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 f
  /-- The Helmholtz equation. -/
  equation : ∀ x, deriv (deriv f) x = -ω ^ 2 * f x

/-- The frequencies `ω > 0` of the modes that vanish at the walls `0` and `a` without vanishing
everywhere between them. -/
def dirichletFrequencies (a : ℝ) : Set ℝ :=
  {ω | 0 < ω ∧ ∃ f, IsMode ω f ∧ f 0 = 0 ∧ f a = 0 ∧ ∃ x ∈ Icc 0 a, f x ≠ 0}

/-- The frequencies `ω ≥ 0` of the modes whose derivative vanishes at the walls `0` and `a`. -/
def neumannFrequencies (a : ℝ) : Set ℝ :=
  {ω | 0 ≤ ω ∧ ∃ f, IsMode ω f ∧ deriv f 0 = 0 ∧ deriv f a = 0 ∧ ∃ x ∈ Icc 0 a, f x ≠ 0}

/-- A mode gives a standing wave that solves the wave equation `∂ₜ²u = ∂ₓ²u`. -/
theorem standingWave_solves {ω : ℝ} {f : ℝ → ℝ} (h : IsMode ω f) (t x : ℝ) :
    deriv (deriv fun s => f x * cos (ω * s)) t = deriv (deriv fun y => f y * cos (ω * t)) x := by
  have hc : ∀ s, HasDerivAt (fun s => cos (ω * s)) (-sin (ω * s) * ω) s := fun s => by
    simpa using ((hasDerivAt_id' s).const_mul ω).cos
  have hsn : ∀ s, HasDerivAt (fun s => sin (ω * s)) (cos (ω * s) * ω) s := fun s => by
    simpa using ((hasDerivAt_id' s).const_mul ω).sin
  have h1 : (deriv fun s => f x * cos (ω * s)) = fun s => f x * (-sin (ω * s) * ω) :=
    funext fun s => ((hc s).const_mul (f x)).deriv
  have h2 : (deriv fun y => f y * cos (ω * t)) = fun y => deriv f y * cos (ω * t) :=
    funext fun y => deriv_mul_const (h.contDiff.differentiable two_ne_zero y) _
  have h3 : HasDerivAt (fun s => f x * (-sin (ω * s) * ω))
      (f x * (-(cos (ω * t) * ω) * ω)) t :=
    ((hsn t).neg.mul_const ω).const_mul (f x)
  rw [h1, h2, h3.deriv, deriv_mul_const (h.contDiff.differentiable_deriv_two x), h.equation]
  ring

/-- The general solution of `f'' = -ω² f` for `ω ≠ 0`. -/
theorem IsMode.eq_cos_add_sin {ω : ℝ} (hω : ω ≠ 0) {f : ℝ → ℝ} (h : IsMode ω f) (x : ℝ) :
    f x = f 0 * cos (ω * x) + deriv f 0 / ω * sin (ω * x) := by
  set A := f 0 with hA
  set B := deriv f 0 / ω with hB
  set g : ℝ → ℝ := fun x => f x - (A * cos (ω * x) + B * sin (ω * x)) with hg
  set g' : ℝ → ℝ := fun x => deriv f x - (-(A * ω) * sin (ω * x) + B * ω * cos (ω * x)) with hg'
  have hc : ∀ x, HasDerivAt (fun x => cos (ω * x)) (-sin (ω * x) * ω) x := fun x => by
    simpa using ((hasDerivAt_id' x).const_mul ω).cos
  have hs : ∀ x, HasDerivAt (fun x => sin (ω * x)) (cos (ω * x) * ω) x := fun x => by
    simpa using ((hasDerivAt_id' x).const_mul ω).sin
  have h1 : ∀ x, HasDerivAt g (g' x) x := by
    intro x
    refine ((h.contDiff.differentiable two_ne_zero x).hasDerivAt.sub
      (((hc x).const_mul A).add ((hs x).const_mul B))).congr_deriv ?_
    rw [hg']
    ring
  have h2 : ∀ x, HasDerivAt g' (-ω ^ 2 * g x) x := by
    intro x
    refine ((h.contDiff.differentiable_deriv_two x).hasDerivAt.sub
      (((hs x).const_mul (-(A * ω))).add ((hc x).const_mul (B * ω)))).congr_deriv ?_
    rw [h.equation, hg]
    ring
  -- the energy of the difference is constant and vanishes at the origin
  set E : ℝ → ℝ := fun x => g' x ^ 2 + (ω * g x) ^ 2 with hE
  have hE' : ∀ x, HasDerivAt E 0 x := by
    intro x
    refine (((h2 x).pow 2).add (((h1 x).const_mul ω).pow 2)).congr_deriv ?_
    push_cast
    ring
  have hE0 : E 0 = 0 := by
    have e1 : g 0 = 0 := by simp [hg, hA]
    have e2 : g' 0 = 0 := by simp [hg', hB, div_mul_cancel₀ _ hω]
    simp [hE, e1, e2]
  have hEx : E x = 0 := by
    rw [← hE0]
    exact is_const_of_deriv_eq_zero (fun y => (hE' y).differentiableAt) (fun y => (hE' y).deriv) x 0
  have h3 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hEx
  exact sub_eq_zero.1 ((mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3.2)).resolve_left hω)

theorem isMode_cos (ω : ℝ) : IsMode ω fun x => cos (ω * x) := by
  refine ⟨contDiff_cos.comp (contDiff_const.mul contDiff_id), fun x => ?_⟩
  have h1 : (deriv fun x => cos (ω * x)) = fun x => -sin (ω * x) * ω := funext fun x => by
    simpa using (((hasDerivAt_id' x).const_mul ω).cos).deriv
  have h2 : HasDerivAt (fun x => -sin (ω * x) * ω) (-(cos (ω * x) * ω) * ω) x := by
    simpa using ((((hasDerivAt_id' x).const_mul ω).sin).neg.mul_const ω)
  rw [h1, h2.deriv]
  ring

theorem isMode_sin (ω : ℝ) : IsMode ω fun x => sin (ω * x) := by
  refine ⟨contDiff_sin.comp (contDiff_const.mul contDiff_id), fun x => ?_⟩
  have h1 : (deriv fun x => sin (ω * x)) = fun x => cos (ω * x) * ω := funext fun x => by
    simpa using (((hasDerivAt_id' x).const_mul ω).sin).deriv
  have h2 : HasDerivAt (fun x => cos (ω * x) * ω) (-sin (ω * x) * ω * ω) x := by
    simpa using ((((hasDerivAt_id' x).const_mul ω).cos).mul_const ω)
  rw [h1, h2.deriv]
  ring

/-- `sin(ω a) = 0` with `ω ≥ 0` means `ω = πn/a`. -/
private theorem eq_of_sin_eq_zero {a ω : ℝ} (ha : 0 < a) (hω : 0 ≤ ω) (h : sin (ω * a) = 0) :
    ∃ n : ℕ, ω = π * n / a := by
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 h
  have hk0 : 0 ≤ k := by
    have : (0 : ℝ) ≤ k * π := hk ▸ mul_nonneg hω ha.le
    exact_mod_cast nonneg_of_mul_nonneg_left this pi_pos
  lift k to ℕ using hk0
  refine ⟨k, ?_⟩
  rw [eq_div_iff ha.ne', mul_comm π]
  exact_mod_cast hk.symm

/-- **The frequencies between Dirichlet walls** are `πn/a` with `n ≥ 1`. -/
theorem dirichletFrequencies_eq {a : ℝ} (ha : 0 < a) :
    dirichletFrequencies a = range fun n : ℕ => π * (n + 1) / a := by
  ext ω
  constructor
  · rintro ⟨hω, f, hf, h0, h1, x, _, hfx⟩
    have hsol : ∀ y, f y = deriv f 0 / ω * sin (ω * y) := fun y => by
      rw [hf.eq_cos_add_sin hω.ne' y, h0, zero_mul, zero_add]
    have hB : deriv f 0 / ω ≠ 0 := fun hB => hfx (by rw [hsol, hB, zero_mul])
    have hsin : sin (ω * a) = 0 := by
      rw [hsol] at h1
      exact (mul_eq_zero.1 h1).resolve_left hB
    obtain ⟨n, hn⟩ := eq_of_sin_eq_zero ha hω.le hsin
    cases n with
    | zero => rw [Nat.cast_zero, mul_zero, zero_div] at hn; exact absurd hn hω.ne'
    | succ n => exact ⟨n, by rw [hn, Nat.cast_add, Nat.cast_one]⟩
  · rintro ⟨n, rfl⟩
    have hω : 0 < π * (n + 1) / a := div_pos (mul_pos pi_pos n.cast_add_one_pos) ha
    refine ⟨hω, _, isMode_sin _, by simp, ?_, a / (2 * (n + 1)), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_mul_cancel₀ _ ha.ne', mul_comm]
      exact_mod_cast sin_nat_mul_pi (n + 1)
    · exact div_le_self ha.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    · have e : π * (n + 1) / a * (a / (2 * (n + 1))) = π / 2 := by
        have := (n.cast_add_one_pos : (0 : ℝ) < n + 1).ne'
        field_simp
      rw [e, sin_pi_div_two]
      exact one_ne_zero

/-- **The frequencies between Neumann walls** are `πn/a` with `n ≥ 0`. -/
theorem neumannFrequencies_eq {a : ℝ} (ha : 0 < a) :
    neumannFrequencies a = range fun n : ℕ => π * n / a := by
  ext ω
  constructor
  · rintro ⟨hω, f, hf, h0, h1, x, _, hfx⟩
    rcases hω.eq_or_lt with rfl | hω
    · exact ⟨0, by simp⟩
    have hsol : f = fun y => f 0 * cos (ω * y) := funext fun y => by
      rw [hf.eq_cos_add_sin hω.ne' y, h0, zero_div, zero_mul, add_zero]
    have hA : f 0 ≠ 0 := fun hA => hfx (by rw [hsol]; simp [hA])
    have hd : HasDerivAt (fun y => f 0 * cos (ω * y)) (f 0 * (-sin (ω * a) * ω)) a := by
      simpa using ((((hasDerivAt_id' a).const_mul ω).cos).const_mul (f 0))
    rw [hsol] at h1
    rw [hd.deriv] at h1
    have hsin : sin (ω * a) = 0 :=
      neg_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hA)).resolve_right hω.ne')
    obtain ⟨n, hn⟩ := eq_of_sin_eq_zero ha hω.le hsin
    exact ⟨n, hn.symm⟩
  · rintro ⟨n, rfl⟩
    have hd : ∀ x, deriv (fun y => cos (π * n / a * y)) x
        = -sin (π * n / a * x) * (π * n / a) := fun x => by
      simpa using (((hasDerivAt_id' x).const_mul (π * n / a)).cos).deriv
    refine ⟨by positivity, _, isMode_cos _, ?_, ?_, 0, left_mem_Icc.2 ha.le, by simp⟩
    · rw [hd, mul_zero, sin_zero, neg_zero, zero_mul]
    · rw [hd, div_mul_cancel₀ _ ha.ne', mul_comm π, sin_nat_mul_pi, neg_zero, zero_mul]

/-- The wave numbers `πn/a` are different for different `n`. -/
theorem injective_wavenumber {a : ℝ} (ha : a ≠ 0) : Function.Injective fun n : ℕ => π * n / a := by
  intro m n h
  rw [div_left_inj₀ ha, mul_right_inj' pi_ne_zero] at h
  exact_mod_cast h

theorem injective_wavenumber_succ {a : ℝ} (ha : a ≠ 0) :
    Function.Injective fun n : ℕ => π * (n + 1) / a := by
  intro m n h
  rw [div_left_inj₀ ha, mul_right_inj' pi_ne_zero] at h
  exact_mod_cast add_right_cancel h

/-- The dimensionless cutoff `x = επ/a` tends to `0` from above together with `ε`. -/
theorem tendsto_cutoff_mul_pi_div {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun ε : ℝ => ε * π / a) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Continuous fun ε : ℝ => ε * π / a := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (div_pos (mul_pos hε pi_pos) ha).ne'

end PhysicsMath.QuantumFieldTheory.Casimir
