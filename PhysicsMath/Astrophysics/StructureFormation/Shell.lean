module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The growth of a perturbation of a spherical shell

A spherical shell of matter of radius `r` obeys `r'' = -m/r² + q r`, where `m = G M` belongs to
the mass `M` inside, which the shell keeps, and `q r` is the acceleration due to smooth components
that are not perturbed: `q = Λ c²/3` for a cosmological constant, `q = -(8πG/3) ρ_r` for smooth
radiation. A small perturbation `ξ` of the radius gives the density contrast `δ = -3 ξ/r`, and
`δ'' + 2 (r'/r) δ' = (3 m/r³) δ`; with `m = (4π/3) G ρ r³` the right side is `4π G ρ δ`. This is
exact: only the linearization in `ξ` is made.

In a flat universe of dust the solutions are `A t^(2/3) + B t^(-1)`: perturbations grow like the
scale factor, not exponentially as in a static medium (`Jeans.lean`). In a de Sitter background
without matter term they freeze.

## Physical assumptions
- The motion of a shell in Newtonian gravity, `IsShellOrbit`.

## Inputs
A spherically symmetric perturbation whose shells do not cross, and its linearized equation
`IsShellPerturbation` (derived in `LinearizedShell.lean`). The background shell of an expanding
universe follows from the Friedmann equations (`BackgroundShell.lean`).

## Main definitions
- `IsShellOrbit`, `IsShellPerturbation`, `densityContrast`
- `IsGrowthSolution`

## Main results
- `IsShellPerturbation.isGrowthSolution`
- `isShellOrbit_dust`
- `isGrowthSolution_dust_iff`: all solutions are `A t^(2/3) + B t^(-1)`
- `isGrowthSolution_deSitter_iff`, `tendsto_of_isGrowthSolution_deSitter`

## Not covered
Perturbations without spherical symmetry, wavelengths beyond the horizon (which need general
relativistic perturbation theory) and pressure.

## References
- W. H. McCrea, E. A. Milne, *Newtonian universes and the curvature of space*, Q. J. Math. os-5,
  73 (1934)
- J. E. Gunn, J. R. Gott, *On the Infall of Matter Into Clusters of Galaxies and Some Effects on
  Their Evolution*, Astrophys. J. 176, 1 (1972)
-/

@[expose] public section

open Set Real Filter
open scoped Topology

namespace PhysicsMath.Astrophysics.StructureFormation

/-- `r` with the velocity `r'` is the radius of a **spherical shell** at the times of `s`:
`r'' = -m/r² + q r`. -/
def IsShellOrbit (m : ℝ) (q r r' : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, 0 < r t ∧ HasDerivAt r (r' t) t ∧ HasDerivAt r' (-m / r t ^ 2 + q t * r t) t

/-- `ξ` solves the equation of a shell **linearized** about the radius `r`:
`ξ'' = (2 m/r³ + q) ξ`. -/
def IsShellPerturbation (m : ℝ) (q r ξ ξ' : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt ξ (ξ' t) t ∧ HasDerivAt ξ' ((2 * m / r t ^ 3 + q t) * ξ t) t

/-- The **density contrast** `δ = -3 ξ/r` of a shell whose radius `r` is perturbed by `ξ`: the mass
inside is kept, so the density is proportional to `1/r³`. -/
noncomputable def densityContrast (r ξ : ℝ → ℝ) (t : ℝ) : ℝ := -3 * ξ t / r t

/-- `δ` with the derivative `δ'` solves the **growth equation** `δ'' + 2 H δ' = σ δ` with the
Hubble rate `H` and the source `σ = 4π G ρ`. -/
def IsGrowthSolution (H σ δ δ' : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt δ (δ' t) t ∧ HasDerivAt δ' (σ t * δ t - 2 * H t * δ' t) t

variable {m t₀ : ℝ} {q r r' ξ ξ' δ δ' H : ℝ → ℝ} {s : Set ℝ}

/-- **The growth equation of a shell**: `δ = -3 ξ/r` solves `δ'' + 2 (r'/r) δ' = (3 m/r³) δ`. -/
theorem IsShellPerturbation.isGrowthSolution (hξ : IsShellPerturbation m q r ξ ξ' s)
    (hr : IsShellOrbit m q r r' s) :
    IsGrowthSolution (fun t => r' t / r t) (fun t => 3 * m / r t ^ 3) (densityContrast r ξ)
      (fun t => -3 * (ξ' t * r t - ξ t * r' t) / r t ^ 2) s := by
  intro t ht
  obtain ⟨hr0, hr1, hr2⟩ := hr t ht
  obtain ⟨hξ1, hξ2⟩ := hξ t ht
  have hne := hr0.ne'
  refine ⟨((hξ1.const_mul (-3)).fun_div hr1 hne).congr_deriv (by ring), ?_⟩
  refine ((((hξ2.fun_mul hr1).fun_sub (hξ1.fun_mul hr2)).const_mul (-3)).fun_div
    (hr1.fun_pow 2) (pow_ne_zero 2 hne)).congr_deriv ?_
  simp only [densityContrast]
  push_cast
  field_simp
  ring

/-! ### A flat universe of dust -/

private theorem hasDerivAt_rpow_of_pos (p : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => t ^ p) (p * (t ^ p / t)) t := by
  refine (hasDerivAt_rpow_const (Or.inl ht.ne')).congr_deriv ?_
  rw [rpow_sub_one ht.ne']

/-- The shell of a flat dust universe: `r = c t^(2/3)` with `m = 2 c³/9`. -/
theorem isShellOrbit_dust {c : ℝ} (hc : 0 < c) :
    IsShellOrbit (2 * c ^ 3 / 9) (fun _ => 0) (fun t => c * t ^ (2 / 3 : ℝ))
      (fun t => c * (2 / 3 * (t ^ (2 / 3 : ℝ) / t))) (Ioi 0) := by
  intro t (ht : 0 < t)
  have hp := rpow_pos_of_pos ht (2 / 3 : ℝ)
  have hd := hasDerivAt_rpow_of_pos (2 / 3) ht
  refine ⟨mul_pos hc hp, hd.const_mul c, ?_⟩
  refine (((hd.fun_div (hasDerivAt_id t) ht.ne').const_mul (2 / 3)).const_mul c).congr_deriv ?_
  have h3 : (t ^ (2 / 3 : ℝ)) ^ 3 = t ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul ht.le,
      show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, rpow_natCast]
  have h1 := hp.ne'
  have h2 := ht.ne'
  have h4 := hc.ne'
  simp only [id_eq, zero_mul, add_zero]
  field_simp
  linear_combination (-9 : ℝ) * h3

private theorem dust_mode (p : ℝ) (hp : (p - 2 / 3) * (p + 1) = 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => p * (t ^ p / t))
      (2 / (3 * t ^ 2) * t ^ p - 2 * (2 / (3 * t)) * (p * (t ^ p / t))) t := by
  refine (((hasDerivAt_rpow_of_pos p ht).fun_div (hasDerivAt_id t) ht.ne').const_mul p).congr_deriv
    ?_
  have h := ht.ne'
  simp only [id_eq]
  field_simp
  linear_combination 3 * hp

/-- **All solutions in a flat dust universe**: with `H = 2/(3t)` and `4π G ρ = 2/(3t²)` the
solutions of the growth equation are `δ = A t^(2/3) + B t^(-1)`. -/
theorem isGrowthSolution_dust_iff :
    (∃ δ', IsGrowthSolution (fun t => 2 / (3 * t)) (fun t => 2 / (3 * t ^ 2)) δ δ' (Ioi 0))
      ↔ ∃ A B : ℝ, ∀ t, 0 < t → δ t = A * t ^ (2 / 3 : ℝ) + B * t⁻¹ := by
  constructor
  · rintro ⟨δ', h⟩
    -- `(δ' + δ/t) t^(1/3)` is constant
    have h1 : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun t => (δ' t + δ t / t) * t ^ (1 / 3 : ℝ)) 0 t := fun t (ht : 0 < t) => by
      obtain ⟨hd, hd'⟩ := h t ht
      refine ((hd'.fun_add (hd.fun_div (hasDerivAt_id t) ht.ne')).fun_mul
        (hasDerivAt_rpow_of_pos (1 / 3) ht)).congr_deriv ?_
      have := ht.ne'
      simp only [id_eq]
      field_simp
      ring
    obtain ⟨C, hC⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (h1 t ht).differentiableAt.differentiableWithinAt) fun t ht => (h1 t ht).deriv
    -- hence `t δ - (3C/5) t^(5/3)` is constant
    have h2 : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun t => t * δ t - 3 * C / 5 * t ^ (5 / 3 : ℝ)) 0 t := fun t (ht : 0 < t) => by
      refine (((hasDerivAt_id t).fun_mul (h t ht).1).fun_sub
        ((hasDerivAt_rpow_of_pos (5 / 3) ht).const_mul (3 * C / 5))).congr_deriv ?_
      have e : t ^ (5 / 3 : ℝ) / t = t * (t ^ (1 / 3 : ℝ))⁻¹ := by
        have h3 : t ^ (5 / 3 : ℝ) * t ^ (1 / 3 : ℝ) = t * t := by
          rw [← rpow_add ht, show (5 / 3 : ℝ) + 1 / 3 = (2 : ℕ) by norm_num, rpow_natCast, sq]
        have := (rpow_pos_of_pos ht (1 / 3 : ℝ)).ne'
        have := ht.ne'
        field_simp
        linear_combination h3
      have e2 : δ' t + δ t / t = C * (t ^ (1 / 3 : ℝ))⁻¹ := by
        rw [← hC t ht, mul_assoc, mul_inv_cancel₀ (rpow_pos_of_pos ht _).ne', mul_one]
      have e3 : δ t + t * δ' t = t * (δ' t + δ t / t) := by
        have := ht.ne'
        field_simp
        ring
      simp only [id_eq, one_mul]
      rw [e, e3, e2]
      ring
    obtain ⟨B, hB⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (h2 t ht).differentiableAt.differentiableWithinAt) fun t ht => (h2 t ht).deriv
    refine ⟨3 * C / 5, B, fun t ht => ?_⟩
    have h3 := hB t ht
    have e : t ^ (5 / 3 : ℝ) = t * t ^ (2 / 3 : ℝ) := by
      rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, rpow_add ht, rpow_one]
    rw [e] at h3
    have := ht.ne'
    field_simp
    field_simp at h3
    linear_combination h3
  · rintro ⟨A, B, hδ⟩
    refine ⟨fun t => A * (2 / 3 * (t ^ (2 / 3 : ℝ) / t))
      + B * ((-1) * (t ^ (-1 : ℝ) / t)), fun t (ht : 0 < t) => ?_⟩
    have heq : δ =ᶠ[𝓝 t] fun t => A * t ^ (2 / 3 : ℝ) + B * t ^ (-1 : ℝ) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun u hu => by
        rw [hδ u hu, rpow_neg_one]
    refine ⟨(((hasDerivAt_rpow_of_pos _ ht).const_mul A).fun_add
      ((hasDerivAt_rpow_of_pos _ ht).const_mul B)).congr_of_eventuallyEq heq, ?_⟩
    refine (((dust_mode (2 / 3) (by norm_num) ht).const_mul A).fun_add
      ((dust_mode (-1) (by norm_num) ht).const_mul B)).congr_deriv ?_
    rw [heq.self_of_nhds]
    ring

/-! ### A de Sitter background -/

/-- **In a de Sitter background without matter term** the solutions of `δ'' + 2 H₀ δ' = 0` are
`δ = A + B e^(-2 H₀ t)`. -/
theorem isGrowthSolution_deSitter_iff {H₀ : ℝ} (hH : H₀ ≠ 0) :
    (∃ δ', IsGrowthSolution (fun _ => H₀) (fun _ => 0) δ δ' univ)
      ↔ ∃ A B : ℝ, ∀ t, δ t = A + B * exp (-(2 * H₀) * t) := by
  have he : ∀ t, HasDerivAt (fun t => exp (-(2 * H₀) * t))
      (-(2 * H₀) * exp (-(2 * H₀) * t)) t := fun t => by
    have h := ((hasDerivAt_id t).const_mul (-(2 * H₀))).exp
    simp only [id_eq, mul_one] at h
    exact h.congr_deriv (mul_comm _ _)
  constructor
  · rintro ⟨δ', h⟩
    have h1 : ∀ t, HasDerivAt (fun t => δ' t * exp (2 * H₀ * t)) 0 t := fun t => by
      have h' := ((hasDerivAt_id t).const_mul (2 * H₀)).exp
      simp only [id_eq, mul_one] at h'
      refine ((h t (mem_univ t)).2.fun_mul h').congr_deriv ?_
      ring
    set C := δ' 0 * exp (2 * H₀ * 0) with hC
    have h2 : ∀ t, δ' t = C * exp (-(2 * H₀) * t) := fun t => by
      rw [hC, ← is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
        (fun t => (h1 t).deriv) t 0, mul_assoc, ← exp_add]
      simp
    have h3 : ∀ t, HasDerivAt (fun t => δ t + C / (2 * H₀) * exp (-(2 * H₀) * t)) 0 t := fun t => by
      refine ((h t (mem_univ t)).1.fun_add ((he t).const_mul _)).congr_deriv ?_
      rw [h2 t]
      field_simp
      ring
    refine ⟨δ 0 + C / (2 * H₀), -(C / (2 * H₀)), fun t => ?_⟩
    have h4 := is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt)
      (fun t => (h3 t).deriv) t 0
    simp only [mul_zero, exp_zero, mul_one] at h4
    linear_combination h4
  · rintro ⟨A, B, hδ⟩
    refine ⟨fun t => B * (-(2 * H₀) * exp (-(2 * H₀) * t)), fun t _ => ⟨?_, ?_⟩⟩
    · rw [funext hδ]
      exact ((he t).const_mul B).const_add A
    · refine (((he t).const_mul (-(2 * H₀))).const_mul B).congr_deriv ?_
      ring

/-- **Perturbations freeze in de Sitter space**: every solution tends to a constant. -/
theorem tendsto_of_isGrowthSolution_deSitter {H₀ : ℝ} (hH : 0 < H₀)
    (h : IsGrowthSolution (fun _ => H₀) (fun _ => 0) δ δ' univ) :
    ∃ A, Tendsto δ atTop (𝓝 A) := by
  obtain ⟨A, B, hδ⟩ := (isGrowthSolution_deSitter_iff hH.ne').1 ⟨δ', h⟩
  refine ⟨A, ?_⟩
  have h1 : Tendsto (fun t => exp (-(2 * H₀) * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  rw [funext hδ]
  simpa using (h1.const_mul B).const_add A

end PhysicsMath.Astrophysics.StructureFormation
