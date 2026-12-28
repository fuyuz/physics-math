module

public import PhysicsMath.ClassicalMechanics.Oscillations.Basic
public import PhysicsMath.Mathematics.LinearOscillator
public import PhysicsMath.Mathematics.SimultaneousDiagonalization

/-!
# Normal modes

`M` and `K` can be diagonalized together: there is a basis `eᵢ` with `M(eᵢ, eⱼ) = δᵢⱼ` and
`K(eᵢ, eⱼ) = μᵢ δᵢⱼ`, the **normal modes**. The **normal coordinates** `yᵢ = M(eᵢ, q)` then
obey independent equations `ÿᵢ + μᵢ yᵢ = 0`, so the solutions of `M q̈ + K q = 0` are exactly the
superpositions `q = ∑ᵢ (aᵢ C_μᵢ(t) + bᵢ S_μᵢ(t)) eᵢ`, where (`Mathematics/LinearOscillator.lean`)

| `μ` | `C_μ(t)` | `S_μ(t)` | motion |
|---|---|---|---|
| `μ = ω² > 0` | `cos ωt` | `sin ωt / ω` | oscillation |
| `μ = 0` | `1` | `t` | uniform motion |
| `μ = -κ² < 0` | `cosh κt` | `sinh κt / κ` | exponential departure |

## Physical assumptions
- The principle of stationary action, `IsStationary` (from `Lagrangian/Postulates.lean`).

## Main results
- `NormalModes`, `exists_normalModes`
- `NormalModes.isSolution_iff_coordinates`: the equations decouple
- `NormalModes.isSolution_iff`: solutions are the superpositions of normal modes
- `NormalModes.isSolution_iff_cos_sin`: for positive `μ`, `a cos ωt + b sin ωt`

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §23
-/

@[expose] public section

open PhysicsMath.Mathematics Real
open scoped ContDiff

namespace PhysicsMath.ClassicalMechanics.Oscillations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A basis of **normal modes**: orthonormal for the mass matrix, and diagonalizing the stiffness
matrix. The eigenvalue `μᵢ` is the square of the angular frequency if it is positive. -/
structure NormalModes (S : OscillatingSystem E) (ι : Type*) [DecidableEq ι] where
  /-- The mode vectors `eᵢ`. -/
  basis : Module.Basis ι ℝ E
  /-- The eigenvalues `μᵢ`, the squared frequencies. -/
  eigenvalue : ι → ℝ
  mass_eq : ∀ i j, S.mass (basis i) (basis j) = if i = j then 1 else 0
  stiffness_eq : ∀ i j, S.stiffness (basis i) (basis j) = if i = j then eigenvalue i else 0

/-- Every system of finitely many degrees of freedom has a basis of normal modes. -/
theorem exists_normalModes [FiniteDimensional ℝ E] (S : OscillatingSystem E) :
    Nonempty (NormalModes S (Fin (Module.finrank ℝ E))) := by
  have key := exists_basis_diagonal (V := E)
    ((ContinuousLinearMap.coeLM ℝ).comp (S.mass : E →ₗ[ℝ] StrongDual ℝ E))
    ((ContinuousLinearMap.coeLM ℝ).comp (S.stiffness : E →ₗ[ℝ] StrongDual ℝ E))
    S.mass_symm S.mass_pos S.stiffness_symm
  obtain ⟨b, μ, hM, hK⟩ := key
  exact ⟨⟨b, μ, hM, hK⟩⟩

namespace NormalModes

variable {S : OscillatingSystem E} {ι : Type*} [DecidableEq ι] (N : NormalModes S ι)

/-- The normal coordinate `M(eᵢ, q)` is the `i`-th coordinate in the basis of modes. -/
theorem mass_apply_eq_repr (i : ι) (q : E) : S.mass (N.basis i) q = N.basis.repr q i := by
  have h : (S.mass (N.basis i) : E →ₗ[ℝ] ℝ) = N.basis.coord i :=
    N.basis.ext fun j => by
      rw [ContinuousLinearMap.coe_coe, N.mass_eq, Module.Basis.coord_apply,
        N.basis.repr_self, Finsupp.single_apply]
  exact LinearMap.congr_fun h q

/-- `K eᵢ = μᵢ M eᵢ`: the normal modes are the generalized eigenvectors. -/
theorem stiffness_basis (i : ι) :
    S.stiffness (N.basis i) = N.eigenvalue i • S.mass (N.basis i) := by
  refine ContinuousLinearMap.coe_injective (N.basis.ext fun j => ?_)
  change S.stiffness (N.basis i) (N.basis j) = N.eigenvalue i * S.mass (N.basis i) (N.basis j)
  rw [N.stiffness_eq, N.mass_eq, mul_ite, mul_one, mul_zero]

theorem stiffness_apply (i : ι) (q : E) :
    S.stiffness q (N.basis i) = N.eigenvalue i * S.mass (N.basis i) q := by
  rw [S.stiffness_symm, N.stiffness_basis]
  rfl

variable [Fintype ι]

/-- **The equations decouple**: `q` solves `M q̈ + K q = 0` if and only if every normal coordinate
`yᵢ` is `C²` and solves `ÿᵢ + μᵢ yᵢ = 0`. -/
theorem isSolution_iff_coordinates {ι : Type*} [DecidableEq ι] [Finite ι] (N : NormalModes S ι)
    (q : ℝ → E) :
    S.IsSolution q ↔ ∀ i, ContDiff ℝ 2 (fun t => S.mass (N.basis i) (q t)) ∧
      ∀ t, deriv (deriv fun t => S.mass (N.basis i) (q t)) t
        + N.eigenvalue i * S.mass (N.basis i) (q t) = 0 := by
  have := Fintype.ofFinite ι
  have expand : ∀ x : E, x = ∑ i, S.mass (N.basis i) x • N.basis i := fun x => by
    simp only [N.mass_apply_eq_repr]
    exact (N.basis.sum_repr x).symm
  -- the derivatives of the coordinates of a `C²` curve
  have coord : ∀ (i : ι), ContDiff ℝ 2 q → ∀ t,
      deriv (deriv fun t => S.mass (N.basis i) (q t)) t
        = S.mass (N.basis i) (deriv (deriv q) t) := by
    intro i hq t
    have hq1 : ContDiff ℝ 1 (deriv q) := hq.deriv'
    have h1 : deriv (fun t => S.mass (N.basis i) (q t))
        = fun t => S.mass (N.basis i) (deriv q t) :=
      funext fun t => ((S.mass (N.basis i)).hasFDerivAt.comp_hasDerivAt t
        ((hq.differentiable two_ne_zero) t).hasDerivAt).deriv
    rw [h1]
    exact ((S.mass (N.basis i)).hasFDerivAt.comp_hasDerivAt t
      ((hq1.differentiable one_ne_zero) t).hasDerivAt).deriv
  have component : ∀ (i : ι) (a x : E), (S.mass a + S.stiffness x) (N.basis i)
      = S.mass (N.basis i) a + N.eigenvalue i * S.mass (N.basis i) x := fun i a x => by
    rw [_root_.add_apply, S.mass_symm, N.stiffness_apply]
  constructor
  · intro h i
    refine ⟨(S.mass (N.basis i)).contDiff.comp h.contDiff, fun t => ?_⟩
    rw [coord i h.contDiff, ← component, h.equation, _root_.zero_apply]
  · intro h
    have hq : ContDiff ℝ 2 q := by
      have : q = fun t => ∑ i, S.mass (N.basis i) (q t) • N.basis i :=
        funext fun t => expand (q t)
      rw [this]
      exact ContDiff.sum fun i _ => (h i).1.smul contDiff_const
    refine ⟨hq, fun t => ContinuousLinearMap.coe_injective (N.basis.ext fun i => ?_)⟩
    change (S.mass (deriv (deriv q) t) + S.stiffness (q t)) (N.basis i) = 0
    rw [component, ← coord i hq]
    exact (h i).2 t

/-- The superposition `∑ᵢ (aᵢ C_μᵢ(t) + bᵢ S_μᵢ(t)) eᵢ` of normal modes. -/
noncomputable def superposition (a b : ι → ℝ) (t : ℝ) : E :=
  ∑ i, (a i * cosMode (N.eigenvalue i) t + b i * sinMode (N.eigenvalue i) t) • N.basis i

/-- The normal coordinates of a superposition. -/
theorem mass_superposition (a b : ι → ℝ) (i : ι) (t : ℝ) :
    S.mass (N.basis i) (N.superposition a b t)
      = a i * cosMode (N.eigenvalue i) t + b i * sinMode (N.eigenvalue i) t := by
  simp [superposition, N.mass_eq]

/-- Every superposition of normal modes is a solution. -/
theorem isSolution_superposition (a b : ι → ℝ) : S.IsSolution (N.superposition a b) := by
  rw [N.isSolution_iff_coordinates]
  intro i
  simp only [mass_superposition]
  refine ⟨(contDiff_const.mul (contDiff_cosMode _)).add
    (contDiff_const.mul (contDiff_sinMode _)), fun t => ?_⟩
  set μ := N.eigenvalue i
  have h1 : deriv (fun t => a i * cosMode μ t + b i * sinMode μ t)
      = fun t => a i * (-μ * sinMode μ t) + b i * cosMode μ t :=
    funext fun t => (((hasDerivAt_cosMode μ t).const_mul _).add
      ((hasDerivAt_sinMode μ t).const_mul _)).deriv
  have h2 : HasDerivAt (fun t => a i * (-μ * sinMode μ t) + b i * cosMode μ t)
      (a i * (-μ * cosMode μ t) + b i * (-μ * sinMode μ t)) t :=
    (((hasDerivAt_sinMode μ t).const_mul (-μ)).const_mul _).add
      ((hasDerivAt_cosMode μ t).const_mul _)
  rw [h1, h2.deriv]
  ring

/-- **The solutions of the equations of motion are exactly the superpositions of normal
modes.** -/
theorem isSolution_iff (q : ℝ → E) :
    S.IsSolution q ↔ ∃ a b : ι → ℝ, q = N.superposition a b := by
  constructor
  · intro h
    have hc := (N.isSolution_iff_coordinates q).1 h
    set y : ι → ℝ → ℝ := fun i t => S.mass (N.basis i) (q t) with hy
    refine ⟨fun i => y i 0, fun i => deriv (y i) 0, funext fun t => ?_⟩
    have hcoord : ∀ i, y i t = y i 0 * cosMode (N.eigenvalue i) t
        + deriv (y i) 0 * sinMode (N.eigenvalue i) t := by
      intro i
      have hy2 : ContDiff ℝ 2 (y i) := (hc i).1
      have hy1 : ContDiff ℝ 1 (deriv (y i)) := hy2.deriv'
      refine eq_cosMode_add_sinMode (fun s => (hy2.differentiable two_ne_zero s).hasDerivAt)
        (fun s => ?_) t
      refine ((hy1.differentiable one_ne_zero) s).hasDerivAt.congr_deriv ?_
      have := (hc i).2 s
      change deriv (deriv (y i)) s + N.eigenvalue i * y i s = 0 at this
      linarith
    rw [superposition, ← N.basis.sum_repr (q t)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← N.mass_apply_eq_repr, ← hcoord i]
  · rintro ⟨a, b, rfl⟩
    exact N.isSolution_superposition a b

/-- If all `μᵢ` are positive (`K` positive definite), with `ωᵢ = √μᵢ`, the solutions are
`q = ∑ᵢ (aᵢ cos ωᵢt + bᵢ sin ωᵢt) eᵢ`. -/
theorem isSolution_iff_cos_sin (hpos : ∀ i, 0 < N.eigenvalue i) (q : ℝ → E) :
    S.IsSolution q ↔ ∃ a b : ι → ℝ, q = fun t => ∑ i,
      (a i * cos (√(N.eigenvalue i) * t) + b i * sin (√(N.eigenvalue i) * t)) • N.basis i := by
  have key : ∀ a b : ι → ℝ, N.superposition a b = fun t => ∑ i,
      (a i * cos (√(N.eigenvalue i) * t)
        + (b i / √(N.eigenvalue i)) * sin (√(N.eigenvalue i) * t)) • N.basis i := by
    intro a b
    refine funext fun t => Finset.sum_congr rfl fun i _ => ?_
    rw [cosMode_of_pos (hpos i), sinMode_of_pos (hpos i), mul_div_assoc', div_mul_eq_mul_div]
  rw [N.isSolution_iff]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a, fun i => b i / √(N.eigenvalue i), key a b⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨a, fun i => b i * √(N.eigenvalue i), ?_⟩
    rw [key]
    simp only [mul_div_cancel_right₀ _ (sqrt_pos.2 (hpos _)).ne']

end NormalModes

end PhysicsMath.ClassicalMechanics.Oscillations
