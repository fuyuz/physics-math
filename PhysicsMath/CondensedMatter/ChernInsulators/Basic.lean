module

public import Mathlib.Analysis.Calculus.FDeriv.Star
public import PhysicsMath.Mathematics.ChernIntegral

/-!
# Bands of a two-dimensional crystal: Berry curvature and Chern number

The Bloch states of a band of a two-dimensional crystal at the crystal momentum `k = (k₁, k₂)`,
in units of the inverse lattice constants, span a subspace of `ℂⁿ`. A band, or a group of bands
separated from the others by energy gaps, is described by the orthogonal projection `P(k)` onto
this subspace. Unlike the Bloch states themselves, `P(k)` does not depend on a choice of phases (or
of a basis), so everything defined from it is automatically gauge invariant. The rank of `P` is the
number of bands in the group and is arbitrary.

The Berry curvature is `F = tr (P [∂₁P, ∂₂P])`. For a smooth basis of Bloch states `V` with
`V†V = 1` it is `∂₁A₂ - ∂₂A₁` with the Berry connection `A_i = tr (V† ∂_i V)`, for one band
`⟨u, ∂_i u⟩`, which is purely imaginary. The Chern number is `C = (1 / 2πi) ∫∫ F` over the Brillouin
torus `[0, 2π]²`. Many authors use the real curvature `i F`, for which the Chern number is
`(1 / 2π) ∫∫ i F = -C`.

## Physical assumptions
None beyond the description of the system: the family `P(k)` is an input. That it is smooth and
periodic holds for a gapped tight-binding model with finitely many orbitals per cell and hoppings
of finite range.

## Main definitions
- `IsBand P`: `P` is a smooth family of orthogonal projections with period `2π` in both momenta
- `berryCurvature P`: `tr (P [∂₁P, ∂₂P])`
- `chernNumber P`: `(1 / 2πi) ∫∫_{[0,2π]²} tr (P [∂₁P, ∂₂P])`
- `orthonormalFrame`: a smooth orthonormal basis of Bloch states, as a frame of `P`

## Main results
- `IsBand.exists_chernNumber_eq`: **the Chern number is an integer**
- `IsBand.star_berryCurvature`: the curvature is purely imaginary
- `berryCurvature_eq_curl`: it is the curl of the Berry connection of a smooth orthonormal frame
- `chernNumber_eq_zero_of_orthonormal`: if the Bloch states can be chosen smoothly and periodically
  on the whole torus, then `C = 0`
- `chernNumber_eq_of_continuousOn`: **topological invariance** of the Chern number

## Not covered
Interactions, disorder (there is no crystal momentum without translation invariance), edge states
and the bulk-edge correspondence, finite temperature. That the Chern number is the only invariant of
a band up to deformations is not proved. Edge states of the Qi–Wu–Zhang model are in
`CondensedMatter/QuantumSpinHall/EdgeStates.lean`.

## References
- D. J. Thouless, M. Kohmoto, M. P. Nightingale, M. den Nijs, *Quantized Hall conductance in a
  two-dimensional periodic potential*, Phys. Rev. Lett. **49**, 405 (1982)
- J. E. Avron, R. Seiler, B. Simon, *Homotopy and quantization in condensed matter physics*, Phys.
  Rev. Lett. **51**, 51 (1983)
- B. Simon, *Holonomy, the quantum adiabatic theorem, and Berry's phase*, Phys. Rev. Lett. **51**,
  2167 (1983)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ChernInsulators

open Matrix Set
open PhysicsMath.Mathematics
open scoped Real

variable {n : Type*} [Fintype n] {P : ℝ × ℝ → Matrix n n ℂ}

/-- A **band** (or a group of bands separated from the rest): a family of orthogonal projections
`P(k)` in `ℂⁿ`, twice continuously differentiable and of period `2π` in both components of the
crystal momentum. -/
structure IsBand (P : ℝ × ℝ → Matrix n n ℂ) : Prop extends IsPeriodicIdempotent P where
  /-- The projection is orthogonal. -/
  isHermitian : ∀ k, (P k).IsHermitian

/-- The **Berry curvature** `F = tr (P [∂₁P, ∂₂P])`. It is purely imaginary. -/
noncomputable def berryCurvature (P : ℝ × ℝ → Matrix n n ℂ) (k : ℝ × ℝ) : ℂ :=
  projectionCurvature P k

/-- The **Chern number** `(1 / 2πi) ∫∫_{[0,2π]²} F` of the band `P`. -/
noncomputable def chernNumber (P : ℝ × ℝ → Matrix n n ℂ) : ℂ := chernIntegral P

/-- The Chern number is the integral of the Berry curvature over the Brillouin torus divided by
`2πi`. -/
theorem chernNumber_eq_integral (P : ℝ × ℝ → Matrix n n ℂ) :
    chernNumber P = (2 * π * Complex.I)⁻¹
      * ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, berryCurvature P (x, y) := rfl

/-- **The Chern number of a band is an integer.** -/
theorem IsBand.exists_chernNumber_eq (hP : IsBand P) : ∃ C : ℤ, chernNumber P = C :=
  hP.toIsPeriodicIdempotent.exists_chernIntegral_eq

omit [Fintype n] in
/-- The derivative of a family of Hermitian matrices is Hermitian. -/
theorem isHermitian_matrixDeriv {H : ℝ × ℝ → Matrix n n ℂ} (hH : ∀ k, (H k).IsHermitian)
    (e k : ℝ × ℝ) : (matrixDeriv e H k).IsHermitian := by
  ext i j
  have h : (fun x => H x i j) = fun x => star (H x j i) :=
    funext fun x => ((hH x).apply i j).symm
  rw [Matrix.conjTranspose_apply, matrixDeriv_apply, matrixDeriv_apply, h, fderiv_star]
  rfl

/-- The Berry curvature of a band is purely imaginary. -/
theorem IsBand.star_berryCurvature (hP : IsBand P) (k : ℝ × ℝ) :
    star (berryCurvature P k) = -berryCurvature P k := by
  have h0 := (hP.isHermitian k).eq
  have h1 := (isHermitian_matrixDeriv hP.isHermitian (1, 0) k).eq
  have h2 := (isHermitian_matrixDeriv hP.isHermitian (0, 1) k).eq
  rw [berryCurvature, projectionCurvature, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h0, h1, h2,
    Matrix.trace_mul_comm, ← Matrix.trace_neg, ← Matrix.mul_neg, neg_sub]

/-- A smooth orthonormal basis of Bloch states on the open set `U`: the columns of `V` satisfy
`V†V = 1` and `V V† = P`. -/
noncomputable def orthonormalFrame {r : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (V : ℝ × ℝ → Matrix n (Fin r) ℂ) (hV : ∀ k ∈ U, SmoothMatrixAt 2 V k)
    (h1 : ∀ k ∈ U, (V k)ᴴ * V k = 1) (h2 : ∀ k ∈ U, V k * (V k)ᴴ = P k) :
    ProjectionFrame P U r where
  V := V
  W k := (V k)ᴴ
  isOpen := hU
  smooth_V := hV
  smooth_W k hk := (hV k hk).conjTranspose
  left_inv := h1
  proj := h2

/-- **The curvature is the curl of the Berry connection** `A_i = tr (V† ∂_i V)` of a smooth
orthonormal frame: `F = ∂₁A₂ - ∂₂A₁`. -/
theorem berryCurvature_eq_curl {r : ℕ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (V : ℝ × ℝ → Matrix n (Fin r) ℂ) (hV : ∀ k ∈ U, SmoothMatrixAt 2 V k)
    (h1 : ∀ k ∈ U, (V k)ᴴ * V k = 1) (h2 : ∀ k ∈ U, V k * (V k)ᴴ = P k) {k : ℝ × ℝ}
    (hk : k ∈ U) :
    berryCurvature P k
      = fderiv ℝ (fun q => ((V q)ᴴ * matrixDeriv (0, 1) V q).trace) k (1, 0)
        - fderiv ℝ (fun q => ((V q)ᴴ * matrixDeriv (1, 0) V q).trace) k (0, 1) :=
  (orthonormalFrame hU V hV h1 h2).curvature_eq hk

/-- **The Chern number is an obstruction**: if the band has a smooth orthonormal basis of Bloch
states with period `2π` on the whole momentum plane, then `C = 0`. -/
theorem chernNumber_eq_zero_of_orthonormal {r : ℕ} (V : ℝ × ℝ → Matrix n (Fin r) ℂ)
    (hV : ∀ k, SmoothMatrixAt 2 V k) (h1 : ∀ k, (V k)ᴴ * V k = 1)
    (h2 : ∀ k, V k * (V k)ᴴ = P k) (hV₁ : ∀ k, V (k + (2 * π, 0)) = V k)
    (hV₂ : ∀ k, V (k + (0, 2 * π)) = V k) : chernNumber P = 0 :=
  chernIntegral_eq_zero_of_frame
    (orthonormalFrame isOpen_univ V (fun k _ => hV k) (fun k _ => h1 k) fun k _ => h2 k)
    (fun _ => mem_univ _) hV₁ hV₂ (fun k => congrArg conjTranspose (hV₁ k))
    fun k => congrArg conjTranspose (hV₂ k)

/-- **Topological invariance**: along a family of bands which, together with its first derivatives
in the momentum, depends continuously on a parameter in a connected set, the Chern number is
constant. -/
theorem chernNumber_eq_of_continuousOn {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {P : X → ℝ × ℝ → Matrix n n ℂ} (hP : ∀ t ∈ s, IsBand (P t))
    (h0 : ∀ i j, ContinuousOn (fun z : X × (ℝ × ℝ) => P z.1 z.2 i j) (s ×ˢ univ))
    (h1 : ∀ i j, ContinuousOn (fun z : X × (ℝ × ℝ) => matrixDeriv (1, 0) (P z.1) z.2 i j)
      (s ×ˢ univ))
    (h2 : ∀ i j, ContinuousOn (fun z : X × (ℝ × ℝ) => matrixDeriv (0, 1) (P z.1) z.2 i j)
      (s ×ˢ univ))
    {a b : X} (ha : a ∈ s) (hb : b ∈ s) : chernNumber (P a) = chernNumber (P b) :=
  chernIntegral_eq_of_continuousOn hs (fun t ht => (hP t ht).toIsPeriodicIdempotent) h0 h1 h2 ha hb

end PhysicsMath.CondensedMatter.ChernInsulators
