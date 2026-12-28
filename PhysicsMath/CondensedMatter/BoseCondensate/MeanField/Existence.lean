module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import PhysicsMath.CondensedMatter.BoseCondensate.MeanField.Basic
public import PhysicsMath.Mathematics.GlobalFlow
public import PhysicsMath.Mathematics.RadialRetraction

/-!
# Solutions for all times

The equation of Hartree and the Schrödinger equation of `N` particles on finitely many sites have a
solution for all times from every initial state, so the statements of `Depletion.lean` and
`Observables.lean` are not empty.

The right-hand side of the equation of Hartree is Lipschitz only on bounded sets. It is composed
with the radial retraction onto a ball; the solution of the new equation keeps its norm, stays in
the ball and therefore solves the equation of Hartree.

## Physical assumptions
- Those of `Basic.lean`.

## Main results
- `exists_solvesHartree`: global solutions of the equation of Hartree
- `exists_isSchrodingerEvolution_nBody`: global solutions of the Schrödinger equation of `H_N`

## References
- P. Pickl, *A simple derivation of mean field limits for quantum systems*, Lett. Math. Phys.
  **97**, 151 (2011)
-/

@[expose] public section

open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open Matrix PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Foundations

namespace PhysicsMath.CondensedMatter.BoseCondensate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The right-hand side of the equation of Hartree depends smoothly on the wave function. -/
theorem contDiff_hartree (h : Matrix ι ι ℂ) (w : ι → ι → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun v : EuclideanSpace ℂ ι =>
      toEuclideanCLM (𝕜 := ℂ) (hartreeMatrix h w v) v := by
  have hc : ∀ a : ι, ContDiff ℝ n fun v : EuclideanSpace ℂ ι => v a := fun a =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℂ) a).contDiff
  refine (contDiff_piLp 2).2 fun a => ?_
  have e : (fun v : EuclideanSpace ℂ ι =>
        (toEuclideanCLM (𝕜 := ℂ) (hartreeMatrix h w v) v).ofLp a)
      = fun v => (∑ b, h a b * v b)
          + (∑ b, (w a b : ℂ) * ((‖v b‖ ^ 2 : ℝ) : ℂ)) * v a := by
    funext v
    rw [hartreeMatrix, map_add, _root_.add_apply, PiLp.add_apply]
    congr 1
    refine (mulVec_diagonal _ _ a).trans ?_
    simp [meanPotential]
  rw [e]
  refine (ContDiff.sum fun b _ => contDiff_const.mul (hc b)).add
    ((ContDiff.sum fun b _ => contDiff_const.mul ?_).mul (hc a))
  exact Complex.ofRealCLM.contDiff.comp ((hc b).norm_sq ℂ)

/-- **The equation of Hartree has a solution for all times** from every initial wave function. -/
theorem exists_solvesHartree {ħ : ℝ} (hħ : 0 < ħ) {h : Matrix ι ι ℂ} (hh : h.IsHermitian)
    (w : ι → ι → ℝ) (φ₀ : EuclideanSpace ℂ ι) :
    ∃ φ : ℝ → EuclideanSpace ℂ ι, SolvesHartree ħ h w φ ∧ φ 0 = φ₀ := by
  set R : ℝ := ‖φ₀‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  set c : ℂ := -(Complex.I / ħ) with hc
  set F : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι :=
    fun v => c • toEuclideanCLM (𝕜 := ℂ) (hartreeMatrix h w v) v with hF
  have hFd : ContDiff ℝ 1 F := (contDiff_hartree h w).const_smul c
  obtain ⟨K, hK⟩ := hFd.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : EuclideanSpace ℂ ι) R) (isCompact_closedBall _ _)
  have hG : LipschitzWith (K * 2) fun v => F (radialRetraction R v) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    have hm : ∀ z : EuclideanSpace ℂ ι, radialRetraction R z ∈ Metric.closedBall 0 R := fun z =>
      mem_closedBall_zero_iff.2 (norm_radialRetraction_le hR0 z)
    refine (hK.dist_le_mul _ (hm u) _ (hm v)).trans ?_
    rw [NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((lipschitzWith_radialRetraction hR0).dist_le_mul u v) K.2
  obtain ⟨Z, _, hZ0, hZ⟩ := exists_isTame_flow
    (b := fun _ v => F (radialRetraction R v)) (hG.continuous.comp continuous_snd) fun _ => hG
  set φ : ℝ → EuclideanSpace ℂ ι := fun t => Z t φ₀ with hφ
  have hd : ∀ t, HasDerivAt φ (F (radialRetraction R (φ t))) t := hZ φ₀
  -- the norm is conserved
  have hnorm : ∀ t, ‖φ t‖ = ‖φ₀‖ := by
    have h0 : ∀ t, HasDerivAt (fun s => ⟪φ s, φ s⟫_ℂ) 0 t := by
      intro t
      set r : ℝ := R / max R ‖φ t‖ with hr
      set M := toEuclideanCLM (𝕜 := ℂ) (hartreeMatrix h w (radialRetraction R (φ t))) with hM
      have hsa : IsSelfAdjoint M := by
        have : IsSelfAdjoint (hartreeMatrix h w (radialRetraction R (φ t))) :=
          isHermitian_hartreeMatrix hh w _
        exact this.map (toEuclideanCLM (𝕜 := ℂ))
      have hF' : F (radialRetraction R (φ t)) = c • (r : ℂ) • M (φ t) := by
        simp only [hF]
        rw [← hM]
        congr 1
        rw [radialRetraction, ← hr, ← Complex.coe_smul, map_smul]
      refine ((hd t).inner ℂ (hd t)).congr_deriv ?_
      have hs := hsa.isSymmetric (φ t) (φ t)
      rw [ContinuousLinearMap.coe_coe] at hs
      rw [hF', smul_smul, inner_smul_right, inner_smul_left, hs, ← add_mul, map_mul,
        Complex.conj_ofReal, hc, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofReal]
      ring
    intro t
    have h1 : ⟪φ t, φ t⟫_ℂ = ⟪φ 0, φ 0⟫_ℂ :=
      is_const_of_deriv_eq_zero (fun s => (h0 s).differentiableAt) (fun s => (h0 s).deriv) t 0
    have h2 : φ 0 = φ₀ := hZ0 φ₀
    rw [← h2, @norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, h1]
  refine ⟨φ, ⟨hħ, fun t => (hd t).differentiableAt, fun t => ?_⟩, hZ0 φ₀⟩
  have hr : radialRetraction R (φ t) = φ t :=
    radialRetraction_of_norm_le hR0 (by rw [hnorm, hR]; linarith)
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
  have hi : Complex.I * ħ * c = 1 := by
    rw [hc]
    field_simp
    rw [Complex.I_sq, neg_neg]
  rw [(hd t).deriv, hr]
  simp only [hF]
  rw [smul_smul, hi, one_smul]

/-- **The Schrödinger equation of `N` particles has a solution for all times** from every initial
state. -/
theorem exists_isSchrodingerEvolution_nBody {N : ℕ} {ħ : ℝ} (hħ : 0 < ħ) {h : Matrix ι ι ℂ}
    (hh : h.IsHermitian) (w : ι → ι → ℝ) (ψ₀ : PowerSpace ι N) :
    ∃ ψ : ℝ → PowerSpace ι N,
      IsSchrodingerEvolution ħ (nBodyHamiltonian N hh w) ψ ∧ ψ 0 = ψ₀ := by
  set c : ℂ := -(Complex.I / ħ) with hc
  set A : PowerSpace ι N →L[ℂ] PowerSpace ι N := c • nBodyOperator h w with hA
  obtain ⟨Z, _, hZ0, hZ⟩ := exists_isTame_flow (b := fun _ v => A v)
    (A.continuous.comp continuous_snd) fun _ => A.lipschitzWith
  refine ⟨fun t => Z t ψ₀, ⟨hħ, fun t => (hZ ψ₀ t).differentiableAt, fun t => ?_⟩, hZ0 ψ₀⟩
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ.ne'
  have hi : Complex.I * ħ * c = 1 := by
    rw [hc]
    field_simp
    rw [Complex.I_sq, neg_neg]
  rw [(hZ ψ₀ t).deriv, hA, _root_.smul_apply, smul_smul, hi, one_smul]
  rfl

end PhysicsMath.CondensedMatter.BoseCondensate
