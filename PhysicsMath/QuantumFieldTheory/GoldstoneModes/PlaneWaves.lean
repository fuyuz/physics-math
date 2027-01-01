module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import PhysicsMath.Mathematics.PartialDeriv
public import PhysicsMath.SpaceTime.Minkowski.Basic

/-!
# Fields of broken symmetries without Lorentz invariance

For fields `π_a` with the quadratic Lagrangian `½ π·ρπ̇ + ½ |π̇|² - ½ |∇π|²`, with a real
antisymmetric matrix `ρ`, the equation of motion is `π̈ - ρπ̇ - Δπ = 0`, and the plane wave
`π = Re(a e^{i(k·x - ωt)})` solves it exactly if `(ω² + ω H - k²) a = 0` with the matrix
`H = -iρ`.

## Physical assumptions
The Lagrangian is an input that describes the low-energy fields of a system with `n` broken
symmetries; `ρ_ab` is the density in the ground state of the commutator of two broken charges. The
Lagrangian is quadratic (the free approximation), with all velocities equal to `1`. That these are
the fields of the low-energy theory is not derived.

## Main definitions
- `goldstoneLagrangian ρ π πt gradπ`, `SolvesGoldstoneEquation ρ π`
- `chargeMatrix ρ`: the matrix `H = -iρ`
- `modeWave k ω a`: the plane wave

## Main results
- `solvesGoldstoneEquation_iff`: the equation of motion, derived from the Lagrangian
- `solvesGoldstoneEquation_modeWave_iff`: the equation for the amplitude

## References
- H. Watanabe, H. Murayama, *Unified Description of Nambu-Goldstone Bosons without Lorentz
  Invariance*, Phys. Rev. Lett. 108, 251602 (2012)
-/

@[expose] public section

namespace PhysicsMath.QuantumFieldTheory.GoldstoneModes

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski

variable {ι : Type*} [Fintype ι] {ρ : Matrix ι ι ℝ}

/-! ### The Lagrangian and the equation of motion -/

/-- `ℒ = ½ π·ρπ̇ + ½ |π̇|² - ½ |∇π|²`; `πt` is `π̇` and `g i` is `∂_i π`. -/
noncomputable def goldstoneLagrangian (ρ : Matrix ι ι ℝ) (π πt : ι → ℝ) (g : Fin 3 → ι → ℝ) : ℝ :=
  π ⬝ᵥ (ρ *ᵥ πt) / 2 + πt ⬝ᵥ πt / 2 - (∑ i, g i ⬝ᵥ g i) / 2

/-- The canonical momentum `∂ℒ/∂π̇_a = π̇_a - ½ (ρπ)_a`. -/
noncomputable def goldstoneMomentum (ρ : Matrix ι ι ℝ) (π πt : ι → ℝ) : ι → ℝ :=
  πt - (1 / 2 : ℝ) • (ρ *ᵥ π)

/-- The derivative `∂ℒ/∂π_a = ½ (ρπ̇)_a`. -/
noncomputable def goldstoneForce (ρ : Matrix ι ι ℝ) (πt : ι → ℝ) : ι → ℝ :=
  (1 / 2 : ℝ) • (ρ *ᵥ πt)

private theorem hasDerivAt_dotProduct_line (u v e e' : ι → ℝ) :
    HasDerivAt (fun s : ℝ => (u + s • e) ⬝ᵥ (v + s • e')) (e ⬝ᵥ v + u ⬝ᵥ e') 0 := by
  have h : (fun s : ℝ => (u + s • e) ⬝ᵥ (v + s • e'))
      = fun s => u ⬝ᵥ v + s * (e ⬝ᵥ v + u ⬝ᵥ e') + s ^ 2 * (e ⬝ᵥ e') := by
    funext s
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [h]
  refine ((((hasDerivAt_id (0 : ℝ)).mul_const (e ⬝ᵥ v + u ⬝ᵥ e')).const_add (u ⬝ᵥ v)).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (e ⬝ᵥ e'))).congr_deriv ?_
  simp

variable [DecidableEq ι]

/-- `goldstoneMomentum` is the derivative of the Lagrangian in `π̇_a`. -/
theorem hasDerivAt_goldstoneLagrangian_velocity (hρ : ρᵀ = -ρ) (π πt : ι → ℝ)
    (g : Fin 3 → ι → ℝ) (a : ι) :
    HasDerivAt (fun s : ℝ => goldstoneLagrangian ρ π (πt + s • Pi.single a 1) g)
      (goldstoneMomentum ρ π πt a) 0 := by
  have h1 := hasDerivAt_dotProduct_line π (ρ *ᵥ πt) 0 (ρ *ᵥ Pi.single a 1)
  have h2 := hasDerivAt_dotProduct_line πt πt (Pi.single a 1) (Pi.single a 1)
  simp only [smul_zero, add_zero, ← mulVec_smul, ← mulVec_add] at h1
  refine (((h1.div_const 2).add (h2.div_const 2)).sub_const
    ((∑ i, g i ⬝ᵥ g i) / 2)).congr_deriv ?_
  have h : π ⬝ᵥ (ρ *ᵥ Pi.single a 1) = -(ρ *ᵥ π) a := by
    rw [dotProduct_mulVec, dotProduct_single_one, ← mulVec_transpose, hρ, neg_mulVec,
      Pi.neg_apply]
  rw [zero_dotProduct, h, single_one_dotProduct, dotProduct_single_one, goldstoneMomentum,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `goldstoneForce` is the derivative of the Lagrangian in `π_a`. -/
theorem hasDerivAt_goldstoneLagrangian_field (π πt : ι → ℝ) (g : Fin 3 → ι → ℝ) (a : ι) :
    HasDerivAt (fun s : ℝ => goldstoneLagrangian ρ (π + s • Pi.single a 1) πt g)
      (goldstoneForce ρ πt a) 0 := by
  have h1 := hasDerivAt_dotProduct_line π (ρ *ᵥ πt) (Pi.single a 1) 0
  simp only [smul_zero, add_zero] at h1
  refine (((h1.div_const 2).add_const (πt ⬝ᵥ πt / 2)).sub_const
    ((∑ i, g i ⬝ᵥ g i) / 2)).congr_deriv ?_
  rw [single_one_dotProduct, dotProduct_zero, add_zero, goldstoneForce, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- `-∂_i π_a` is the derivative of the Lagrangian in `∂_i π_a`. -/
theorem hasDerivAt_goldstoneLagrangian_gradient (π πt : ι → ℝ) (g : Fin 3 → ι → ℝ) (i : Fin 3)
    (a : ι) :
    HasDerivAt (fun s : ℝ => goldstoneLagrangian ρ π πt (g + Pi.single i (s • Pi.single a 1)))
      (-g i a) 0 := by
  have h2 := hasDerivAt_dotProduct_line (g i) (g i) (Pi.single a 1) (Pi.single a 1)
  have he : (fun s : ℝ => goldstoneLagrangian ρ π πt (g + Pi.single i (s • Pi.single a 1)))
      = fun s => π ⬝ᵥ (ρ *ᵥ πt) / 2 + πt ⬝ᵥ πt / 2
        - ((g i + s • Pi.single a 1) ⬝ᵥ (g i + s • Pi.single a 1)
          + ∑ j ∈ Finset.univ.erase i, g j ⬝ᵥ g j) / 2 := by
    funext s
    have h : ∑ j ∈ Finset.univ.erase i, (g + Pi.single i (s • Pi.single a 1) : Fin 3 → ι → ℝ) j
          ⬝ᵥ (g + Pi.single i (s • Pi.single a 1) : Fin 3 → ι → ℝ) j
        = ∑ j ∈ Finset.univ.erase i, g j ⬝ᵥ g j :=
      Finset.sum_congr rfl fun j hj => by
        rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]
    rw [goldstoneLagrangian, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, Pi.add_apply,
      Pi.single_eq_same]
  rw [he]
  refine (((h2.add_const (∑ j ∈ Finset.univ.erase i, g j ⬝ᵥ g j)).div_const 2).const_sub
    (π ⬝ᵥ (ρ *ᵥ πt) / 2 + πt ⬝ᵥ πt / 2)).congr_deriv ?_
  rw [single_one_dotProduct, dotProduct_single_one]
  ring

/-- **The Euler–Lagrange equation** `∂_t (∂ℒ/∂π̇_a) + ∑_i ∂_i (∂ℒ/∂(∂_i π_a)) = ∂ℒ/∂π_a` for a
twice continuously differentiable field; the coordinate `0` is the time. -/
structure SolvesGoldstoneEquation (ρ : Matrix ι ι ℝ) (π : FourVector → ι → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 π
  equation : ∀ x a,
    partialDeriv 0 (fun y => goldstoneMomentum ρ (π y) (partialDeriv 0 π y) a) x
      + ∑ i : Fin 3, partialDeriv i.succ (fun y => -partialDeriv i.succ π y a) x
      = goldstoneForce ρ (partialDeriv 0 π x) a

omit [DecidableEq ι] in
/-- The equation of motion is `π̈ - ρπ̇ - Δπ = 0`. -/
theorem solvesGoldstoneEquation_iff {π : FourVector → ι → ℝ} (hπ : ContDiff ℝ 2 π) :
    SolvesGoldstoneEquation ρ π ↔ ∀ x a,
      partialDeriv 0 (partialDeriv 0 π) x a - (ρ *ᵥ partialDeriv 0 π x) a
        - ∑ i : Fin 3, partialDeriv i.succ (partialDeriv i.succ π) x a = 0 := by
  have hd : ∀ μ, Differentiable ℝ (partialDeriv μ π) := fun μ =>
    (contDiff_partialDeriv (n := 1) hπ).differentiable one_ne_zero
  have hπd : Differentiable ℝ π := hπ.differentiable two_ne_zero
  have happ : ∀ {F : FourVector → ι → ℝ} {x : FourVector}, DifferentiableAt ℝ F x →
      ∀ (μ : Fin 4) (a : ι), partialDeriv μ (fun y => F y a) x = partialDeriv μ F x a := by
    intro F x hF μ a
    have h := (hasFDerivAt_pi'.1 hF.hasFDerivAt a).fderiv
    unfold partialDeriv
    rw [h]
    rfl
  have key : ∀ x a,
      partialDeriv 0 (fun y => goldstoneMomentum ρ (π y) (partialDeriv 0 π y) a) x
        + ∑ i : Fin 3, partialDeriv i.succ (fun y => -partialDeriv i.succ π y a) x
        - goldstoneForce ρ (partialDeriv 0 π x) a
      = partialDeriv 0 (partialDeriv 0 π) x a - (ρ *ᵥ partialDeriv 0 π x) a
        - ∑ i : Fin 3, partialDeriv i.succ (partialDeriv i.succ π) x a := by
    intro x a
    let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap ρ.mulVecLin
    have hL : HasFDerivAt (fun y => ρ *ᵥ π y) (L.comp (fderiv ℝ π x)) x :=
      L.hasFDerivAt.comp x (hπd x).hasFDerivAt
    have hm : HasFDerivAt (fun y => goldstoneMomentum ρ (π y) (partialDeriv 0 π y))
        (fderiv ℝ (partialDeriv 0 π) x - (1 / 2 : ℝ) • L.comp (fderiv ℝ π x)) x :=
      (hd 0 x).hasFDerivAt.sub (hL.const_smul (1 / 2 : ℝ))
    have h0 : partialDeriv 0 (fun y => goldstoneMomentum ρ (π y) (partialDeriv 0 π y) a) x
        = partialDeriv 0 (partialDeriv 0 π) x a - (1 / 2) * (ρ *ᵥ partialDeriv 0 π x) a := by
      rw [happ hm.differentiableAt]
      unfold partialDeriv at hm ⊢
      rw [hm.fderiv]
      rfl
    have hi : ∀ i : Fin 3, partialDeriv i.succ (fun y => -partialDeriv i.succ π y a) x
        = -partialDeriv i.succ (partialDeriv i.succ π) x a := by
      intro i
      rw [← happ (hd _ x)]
      unfold partialDeriv
      rw [fderiv_fun_neg]
      rfl
    rw [h0, Finset.sum_congr rfl fun i _ => hi i, Finset.sum_neg_distrib, goldstoneForce,
      Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨fun h x a => ?_, fun h => ⟨hπ, fun x a => ?_⟩⟩
  · rw [← key, sub_eq_zero]
    exact h.equation x a
  · rw [← sub_eq_zero, key]
    exact h x a

/-! ### Plane waves -/

/-- The matrix `H = -iρ`. -/
noncomputable def chargeMatrix (ρ : Matrix ι ι ℝ) : Matrix ι ι ℂ := (-I) • ρ.map Complex.ofReal

/-- The matrix `ω² + ω H - k²` of the equation for the amplitude; `K` stands for `k²`. -/
noncomputable def modeMatrix (ρ : Matrix ι ι ℝ) (ω K : ℝ) : Matrix ι ι ℂ :=
  ((ω : ℂ) ^ 2 - K) • 1 + (ω : ℂ) • chargeMatrix ρ

/-- The phase `k·x - ωt`, as a linear function of the event. -/
noncomputable def modePhase (k : Fin 3 → ℝ) (ω : ℝ) : FourVector →L[ℝ] ℝ :=
  ∑ μ, (Fin.cons (-ω) k : Fin 4 → ℝ) μ • ContinuousLinearMap.proj μ

/-- **The plane wave** `π = Re (a e^{i(k·x - ωt)})`. -/
noncomputable def modeWave (k : Fin 3 → ℝ) (ω : ℝ) (a : ι → ℂ) (x : FourVector) : ι → ℝ :=
  fun j => (a j * Complex.exp (modePhase k ω x * I)).re

theorem modePhase_single (k : Fin 3 → ℝ) (ω : ℝ) (μ : Fin 4) :
    modePhase k ω (Pi.single μ 1) = (Fin.cons (-ω) k : Fin 4 → ℝ) μ := by
  simp [modePhase, _root_.sum_apply, Pi.single_apply]

omit [DecidableEq ι] in
theorem contDiff_modeWave (k : Fin 3 → ℝ) (ω : ℝ) (a : ι → ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (modeWave k ω a) := by
  refine contDiff_pi.2 fun j => ?_
  exact reCLM.contDiff.comp (contDiff_const.mul
    (((ofRealCLM.contDiff.comp (modePhase k ω).contDiff).mul contDiff_const).cexp))

omit [DecidableEq ι] in
/-- A derivative of a plane wave is the plane wave with the amplitude times `i k_μ`. -/
theorem partialDeriv_modeWave (k : Fin 3 → ℝ) (ω : ℝ) (a : ι → ℂ) (μ : Fin 4) :
    partialDeriv μ (modeWave k ω a)
      = modeWave k ω ((I * (Fin.cons (-ω) k : Fin 4 → ℝ) μ) • a) := by
  funext x
  have h : ∀ j, HasFDerivAt (fun y => modeWave k ω a y j)
      (reCLM.comp (a j • (Complex.exp (modePhase k ω x * I)
        • (I • ofRealCLM.comp (modePhase k ω))))) x := by
    intro j
    have hp : HasFDerivAt (fun y => (modePhase k ω y : ℂ) * I)
        (I • ofRealCLM.comp (modePhase k ω)) x :=
      (ofRealCLM.comp (modePhase k ω)).hasFDerivAt.mul_const I
    exact reCLM.hasFDerivAt.comp x (hp.cexp.const_mul (a j))
  have hF := hasFDerivAt_pi.2 h
  unfold partialDeriv
  rw [hF.fderiv]
  funext j
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ofRealCLM_apply, reCLM_apply, smul_eq_mul, modePhase_single, modeWave, Pi.smul_apply]
  congr 1
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- A complex number `z` with `Re (z e^{iθ}) = 0` for all real `θ` vanishes. -/
private theorem forall_re_mul_exp_eq_zero_iff {k : Fin 3 → ℝ} {ω : ℝ} (h : ω ≠ 0 ∨ k ≠ 0)
    (z : ι → ℂ) : (∀ x, modeWave k ω z x = 0) ↔ z = 0 := by
  classical
  constructor
  swap
  · rintro rfl x
    funext j
    simp [modeWave]
  intro hz
  obtain ⟨μ, hμ⟩ : ∃ μ, (Fin.cons (-ω) k : Fin 4 → ℝ) μ ≠ 0 := by
    rcases h with h | h
    · exact ⟨0, by simpa using h⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨i.succ, by simpa using hi⟩
  have hsurj : ∀ θ : ℝ, ∃ x, modePhase k ω x = θ := fun θ =>
    ⟨(θ / (Fin.cons (-ω) k : Fin 4 → ℝ) μ) • Pi.single μ 1, by
      rw [map_smul, modePhase_single, smul_eq_mul, div_mul_cancel₀ _ hμ]⟩
  funext j
  obtain ⟨x0, h0⟩ := hsurj 0
  obtain ⟨x1, h1⟩ := hsurj (Real.pi / 2)
  have e0 := congrFun (hz x0) j
  have e1 := congrFun (hz x1) j
  rw [modeWave, h0, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Pi.zero_apply] at e0
  rw [modeWave, h1, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two, ofReal_zero, ofReal_one, zero_add, one_mul, mul_I_re, Pi.zero_apply,
    neg_eq_zero] at e1
  exact Complex.ext e0 e1

/-- **The equation for the amplitude**: the plane wave solves the equation of motion exactly if
`(ω² + ω H - k²) a = 0`. -/
theorem solvesGoldstoneEquation_modeWave_iff (k : Fin 3 → ℝ) (ω : ℝ) (a : ι → ℂ) :
    SolvesGoldstoneEquation ρ (modeWave k ω a) ↔ modeMatrix ρ ω (∑ i, k i ^ 2) *ᵥ a = 0 := by
  have key : ∀ x j, partialDeriv 0 (partialDeriv 0 (modeWave k ω a)) x j
      - (ρ *ᵥ partialDeriv 0 (modeWave k ω a) x) j
      - ∑ i : Fin 3, partialDeriv i.succ (partialDeriv i.succ (modeWave k ω a)) x j
      = -modeWave k ω (modeMatrix ρ ω (∑ i, k i ^ 2) *ᵥ a) x j := by
    intro x j
    simp only [partialDeriv_modeWave, Fin.cons_zero, Fin.cons_succ]
    set e := Complex.exp (modePhase k ω x * I) with he
    have h1 : (ρ *ᵥ modeWave k ω ((I * (-ω : ℝ)) • a) x) j
        = (∑ l, (ρ j l : ℂ) * ((I * (-ω : ℝ)) * a l) * e).re := by
      rw [re_sum, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_assoc, re_ofReal_mul]
      rfl
    have h2 : (modeMatrix ρ ω (∑ i, k i ^ 2) *ᵥ a) j
        = ((ω : ℂ) ^ 2 - (∑ i, k i ^ 2 : ℝ)) * a j
          + (ω : ℂ) * (-I * ∑ l, (ρ j l : ℂ) * a l) := by
      rw [modeMatrix, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, chargeMatrix,
        smul_mulVec]
      rfl
    rw [h1]
    simp only [modeWave, ← he, h2, Pi.smul_apply, smul_eq_mul]
    rw [← re_sum, ← sub_re, ← sub_re, ← neg_re]
    congr 1
    have h3 : ∑ l, (ρ j l : ℂ) * ((I * (-ω : ℝ)) * a l) * e
        = (I * (-ω : ℝ)) * e * ∑ l, (ρ j l : ℂ) * a l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [h3]
    simp only [Fin.sum_univ_three]
    push_cast
    ring_nf
    simp only [I_sq]
    ring
  rw [solvesGoldstoneEquation_iff (contDiff_modeWave k ω a)]
  have hres : (∀ x j, partialDeriv 0 (partialDeriv 0 (modeWave k ω a)) x j
      - (ρ *ᵥ partialDeriv 0 (modeWave k ω a) x) j
      - ∑ i : Fin 3, partialDeriv i.succ (partialDeriv i.succ (modeWave k ω a)) x j = 0)
      ↔ ∀ x, modeWave k ω (modeMatrix ρ ω (∑ i, k i ^ 2) *ᵥ a) x = 0 :=
    forall_congr' fun x => by simp only [funext_iff, Pi.zero_apply, key, neg_eq_zero]
  rw [hres]
  by_cases h : ω ≠ 0 ∨ k ≠ 0
  · exact forall_re_mul_exp_eq_zero_iff h _
  -- for `ω = 0` and `k = 0` the matrix vanishes
  obtain ⟨rfl, rfl⟩ : ω = 0 ∧ k = 0 := by simpa only [not_or, not_not] using h
  have hM : modeMatrix ρ 0 (∑ i : Fin 3, (0 : Fin 3 → ℝ) i ^ 2) = 0 := by simp [modeMatrix]
  rw [hM, zero_mulVec]
  refine iff_of_true (fun x => ?_) rfl
  funext j
  simp [modeWave]

end PhysicsMath.QuantumFieldTheory.GoldstoneModes
