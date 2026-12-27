module

public import PhysicsMath.GaugeTheory.YangMills.Examples.Constant

/-!
# A nonabelian plane wave

`A_μ = k_μ (x X + y Y)` with the null wave vector `k^μ = (1, 0, 0, 1)` and constant matrices `X`,
`Y` in `𝔤`. It is a vacuum solution with the constant field strength `F_01 = -X`, `F_02 = -Y`,
`F_31 = X`, `F_32 = Y`. If `X` and `Y` do not commute, field strengths at the same event do not
commute, so it is not a gauge transform of any abelian potential.

This is the simplest of the non-abelian plane waves found by Coleman, with constant profiles. It
is not localized: its energy is infinite.

## Physical assumptions
None beyond the field equations, `SolvesYangMills`, which are equivalent to stationary action.

## Main results
- `solvesYangMills_planeWave`: it is a vacuum solution
- `not_gauge_abelian_planeWave`: it is not a gauge transform of an abelian potential if
  `[X, Y] ≠ 0`
- `exists_nonabelian_solution`: such solutions exist for `su(2)`

## References
- S. Coleman, *Non-abelian plane waves*, Phys. Lett. 70B (1977) 59
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff Matrix.Norms.Operator

namespace PhysicsMath.GaugeTheory.YangMills

variable {n : ℕ} {G : Subgroup (unitaryGroup (Fin n) ℂ)} {𝔤 : GaugeAlgebra n} {c : ℝ}
  {X Y : CMatrix n}

/-- The covariant components `k_μ = (1, 0, 0, -1)` of the null wave vector. -/
def waveVector : Fin 4 → ℝ := ![1, 0, 0, -1]

/-- The profile `x X + y Y`. -/
noncomputable def profile (X Y : CMatrix n) (x : FourVector) : CMatrix n := x 1 • X + x 2 • Y

/-- The plane wave `A_μ = k_μ (x X + y Y)`. -/
noncomputable def planeWave (X Y : CMatrix n) : Potential n :=
  fun x μ => waveVector μ • profile X Y x

/-- The gradient of the profile. -/
def profileGradient (X Y : CMatrix n) : Fin 4 → CMatrix n := ![0, X, Y, 0]

theorem contDiff_profile {m : ℕ∞ω} : ContDiff ℝ m (profile X Y) := by
  have h : ∀ i : Fin 4, ContDiff ℝ m fun x : FourVector => x i :=
    fun i => contDiff_pi.1 contDiff_id i
  have h' : ContDiff ℝ m fun x : FourVector => x 1 • X + x 2 • Y :=
    ((h 1).smul contDiff_const).add ((h 2).smul contDiff_const)
  exact h'

theorem contDiff_planeWave {m : ℕ∞ω} : ContDiff ℝ m (planeWave X Y) :=
  contDiff_pi.2 fun μ => contDiff_profile.const_smul (waveVector μ)

theorem partialDeriv_profile (x : FourVector) (μ : Fin 4) :
    partialDeriv μ (profile X Y) x = profileGradient X Y μ := by
  have h : HasFDerivAt (profile X Y)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).smulRight X
        + (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).smulRight Y) x :=
    ((hasFDerivAt_apply (1 : Fin 4) x).smul_const X).add
      ((hasFDerivAt_apply (2 : Fin 4) x).smul_const Y)
  refine (congrArg (fun T : FourVector →L[ℝ] CMatrix n => T (Pi.single μ 1)) h.fderiv).trans ?_
  fin_cases μ <;> simp [profileGradient]

/-- The field strength `F_μν = k_ν ∂_μ φ - k_μ ∂_ν φ` of the plane wave is constant. -/
theorem fieldStrength_planeWave (x : FourVector) (μ ν : Fin 4) :
    fieldStrength (planeWave X Y) x μ ν
      = waveVector ν • profileGradient X Y μ - waveVector μ • profileGradient X Y ν := by
  have h : ∀ α β : Fin 4, partialDeriv α (fun y => planeWave X Y y β) x
      = waveVector β • profileGradient X Y α := by
    intro α β
    rw [← partialDeriv_profile x α]
    exact partialDeriv_linearMap (waveVector β • LinearMap.id)
      (contDiff_profile.differentiable one_ne_zero x)
  have hc : ⁅planeWave X Y x μ, planeWave X Y x ν⁆ = 0 :=
    (((Commute.refl (profile X Y x)).smul_left (waveVector μ)).smul_right (waveVector ν)).lie_eq
  rw [fieldStrength, hc, add_zero, h, h]

/-- **The plane wave is a vacuum solution.** -/
theorem solvesYangMills_planeWave (hX : X ∈ 𝔤.carrier) (hY : Y ∈ 𝔤.carrier) :
    SolvesYangMills 𝔤 c 0 (planeWave X Y) := by
  refine ⟨contDiff_planeWave, fun x μ => 𝔤.carrier.smul_mem _
    (add_mem (𝔤.carrier.smul_mem _ hX) (𝔤.carrier.smul_mem _ hY)), fun x ν => ?_⟩
  have h : covDiv (planeWave X Y) x ν = 0 := by
    have hF : ∀ μ, (fun y => fieldStrengthUp (planeWave X Y) y μ ν)
        = fun _ => (metricSign μ * metricSign ν) • (waveVector ν • profileGradient X Y μ
          - waveVector μ • profileGradient X Y ν) := fun μ =>
      funext fun y => by rw [fieldStrengthUp, fieldStrength_planeWave]
    simp only [covDiv, covAdj, hF, partialDeriv_const, zero_add]
    simp only [fieldStrengthUp, fieldStrength_planeWave]
    -- `k^μ ∂_μ φ = 0` and `k^μ k_μ = 0`
    have s0 : metricSign 0 = 1 := rfl
    have s3 : metricSign 3 = -1 := rfl
    have k0 : waveVector 0 = 1 := rfl
    have k1 : waveVector 1 = 0 := rfl
    have k2 : waveVector 2 = 0 := rfl
    have k3 : waveVector 3 = -1 := rfl
    have g0 : profileGradient X Y 0 = 0 := rfl
    have g3 : profileGradient X Y 3 = 0 := rfl
    simp only [planeWave, Fin.sum_univ_four, s0, s3, k0, k1, k2, k3, g0, g3, Ring.lie_def,
      zero_smul, one_smul, neg_smul, smul_zero, zero_sub, zero_mul, mul_zero, sub_self, add_zero,
      one_mul, neg_mul, mul_neg, neg_neg, smul_neg, sub_neg_eq_add, zero_add]
    abel
  rw [h, smul_zero]
  rfl

/-- A potential is abelian if all its values commute with each other. -/
def IsAbelian (B : Potential n) : Prop := ∀ x y μ ν, Commute (B x μ) (B y ν)

/-- The field strengths of an abelian potential commute with each other. -/
theorem IsAbelian.commute_fieldStrength {B : Potential n} (hB : Differentiable ℝ B)
    (h : IsAbelian B) (x : FourVector) (μ ν ρ σ : Fin 4) :
    Commute (fieldStrength B x μ ν) (fieldStrength B x ρ σ) := by
  have hd : ∀ κ, Differentiable ℝ fun y => B y κ := differentiable_component hB
  -- derivatives of values commute with values, and then with derivatives
  have key : ∀ (f : FourVector → CMatrix n), Differentiable ℝ f → ∀ M : CMatrix n,
      (∀ y, Commute (f y) M) → ∀ z κ, Commute (partialDeriv κ f z) M := by
    intro f hf M hM z κ
    have h1 : partialDeriv κ (fun y => f y * M) z = partialDeriv κ f z * M :=
      partialDeriv_linearMap ((LinearMap.mul ℝ (CMatrix n)).flip M) (hf z)
    have h2 : partialDeriv κ (fun y => M * f y) z = M * partialDeriv κ f z :=
      partialDeriv_linearMap (LinearMap.mul ℝ (CMatrix n) M) (hf z)
    have e : (fun y => f y * M) = fun y => M * f y := funext hM
    change _ * _ = _ * _
    rw [← h1, ← h2, e]
  have dv : ∀ α β z (y : FourVector) γ, Commute (partialDeriv α (fun w => B w β) z) (B y γ) :=
    fun α β z y γ => key _ (hd β) _ (fun w => h w y β γ) z α
  have dd : ∀ α β γ δ, Commute (partialDeriv α (fun w => B w β) x)
      (partialDeriv γ (fun w => B w δ) x) := fun α β γ δ =>
    (key _ (hd δ) _ (fun y => (dv α β x y δ).symm) x γ).symm
  have hF : ∀ α β, fieldStrength B x α β
      = partialDeriv α (fun w => B w β) x - partialDeriv β (fun w => B w α) x := fun α β => by
    rw [fieldStrength, (h x x α β).lie_eq, add_zero]
  rw [hF, hF]
  exact ((dd _ _ _ _).sub_right (dd _ _ _ _)).sub_left ((dd _ _ _ _).sub_right (dd _ _ _ _))

/-- **The plane wave with `[X, Y] ≠ 0` is not a gauge transform of an abelian potential.** -/
theorem not_gauge_abelian_planeWave (hXY : ¬Commute X Y) {U : FourVector → G}
    (hU : ContDiff ℝ 2 (mat U)) {B : Potential n} (hB : ContDiff ℝ 1 B) (h : IsAbelian B) :
    planeWave X Y ≠ gaugeTransform U B := by
  intro e
  have hF : ∀ μ ν, fieldStrength (planeWave X Y) 0 μ ν
      = mat U 0 * fieldStrength B 0 μ ν * star (mat U 0) := fun μ ν => by
    rw [e, fieldStrength_gaugeTransform hU hB]
  have hconj : ∀ M N : CMatrix n, Commute M N →
      Commute (mat U 0 * M * star (mat U 0)) (mat U 0 * N * star (mat U 0)) := by
    intro M N hMN
    have hmul : ∀ M N : CMatrix n, mat U 0 * M * star (mat U 0) * (mat U 0 * N * star (mat U 0))
        = mat U 0 * (M * N) * star (mat U 0) := fun M N => by
      simp only [Matrix.mul_assoc, star_mul_mat_assoc]
    change _ * _ = _ * _
    rw [hmul, hmul, hMN.eq]
  have hc := hconj _ _ (h.commute_fieldStrength (hB.differentiable one_ne_zero) 0 0 1 0 2)
  rw [← hF, ← hF, fieldStrength_planeWave, fieldStrength_planeWave] at hc
  have e1 : waveVector 1 • profileGradient X Y 0 - waveVector 0 • profileGradient X Y 1 = -X := by
    simp [waveVector, profileGradient]
  have e2 : waveVector 2 • profileGradient X Y 0 - waveVector 0 • profileGradient X Y 2 = -Y := by
    simp [waveVector, profileGradient]
  rw [e1, e2] at hc
  exact hXY (by simpa using hc)

/-- **There is a nonabelian vacuum solution**: an `su(2)` solution that is not a gauge transform,
by any unitary `U`, of an abelian potential. -/
theorem exists_nonabelian_solution :
    ∃ A : Potential 2, SolvesYangMills (specialUnitaryAlgebra 2) c 0 A
      ∧ ∀ (U : FourVector → (⊤ : Subgroup (unitaryGroup (Fin 2) ℂ))) (B : Potential 2),
        ContDiff ℝ 2 (mat U) → ContDiff ℝ 1 B → IsAbelian B → A ≠ gaugeTransform U B := by
  refine ⟨planeWave (pauliBasis 0) (pauliBasis 1),
    solvesYangMills_planeWave (pauliBasis_mem 0) (pauliBasis_mem 1),
    fun U B hU hB h => not_gauge_abelian_planeWave (fun hc => ?_) hU hB h⟩
  have h1 := congrArg Complex.im (congrFun (congrFun hc.eq 0) 0)
  norm_num [pauliBasis, Matrix.mul_apply, Fin.sum_univ_two] at h1

end PhysicsMath.GaugeTheory.YangMills
