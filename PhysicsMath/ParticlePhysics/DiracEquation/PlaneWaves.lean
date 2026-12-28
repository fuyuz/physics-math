module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PhysicsMath.ParticlePhysics.DiracEquation.Equation
public import PhysicsMath.ParticlePhysics.DiracEquation.Gamma5
public import PhysicsMath.ParticlePhysics.DiracEquation.Representations
public import PhysicsMath.SpaceTime.Minkowski.Nondegenerate

/-!
# Plane waves

`ψ(x) = u e^{-i p·x}` solves the free Dirac equation exactly if `(p̸ - M) u = 0`. A solution
`u ≠ 0` exists exactly on the mass shell `p · p = M²`, and there the amplitudes form a space of
half the dimension of the representation: two dimensions for four-component spinors, the two
states of a spin ½. The energy `p⁰` can have either sign.

## Physical assumptions
The free Dirac equation `SolvesDirac` with `A = 0`.

## Conventions
`p` is the four-momentum with contravariant components, `p · x = minkowski p x`, so that `p 0` is
the energy (`ħ = 1`).

## Main definitions
- `planeWave p u`
- `amplitudes γ M p`: the solutions of `(p̸ - M) u = 0`
- `spinMatrix γ i = γ⁵ γ⁰ γⁱ`

## Main results
- `solvesDirac_planeWave_iff`
- `exists_amplitude_iff`: a nonzero amplitude exists exactly if `p · p = M²`
- `two_mul_finrank_amplitudes`, `finrank_amplitudes_eq_two`
- `exists_amplitude_of_momentum`: for every momentum there are both signs of the energy
- `helicity_eq_chirality`: for a massless wave the spin along the momentum is fixed by the
  chirality

## What is not covered
The meaning of the solutions of negative energy, which needs the quantized field: they describe
antiparticles, see `QuantumFieldTheory/DiracField/`.

## References
- J. D. Bjorken, S. D. Drell, *Relativistic Quantum Mechanics*, Ch. 3
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §3.3
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski

variable {m : Type*} [Fintype m] {γ : Fin 4 → Matrix m m ℂ} {M q : ℝ} {p : FourVector}

/-- The plane wave `u e^{-i p·x}` with four-momentum `p` and amplitude `u`. -/
noncomputable def planeWave (p : FourVector) (u : m → ℂ) : SpinorField m :=
  fun x => Complex.exp (-(I * (minkowski p x : ℝ))) • u

theorem hasFDerivAt_planeWave (p : FourVector) (u : m → ℂ) (x : FourVector) :
    HasFDerivAt (planeWave p u)
      ((Complex.exp (-(I * (minkowski p x : ℝ))) • (-I) • Complex.ofRealCLM.comp
        (minkowski p).toContinuousLinearMap).smulRight u) x := by
  have h1 : HasFDerivAt (fun y : FourVector => ((minkowski p y : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (minkowski p).toContinuousLinearMap) x :=
    (Complex.ofRealCLM.comp (minkowski p).toContinuousLinearMap).hasFDerivAt
  have h2 := (h1.const_mul (-I)).cexp
  have he : (fun y => Complex.exp (-(I * (minkowski p y : ℝ))))
      = fun y => Complex.exp (-I * (minkowski p y : ℂ)) := by
    funext y
    rw [neg_mul]
  rw [← he] at h2
  rw [neg_mul] at h2
  exact h2.smul_const u

theorem contDiff_planeWave (p : FourVector) (u : m → ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (planeWave p u) := by
  have h1 : ContDiff ℝ n fun y : FourVector => ((minkowski p y : ℝ) : ℂ) :=
    (Complex.ofRealCLM.comp (minkowski p).toContinuousLinearMap).contDiff
  exact ((contDiff_const.mul h1).neg.cexp).smul contDiff_const

/-- `∂_μ ψ = -i p_μ ψ` with `p_μ = η_μμ p^μ`. -/
theorem partialDeriv_planeWave (p : FourVector) (u : m → ℂ) (x : FourVector) (μ : Fin 4) :
    partialDeriv μ (planeWave p u) x
      = (-I * (metricSign μ * p μ : ℝ)) • planeWave p u x := by
  rw [partialDeriv, (hasFDerivAt_planeWave p u x).fderiv, ContinuousLinearMap.smulRight_apply,
    planeWave, smul_smul, smul_smul]
  congr 1
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', minkowski_single_right, Complex.ofRealCLM_apply,
    smul_eq_mul]
  ring

/-- **A plane wave solves the free Dirac equation exactly if `p̸ u = M u`.** -/
theorem solvesDirac_planeWave_iff (u : m → ℂ) :
    SolvesDirac γ M q 0 (planeWave p u) ↔ slash γ p *ᵥ u = (M : ℂ) • u := by
  have key : ∀ x, diracResidual γ M q 0 (planeWave p u) x
      = Complex.exp (-(I * (minkowski p x : ℝ))) • (slash γ p *ᵥ u - (M : ℂ) • u) := by
    intro x
    have h1 : ∑ μ, γ μ *ᵥ covD q 0 (planeWave p u) x μ
        = (-I) • (slash γ p *ᵥ planeWave p u x) := by
      rw [slash, sum_mulVec, Finset.smul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [covD_zero, partialDeriv_planeWave, mulVec_smul, smul_mulVec, smul_smul]
    rw [diracResidual, h1, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, planeWave,
      mulVec_smul, smul_sub, smul_comm (M : ℂ)]
  constructor
  · intro h
    have h1 := h.equation 0
    rw [key, smul_eq_zero] at h1
    exact sub_eq_zero.1 (h1.resolve_left (Complex.exp_ne_zero _))
  · intro h
    refine ⟨(contDiff_planeWave p u (n := 1)).differentiable one_ne_zero, fun x => ?_⟩
    rw [key, h, sub_self, smul_zero]

variable [DecidableEq m]

/-- The amplitudes of the plane waves with momentum `p`: the solutions of `(p̸ - M) u = 0`. -/
def amplitudes (γ : Fin 4 → Matrix m m ℂ) (M : ℝ) (p : FourVector) : Submodule ℂ (m → ℂ) :=
  LinearMap.ker (slash γ p - (M : ℂ) • 1).mulVecLin

theorem mem_amplitudes (u : m → ℂ) :
    u ∈ amplitudes γ M p ↔ slash γ p *ᵥ u = (M : ℂ) • u := by
  rw [amplitudes, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec,
    sub_eq_zero]

/-- A nonzero amplitude needs `p · p = M²`. -/
theorem minkowski_eq_sq_of_amplitude (h : IsClifford γ) {u : m → ℂ} (hu : u ≠ 0)
    (hs : slash γ p *ᵥ u = (M : ℂ) • u) : minkowski p p = M ^ 2 := by
  have h1 : (minkowski p p : ℂ) • u = ((M : ℂ) * M) • u := by
    have h2 := congrArg (fun v => slash γ p *ᵥ v) hs
    simp only [mulVec_mulVec, h.slash_mul_self, smul_mulVec, one_mulVec, mulVec_smul] at h2
    rw [h2, hs, smul_smul]
  have h3 := smul_left_injective ℂ hu h1
  rw [pow_two]
  exact_mod_cast h3

/-- On the mass shell the amplitudes are the range of `p̸ + M`. -/
private theorem amplitudes_eq_range (h : IsClifford γ) (hp : p ≠ 0)
    (hs : minkowski p p = M ^ 2) :
    amplitudes γ M p = LinearMap.range (slash γ p + (M : ℂ) • 1).mulVecLin := by
  apply le_antisymm
  · intro u hu
    rw [mem_amplitudes] at hu
    by_cases hM : M = 0
    · subst hM
      rw [ofReal_zero, zero_smul] at hu
      set p' : FourVector := ![p 0, -p 1, -p 2, -p 3] with hp'
      have hpos : minkowski p p' ≠ 0 := by
        intro h0
        have h1 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 0 := by
          rw [minkowski_apply] at h0
          simp only [hp', cons_val] at h0
          linear_combination h0
        have hz : ∀ μ, p μ = 0 := by
          intro μ
          refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))
          have s0 := sq_nonneg (p 0)
          have s1 := sq_nonneg (p 1)
          have s2 := sq_nonneg (p 2)
          have s3 := sq_nonneg (p 3)
          fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
        exact hp (funext hz)
      have hpos' : ((2 * minkowski p p' : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.2 (mul_ne_zero two_ne_zero hpos)
      refine ⟨((2 * minkowski p p' : ℝ) : ℂ)⁻¹ • (slash γ p' *ᵥ u), ?_⟩
      have h2 := congrArg (fun X => X *ᵥ u) (h.slash_mul_slash_add p p')
      simp only [add_mulVec, ← mulVec_mulVec, hu, mulVec_zero, add_zero, smul_mulVec,
        one_mulVec] at h2
      rw [mulVecLin_apply, ofReal_zero, zero_smul, add_zero, mulVec_smul, h2,
        inv_smul_smul₀ hpos']
    · have h2M : (2 * M : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hM)
      refine ⟨(2 * M : ℂ)⁻¹ • u, ?_⟩
      rw [mulVecLin_apply, mulVec_smul, add_mulVec, smul_mulVec, one_mulVec, hu, ← add_smul,
        ← two_mul, inv_smul_smul₀ h2M]
  · rintro _ ⟨v, rfl⟩
    have h1 : (slash γ p - (M : ℂ) • 1) * (slash γ p + (M : ℂ) • 1) = 0 := by
      rw [sub_mul, mul_add, mul_add, h.slash_mul_self, hs]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
        pow_two, ofReal_mul]
      module
    rw [amplitudes, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h1,
      zero_mulVec]

/-- **The spin states**: on the mass shell the amplitudes fill half of the representation. This
holds for massive and massless particles and for both signs of the energy. -/
theorem two_mul_finrank_amplitudes (h : IsClifford γ) (hp : p ≠ 0)
    (hs : minkowski p p = M ^ 2) :
    2 * Module.finrank ℂ (amplitudes γ M p) = Fintype.card m := by
  set K := amplitudes γ M p with hK
  set K' := LinearMap.ker (slash γ p + (M : ℂ) • 1).mulVecLin with hK'
  have hanti : slash γ p * gamma5 γ = -(gamma5 γ * slash γ p) := by
    rw [slash, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ => by
      rw [Matrix.smul_mul, Matrix.mul_smul, h.gamma_mul_gamma5, smul_neg]
  -- `γ⁵` exchanges the solutions for `M` and `-M`
  have hinj : Function.Injective (gamma5 γ).mulVecLin := by
    intro a b hab
    have h1 := congrArg (fun v => gamma5 γ *ᵥ v) hab
    simpa only [mulVecLin_apply, mulVec_mulVec, h.gamma5_mul_self, one_mulVec] using h1
  have hmap : K.map (gamma5 γ).mulVecLin = K' := by
    have hflip : ∀ v, slash γ p *ᵥ (gamma5 γ *ᵥ v) = -(gamma5 γ *ᵥ (slash γ p *ᵥ v)) := by
      intro v
      rw [mulVec_mulVec, hanti, neg_mulVec, mulVec_mulVec]
    have hmem : ∀ v, v ∈ K' ↔ slash γ p *ᵥ v = -((M : ℂ) • v) := by
      intro v
      rw [hK', LinearMap.mem_ker, mulVecLin_apply, add_mulVec, smul_mulVec, one_mulVec,
        add_eq_zero_iff_eq_neg]
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      rw [SetLike.mem_coe, hK, mem_amplitudes] at hv
      rw [hmem, mulVecLin_apply, hflip, hv, mulVec_smul]
    · intro v hv
      rw [hmem] at hv
      refine ⟨gamma5 γ *ᵥ v, ?_, ?_⟩
      · rw [SetLike.mem_coe, hK, mem_amplitudes, hflip, hv, mulVec_neg, neg_neg, mulVec_smul]
      · rw [mulVecLin_apply, mulVec_mulVec, h.gamma5_mul_self, one_mulVec]
  have h1 : Module.finrank ℂ K = Module.finrank ℂ K' := by
    rw [← hmap]
    exact (Submodule.equivMapOfInjective _ hinj K).finrank_eq
  have h2 := LinearMap.finrank_range_add_finrank_ker (slash γ p + (M : ℂ) • 1).mulVecLin
  rw [← amplitudes_eq_range h hp hs, ← hK, ← hK', ← h1, Module.finrank_fintype_fun_eq_card]
    at h2
  rw [two_mul, h2]

/-- For four-component spinors there are two independent amplitudes: **spin ½**. -/
theorem finrank_amplitudes_eq_two (h : IsClifford γ) (hcard : Fintype.card m = 4) (hp : p ≠ 0)
    (hs : minkowski p p = M ^ 2) : Module.finrank ℂ (amplitudes γ M p) = 2 := by
  have h1 := two_mul_finrank_amplitudes h hp hs
  omega

/-- **The mass shell**: a plane wave with a nonzero amplitude exists exactly if `p · p = M²`. -/
theorem exists_amplitude_iff [Nonempty m] (h : IsClifford γ) :
    (∃ u ≠ 0, slash γ p *ᵥ u = (M : ℂ) • u) ↔ minkowski p p = M ^ 2 := by
  refine ⟨fun ⟨u, hu, hs⟩ => minkowski_eq_sq_of_amplitude h hu hs, fun hs => ?_⟩
  by_cases hp : p = 0
  · have hM : M = 0 := by
      rw [hp, map_zero] at hs
      exact (pow_eq_zero_iff two_ne_zero).1 hs.symm
    obtain ⟨u, hu⟩ := exists_ne (0 : m → ℂ)
    refine ⟨u, hu, ?_⟩
    have h0 : slash γ 0 = 0 := by
      simp [slash]
    rw [hp, hM, h0, zero_mulVec, ofReal_zero, zero_smul]
  · have h1 := two_mul_finrank_amplitudes h hp hs
    have h2 : 0 < Fintype.card m := Fintype.card_pos
    have h3 : amplitudes γ M p ≠ ⊥ := by
      intro h0
      rw [h0, finrank_bot] at h1
      omega
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 h3
    exact ⟨u, hu0, (mem_amplitudes u).1 hu⟩

/-- **Both signs of the energy**: for every momentum `k` and `E = ±√(|k|² + M²)` there is a plane
wave. -/
theorem exists_amplitude_of_momentum [Nonempty m] (h : IsClifford γ) (k : Fin 3 → ℝ) {E : ℝ}
    (hE : E ^ 2 = ∑ i, k i ^ 2 + M ^ 2) :
    ∃ u ≠ 0, slash γ (Fin.cons E k) *ᵥ u = (M : ℂ) • u := by
  refine (exists_amplitude_iff h).2 ?_
  rw [Fin.sum_univ_three] at hE
  rw [minkowski_apply]
  have h1 : (Fin.cons E k : FourVector) 1 = k 0 := by
    rw [← Fin.succ_zero_eq_one, Fin.cons_succ]
  have h2 : (Fin.cons E k : FourVector) 2 = k 1 := by
    rw [← Fin.succ_one_eq_two, Fin.cons_succ]
  have h3 : (Fin.cons E k : FourVector) 3 = k 2 := by
    rw [show (3 : Fin 4) = (2 : Fin 3).succ by decide, Fin.cons_succ]
  rw [Fin.cons_zero, h1, h2, h3]
  linear_combination hE

/-- `Σⁱ = γ⁵ γ⁰ γⁱ`, twice the spin matrix. -/
def spinMatrix (γ : Fin 4 → Matrix m m ℂ) (i : Fin 3) : Matrix m m ℂ :=
  gamma5 γ * γ 0 * γ i.succ

/-- **Helicity of massless waves**: `(p·Σ) u = p⁰ γ⁵ u`. So the spin along the momentum of a wave
of positive energy is `+½` for a right-handed and `-½` for a left-handed one. -/
theorem helicity_eq_chirality (h : IsClifford γ) {u : m → ℂ} (hs : slash γ p *ᵥ u = 0) :
    ∑ i : Fin 3, (p i.succ : ℂ) • (spinMatrix γ i *ᵥ u) = (p 0 : ℂ) • (gamma5 γ *ᵥ u) := by
  have hm : ∀ i : Fin 3, metricSign i.succ = -1 := fun i => by
    fin_cases i <;> simp [metricSign]
  have m0 : metricSign 0 = 1 := by simp [metricSign]
  have h1 : (p 0 : ℂ) • (γ 0 *ᵥ u) = ∑ i : Fin 3, (p i.succ : ℂ) • (γ i.succ *ᵥ u) := by
    rw [slash, sum_mulVec, Fin.sum_univ_succ] at hs
    simp only [smul_mulVec, m0, hm, one_mul, neg_mul, ofReal_neg, neg_smul, neg_mulVec,
      Finset.sum_neg_distrib] at hs
    rwa [← sub_eq_add_neg, sub_eq_zero] at hs
  have h2 := congrArg (fun v => gamma5 γ *ᵥ (γ 0 *ᵥ v)) h1
  simp only [mulVec_smul, mulVec_sum] at h2
  simp only [mulVec_mulVec] at h2
  rw [h.gamma_zero_mul_self, Matrix.mul_one] at h2
  simp only [spinMatrix, h2, Matrix.mul_assoc]

end PhysicsMath.ParticlePhysics.DiracEquation
