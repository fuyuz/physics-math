module

public import PhysicsMath.CondensedMatter.LatticeVibrations.Basic
public import PhysicsMath.Mathematics.LatticeSums
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The harmonic crystal and its normal modes

Equal masses `m` and equal springs `K` on the periodic cubic lattice. The plane waves are the
normal modes: for a wave vector `2πθ`, `θ = k/N`,

`ω(θ)² = (4K/m) ∑ᵢ sin² (π θᵢ)`.

The real basis used here is `x ↦ cos (2π k·x/N) + sin (2π k·x/N)`, one for each `k ∈ (ZMod N)^d`;
these combinations of the plane waves `±k` are orthogonal to one another.

## Physical assumptions
- The principle of stationary action (through `OscillatingSystem`).

The model is that of `Basic.lean`; in particular there is one displacement component per site.

## Main results
- `crystalModes`: the normal modes, with `μ_k = (K/m) ∑ᵢ 4 sin² (π kᵢ/N)`
- `eigenvalue_crystalModes_eq`: `μ_k = ω(k/N)²`
- `dispersion_one`: for `d = 1`, `ω = 2 √(K/m) |sin (π θ)|`
- `isSolution_travellingWave`: `cos (2π k·x/N - ωt)` solves the equations of motion

## References
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 22
-/

@[expose] public section

open Real Complex PhysicsMath.Mathematics PhysicsMath.ClassicalMechanics.Oscillations
open scoped ContDiff

namespace PhysicsMath.CondensedMatter.LatticeVibrations

variable {d N : ℕ}

/-- The harmonic crystal: equal masses `m` and equal springs `K`. -/
noncomputable def crystal [NeZero N] (d : ℕ) {m : ℝ} (hm : 0 < m) (K : ℝ) :
    OscillatingSystem (Site d N → ℝ) :=
  latticeSystem (fun _ => m) (fun _ => hm) fun _ _ => K

/-- The dispersion relation `ω(θ) = 2c √(∑ᵢ sin² (π θᵢ))` of the crystal with sound speed
`c = √(K/m)`; the wave vector is `2πθ`. -/
noncomputable def dispersion (c : ℝ) (θ : Fin d → ℝ) : ℝ :=
  2 * c * √(∑ i, Real.sin (π * θ i) ^ 2)

theorem continuous_dispersion (c : ℝ) : Continuous (dispersion c : (Fin d → ℝ) → ℝ) := by
  unfold dispersion
  fun_prop

theorem dispersion_nonneg {c : ℝ} (hc : 0 ≤ c) (θ : Fin d → ℝ) : 0 ≤ dispersion c θ :=
  mul_nonneg (by positivity) (Real.sqrt_nonneg _)

theorem dispersion_sq (c : ℝ) (θ : Fin d → ℝ) :
    dispersion c θ ^ 2 = 4 * c ^ 2 * ∑ i, Real.sin (π * θ i) ^ 2 := by
  rw [dispersion, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  ring

/-- In one dimension, `ω = 2c |sin (π θ)|`, that is `2 √(K/m) |sin (κa/2)|` for the wave number
`κ = 2πθ/a` and lattice spacing `a = 1`. -/
theorem dispersion_one (c : ℝ) (θ : Fin 1 → ℝ) :
    dispersion c θ = 2 * c * |Real.sin (π * θ 0)| := by
  rw [dispersion, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]

/-- The eigenvalue `∑ᵢ 4 sin² (π kᵢ/N)` of minus the lattice Laplacian. -/
noncomputable def laplaceEigenvalue (k : Site d N) : ℝ :=
  ∑ i, 4 * Real.sin (π * latticePoint k i) ^ 2

theorem laplaceEigenvalue_nonneg (k : Site d N) : 0 ≤ laplaceEigenvalue k :=
  Finset.sum_nonneg fun _ _ => by positivity

variable [NeZero N]

/-- The plane wave `exp (2πi k·x/N)`. -/
noncomputable def planeWave (k x : Site d N) : ℂ := ZMod.stdAddChar (∑ i, k i * x i)

theorem planeWave_add (k x y : Site d N) :
    planeWave k (x + y) = planeWave k x * planeWave k y := by
  rw [planeWave, planeWave, planeWave, ← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, mul_add])

theorem planeWave_step (k : Site d N) (i : Fin d) :
    planeWave k (step i) = ZMod.stdAddChar (k i) := by
  rw [planeWave, Finset.sum_eq_single i, step, Mathematics.torusStep, Pi.single_eq_same, mul_one]
  · intro j _ hj
    rw [step, Mathematics.torusStep, Pi.single_eq_of_ne hj, mul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem planeWave_neg_step (k : Site d N) (i : Fin d) :
    planeWave k (-step i) = ZMod.stdAddChar (-k i) := by
  rw [planeWave, Finset.sum_eq_single i, step, Mathematics.torusStep, Pi.neg_apply,
    Pi.single_eq_same, mul_neg, mul_one]
  · intro j _ hj
    rw [step, Mathematics.torusStep, Pi.neg_apply, Pi.single_eq_of_ne hj, neg_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The plane waves are eigenfunctions of the lattice Laplacian. -/
theorem planeWave_laplacian (k x : Site d N) :
    ∑ i, (2 * planeWave k x - planeWave k (x + step i) - planeWave k (x - step i))
      = laplaceEigenvalue k * planeWave k x := by
  rw [laplaceEigenvalue, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ZMod.stdAddChar (k i) + ZMod.stdAddChar (-k i)
      = ((2 * Real.cos (2 * (π * latticePoint k i)) : ℝ) : ℂ) := by
    rw [AddChar.map_neg_eq_conj, Complex.add_conj, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    have : (2 * π * I * (k i).val / N : ℂ)
        = ((2 * (π * latticePoint k i) : ℝ) : ℂ) * I := by
      rw [latticePoint]
      push_cast
      ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  rw [sub_eq_add_neg x, planeWave_add, planeWave_add, planeWave_step, planeWave_neg_step]
  have h4 : 4 * Real.sin (π * latticePoint k i) ^ 2
      = 2 - 2 * Real.cos (2 * (π * latticePoint k i)) := by
    rw [Real.cos_two_mul']
    linear_combination (2 : ℝ) * Real.sin_sq_add_cos_sq (π * latticePoint k i)
  rw [h4]
  push_cast
  push_cast at h
  linear_combination (-planeWave k x) * h

/-- The sum of a plane wave over the lattice. -/
theorem sum_planeWave (k : Site d N) :
    ∑ x, planeWave k x = if k = 0 then ((N : ℂ) ^ d) else 0 := by
  split_ifs with hk
  · subst hk
    simp [planeWave, ZMod.card]
  · let ψ : AddChar (Site d N) ℂ :=
      { toFun := planeWave k
        map_zero_eq_one' := by simp [planeWave]
        map_add_eq_mul' := planeWave_add k }
    have hψ : ψ ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
      refine AddChar.ne_zero_iff.2 ?_
      obtain ⟨y, hy⟩ := AddChar.ne_one_iff.1 (ZMod.isPrimitive_stdAddChar N hi)
      refine ⟨Pi.single i y, fun h => hy ?_⟩
      have h' : planeWave k (Pi.single i y) = 1 := h
      rw [planeWave, Finset.sum_eq_single i, Pi.single_eq_same] at h'
      · rwa [AddChar.mulShift_apply]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, mul_zero]
      · exact fun h => absurd (Finset.mem_univ i) h
    exact AddChar.sum_eq_zero_iff_ne_zero.2 hψ

/-- The real wave `cos (2π k·x/N) + sin (2π k·x/N)`. -/
noncomputable def casWave (k x : Site d N) : ℝ := (planeWave k x).re + (planeWave k x).im

private theorem planeWave_add_left (k l x : Site d N) :
    planeWave (k + l) x = planeWave k x * planeWave l x := by
  rw [planeWave, planeWave, planeWave, ← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, add_mul])

private theorem planeWave_neg_left (k x : Site d N) :
    planeWave (-k) x = (starRingEnd ℂ) (planeWave k x) := by
  rw [planeWave, planeWave, ← AddChar.map_neg_eq_conj, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [Pi.neg_apply, neg_mul])

/-- The real waves are orthogonal. -/
theorem sum_casWave_mul_casWave (k l : Site d N) :
    ∑ x, casWave k x * casWave l x = if k = l then (N : ℝ) ^ d else 0 := by
  have h : ∀ x, casWave k x * casWave l x
      = (planeWave (k + -l) x).re + (planeWave (k + l) x).im := fun x => by
    rw [planeWave_add_left, planeWave_add_left, planeWave_neg_left, casWave, casWave,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  simp only [h]
  rw [Finset.sum_add_distrib, ← Complex.re_sum, ← Complex.im_sum, sum_planeWave, sum_planeWave]
  have him : (if k + l = 0 then ((N : ℂ) ^ d) else 0).im = 0 := by
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_im]
    · rfl
  rw [him, add_zero]
  simp only [add_neg_eq_zero]
  split_ifs
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
  · rfl

/-- Summation by parts on the periodic lattice. -/
theorem sum_step_mul_step (u w : Site d N → ℝ) (i : Fin d) :
    ∑ x, (u (x + step i) - u x) * (w (x + step i) - w x)
      = ∑ x, (2 * u x - u (x + step i) - u (x - step i)) * w x := by
  have h1 : ∑ x, (u (x + step i) - u x) * w (x + step i)
      = ∑ x, (u x - u (x - step i)) * w x := by
    rw [← Equiv.sum_comp (Equiv.addRight (step i)) fun x => (u x - u (x - step i)) * w x]
    simp [add_sub_cancel_right]
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, h1, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem casWave_laplacian (k x : Site d N) :
    ∑ i, (2 * casWave k x - casWave k (x + step i) - casWave k (x - step i))
      = laplaceEigenvalue k * casWave k x := by
  have h := planeWave_laplacian k x
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  rw [Complex.re_sum, Complex.re_ofReal_mul] at hr
  rw [Complex.im_sum, Complex.im_ofReal_mul] at hi
  conv_rhs => rw [casWave, mul_add, ← hr, ← hi]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [casWave, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

variable {m : ℝ} (hm : 0 < m) (K : ℝ)

/-- The stiffness matrix of the crystal on a real wave. -/
theorem crystal_stiffness_casWave (k : Site d N) (w : Site d N → ℝ) :
    (crystal d hm K).stiffness (casWave k) w
      = K * laplaceEigenvalue k * ∑ x, casWave k x * w x := by
  have h : ∑ x, ∑ i, (casWave k (x + step i) - casWave k x) * (w (x + step i) - w x)
      = laplaceEigenvalue k * ∑ x, casWave k x * w x := by
    rw [Finset.sum_comm]
    simp only [sum_step_mul_step]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, casWave_laplacian, mul_assoc]
  rw [mul_assoc, ← h, Finset.mul_sum, crystal, latticeSystem_stiffness_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

variable (d N) in
/-- The normalized real waves as vectors of the configuration space. -/
noncomputable def modeVector (m : ℝ) (k : Site d N) : Site d N → ℝ :=
  (√(m * (N : ℝ) ^ d))⁻¹ • casWave k

include hm in
private theorem mass_modeVector (K : ℝ) (k l : Site d N) :
    (crystal d hm K).mass (modeVector d N m k) (modeVector d N m l)
      = if k = l then 1 else 0 := by
  have hN : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (by exact_mod_cast Nat.pos_of_neZero N) d
  have hpos : 0 < m * (N : ℝ) ^ d := mul_pos hm hN
  have h : ∑ x, m * modeVector d N m k x * modeVector d N m l x
      = m * ((√(m * (N : ℝ) ^ d))⁻¹ * (√(m * (N : ℝ) ^ d))⁻¹)
        * ∑ x, casWave k x * casWave l x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by
      simp only [modeVector, Pi.smul_apply, smul_eq_mul]; ring
  rw [crystal, latticeSystem_mass_apply, h, sum_casWave_mul_casWave, ← mul_inv,
    Real.mul_self_sqrt hpos.le]
  split_ifs
  · field_simp
  · rw [mul_zero]

variable (d N) in
/-- The normal modes of the crystal as a basis. -/
noncomputable def modeBasis (hm : 0 < m) : Module.Basis (Site d N) ℝ (Site d N → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank (b := modeVector d N m)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg l
      have h := congrArg (fun v => (crystal d hm 0).mass v (modeVector d N m l)) hg
      simpa only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, mass_modeVector,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        map_zero, _root_.zero_apply] using h)
    (Module.finrank_fintype_fun_eq_card ℝ).symm

theorem coe_modeBasis : ⇑(modeBasis d N hm) = modeVector d N m :=
  coe_basisOfLinearIndependentOfCardEqFinrank _ _

variable (d N) in
/-- **The normal modes of the harmonic crystal** are the waves of wave vector `2πk/N`, with
squared frequency `(K/m) ∑ᵢ 4 sin² (π kᵢ/N)`. -/
noncomputable def crystalModes : NormalModes (crystal (N := N) d hm K) (Site d N) where
  basis := modeBasis d N hm
  eigenvalue k := K / m * laplaceEigenvalue k
  mass_eq i j := by
    rw [coe_modeBasis]
    exact mass_modeVector hm K i j
  stiffness_eq k l := by
    rw [coe_modeBasis]
    have h : (crystal d hm K).stiffness (modeVector d N m k)
        = (K / m * laplaceEigenvalue k) • (crystal d hm K).mass (modeVector d N m k) := by
      refine ContinuousLinearMap.ext fun w => ?_
      rw [_root_.smul_apply, modeVector, map_smul, map_smul, _root_.smul_apply,
        _root_.smul_apply, crystal_stiffness_casWave]
      have : (crystal d hm K).mass (casWave k) w = m * ∑ x, casWave k x * w x := by
        rw [crystal, latticeSystem_mass_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
      rw [this]
      have := hm.ne'
      simp only [smul_eq_mul]
      field_simp
    rw [h, _root_.smul_apply, mass_modeVector, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The squared frequency of the mode `k` is `ω(k/N)²`, with `c = √(K/m)`. -/
theorem eigenvalue_crystalModes_eq (hK : 0 ≤ K) (k : Site d N) :
    (crystalModes d N hm K).eigenvalue k = dispersion √(K / m) (latticePoint k) ^ 2 := by
  rw [dispersion_sq, Real.sq_sqrt (div_nonneg hK hm.le)]
  change K / m * laplaceEigenvalue k = _
  rw [laplaceEigenvalue, ← Finset.mul_sum]
  ring

/-- **The travelling wave** `q(t, x) = cos (2π k·x/N - ωt)`, with `ω = ω(k/N)`, solves the
equations of motion. -/
theorem isSolution_travellingWave (hK : 0 ≤ K) (k : Site d N) :
    (crystal d hm K).IsSolution fun t x =>
      (planeWave k x
        * cexp (-(dispersion √(K / m) (latticePoint k) * t : ℝ) * I)).re := by
  set Ω := dispersion √(K / m) (latticePoint k) with hΩ
  have hsm : ContDiff ℝ 2 fun t x => (planeWave k x * cexp (-(Ω * t : ℝ) * I)).re := by
    refine contDiff_pi.2 fun x => Complex.reCLM.contDiff.comp ?_
    exact contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id)).neg.mul contDiff_const).cexp)
  have hd : ∀ (a : ℂ) (t : ℝ), HasDerivAt (fun t : ℝ => a * cexp (-(Ω * t : ℝ) * I))
      (a * (-(Ω : ℂ) * I) * cexp (-(Ω * t : ℝ) * I)) t := fun a t => by
    have h : HasDerivAt (fun t : ℝ => -((Ω * t : ℝ) : ℂ) * I) (-(Ω : ℂ) * I) t := by
      have := (((hasDerivAt_id t).const_mul Ω).ofReal_comp.neg).mul_const I
      simpa using this
    refine (h.cexp.const_mul a).congr_deriv ?_
    ring
  have hre : ∀ (a : ℂ) (t : ℝ), HasDerivAt (fun t : ℝ => (a * cexp (-(Ω * t : ℝ) * I)).re)
      (a * (-(Ω : ℂ) * I) * cexp (-(Ω * t : ℝ) * I)).re t := fun a t =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd a t)
  have h1 : deriv (fun t x => (planeWave k x * cexp (-(Ω * t : ℝ) * I)).re)
      = fun t x => (planeWave k x * (-(Ω : ℂ) * I) * cexp (-(Ω * t : ℝ) * I)).re :=
    funext fun t => (hasDerivAt_pi.2 fun x => hre _ t).deriv
  have h2 : ∀ t, deriv (deriv fun t x => (planeWave k x * cexp (-(Ω * t : ℝ) * I)).re) t
      = (-Ω ^ 2) • fun x => (planeWave k x * cexp (-(Ω * t : ℝ) * I)).re := fun t => by
    rw [h1]
    refine (hasDerivAt_pi.2 fun x => ?_).deriv
    refine (hre _ t).congr_deriv ?_
    rw [Pi.smul_apply, smul_eq_mul, ← Complex.re_ofReal_mul]
    congr 1
    push_cast
    linear_combination (planeWave k x * (Ω : ℂ) ^ 2 * cexp (-((Ω : ℂ) * t) * I)) * I_sq
  refine ⟨hsm, fun t => ?_⟩
  set z := cexp (-(Ω * t : ℝ) * I) with hz
  have hq : (fun x => (planeWave k x * z).re)
      = z.re • (fun x => (planeWave k x).re) - z.im • fun x => (planeWave k x).im := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re]
    ring
  have hΩ2 : Ω ^ 2 = K / m * laplaceEigenvalue k := by
    rw [hΩ, ← eigenvalue_crystalModes_eq hm K hK k]
    rfl
  refine ContinuousLinearMap.ext fun w => ?_
  rw [h2, map_smul, _root_.add_apply, _root_.smul_apply, _root_.zero_apply]
  -- `K q = Ω² M q`
  have key : (crystal d hm K).stiffness (fun x => (planeWave k x * z).re) w
      = Ω ^ 2 * (crystal d hm K).mass (fun x => (planeWave k x * z).re) w := by
    have hlap : ∀ x, ∑ i, (2 * (planeWave k x * z).re - (planeWave k (x + step i) * z).re
        - (planeWave k (x - step i) * z).re)
        = laplaceEigenvalue k * (planeWave k x * z).re := fun x => by
      have h := congrArg (fun u => (u * z).re) (planeWave_laplacian k x)
      simp only [Finset.sum_mul, Complex.re_sum, mul_assoc, Complex.re_ofReal_mul] at h
      rw [← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [sub_mul, mul_assoc, Complex.sub_re, Complex.mul_re 2, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero]
    have hS : ∀ u : Site d N → ℝ, (crystal d hm K).stiffness u w
        = K * ∑ x, (∑ i, (2 * u x - u (x + step i) - u (x - step i))) * w x := fun u => by
      have : (crystal d hm K).stiffness u w
          = K * ∑ i, ∑ x, (u (x + step i) - u x) * (w (x + step i) - w x) := by
        rw [crystal, latticeSystem_stiffness_apply, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
      rw [this]
      simp only [sum_step_mul_step]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    have hM : ∀ u : Site d N → ℝ, (crystal d hm K).mass u w = m * ∑ x, u x * w x := fun u => by
      rw [crystal, latticeSystem_mass_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
    rw [hS, hM, hΩ2]
    simp only [hlap]
    have := hm.ne'
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by field_simp
  rw [key, smul_eq_mul]
  ring

end PhysicsMath.CondensedMatter.LatticeVibrations
