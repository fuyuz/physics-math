module

public import PhysicsMath.Electromagnetism.GuidedWaves.Tube

/-!
# Waves without longitudinal components

A wave in a tube with `E_z = B_z = 0` is called transverse electromagnetic (TEM).

In a tube **without an inner conductor** there is none. If `ω² ≠ k²`, the transverse fields are
determined by `E_z` and `B_z` and vanish. If `ω² = k²`, the field `E_⊥ = -∇φ` has a harmonic
potential which is constant on the wall, so it is constant by the maximum principle.

**Between two coaxial cylinders** there is one for every frequency, `E = c r̂/r`, with the velocity
`1`.

## Physical assumptions
Those of `Tube.lean`. In the first result the transverse electric field is assumed to have a
potential on the cross section; this is a property of the cross section (it holds if it is simply
connected) that is not proved here. The cross section is bounded and open.

## Main results
- `IsGuideAmplitude.eq_zero_of_longitudinal_eq_zero`: no TEM field for `ω² ≠ k²`
- `eq_zero_of_tem_of_isBounded`: **no TEM wave without an inner conductor**
- `isGuideAmplitude_coax`, `atWall_coax`: **the TEM wave of a coaxial line**

## References
- J. D. Jackson, *Classical Electrodynamics*, §8.2
-/

@[expose] public section

open Complex Filter Set PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.Electromagnetism.GuidedWaves

variable {k : ℂ} {ω : ℝ} {e b : Cross → Fin 3 → ℂ}

/-- A wave with `E_z = B_z = 0` and `ω² ≠ k²` vanishes. -/
theorem IsGuideAmplitude.eq_zero_of_longitudinal_eq_zero {p : Cross}
    (h : IsGuideAmplitude k ω e b p) (hγ : gammaSq k ω ≠ 0)
    (he : (fun q => e q 2) = 0) (hb : (fun q => b q 2) = 0) : e p = 0 ∧ b p = 0 := by
  have h0 : ∀ i : Fin 2, partialDeriv i (0 : Cross → ℂ) p = 0 :=
    fun i => partialDeriv_const i (0 : ℂ) p
  rw [h.eq_modeE hγ, h.eq_modeB hγ, he, hb]
  constructor
  · funext i
    fin_cases i <;> simp [modeE, h0]
  · funext i
    rw [modeB_apply]
    fin_cases i <;> simp [h0]

private theorem eq_const_of_harmonic {U : Set Cross} {u : Cross → ℝ} {c : ℝ} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (h : IsHarmonicOn u U) (hc : ContinuousOn u (closure U))
    (hf : ∀ q ∈ frontier U, u q = c) : ∀ q ∈ U, u q = c := by
  intro q hq
  have hc' : IsHarmonicOn (fun _ : Cross => c) U :=
    ⟨contDiffOn_const, fun x _ => laplacian_const c x⟩
  exact h.eqOn_of_eqOn_frontier hc' hU hb hc continuousOn_const (fun x hx => hf x hx) hq

private theorem isHarmonicOn_clm_comp {U : Set Cross} {φ : Cross → ℂ} (hU : IsOpen U)
    (L : ℂ →L[ℝ] ℝ) (hφ : ContDiffOn ℝ 2 φ U)
    (hΔ : ∀ q ∈ U, crossLaplacian φ q = 0) : IsHarmonicOn (fun q => L (φ q)) U := by
  refine ⟨L.contDiff.comp_contDiffOn hφ, fun q hq => ?_⟩
  have hd : ∀ i : Fin 2, partialDeriv i (partialDeriv i fun x => L (φ x)) q
      = L (partialDeriv i (partialDeriv i φ) q) := by
    intro i
    have he : (partialDeriv i fun x => L (φ x)) =ᶠ[𝓝 q] fun x => L (partialDeriv i φ x) := by
      filter_upwards [hU.mem_nhds hq] with x hx
      exact partialDeriv_clm_comp L
        ((hφ.contDiffAt (hU.mem_nhds hx)).differentiableAt two_ne_zero) i
    rw [partialDeriv_congr_of_eventuallyEq he, partialDeriv_clm_comp L
      (differentiableAt_partialDeriv_of_contDiffAt (hφ.contDiffAt (hU.mem_nhds hq)) i)]
  rw [laplacian, Fin.sum_univ_two, hd, hd, ← map_add, ← crossLaplacian, hΔ q hq, map_zero]

/-- **There is no TEM wave in a tube without an inner conductor.** The cross section `U` is a
bounded open set, `E_⊥ = -∇φ` on it, and `φ` is constant on the wall, which is what
`n × E = 0` says. Then the fields vanish, for every wave number and every frequency `ω ≠ 0`. -/
theorem eq_zero_of_tem_of_isBounded {U : Set Cross} {φ : Cross → ℂ} {c : ℂ} (hω : ω ≠ 0)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hφ : ContDiffOn ℝ 2 φ U)
    (hφc : ContinuousOn φ (closure U)) (hwall : ∀ q ∈ frontier U, φ q = c)
    (h : ∀ q ∈ U, IsGuideAmplitude k ω e b q) (hez : ∀ q, e q 2 = 0) (hbz : ∀ q, b q 2 = 0)
    (hx : ∀ q ∈ U, e q 0 = -partialDeriv 0 φ q) (hy : ∀ q ∈ U, e q 1 = -partialDeriv 1 φ q) :
    ∀ p ∈ U, e p = 0 ∧ b p = 0 := by
  have hΔ : ∀ q ∈ U, crossLaplacian φ q = 0 := by
    intro q hq
    have hg := (h q hq).gauss
    have e0 : (fun x => e x 0) =ᶠ[𝓝 q] fun x => -partialDeriv 0 φ x :=
      eventuallyEq_of_mem (hU.mem_nhds hq) hx
    have e1 : (fun x => e x 1) =ᶠ[𝓝 q] fun x => -partialDeriv 1 φ x :=
      eventuallyEq_of_mem (hU.mem_nhds hq) hy
    rw [partialDeriv_congr_of_eventuallyEq e0, partialDeriv_congr_of_eventuallyEq e1,
      partialDeriv_neg, partialDeriv_neg, hez, mul_zero, add_zero] at hg
    rw [crossLaplacian]
    linear_combination -hg
  have hre := eq_const_of_harmonic (c := c.re) hU hb (isHarmonicOn_clm_comp hU reCLM hφ hΔ)
    (reCLM.continuous.comp_continuousOn hφc) fun q hq => by simp [hwall q hq]
  have him := eq_const_of_harmonic (c := c.im) hU hb (isHarmonicOn_clm_comp hU imCLM hφ hΔ)
    (imCLM.continuous.comp_continuousOn hφc) fun q hq => by simp [hwall q hq]
  intro p hp
  have hconst : φ =ᶠ[𝓝 p] fun _ => c :=
    eventuallyEq_of_mem (hU.mem_nhds hp) fun q hq => Complex.ext (hre q hq) (him q hq)
  have hd : ∀ i : Fin 2, partialDeriv i φ p = 0 := fun i => by
    rw [partialDeriv_congr_of_eventuallyEq hconst, partialDeriv_const]
  have ex : e p 0 = 0 := by rw [hx p hp, hd, neg_zero]
  have ey : e p 1 = 0 := by rw [hy p hp, hd, neg_zero]
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · fin_cases i
    exacts [ex, ey, hez p]
  · have hz : ∀ i : Fin 2, partialDeriv i (fun q => e q 2) p = 0 := fun i => by
      simp only [hez, partialDeriv_const]
    have hI : I * (ω : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hω)
    have fx := (h p hp).faraday_x
    have fy := (h p hp).faraday_y
    rw [hz, ey, mul_zero, sub_zero] at fx
    rw [hz, ex, mul_zero, sub_zero] at fy
    fin_cases i
    exacts [(mul_eq_zero.1 fx.symm).resolve_left hI, (mul_eq_zero.1 fy.symm).resolve_left hI,
      hbz p]

/-! ### The coaxial line -/

/-- The electric field `c r̂/r` between coaxial cylinders. -/
noncomputable def coaxE (c : ℂ) (p : Cross) : Fin 3 → ℂ :=
  ![c * (p 0 / (p 0 ^ 2 + p 1 ^ 2) : ℝ), c * (p 1 / (p 0 ^ 2 + p 1 ^ 2) : ℝ), 0]

/-- The magnetic field `ẑ × E = c φ̂/r`. -/
noncomputable def coaxB (c : ℂ) (p : Cross) : Fin 3 → ℂ :=
  ![-(c * (p 1 / (p 0 ^ 2 + p 1 ^ 2) : ℝ)), c * (p 0 / (p 0 ^ 2 + p 1 ^ 2) : ℝ), 0]

theorem sq_add_sq_ne_zero_of_ne_zero {p : Cross} (hp : p ≠ 0) : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by
  intro h
  have h0 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
  exact hp (funext fun i => by
    fin_cases i
    exacts [pow_eq_zero_iff two_ne_zero |>.1 h0.1, pow_eq_zero_iff two_ne_zero |>.1 h0.2])

/-- The partial derivatives of `x_j/(x² + y²)`. -/
private theorem partialDeriv_radial {p : Cross} (hp : p ≠ 0) (c : ℂ) (j i : Fin 2) :
    DifferentiableAt ℝ (fun q : Cross => c * (q j / (q 0 ^ 2 + q 1 ^ 2) : ℝ)) p ∧
    partialDeriv i (fun q : Cross => c * (q j / (q 0 ^ 2 + q 1 ^ 2) : ℝ)) p
      = c * ((((Pi.single i 1 : Cross) j * (p 0 ^ 2 + p 1 ^ 2) - 2 * p i * p j)
        / (p 0 ^ 2 + p 1 ^ 2) ^ 2 : ℝ) : ℂ) := by
  have hd := sq_add_sq_ne_zero_of_ne_zero hp
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) p
  have hj := hasFDerivAt_apply (𝕜 := ℝ) j p
  have hr := (h0.pow 2).add (h1.pow 2)
  have hq := hj.mul ((hasDerivAt_inv hd).comp_hasFDerivAt p hr)
  have h := (ofRealCLM.hasFDerivAt.comp p hq).const_mul c
  have e : (fun q : Cross => c * (q j / (q 0 ^ 2 + q 1 ^ 2) : ℝ))
      = fun q => c * (ofRealCLM ∘ ((fun x : Cross => x j)
        * (Inv.inv ∘ ((fun x : Cross => x 0 ^ 2) + fun x : Cross => x 1 ^ 2)))) q := by
    funext q
    simp [div_eq_mul_inv]
  rw [e]
  refine ⟨h.differentiableAt, ?_⟩
  rw [partialDeriv, h.fderiv]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, _root_.add_apply,
    ofRealCLM_apply, smul_eq_mul, Pi.add_apply, Function.comp_apply,
    ContinuousLinearMap.proj_apply, nsmul_eq_mul, Nat.cast_ofNat]
  congr 2
  have s : p 0 * (Pi.single i 1 : Cross) 0 + p 1 * (Pi.single i 1 : Cross) 1 = p i := by
    fin_cases i <;> simp
  field_simp
  linear_combination (-(2 * p j)) * s

/-- **The TEM wave of a coaxial line**: for every frequency and `k = ω` the fields `E = c r̂/r`,
`B = c φ̂/r` solve Maxwell's equations away from the axis. -/
theorem isGuideAmplitude_coax (c : ℂ) (ω : ℝ) {p : Cross} (hp : p ≠ 0) :
    IsGuideAmplitude ω ω (coaxE c) (coaxB c) p := by
  have hd := sq_add_sq_ne_zero_of_ne_zero hp
  have d := fun j i => (partialDeriv_radial hp c j i).2
  have dn : ∀ i : Fin 2, partialDeriv i (fun q => coaxB c q 0) p
      = -(c * ((((Pi.single i 1 : Cross) 1 * (p 0 ^ 2 + p 1 ^ 2) - 2 * p i * p 1)
        / (p 0 ^ 2 + p 1 ^ 2) ^ 2 : ℝ) : ℂ)) := by
    intro i
    rw [← d 1 i, ← partialDeriv_neg]
    rfl
  have e0 : ∀ i : Fin 2, partialDeriv i (fun q => coaxE c q 0) p = _ := fun i => d 0 i
  have e1 : ∀ i : Fin 2, partialDeriv i (fun q => coaxE c q 1) p = _ := fun i => d 1 i
  have b1 : ∀ i : Fin 2, partialDeriv i (fun q => coaxB c q 1) p = _ := fun i => d 0 i
  have z : ∀ i : Fin 2, partialDeriv i (fun q => coaxE c q 2) p = 0
      ∧ partialDeriv i (fun q => coaxB c q 2) p = 0 := fun i =>
    ⟨partialDeriv_const i (0 : ℂ) p, partialDeriv_const i (0 : ℂ) p⟩
  have hd' : (p 0 : ℂ) ^ 2 + (p 1 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e0, e1, show coaxE c p 2 = 0 from rfl]
    simp only [Pi.single_apply, ↓reduceIte]
    push_cast
    field_simp
    ring
  · rw [(z 1).2]
    simp [coaxE, coaxB]
  · rw [(z 0).2]
    simp [coaxE, coaxB]
  · rw [b1, dn, show coaxE c p 2 = 0 from rfl]
    simp only [Pi.single_apply, ↓reduceIte]
    push_cast
    field_simp
    ring
  · rw [dn, b1, show coaxB c p 2 = 0 from rfl]
    simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte]
    push_cast
    ring
  · rw [(z 1).1]
    simp [coaxE, coaxB]
  · rw [(z 0).1]
    simp [coaxE, coaxB]
  · rw [e1, e0, show coaxB c p 2 = 0 from rfl]
    simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte]
    push_cast
    ring

/-- The fields of the coaxial line satisfy the conditions of a conducting wall on every cylinder
around the axis, hence on the inner and on the outer conductor. -/
theorem atWall_coax (c : ℂ) (p : Cross) : AtWall p (coaxE c p) (coaxB c p) := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [coaxE, coaxB] <;> ring

end PhysicsMath.Electromagnetism.GuidedWaves
