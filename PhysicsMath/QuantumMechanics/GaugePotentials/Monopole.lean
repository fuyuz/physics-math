module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.Electromagnetism.Electrostatics.Static

/-!
# The Dirac monopole and the quantization of the charge

The magnetic field `g r/|r|³` of a point-like monopole has no vector potential on the whole of
space without the origin that is used here. It has the two potentials
`A_σ = σg/(r (r + σz)) (−y, x, 0)`, `σ = ±1`, each smooth away from one half of the `z` axis. Where
both are defined they differ by the gradient of `2gφ`, with the azimuth `φ`. For a charged particle
the change of potential multiplies the wave function by `e^{2iqgφ/ħ}`, and this phase is a
function on the region if and only if `2qg/ħ` is an integer: **Dirac's quantization condition**.
The classical motion in the same field conserves Poincaré's vector
`J = m r × v − qg r/|r|`, so that the particle moves on a cone.

## Physical input
The field of a monopole (there is no experimental evidence for one), the minimal coupling of the
wave function to the vector potential, `(p − qA)²/2m`, through which a gauge transformation
`A ↦ A + ∇χ` multiplies the wave function by `e^{iqχ/ħ}`, and the Lorentz force of the classical
motion. All three are inputs, not postulates.

## Main definitions
- `radius`, `monopoleField g`, `monopolePotential σ g`
- `IsMonopoleMotion m q g r v`: a classical motion in the field of the monopole

## Main results
- `curl_monopolePotential`: **the curl of both potentials is the field of the monopole**
- `contDiffOn_monopolePotential`: they are smooth away from a half axis
- `monopolePotential_sub`: their difference is the gradient of `2gφ`
- `exists_transition_iff`: **Dirac's quantization condition** `2qg/ħ ∈ ℤ`
- `IsMonopoleMotion.poincare_eq`: **Poincaré's vector is conserved**
- `IsMonopoleMotion.poincare_dot_direction`: the motion stays on a cone

## Not covered
The nonexistence of a single vector potential on space without the origin, the quantum mechanics
of the particle (monopole harmonics), and monopoles of non-abelian gauge theories.

## References
- P. A. M. Dirac, *Quantised singularities in the electromagnetic field*, Proc. R. Soc. Lond. A
  133, 60 (1931), doi 10.1098/rspa.1931.0130
- T. T. Wu, C. N. Yang, *Concept of nonintegrable phase factors and global formulation of gauge
  fields*, Phys. Rev. D 12, 3845 (1975), doi 10.1103/PhysRevD.12.3845
-/

@[expose] public section

open Matrix
open scoped Real ContDiff

namespace PhysicsMath.QuantumMechanics.GaugePotentials

open Mathematics
open Electromagnetism.Electrostatics (Space curl)

/-- The distance from the monopole, which sits at the origin. -/
noncomputable def radius (y : Space) : ℝ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)

/-- The magnetic field `g r/|r|³` of a monopole of strength `g`. -/
noncomputable def monopoleField (g : ℝ) (y : Space) : Space := (g / radius y ^ 3) • y

/-- The vector potential `σg/(r (r + σz)) (−y, x, 0)`. For `σ = 1` it is regular away from the
negative half of the `z` axis, for `σ = −1` away from the positive half. -/
noncomputable def monopolePotential (σ g : ℝ) (y : Space) : Space :=
  (σ * g / (radius y * (radius y + σ * y 2))) • ![-y 1, y 0, 0]

private theorem sq_radius (y : Space) : radius y ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem radius_ne_zero_of_add {σ : ℝ} {y : Space} (h : radius y + σ * y 2 ≠ 0) :
    radius y ≠ 0 := by
  intro h0
  have hs := sq_radius y
  rw [h0] at hs
  have h2 : y 2 = 0 := by
    have : y 2 ^ 2 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  exact h (by rw [h0, h2, mul_zero, add_zero])

private theorem sum_sq_ne_zero {y : Space} (h : radius y ≠ 0) :
    y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≠ 0 := by
  rw [← sq_radius]
  exact pow_ne_zero 2 h

private theorem hasFDerivAt_radius {y : Space} (h : radius y ≠ 0) :
    HasFDerivAt radius ((radius y)⁻¹ • (y 0 • ContinuousLinearMap.proj (R := ℝ) 0
      + y 1 • ContinuousLinearMap.proj 1 + y 2 • ContinuousLinearMap.proj 2) : Space →L[ℝ] ℝ)
      y := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun z : Space => z i ^ 2)
      ((2 * y i) • ContinuousLinearMap.proj (R := ℝ) i : Space →L[ℝ] ℝ) y := fun i => by
    simpa using (hasFDerivAt_apply (𝕜 := ℝ) i y).pow 2
  refine (((hp 0).add (hp 1)).add (hp 2)).sqrt (sum_sq_ne_zero h) |>.congr_fderiv ?_
  have e : Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) = radius y := by rw [radius]
  ext w
  simp only [Pi.add_apply, e, _root_.smul_apply, _root_.add_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  field_simp

private theorem contDiffAt_radius {y : Space} (h : radius y ≠ 0) : ContDiffAt ℝ ∞ radius y := by
  refine ContDiffAt.sqrt ?_ (sum_sq_ne_zero h)
  have hp : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun z : Space => z i) y := fun i =>
    (contDiff_pi.mp contDiff_id i).contDiffAt
  exact (((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)

/-- The potentials are smooth away from a half axis. -/
theorem contDiffOn_monopolePotential (σ g : ℝ) :
    ContDiffOn ℝ ∞ (monopolePotential σ g) {y | radius y + σ * y 2 ≠ 0} := by
  intro y hy
  have hr := radius_ne_zero_of_add hy
  have hp : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun z : Space => z i) y := fun i =>
    (contDiff_pi.mp contDiff_id i).contDiffAt
  refine ContDiffAt.contDiffWithinAt ?_
  unfold monopolePotential
  refine ContDiffAt.smul (f := fun z : Space => σ * g / (radius z * (radius z + σ * z 2)))
    (g := fun z : Space => (![-z 1, z 0, 0] : Space)) ?_ ?_
  · exact contDiffAt_const.div ((contDiffAt_radius hr).mul
      ((contDiffAt_radius hr).add (contDiffAt_const.mul (hp 2)))) (mul_ne_zero hr hy)
  · refine contDiffAt_pi.mpr fun i => ?_
    fin_cases i
    exacts [(hp 1).neg, hp 0, contDiffAt_const]

/-- The derivative of the scalar factor of the potential. -/
private theorem hasFDerivAt_factor (σ g : ℝ) {y : Space} (h : radius y + σ * y 2 ≠ 0) :
    ∃ D : Space →L[ℝ] ℝ,
      HasFDerivAt (fun z => σ * g / (radius z * (radius z + σ * z 2))) D y
      ∧ ∀ i : Fin 3, D (Pi.single i 1)
        = -(σ * g / (radius y * (radius y + σ * y 2)) ^ 2)
          * (y i * (2 * radius y + σ * y 2) / radius y
            + σ * radius y * (Pi.single i 1 : Space) 2) := by
  have hr := radius_ne_zero_of_add h
  have h1 := hasFDerivAt_radius hr
  have h2 := h1.add ((hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) y).const_mul σ)
  have h3 := (hasDerivAt_inv (mul_ne_zero hr h)).comp_hasFDerivAt y (h1.mul h2)
  refine ⟨_, (h3.const_mul (σ * g)).congr_of_eventuallyEq
    (.of_forall fun z => div_eq_mul_inv _ _), fun i => ?_⟩
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Pi.add_apply]
  fin_cases i <;> simp <;> field_simp <;> ring

private theorem partialDeriv_factor_mul (σ g : ℝ) {y : Space} (h : radius y + σ * y 2 ≠ 0)
    (i j : Fin 3) :
    partialDeriv i (fun z => σ * g / (radius z * (radius z + σ * z 2)) * z j) y
      = σ * g / (radius y * (radius y + σ * y 2)) * (Pi.single i 1 : Space) j
        + y j * (-(σ * g / (radius y * (radius y + σ * y 2)) ^ 2)
          * (y i * (2 * radius y + σ * y 2) / radius y
            + σ * radius y * (Pi.single i 1 : Space) 2)) := by
  obtain ⟨D, hD, hDi⟩ := hasFDerivAt_factor σ g h
  have hm : HasFDerivAt (fun z : Space => σ * g / (radius z * (radius z + σ * z 2)) * z j) _ y :=
    hD.mul (hasFDerivAt_apply (𝕜 := ℝ) j y)
  rw [partialDeriv, hm.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    hDi]

/-- **The curl of both potentials is the field of the monopole**, wherever they are regular. -/
theorem curl_monopolePotential {σ : ℝ} (hσ : σ ^ 2 = 1) (g : ℝ) {y : Space}
    (h : radius y + σ * y 2 ≠ 0) :
    curl (monopolePotential σ g) y = monopoleField g y := by
  have hr := radius_ne_zero_of_add h
  have e0 : (fun z => monopolePotential σ g z 0)
      = fun z => -(σ * g / (radius z * (radius z + σ * z 2)) * z 1) := by
    funext z
    simp [monopolePotential]
  have e1 : (fun z => monopolePotential σ g z 1)
      = fun z => σ * g / (radius z * (radius z + σ * z 2)) * z 0 := by
    funext z
    simp [monopolePotential]
  have e2 : (fun z => monopolePotential σ g z 2) = fun _ => (0 : ℝ) := by
    funext z
    simp [monopolePotential]
  have en : ∀ i : Fin 3, partialDeriv i (fun z => monopolePotential σ g z 0) y
      = -partialDeriv i (fun z => σ * g / (radius z * (radius z + σ * z 2)) * z 1) y := by
    intro i
    rw [e0, partialDeriv, partialDeriv, fderiv_fun_neg, _root_.neg_apply]
  have hs : y 0 ^ 2 = radius y ^ 2 - y 1 ^ 2 - y 2 ^ 2 := by
    rw [sq_radius]
    ring
  funext k
  fin_cases k <;> simp [curl, en, e1, e2, monopoleField, partialDeriv_factor_mul σ g h] <;>
    field_simp
  · linear_combination (y 0 * g * radius y ^ 2) * hσ
  · linear_combination (y 1 * g * radius y ^ 2) * hσ
  · linear_combination (g * radius y ^ 2 * y 2) * hσ
      - (2 * σ * g * radius y + σ ^ 2 * g * y 2) * hs

/-- **The difference of the two potentials** is `(2g/(x² + y²)) (−y, x, 0)`, the gradient of `2gφ`
with the azimuth `φ`. -/
theorem monopolePotential_sub (g : ℝ) {y : Space} (h : y 0 ^ 2 + y 1 ^ 2 ≠ 0) :
    monopolePotential 1 g y - monopolePotential (-1) g y
      = (2 * g / (y 0 ^ 2 + y 1 ^ 2)) • ![-y 1, y 0, 0] := by
  have e : y 0 ^ 2 + y 1 ^ 2 = (radius y + y 2) * (radius y - y 2) := by
    linear_combination -sq_radius y
  rw [e] at h ⊢
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  have hr : radius y ≠ 0 := radius_ne_zero_of_add (σ := 1) (by rwa [one_mul])
  rw [monopolePotential, monopolePotential, ← sub_smul]
  congr 1
  rw [one_mul, one_mul, neg_one_mul, neg_one_mul, ← sub_eq_add_neg]
  field_simp
  ring

/-! ### The quantization of the charge -/

/-- A solution of `f' = ikf` that is not zero and returns after `2π` exists only for integer `k`. -/
private theorem exists_int_of_periodic {f : ℝ → ℂ} {k : ℝ}
    (hf : ∀ x, HasDerivAt f (Complex.I * k * f x) x) (h0 : f 0 ≠ 0) (hp : f (2 * π) = f 0) :
    ∃ n : ℤ, k = n := by
  have hd : ∀ x, HasDerivAt (fun x => f x * Complex.exp (-(Complex.I * k * x))) 0 x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -(Complex.I * k * x)) (-(Complex.I * k)) x := by
      simpa using (((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * k)).fun_neg
    refine ((hf x).mul h1.cexp).congr_deriv ?_
    ring
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) (2 * π) 0
  rw [hp, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero] at hc
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (mul_left_cancel₀ h0 hc)
  refine ⟨-n, ?_⟩
  have h2 : (2 * π * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  have e : ((k : ℝ) : ℂ) = ((-n : ℤ) : ℂ) := by
    refine mul_right_cancel₀ h2 ?_
    push_cast at hn ⊢
    linear_combination -hn
  exact_mod_cast e

/-- The azimuthal factor `(x + iy)/√(x² + y²) = e^{iφ}`. -/
private noncomputable def azimuth (y : Space) : ℂ :=
  ((y 0 : ℂ) + Complex.I * y 1) * ((Real.sqrt (y 0 ^ 2 + y 1 ^ 2))⁻¹ : ℝ)

private theorem azimuth_ne_zero {y : Space} (h : y 0 ^ 2 + y 1 ^ 2 ≠ 0) : azimuth y ≠ 0 := by
  have hs : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr ((by positivity : (0 : ℝ) ≤ y 0 ^ 2 + y 1 ^ 2).lt_of_ne' h)
  refine mul_ne_zero (fun h0 => h ?_) (Complex.ofReal_ne_zero.mpr (inv_ne_zero hs))
  have h1 : y 0 = 0 := by simpa using congrArg Complex.re h0
  have h2 : y 1 = 0 := by simpa using congrArg Complex.im h0
  rw [h1, h2]
  ring

/-- `∂_i e^{iφ} = i e^{iφ} ∂_i φ`. -/
private theorem hasFDerivAt_azimuth {y : Space} (h : y 0 ^ 2 + y 1 ^ 2 ≠ 0) :
    ∃ D : Space →L[ℝ] ℂ, HasFDerivAt azimuth D y
      ∧ ∀ i : Fin 3, D (Pi.single i 1)
        = Complex.I * azimuth y * ((![-y 1, y 0, 0] i / (y 0 ^ 2 + y 1 ^ 2) : ℝ) : ℂ) := by
  have hpos : 0 < y 0 ^ 2 + y 1 ^ 2 := (by positivity : (0 : ℝ) ≤ _).lt_of_ne' h
  set ρ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2) with hρ
  have hρ0 : ρ ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hρ2 : y 0 ^ 2 + y 1 ^ 2 = ρ ^ 2 := (Real.sq_sqrt hpos.le).symm
  have hp : ∀ i : Fin 3, HasFDerivAt (fun z : Space => z i)
      (ContinuousLinearMap.proj (R := ℝ) i : Space →L[ℝ] ℝ) y := fun i =>
    hasFDerivAt_apply (𝕜 := ℝ) i y
  have hn := (((hp 0).pow 2).add ((hp 1).pow 2)).sqrt h
  have hi := (hasDerivAt_inv hρ0).comp_hasFDerivAt y hn
  have hz := (Complex.ofRealCLM.hasFDerivAt.comp y (hp 0)).add
    ((Complex.ofRealCLM.hasFDerivAt.comp y (hp 1)).const_mul Complex.I)
  refine ⟨_, hz.mul (Complex.ofRealCLM.hasFDerivAt.comp y hi), fun i => ?_⟩
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0
  have hc : (y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2 = (ρ : ℂ) ^ 2 := by exact_mod_cast hρ2
  simp only [azimuth, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, Pi.add_apply,
    Function.comp_apply, smul_eq_mul, hρ2]
  fin_cases i <;> simp <;> field_simp
  · linear_combination -hc + (y 1 : ℂ) * y 1 * Complex.I_sq
  · linear_combination (-Complex.I) * hc - (y 0 : ℂ) * y 1 * Complex.I_sq

/-- **Dirac's quantization condition**: there is a differentiable function `u` without zeros on the
region where both potentials of the monopole are regular, whose logarithmic derivative is
`i(q/ħ)(A_N − A_S)` — the gauge transformation of the wave function of a particle of charge `q`
from one potential to the other — if and only if `2qg/ħ` is an integer. -/
theorem exists_transition_iff (q g ħ : ℝ) :
    (∃ u : Space → ℂ, (∀ y : Space, y 0 ^ 2 + y 1 ^ 2 ≠ 0 → DifferentiableAt ℝ u y ∧ u y ≠ 0
        ∧ ∀ i, partialDeriv i u y = Complex.I
          * ((q / ħ * (monopolePotential 1 g y i - monopolePotential (-1) g y i) : ℝ) : ℂ) * u y))
      ↔ ∃ n : ℤ, 2 * q * g / ħ = n := by
  have hA : ∀ y : Space, y 0 ^ 2 + y 1 ^ 2 ≠ 0 → ∀ i,
      q / ħ * (monopolePotential 1 g y i - monopolePotential (-1) g y i)
        = 2 * q * g / ħ * (![-y 1, y 0, 0] i / (y 0 ^ 2 + y 1 ^ 2)) := by
    intro y hy i
    rw [← Pi.sub_apply, monopolePotential_sub g hy, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · rintro ⟨u, hu⟩
    set c : ℝ → Space := fun φ => ![Real.cos φ, Real.sin φ, 0] with hc
    have hc1 : ∀ φ, c φ 0 ^ 2 + c φ 1 ^ 2 = 1 := fun φ => by simp [hc]
    have hc0 : ∀ φ, c φ 0 ^ 2 + c φ 1 ^ 2 ≠ 0 := fun φ => by
      rw [hc1]
      exact one_ne_zero
    have hcd : ∀ φ, HasDerivAt c ![-Real.sin φ, Real.cos φ, 0] φ := by
      intro φ
      refine hasDerivAt_pi.mpr fun i => ?_
      fin_cases i
      exacts [Real.hasDerivAt_cos φ, Real.hasDerivAt_sin φ, hasDerivAt_const φ (0 : ℝ)]
    refine exists_int_of_periodic (f := fun φ => u (c φ)) (fun φ => ?_) (hu _ (hc0 0)).2.1
      (by simp [hc])
    refine ((hu _ (hc0 φ)).1.hasFDerivAt.comp_hasDerivAt φ (hcd φ)).congr_deriv ?_
    rw [fderiv_apply_eq_sum, Fin.sum_univ_three]
    simp only [(hu _ (hc0 φ)).2.2, hA _ (hc0 φ), hc1, div_one]
    have h1 : (Real.sin φ : ℂ) ^ 2 + (Real.cos φ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq φ
    simp only [hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Complex.real_smul]
    push_cast at h1 ⊢
    linear_combination (Complex.I * (2 * q * g / ħ) * u ![Real.cos φ, Real.sin φ, 0]) * h1
  · rintro ⟨n, hn⟩
    refine ⟨fun y => azimuth y ^ n, fun y hy => ?_⟩
    obtain ⟨D, hD, hDi⟩ := hasFDerivAt_azimuth hy
    have h0 := azimuth_ne_zero hy
    have hz := (hasDerivAt_zpow n (azimuth y) (.inl h0)).comp_hasFDerivAt y (hD.restrictScalars ℝ)
    refine ⟨hz.differentiableAt, zpow_ne_zero n h0, fun i => ?_⟩
    have hz' : HasFDerivAt (fun y => azimuth y ^ n) (((n : ℂ) * azimuth y ^ (n - 1)) • D) y := hz
    rw [partialDeriv, hz'.fderiv, _root_.smul_apply, hDi, hA y hy, hn, zpow_sub_one₀ h0,
      smul_eq_mul]
    push_cast
    field_simp

/-! ### The classical motion -/

/-- A motion of a particle of mass `m` and charge `q` in the field of a monopole of strength `g`,
with the position `r` and the velocity `v`, that does not pass through the monopole. -/
structure IsMonopoleMotion (m q g : ℝ) (r v : ℝ → Space) : Prop where
  /-- `v` is the velocity. -/
  hasDerivAt_position : ∀ t, HasDerivAt r (v t) t
  /-- The particle does not reach the monopole. -/
  radius_ne_zero : ∀ t, radius (r t) ≠ 0
  /-- Newton's law with the Lorentz force `q v × B`. -/
  newton : ∀ t, ∃ a : Space, HasDerivAt v a t ∧ m • a = q • (v t ⨯₃ monopoleField g (r t))

/-- **Poincaré's vector** `m r × v − qg r/|r|`: the angular momentum of the particle and of the
electromagnetic field. -/
noncomputable def poincareVector (m q g : ℝ) (r v : Space) : Space :=
  m • (r ⨯₃ v) - (q * g / radius r) • r

variable {m q g : ℝ} {r v : ℝ → Space}

private theorem IsMonopoleMotion.hasDerivAt_poincare (h : IsMonopoleMotion m q g r v) (t : ℝ) :
    HasDerivAt (fun t => poincareVector m q g (r t) (v t)) 0 t := by
  obtain ⟨a, ha, hN⟩ := h.newton t
  have hr := h.radius_ne_zero t
  have hx : ∀ i, HasDerivAt (fun t => r t i) (v t i) t :=
    hasDerivAt_pi.mp (h.hasDerivAt_position t)
  have hv : ∀ i, HasDerivAt (fun t => v t i) (a i) t := hasDerivAt_pi.mp ha
  have hR : HasDerivAt (fun t => radius (r t))
      ((r t 0 * v t 0 + r t 1 * v t 1 + r t 2 * v t 2) / radius (r t)) t := by
    have e : Real.sqrt (r t 0 ^ 2 + r t 1 ^ 2 + r t 2 ^ 2) = radius (r t) := by rw [radius]
    refine (((((hx 0).pow 2).add ((hx 1).pow 2)).add ((hx 2).pow 2)).sqrt
      (sum_sq_ne_zero hr)).congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply, e]
    field_simp
    ring
  have hN' : ∀ i, m * a i = q * (g / radius (r t) ^ 3) * (v t ⨯₃ r t) i := by
    intro i
    have := congrFun hN i
    rwa [monopoleField, map_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc] at this
  simp only [cross_apply] at hN'
  have N0 := hN' 0
  have N1 := hN' 1
  have N2 := hN' 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at N0 N1 N2
  have hs := sq_radius (r t)
  have hf : HasDerivAt (fun t => q * g / radius (r t))
      (-(q * g) * ((r t 0 * v t 0 + r t 1 * v t 1 + r t 2 * v t 2) / radius (r t))
        / radius (r t) ^ 2) t := by
    refine ((hasDerivAt_const t (q * g)).div hR hr).congr_deriv ?_
    ring
  refine hasDerivAt_pi.mpr fun i => ?_
  have key : ∀ j k i : Fin 3,
      HasDerivAt (fun t => m * (r t j * v t k - r t k * v t j) - q * g / radius (r t) * r t i)
        (m * (v t j * v t k + r t j * a k - (v t k * v t j + r t k * a j))
          - (-(q * g) * ((r t 0 * v t 0 + r t 1 * v t 1 + r t 2 * v t 2) / radius (r t))
              / radius (r t) ^ 2 * r t i + q * g / radius (r t) * v t i)) t := fun j k i =>
    ((((hx j).mul (hv k)).sub ((hx k).mul (hv j))).const_mul m).sub (hf.mul (hx i))
  fin_cases i
  · refine (key 1 2 0).congr_deriv ?_
    simp only [Pi.zero_apply]
    field_simp
    linear_combination (norm := (field_simp; ring)) r t 1 * radius (r t) ^ 3 * N2
      - r t 2 * radius (r t) ^ 3 * N1 + q * g * v t 0 * radius (r t) ^ 0 * (-1) * hs
  · refine (key 2 0 1).congr_deriv ?_
    simp only [Pi.zero_apply]
    field_simp
    linear_combination (norm := (field_simp; ring)) r t 2 * radius (r t) ^ 3 * N0
      - r t 0 * radius (r t) ^ 3 * N2 + q * g * v t 1 * radius (r t) ^ 0 * (-1) * hs
  · refine (key 0 1 2).congr_deriv ?_
    simp only [Pi.zero_apply]
    field_simp
    linear_combination (norm := (field_simp; ring)) r t 0 * radius (r t) ^ 3 * N1
      - r t 1 * radius (r t) ^ 3 * N0 + q * g * v t 2 * radius (r t) ^ 0 * (-1) * hs

private theorem poincareVector_eq (m q g : ℝ) (r v : Space) :
    poincareVector m q g r v
      = ![m * (r 1 * v 2 - r 2 * v 1) - q * g / radius r * r 0,
          m * (r 2 * v 0 - r 0 * v 2) - q * g / radius r * r 1,
          m * (r 0 * v 1 - r 1 * v 0) - q * g / radius r * r 2] := by
  funext i
  fin_cases i <;> simp [poincareVector, cross_apply]

/-- **Poincaré's vector is conserved.** -/
theorem IsMonopoleMotion.poincare_eq (h : IsMonopoleMotion m q g r v) (t : ℝ) :
    poincareVector m q g (r t) (v t) = poincareVector m q g (r 0) (v 0) :=
  is_const_of_deriv_eq_zero (fun t => (h.hasDerivAt_poincare t).differentiableAt)
    (fun t => (h.hasDerivAt_poincare t).deriv) t 0

/-- **The motion stays on a cone**: the angle between the position and the conserved vector `J` is
constant, `J · r/|r| = −qg`. -/
theorem IsMonopoleMotion.poincare_dot_direction (h : IsMonopoleMotion m q g r v) (t : ℝ) :
    poincareVector m q g (r 0) (v 0) ⬝ᵥ ((radius (r t))⁻¹ • r t) = -(q * g) := by
  have hr := h.radius_ne_zero t
  have hs := sq_radius (r t)
  rw [← h.poincare_eq t, poincareVector_eq, dotProduct, Fin.sum_univ_three]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  field_simp
  linear_combination (q * g) * hs

/-- **The hypotheses are satisfiable**: a particle at rest at any point away from the monopole. -/
theorem isMonopoleMotion_const (m q g : ℝ) {y : Space} (hy : radius y ≠ 0) :
    IsMonopoleMotion m q g (fun _ => y) (fun _ => 0) where
  hasDerivAt_position t := hasDerivAt_const t y
  radius_ne_zero _ := hy
  newton t := ⟨0, hasDerivAt_const t 0, by simp⟩

end PhysicsMath.QuantumMechanics.GaugePotentials
