module

public import Mathlib.MeasureTheory.Integral.Pi
public import PhysicsMath.CondensedMatter.Superconductivity.FirstVariation
public import PhysicsMath.CondensedMatter.Superconductivity.Homogeneous
public import PhysicsMath.CondensedMatter.Superconductivity.London
public import PhysicsMath.Mathematics.OscillatorTrial
public import PhysicsMath.CondensedMatter.Superconductivity.CriticalField.LowestLandauLevel

/-!
# The lowest Landau level, the upper critical field and the parameter κ

In a uniform field `B` the kinetic energy of every compactly supported order parameter is at least
`ħ|q||B|/(2m) ∫|ψ|²`, the energy of the lowest Landau level; this follows from the commutator of
two components of the kinetic momentum. Hence the normal state is stable for
`|B| ≥ H_c2 = 2m|α|/(ħ|q|)`: the part of the free energy that depends on `ψ` is nonnegative and
vanishes only for `ψ = 0`. Below `H_c2` it is unstable. With `λ` and `ξ` the penetration depth and
the coherence length, `κ = λ/ξ` and `H_c2 = √2 κ H_c`, so `H_c2 > H_c` exactly for `κ > 1/√2`.

## Physical assumptions
- The free energy of the theory (`Basic.lean`). Stability means that the free energy at the given
  vector potential is larger than that of the normal state.

Not covered: the state below `H_c2` (the vortex lattice), the lower critical field, surface
superconductivity, and variations of the vector potential in the stability statement: the field is
held uniform, so this is not the full statement that the normal state is a local or global minimum
of the free energy in `(ψ, A)`. The instability is proved for a
field along the third axis in the symmetric gauge; other directions are related by rotations, which
are not treated.

## Main results
- `le_integral_kineticEnergy`: `ħ|q||B| ∫|ψ|² ≤ ∫|Πψ|²` (in `CriticalField/LowestLandauLevel.lean`)
- `normal_state_stable` (in the same file)
- `exists_lower_than_normal_state`
- `upperCriticalField_eq`: `H_c2 = √2 κ H_c`, `criticalField_lt_upperCriticalField_iff`

## Files
`CriticalField/LowestLandauLevel.lean` has the lowest Landau level and the upper critical field;
this file has the instability below it and the two types of superconductors.

## References
- M. Tinkham, *Introduction to Superconductivity*, ch. 4 and 5
- E. M. Lifshitz, L. P. Pitaevskii, *Statistical Physics*, Part 2, ch. V
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff ComplexConjugate

namespace PhysicsMath.CondensedMatter.Superconductivity

variable {M : Material} {ψ : Space → ℂ} {A : Space → Space} {B : Space}

/-! ### Instability below the upper critical field -/

/-- The symmetric gauge `(-B x₁/2, B x₀/2, 0)` of a uniform field `B` along the third axis. -/
noncomputable def symmetricPotential (B : ℝ) (x : Space) : Space :=
  ![-(B / 2) * x 1, B / 2 * x 0, 0]

theorem contDiff_symmetricPotential {n : ℕ∞ω} (B : ℝ) : ContDiff ℝ n (symmetricPotential B) := by
  have h : ∀ i : Fin 3, ContDiff ℝ n fun x : Space => x i := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.mul (h 1)
  · exact contDiff_const.mul (h 0)
  · exact contDiff_const

theorem curl_symmetricPotential (B : ℝ) (x : Space) :
    curl (symmetricPotential B) x = ![0, 0, B] := by
  have hd : ∀ (c : ℝ) (i k : Fin 3), partialDeriv i (fun z : Space => c * z k) x
      = if k = i then c else 0 := by
    intro c i k
    have h : HasFDerivAt (fun z : Space => c * z k)
        (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).hasFDerivAt.const_mul c
    simp [partialDeriv, h.fderiv, Pi.single_apply]
  funext i
  fin_cases i <;> simp only [curl, symmetricPotential, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, hd, partialDeriv_const, Fin.reduceEq, ↓reduceIte, sub_self]
  ring

/-! #### Trial functions that are products of functions of one coordinate -/

/-- The product `f(x₀) g(x₁) h(x₂)`. -/
private def productFunction (f g h : ℝ → ℝ) (x : Space) : ℝ := f (x 0) * g (x 1) * h (x 2)

private theorem integral_productFunction (f g h : ℝ → ℝ) :
    ∫ x, productFunction f g h x = (∫ t, f t) * (∫ t, g t) * ∫ t, h t := by
  have e := integral_fin_nat_prod_volume_eq_prod (𝕜 := ℝ) (n := 3) (E := fun _ => ℝ)
    ![f, g, h]
  simpa [Fin.prod_univ_three, productFunction] using e

private theorem integrable_productFunction {f g h : ℝ → ℝ} (hf : Integrable f)
    (hg : Integrable g) (hh : Integrable h) : Integrable (productFunction f g h) := by
  have e := Integrable.fin_nat_prod (n := 3) (E := fun _ => ℝ) (𝕜 := ℝ)
    (f := ![f, g, h]) (μ := fun _ => volume) (fun i => by
      fin_cases i
      exacts [hf, hg, hh])
  rw [← volume_pi] at e
  unfold productFunction
  simpa [Fin.prod_univ_three] using e

private theorem contDiff_productFunction {n : ℕ∞ω} {f g h : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) (hh : ContDiff ℝ n h) : ContDiff ℝ n (productFunction f g h) := by
  have hproj : ∀ i : Fin 3, ContDiff ℝ n fun x : Space => x i := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff
  exact ((hf.comp (hproj 0)).mul (hg.comp (hproj 1))).mul (hh.comp (hproj 2))

private theorem hasCompactSupport_productFunction {f g h : ℝ → ℝ} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) (hh : HasCompactSupport h) :
    HasCompactSupport (productFunction f g h) := by
  have hu : ∀ i : Fin 3, HasCompactSupport (![f, g, h] i) := fun i => by
    fin_cases i
    exacts [hf, hg, hh]
  refine HasCompactSupport.intro (isCompact_univ_pi fun i => (hu i).isCompact) fun x hx => ?_
  simp only [Set.mem_univ_pi, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  have h0 := image_eq_zero_of_notMem_tsupport hi
  fin_cases i <;> simp at h0 <;> simp [productFunction, h0]

private theorem partialDeriv_ofReal_productFunction {f g h : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (x : Space) (i : Fin 3) :
    partialDeriv i (fun y => (productFunction f g h y : ℂ)) x
      = ((![productFunction (deriv f) g h x, productFunction f (deriv g) h x,
          productFunction f g (deriv h) x] i : ℝ) : ℂ) := by
  have hd : ∀ (u : ℝ → ℝ), Differentiable ℝ u → ∀ k : Fin 3,
      HasFDerivAt (fun y : Space => u (y k))
        (deriv u (x k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) x :=
    fun u hu k => (hu (x k)).hasDerivAt.comp_hasFDerivAt x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).hasFDerivAt
  have hψd := Complex.ofRealCLM.hasFDerivAt.comp x (((hd f hf 0).mul (hd g hg 1)).mul (hd h hh 2))
  have he : (fun y => (productFunction f g h y : ℂ))
      = Complex.ofRealCLM ∘ ((fun y : Space => f (y 0))
        * (fun y => g (y 1)) * fun y => h (y 2)) := by
    funext y
    simp only [productFunction, Function.comp_apply, Pi.mul_apply, Complex.ofRealCLM_apply]
  rw [partialDeriv, he, hψd.fderiv]
  fin_cases i <;> simp [productFunction, mul_comm]

/-- The kinetic energy density of a real order parameter. -/
private theorem norm_sq_kineticMomentum_ofReal {w : Space → ℝ} {i : Fin 3} {x : Space} {d : ℝ}
    (hd : partialDeriv i (fun y => (w y : ℂ)) x = d) :
    ‖kineticMomentum M A (fun y => (w y : ℂ)) i x‖ ^ 2
      = M.ħ ^ 2 * d ^ 2 + (M.q * A x i) ^ 2 * w x ^ 2 := by
  simp only [kineticMomentum, hd, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem integrable_sq_moments {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hus : HasCompactSupport u) : (Integrable fun t => u t ^ 2) ∧
      (Integrable fun t => deriv u t ^ 2) ∧ Integrable fun t => t ^ 2 * u t ^ 2 := by
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hsq : ∀ v : ℝ → ℝ, HasCompactSupport v → HasCompactSupport fun t => v t ^ 2 :=
    fun v hv => hv.comp_left (g := fun t : ℝ => t ^ 2) (zero_pow two_ne_zero)
  exact ⟨(hu.continuous.pow 2).integrable_of_hasCompactSupport (hsq _ hus),
    ((hu.continuous_deriv h1).pow 2).integrable_of_hasCompactSupport (hsq _ hus.deriv),
    ((continuous_id.pow 2).mul (hu.continuous.pow 2)).integrable_of_hasCompactSupport
      (hsq _ hus).mul_left⟩

/-- The kinetic energy of a product in the symmetric gauge, through integrals over one
coordinate. Here `c` is `|qB|/(2ħ)`. -/
private theorem integral_kineticEnergy_productFunction {B c : ℝ}
    (hc : M.ħ ^ 2 * c ^ 2 = (M.q * (B / 2)) ^ 2) {f g h : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfs : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (hgs : HasCompactSupport g)
    (hh : ContDiff ℝ ∞ h) (hhs : HasCompactSupport h) :
    ∫ x, ∑ i, ‖kineticMomentum M (symmetricPotential B)
        (fun y => (productFunction f g h y : ℂ)) i x‖ ^ 2
      = M.ħ ^ 2 * (((∫ t, deriv f t ^ 2) + c ^ 2 * ∫ t, t ^ 2 * f t ^ 2)
            * (∫ t, g t ^ 2) * (∫ t, h t ^ 2)
          + (∫ t, f t ^ 2) * ((∫ t, deriv g t ^ 2) + c ^ 2 * ∫ t, t ^ 2 * g t ^ 2)
            * (∫ t, h t ^ 2)
          + (∫ t, f t ^ 2) * (∫ t, g t ^ 2) * ∫ t, deriv h t ^ 2) := by
  have h0ne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hK : ∀ x, ∑ i, ‖kineticMomentum M (symmetricPotential B)
        (fun y => (productFunction f g h y : ℂ)) i x‖ ^ 2
      = M.ħ ^ 2 * ((productFunction (fun t => deriv f t ^ 2) (fun t => g t ^ 2)
              (fun t => h t ^ 2) x
            + productFunction (fun t => f t ^ 2) (fun t => deriv g t ^ 2) (fun t => h t ^ 2) x
            + productFunction (fun t => f t ^ 2) (fun t => g t ^ 2) (fun t => deriv h t ^ 2) x)
          + c ^ 2 * (productFunction (fun t => t ^ 2 * f t ^ 2) (fun t => g t ^ 2)
              (fun t => h t ^ 2) x
            + productFunction (fun t => f t ^ 2) (fun t => t ^ 2 * g t ^ 2)
              (fun t => h t ^ 2) x)) := by
    intro x
    have hd := partialDeriv_ofReal_productFunction (hf.differentiable h0ne)
      (hg.differentiable h0ne) (hh.differentiable h0ne) x
    rw [Fin.sum_univ_three, norm_sq_kineticMomentum_ofReal (hd 0),
      norm_sq_kineticMomentum_ofReal (hd 1), norm_sq_kineticMomentum_ofReal (hd 2)]
    simp only [symmetricPotential, productFunction, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination (-(x 0 ^ 2 + x 1 ^ 2) * (f (x 0) * g (x 1) * h (x 2)) ^ 2) * hc
  obtain ⟨If, IDf, IQf⟩ := integrable_sq_moments hf hfs
  obtain ⟨Ig, IDg, IQg⟩ := integrable_sq_moments hg hgs
  obtain ⟨Ih, IDh, -⟩ := integrable_sq_moments hh hhs
  have J1 := integrable_productFunction IDf Ig Ih
  have J2 := integrable_productFunction If IDg Ih
  have J3 := integrable_productFunction If Ig IDh
  have J4 := integrable_productFunction IQf Ig Ih
  have J5 := integrable_productFunction If IQg Ih
  have J12 := J1.fun_add J2
  have J123 := J12.fun_add J3
  have J45 := J4.fun_add J5
  have J45' := J45.const_mul (c ^ 2)
  simp only [hK]
  rw [integral_const_mul, integral_add J123 J45', integral_add J12 J3, integral_add J1 J2,
    integral_const_mul, integral_add J4 J5]
  simp only [integral_productFunction]
  ring

/-- There is a smooth compactly supported order parameter whose kinetic energy per `∫|ψ|²` is as
close to the lowest Landau level as one likes. -/
theorem exists_kineticEnergy_le (M : Material) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Space → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ 0 < ∫ x, ‖ψ x‖ ^ 2 ∧
      ∫ x, ∑ i, ‖kineticMomentum M (symmetricPotential B) ψ i x‖ ^ 2
        ≤ (M.ħ * |M.q| * |B| + ε) * ∫ x, ‖ψ x‖ ^ 2 := by
  set c : ℝ := |M.q * B| / (2 * M.ħ) with hc
  have hħ := M.ħ_pos.ne'
  have hc0 : 0 ≤ c := by
    have := M.ħ_pos
    positivity
  set δ : ℝ := ε / (3 * M.ħ ^ 2) with hδ
  have hδ0 : 0 < δ := div_pos hε (mul_pos three_pos (pow_pos M.ħ_pos 2))
  obtain ⟨f, hf, hfs, hfn, hfe⟩ := exists_oscillator_trial hc0 hδ0
  obtain ⟨g, hg, hgs, hgn, hge⟩ := exists_oscillator_trial (le_refl (0 : ℝ)) hδ0
  replace hge : ∫ t, deriv g t ^ 2 ≤ δ * ∫ t, g t ^ 2 := by simpa using hge
  set ψ : Space → ℂ := fun x => (productFunction f f g x : ℂ) with hψ
  have hnorm : ∫ x, ‖ψ x‖ ^ 2 = (∫ t, f t ^ 2) * (∫ t, f t ^ 2) * ∫ t, g t ^ 2 := by
    rw [← integral_productFunction (fun t => f t ^ 2) (fun t => f t ^ 2) (fun t => g t ^ 2)]
    congr 1
    funext x
    simp only [hψ, productFunction, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  refine ⟨ψ, Complex.ofRealCLM.contDiff.comp (contDiff_productFunction hf hf hg),
    (hasCompactSupport_productFunction hfs hfs hgs).comp_left (g := Complex.ofReal)
      Complex.ofReal_zero, ?_, ?_⟩
  · rw [hnorm]
    exact mul_pos (mul_pos hfn hfn) hgn
  have hcc : M.ħ ^ 2 * c ^ 2 = (M.q * (B / 2)) ^ 2 := by
    rw [hc, div_pow, sq_abs]
    field_simp
  rw [hψ, integral_kineticEnergy_productFunction hcc hf hfs hf hfs hg hgs, ← hψ, hnorm]
  set N := ∫ t, f t ^ 2
  set L := ∫ t, g t ^ 2
  have s0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfe hfn.le) hgn.le
  have s1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfe hfn.le) hgn.le
  have s2 := mul_le_mul_of_nonneg_left hge (mul_nonneg hfn.le hfn.le)
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add s0 s1) s2)
    (sq_nonneg M.ħ)).trans_eq ?_
  have h2c : M.ħ ^ 2 * (2 * c) = M.ħ * |M.q| * |B| := by
    rw [hc, abs_mul]
    field_simp
  have h3d : M.ħ ^ 2 * (3 * δ) = ε := by
    rw [hδ]
    field_simp
  rw [← h2c, ← h3d]
  ring

/-- **The normal state is unstable below `H_c2`**: for `α < 0` and a uniform field with
`|B| < H_c2` there is a smooth compactly supported `ψ` whose free energy is lower than that of the
normal state. -/
theorem exists_lower_than_normal_state (hα : M.α < 0) {B : ℝ} (h : |B| < upperCriticalField M) :
    ∃ ψ : Space → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      orderEnergy M ψ (symmetricPotential B) < 0 := by
  have hm := M.m_pos
  have hβ := M.β_pos
  have hc : 0 < M.ħ * |M.q| := mul_pos M.ħ_pos (abs_pos.2 M.q_ne_zero)
  have hgap : M.ħ * |M.q| * |B| < 2 * M.m * (-M.α) := by
    rw [upperCriticalField, abs_of_neg hα, lt_div_iff₀ hc] at h
    linarith
  set ε : ℝ := (2 * M.m * (-M.α) - M.ħ * |M.q| * |B|) / 2 with hε
  have hε0 : 0 < ε := half_pos (sub_pos.2 hgap)
  obtain ⟨φ, hφ, hφs, hφn, hφe⟩ := exists_kineticEnergy_le M B hε0
  set A : Space → Space := symmetricPotential B with hA
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hA1 : ContDiff ℝ 1 A := contDiff_symmetricPotential B
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le h1
  have hP : ∀ i, Continuous (kineticMomentum M A φ i) := fun i =>
    (contDiff_kineticMomentum (n := 0) (hA1.of_le zero_le_one) (by simpa using hφ1) i).continuous
  set N : ℝ := ∫ x, ‖φ x‖ ^ 2 with hN
  set F : ℝ := ∫ x, ‖φ x‖ ^ 4 with hF
  set K : ℝ := ∫ x, ∑ i, ‖kineticMomentum M A φ i x‖ ^ 2 with hK
  have hI2 : Integrable fun x => ‖φ x‖ ^ 2 := integrable_norm_pow hφ.continuous hφs two_ne_zero
  have hI4 : Integrable fun x => ‖φ x‖ ^ 4 := integrable_norm_pow hφ.continuous hφs four_ne_zero
  have hIK : Integrable fun x => ∑ i, ‖kineticMomentum M A φ i x‖ ^ 2 :=
    integrable_finsetSum _ fun i _ => integrable_norm_pow (hP i)
      (hasCompactSupport_kineticMomentum hφs i) two_ne_zero
  -- the energy of `t φ`
  have hE : ∀ t : ℝ, orderEnergy M (fun x => (t : ℂ) * φ x) A
      = t ^ 2 * (M.α * N + K / (2 * M.m)) + t ^ 4 * (M.β / 2 * F) := by
    intro t
    have hk : ∀ i x, kineticMomentum M A (fun x => (t : ℂ) * φ x) i x
        = (t : ℂ) * kineticMomentum M A φ i x := by
      intro i x
      have hd : partialDeriv i (fun x => (t : ℂ) * φ x) x = (t : ℂ) * partialDeriv i φ x := by
        have h := ((hφ1.differentiable one_ne_zero x).hasFDerivAt).const_mul (t : ℂ)
        simp only [partialDeriv, h.fderiv, _root_.smul_apply, smul_eq_mul]
      rw [kineticMomentum, kineticMomentum, hd]
      ring
    have hn : ∀ z : ℂ, ‖(t : ℂ) * z‖ ^ 2 = t ^ 2 * ‖z‖ ^ 2 := fun z => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have h4 : ∀ z : ℂ, ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := fun z => by ring
    have hfun : (fun x => bulkFreeEnergy M.α M.β ((t : ℂ) * φ x)
          + (∑ i, ‖kineticMomentum M A (fun x => (t : ℂ) * φ x) i x‖ ^ 2) / (2 * M.m))
        = fun x => (t ^ 2 * M.α) * ‖φ x‖ ^ 2 + (t ^ 4 * (M.β / 2)) * ‖φ x‖ ^ 4
          + (t ^ 2 / (2 * M.m)) * ∑ i, ‖kineticMomentum M A φ i x‖ ^ 2 := by
      funext x
      simp only [bulkFreeEnergy, hk, h4, hn, ← Finset.mul_sum]
      ring
    have J1 := hI2.const_mul (t ^ 2 * M.α)
    have J2 := hI4.const_mul (t ^ 4 * (M.β / 2))
    have J12 : Integrable fun x =>
        (t ^ 2 * M.α) * ‖φ x‖ ^ 2 + (t ^ 4 * (M.β / 2)) * ‖φ x‖ ^ 4 := J1.add J2
    have J3 := hIK.const_mul (t ^ 2 / (2 * M.m))
    rw [orderEnergy, hfun, integral_add J12 J3, integral_add J1 J2, integral_const_mul,
      integral_const_mul, integral_const_mul]
    ring
  have hneg : M.α * N + K / (2 * M.m) < 0 := by
    have h2 : M.ħ * |M.q| * |B| + ε < 2 * M.m * (-M.α) := by
      rw [hε]
      linarith
    have h3 : K < 2 * M.m * (-M.α) * N := hφe.trans_lt (mul_lt_mul_of_pos_right h2 hφn)
    have h4 : K / (2 * M.m) < -M.α * N := by
      rw [div_lt_iff₀ (mul_pos two_pos hm)]
      linarith
    linarith
  have hF0 : 0 ≤ F := integral_nonneg fun x => by positivity
  set a : ℝ := -(M.α * N + K / (2 * M.m)) with ha
  set b : ℝ := M.β / 2 * F with hb
  have ha0 : 0 < a := by rw [ha]; linarith
  have hb0 : 0 ≤ b := mul_nonneg (div_nonneg hβ.le zero_le_two) hF0
  set t : ℝ := min 1 (a / (2 * (b + 1))) with ht
  have ht0 : 0 < t := lt_min one_pos (div_pos ha0 (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htb : t ^ 2 * b < a := by
    have h1 : t ^ 2 ≤ a / (2 * (b + 1)) := by
      rw [sq]
      exact (mul_le_of_le_one_left ht0.le ht1).trans (min_le_right _ _)
    refine (mul_le_mul_of_nonneg_right h1 hb0).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    exact mul_lt_mul_of_pos_left (by linarith) ha0
  refine ⟨fun x => (t : ℂ) * φ x, contDiff_const.mul hφ, hφs.mul_left, ?_⟩
  rw [hE t]
  have h : t ^ 2 * (M.α * N + K / (2 * M.m)) + t ^ 4 * b = t ^ 2 * (t ^ 2 * b - a) := by
    rw [ha]
    ring
  rw [h]
  exact mul_neg_of_pos_of_neg (pow_pos ht0 2) (sub_neg.2 htb)

/-! ### The Ginzburg–Landau parameter -/

/-- The coherence length `ξ = √(ħ²/(2m|α|))`. -/
noncomputable def coherenceLength (M : Material) : ℝ :=
  √(M.ħ ^ 2 / (2 * M.m * |M.α|))

/-- The Ginzburg–Landau parameter `κ = λ/ξ`, with `λ` taken at the density `|α|/β` of the
homogeneous condensate. -/
noncomputable def ginzburgLandauParameter (M : Material) : ℝ :=
  londonDepth M (|M.α| / M.β) / coherenceLength M

theorem ginzburgLandauParameter_eq (hα : M.α ≠ 0) :
    ginzburgLandauParameter M = √2 * M.m * √M.β / (|M.q| * M.ħ) := by
  have hm := M.m_pos
  have hβ := M.β_pos
  have hħ := M.ħ_pos
  have hq := M.q_ne_zero
  have ha : 0 < |M.α| := abs_pos.2 hα
  have h : M.m / (M.q ^ 2 * (|M.α| / M.β)) / (M.ħ ^ 2 / (2 * M.m * |M.α|))
      = (√2 * M.m * √M.β / (|M.q| * M.ħ)) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hβ.le, sq_abs]
    field_simp
  rw [ginzburgLandauParameter, londonDepth, coherenceLength,
    ← Real.sqrt_div (by positivity), h, Real.sqrt_sq (by positivity)]

/-- **`H_c2 = √2 κ H_c`.** -/
theorem upperCriticalField_eq (hα : M.α ≠ 0) :
    upperCriticalField M = √2 * ginzburgLandauParameter M * criticalField M := by
  have hβ := Real.sqrt_ne_zero'.2 M.β_pos
  have hħ := M.ħ_pos.ne'
  have hq : |M.q| ≠ 0 := abs_ne_zero.2 M.q_ne_zero
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [upperCriticalField, ginzburgLandauParameter_eq hα, criticalField]
  field_simp
  rw [h2]
  ring

/-- `H_c2 > H_c` exactly for `κ > 1/√2`, the superconductors of the second type. -/
theorem criticalField_lt_upperCriticalField_iff (hα : M.α ≠ 0) :
    criticalField M < upperCriticalField M ↔ 1 / √2 < ginzburgLandauParameter M := by
  have hH : 0 < criticalField M := div_pos (abs_pos.2 hα) (Real.sqrt_pos.2 M.β_pos)
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  rw [upperCriticalField_eq hα, lt_mul_iff_one_lt_left hH, div_lt_iff₀ h2, mul_comm]

end PhysicsMath.CondensedMatter.Superconductivity
