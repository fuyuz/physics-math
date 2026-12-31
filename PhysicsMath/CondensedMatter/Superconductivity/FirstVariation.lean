module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.CondensedMatter.Superconductivity.Postulates
public import PhysicsMath.CondensedMatter.Superconductivity.VectorCalculus
public import PhysicsMath.Mathematics.ComplexFields

/-!
# The first variation of the Ginzburg–Landau free energy

For a variation `ψ + ε η`, `A + ε a` with `η`, `a` of compact support, the change of the free
energy density is a polynomial of degree four in `ε`, so the derivative at `ε = 0` is the integral
of its linear coefficient. Integration by parts turns it into
`∫ (2 Re(η̄ G) + a·(∇×(∇×A) - j)) d³x`, where `G = αψ + β|ψ|²ψ + Π²ψ/(2m)`.

## Main results
- `integral_conj_kineticMomentum_mul`: the kinetic momentum is symmetric
- `hasDerivAt_freeEnergy_variation`: the first variation

## References
- M. Tinkham, *Introduction to Superconductivity*, ch. 4
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff ComplexConjugate

namespace PhysicsMath.CondensedMatter.Superconductivity

variable {M : Material} {ψ : Space → ℂ} {A : Space → Space} {η φ χ : Space → ℂ} {a : Space → Space}

theorem hasCompactSupport_kineticMomentum (hφ : HasCompactSupport φ) (i : Fin 3) :
    HasCompactSupport (kineticMomentum M A φ i) :=
  ((hasCompactSupport_partialDeriv hφ).mul_left (f := fun _ => -(Complex.I * M.ħ))).sub
    (hφ.mul_left (f := fun x => ((M.q * A x i : ℝ) : ℂ)))

/-- The kinetic momentum is symmetric: `∫ (Π_i φ)‾ χ = ∫ φ̄ Π_i χ` if `φ` has compact support. -/
theorem integral_conj_kineticMomentum_mul (hA : ContDiff ℝ 1 A) (hφ : ContDiff ℝ 1 φ)
    (hφs : HasCompactSupport φ) (hχ : ContDiff ℝ 1 χ) (i : Fin 3) :
    ∫ x, conj (kineticMomentum M A φ i x) * χ x
      = ∫ x, conj (φ x) * kineticMomentum M A χ i x := by
  set c : ℂ := Complex.I * M.ħ with hc
  set V : Space → ℂ := fun x => ((M.q * A x i : ℝ) : ℂ) with hV
  have hVc : Continuous V :=
    Complex.continuous_ofReal.comp (continuous_const.mul (contDiff_pi.1 hA i).continuous)
  have hcφ : ContDiff ℝ 1 fun x => conj (φ x) := Complex.conjCLE.contDiff.comp hφ
  have hcs := hasCompactSupport_conj hφs
  have I1 : Integrable fun x => partialDeriv i (fun y => conj (φ y)) x * χ x :=
    ((continuous_partialDeriv hcφ).mul hχ.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv hcs).mul_right
  have I2 : Integrable fun x => conj (φ x) * partialDeriv i χ x :=
    (hcφ.continuous.mul (continuous_partialDeriv hχ)).integrable_of_hasCompactSupport hcs.mul_right
  have I3 : Integrable fun x => V x * (conj (φ x) * χ x) :=
    (hVc.mul (hcφ.continuous.mul hχ.continuous)).integrable_of_hasCompactSupport
      (hcs.mul_right.mul_left)
  have hL : (fun x => conj (kineticMomentum M A φ i x) * χ x) = fun x =>
      c * (partialDeriv i (fun y => conj (φ y)) x * χ x) - V x * (conj (φ x) * χ x) := by
    funext x
    rw [partialDeriv_conj (hφ.differentiable one_ne_zero x)]
    simp only [kineticMomentum, hc, hV, map_sub, map_neg, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  have hR : (fun x => conj (φ x) * kineticMomentum M A χ i x) = fun x =>
      (-c) * (conj (φ x) * partialDeriv i χ x) - V x * (conj (φ x) * χ x) := by
    funext x
    simp only [kineticMomentum, hc, hV]
    ring
  rw [hL, hR, integral_sub (I1.const_mul c) I3, integral_sub (I2.const_mul (-c)) I3,
    integral_const_mul, integral_const_mul,
    integral_partialDeriv_mul_complex hcφ hcs hχ i]
  ring

/-- `∫ Re((Π_i ψ)‾ Π_i η) = ∫ Re(η̄ Π_i Π_i ψ)`. -/
theorem integral_reInner_kineticMomentum (hA : ContDiff ℝ 1 A) (hψ : ContDiff ℝ 2 ψ)
    (hη : ContDiff ℝ 1 η) (hηs : HasCompactSupport η) (i : Fin 3) :
    ∫ x, reInner (kineticMomentum M A ψ i x) (kineticMomentum M A η i x)
      = ∫ x, reInner (η x) (kineticMomentum M A (kineticMomentum M A ψ i) i x) := by
  have hP : ContDiff ℝ 1 (kineticMomentum M A ψ i) :=
    contDiff_kineticMomentum hA (by norm_num [hψ]) i
  have hQ : Continuous (kineticMomentum M A η i) :=
    (contDiff_kineticMomentum (n := 0) (hA.of_le zero_le_one) (by simpa using hη) i).continuous
  have hPP : Continuous (kineticMomentum M A (kineticMomentum M A ψ i) i) :=
    (contDiff_kineticMomentum (n := 0) (hA.of_le zero_le_one) (by simpa using hP) i).continuous
  have I1 : Integrable fun x => conj (kineticMomentum M A η i x) * kineticMomentum M A ψ i x :=
    ((Complex.continuous_conj.comp hQ).mul hP.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_conj (hasCompactSupport_kineticMomentum hηs i)).mul_right
  have I2 : Integrable fun x =>
      conj (η x) * kineticMomentum M A (kineticMomentum M A ψ i) i x :=
    ((Complex.continuous_conj.comp hη.continuous).mul hPP).integrable_of_hasCompactSupport
      (hasCompactSupport_conj hηs).mul_right
  have h := congrArg Complex.re (integral_conj_kineticMomentum_mul (M := M) hA hη hηs hP i)
  have h1 := integral_re I1
  have h2 := integral_re I2
  simp only [RCLike.re_to_complex] at h1 h2
  rw [← h1, ← h2] at h
  simp only [reInner_comm (kineticMomentum M A ψ i _)]
  simpa only [reInner] using h

section Expansion

variable (M ψ A η a)

/-- The linear change `Π_i η - q a_i ψ` of the kinetic momentum. -/
noncomputable def momentumVariation (i : Fin 3) (x : Space) : ℂ :=
  kineticMomentum M A η i x - (M.q * a x i : ℝ) * ψ x

/-- The coefficient of `ε` in the change of the free energy density. -/
noncomputable def variation₁ (x : Space) : ℝ :=
  M.α * (2 * reInner (ψ x) (η x)) + M.β * ‖ψ x‖ ^ 2 * (2 * reInner (ψ x) (η x))
    + (∑ i, 2 * reInner (kineticMomentum M A ψ i x) (momentumVariation M ψ A η a i x))
      / (2 * M.m)
    + ∑ i, curl A x i * curl a x i

/-- The coefficient of `ε²` in the change of the free energy density. -/
noncomputable def variation₂ (x : Space) : ℝ :=
  M.α * ‖η x‖ ^ 2
    + M.β / 2 * ((2 * reInner (ψ x) (η x)) ^ 2 + 2 * ‖ψ x‖ ^ 2 * ‖η x‖ ^ 2)
    + (∑ i, (‖momentumVariation M ψ A η a i x‖ ^ 2
        + 2 * reInner (kineticMomentum M A ψ i x) (-((M.q * a x i : ℝ) * η x)))) / (2 * M.m)
    + (∑ i, curl a x i ^ 2) / 2

/-- The coefficient of `ε³` in the change of the free energy density. -/
noncomputable def variation₃ (x : Space) : ℝ :=
  M.β * (2 * reInner (ψ x) (η x)) * ‖η x‖ ^ 2
    + (∑ i, 2 * reInner (momentumVariation M ψ A η a i x) (-((M.q * a x i : ℝ) * η x)))
      / (2 * M.m)

/-- The coefficient of `ε⁴` in the change of the free energy density. -/
noncomputable def variation₄ (x : Space) : ℝ :=
  M.β / 2 * ‖η x‖ ^ 4 + (∑ i, ‖-((M.q * a x i : ℝ) * η x)‖ ^ 2) / (2 * M.m)

end Expansion

theorem kineticMomentum_add_smul (hψ : Differentiable ℝ ψ) (hη : Differentiable ℝ η) (ε : ℝ)
    (i : Fin 3) (x : Space) :
    kineticMomentum M (A + ε • a) (ψ + ε • η) i x
      = kineticMomentum M A ψ i x + ε • momentumVariation M ψ A η a i x
        + ε ^ 2 • -((M.q * a x i : ℝ) * η x) := by
  have h : partialDeriv i (ψ + ε • η) x = partialDeriv i ψ x + ε • partialDeriv i η x := by
    simp only [partialDeriv, fderiv_add (hψ x) ((hη x).const_smul ε), fderiv_const_smul (hη x),
      _root_.add_apply, _root_.smul_apply]
  simp only [momentumVariation, kineticMomentum, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul]
  push_cast
  ring

/-- The change of the free energy density is a polynomial in `ε`. -/
theorem freeEnergyDensity_add_smul_sub (hψ : Differentiable ℝ ψ) (hη : Differentiable ℝ η)
    (hA : Differentiable ℝ A) (ha : Differentiable ℝ a) (ε : ℝ) (x : Space) :
    freeEnergyDensity M (ψ + ε • η) (A + ε • a) x - freeEnergyDensity M ψ A x
      = ε * variation₁ M ψ A η a x + ε ^ 2 * variation₂ M ψ A η a x
        + ε ^ 3 * variation₃ M ψ A η a x + ε ^ 4 * variation₄ M η a x := by
  have hn : ‖(ψ + ε • η) x‖ ^ 2
      = ‖ψ x‖ ^ 2 + ε * (2 * reInner (ψ x) (η x)) + ε ^ 2 * ‖η x‖ ^ 2 := by
    rw [Pi.add_apply, Pi.smul_apply, sq_norm_add_smul]
  have h4 : ∀ z : ℂ, ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := fun z => by ring
  simp only [freeEnergyDensity, variation₁, variation₂, variation₃, variation₄, h4, hn,
    kineticMomentum_add_smul hψ hη, sq_norm_add_smul_add_smul, curl_add_const_mul hA ha,
    Fin.sum_univ_three]
  ring

/-- Outside the supports of the test functions they vanish together with their derivatives. -/
private theorem vanishes_of_notMem_tsupport (M : Material) (A : Space → Space) {x : Space}
    (hx : x ∉ tsupport η ∪ tsupport a) :
    η x = 0 ∧ (∀ i, a x i = 0) ∧ (∀ i, kineticMomentum M A η i x = 0)
      ∧ ∀ i, curl a x i = 0 := by
  rw [Set.mem_union, not_or] at hx
  have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx.1
  have ha0 : a x = 0 := image_eq_zero_of_notMem_tsupport hx.2
  have hdη : ∀ i, partialDeriv i η x = 0 := fun i => by
    simp [partialDeriv, fderiv_of_notMem_tsupport ℝ hx.1]
  have hda : ∀ i k : Fin 3, partialDeriv i (fun z => a z k) x = 0 := fun i k => by
    have h : (fun z => a z k) =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds hx.2] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, Pi.zero_apply]
    rw [partialDeriv_congr_of_eventuallyEq h, partialDeriv_const]
  refine ⟨hη0, fun i => by rw [ha0, Pi.zero_apply], fun i => ?_, fun i => ?_⟩
  · simp [kineticMomentum, hη0, hdη]
  · fin_cases i <;> simp [curl, hda]

/-- The derivative of the change of the free energy at `ε = 0` is the integral of the coefficient
of `ε` in the change of the density. -/
private theorem hasDerivAt_integral_variation (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 2 A)
    (hη : ContDiff ℝ 1 η) (hηs : HasCompactSupport η) (ha : ContDiff ℝ 1 a)
    (has : HasCompactSupport a) :
    HasDerivAt (fun ε : ℝ =>
        ∫ x, (freeEnergyDensity M (ψ + ε • η) (A + ε • a) x - freeEnergyDensity M ψ A x))
      (∫ x, variation₁ M ψ A η a x) 0 := by
  have hA1 : ContDiff ℝ 1 A := hA.of_le one_le_two
  have hψc : Continuous ψ := hψ.continuous
  have hηc : Continuous η := hη.continuous
  have hac : ∀ i, Continuous fun x => a x i := fun i => (contDiff_pi.1 ha i).continuous
  have hP : ∀ i, ContDiff ℝ 1 (kineticMomentum M A ψ i) := fun i =>
    contDiff_kineticMomentum hA1 (by norm_num [hψ]) i
  have hPc : ∀ i, Continuous (kineticMomentum M A ψ i) := fun i => (hP i).continuous
  have hηP : ∀ i, Continuous (kineticMomentum M A η i) := fun i =>
    (contDiff_kineticMomentum (n := 0) (hA1.of_le zero_le_one) (by simpa using hη) i).continuous
  have hQc : ∀ i, Continuous (momentumVariation M ψ A η a i) := fun i =>
    (hηP i).sub ((Complex.continuous_ofReal.comp (continuous_const.mul (hac i))).mul hψc)
  have hBc : ∀ i, Continuous fun x => curl A x i := fun i =>
    (continuous_apply i).comp (continuous_curl hA1)
  have hbc : ∀ i, Continuous fun x => curl a x i := fun i =>
    (continuous_apply i).comp (continuous_curl ha)
  have integrable : ∀ {g : Space → ℝ}, Continuous g →
      (∀ x ∉ tsupport η ∪ tsupport a, g x = 0) → Integrable g := fun hg h0 =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.intro (hηs.union has) h0)
  have hz := fun x (hx : x ∉ tsupport η ∪ tsupport a) =>
    vanishes_of_notMem_tsupport M A hx
  have I1 : Integrable (variation₁ M ψ A η a) := by
    refine integrable (by unfold variation₁ reInner; fun_prop) fun x hx => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hz x hx
    simp [variation₁, momentumVariation, reInner, h1, h2, h3, h4]
  have I2 : Integrable (variation₂ M ψ A η a) := by
    refine integrable (by unfold variation₂ reInner; fun_prop) fun x hx => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hz x hx
    simp [variation₂, momentumVariation, reInner, h1, h2, h3, h4]
  have I3 : Integrable (variation₃ M ψ A η a) := by
    refine integrable (by unfold variation₃ reInner; fun_prop) fun x hx => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hz x hx
    simp [variation₃, reInner, h1]
  have I4 : Integrable (variation₄ M η a) := by
    refine integrable (by unfold variation₄; fun_prop) fun x hx => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hz x hx
    simp [variation₄, h1]
  have hfun : (fun ε : ℝ =>
        ∫ x, (freeEnergyDensity M (ψ + ε • η) (A + ε • a) x - freeEnergyDensity M ψ A x))
      = fun ε : ℝ => ε * (∫ x, variation₁ M ψ A η a x) + ε ^ 2 * (∫ x, variation₂ M ψ A η a x)
        + ε ^ 3 * (∫ x, variation₃ M ψ A η a x) + ε ^ 4 * ∫ x, variation₄ M η a x := by
    funext ε
    simp only [freeEnergyDensity_add_smul_sub (hψ.differentiable two_ne_zero)
      (hη.differentiable one_ne_zero) (hA.differentiable two_ne_zero)
      (ha.differentiable one_ne_zero)]
    have J1 := I1.const_mul ε
    have J2 := I2.const_mul (ε ^ 2)
    have J3 := I3.const_mul (ε ^ 3)
    have J4 := I4.const_mul (ε ^ 4)
    have J12 : Integrable fun x =>
        ε * variation₁ M ψ A η a x + ε ^ 2 * variation₂ M ψ A η a x := J1.add J2
    have J123 : Integrable fun x => ε * variation₁ M ψ A η a x
        + ε ^ 2 * variation₂ M ψ A η a x + ε ^ 3 * variation₃ M ψ A η a x := J12.add J3
    rw [integral_add J123 J4, integral_add J12 J3, integral_add J1 J2]
    simp only [integral_const_mul]
  rw [hfun]
  have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (∫ x, variation₁ M ψ A η a x)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ x, variation₂ M ψ A η a x))).add
    ((hasDerivAt_pow 3 (0 : ℝ)).mul_const (∫ x, variation₃ M ψ A η a x))).add
    ((hasDerivAt_pow 4 (0 : ℝ)).mul_const (∫ x, variation₄ M η a x))
  exact h.congr_deriv (by simp)

/-- The coefficient of `ε` as the sum of the local, the kinetic, the current and the field
part. -/
private theorem variation₁_eq (M : Material) (ψ : Space → ℂ) (A : Space → Space) (η : Space → ℂ)
    (a : Space → Space) (x : Space) :
    variation₁ M ψ A η a x
      = (M.α + M.β * ‖ψ x‖ ^ 2) * (2 * reInner (ψ x) (η x))
        + (∑ i, reInner (kineticMomentum M A ψ i x) (kineticMomentum M A η i x)) / M.m
        - (∑ i, a x i * supercurrent M ψ A x i) + ∑ i, curl A x i * curl a x i := by
  have h : ∀ i, reInner (kineticMomentum M A ψ i x) (momentumVariation M ψ A η a i x)
      = reInner (kineticMomentum M A ψ i x) (kineticMomentum M A η i x)
        - a x i * (M.q * (conj (ψ x) * kineticMomentum M A ψ i x).re) := by
    intro i
    simp only [momentumVariation, reInner_eq, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have hm := M.m_pos.ne'
  simp only [variation₁, supercurrent, h, Fin.sum_univ_three]
  field_simp
  ring

/-- `2 Re(η̄ G)` as the sum of the local part and the kinetic part after integration by parts. -/
private theorem two_mul_reInner_glOperator (M : Material) (ψ : Space → ℂ) (A : Space → Space)
    (η : Space → ℂ) (x : Space) :
    2 * reInner (η x) (glOperator M ψ A x)
      = (M.α + M.β * ‖ψ x‖ ^ 2) * (2 * reInner (ψ x) (η x))
        + (∑ i, reInner (η x) (kineticMomentum M A (kineticMomentum M A ψ i) i x)) / M.m := by
  have hm := M.m_pos.ne'
  simp only [glOperator, reInner_eq, Fin.sum_univ_three, Complex.add_re, Complex.add_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  field_simp
  ring

/-- **Integration by parts** in the coefficient of `ε`. -/
private theorem integral_variation₁ (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 2 A)
    (hη : ContDiff ℝ 1 η) (hηs : HasCompactSupport η) (ha : ContDiff ℝ 1 a)
    (has : HasCompactSupport a) :
    ∫ x, variation₁ M ψ A η a x
      = ∫ x, (2 * reInner (η x) (glOperator M ψ A x)
        + ∑ i, a x i * (curl (curl A) x i - supercurrent M ψ A x i)) := by
  have hA1 : ContDiff ℝ 1 A := hA.of_le one_le_two
  have hψc : Continuous ψ := hψ.continuous
  have hηc : Continuous η := hη.continuous
  have hac : ∀ i, Continuous fun x => a x i := fun i => (contDiff_pi.1 ha i).continuous
  have hP : ∀ i, ContDiff ℝ 1 (kineticMomentum M A ψ i) := fun i =>
    contDiff_kineticMomentum hA1 (by norm_num [hψ]) i
  have hPc : ∀ i, Continuous (kineticMomentum M A ψ i) := fun i => (hP i).continuous
  have hηP : ∀ i, Continuous (kineticMomentum M A η i) := fun i =>
    (contDiff_kineticMomentum (n := 0) (hA1.of_le zero_le_one) (by simpa using hη) i).continuous
  have hPPc : ∀ i, Continuous (kineticMomentum M A (kineticMomentum M A ψ i) i) := fun i =>
    (contDiff_kineticMomentum (n := 0) (hA1.of_le zero_le_one) (by simpa using hP i)
      i).continuous
  have hBc : ∀ i, Continuous fun x => curl A x i := fun i =>
    (continuous_apply i).comp (continuous_curl hA1)
  have hbc : ∀ i, Continuous fun x => curl a x i := fun i =>
    (continuous_apply i).comp (continuous_curl ha)
  have integrable : ∀ {g : Space → ℝ}, Continuous g →
      (∀ x ∉ tsupport η ∪ tsupport a, g x = 0) → Integrable g := fun hg h0 =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.intro (hηs.union has) h0)
  have hz := fun x (hx : x ∉ tsupport η ∪ tsupport a) =>
    vanishes_of_notMem_tsupport M A hx
  -- integration by parts
  set local_ : Space → ℝ := fun x => (M.α + M.β * ‖ψ x‖ ^ 2) * (2 * reInner (ψ x) (η x))
    with hlocal
  set T : Fin 3 → Space → ℝ := fun i x =>
    reInner (kineticMomentum M A ψ i x) (kineticMomentum M A η i x) with hT
  set T' : Fin 3 → Space → ℝ := fun i x =>
    reInner (η x) (kineticMomentum M A (kineticMomentum M A ψ i) i x) with hT'
  set J : Space → ℝ := fun x => ∑ i, a x i * supercurrent M ψ A x i with hJ
  set C : Space → ℝ := fun x => ∑ i, a x i * curl (curl A) x i with hC
  have hjc : ∀ i, Continuous fun x => supercurrent M ψ A x i := fun i =>
    (contDiff_pi.1 (contDiff_supercurrent (M := M) hA1 (by norm_num [hψ])) i).continuous
  have hcc : ∀ i, Continuous fun x => curl (curl A) x i := fun i =>
    (continuous_apply i).comp (continuous_curl (contDiff_curl (n := 1) (by norm_num [hA])))
  have Il : Integrable local_ := by
    refine integrable (by simp only [hlocal, reInner]; fun_prop) fun x hx => ?_
    simp [hlocal, reInner, (hz x hx).1]
  have IT : ∀ i, Integrable (T i) := fun i => by
    have := hPc i
    have := hηP i
    refine integrable (by simp only [hT, reInner]; fun_prop) fun x hx => ?_
    simp [hT, reInner, (hz x hx).2.2.1]
  have IT' : ∀ i, Integrable (T' i) := fun i => by
    have := hPPc i
    refine integrable (by simp only [hT', reInner]; fun_prop) fun x hx => ?_
    simp [hT', reInner, (hz x hx).1]
  have IJ : Integrable J := by
    refine integrable (continuous_finsetSum _ fun i _ => (hac i).mul (hjc i)) fun x hx => ?_
    simp [hJ, (hz x hx).2.1]
  have IC : Integrable C := by
    refine integrable (continuous_finsetSum _ fun i _ => (hac i).mul (hcc i)) fun x hx => ?_
    simp [hC, (hz x hx).2.1]
  have IB : Integrable fun x => ∑ i, curl A x i * curl a x i := by
    refine integrable (continuous_finsetSum _ fun i _ => (hBc i).mul (hbc i)) fun x hx => ?_
    simp [(hz x hx).2.2.2]
  have ITs : Integrable fun x => (∑ i, T i x) / M.m :=
    (integrable_finsetSum _ fun i _ => IT i).div_const _
  have ITs' : Integrable fun x => (∑ i, T' i x) / M.m :=
    (integrable_finsetSum _ fun i _ => IT' i).div_const _
  have hL : variation₁ M ψ A η a = fun x =>
      local_ x + (∑ i, T i x) / M.m - J x + ∑ i, curl A x i * curl a x i :=
    funext fun x => variation₁_eq M ψ A η a x
  have hR : (fun x => 2 * reInner (η x) (glOperator M ψ A x)
        + ∑ i, a x i * (curl (curl A) x i - supercurrent M ψ A x i))
      = fun x => local_ x + (∑ i, T' i x) / M.m + (C x - J x) := by
    funext x
    rw [two_mul_reInner_glOperator]
    simp only [hlocal, hT', hC, hJ, mul_sub, Finset.sum_sub_distrib]
  have hTT : ∫ x, (∑ i, T i x) / M.m = ∫ x, (∑ i, T' i x) / M.m := by
    rw [integral_div, integral_div, integral_finsetSum _ fun i _ => IT i,
      integral_finsetSum _ fun i _ => IT' i]
    exact congrArg (· / M.m) (Finset.sum_congr rfl fun i _ =>
      integral_reInner_kineticMomentum hA1 hψ hη hηs i)
  have hBC : ∫ x, (∑ i, curl A x i * curl a x i) = ∫ x, C x :=
    integral_dot_curl (contDiff_curl (n := 1) (by norm_num [hA])) ha has
  have S1 : Integrable fun x => local_ x + (∑ i, T i x) / M.m := Il.add ITs
  have S2 : Integrable fun x => local_ x + (∑ i, T i x) / M.m - J x := S1.sub IJ
  have S3 : Integrable fun x => local_ x + (∑ i, T' i x) / M.m := Il.add ITs'
  have S4 : Integrable fun x => C x - J x := IC.sub IJ
  rw [hL, hR, integral_add S2 IB, integral_sub S1 IJ, integral_add Il ITs,
    integral_add S3 S4, integral_add Il ITs', integral_sub IC IJ, hTT, hBC]
  ring

/-- **First variation**: the derivative of the change of the free energy at `ε = 0` is
`∫ (2 Re(η̄ G) + a·(∇×(∇×A) - j))`. -/
theorem hasDerivAt_freeEnergy_variation (hψ : ContDiff ℝ 2 ψ) (hA : ContDiff ℝ 2 A)
    (hη : ContDiff ℝ 1 η) (hηs : HasCompactSupport η) (ha : ContDiff ℝ 1 a)
    (has : HasCompactSupport a) :
    HasDerivAt (fun ε : ℝ =>
        ∫ x, (freeEnergyDensity M (ψ + ε • η) (A + ε • a) x - freeEnergyDensity M ψ A x))
      (∫ x, (2 * reInner (η x) (glOperator M ψ A x)
        + ∑ i, a x i * (curl (curl A) x i - supercurrent M ψ A x i))) 0 := by
  refine (hasDerivAt_integral_variation hψ hA hη hηs ha has).congr_deriv ?_
  exact integral_variation₁ hψ hA hη hηs ha has

end PhysicsMath.CondensedMatter.Superconductivity
