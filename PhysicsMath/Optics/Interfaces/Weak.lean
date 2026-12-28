module

public import PhysicsMath.Optics.Interfaces.Fresnel
public import PhysicsMath.Optics.Interfaces.Jumps
public import PhysicsMath.Optics.Interfaces.Normal

/-!
# The interface conditions follow from Maxwell's equations and the linear response

`Postulates.lean` states Maxwell's equations in each medium and, separately, the continuity of the
tangential components of `E` and `H` at the plane `z = 0`. Here these conditions are derived: they
are what Maxwell's equations say about fields that jump at a plane, if the equations are understood
in the sense of distributions on all of spacetime.

## Physical assumptions
- Maxwell's equations without free charges and currents, in the weak sense, in all of spacetime.
- The linear response of the two media, `D = εE` and `B = μH` (`Medium`).
- The fields are `C¹` on each side, up to the plane. This is the regularity that
  `SolvesInterface` also assumes.

## Main results
- `solvesInterface_iff_weak`: `SolvesInterface` ⟺ the two curl equations hold weakly and the two
  divergence equations hold on each side
- `isWeakInterfaceSolution_iff`: all four equations hold weakly ⟺ `SolvesInterface` and `D_z`,
  `B_z` are continuous
- `IsWeakInterfaceSolution.solvesInterface`: the postulate is a consequence
- `exists_solvesInterface_not_weak`: `SolvesInterface` alone does not imply the weak form of
  Gauss's law: a static field may carry a surface charge
- `SolvesInterface.isWeakInterfaceSolution`: it does if `D_z` and `B_z` are continuous at one time
- `isWeakInterfaceSolution_fresnel`: the waves of Fresnel's formulas solve all four equations

## References
- J. D. Jackson, *Classical Electrodynamics*, §I.5, §7.3
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped Real

namespace PhysicsMath.Optics.Interfaces

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {M₁ M₂ : Medium}
  {E₁ B₁ E₂ B₂ : VectorField V}

/-- **Maxwell's equations in the two media in the weak sense**: in all of spacetime, without free
charges and currents, with `D = εE` and `H = B/μ` in each half-space. -/
structure IsWeakInterfaceSolution (M₁ M₂ : Medium) (E₁ B₁ E₂ B₂ : VectorField V) : Prop where
  /-- `∇ · D = 0`. -/
  gauss : IsWeakDivergenceEquation (M₁.ε • E₁) (M₂.ε • E₂) 0
  /-- `∇ × H - ∂_t D = 0`. -/
  ampere : IsWeakCurlEquation (M₁.μ⁻¹ • B₁) (-(M₁.ε • E₁)) (M₂.μ⁻¹ • B₂) (-(M₂.ε • E₂)) 0
  /-- `∇ · B = 0`. -/
  gauss_magnetism : IsWeakDivergenceEquation B₁ B₂ 0
  /-- `∇ × E + ∂_t B = 0`. -/
  faraday : IsWeakCurlEquation E₁ B₁ E₂ B₂ 0

theorem partialDeriv_smul_apply {F : VectorField V} (hF : Differentiable ℝ F) (c : ℝ) (i : Fin 3)
    (μ : Fin 4) (x : FourVector) :
    partialDeriv μ (fun y => (c • F) y i) x = c • partialDeriv μ (fun y => F y i) x := by
  have h : Differentiable ℝ fun y => F y i := differentiable_pi.1 hF i
  have e : (fun y => (c • F) y i) = fun y => c • F y i := rfl
  rw [e, partialDeriv, partialDeriv, fderiv_fun_const_smul (h x), _root_.smul_apply]

theorem divergence_smul {F : VectorField V} (hF : Differentiable ℝ F) (c : ℝ) (x : FourVector) :
    divergence (c • F) x = c • divergence F x := by
  simp only [divergence, partialDeriv_smul_apply hF, Finset.smul_sum]

theorem curl_smul {F : VectorField V} (hF : Differentiable ℝ F) (c : ℝ) (x : FourVector)
    (i : Fin 3) : curl (c • F) x i = c • curl F x i := by
  have h : ∀ (j : Fin 3) (μ : Fin 4), partialDeriv μ (fun y => (c • F) y j) x
      = c • partialDeriv μ (fun y => F y j) x := fun j μ => partialDeriv_smul_apply hF c j μ x
  fin_cases i <;> simp [curl, h, smul_sub, -Pi.smul_apply]

theorem partialDeriv_neg_smul_apply {F : VectorField V} (hF : Differentiable ℝ F) (c : ℝ)
    (i : Fin 3) (x : FourVector) :
    partialDeriv 0 (fun y => (-(c • F)) y i) x = -(c • partialDeriv 0 (fun y => F y i) x) := by
  have e : (fun y => (-(c • F)) y i) = fun y => -((c • F) y i) := rfl
  rw [e, partialDeriv_neg, partialDeriv_smul_apply hF]

/-- The Ampère–Maxwell law of `MaxwellAt` in the form `∇ × H + ∂_t (-D) = 0`. -/
theorem ampere_iff {M : Medium} {E B : VectorField V} (hE : Differentiable ℝ E)
    (hB : Differentiable ℝ B) (x : FourVector) (i : Fin 3) :
    curl (M.μ⁻¹ • B) x i + partialDeriv 0 (fun y => (-(M.ε • E)) y i) x = 0 ↔
      M.μ⁻¹ • curl B x i = M.ε • partialDeriv 0 (fun y => E y i) x := by
  rw [curl_smul hB, partialDeriv_neg_smul_apply hE, ← sub_eq_add_neg, sub_eq_zero]

theorem faraday_iff {E B : VectorField V} (x : FourVector) (i : Fin 3) :
    curl E x i + partialDeriv 0 (fun y => B y i) x = 0 ↔
      curl E x i = -partialDeriv 0 (fun y => B y i) x :=
  add_eq_zero_iff_eq_neg

theorem gauss_iff {M : Medium} {E : VectorField V} (hE : Differentiable ℝ E) (x : FourVector) :
    divergence (M.ε • E) x = 0 ↔ M.ε • divergence E x = 0 := by
  rw [divergence_smul hE]

variable [CompleteSpace V]

/-- Weak Faraday's law ⟺ Faraday's law on both sides and continuity of the tangential `E`. -/
theorem isWeakCurlEquation_faraday_iff (hE₁ : ContDiff ℝ 1 E₁) (hB₁ : ContDiff ℝ 1 B₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hB₂ : ContDiff ℝ 1 B₂) :
    IsWeakCurlEquation E₁ B₁ E₂ B₂ 0 ↔
      (∀ x : FourVector, x 3 ≤ 0 → ∀ i, curl E₁ x i = -partialDeriv 0 (fun y => B₁ y i) x)
      ∧ (∀ x : FourVector, 0 ≤ x 3 → ∀ i, curl E₂ x i = -partialDeriv 0 (fun y => B₂ y i) x)
      ∧ ∀ x : FourVector, x 3 = 0 → E₁ x 0 = E₂ x 0 ∧ E₁ x 1 = E₂ x 1 := by
  rw [isWeakCurlEquation_iff (κ := 0) hE₁ hB₁ hE₂ hB₂ continuous_const]
  simp only [faraday_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun x _ => ?_))
  simp only [Pi.zero_apply, neg_eq_zero, sub_eq_zero, and_true]
  exact ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩

/-- Weak Ampère–Maxwell law ⟺ the law on both sides and continuity of the tangential `H`. -/
theorem isWeakCurlEquation_ampere_iff (hE₁ : ContDiff ℝ 1 E₁) (hB₁ : ContDiff ℝ 1 B₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hB₂ : ContDiff ℝ 1 B₂) :
    IsWeakCurlEquation (M₁.μ⁻¹ • B₁) (-(M₁.ε • E₁)) (M₂.μ⁻¹ • B₂) (-(M₂.ε • E₂)) 0 ↔
      (∀ x : FourVector, x 3 ≤ 0 → ∀ i,
        M₁.μ⁻¹ • curl B₁ x i = M₁.ε • partialDeriv 0 (fun y => E₁ y i) x)
      ∧ (∀ x : FourVector, 0 ≤ x 3 → ∀ i,
        M₂.μ⁻¹ • curl B₂ x i = M₂.ε • partialDeriv 0 (fun y => E₂ y i) x)
      ∧ ∀ x : FourVector, x 3 = 0 →
        M₁.μ⁻¹ • B₁ x 0 = M₂.μ⁻¹ • B₂ x 0 ∧ M₁.μ⁻¹ • B₁ x 1 = M₂.μ⁻¹ • B₂ x 1 := by
  rw [isWeakCurlEquation_iff (F₁ := M₁.μ⁻¹ • B₁) (G₁ := -(M₁.ε • E₁)) (F₂ := M₂.μ⁻¹ • B₂)
    (G₂ := -(M₂.ε • E₂)) (κ := 0) (hB₁.const_smul M₁.μ⁻¹) (hE₁.const_smul M₁.ε).neg
    (hB₂.const_smul M₂.μ⁻¹) (hE₂.const_smul M₂.ε).neg continuous_const]
  simp only [ampere_iff (hE₁.differentiable one_ne_zero) (hB₁.differentiable one_ne_zero),
    ampere_iff (hE₂.differentiable one_ne_zero) (hB₂.differentiable one_ne_zero)]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun x _ => ?_))
  simp only [Pi.zero_apply, neg_eq_zero, sub_eq_zero, and_true, Pi.smul_apply]
  exact ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩

/-- **The postulate is equivalent to the weak curl equations**: for fields that are `C¹` on each
side, `SolvesInterface` holds exactly if Faraday's and Ampère's laws hold in the weak sense in all
of spacetime and the two divergence equations hold on each side. -/
theorem solvesInterface_iff_weak (hE₁ : ContDiff ℝ 1 E₁) (hB₁ : ContDiff ℝ 1 B₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hB₂ : ContDiff ℝ 1 B₂) :
    SolvesInterface M₁ M₂ E₁ B₁ E₂ B₂ ↔
      IsWeakCurlEquation E₁ B₁ E₂ B₂ 0
      ∧ IsWeakCurlEquation (M₁.μ⁻¹ • B₁) (-(M₁.ε • E₁)) (M₂.μ⁻¹ • B₂) (-(M₂.ε • E₂)) 0
      ∧ (∀ x : FourVector, x 3 ≤ 0 → M₁.ε • divergence E₁ x = 0 ∧ divergence B₁ x = 0)
      ∧ ∀ x : FourVector, 0 ≤ x 3 → M₂.ε • divergence E₂ x = 0 ∧ divergence B₂ x = 0 := by
  rw [isWeakCurlEquation_faraday_iff hE₁ hB₁ hE₂ hB₂,
    isWeakCurlEquation_ampere_iff hE₁ hB₁ hE₂ hB₂]
  constructor
  · intro h
    exact ⟨⟨fun x hx => (h.maxwell₁ x hx).faraday, fun x hx => (h.maxwell₂ x hx).faraday,
        h.tangential_E⟩,
      ⟨fun x hx => (h.maxwell₁ x hx).ampere, fun x hx => (h.maxwell₂ x hx).ampere,
        h.tangential_H⟩,
      fun x hx => ⟨(h.maxwell₁ x hx).gauss, (h.maxwell₁ x hx).gauss_magnetism⟩,
      fun x hx => ⟨(h.maxwell₂ x hx).gauss, (h.maxwell₂ x hx).gauss_magnetism⟩⟩
  · rintro ⟨⟨hf₁, hf₂, htE⟩, ⟨ha₁, ha₂, htH⟩, hd₁, hd₂⟩
    exact ⟨hE₁, hB₁, hE₂, hB₂,
      fun x hx => ⟨(hd₁ x hx).1, ha₁ x hx, (hd₁ x hx).2, hf₁ x hx⟩,
      fun x hx => ⟨(hd₂ x hx).1, ha₂ x hx, (hd₂ x hx).2, hf₂ x hx⟩, htE, htH⟩

/-- **All of Maxwell's equations in the weak sense** are `SolvesInterface` together with the
continuity of the normal components of `D` and `B`. -/
theorem isWeakInterfaceSolution_iff (hE₁ : ContDiff ℝ 1 E₁) (hB₁ : ContDiff ℝ 1 B₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hB₂ : ContDiff ℝ 1 B₂) :
    IsWeakInterfaceSolution M₁ M₂ E₁ B₁ E₂ B₂ ↔
      SolvesInterface M₁ M₂ E₁ B₁ E₂ B₂
      ∧ ∀ x : FourVector, x 3 = 0 → M₁.ε • E₁ x 2 = M₂.ε • E₂ x 2 ∧ B₁ x 2 = B₂ x 2 := by
  have hD := isWeakDivergenceEquation_iff (D₁ := M₁.ε • E₁) (D₂ := M₂.ε • E₂) (σ := 0)
    (hE₁.const_smul M₁.ε) (hE₂.const_smul M₂.ε) continuous_const
  have hBd := isWeakDivergenceEquation_iff hB₁ hB₂ (σ := 0) continuous_const
  have h₁ := gauss_iff (M := M₁) (hE₁.differentiable one_ne_zero)
  have h₂ := gauss_iff (M := M₂) (hE₂.differentiable one_ne_zero)
  simp only [Pi.zero_apply, sub_eq_zero] at hD hBd
  rw [solvesInterface_iff_weak hE₁ hB₁ hE₂ hB₂]
  constructor
  · intro h
    obtain ⟨d₁, d₂, dj⟩ := hD.1 h.gauss
    obtain ⟨b₁, b₂, bj⟩ := hBd.1 h.gauss_magnetism
    exact ⟨⟨h.faraday, h.ampere, fun x hx => ⟨(h₁ x).1 (d₁ x hx), b₁ x hx⟩,
      fun x hx => ⟨(h₂ x).1 (d₂ x hx), b₂ x hx⟩⟩,
      fun x hx => ⟨(dj x hx).symm, (bj x hx).symm⟩⟩
  · rintro ⟨⟨hf, ha, h1, h2⟩, hn⟩
    exact ⟨hD.2 ⟨fun x hx => (h₁ x).2 (h1 x hx).1, fun x hx => (h₂ x).2 (h2 x hx).1,
        fun x hx => (hn x hx).1.symm⟩,
      ha, hBd.2 ⟨fun x hx => (h1 x hx).2, fun x hx => (h2 x hx).2, fun x hx => (hn x hx).2.symm⟩,
      hf⟩

/-- **The interface conditions are a consequence** of Maxwell's equations, understood in the weak
sense, and the linear response of the media. -/
theorem IsWeakInterfaceSolution.solvesInterface (h : IsWeakInterfaceSolution M₁ M₂ E₁ B₁ E₂ B₂)
    (hE₁ : ContDiff ℝ 1 E₁) (hB₁ : ContDiff ℝ 1 B₁) (hE₂ : ContDiff ℝ 1 E₂)
    (hB₂ : ContDiff ℝ 1 B₂) : SolvesInterface M₁ M₂ E₁ B₁ E₂ B₂ :=
  ((isWeakInterfaceSolution_iff hE₁ hB₁ hE₂ hB₂).1 h).1

omit [CompleteSpace V] in
/-- A function with `∂_t F = 0` on the plane does not depend on the time there. -/
theorem eq_add_time_of_partialDeriv_zero {F : FourVector → V} (hF : Differentiable ℝ F)
    (hd : ∀ x : FourVector, x 3 = 0 → partialDeriv 0 F x = 0) {x : FourVector} (hx : x 3 = 0)
    (s : ℝ) : F (x + Pi.single 0 s) = F x := by
  have he : ∀ r : ℝ, x + Pi.single 0 r = x + r • Pi.single 0 1 := fun r => by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have h3 : ∀ r : ℝ, (x + r • Pi.single 0 1 : FourVector) 3 = 0 := fun r => by
    simp [hx]
  have hline : ∀ r : ℝ, HasDerivAt (fun r : ℝ => F (x + r • Pi.single 0 1)) 0 r := fun r => by
    have h1 : HasDerivAt (fun r : ℝ => (x + r • Pi.single 0 1 : FourVector)) (Pi.single 0 1) r := by
      simpa using ((hasDerivAt_id r).smul_const (Pi.single 0 1 : FourVector)).const_add x
    have h2 := (hF (x + r • Pi.single 0 1)).hasFDerivAt.comp_hasDerivAt r h1
    exact h2.congr_deriv (hd _ (h3 r))
  have hc := is_const_of_deriv_eq_zero (fun r => (hline r).differentiableAt)
    (fun r => (hline r).deriv) s 0
  rw [he]
  simpa using hc

omit [CompleteSpace V] in
/-- The jumps of `D_z` and `B_z` at the plane do not depend on time. -/
theorem SolvesInterface.normal_jump_add_time (h : SolvesInterface M₁ M₂ E₁ B₁ E₂ B₂)
    {x : FourVector} (hx : x 3 = 0) (s : ℝ) :
    M₁.ε • E₁ (x + Pi.single 0 s) 2 - M₂.ε • E₂ (x + Pi.single 0 s) 2
        = M₁.ε • E₁ x 2 - M₂.ε • E₂ x 2
      ∧ B₁ (x + Pi.single 0 s) 2 - B₂ (x + Pi.single 0 s) 2 = B₁ x 2 - B₂ x 2 := by
  have hE₁ := h.contDiff_E₁.differentiable one_ne_zero
  have hE₂ := h.contDiff_E₂.differentiable one_ne_zero
  have hD₁ : Differentiable ℝ fun y => (M₁.ε • E₁) y 2 := differentiable_pi.1 (hE₁.const_smul _) 2
  have hD₂ : Differentiable ℝ fun y => (M₂.ε • E₂) y 2 := differentiable_pi.1 (hE₂.const_smul _) 2
  have hB₁ : Differentiable ℝ fun y => B₁ y 2 :=
    differentiable_pi.1 (h.contDiff_B₁.differentiable one_ne_zero) 2
  have hB₂ : Differentiable ℝ fun y => B₂ y 2 :=
    differentiable_pi.1 (h.contDiff_B₂.differentiable one_ne_zero) 2
  constructor
  · refine eq_add_time_of_partialDeriv_zero (F := fun y => (M₁.ε • E₁) y 2 - (M₂.ε • E₂) y 2)
      (hD₁.sub hD₂) (fun y hy => ?_) hx s
    rw [partialDeriv_sub (hD₁ y) (hD₂ y), partialDeriv_smul_apply hE₁,
      partialDeriv_smul_apply hE₂, h.partialDeriv_normal_D hy, sub_self]
  · refine eq_add_time_of_partialDeriv_zero (F := fun y => B₁ y 2 - B₂ y 2) (hB₁.sub hB₂)
      (fun y hy => ?_) hx s
    rw [partialDeriv_sub (hB₁ y) (hB₂ y), h.partialDeriv_normal_B hy, sub_self]

/-- A solution of `SolvesInterface` whose normal components `D_z` and `B_z` are continuous at the
time `t = 0` solves all of Maxwell's equations in the weak sense. -/
theorem SolvesInterface.isWeakInterfaceSolution (h : SolvesInterface M₁ M₂ E₁ B₁ E₂ B₂)
    (h0 : ∀ x : FourVector, x 3 = 0 → x 0 = 0 →
      M₁.ε • E₁ x 2 = M₂.ε • E₂ x 2 ∧ B₁ x 2 = B₂ x 2) :
    IsWeakInterfaceSolution M₁ M₂ E₁ B₁ E₂ B₂ := by
  refine (isWeakInterfaceSolution_iff h.contDiff_E₁ h.contDiff_B₁ h.contDiff_E₂
    h.contDiff_B₂).2 ⟨h, fun x hx => ?_⟩
  set y : FourVector := x + Pi.single 0 (-x 0) with hy
  have hy3 : y 3 = 0 := by simp [hy, hx]
  have hy0 : y 0 = 0 := by simp [hy]
  have hj := h.normal_jump_add_time hx (-x 0)
  rw [← hy, (h0 y hy3 hy0).1, (h0 y hy3 hy0).2, sub_self, sub_self] at hj
  exact ⟨sub_eq_zero.1 hj.1.symm, sub_eq_zero.1 hj.2.symm⟩

/-- A solution of `SolvesInterface` whose fields change sign after a time `T`, such as a wave of
frequency `π/T`, solves all of Maxwell's equations in the weak sense. -/
theorem SolvesInterface.isWeakInterfaceSolution_of_antiperiodic
    (h : SolvesInterface M₁ M₂ E₁ B₁ E₂ B₂) (T : ℝ)
    (hE₁ : ∀ x, E₁ (x + Pi.single 0 T) = -E₁ x) (hB₁ : ∀ x, B₁ (x + Pi.single 0 T) = -B₁ x)
    (hE₂ : ∀ x, E₂ (x + Pi.single 0 T) = -E₂ x) (hB₂ : ∀ x, B₂ (x + Pi.single 0 T) = -B₂ x) :
    IsWeakInterfaceSolution M₁ M₂ E₁ B₁ E₂ B₂ := by
  refine (isWeakInterfaceSolution_iff h.contDiff_E₁ h.contDiff_B₁ h.contDiff_E₂
    h.contDiff_B₂).2 ⟨h, fun x hx => ?_⟩
  -- A jump that is constant in time and changes sign after `T` vanishes.
  have key : ∀ a : V, -a = a → a = 0 := fun a ha => by
    have h2 : (2 : ℝ) • a = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← ha]
      exact neg_add_cancel a
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hj := h.normal_jump_add_time hx T
  simp only [hE₁, hE₂, hB₁, hB₂, Pi.neg_apply, smul_neg, ← neg_sub'] at hj
  exact ⟨sub_eq_zero.1 (key _ hj.1), sub_eq_zero.1 (key _ hj.2)⟩

/-- A plane wave changes sign after half a period. -/
theorem planeWave_add_half_period (k : Fin 3 → ℂ) {ω : ℝ} (hω : ω ≠ 0) (a : Fin 3 → ℂ)
    (x : FourVector) : planeWave k ω a (x + Pi.single 0 (π / ω)) = -planeWave k ω a x := by
  have h : Pi.single (0 : Fin 4) (π / ω) = (π / ω) • (Pi.single 0 1 : FourVector) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have he : phaseExponent k ω (x + Pi.single 0 (π / ω))
      = phaseExponent k ω x - π * Complex.I := by
    have hω' : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hω
    rw [h, map_add, map_smul, phaseExponent_single_zero, Complex.real_smul, Complex.ofReal_div,
      sub_eq_add_neg]
    field_simp
  funext i
  simp only [planeWave, phase, he, Complex.exp_sub, Complex.exp_pi_mul_I, Pi.neg_apply]
  ring

/-- The waves of **Fresnel's formulas** solve all of Maxwell's equations in the weak sense, the
two Gauss laws included. -/
theorem Incidence.isWeakInterfaceSolution_fresnel (g : Incidence M₁ M₂) (A B : ℂ) :
    IsWeakInterfaceSolution M₁ M₂ ((g.incident A B).E + (g.reflected A B).E)
      ((g.incident A B).B + (g.reflected A B).B) (g.transmitted A B).E (g.transmitted A B).B := by
  have hω : g.ω ≠ 0 := g.ω_pos.ne'
  have h : ∀ (k a : Fin 3 → ℂ) (x : FourVector),
      planeWave k g.ω a (x + Pi.single 0 (π / g.ω)) = -planeWave k g.ω a x :=
    fun k a x => planeWave_add_half_period k hω a x
  refine (g.solvesInterface_fresnel A B).isWeakInterfaceSolution_of_antiperiodic (π / g.ω)
    (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) <;>
    simp only [Wave.E, Wave.B, Pi.add_apply, Incidence.incident, Incidence.reflected,
      Incidence.transmitted, polarizedWave, h, neg_add]

/-- **`SolvesInterface` does not imply Gauss's law at the plane**: the static field `E = 0` below
and `E = e_z` above satisfies the postulate, but it has a surface charge. -/
theorem exists_solvesInterface_not_weak (M₁ M₂ : Medium) :
    ∃ E₂ : VectorField ℝ, SolvesInterface M₁ M₂ (0 : VectorField ℝ) 0 E₂ 0
      ∧ ¬IsWeakInterfaceSolution M₁ M₂ (0 : VectorField ℝ) 0 E₂ 0 := by
  set e : Fin 3 → ℝ := Pi.single 2 1 with he
  refine ⟨fun _ => e, ?_, fun h => ?_⟩
  · have hM : ∀ (M : Medium) (c : Fin 3 → ℝ) (x : FourVector),
        MaxwellAt M (fun _ => c) (0 : VectorField ℝ) x := by
      intro M c x
      refine ⟨?_, fun i => ?_, ?_, fun i => ?_⟩
      · simp [divergence]
      · fin_cases i <;> simp [curl]
      · simp [divergence]
      · fin_cases i <;> simp [curl]
    exact ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const,
      fun x _ => hM M₁ 0 x, fun x _ => hM M₂ e x, fun x _ => by simp [he],
      fun x _ => by simp⟩
  · have hn := ((isWeakInterfaceSolution_iff contDiff_const contDiff_const contDiff_const
      contDiff_const).1 h).2 0 rfl
    have h2 := hn.1
    simp [he] at h2
    exact M₂.ε_pos.ne h2

end PhysicsMath.Optics.Interfaces
