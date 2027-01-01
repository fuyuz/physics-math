module

public import PhysicsMath.Mathematics.ComplexTriangle
public import PhysicsMath.ParticlePhysics.CPViolatingDecays.MixingInduced
public import PhysicsMath.ParticlePhysics.FlavourMixing.CPViolation

/-!
# The unitarity triangle and `sin 2β`

The rows of the mixing matrix `V` are the quarks `u`, `c`, `t` and the columns `d`, `s`, `b`.
Unitarity gives `V_ud V_ub* + V_cd V_cb* + V_td V_tb* = 0`: a triangle in the complex plane with
the angles `α = arg (-V_td V_tb*/(V_ud V_ub*))`, `β = arg (-V_cd V_cb*/(V_td V_tb*))` and
`γ = arg (-V_ud V_ub*/(V_cd V_cb*))`. They add up to `π` and do not depend on the phases of the
quarks, and all six unitarity triangles have the area `|J|/2`, with the Jarlskog invariant `J`.

For the decay `B⁰ → J/ψ K_S`, with the mixing of the `B` mesons, the decay `b → c c̄ s` and the
mixing of the kaons, `λ = η e^{-2iβ}`, so the asymmetry of `CPViolatingDecays/MixingInduced.lean`
is `-η sin 2β sin (Δm t/ħ)`.

## Physical assumptions
A unitary mixing matrix. Inputs that describe the decay `B⁰ → J/ψ K_S`: the ratios of mixing
matrix elements in `q/p` of the `B` mesons (from the box diagram with a top quark), in `Ā/A` (from
the tree diagram) and in `q/p` of the kaons; the final state has the CP parity `η = -1`.

## Main definitions
- `triangleSide V α i j = V_αi V_αj*`
- `ckmAlpha`, `ckmBeta`, `ckmGamma`, `psiKsRatio`

## Main results
- `sum_triangleSide`
- `abs_ckmAlpha_add_abs_ckmBeta_add_abs_ckmGamma`, `coe_ckm_angles`
- `ckm_angles_rephase`
- `area_unitarityTriangle`, `area_unitarityTriangle_row`
- `psiKsRatio_eq`, `rateAsymmetry_psiKs`

## Not covered
The calculation of the box and tree diagrams, and the smaller contributions to the decay.

## References
- A. B. Carter, A. I. Sanda, *CP violation in B-meson decays*, Phys. Rev. D **23**, 1567 (1981)
- I. I. Bigi, A. I. Sanda, *Notes on the observability of CP violations in B decays*, Nucl. Phys.
  B **193**, 85 (1981)
-/

@[expose] public section

open Complex Matrix PhysicsMath.Mathematics PhysicsMath.ParticlePhysics.NeutralMesons
  PhysicsMath.ParticlePhysics.FlavourMixing
open scoped ComplexConjugate

namespace PhysicsMath.ParticlePhysics.CPViolatingDecays

variable {V : Matrix (Fin 3) (Fin 3) ℂ}

/-- The side `V_αi V_αj*` of the unitarity triangle of the columns `i`, `j`. -/
noncomputable def triangleSide (V : Matrix (Fin 3) (Fin 3) ℂ) (α i j : Fin 3) : ℂ :=
  V α i * conj (V α j)

/-- **The unitarity triangle** of two columns, for `d`, `b`:
`V_ud V_ub* + V_cd V_cb* + V_td V_tb* = 0`. -/
theorem sum_triangleSide (hV : V ∈ unitaryGroup (Fin 3) ℂ) {i j : Fin 3} (hij : i ≠ j) :
    triangleSide V 0 i j + triangleSide V 1 i j + triangleSide V 2 i j = 0 := by
  have h := sum_col_conj_mul hV j i
  rw [ite_eq_right hij.symm, Fin.sum_univ_three] at h
  simpa only [triangleSide, mul_comm] using h

/-- `α = arg (-V_td V_tb*/(V_ud V_ub*))`. -/
noncomputable def ckmAlpha (V : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  arg (-triangleSide V 2 0 2 / triangleSide V 0 0 2)

/-- `β = arg (-V_cd V_cb*/(V_td V_tb*))`. -/
noncomputable def ckmBeta (V : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  arg (-triangleSide V 1 0 2 / triangleSide V 2 0 2)

/-- `γ = arg (-V_ud V_ub*/(V_cd V_cb*))`. -/
noncomputable def ckmGamma (V : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  arg (-triangleSide V 0 0 2 / triangleSide V 1 0 2)

/-- **The interior angles** `|α| + |β| + |γ| = π`. -/
theorem abs_ckmAlpha_add_abs_ckmBeta_add_abs_ckmGamma (hV : V ∈ unitaryGroup (Fin 3) ℂ)
    (hu : triangleSide V 0 0 2 ≠ 0) (hc : triangleSide V 1 0 2 ≠ 0)
    (ht : triangleSide V 2 0 2 ≠ 0) :
    |ckmAlpha V| + |ckmBeta V| + |ckmGamma V| = Real.pi := by
  refine abs_arg_add_abs_arg_add_abs_arg ?_ hu ht hc
  rw [← sum_triangleSide hV (show (0 : Fin 3) ≠ 2 by decide)]
  ring

/-- `α + β + γ = π` modulo `2π`. -/
theorem coe_ckm_angles (hu : triangleSide V 0 0 2 ≠ 0) (hc : triangleSide V 1 0 2 ≠ 0)
    (ht : triangleSide V 2 0 2 ≠ 0) :
    (ckmAlpha V : Real.Angle) + ckmBeta V + ckmGamma V = Real.pi :=
  coe_arg_add_arg_add_arg hu ht hc

private theorem triangleSide_rephase (a b : Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin 3) ℂ)
    (α i j : Fin 3) :
    triangleSide (rephase a b V) α i j = exp (I * (b j - b i)) * triangleSide V α i j := by
  have h : exp (I * a α) * conj (exp (I * a α)) = 1 := by
    rw [← exp_conj, map_mul, conj_I, conj_ofReal, ← exp_add, neg_mul, add_neg_cancel, exp_zero]
  have h' : exp (I * (b j - b i)) = exp (-(I * b i)) * conj (exp (-(I * b j))) := by
    rw [← exp_conj, map_neg, map_mul, conj_I, conj_ofReal, ← exp_add]
    ring_nf
  simp only [triangleSide, rephase, of_apply, map_mul, h']
  linear_combination (V α i * conj (V α j) * exp (-(I * b i)) * conj (exp (-(I * b j)))) * h

/-- **The angles do not depend on the phases of the quarks.** -/
theorem ckm_angles_rephase (a b : Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin 3) ℂ) :
    ckmAlpha (rephase a b V) = ckmAlpha V ∧ ckmBeta (rephase a b V) = ckmBeta V ∧
      ckmGamma (rephase a b V) = ckmGamma V := by
  simp only [ckmAlpha, ckmBeta, ckmGamma, triangleSide_rephase, ← mul_neg,
    mul_div_mul_left _ _ (exp_ne_zero _), and_self]

/-- **All triangles of two columns have the area `|J|/2`**: half of the modulus of the cross
product of the sides of the rows `α` and `β`. -/
theorem area_unitarityTriangle (hV : V ∈ unitaryGroup (Fin 3) ℂ) {α β i j : Fin 3}
    (hαβ : α ≠ β) (hij : i ≠ j) :
    |(triangleSide V α i j * conj (triangleSide V β i j)).im| / 2
      = |jarlskog V 0 1 0 1| / 2 := by
  have e : (triangleSide V α i j * conj (triangleSide V β i j)).im = jarlskog V α β i j := by
    rw [jarlskog, triangleSide, triangleSide, map_mul, conj_conj]
    congr 1
    ring
  rw [e, abs_jarlskog_three hV hαβ hij]

/-- **All triangles of two rows have the area `|J|/2`**: the sides are `V_αi V_βi*`. -/
theorem area_unitarityTriangle_row (hV : V ∈ unitaryGroup (Fin 3) ℂ) {α β i j : Fin 3}
    (hαβ : α ≠ β) (hij : i ≠ j) :
    |(V α i * conj (V β i) * conj (V α j * conj (V β j))).im| / 2
      = |jarlskog V 0 1 0 1| / 2 := by
  have e : (V α i * conj (V β i) * conj (V α j * conj (V β j))).im = jarlskog V α β i j := by
    rw [jarlskog, map_mul, conj_conj]
    congr 1
    ring
  rw [e, abs_jarlskog_three hV hαβ hij]

/-! ### The decay `B⁰ → J/ψ K_S` -/

/-- `λ = (q/p)_B (Ā/A)` for `J/ψ K_S`: the product of `V_tb* V_td/(V_tb V_td*)` (mixing of the
`B` mesons), `η V_cb V_cs*/(V_cb* V_cs)` (decay) and `V_cs V_cd*/(V_cs* V_cd)` (mixing of the
kaons). -/
noncomputable def psiKsRatio (η : ℝ) (V : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  conj (V 2 2) * V 2 0 / (V 2 2 * conj (V 2 0))
    * (η * (V 1 2 * conj (V 1 1) / (conj (V 1 2) * V 1 1))
      * (V 1 1 * conj (V 1 0) / (conj (V 1 1) * V 1 0)))

/-- **`λ = η e^{-2iβ}`** for `J/ψ K_S`. -/
theorem psiKsRatio_eq (η : ℝ) (hc : triangleSide V 1 0 2 ≠ 0) (ht : triangleSide V 2 0 2 ≠ 0)
    (hcs : V 1 1 ≠ 0) :
    psiKsRatio η V = η * exp ((-(2 * ckmBeta V) : ℝ) * I) := by
  set z := -triangleSide V 1 0 2 / triangleSide V 2 0 2 with hz
  have hz0 : z ≠ 0 := div_ne_zero (neg_ne_zero.2 hc) ht
  have key : exp ((-(2 * ckmBeta V) : ℝ) * I) = conj z / z := by
    have hp : (‖z‖ : ℂ) * exp (arg z * I) = z := norm_mul_exp_arg_mul_I z
    have hc' : conj z = ‖z‖ * exp (-(arg z * I)) := by
      conv_lhs => rw [← hp]
      rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
    have e : exp (-(arg z * I)) = exp ((-(2 * arg z) : ℝ) * I) * exp (arg z * I) := by
      rw [← exp_add]
      push_cast
      ring_nf
    have hβ : ckmBeta V = arg z := by simp only [ckmBeta, hz]
    rw [eq_div_iff hz0, hβ, hc', e]
    conv_lhs => arg 2; rw [← hp]
    ring
  rw [key, psiKsRatio, hz]
  simp only [triangleSide, mul_ne_zero_iff] at hc ht ⊢
  obtain ⟨h10, h12⟩ := hc
  obtain ⟨h20, h22⟩ := ht
  have h12' : V 1 2 ≠ 0 := fun h => h12 (by rw [h, map_zero])
  have h22' : V 2 2 ≠ 0 := fun h => h22 (by rw [h, map_zero])
  have h20' : conj (V 2 0) ≠ 0 := (_root_.map_ne_zero _).2 h20
  have h10' : conj (V 1 0) ≠ 0 := (_root_.map_ne_zero _).2 h10
  have h11' : conj (V 1 1) ≠ 0 := (_root_.map_ne_zero _).2 hcs
  simp only [map_div₀, map_neg, map_mul, conj_conj]
  field_simp

/-- **`sin 2β` from `B⁰ → J/ψ K_S`**: for a solution of the equation of motion with `|q/p| = 1`,
equal widths and `λ` given by the mixing matrix, the asymmetry is
`-η sin 2β sin (Δm t/ħ)`, free of strong phases. -/
theorem rateAsymmetry_psiKs {M Γ : Matrix (Fin 2) (Fin 2) ℂ} {r A Abar : ℂ} {η : ℝ}
    (hM : M.IsHermitian) (hCPT : effectiveMatrix M Γ 0 0 = effectiveMatrix M Γ 1 1)
    (hq : mixingRatio M Γ = 1)
    (hr : r ^ 2 = effectiveMatrix M Γ 0 1 * effectiveMatrix M Γ 1 0) (hre : r.im = 0)
    (hη : η ^ 2 = 1) (hc : triangleSide V 1 0 2 ≠ 0)
    (ht : triangleSide V 2 0 2 ≠ 0) (hcs : V 1 1 ≠ 0)
    (hl : r / effectiveMatrix M Γ 0 1 * (Abar / A) = psiKsRatio η V) (ħ t : ℝ) :
    let Δm := restEnergy (effectiveMatrix M Γ 0 0 - r) - restEnergy (effectiveMatrix M Γ 0 0 + r)
    rateAsymmetry (decayAmplitudeFrom A Abar (mesonEvolution ħ M Γ 0 t))
        (decayAmplitudeFrom A Abar (mesonEvolution ħ M Γ 1 t))
      = -(η * Real.sin (2 * ckmBeta V)) * Real.sin (Δm * t / ħ) := by
  intro Δm
  have hn : ‖psiKsRatio η V‖ = 1 := by
    have habs : |η| = 1 :=
      (sq_eq_sq₀ (abs_nonneg η) zero_le_one).1 (by rw [sq_abs, hη, one_pow])
    rw [psiKsRatio_eq η hc ht hcs, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_eq_abs, habs]
  have hC : mixingC (psiKsRatio η V) = 0 := by rw [mixingC, hn, one_pow, sub_self, zero_div]
  have hS : mixingS (psiKsRatio η V) = -(η * Real.sin (2 * ckmBeta V)) := by
    rw [mixingS, hn, one_pow, psiKsRatio_eq η hc ht hcs, im_ofReal_mul, exp_ofReal_mul_I_im,
      Real.sin_neg]
    ring
  have hA : A ≠ 0 := fun h => by
    rw [← hl, h, div_zero, mul_zero, norm_zero] at hn
    exact zero_ne_one hn
  rw [rateAsymmetry_mesonEvolution hM hCPT hq hr hre hA, hl, hC, hS, zero_mul, sub_zero]

end PhysicsMath.ParticlePhysics.CPViolatingDecays
