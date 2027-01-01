module

public import PhysicsMath.Mathematics.OrthonormalFrame
public import PhysicsMath.ParticlePhysics.LightByLight.ProbeEquations

/-!
# The index of refraction of a probe wave on weak constant fields

A probe wave runs along the unit vector `n` through weak constant fields `(E₀, B₀)`. With
`Q = E₀ + n × B₀` and a polarization `e ⊥ n` the index of refraction is, to first order in `c₁`,
`c₂`,

`ν = 1 + c₁ (e·Q)² + c₂ ((n × e)·Q)²`

for the polarizations for which the perturbation is diagonal, `(c₁ - c₂)(e·Q)((n×e)·Q) = 0`.

## Physical assumptions
The linearized equations of `ProbeEquations.lean`.

## Main definitions
- `effectiveField`, `indexShift`

## Main results
- `tendsto_index_of_isProbeSolution`: **the index of every family of exact plane waves**
- `exists_approximate_probeSolution`: such a wave solves the equations up to second order
- `exists_probeSolution_family`: exact families on a magnetic field

## Not covered
The existence of exact plane waves for general backgrounds.

## References
- J. I. Latorre, P. Pascual, R. Tarrach, *Speed of light in non-trivial vacua*, Nucl. Phys. B
  **437**, 60 (1995)
- S. L. Adler, *Photon splitting and photon dispersion in a strong magnetic field*, Ann. Phys.
  **67**, 599 (1971)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.LightByLight

open Real Matrix Filter Asymptotics PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.Electromagnetism.NonlinearVacuum PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology

variable {c₁ c₂ : ℝ} {E₀ B₀ n e₀ : Space}

/-! ### The index of refraction -/

/-- The combination `Q = E₀ + n × B₀` of the background that a wave along `n` feels. -/
def effectiveField (n E₀ B₀ : Space) : Space := E₀ + n ⨯₃ B₀

/-- **The change of the index of refraction** `c₁ (e·Q)² + c₂ ((n×e)·Q)²` for the polarization
`e`. -/
def indexShift (c₁ c₂ : ℝ) (n E₀ B₀ e : Space) : ℝ :=
  c₁ * (e ⬝ᵥ effectiveField n E₀ B₀) ^ 2 + c₂ * ((n ⨯₃ e) ⬝ᵥ effectiveField n E₀ B₀) ^ 2

private theorem dot_cross_eq_neg (v n w : Space) : v ⬝ᵥ (n ⨯₃ w) = -((n ⨯₃ v) ⬝ᵥ w) := by
  rw [triple_product_permutation, triple_product_permutation, ← cross_anticomm n v,
    dotProduct_neg, dotProduct_comm]

/-- `v·Q = E₀·v - B₀·(n × v)`. -/
theorem dot_effectiveField (v n E₀ B₀ : Space) :
    v ⬝ᵥ effectiveField n E₀ B₀ = E₀ ⬝ᵥ v - B₀ ⬝ᵥ (n ⨯₃ v) := by
  rw [effectiveField, dotProduct_add, dot_cross_eq_neg, dotProduct_comm v,
    dotProduct_comm B₀, sub_eq_add_neg]

private theorem cross_dot_effectiveField {v : Space} (hn : n ⬝ᵥ n = 1) (hv : n ⬝ᵥ v = 0) :
    (n ⨯₃ v) ⬝ᵥ effectiveField n E₀ B₀ = E₀ ⬝ᵥ (n ⨯₃ v) + B₀ ⬝ᵥ v := by
  have h : n ⨯₃ (n ⨯₃ v) = -v := by
    rw [cross_cross_eq_smul_sub_smul', hv, hn, zero_smul, one_smul, zero_sub]
  rw [dot_effectiveField, h, dotProduct_neg, sub_neg_eq_add]

/-- The part of the displacement of a probe wave that is of first order in the constants,
divided by them, without the terms along the amplitudes. -/
private def probePolarization (c₁ c₂ : ℝ) (E₀ B₀ e b : Space) : Space :=
  (2 * c₁ * (E₀ ⬝ᵥ e - B₀ ⬝ᵥ b)) • E₀ + (2 * c₂ * (E₀ ⬝ᵥ b + B₀ ⬝ᵥ e)) • B₀

/-- The corresponding part of the magnetizing field. -/
private def probeMagnetization (c₁ c₂ : ℝ) (E₀ B₀ e b : Space) : Space :=
  (2 * c₁ * (E₀ ⬝ᵥ e - B₀ ⬝ᵥ b)) • B₀ - (2 * c₂ * (E₀ ⬝ᵥ b + B₀ ⬝ᵥ e)) • E₀

/-- The source of the transverse component along `v` of a plane wave with the wave vector `ν n` and
the electric amplitude `e`, to first order in the constants. -/
private def probeSource (c₁ c₂ : ℝ) (E₀ B₀ n v : Space) (p : ℝ × Space) : ℝ :=
  v ⬝ᵥ probePolarization c₁ c₂ E₀ B₀ p.2 (p.1 • (n ⨯₃ p.2))
    - p.1 * ((n ⨯₃ v) ⬝ᵥ probeMagnetization c₁ c₂ E₀ B₀ p.2 (p.1 • (n ⨯₃ p.2)))

/-- The component along a transverse `v` of the equations of a plane wave. -/
private theorem transverse_component_of_isProbeSolution (hn : n ⬝ᵥ n = 1) {v e b : Space}
    (hv : n ⬝ᵥ v = 0) {ν : ℝ}
    (h : IsProbeSolution c₁ c₂ E₀ B₀ (cosineWave 1 (ν • n) e) (cosineWave 1 (ν • n) b)) :
    (1 + 2 * c₁ * fieldInvariantS E₀ B₀) * (ν ^ 2 - 1) * (v ⬝ᵥ e)
      = probeSource c₁ c₂ E₀ B₀ n v (ν, e) := by
  obtain ⟨-, h2, -, h4⟩ := isProbeSolution_cosineWave_iff.1 h
  have hb : b = ν • (n ⨯₃ e) := by
    rw [map_smul, LinearMap.smul_apply, one_smul, sub_eq_zero] at h4
    exact h4.symm
  have h5 := congrArg (v ⬝ᵥ ·) h2
  simp only [map_smul, LinearMap.smul_apply, one_smul, dotProduct_add, dotProduct_smul,
    dot_cross_eq_neg v n, dotProduct_zero, smul_eq_mul] at h5
  have a2 : (n ⨯₃ v) ⬝ᵥ (n ⨯₃ e) = v ⬝ᵥ e := by
    rw [cross_dot_cross, hn, dotProduct_comm v n, hv, one_mul, mul_zero, sub_zero]
  have a3 : v ⬝ᵥ b = -(ν * ((n ⨯₃ v) ⬝ᵥ e)) := by
    rw [hb, dotProduct_smul, dot_cross_eq_neg, smul_eq_mul, mul_neg]
  have a4 : (n ⨯₃ v) ⬝ᵥ b = ν * (v ⬝ᵥ e) := by
    rw [hb, dotProduct_smul, a2, smul_eq_mul]
  simp only [probeSource, probePolarization, probeMagnetization, ← hb]
  simp only [probeDisplacement, probeMagnetizing, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at h5 ⊢
  rw [a3, a4] at h5
  linear_combination -h5

private theorem probeSource_mul (τ : ℝ) (v : Space) (p : ℝ × Space) :
    probeSource (τ * c₁) (τ * c₂) E₀ B₀ n v p = τ * probeSource c₁ c₂ E₀ B₀ n v p := by
  simp only [probeSource, probePolarization, probeMagnetization, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  ring

private theorem continuous_probeSource (v : Space) :
    Continuous (probeSource c₁ c₂ E₀ B₀ n v) := by
  unfold probeSource probePolarization probeMagnetization
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, cons_val]
  fun_prop

/-- The source for the unperturbed wave. -/
private theorem probeSource_one (hn : n ⬝ᵥ n = 1) (hne : n ⬝ᵥ e₀ = 0) {v : Space}
    (hv : n ⬝ᵥ v = 0) :
    probeSource c₁ c₂ E₀ B₀ n v (1, e₀)
      = 2 * (c₁ * (e₀ ⬝ᵥ effectiveField n E₀ B₀) * (v ⬝ᵥ effectiveField n E₀ B₀)
        + c₂ * ((n ⨯₃ e₀) ⬝ᵥ effectiveField n E₀ B₀)
          * ((n ⨯₃ v) ⬝ᵥ effectiveField n E₀ B₀)) := by
  rw [dot_effectiveField e₀, dot_effectiveField v, cross_dot_effectiveField hn hne,
    cross_dot_effectiveField hn hv]
  simp only [probeSource, probePolarization, probeMagnetization, one_smul, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm v E₀, dotProduct_comm v B₀,
    dotProduct_comm (n ⨯₃ v) E₀, dotProduct_comm (n ⨯₃ v) B₀]
  ring

/-- For a polarization for which the perturbation is diagonal, the correction of the sources
along the direction of the wave and across it is balanced by the change of the index. -/
private theorem probe_bracket_eq (hn : n ⬝ᵥ n = 1) (he : e₀ ⬝ᵥ e₀ = 1) (hne : n ⬝ᵥ e₀ = 0)
    (hdiag : (c₁ - c₂) * (e₀ ⬝ᵥ effectiveField n E₀ B₀)
      * ((n ⨯₃ e₀) ⬝ᵥ effectiveField n E₀ B₀) = 0) {P M : Space}
    (hP : P = (2 * c₁ * (e₀ ⬝ᵥ effectiveField n E₀ B₀)) • E₀
      + (2 * c₂ * ((n ⨯₃ e₀) ⬝ᵥ effectiveField n E₀ B₀)) • B₀)
    (hM : M = (2 * c₁ * (e₀ ⬝ᵥ effectiveField n E₀ B₀)) • B₀
      - (2 * c₂ * ((n ⨯₃ e₀) ⬝ᵥ effectiveField n E₀ B₀)) • E₀) :
    P + n ⨯₃ M - (n ⬝ᵥ P) • n - (2 * indexShift c₁ c₂ n E₀ B₀ e₀) • e₀ = 0 := by
  set f := n ⨯₃ e₀ with hf
  have hQ1 := dot_effectiveField e₀ n E₀ B₀
  have hQ2 := cross_dot_effectiveField (E₀ := E₀) (B₀ := B₀) hn hne
  rw [← hf] at hQ1 hQ2
  have hnf : n ⬝ᵥ f = 0 := dot_self_cross n e₀
  have hff : f ⬝ᵥ f = 1 := by
    rw [hf, cross_dot_cross, hn, he, hne, one_mul, zero_mul, sub_zero]
  have hnnf : n ⨯₃ f = -e₀ := by
    rw [hf, cross_cross_eq_smul_sub_smul', hne, hn, zero_smul, one_smul, zero_sub]
  have h1 : e₀ ⬝ᵥ f = 0 := dot_cross_self n e₀
  have h2 : f ⬝ᵥ e₀ = 0 := by rw [dotProduct_comm, h1]
  have h3 : e₀ ⬝ᵥ n = 0 := by rw [dotProduct_comm, hne]
  have h4 : f ⬝ᵥ n = 0 := by rw [dotProduct_comm, hnf]
  have c1 : e₀ ⬝ᵥ (n ⨯₃ M) = -(f ⬝ᵥ M) := by rw [dot_cross_eq_neg, ← hf]
  have c2 : f ⬝ᵥ (n ⨯₃ M) = e₀ ⬝ᵥ M := by
    rw [dot_cross_eq_neg, hnnf, neg_dotProduct, neg_neg]
  have c3 : n ⬝ᵥ (n ⨯₃ M) = 0 := dot_self_cross _ _
  have eμ : indexShift c₁ c₂ n E₀ B₀ e₀ = c₁ * (e₀ ⬝ᵥ effectiveField n E₀ B₀) ^ 2
      + c₂ * (f ⬝ᵥ effectiveField n E₀ B₀) ^ 2 := rfl
  rw [eq_sum_dotProduct_smul_of_orthonormal _ (orthonormal_cross_frame hn he
    ((dotProduct_comm _ _).trans hne)) (P + n ⨯₃ M - (n ⬝ᵥ P) • n
      - (2 * indexShift c₁ c₂ n E₀ B₀ e₀) • e₀), ← hf]
  refine Finset.sum_eq_zero fun k _ => ?_
  refine smul_eq_zero_of_left ?_ _
  fin_cases k <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero, cons_val_one,
      cons_val, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, c1, c2, c3, he, hne,
      hn, h2, h3, h4]
  · rw [eμ, hP, hM]
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_comm e₀ E₀, dotProduct_comm e₀ B₀, dotProduct_comm f E₀, dotProduct_comm f B₀]
    rw [hQ1, hQ2]
    ring
  · rw [hP, hM]
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dotProduct_comm e₀ E₀, dotProduct_comm e₀ B₀, dotProduct_comm f E₀, dotProduct_comm f B₀]
    rw [hQ1, hQ2] at hdiag ⊢
    linear_combination 2 * hdiag
  · ring

/-- **The index of refraction**: let for all small `τ ≠ 0` plane waves with the wave vector
`ν(τ) n`, the frequency `1` and the electric amplitude `e(τ)` solve the linearized equations with
the constants `τc₁`, `τc₂`, and let `ν → 1` and `e → e₀`, a unit vector across `n`. Then
`(ν - 1)/τ → c₁ (e₀·Q)² + c₂ ((n×e₀)·Q)²`, and `e₀` is a polarization for which the perturbation
is diagonal. -/
theorem tendsto_index_of_isProbeSolution (hn : n ⬝ᵥ n = 1) (he : e₀ ⬝ᵥ e₀ = 1)
    (hne : n ⬝ᵥ e₀ = 0) {ν : ℝ → ℝ} {e b : ℝ → Space}
    (hsol : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), IsProbeSolution (τ * c₁) (τ * c₂) E₀ B₀
      (cosineWave 1 (ν τ • n) (e τ)) (cosineWave 1 (ν τ • n) (b τ)))
    (hν : Tendsto ν (𝓝[≠] 0) (𝓝 1)) (hlim : Tendsto e (𝓝[≠] 0) (𝓝 e₀)) :
    Tendsto (fun τ => (ν τ - 1) / τ) (𝓝[≠] 0) (𝓝 (indexShift c₁ c₂ n E₀ B₀ e₀))
      ∧ (c₁ - c₂) * (e₀ ⬝ᵥ effectiveField n E₀ B₀)
        * ((n ⨯₃ e₀) ⬝ᵥ effectiveField n E₀ B₀) = 0 := by
  set Q := effectiveField n E₀ B₀ with hQ
  set F : Space → ℝ → ℝ := fun v τ => probeSource c₁ c₂ E₀ B₀ n v (ν τ, e τ) with hF
  have hid : ∀ v : Space, n ⬝ᵥ v = 0 → ∀ᶠ τ in 𝓝[≠] (0 : ℝ),
      (1 + 2 * (τ * c₁) * fieldInvariantS E₀ B₀) * (ν τ ^ 2 - 1) * (v ⬝ᵥ e τ) = τ * F v τ := by
    intro v hv
    filter_upwards [hsol] with τ h
    rw [transverse_component_of_isProbeSolution hn hv h, probeSource_mul]
  -- its limit
  have hFlim : ∀ v : Space, n ⬝ᵥ v = 0 → Tendsto (F v) (𝓝[≠] 0)
      (𝓝 (2 * (c₁ * (e₀ ⬝ᵥ Q) * (v ⬝ᵥ Q)
        + c₂ * ((n ⨯₃ e₀) ⬝ᵥ Q) * ((n ⨯₃ v) ⬝ᵥ Q)))) := by
    intro v hv
    rw [← probeSource_one hn hne hv]
    exact ((continuous_probeSource v).tendsto (1, e₀)).comp (hν.prodMk_nhds hlim)
  have hτ : Tendsto (fun τ : ℝ => τ) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hg : Tendsto (fun τ => 1 + 2 * (τ * c₁) * fieldInvariantS E₀ B₀) (𝓝[≠] 0) (𝓝 1) := by
    have := (((hτ.mul_const c₁).const_mul 2).mul_const (fieldInvariantS E₀ B₀)).const_add 1
    simpa using this
  have hee : Tendsto (fun τ => e₀ ⬝ᵥ e τ) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous fun v : Space => e₀ ⬝ᵥ v := by
      simp only [dotProduct]
      fun_prop
    have := (hc.tendsto e₀).comp hlim
    rwa [he] at this
  have hden : Tendsto (fun τ => (1 + 2 * (τ * c₁) * fieldInvariantS E₀ B₀) * (ν τ + 1)
      * (e₀ ⬝ᵥ e τ)) (𝓝[≠] 0) (𝓝 2) := by
    have := (hg.mul (hν.add_const 1)).mul hee
    rwa [one_mul, mul_one, one_add_one_eq_two] at this
  have hmain : Tendsto (fun τ => (ν τ - 1) / τ) (𝓝[≠] 0)
      (𝓝 (indexShift c₁ c₂ n E₀ B₀ e₀)) := by
    have h := (hFlim e₀ hne).div hden two_ne_zero
    have hval : 2 * (c₁ * (e₀ ⬝ᵥ Q) * (e₀ ⬝ᵥ Q)
        + c₂ * ((n ⨯₃ e₀) ⬝ᵥ Q) * ((n ⨯₃ e₀) ⬝ᵥ Q)) / 2 = indexShift c₁ c₂ n E₀ B₀ e₀ := by
      rw [indexShift, ← hQ]
      ring
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [hid e₀ hne, hden.eventually_ne two_ne_zero, self_mem_nhdsWithin]
      with τ h1 h2 (h3 : τ ≠ 0)
    rw [Pi.div_apply, div_eq_div_iff h2 h3]
    linear_combination -h1
  refine ⟨hmain, ?_⟩
  -- the other transverse polarization
  set f := n ⨯₃ e₀ with hf
  have hnf : n ⬝ᵥ f = 0 := dot_self_cross n e₀
  have hnnf : n ⨯₃ f = -e₀ := by
    rw [hf, cross_cross_eq_smul_sub_smul', hne, hn, zero_smul, one_smul, zero_sub]
  have hfe : Tendsto (fun τ => f ⬝ᵥ e τ) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous fun v : Space => f ⬝ᵥ v := by
      simp only [dotProduct]
      fun_prop
    have := (hc.tendsto e₀).comp hlim
    rwa [dotProduct_comm f, hf, dot_cross_self] at this
  have hzero : Tendsto (F f) (𝓝[≠] 0) (𝓝 0) := by
    have h := ((hg.mul (hν.add_const 1)).mul hfe).mul hmain
    rw [mul_zero, zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hid f hnf, self_mem_nhdsWithin] with τ h1 (h3 : τ ≠ 0)
    field_simp
    linear_combination h1
  have h := tendsto_nhds_unique (hFlim f hnf) hzero
  rw [hnnf, neg_dotProduct] at h
  linear_combination h / 2

private theorem probeDisplacement_mul (τ : ℝ) (e b : Space) :
    probeDisplacement (τ * c₁) (τ * c₂) E₀ B₀ e b
      = (1 + 2 * (τ * c₁) * fieldInvariantS E₀ B₀) • e
        + (2 * (τ * c₂) * fieldInvariantP E₀ B₀) • b
        + τ • probePolarization c₁ c₂ E₀ B₀ e b := by
  simp only [probeDisplacement, probePolarization]
  module

private theorem probeMagnetizing_mul (τ : ℝ) (e b : Space) :
    probeMagnetizing (τ * c₁) (τ * c₂) E₀ B₀ e b
      = (1 + 2 * (τ * c₁) * fieldInvariantS E₀ B₀) • b
        - (2 * (τ * c₂) * fieldInvariantP E₀ B₀) • e
        + τ • probeMagnetization c₁ c₂ E₀ B₀ e b := by
  simp only [probeMagnetizing, probeMagnetization]
  module

/-- The residuals of Gauss's and Ampère's laws for the amplitudes `e = e₀ + τλn` and
`b = ν n × e` with `ν = 1 + τμ`: both have the factor `τ`. -/
private theorem probe_residuals (hn : n ⬝ᵥ n = 1) (hne : n ⬝ᵥ e₀ = 0) (τ μ lam : ℝ) :
    let ν := 1 + τ * μ
    let e := e₀ + (τ * lam) • n
    let b := ν • (n ⨯₃ e₀)
    let g := 1 + 2 * (τ * c₁) * fieldInvariantS E₀ B₀
    (ν • n) ⬝ᵥ probeDisplacement (τ * c₁) (τ * c₂) E₀ B₀ e b
        = ν * (τ * (g * lam + n ⬝ᵥ probePolarization c₁ c₂ E₀ B₀ e b))
      ∧ (ν • n) ⨯₃ probeMagnetizing (τ * c₁) (τ * c₂) E₀ B₀ e b
          + (1 : ℝ) • probeDisplacement (τ * c₁) (τ * c₂) E₀ B₀ e b
        = τ • (-(g * μ * (2 + τ * μ)) • e₀ + (g * lam) • n + probePolarization c₁ c₂ E₀ B₀ e b
          + ν • (n ⨯₃ probeMagnetization c₁ c₂ E₀ B₀ e b)) := by
  intro ν e b g
  have hnf : n ⬝ᵥ (n ⨯₃ e₀) = 0 := dot_self_cross n e₀
  have hnnf : n ⨯₃ (n ⨯₃ e₀) = -e₀ := by
    rw [cross_cross_eq_smul_sub_smul', hne, hn, zero_smul, one_smul, zero_sub]
  have hcross : n ⨯₃ e = n ⨯₃ e₀ := by
    simp only [e, map_add, map_smul, cross_self, smul_zero, add_zero]
  have hne' : n ⬝ᵥ e = τ * lam := by
    simp only [e, dotProduct_add, dotProduct_smul, hne, hn, smul_eq_mul, zero_add, mul_one]
  constructor
  · rw [probeDisplacement_mul, smul_dotProduct, smul_eq_mul, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, hne']
    simp only [b, g, dotProduct_smul, hnf, smul_eq_mul, mul_zero, add_zero]
    ring
  · rw [probeDisplacement_mul, probeMagnetizing_mul]
    simp only [b, map_add, map_sub, map_smul, LinearMap.smul_apply, one_smul, hnnf, hcross]
    simp only [e, g, ν]
    module

/-- Without perturbation the brackets of the residuals vanish, for the longitudinal component
`λ = -n·P` and the change `μ` of the index. -/
private theorem probe_residuals_zero (hn : n ⬝ᵥ n = 1) (he : e₀ ⬝ᵥ e₀ = 1)
    (hne : n ⬝ᵥ e₀ = 0)
    (hdiag : (c₁ - c₂) * (e₀ ⬝ᵥ effectiveField n E₀ B₀)
      * ((n ⨯₃ e₀) ⬝ᵥ effectiveField n E₀ B₀) = 0) :
    let lam := -(n ⬝ᵥ probePolarization c₁ c₂ E₀ B₀ e₀ (n ⨯₃ e₀));
    -(2 * indexShift c₁ c₂ n E₀ B₀ e₀) • e₀ + lam • n
      + probePolarization c₁ c₂ E₀ B₀ e₀ (n ⨯₃ e₀)
      + n ⨯₃ probeMagnetization c₁ c₂ E₀ B₀ e₀ (n ⨯₃ e₀) = 0 := by
  intro lam
  have hS : E₀ ⬝ᵥ e₀ - B₀ ⬝ᵥ (n ⨯₃ e₀) = e₀ ⬝ᵥ effectiveField n E₀ B₀ :=
    (dot_effectiveField _ _ _ _).symm
  have hP : E₀ ⬝ᵥ (n ⨯₃ e₀) + B₀ ⬝ᵥ e₀ = (n ⨯₃ e₀) ⬝ᵥ effectiveField n E₀ B₀ :=
    (cross_dot_effectiveField hn hne).symm
  have h := probe_bracket_eq hn he hne hdiag
    (P := probePolarization c₁ c₂ E₀ B₀ e₀ (n ⨯₃ e₀))
    (M := probeMagnetization c₁ c₂ E₀ B₀ e₀ (n ⨯₃ e₀))
    (by rw [probePolarization, hS, hP]) (by rw [probeMagnetization, hS, hP])
  rw [← h]
  simp only [lam]
  module

/-- A differentiable function that vanishes at `0`, times `τ`, is of the order `τ²`. -/
private theorem isBigO_smul_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ → F}
    (hu : DifferentiableAt ℝ u 0) (h0 : u 0 = 0) :
    (fun τ => τ • u τ) =O[𝓝 0] fun τ : ℝ => τ ^ 2 := by
  have hO : u =O[𝓝 0] fun τ : ℝ => τ := by simpa only [h0, sub_zero] using hu.isBigO_sub
  refine ((isBigO_refl (fun τ : ℝ => τ) _).smul hO).congr_right fun τ => ?_
  rw [smul_eq_mul, sq]

/-- **Such waves solve the equations up to second order**: for a polarization for which the
perturbation is diagonal, with `ν = 1 + τ δ`, `δ` the change of the index, there are amplitudes
`e → e₀` and `b` with Faraday's law and `∇·b = 0` exact, whose residuals in Gauss's and Ampère's
laws are of the order `τ²`. -/
theorem exists_approximate_probeSolution (hn : n ⬝ᵥ n = 1) (he : e₀ ⬝ᵥ e₀ = 1)
    (hne : n ⬝ᵥ e₀ = 0)
    (hdiag : (c₁ - c₂) * (e₀ ⬝ᵥ effectiveField n E₀ B₀)
      * ((n ⨯₃ e₀) ⬝ᵥ effectiveField n E₀ B₀) = 0) :
    let ν := fun τ : ℝ => 1 + τ * indexShift c₁ c₂ n E₀ B₀ e₀
    ∃ e b : ℝ → Space, Tendsto e (𝓝 0) (𝓝 e₀)
      ∧ (∀ τ, (ν τ • n) ⨯₃ e τ - (1 : ℝ) • b τ = 0 ∧ (ν τ • n) ⬝ᵥ b τ = 0)
      ∧ (fun τ => (ν τ • n) ⬝ᵥ probeDisplacement (τ * c₁) (τ * c₂) E₀ B₀ (e τ) (b τ))
          =O[𝓝 0] (fun τ => τ ^ 2)
      ∧ (fun τ => (ν τ • n) ⨯₃ probeMagnetizing (τ * c₁) (τ * c₂) E₀ B₀ (e τ) (b τ)
          + (1 : ℝ) • probeDisplacement (τ * c₁) (τ * c₂) E₀ B₀ (e τ) (b τ))
          =O[𝓝 0] (fun τ => τ ^ 2) := by
  intro ν
  set μ := indexShift c₁ c₂ n E₀ B₀ e₀ with hμ
  set lam := -(n ⬝ᵥ probePolarization c₁ c₂ E₀ B₀ e₀ (n ⨯₃ e₀)) with hlam
  set e : ℝ → Space := fun τ => e₀ + (τ * lam) • n with hedef
  set b : ℝ → Space := fun τ => ν τ • (n ⨯₃ e₀) with hbdef
  set g : ℝ → ℝ := fun τ => 1 + 2 * (τ * c₁) * fieldInvariantS E₀ B₀ with hg
  set P : ℝ → Space := fun τ => probePolarization c₁ c₂ E₀ B₀ (e τ) (b τ) with hP
  set M : ℝ → Space := fun τ => probeMagnetization c₁ c₂ E₀ B₀ (e τ) (b τ) with hM
  -- the brackets of the residuals, which vanish at `τ = 0`
  set X : ℝ → ℝ := fun τ => g τ * lam + n ⬝ᵥ P τ with hX
  set Y : ℝ → Space := fun τ => -(g τ * μ * (2 + τ * μ)) • e₀ + (g τ * lam) • n + P τ
    + ν τ • (n ⨯₃ M τ) with hY
  have hres := fun τ : ℝ => probe_residuals (c₁ := c₁) (c₂ := c₂) (E₀ := E₀) (B₀ := B₀)
    hn hne τ μ lam
  have hcross : ∀ τ, n ⨯₃ e τ = n ⨯₃ e₀ := fun τ => by
    simp only [hedef, map_add, map_smul, cross_self, smul_zero, add_zero]
  have hnb : ∀ τ, n ⬝ᵥ b τ = 0 := fun τ => by
    rw [hbdef, dotProduct_smul, dot_self_cross, smul_zero]
  have hν0 : ν 0 = 1 := by simp [ν]
  have he0 : e 0 = e₀ := by simp [hedef]
  have hb0 : b 0 = n ⨯₃ e₀ := by simp only [hbdef, hν0, one_smul]
  have hg0 : g 0 = 1 := by simp [hg]
  have hX0 : X 0 = 0 := by
    simp only [hX, hP, hg0, he0, hb0, one_mul, hlam, neg_add_cancel]
  have hY0 : Y 0 = 0 := by
    have h := probe_residuals_zero (c₁ := c₁) (c₂ := c₂) hn he hne hdiag
    simp only [← hμ, ← hlam] at h
    rw [← h]
    simp only [hY, hP, hM, hg0, hν0, he0, hb0, one_mul, one_smul, zero_mul, add_zero]
    module
  have hediff : Differentiable ℝ e := by
    simp only [hedef]
    fun_prop
  have hνdiff : Differentiable ℝ ν := by
    simp only [ν]
    fun_prop
  have hbdiff : Differentiable ℝ b := hνdiff.smul_const _
  have hdot : ∀ (a : Space) (u : ℝ → Space), Differentiable ℝ u →
      Differentiable ℝ fun τ => a ⬝ᵥ u τ := fun a u hu => by
    have hu' := fun i => differentiable_pi.1 hu i
    simp only [dotProduct]
    fun_prop
  have hδS : Differentiable ℝ fun τ => E₀ ⬝ᵥ e τ - B₀ ⬝ᵥ b τ :=
    (hdot _ _ hediff).sub (hdot _ _ hbdiff)
  have hδP : Differentiable ℝ fun τ => E₀ ⬝ᵥ b τ + B₀ ⬝ᵥ e τ :=
    (hdot _ _ hbdiff).add (hdot _ _ hediff)
  have hPd : Differentiable ℝ P := by
    simp only [hP, probePolarization]
    fun_prop
  have hMd : Differentiable ℝ M := by
    simp only [hM, probeMagnetization]
    fun_prop
  have hgd : Differentiable ℝ g := by
    simp only [hg]
    fun_prop
  have hXd : Differentiable ℝ X := (hgd.mul_const lam).add (hdot _ _ hPd)
  have hYd : Differentiable ℝ Y := by
    have hcr : Differentiable ℝ fun τ => n ⨯₃ M τ :=
      (LinearMap.toContinuousLinearMap (crossProduct n)).differentiable.comp hMd
    simp only [hY]
    fun_prop
  refine ⟨e, b, ?_, fun τ => ⟨?_, ?_⟩, ?_, ?_⟩
  · have := hediff.continuous.tendsto 0
    rwa [he0] at this
  · rw [map_smul, LinearMap.smul_apply, one_smul, hcross, hbdef, sub_self]
  · rw [smul_dotProduct, hnb, smul_zero]
  · have hνX : DifferentiableAt ℝ (fun τ => ν τ * X τ) 0 := (hνdiff 0).mul (hXd 0)
    refine (isBigO_smul_sq hνX (by rw [hX0, mul_zero])).congr_left fun τ => ?_
    rw [smul_eq_mul, mul_left_comm]
    exact ((hres τ).1).symm
  · refine (isBigO_smul_sq (hYd 0) hY0).congr_left fun τ => ?_
    exact ((hres τ).2).symm

/-- **Exact families exist**: on a magnetic field `B z`, for a wave along `n ⊥ z` with its
electric field along `z`, `ν² = 1 + 2τc₂B²/(1 - τc₁B²)`. So the hypotheses of
`tendsto_index_of_isProbeSolution` can be satisfied. -/
theorem exists_probeSolution_family {z : Space} (h : IsTransverseFrame n z) (c₁ c₂ B : ℝ) :
    ∃ (ν : ℝ → ℝ) (b : ℝ → Space), Tendsto ν (𝓝[≠] 0) (𝓝 1)
      ∧ ∀ᶠ τ in 𝓝[≠] (0 : ℝ), IsProbeSolution (τ * c₁) (τ * c₂) 0 (B • z)
        (cosineWave 1 (ν τ • n) z) (cosineWave 1 (ν τ • n) (b τ)) := by
  set g : ℝ → ℝ := fun τ => 1 - τ * c₁ * B ^ 2 with hg
  set r : ℝ → ℝ := fun τ => 1 + 2 * (τ * c₂) * B ^ 2 / g τ with hr
  have hgc : Continuous g := by fun_prop
  have hg0 : g 0 = 1 := by simp [hg]
  have hrc : ContinuousAt r 0 :=
    continuousAt_const.add ((Continuous.continuousAt (by fun_prop)).div hgc.continuousAt
      (by rw [hg0]; exact one_ne_zero))
  have hr0 : r 0 = 1 := by simp [hr]
  have hν : Tendsto (fun τ => √(r τ)) (𝓝[≠] 0) (𝓝 1) := by
    have := hrc.sqrt.tendsto
    rw [hr0, sqrt_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ⟨fun τ => √(r τ), fun τ => √(r τ) • (n ⨯₃ z), hν, ?_⟩
  have hgpos : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < g τ :=
    hgc.continuousAt.eventually_const_lt (by rw [hg0]; exact one_pos)
  have hrpos : ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < r τ :=
    hrc.eventually_const_lt (by rw [hr0]; exact one_pos)
  filter_upwards [nhdsWithin_le_nhds hgpos, nhdsWithin_le_nhds hrpos] with τ h1 h2
  have hn0 : n ≠ 0 := fun h0 => by
    have := h.unit_dir
    rw [h0, zero_dotProduct] at this
    exact zero_ne_one this
  set ν := √(r τ) with hνdef
  have hν2 : ν ^ 2 * g τ = g τ + 2 * (τ * c₂) * B ^ 2 := by
    rw [hνdef, sq_sqrt h2.le]
    simp only [hr]
    rw [add_mul, one_mul, div_mul_cancel₀ _ h1.ne']
  have hS : fieldInvariantS 0 (B • z) = -(B ^ 2) / 2 := by
    rw [fieldInvariantS, zero_dotProduct, smul_dotProduct, dotProduct_smul, h.unit_field,
      smul_eq_mul, smul_eq_mul]
    ring
  have hP : fieldInvariantP 0 (B • z) = 0 := by rw [fieldInvariantP, zero_dotProduct]
  have hzc : z ⬝ᵥ (n ⨯₃ z) = 0 := dot_cross_self n z
  have hd : probeDisplacement (τ * c₁) (τ * c₂) 0 (B • z) z (ν • (n ⨯₃ z))
      = (ν ^ 2 * g τ) • z := by
    rw [hν2, probeDisplacement, hS, hP]
    simp only [zero_dotProduct, smul_zero, add_zero, zero_add, smul_dotProduct,
      h.unit_field, smul_eq_mul, mul_one, smul_smul, hg]
    module
  have hm : probeMagnetizing (τ * c₁) (τ * c₂) 0 (B • z) z (ν • (n ⨯₃ z))
      = (g τ * ν) • (n ⨯₃ z) := by
    rw [probeMagnetizing, hS, hP]
    simp only [zero_dotProduct, smul_zero, zero_smul, sub_zero, smul_dotProduct,
      dotProduct_smul, hzc, smul_eq_mul, mul_zero, sub_self, smul_smul, hg]
    module
  have hcc : n ⨯₃ (n ⨯₃ z) = -z := by
    rw [cross_cross_eq_smul_sub_smul', h.orth, h.unit_dir, zero_smul, one_smul, zero_sub]
  have hν0 : ν ≠ 0 := (sqrt_pos.2 h2).ne'
  rw [isProbeSolution_cosineWave_iff, hd, hm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, h.orth, smul_zero, smul_zero]
  · simp only [map_smul, LinearMap.smul_apply, hcc, one_smul]
    module
  · rw [smul_dotProduct, dotProduct_smul, dot_self_cross, smul_zero, smul_zero]
  · rw [map_smul, LinearMap.smul_apply, one_smul, sub_self]

end PhysicsMath.ParticlePhysics.LightByLight
