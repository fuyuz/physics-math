module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import PhysicsMath.ParticlePhysics.ChiralSymmetry.ChiralGroup
public import PhysicsMath.ParticlePhysics.Electroweak.Goldstone

/-!
# The linear sigma model: the vacuum and the masses

The potential of Gell-Mann and Lévy for `φ = (σ, π)` is `V = (λ/4)(|φ|² - v²)² - c σ`. Without the
term `c σ` it is invariant under `SU(2) × SU(2)`, and its minima form the sphere `|φ| = v`; the
three directions along the sphere cost no energy (Goldstone). With `c > 0` there is exactly one
minimum `(f, 0)`, and the pions have the mass `m_π² = c/f` exactly.

## Physical assumptions
None. The potential is an input that describes the system; the results are statements about it, as
a classical potential (tree level). Quantum corrections are not computed.

## Main definitions
- `sigmaPotential lam v c`
- `vacuumValue lam v c`: the value `f` of `σ` at the minimum
- `pionMassSq`, `sigmaMassSq`

## Main results
- `sigmaPotential_chiralAction`: the symmetry for `c = 0`
- `isMin_sigmaPotential_zero_iff`: for `c = 0` the minima are the sphere `|φ| = v`
- `sigmaPotential_vacuum_lt`, `isLocalMin_sigmaPotential_iff`: for `c > 0` exactly one minimum
- `vacuumValue_spec`, `eq_vacuumValue`, `lt_vacuumValue`, `tendsto_vacuumValue`
- `hessian_vacuum`: **the masses**, `m_π² = c/f` three times and `m_σ² = 2λf² + m_π²`
- `hessian_goldstone`: for `c = 0` the massless pions are a case of Goldstone's theorem
- `sigmaPotential_expand`: the potential around the minimum, with the couplings of `σ` to the pions

## Not covered
Loops; Goldstone's theorem for a quantum field.

## References
- M. Gell-Mann, M. Lévy, *The axial vector current in beta decay*, Nuovo Cimento 16, 705 (1960)
- J. Goldstone, *Field theories with « superconductor » solutions*, Nuovo Cimento 19, 154 (1961)
- J. Goldstone, A. Salam, S. Weinberg, *Broken Symmetries*, Phys. Rev. 127, 965 (1962)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ChiralSymmetry

open Matrix Set Filter PhysicsMath.ParticlePhysics.Electroweak
open scoped Topology ContDiff

variable {lam v c f : ℝ}

/-- **The potential** `(λ/4)(σ² + π² - v²)² - c σ` of the linear sigma model. -/
noncomputable def sigmaPotential (lam v c : ℝ) (φ : Fin 4 → ℝ) : ℝ :=
  lam / 4 * (fieldSq φ - v ^ 2) ^ 2 - c * φ 0

/-- For `c = 0` the potential is invariant under `SU(2) × SU(2)`. -/
theorem sigmaPotential_chiralAction {L R : Matrix (Fin 2) (Fin 2) ℂ}
    (hL : L ∈ specialUnitaryGroup (Fin 2) ℂ) (hR : R ∈ specialUnitaryGroup (Fin 2) ℂ)
    (φ : Fin 4 → ℝ) :
    sigmaPotential lam v 0 (chiralAction L R φ) = sigmaPotential lam v 0 φ := by
  simp only [sigmaPotential, fieldSq_chiralAction hL hR, zero_mul]

/-- **The minima for `c = 0`** are the points of the sphere `σ² + π² = v²`. -/
theorem isMin_sigmaPotential_zero_iff (hlam : 0 < lam) (φ : Fin 4 → ℝ) :
    (∀ ψ, sigmaPotential lam v 0 φ ≤ sigmaPotential lam v 0 ψ) ↔ fieldSq φ = v ^ 2 := by
  have hv : fieldSq (Pi.single 0 v) = v ^ 2 := by simp [fieldSq_eq]
  have hnonneg : ∀ ψ, 0 ≤ sigmaPotential lam v 0 ψ := fun ψ => by
    rw [sigmaPotential, zero_mul, sub_zero]
    positivity
  have hzero : ∀ ψ, fieldSq ψ = v ^ 2 → sigmaPotential lam v 0 ψ = 0 := fun ψ h => by
    simp [sigmaPotential, h]
  refine ⟨fun h => ?_, fun h ψ => (hzero φ h).trans_le (hnonneg ψ)⟩
  have h0 := le_antisymm ((h _).trans_eq (hzero _ hv)) (hnonneg φ)
  rw [sigmaPotential, zero_mul, sub_zero, mul_eq_zero, pow_eq_zero_iff two_ne_zero,
    sub_eq_zero] at h0
  exact h0.resolve_left (by positivity)

/-! ### The value of `σ` at the minimum -/

/-- The positive solution `f` of `λ f (f² - v²) = c`, the value of `σ` at the minimum. It is
characterized by `vacuumValue_spec` and `eq_vacuumValue` for `λ, v > 0` and `c ≥ 0`. -/
noncomputable def vacuumValue (lam v c : ℝ) : ℝ :=
  Classical.epsilon fun f => v ≤ f ∧ lam * f * (f ^ 2 - v ^ 2) = c

/-- The solution exists, between `v` and `v + c/(2λv²)`. -/
private theorem exists_vacuum (hlam : 0 < lam) (hv : 0 < v) (hc : 0 ≤ c) :
    ∃ f ∈ Icc v (v + c / (2 * lam * v ^ 2)), lam * f * (f ^ 2 - v ^ 2) = c := by
  set d := c / (2 * lam * v ^ 2) with hd
  have hd0 : 0 ≤ d := by positivity
  have hcd : c = lam * v * d * (2 * v) := by
    rw [hd]
    field_simp
  have hcont : ContinuousOn (fun f => lam * f * (f ^ 2 - v ^ 2)) (Icc v (v + d)) := by fun_prop
  refine intermediate_value_Icc (by linarith) hcont ⟨by simpa using hc, ?_⟩
  have h : (v + d) ^ 2 - v ^ 2 = d * (2 * v + d) := by ring
  rw [h, hcd]
  have h1 : lam * v * d ≤ lam * (v + d) * d := by gcongr; linarith
  calc lam * v * d * (2 * v) ≤ lam * (v + d) * d * (2 * v + d) :=
        mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    _ = lam * (v + d) * (d * (2 * v + d)) := by ring

/-- `f ≥ v` and `λ f (f² - v²) = c`. -/
theorem vacuumValue_spec (hlam : 0 < lam) (hv : 0 < v) (hc : 0 ≤ c) :
    v ≤ vacuumValue lam v c ∧
      lam * vacuumValue lam v c * (vacuumValue lam v c ^ 2 - v ^ 2) = c := by
  refine Classical.epsilon_spec (p := fun f => v ≤ f ∧ lam * f * (f ^ 2 - v ^ 2) = c) ?_
  obtain ⟨f, hf, h⟩ := exists_vacuum hlam hv hc
  exact ⟨f, hf.1, h⟩

theorem vacuumValue_pos (hlam : 0 < lam) (hv : 0 < v) (hc : 0 ≤ c) : 0 < vacuumValue lam v c :=
  hv.trans_le (vacuumValue_spec hlam hv hc).1

/-- **It is the only positive solution.** -/
theorem eq_vacuumValue (hlam : 0 < lam) (hv : 0 < v) (hc : 0 ≤ c) (hf : 0 < f)
    (h : lam * f * (f ^ 2 - v ^ 2) = c) : f = vacuumValue lam v c := by
  obtain ⟨hv', h'⟩ := vacuumValue_spec hlam hv hc
  have hvf : v ≤ f := by
    by_contra hlt
    rw [not_le] at hlt
    have : lam * f * (f ^ 2 - v ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hlam hf) (by nlinarith)
    linarith
  have hmono : StrictMonoOn (fun f => lam * f * (f ^ 2 - v ^ 2)) (Ici v) := by
    intro a (ha : v ≤ a) b (hb : v ≤ b) hab
    have hfac : lam * b * (b ^ 2 - v ^ 2) - lam * a * (a ^ 2 - v ^ 2)
        = lam * ((b - a) * (b ^ 2 + a * b + a ^ 2 - v ^ 2)) := by ring
    have h1 : v ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hv.le ha 2
    have h2 : 0 < b ^ 2 + a * b := by
      have : 0 < b := hv.trans_le hb
      have : 0 < a := hv.trans_le ha
      positivity
    exact sub_pos.1 (hfac ▸ mul_pos hlam (mul_pos (sub_pos.2 hab) (by linarith)))
  exact hmono.injOn hvf hv' (h.trans h'.symm)

/-- With `c > 0` the minimum lies beyond `v`. -/
theorem lt_vacuumValue (hlam : 0 < lam) (hv : 0 < v) (hc : 0 < c) : v < vacuumValue lam v c := by
  obtain ⟨h1, h2⟩ := vacuumValue_spec hlam hv hc.le
  refine h1.lt_of_ne fun h => hc.ne ?_
  rw [← h, sub_self, mul_zero] at h2
  exact h2

/-- **`f → v` for `c → 0`.** -/
theorem tendsto_vacuumValue (hlam : 0 < lam) (hv : 0 < v) :
    Tendsto (vacuumValue lam v) (𝓝[≥] 0) (𝓝 v) := by
  have hub : Tendsto (fun c => v + c / (2 * lam * v ^ 2)) (𝓝[≥] 0) (𝓝 v) := by
    have h : Continuous fun c => v + c / (2 * lam * v ^ 2) := by fun_prop
    exact (h.tendsto' 0 v (by simp)).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with c hc
    exact (vacuumValue_spec hlam hv hc).1
  · filter_upwards [self_mem_nhdsWithin] with c (hc : 0 ≤ c)
    obtain ⟨f, hf, h⟩ := exists_vacuum hlam hv hc
    rw [← eq_vacuumValue hlam hv hc (hv.trans_le hf.1) h]
    exact hf.2

/-! ### The minimum for `c > 0` -/

/-- The difference of the potential to its value at `(f, 0)`, where `λ f (f² - v²) = c`. -/
theorem sigmaPotential_sub_vacuum (h : lam * f * (f ^ 2 - v ^ 2) = c) (φ : Fin 4 → ℝ) :
    sigmaPotential lam v c φ - sigmaPotential lam v c (Pi.single 0 f)
      = lam / 4 * (fieldSq φ - f ^ 2) ^ 2
        + lam * (f ^ 2 - v ^ 2) / 2 * ((φ 0 - f) ^ 2 + φ 1 ^ 2 + φ 2 ^ 2 + φ 3 ^ 2) := by
  have hf : fieldSq (Pi.single 0 f) = f ^ 2 := by simp [fieldSq_eq]
  rw [sigmaPotential, sigmaPotential, hf, Pi.single_eq_same, ← h, fieldSq_eq]
  ring

/-- **The minimum for `c > 0`** is at `(f, 0)`, and only there. -/
theorem sigmaPotential_vacuum_lt (hlam : 0 < lam) (hv : 0 < v) (hc : 0 < c) {φ : Fin 4 → ℝ}
    (hφ : φ ≠ Pi.single 0 (vacuumValue lam v c)) :
    sigmaPotential lam v c (Pi.single 0 (vacuumValue lam v c)) < sigmaPotential lam v c φ := by
  set f := vacuumValue lam v c with hf
  have h := (vacuumValue_spec hlam hv hc.le).2
  have hvf := lt_vacuumValue hlam hv hc
  rw [← hf] at h hvf
  have hD : 0 < f ^ 2 - v ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hvf hv.le two_ne_zero)
  have hsq : 0 < (φ 0 - f) ^ 2 + φ 1 ^ 2 + φ 2 ^ 2 + φ 3 ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun h0 => hφ ?_
    have h1 := sq_nonneg (φ 0 - f)
    have h2 := sq_nonneg (φ 1)
    have h3 := sq_nonneg (φ 2)
    have h4 := sq_nonneg (φ 3)
    have e0 : φ 0 = f :=
      sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) h1))
    have e1 : φ 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) h2)
    have e2 : φ 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) h3)
    have e3 : φ 3 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) h4)
    funext i
    fin_cases i <;> simp [e0, e1, e2, e3]
  have hpos : 0 < lam * (f ^ 2 - v ^ 2) / 2 := by positivity
  rw [← sub_pos, sigmaPotential_sub_vacuum h]
  exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hpos hsq)

/-! ### Derivatives -/

theorem hasFDerivAt_fieldSq (φ : Fin 4 → ℝ) :
    HasFDerivAt fieldSq (∑ i, (2 * φ i) • (ContinuousLinearMap.proj i :
      (Fin 4 → ℝ) →L[ℝ] ℝ)) φ := by
  refine HasFDerivAt.fun_sum fun i _ => ?_
  simpa using (hasFDerivAt_apply (𝕜 := ℝ) i φ).pow 2

/-- The partial derivatives `∂V/∂φ_i`. -/
noncomputable def sigmaPotentialGrad (lam v c : ℝ) (φ : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  lam * (fieldSq φ - v ^ 2) * φ i - c * (Pi.single 0 1 : Fin 4 → ℝ) i

theorem hasFDerivAt_sigmaPotential (φ : Fin 4 → ℝ) :
    HasFDerivAt (sigmaPotential lam v c)
      (∑ i, sigmaPotentialGrad lam v c φ i • (ContinuousLinearMap.proj i :
        (Fin 4 → ℝ) →L[ℝ] ℝ)) φ := by
  have h := ((((hasFDerivAt_fieldSq φ).sub_const (v ^ 2)).pow 2).const_mul (lam / 4)).sub
    ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) φ).const_mul c)
  refine h.congr_fderiv ?_
  ext k
  simp [sigmaPotentialGrad, Pi.single_apply, Fin.sum_univ_four]
  ring

theorem fderiv_sigmaPotential (φ h : Fin 4 → ℝ) :
    fderiv ℝ (sigmaPotential lam v c) φ h
      = lam * (fieldSq φ - v ^ 2) * (φ ⬝ᵥ h) - c * h 0 := by
  rw [(hasFDerivAt_sigmaPotential φ).fderiv]
  simp [sigmaPotentialGrad, dotProduct, Fin.sum_univ_four, Pi.single_apply]
  ring

/-- **The second derivative** of the potential. -/
theorem hessian_sigmaPotential (φ h k : Fin 4 → ℝ) :
    fderiv ℝ (fderiv ℝ (sigmaPotential lam v c)) φ h k
      = lam * (fieldSq φ - v ^ 2) * (h ⬝ᵥ k) + 2 * lam * (φ ⬝ᵥ h) * (φ ⬝ᵥ k) := by
  have hg : ∀ i : Fin 4, HasFDerivAt (fun ψ => sigmaPotentialGrad lam v c ψ i)
      ((lam * (fieldSq φ - v ^ 2)) • (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ)
        + φ i • (lam • ∑ j, (2 * φ j) • (ContinuousLinearMap.proj j :
          (Fin 4 → ℝ) →L[ℝ] ℝ))) φ := fun i =>
    ((((hasFDerivAt_fieldSq φ).sub_const (v ^ 2)).const_mul lam).mul
      (hasFDerivAt_apply (𝕜 := ℝ) i φ)).sub_const _
  have hfd : fderiv ℝ (sigmaPotential lam v c)
      = fun ψ => ∑ i, sigmaPotentialGrad lam v c ψ i • (ContinuousLinearMap.proj i :
        (Fin 4 → ℝ) →L[ℝ] ℝ) :=
    funext fun ψ => (hasFDerivAt_sigmaPotential ψ).fderiv
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hg i).smul_const (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ)
  rw [hfd, h2.fderiv]
  simp [dotProduct, Fin.sum_univ_four]
  ring

/-! ### The masses -/

/-- The square of the mass of the pions, `λ (f² - v²)`. -/
noncomputable def pionMassSq (lam v c : ℝ) : ℝ := lam * (vacuumValue lam v c ^ 2 - v ^ 2)

/-- The square of the mass of `σ`, `λ (3f² - v²)`. -/
noncomputable def sigmaMassSq (lam v c : ℝ) : ℝ := lam * (3 * vacuumValue lam v c ^ 2 - v ^ 2)

/-- **`m_π² = c/f`, exactly.** -/
theorem pionMassSq_eq (hlam : 0 < lam) (hv : 0 < v) (hc : 0 ≤ c) :
    pionMassSq lam v c = c / vacuumValue lam v c := by
  rw [pionMassSq, eq_div_iff (vacuumValue_pos hlam hv hc).ne']
  linear_combination (vacuumValue_spec hlam hv hc).2

/-- **`m_σ² = 2λf² + m_π²`.** -/
theorem sigmaMassSq_eq (lam v c : ℝ) :
    sigmaMassSq lam v c = 2 * lam * vacuumValue lam v c ^ 2 + pionMassSq lam v c := by
  rw [sigmaMassSq, pionMassSq]
  ring

/-- **The masses**: the second derivative of the potential at the minimum is diagonal, with `m_σ²`
in the direction of `σ` and `m_π²` in the three directions of the pions. -/
theorem hessian_vacuum (h k : Fin 4 → ℝ) :
    fderiv ℝ (fderiv ℝ (sigmaPotential lam v c))
        (Pi.single 0 (vacuumValue lam v c)) h k
      = sigmaMassSq lam v c * (h 0 * k 0)
        + pionMassSq lam v c * (h 1 * k 1 + h 2 * k 2 + h 3 * k 3) := by
  have hf : fieldSq (Pi.single 0 (vacuumValue lam v c)) = vacuumValue lam v c ^ 2 := by
    simp [fieldSq_eq]
  rw [hessian_sigmaPotential, hf, single_dotProduct, single_dotProduct, sigmaMassSq,
    pionMassSq, dotProduct, Fin.sum_univ_four]
  ring

/-- For `c = 0` the minimum is at `f = v` and the pions are massless. -/
theorem vacuumValue_zero (hlam : 0 < lam) (hv : 0 < v) : vacuumValue lam v 0 = v :=
  (eq_vacuumValue hlam hv le_rfl hv (by rw [sub_self, mul_zero])).symm

theorem pionMassSq_zero (hlam : 0 < lam) (hv : 0 < v) : pionMassSq lam v 0 = 0 := by
  rw [pionMassSq, vacuumValue_zero hlam hv, sub_self, mul_zero]

/-- **Goldstone's theorem** for this model: for `c = 0` the directions into which the chiral group
moves the point `(v, 0)` are in the kernel of the second derivative. -/
theorem hessian_goldstone (β α : Fin 3 → ℝ) :
    fderiv ℝ (fderiv ℝ (sigmaPotential lam v 0)) (Pi.single 0 v)
      (chiralGenerator β α (Pi.single 0 v)) = 0 := by
  refine goldstone (V := sigmaPotential lam v 0) ?_ (chiralGenerator β α) (fun φ => ?_) ?_
  · have h : ContDiff ℝ 2 fieldSq := by
      unfold fieldSq
      fun_prop
    unfold sigmaPotential
    fun_prop
  · have h : φ ⬝ᵥ chiralGenerator β α φ = 0 := by
      simp [chiralGenerator_apply, dotProduct, Fin.sum_univ_four]
      ring
    rw [fderiv_sigmaPotential, h, mul_zero, zero_mul, sub_zero]
  · have hv : fieldSq (Pi.single 0 v) = v ^ 2 := by simp [fieldSq_eq]
    ext h
    rw [fderiv_sigmaPotential, hv, sub_self, mul_zero, zero_mul, zero_mul, sub_zero, zero_apply]

/-- **The potential around the minimum**, `σ = f + s`: the masses, the coupling `λ f` of `s` to
`s² + π²` and the quartic coupling `λ/4`. -/
theorem sigmaPotential_expand (h : lam * f * (f ^ 2 - v ^ 2) = c) (s : ℝ) (p : Fin 3 → ℝ) :
    sigmaPotential lam v c (Fin.cons (f + s) p)
      = sigmaPotential lam v c (Pi.single 0 f)
        + lam * (3 * f ^ 2 - v ^ 2) / 2 * s ^ 2
        + lam * (f ^ 2 - v ^ 2) / 2 * (∑ a, p a ^ 2)
        + lam * f * s * (s ^ 2 + ∑ a, p a ^ 2)
        + lam / 4 * (s ^ 2 + ∑ a, p a ^ 2) ^ 2 := by
  have h0 : (Fin.cons (f + s) p : Fin 4 → ℝ) 0 = f + s := rfl
  have h1 : (Fin.cons (f + s) p : Fin 4 → ℝ) 1 = p 0 := rfl
  have h2 : (Fin.cons (f + s) p : Fin 4 → ℝ) 2 = p 1 := rfl
  have h3 : (Fin.cons (f + s) p : Fin 4 → ℝ) 3 = p 2 := rfl
  have hf : fieldSq (Pi.single 0 f) = f ^ 2 := by simp [fieldSq_eq]
  rw [sigmaPotential, sigmaPotential, hf, fieldSq_eq, h0, h1, h2, h3, Pi.single_eq_same, ← h,
    Fin.sum_univ_three]
  ring

/-- **The minimum is the only local minimum** for `c > 0`. -/
theorem isLocalMin_sigmaPotential_iff (hlam : 0 < lam) (hv : 0 < v) (hc : 0 < c)
    (φ : Fin 4 → ℝ) :
    IsLocalMin (sigmaPotential lam v c) φ ↔ φ = Pi.single 0 (vacuumValue lam v c) := by
  constructor
  swap
  · rintro rfl
    refine Eventually.of_forall fun ψ => ?_
    rcases eq_or_ne ψ (Pi.single 0 (vacuumValue lam v c)) with rfl | h
    · exact le_rfl
    · exact (sigmaPotential_vacuum_lt hlam hv hc h).le
  intro hmin
  have hcrit : ∀ i, sigmaPotentialGrad lam v c φ i = 0 := by
    intro i
    have h := DFunLike.congr_fun (hmin.hasFDerivAt_eq_zero (hasFDerivAt_sigmaPotential φ))
      (Pi.single i 1)
    simpa [Pi.single_apply] using h
  have h0 : lam * (fieldSq φ - v ^ 2) * φ 0 = c := by
    have h := hcrit 0
    rwa [sigmaPotentialGrad, Pi.single_eq_same, mul_one, sub_eq_zero] at h
  have hD : fieldSq φ - v ^ 2 ≠ 0 := fun h => hc.ne (by rw [← h0, h, mul_zero, zero_mul])
  have hpi : ∀ i : Fin 4, i ≠ 0 → φ i = 0 := by
    intro i hi
    have h := hcrit i
    rw [sigmaPotentialGrad, Pi.single_eq_of_ne hi, mul_zero, sub_zero, mul_eq_zero] at h
    exact h.resolve_left (mul_ne_zero hlam.ne' hD)
  have hφ : φ = Pi.single 0 (φ 0) := by
    funext i
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi, hpi i hi]
  have hsq : fieldSq φ = φ 0 ^ 2 := by
    rw [fieldSq_eq, hpi 1 (by decide), hpi 2 (by decide), hpi 3 (by decide)]
    ring
  rw [hsq] at h0 hD
  rcases lt_trichotomy (φ 0) 0 with hneg | hz | hpos
  swap
  · exact absurd (by rw [← h0, hz, mul_zero]) hc.ne
  swap
  · rw [hφ, ← eq_vacuumValue hlam hv hc.le hpos (by rw [← h0]; ring)]
  -- a negative solution is not a minimum: the potential falls in the direction of a pion
  exfalso
  have hD0 : φ 0 ^ 2 - v ^ 2 < 0 := by
    by_contra h
    exact hc.not_ge (h0 ▸ mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hlam.le (not_lt.1 h)) hneg.le)
  have hline : Tendsto (fun t : ℝ => φ + Pi.single 1 t) (𝓝 0) (𝓝 φ) := by
    have h : Continuous fun t : ℝ => φ + Pi.single (M := fun _ : Fin 4 => ℝ) 1 t :=
      continuous_const.add (continuous_single (A := fun _ : Fin 4 => ℝ) 1)
    exact h.tendsto' 0 φ (by rw [Pi.single_zero, add_zero])
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), sigmaPotential lam v c φ
      ≤ sigmaPotential lam v c (φ + Pi.single 1 t) :=
    (hline.eventually hmin).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ^ 2 < -2 * (φ 0 ^ 2 - v ^ 2) := by
    have h : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 0) :=
      (continuous_pow 2).tendsto' 0 0 (zero_pow two_ne_zero)
    exact (h.eventually_lt_const (by linarith)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht1, ht2⟩, ht0⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have hdiff : sigmaPotential lam v c (φ + Pi.single 1 t) - sigmaPotential lam v c φ
      = lam / 4 * (t ^ 2 * (t ^ 2 + 2 * (φ 0 ^ 2 - v ^ 2))) := by
    have e : fieldSq (φ + Pi.single 1 t) = φ 0 ^ 2 + t ^ 2 := by
      simp [fieldSq_eq, hpi 1 (by decide), hpi 2 (by decide), hpi 3 (by decide)]
    have e0 : (φ + Pi.single 1 t : Fin 4 → ℝ) 0 = φ 0 := by
      rw [Pi.add_apply, Pi.single_eq_of_ne (by decide), add_zero]
    rw [sigmaPotential, sigmaPotential, e, e0, hsq]
    ring
  have ht : 0 < t ^ 2 := pow_two_pos_of_ne_zero ht0
  have : lam / 4 * (t ^ 2 * (t ^ 2 + 2 * (φ 0 ^ 2 - v ^ 2))) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg ht (by linarith))
  linarith

end PhysicsMath.ParticlePhysics.ChiralSymmetry
