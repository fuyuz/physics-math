module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import PhysicsMath.AtomicPhysics.ResonantCollisions.EfimovExponent
public import PhysicsMath.AtomicPhysics.ResonantCollisions.EfimovSpectrum
public import PhysicsMath.AtomicPhysics.ResonantCollisions.FaddeevAnsatz

/-!
# Three identical bosons at the resonance: the condition at contact

For the wave function `ψ` of `FaddeevAnsatz.lean`, a zero-range interaction with an infinite
scattering length asks that `ψ - C(ρ)/|r| → 0` as `r → 0`. As `r → 0` at fixed `ρ ≠ 0`,

`ψ - χ(0, |ρ|)/(|r||ρ|) → ∂_aχ(0, |ρ|)/|ρ| + (8/√3) χ(√3|ρ|/2, |ρ|/2)/|ρ|²`,

and the right side has to vanish. For `χ = f(R) φ(θ)` this says `φ'(π/2) = (8/√3) φ(π/6)`, which
for `φ = sinh(sθ)` is Efimov's equation.

## Physical assumptions
- Input: those of `FaddeevAnsatz.lean`, and the condition of Bethe and Peierls at each contact with
  `a = ±∞` (an idealization of zero range).

## Not covered
The square integrability of `ψ` on `ℝ⁶`, a finite scattering length, the three-body parameter
(see `EfimovSpectrum.lean`: without a condition at `R = 0` every negative energy has a solution),
and the self-adjoint Hamiltonian.

## Main definitions
- `IsUnitaryContact`

## Main results
- `tendsto_faddeevWave`, `tendsto_faddeevWave_hyperProduct`: the behavior at contact
- `isUnitaryContact_sinh_iff`, `isUnitaryContact_sin_iff`: **Efimov's equation**
- `isFaddeevComponent_hyperProduct`
- `exists_efimov_three_body`: a solution of the equation and of the conditions at contact

## References
- V. Efimov, *Energy levels arising from resonant two-body forces in a three-body system*,
  Phys. Lett. B **33**, 563 (1970)
- H. Bethe, R. Peierls, *Quantum theory of the diplon*, Proc. R. Soc. Lond. A **148**, 146 (1935)
- E. Braaten, H.-W. Hammer, *Universality in few-body systems with large scattering length*,
  Phys. Rep. **428**, 259 (2006)
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.AtomicPhysics.ResonantCollisions

open Mathematics

/-! ### The behavior at contact -/

private theorem radius_pair_at_zero {y : Fin 3 → ℝ} {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (h1 : p.1 = (√3 / 2) • y ∨ p.1 = (-(√3 / 2)) • y) (h2 : p.2 = (-(1 / 2) : ℝ) • y) :
    radius p.1 = √3 / 2 * radius y ∧ radius p.2 = radius y / 2 := by
  have h : |√3 / 2| = √3 / 2 := abs_of_nonneg (by positivity)
  refine ⟨?_, ?_⟩
  · rcases h1 with h1 | h1
    · rw [h1, radius_smul, h]
    · rw [h1, radius_smul, abs_neg, h]
  · rw [h2, radius_smul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring

/-- **The behavior at contact**: if `χ(a, b) = c + a d + o(a)` at `b = |ρ|`, then
`ψ - c/(|r||ρ|)` tends to `d/|ρ| + (8/√3) χ(√3|ρ|/2, |ρ|/2)/|ρ|²`. -/
theorem tendsto_faddeevWave {χ : ℝ → ℝ → ℝ} {y : Fin 3 → ℝ} {c d : ℝ} (hy : y ≠ 0)
    (hd : Tendsto (fun a => (χ a (radius y) - c) / a) (𝓝[>] 0) (𝓝 d))
    (hχ : ContinuousAt (Function.uncurry χ) (√3 / 2 * radius y, radius y / 2)) :
    Tendsto (fun x => faddeevWave χ (x, y) - c / (radius x * radius y)) (𝓝[≠] 0)
      (𝓝 (d / radius y
        + 8 / √3 * χ (√3 / 2 * radius y) (radius y / 2) / radius y ^ 2)) := by
  have hb := radius_pos hy
  have h3 : (0 : ℝ) < √3 := sqrt_pos.2 (by norm_num)
  set b := radius y with hbdef
  set w := χ (√3 / 2 * b) (b / 2) / (√3 / 2 * b * (b / 2)) with hw
  have other : ∀ L : (Fin 3 → ℝ) × (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) × (Fin 3 → ℝ),
      ((L (0, y)).1 = (√3 / 2) • y ∨ (L (0, y)).1 = (-(√3 / 2)) • y) →
      (L (0, y)).2 = (-(1 / 2) : ℝ) • y →
      Tendsto (fun x => pairWave χ (L (x, y))) (𝓝[≠] 0) (𝓝 w) := by
    intro L e1 e2
    obtain ⟨r1, r2⟩ := radius_pair_at_zero e1 e2
    have cont : Continuous fun x : Fin 3 → ℝ => L (x, y) := by fun_prop
    have t1 : Tendsto (fun x => radius (L (x, y)).1) (𝓝 0) (𝓝 (√3 / 2 * b)) := by
      rw [← r1]
      exact (continuous_radius.comp (continuous_fst.comp cont)).tendsto 0
    have t2 : Tendsto (fun x => radius (L (x, y)).2) (𝓝 0) (𝓝 (b / 2)) := by
      rw [← r2]
      exact (continuous_radius.comp (continuous_snd.comp cont)).tendsto 0
    have num : Tendsto (fun x => χ (radius (L (x, y)).1) (radius (L (x, y)).2)) (𝓝 0)
        (𝓝 (χ (√3 / 2 * b) (b / 2))) := hχ.tendsto.comp (t1.prodMk_nhds t2)
    have hne : √3 / 2 * b * (b / 2) ≠ 0 := by positivity
    exact (num.div (t1.mul t2) hne).mono_left nhdsWithin_le_nhds
  have l2 := other pairTwo (Or.inl (by simp [pairTwo])) (by simp [pairTwo])
  have l3 := other pairThree (Or.inr (by simp [pairThree])) (by simp [pairThree])
  have rad : Tendsto (radius (d := 3)) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := (continuous_radius (d := 3)).tendsto 0
      rw [radius_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact radius_pos hx
  have l1 := (hd.comp rad).div_const b
  have total := (l1.add l2).add l3
  have e : d / b + w + w = d / b + 8 / √3 * χ (√3 / 2 * b) (b / 2) / b ^ 2 := by
    rw [hw]
    have := hb.ne'
    have := h3.ne'
    field_simp
    ring
  rw [e] at total
  refine total.congr fun x => ?_
  simp only [Function.comp_apply, faddeevWave, pairWave, ← hbdef]
  ring

/-- **The condition of Bethe and Peierls at `a = ±∞`** at the point of contact `r = 0`, at fixed
`ρ = y`: `ψ = C/|r| + o(1)`. -/
def IsUnitaryContact (ψ : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : Prop :=
  ∃ C : ℝ, Tendsto (fun x => ψ (x, y) - C / radius x) (𝓝[≠] 0) (𝓝 0)

private theorem eq_zero_of_tendsto_add_div {ψ : (Fin 3 → ℝ) → ℝ} {D L : ℝ}
    (h0 : Tendsto ψ (𝓝[≠] 0) (𝓝 0))
    (hL : Tendsto (fun x => ψ x + D / radius x) (𝓝[≠] 0) (𝓝 L)) : L = 0 := by
  have r0 : Tendsto (radius (d := 3)) (𝓝[≠] 0) (𝓝 0) := by
    have h := (continuous_radius (d := 3)).tendsto 0
    rw [radius_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have d1 : Tendsto (fun x => D / radius x) (𝓝[≠] 0) (𝓝 (L - 0)) :=
    (hL.sub h0).congr fun x => by ring
  have d2 : Tendsto (fun _ : Fin 3 → ℝ => D) (𝓝[≠] 0) (𝓝 ((L - 0) * 0)) := by
    refine (d1.mul r0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_mul_cancel₀ D (radius_pos hx).ne'
  rw [mul_zero] at d2
  have hD : D = 0 := tendsto_nhds_unique tendsto_const_nhds d2
  have d3 : Tendsto (fun _ : Fin 3 → ℝ => (0 : ℝ)) (𝓝[≠] 0) (𝓝 (L - 0)) := by
    simpa [hD] using d1
  rw [sub_zero] at d3
  exact tendsto_nhds_unique d3 tendsto_const_nhds

private theorem isUnitaryContact_iff_of_tendsto {ψ : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ}
    {y : Fin 3 → ℝ} {C₀ L : ℝ}
    (h : Tendsto (fun x => ψ (x, y) - C₀ / radius x) (𝓝[≠] 0) (𝓝 L)) :
    IsUnitaryContact ψ y ↔ L = 0 := by
  constructor
  · rintro ⟨C, hC⟩
    refine eq_zero_of_tendsto_add_div (D := C - C₀) hC (h.congr fun x => ?_)
    ring
  · rintro rfl
    exact ⟨C₀, h⟩

/-! ### The product ansatz and Efimov's equation -/

variable {f f' f'' φ φ' : ℝ → ℝ}

/-- For `χ = f(R) φ(θ)` one has `ψ - C/|r| → f(|ρ|) ((8/√3) φ(π/6) - φ'(π/2))/|ρ|²` with
`C = f(|ρ|) φ(π/2)/|ρ|`. -/
theorem tendsto_faddeevWave_hyperProduct {y : Fin 3 → ℝ} (hy : y ≠ 0)
    (hf : ∀ R, 0 < R → HasDerivAt f (f' R) R) (hφ : ∀ θ, HasDerivAt φ (φ' θ) θ) :
    Tendsto (fun x => faddeevWave (hyperProduct f φ) (x, y)
        - (f (radius y) * φ (π / 2) / radius y) / radius x) (𝓝[≠] 0)
      (𝓝 (f (radius y) / radius y ^ 2 * (8 / √3 * φ (π / 6) - φ' (π / 2)))) := by
  have hb := radius_pos hy
  have h3 : (0 : ℝ) < √3 := sqrt_pos.2 (by norm_num)
  set b := radius y with hbdef
  -- `χ` near `a = 0`
  set g : ℝ → ℝ := fun a => f (√(a ^ 2 + b ^ 2)) * φ (π / 2 - arctan (a / b)) with hg
  have sq0 : √((0 : ℝ) ^ 2 + b ^ 2) = b := by
    rw [zero_pow two_ne_zero, zero_add, sqrt_sq hb.le]
  have dg : HasDerivAt g (f b * (φ' (π / 2) * -(1 / b))) 0 := by
    have r : HasDerivAt (fun a => √(a ^ 2 + b ^ 2)) 0 0 := by
      have h := ((hasDerivAt_pow 2 (0 : ℝ)).add_const (b ^ 2)).sqrt
        (by positivity : (0 : ℝ) ^ 2 + b ^ 2 ≠ 0)
      simpa using h
    have t : HasDerivAt (fun a => π / 2 - arctan (a / b)) (-(1 / b)) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).div_const b).arctan).const_sub (π / 2)
      simpa using h
    have hfr : HasDerivAt f (f' b) (√((0 : ℝ) ^ 2 + b ^ 2)) := by
      rw [sq0]
      exact hf b hb
    have ht : HasDerivAt φ (φ' (π / 2)) (π / 2 - arctan (0 / b)) := by
      rw [zero_div, arctan_zero, sub_zero]
      exact hφ _
    have h := (hfr.comp (0 : ℝ) r).mul (ht.comp (0 : ℝ) t)
    refine h.congr_deriv ?_
    simp only [Function.comp_apply, mul_zero, zero_mul, zero_add, sq0]
  have g0 : g 0 = f b * φ (π / 2) := by
    simp only [hg, sq0, zero_div, arctan_zero, sub_zero]
  have hd : Tendsto (fun a => (hyperProduct f φ a b - f b * φ (π / 2)) / a) (𝓝[>] 0)
      (𝓝 (f b * (φ' (π / 2) * -(1 / b)))) := by
    have h := (hasDerivAt_iff_tendsto_slope.1 dg).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    have e : hyperProduct f φ a b = g a := by
      have h1 : arctan (b / a) = π / 2 - arctan (a / b) := by
        rw [← arctan_inv_of_pos (div_pos ha hb), inv_div]
      rw [hyperProduct, h1]
    rw [slope_def_field, sub_zero, g0, e]
  -- the values at the other pairs
  set a₁ := √3 / 2 * b with ha₁
  have ha₁0 : 0 < a₁ := by positivity
  have norm : √(a₁ ^ 2 + (b / 2) ^ 2) = b := by
    have e : a₁ ^ 2 + (b / 2) ^ 2 = b ^ 2 := by
      rw [ha₁, mul_pow, div_pow √3, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    rw [e, sqrt_sq hb.le]
  have angle : arctan (b / 2 / a₁) = π / 6 := by
    have e : b / 2 / a₁ = tan (π / 6) := by
      rw [tan_pi_div_six, ha₁]
      field_simp
    rw [e, arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])]
  have val : hyperProduct f φ a₁ (b / 2) = f b * φ (π / 6) := by
    rw [hyperProduct, norm, angle]
  have cont : ContinuousAt (Function.uncurry (hyperProduct f φ)) (a₁, b / 2) := by
    have r : ContinuousAt (fun p : ℝ × ℝ => √(p.1 ^ 2 + p.2 ^ 2)) (a₁, b / 2) := by fun_prop
    have t : ContinuousAt (fun p : ℝ × ℝ => arctan (p.2 / p.1)) (a₁, b / 2) :=
      continuous_arctan.continuousAt.comp
        (continuous_snd.continuousAt.div continuous_fst.continuousAt ha₁0.ne')
    have cf : ContinuousAt f (√(a₁ ^ 2 + (b / 2) ^ 2)) := by
      rw [norm]
      exact (hf b hb).continuousAt
    exact (cf.comp_of_eq r rfl).mul
      ((hφ _).continuousAt.comp_of_eq t rfl)
  have lim := tendsto_faddeevWave hy hd cont
  rw [← hbdef, ← ha₁, val] at lim
  have e : f b * (φ' (π / 2) * -(1 / b)) / b + 8 / √3 * (f b * φ (π / 6)) / b ^ 2
      = f b / b ^ 2 * (8 / √3 * φ (π / 6) - φ' (π / 2)) := by
    have := hb.ne'
    field_simp
    ring
  rw [e] at lim
  refine lim.congr fun x => ?_
  rw [div_div, mul_comm b]

/-- The condition at contact for `χ = f(R) φ(θ)` is `φ'(π/2) = (8/√3) φ(π/6)`, if `f(|ρ|) ≠ 0`. -/
theorem isUnitaryContact_hyperProduct_iff {y : Fin 3 → ℝ} (hy : y ≠ 0)
    (hf : ∀ R, 0 < R → HasDerivAt f (f' R) R) (hφ : ∀ θ, HasDerivAt φ (φ' θ) θ)
    (hf0 : f (radius y) ≠ 0) :
    IsUnitaryContact (faddeevWave (hyperProduct f φ)) y ↔ φ' (π / 2) = 8 / √3 * φ (π / 6) := by
  rw [isUnitaryContact_iff_of_tendsto (tendsto_faddeevWave_hyperProduct hy hf hφ), mul_eq_zero,
    sub_eq_zero, eq_comm (a := 8 / √3 * _)]
  exact or_iff_right (div_ne_zero hf0 (pow_ne_zero 2 (radius_pos hy).ne'))

/-- **Efimov's equation**: for `φ = sinh(sθ)` the condition at contact holds exactly if
`s cosh(πs/2) = (8/√3) sinh(πs/6)`. -/
theorem isUnitaryContact_sinh_iff {y : Fin 3 → ℝ} (s : ℝ) (hy : y ≠ 0)
    (hf : ∀ R, 0 < R → HasDerivAt f (f' R) R) (hf0 : f (radius y) ≠ 0) :
    IsUnitaryContact (faddeevWave (hyperProduct f fun θ => sinh (s * θ))) y
      ↔ efimovDefect s = 0 := by
  have d : ∀ θ, HasDerivAt (fun θ => sinh (s * θ)) (s * cosh (s * θ)) θ := fun θ => by
    have h : HasDerivAt (fun θ => s * θ) s θ := by
      simpa using (hasDerivAt_id θ).const_mul s
    exact h.sinh.congr_deriv (mul_comm _ _)
  rw [isUnitaryContact_hyperProduct_iff hy hf d hf0, efimovDefect, sub_eq_zero,
    show s * (π / 2) = π * s / 2 by ring, show s * (π / 6) = π * s / 6 by ring]

/-- The same for `φ = sin(sθ)`: `s cos(πs/2) = (8/√3) sin(πs/6)`. -/
theorem isUnitaryContact_sin_iff {y : Fin 3 → ℝ} (s : ℝ) (hy : y ≠ 0)
    (hf : ∀ R, 0 < R → HasDerivAt f (f' R) R) (hf0 : f (radius y) ≠ 0) :
    IsUnitaryContact (faddeevWave (hyperProduct f fun θ => sin (s * θ))) y
      ↔ s * cos (π * s / 2) = 8 / √3 * sin (π * s / 6) := by
  have d : ∀ θ, HasDerivAt (fun θ => sin (s * θ)) (s * cos (s * θ)) θ := fun θ => by
    have h : HasDerivAt (fun θ => s * θ) s θ := by
      simpa using (hasDerivAt_id θ).const_mul s
    exact h.sin.congr_deriv (mul_comm _ _)
  rw [isUnitaryContact_hyperProduct_iff hy hf d hf0, show s * (π / 2) = π * s / 2 by ring,
    show s * (π / 6) = π * s / 6 by ring]

/-- If `f` solves the hyperradial equation with the attraction `-s²/R²`, then
`f(R) sinh(sθ)` is a Faddeev component. -/
theorem isFaddeevComponent_hyperProduct {s E : ℝ} (hs : s ≠ 0)
    (hf : ∀ R, 0 < R → HasDerivAt f (f' R) R) (hf' : ∀ R, 0 < R → HasDerivAt f' (f'' R) R)
    (heq : ∀ R, 0 < R → f'' R + f' R / R + s ^ 2 * f R / R ^ 2 = -E * f R) :
    IsFaddeevComponent E (hyperProduct f fun θ => sinh (s * θ)) := by
  have cf : ContinuousOn f (Ioi 0) := fun R hR => (hf R hR).continuousAt.continuousWithinAt
  have cf' : ContinuousOn f' (Ioi 0) := fun R hR => (hf' R hR).continuousAt.continuousWithinAt
  have cf'' : ContinuousOn f'' (Ioi 0) := by
    have h : ContinuousOn (fun R => -E * f R - f' R / R - s ^ 2 * f R / R ^ 2) (Ioi 0) := by
      refine ((cf.const_smul (-E)).sub (cf'.div continuousOn_id fun R hR => ne_of_gt hR)).sub ?_
      exact (cf.const_smul (s ^ 2)).div (continuousOn_id.pow 2)
        fun R hR => pow_ne_zero 2 (ne_of_gt hR)
    refine h.congr fun R hR => ?_
    have := heq R hR
    linarith
  have f2 : ContDiffOn ℝ 2 f (Ioi 0) := contDiffOn_two_of_hasDerivAt isOpen_Ioi hf hf' cf''
  have d : ∀ θ, HasDerivAt (fun θ => sinh (s * θ)) (s * cosh (s * θ)) θ := fun θ => by
    have h : HasDerivAt (fun θ => s * θ) s θ := by
      simpa using (hasDerivAt_id θ).const_mul s
    exact h.sinh.congr_deriv (mul_comm _ _)
  have d' : ∀ θ, HasDerivAt (fun θ => s * cosh (s * θ)) (s ^ 2 * sinh (s * θ)) θ := fun θ => by
    have h : HasDerivAt (fun θ => s * θ) s θ := by
      simpa using (hasDerivAt_id θ).const_mul s
    exact (h.cosh.const_mul s).congr_deriv (by ring)
  refine ⟨fun p hp => ContDiffAt.contDiffWithinAt ?_, fun a b ha hb => ?_, fun a ha => ?_⟩
  rotate_left 2
  · have r : ContinuousAt (fun b : ℝ => √(a ^ 2 + b ^ 2)) 0 := by fun_prop
    have e : √(a ^ 2 + (0 : ℝ) ^ 2) = a := by
      rw [zero_pow two_ne_zero, add_zero, sqrt_sq ha.le]
    have cf : ContinuousAt f (√(a ^ 2 + (0 : ℝ) ^ 2)) := by
      rw [e]
      exact (hf a ha).continuousAt
    have t : ContinuousAt (fun b : ℝ => sinh (s * arctan (b / a))) 0 :=
      continuous_sinh.continuousAt.comp (continuousAt_const.mul
        (continuous_arctan.continuousAt.comp (continuousAt_id.div_const a)))
    have h := ((cf.comp_of_eq r rfl).mul t).tendsto
    simp only [Pi.mul_apply, Function.comp_apply, zero_div, arctan_zero, mul_zero, sinh_zero]
      at h
    exact h.mono_left nhdsWithin_le_nhds
  · have h1 : 0 < p.1 := hp.1
    have h0 : 0 < p.1 ^ 2 + p.2 ^ 2 := by positivity
    have r : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => √(p.1 ^ 2 + p.2 ^ 2)) p :=
      ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt h0.ne'
    have t : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => arctan (p.2 / p.1)) p :=
      (contDiff_arctan.contDiffAt).comp p (contDiffAt_snd.div contDiffAt_fst h1.ne')
    have fr : ContDiffAt ℝ 2 f (√(p.1 ^ 2 + p.2 ^ 2)) :=
      f2.contDiffAt (Ioi_mem_nhds (sqrt_pos.2 h0))
    exact (fr.comp p r).mul (contDiff_sinh.contDiffAt.comp p (contDiffAt_const.mul t))
  · have hθ : ∃ θ ∈ Ioo 0 (π / 2), sinh (s * θ) ≠ 0 := by
      refine ⟨π / 4, ⟨by positivity, by linarith [pi_pos]⟩, fun h => ?_⟩
      rw [sinh_eq_zero] at h
      exact mul_ne_zero hs (by positivity : (π / 4 : ℝ) ≠ 0) h
    exact (waveEquation_hyperProduct_iff (E := E) (κ := s ^ 2) hf hf' d d' hθ).2 heq a b ha hb

/-- **A solution of the three-body problem at the resonance**: for every `κ > 0` the function
built from `K_{is₀}(κR) sinh(s₀θ)` is a Faddeev component of the energy `-κ²`, and the wave
function satisfies the condition at contact at every `ρ ≠ 0`. It is not identically zero. -/
theorem exists_efimov_three_body {κ : ℝ} (hκ : 0 < κ) :
    ∃ χ : ℝ → ℝ → ℝ, IsFaddeevComponent (-κ ^ 2) χ ∧
      (∀ y, y ≠ 0 → IsUnitaryContact (faddeevWave χ) y) ∧ ∃ p, faddeevWave χ p ≠ 0 := by
  set s := efimovNumber with hsdef
  have hs : 0 < s := efimovNumber_pos
  set f : ℝ → ℝ := fun R => macdonaldIm s (κ * R) with hfdef
  set f' : ℝ → ℝ := fun R => -macdonaldMoment s 1 (κ * R) * κ with hf'def
  set f'' : ℝ → ℝ := fun R => macdonaldMoment s 2 (κ * R) * κ * κ with hf''def
  have lin : ∀ R : ℝ, HasDerivAt (fun R => κ * R) κ R := fun R => by
    simpa using (hasDerivAt_id R).const_mul κ
  have hf : ∀ R, 0 < R → HasDerivAt f (f' R) R := fun R hR =>
    (hasDerivAt_macdonaldIm s (mul_pos hκ hR)).comp R (lin R)
  have hf' : ∀ R, 0 < R → HasDerivAt f' (f'' R) R := fun R hR => by
    have h := ((hasDerivAt_macdonaldMoment s 1 (mul_pos hκ hR)).comp R (lin R)).neg.mul_const κ
    refine h.congr_deriv ?_
    simp only [hf''def, one_add_one_eq_two, neg_mul, neg_neg]
  have heq : ∀ R, 0 < R → f'' R + f' R / R + s ^ 2 * f R / R ^ 2 = -(-κ ^ 2) * f R :=
    (isRadialSolution_iff_hyperradial hf hf').1 (isRadialSolution_macdonaldWave s hκ)
  have comp := isFaddeevComponent_hyperProduct hs.ne' hf hf' heq
  have d : ∀ θ, HasDerivAt (fun θ => sinh (s * θ)) (s * cosh (s * θ)) θ := fun θ => by
    have h : HasDerivAt (fun θ => s * θ) s θ := by
      simpa using (hasDerivAt_id θ).const_mul s
    exact h.sinh.congr_deriv (mul_comm _ _)
  have lim : ∀ y : Fin 3 → ℝ, y ≠ 0 → Tendsto (fun x =>
      faddeevWave (hyperProduct f fun θ => sinh (s * θ)) (x, y)
        - (f (radius y) * sinh (s * (π / 2)) / radius y) / radius x) (𝓝[≠] 0) (𝓝 0) := by
    intro y hy
    have e : 8 / √3 * sinh (s * (π / 6)) - s * cosh (s * (π / 2)) = 0 := by
      have h := efimovDefect_efimovNumber
      rw [← hsdef, efimovDefect] at h
      rw [show s * (π / 2) = π * s / 2 by ring, show s * (π / 6) = π * s / 6 by ring]
      linarith
    have h := tendsto_faddeevWave_hyperProduct hy hf d
    rwa [e, mul_zero] at h
  refine ⟨_, comp, fun y hy => ⟨_, lim y hy⟩, ?_⟩
  -- it is not zero, because it diverges at contact where `f` is positive
  obtain ⟨R₀, hR₀⟩ : ∃ R₀, ∀ R, R₀ ≤ R → 0 < f R :=
    eventually_atTop.1 ((tendsto_id.const_mul_atTop hκ).eventually
      (eventually_macdonaldIm_pos hs))
  set y : Fin 3 → ℝ := Pi.single 0 (max R₀ 1) with hydef
  have hm : (0 : ℝ) < max R₀ 1 := lt_max_of_lt_right one_pos
  have ry : radius y = max R₀ 1 := by
    have h : radiusSq y = max R₀ 1 ^ 2 := by
      simp [radiusSq, hydef, Pi.single_apply]
    rw [radius, h, sqrt_sq hm.le]
  have hy : y ≠ 0 := fun h => hm.ne' (by rw [← ry, h, radius_zero])
  by_contra h0
  push Not at h0
  have C0 : f (radius y) * sinh (s * (π / 2)) / radius y ≠ 0 := by
    have h1 : 0 < f (radius y) := hR₀ _ (ry ▸ le_max_left _ _)
    have h2 : 0 < sinh (s * (π / 2)) := sinh_pos_iff.2 (by positivity)
    exact (div_pos (mul_pos h1 h2) (ry ▸ hm)).ne'
  have l := lim y hy
  simp only [h0, zero_sub] at l
  have r0 : Tendsto (radius (d := 3)) (𝓝[≠] 0) (𝓝 0) := by
    have h := (continuous_radius (d := 3)).tendsto 0
    rw [radius_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have c : Tendsto (fun _ : Fin 3 → ℝ => -(f (radius y) * sinh (s * (π / 2)) / radius y))
      (𝓝[≠] 0) (𝓝 (0 * 0)) := by
    refine (l.mul r0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [neg_mul, div_mul_cancel₀ _ (radius_pos hx).ne']
  rw [mul_zero] at c
  exact C0 (neg_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds c))

end PhysicsMath.AtomicPhysics.ResonantCollisions
