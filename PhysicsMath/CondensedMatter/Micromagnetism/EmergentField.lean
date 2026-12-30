module

public import PhysicsMath.CondensedMatter.Micromagnetism.CriticalCoupling

/-!
# The emergent magnetic field of a skyrmion

An electron whose spin follows the magnetization is described by a spinor along `m`. Where `m` is
not `-e_z` one may take `(1, g)/√(1 + |g|²)`, with `m = stereographic g`; where `m` is not `e_z`,
`(g, 1)/√(1 + |g|²)`, with `m = inverseStereographic g`. In both charts Berry's connection is
`Im (ḡ ∂ᵢg)/(1 + |g|²)`, and its curl is `ρ/2`. An electron of charge `e` sees it as a magnetic
field `ħρ/(2e)`, whose flux `∫ ħρ/(2e) = 2πQ ħ/e = Q h/e` is one flux quantum per skyrmion.

The connection depends on the chart, its curl does not. For `Q ≠ 0` there is no single smooth
chart for the whole plane, so the flux is not a boundary term.

## Physical assumptions
That the spin of the electron follows the magnetization (adiabatic limit) is an input that
describes the model.

Not covered: the adiabatic limit itself, the emergent electric field of a moving texture, and the
topological Hall effect.

## Main definitions
- `spinorUp g`, `spinorDown g`, `berryConnection g i x`

## Main results
- `spinorUp_bloch`, `spinorDown_bloch`, `im_inner_spinorUp`, `im_inner_spinorDown`
- `curl_berryConnection`, `curl_berryConnection_inverse`
- `integral_half_chargeDensity`
-/

@[expose] public section

open Real Matrix MeasureTheory PhysicsMath.Mathematics
open scoped Topology ComplexConjugate

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- The spinor `(1, w)/√(1 + |w|²)`. -/
noncomputable def spinorUp (w : ℂ) : ℂ × ℂ :=
  (((√(1 + Complex.normSq w))⁻¹ : ℝ), ((√(1 + Complex.normSq w))⁻¹ : ℝ) * w)

/-- The spinor `(g, 1)/√(1 + |g|²)`. -/
noncomputable def spinorDown (g : ℂ) : ℂ × ℂ := ((spinorUp g).2, (spinorUp g).1)

private theorem sq_inv_sqrt (w : ℂ) :
    (√(1 + Complex.normSq w))⁻¹ ^ 2 = (1 + Complex.normSq w)⁻¹ := by
  rw [inv_pow, sq_sqrt (add_nonneg zero_le_one (Complex.normSq_nonneg w))]

/-- The Bloch vector of `spinorUp w` is `stereographic w`. -/
theorem spinorUp_bloch (w : ℂ) :
    ![2 * (conj (spinorUp w).1 * (spinorUp w).2).re,
        2 * (conj (spinorUp w).1 * (spinorUp w).2).im,
        Complex.normSq (spinorUp w).1 - Complex.normSq (spinorUp w).2] = stereographic w := by
  have h := sq_inv_sqrt w
  set c := (√(1 + Complex.normSq w))⁻¹ with hc
  have e : conj (spinorUp w).1 * (spinorUp w).2 = ((c ^ 2 : ℝ) : ℂ) * w := by
    simp only [spinorUp, ← hc, Complex.conj_ofReal]
    push_cast
    ring
  have e1 : Complex.normSq (spinorUp w).1 = c ^ 2 := by
    simp only [spinorUp, ← hc, Complex.normSq_ofReal, sq]
  have e2 : Complex.normSq (spinorUp w).2 = c ^ 2 * Complex.normSq w := by
    simp only [spinorUp, ← hc, Complex.normSq_mul, Complex.normSq_ofReal, sq]
  rw [e, e1, e2, h, stereographic, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring_nf

/-- The Bloch vector of `spinorDown g` is `inverseStereographic g`. -/
theorem spinorDown_bloch (g : ℂ) :
    ![2 * (conj (spinorDown g).1 * (spinorDown g).2).re,
        2 * (conj (spinorDown g).1 * (spinorDown g).2).im,
        Complex.normSq (spinorDown g).1 - Complex.normSq (spinorDown g).2]
      = inverseStereographic g := by
  have h := spinorUp_bloch g
  have e : conj (spinorDown g).1 * (spinorDown g).2
      = conj (conj (spinorUp g).1 * (spinorUp g).2) := by
    simp [spinorDown, mul_comm]
  rw [e, Complex.conj_re, Complex.conj_im, inverseStereographic, ← h]
  simp [spinorDown]
  ring

/-- Berry's connection `Im (ḡ ∂ᵢg)/(1 + |g|²)`. -/
noncomputable def berryConnection (g : (Fin 2 → ℝ) → ℂ) (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  (conj (g x) * partialDeriv i g x).im / (1 + Complex.normSq (g x))

private theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 2 → ℝ) → E} {x : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f x) (j : Fin 2) :
    HasDerivAt (fun t : ℝ => f (x + t • Pi.single j 1)) (partialDeriv j f x) 0 :=
  hf.hasFDerivAt.hasLineDerivAt (Pi.single j 1)

variable {g : (Fin 2 → ℝ) → ℂ} {x : Fin 2 → ℝ}

/-- Berry's connection is `Im ⟨s, ∂ᵢs⟩` for the spinor `s = spinorUp g`. -/
theorem im_inner_spinorUp (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    (conj (spinorUp (g x)).1 * partialDeriv i (fun y => (spinorUp (g y)).1) x
      + conj (spinorUp (g x)).2 * partialDeriv i (fun y => (spinorUp (g y)).2) x).im
      = berryConnection g i x := by
  have h0 : ∀ y, 0 < 1 + Complex.normSq (g y) := fun y =>
    add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)
  set c : (Fin 2 → ℝ) → ℝ := fun y => (√(1 + Complex.normSq (g y)))⁻¹ with hc
  have hN : DifferentiableAt ℝ (fun y => 1 + Complex.normSq (g y)) x := by
    simp only [Complex.normSq_apply]
    have hre : DifferentiableAt ℝ (fun y => (g y).re) x :=
      Complex.reCLM.differentiableAt.comp x hg
    have him : DifferentiableAt ℝ (fun y => (g y).im) x :=
      Complex.imCLM.differentiableAt.comp x hg
    exact ((hre.mul hre).add (him.mul him)).const_add 1
  have hcd : DifferentiableAt ℝ c x :=
    (hN.sqrt (h0 x).ne').inv (sqrt_ne_zero'.2 (h0 x))
  have hx0 : x + (0 : ℝ) • Pi.single i 1 = x := by rw [zero_smul, add_zero]
  have hcl := hasDerivAt_line hcd i
  have hc1 : HasDerivAt (fun t : ℝ => (c (x + t • Pi.single i 1) : ℂ))
      ((partialDeriv i c x : ℝ) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hcl
  have h2 : HasDerivAt (fun t : ℝ => (c (x + t • Pi.single i 1) : ℂ) * g (x + t • Pi.single i 1))
      (((partialDeriv i c x : ℝ) : ℂ) * g x + c x * partialDeriv i g x) 0 := by
    have h := hc1.fun_mul (hasDerivAt_line hg i)
    rwa [hx0] at h
  have hd1 : DifferentiableAt ℝ (fun y => (c y : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hcd
  have e1 : partialDeriv i (fun y => (spinorUp (g y)).1) x = ((partialDeriv i c x : ℝ) : ℂ) :=
    (hasDerivAt_line (f := fun y => (c y : ℂ)) hd1 i).unique hc1
  have e2 : partialDeriv i (fun y => (spinorUp (g y)).2) x
      = ((partialDeriv i c x : ℝ) : ℂ) * g x + c x * partialDeriv i g x := by
    refine (hasDerivAt_line (f := fun y => (c y : ℂ) * g y) (hd1.mul hg) i).unique ?_
    exact h2
  have s1 : (spinorUp (g x)).1 = (c x : ℂ) := rfl
  have s2 : (spinorUp (g x)).2 = (c x : ℂ) * g x := rfl
  have hsq : c x ^ 2 = (1 + Complex.normSq (g x))⁻¹ := sq_inv_sqrt _
  rw [e1, e2, s1, s2, berryConnection, div_eq_inv_mul, ← hsq]
  simp only [map_mul, Complex.conj_ofReal, Complex.add_im, Complex.mul_im, Complex.mul_re,
    Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Berry's connection is `Im ⟨s, ∂ᵢs⟩` for the spinor `s = spinorDown g` as well. -/
theorem im_inner_spinorDown (hg : DifferentiableAt ℝ g x) (i : Fin 2) :
    (conj (spinorDown (g x)).1 * partialDeriv i (fun y => (spinorDown (g y)).1) x
      + conj (spinorDown (g x)).2 * partialDeriv i (fun y => (spinorDown (g y)).2) x).im
      = berryConnection g i x := by
  rw [← im_inner_spinorUp hg i, add_comm]
  rfl

/-- `S · (∂_h S × ∂_k S) = 4 Im (h̄ k)/(1 + |w|²)²` for the stereographic map `S`. -/
private theorem stereographic_triple (w h k : ℂ) :
    stereographic w ⬝ᵥ (stereographicDeriv w h ⨯₃ stereographicDeriv w k)
      = 4 * (h.re * k.im - h.im * k.re) / (1 + Complex.normSq w) ^ 2 := by
  have h0 : 1 + Complex.normSq w ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg w)).ne'
  rw [Complex.normSq_apply] at h0
  simp only [stereographic, stereographicDeriv, Complex.normSq_apply, cross_apply, dotProduct,
    Fin.sum_univ_three, cons_val]
  field_simp
  ring

private theorem chargeDensity_stereographic_comp (hg : DifferentiableAt ℝ g x) :
    chargeDensity (fun y => stereographic (g y)) x
      = 4 * ((partialDeriv 0 g x).re * (partialDeriv 1 g x).im
          - (partialDeriv 0 g x).im * (partialDeriv 1 g x).re)
        / (1 + Complex.normSq (g x)) ^ 2 := by
  rw [chargeDensity, areaDensity, partialDeriv_stereographic_comp hg.hasFDerivAt,
    partialDeriv_stereographic_comp hg.hasFDerivAt, stereographic_triple]
  rfl

private theorem chargeDensity_inverseStereographic_comp (hg : DifferentiableAt ℝ g x) :
    chargeDensity (fun y => inverseStereographic (g y)) x
      = chargeDensity (fun y => stereographic (g y)) x := by
  have hS : DifferentiableAt ℝ (fun y => stereographic (g y)) x :=
    DifferentiableAt.comp (g := stereographic) x
      ((contDiff_stereographic (n := 1)).differentiable one_ne_zero _) hg
  set R : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi
    ![ContinuousLinearMap.proj 0, -ContinuousLinearMap.proj 1, -ContinuousLinearMap.proj 2]
    with hR
  have hRv : ∀ v : Fin 3 → ℝ, R v = ![v 0, -v 1, -v 2] := fun v => by
    funext k
    fin_cases k <;> simp [hR]
  have e : (fun y => inverseStereographic (g y)) = fun y => R (stereographic (g y)) := by
    funext y
    rw [hRv, inverseStereographic]
  rw [chargeDensity, chargeDensity, areaDensity, areaDensity, e,
    partialDeriv_clm_comp R hS, partialDeriv_clm_comp R hS,
    hRv, hRv]
  simp only [inverseStereographic, cross_apply, dotProduct, Fin.sum_univ_three, cons_val]
  ring

/-- **The curl of Berry's connection is `ρ/2`** for the magnetization `stereographic g`. -/
theorem curl_berryConnection (hg : ContDiffAt ℝ 2 g x) :
    partialDeriv 0 (berryConnection g 1) x - partialDeriv 1 (berryConnection g 0) x
      = chargeDensity (fun y => stereographic (g y)) x / 2 := by
  have h1 : DifferentiableAt ℝ g x := hg.differentiableAt two_ne_zero
  have h2 : ∀ i, DifferentiableAt ℝ (partialDeriv i g) x := fun i =>
    differentiableAt_partialDeriv_of_contDiffAt hg i
  have h0 : 1 + Complex.normSq (g x) ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)).ne'
  have hre : ∀ {f : (Fin 2 → ℝ) → ℂ}, DifferentiableAt ℝ f x →
      DifferentiableAt ℝ (fun y => (f y).re) x := fun hf =>
    Complex.reCLM.differentiableAt.comp x hf
  have him : ∀ {f : (Fin 2 → ℝ) → ℂ}, DifferentiableAt ℝ f x →
      DifferentiableAt ℝ (fun y => (f y).im) x := fun hf =>
    Complex.imCLM.differentiableAt.comp x hf
  have e : ∀ i, berryConnection g i = fun y =>
      ((g y).re * (partialDeriv i g y).im - (g y).im * (partialDeriv i g y).re)
        / (1 + ((g y).re * (g y).re + (g y).im * (g y).im)) := fun i => by
    funext y
    rw [berryConnection, Complex.normSq_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have key : ∀ i j : Fin 2, partialDeriv j (berryConnection g i) x
      = (((partialDeriv j g x).re * (partialDeriv i g x).im
            + (g x).re * (partialDeriv j (partialDeriv i g) x).im
            - ((partialDeriv j g x).im * (partialDeriv i g x).re
              + (g x).im * (partialDeriv j (partialDeriv i g) x).re))
          * (1 + Complex.normSq (g x))
          - ((g x).re * (partialDeriv i g x).im - (g x).im * (partialDeriv i g x).re)
            * (2 * ((g x).re * (partialDeriv j g x).re + (g x).im * (partialDeriv j g x).im)))
        / (1 + Complex.normSq (g x)) ^ 2 := by
    intro i j
    have hx0 : x + (0 : ℝ) • Pi.single j 1 = x := by rw [zero_smul, add_zero]
    have hd : DifferentiableAt ℝ (berryConnection g i) x := by
      rw [e]
      have hN : DifferentiableAt ℝ
          (fun y => 1 + ((g y).re * (g y).re + (g y).im * (g y).im)) x :=
        (((hre h1).mul (hre h1)).add ((him h1).mul (him h1))).const_add 1
      have hnum : DifferentiableAt ℝ (fun y => (g y).re * (partialDeriv i g y).im
          - (g y).im * (partialDeriv i g y).re) x :=
        ((hre h1).mul (him (h2 i))).sub ((him h1).mul (hre (h2 i)))
      rw [Complex.normSq_apply] at h0
      have hinv := hN.inv h0
      simp only [div_eq_mul_inv]
      exact hnum.mul hinv
    have lg := hasDerivAt_line h1 j
    have ld := hasDerivAt_line (h2 i) j
    have lre : HasDerivAt (fun t : ℝ => (g (x + t • Pi.single j 1)).re) (partialDeriv j g x).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 lg
    have lim : HasDerivAt (fun t : ℝ => (g (x + t • Pi.single j 1)).im) (partialDeriv j g x).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 lg
    have dre : HasDerivAt (fun t : ℝ => (partialDeriv i g (x + t • Pi.single j 1)).re)
        (partialDeriv j (partialDeriv i g) x).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 ld
    have dim : HasDerivAt (fun t : ℝ => (partialDeriv i g (x + t • Pi.single j 1)).im)
        (partialDeriv j (partialDeriv i g) x).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 ld
    have lN := ((lre.mul lre).add (lim.mul lim)).const_add 1
    have l := ((lre.mul dim).sub (lim.mul dre)).div lN (by
      simp only [Pi.add_apply, Pi.mul_apply, hx0]
      rwa [Complex.normSq_apply] at h0)
    refine (hasDerivAt_line hd j).unique ?_
    rw [e]
    refine l.congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, hx0, Complex.normSq_apply]
    ring
  rw [key, key, chargeDensity_stereographic_comp h1, partialDeriv_comm_of_contDiffAt hg 0 1]
  rw [Complex.normSq_apply] at h0 ⊢
  field_simp
  ring

/-- The curl of Berry's connection is `ρ/2` for the magnetization `inverseStereographic g` as
well. -/
theorem curl_berryConnection_inverse (hg : ContDiffAt ℝ 2 g x) :
    partialDeriv 0 (berryConnection g 1) x - partialDeriv 1 (berryConnection g 0) x
      = chargeDensity (fun y => inverseStereographic (g y)) x / 2 := by
  rw [curl_berryConnection hg,
    chargeDensity_inverseStereographic_comp (hg.differentiableAt two_ne_zero)]

/-- **The flux of the emergent field** `ρ/2` is `2πQ`. -/
theorem integral_half_chargeDensity (m : (Fin 2 → ℝ) → Fin 3 → ℝ) :
    ∫ x, chargeDensity m x / 2 = 2 * π * charge m := by
  rw [integral_div, charge]
  field_simp
  ring

end PhysicsMath.CondensedMatter.Micromagnetism
