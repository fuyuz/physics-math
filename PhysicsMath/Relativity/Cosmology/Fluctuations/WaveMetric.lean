module

public import PhysicsMath.Mathematics.MixedDerivative
public import PhysicsMath.Mathematics.PseudoRiemannian.Ricci
public import PhysicsMath.Relativity.Cosmology.Fluctuations.ConformalMetric

/-!
# The curvature of a gravitational wave in an expanding universe

The metric `g = a(η)² diag(1, -e^h, -e^(-h), -1)` in Cartesian coordinates `(η, x, y, z)`, where
`h = h(η, z)` is any smooth function: the polarization `+` of a wave along `z`. Its Einstein tensor
is computed exactly, without any approximation.

With `ℋ = a'/a`, a dot for `∂_η` and a prime for `∂_z`:

- `G_00 = 3 ℋ² - (ḣ² + h'²)/4`
- `G_11 = e^h (-(2 ℋ̇ + ℋ²) + (ḧ + 2 ℋ ḣ - h'')/2 - ḣ²/4 + h'²/4)`
- `G_22 = e^(-h) (-(2 ℋ̇ + ℋ²) - (ḧ + 2 ℋ ḣ - h'')/2 - ḣ²/4 + h'²/4)`
- `G_33 = -(2 ℋ̇ + ℋ²) - (ḣ² + h'²)/4`
- `G_03 = G_30 = -ḣ h'/2`

## Inputs
The form of the metric. Pure geometry: no field equation is used here.

## Main definitions
- `waveMetric a h`

## Main results
- `einstein_waveMetric`, `scalarCurvature_waveMetric`
- `scalarCurvature_conformalMetric`: `R = -6 a''/a³`

## References
- R. M. Wald, *General Relativity*, §3.4
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.Cosmology

variable (a : ScaleFactor) (h : ℝ → ℝ → ℝ)

/-- The signs `(0, 1, -1, 0)` of the polarization `+` of a wave along `z`. -/
def plusSign : Fin 4 → ℝ := ![0, 1, -1, 0]

/-- The diagonal entries `a² diag(1, -e^h, -e^(-h), -1)`. -/
noncomputable def waveDiagonal (i : Fin 4) (y : Fin 4 → ℝ) : ℝ :=
  conformalDiagonal a i y * Real.exp (plusSign i * h (y 0) (y 3))

variable {a h} in
/-- A smooth `h(η, z)` is smooth on spacetime. -/
theorem contDiffOn_planeFunction
    (hh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => h p.1 p.2) (a.times ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun y : Fin 4 → ℝ => h (y 0) (y 3)) (conformalDomain a) :=
  hh.comp ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).prodMk
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3)).contDiffOn fun _ hy => ⟨hy, mem_univ _⟩

/-- The metric `a(η)² diag(1, -e^h, -e^(-h), -1)` of a wave in an expanding universe, for a smooth
function `h(η, z)`. -/
noncomputable def waveMetric
    (hh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => h p.1 p.2) (a.times ×ˢ univ)) : ChartMetric 4 :=
  ChartMetric.ofDiagonal (conformalDomain a) (isOpen_conformalDomain a) (waveDiagonal a h)
    (fun _ => (contDiffOn_const.mul ((contDiffOn_scaleFactor_time a).pow 2)).mul
      (contDiffOn_const.mul (contDiffOn_planeFunction hh)).exp)
    (fun _ hy i => mul_ne_zero
      (mul_ne_zero (by split <;> norm_num) (pow_ne_zero 2 (a.ne_zero hy))) (Real.exp_ne_zero _))

/-- `ḣ = ∂_η h`. -/
noncomputable def timeDeriv (h : ℝ → ℝ → ℝ) (η z : ℝ) : ℝ := deriv (fun s => h s z) η

/-- `h' = ∂_z h`. -/
noncomputable def spaceDeriv (h : ℝ → ℝ → ℝ) (η z : ℝ) : ℝ := deriv (fun s => h η s) z

/-- The Christoffel symbols in terms of `p = ℋ`, `A = ḣ/2`, `B = h'/2` and `E = e^h`. -/
private noncomputable def waveChristoffel (p A B E : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![p, 0, 0, 0; 0, p + A, 0, 0; 0, 0, p - A, 0; 0, 0, 0, p],
    !![0, E * (p + A), 0, 0; p + A, 0, 0, B; 0, 0, 0, 0; 0, -(E * B), 0, 0],
    !![0, 0, E⁻¹ * (p - A), 0; 0, 0, 0, 0; p - A, 0, 0, -B; 0, 0, E⁻¹ * B, 0],
    !![0, 0, 0, p; 0, B, 0, 0; 0, 0, -B, 0; p, 0, 0, 0]]

/-- The derivatives of `waveChristoffel`, from the derivatives of `p`, `A`, `B`, `E`. -/
private noncomputable def waveChristoffelDeriv (p A B E dp dA dB dE : ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![dp, 0, 0, 0; 0, dp + dA, 0, 0; 0, 0, dp - dA, 0; 0, 0, 0, dp],
    !![0, dE * (p + A) + E * (dp + dA), 0, 0; dp + dA, 0, 0, dB; 0, 0, 0, 0;
      0, -(dE * B + E * dB), 0, 0],
    !![0, 0, -dE / E ^ 2 * (p - A) + E⁻¹ * (dp - dA), 0; 0, 0, 0, 0; dp - dA, 0, 0, -dB;
      0, 0, -dE / E ^ 2 * B + E⁻¹ * dB, 0],
    !![0, 0, 0, dp; 0, dB, 0, 0; 0, 0, -dB, 0; dp, 0, 0, 0]]

/-- The algebraic part of the computation of the Ricci tensor. -/
private theorem ricci_algebra {p A B E pt At C Bz : ℝ} (hE : E ≠ 0) :
    let Γ := waveChristoffel p A B E
    let D : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun c =>
      waveChristoffelDeriv p A B E (![pt, 0, 0, 0] c) (![At, 0, 0, C] c) (![C, 0, 0, Bz] c)
        (![2 * A * E, 0, 0, 2 * B * E] c)
    (Matrix.of fun b d => ∑ i, (D i d - D d i + Γ i * Γ d - Γ d * Γ i) i b)
      = !![-3 * pt - 2 * A ^ 2, 0, 0, -2 * A * B;
          0, E * (pt + 2 * p ^ 2 + At + 2 * p * A - Bz), 0, 0;
          0, 0, E⁻¹ * (pt + 2 * p ^ 2 - At - 2 * p * A + Bz), 0;
          -2 * A * B, 0, 0, pt + 2 * p ^ 2 - 2 * B ^ 2] := by
  intro Γ D
  ext b d
  fin_cases b <;> fin_cases d <;>
    simp [Γ, D, waveChristoffel, waveChristoffelDeriv, Fin.sum_univ_four, Matrix.mul_apply] <;>
    first | ring1 | (field_simp; ring)

variable {a h} {y : Fin 4 → ℝ}

/-- A function of `(η, z)` has the derivative `∂_η` in the direction `0`, `∂_z` in the direction
`3` and none in the others. -/
theorem partialDeriv_planeFunction {f : ℝ → ℝ → ℝ} {d₁ d₂ : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) (y 0, y 3))
    (h1 : HasDerivAt (fun s => f s (y 3)) d₁ (y 0))
    (h2 : HasDerivAt (fun s => f (y 0) s) d₂ (y 3)) (c : Fin 4) :
    partialDeriv c (fun z : Fin 4 → ℝ => f (z 0) (z 3)) y = ![d₁, 0, 0, d₂] c := by
  set L := fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) (y 0, y 3) with hL
  have hF := hf.hasFDerivAt
  have g1 : HasDerivAt (fun s => f s (y 3)) (L (1, 0)) (y 0) :=
    hF.comp_hasDerivAt (f := fun s => (s, y 3)) (y 0)
      ((hasDerivAt_id (y 0)).prodMk (hasDerivAt_const _ (y 3)))
  have g2 : HasDerivAt (fun s => f (y 0) s) (L (0, 1)) (y 3) :=
    hF.comp_hasDerivAt (f := fun s => (y 0, s)) (y 3)
      ((hasDerivAt_const _ (y 0)).prodMk (hasDerivAt_id (y 3)))
  have e1 : d₁ = L (1, 0) := h1.unique g1
  have e2 : d₂ = L (0, 1) := h2.unique g2
  set P : (Fin 4 → ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 3) with hP
  have hc : HasFDerivAt (fun z : Fin 4 → ℝ => f (z 0) (z 3)) (L.comp P) y :=
    hF.comp (f := fun z : Fin 4 → ℝ => (z 0, z 3)) y P.hasFDerivAt
  rw [partialDeriv, hc.fderiv, e1, e2]
  have h0 : L (0, 0) = 0 := map_zero L
  fin_cases c <;> simp [hP, h0]

/-- The first and second derivatives of a smooth `h(η, z)`; the mixed ones agree. -/
theorem planeFunction_derivatives
    (hh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => h p.1 p.2) (a.times ×ˢ univ)) {η z : ℝ}
    (hη : η ∈ a.times) :
    (DifferentiableAt ℝ (fun q : ℝ × ℝ => h q.1 q.2) (η, z) ∧
      HasDerivAt (fun s => h s z) (timeDeriv h η z) η ∧
      HasDerivAt (fun s => h η s) (spaceDeriv h η z) z) ∧
    (DifferentiableAt ℝ (fun q : ℝ × ℝ => timeDeriv h q.1 q.2) (η, z) ∧
      HasDerivAt (fun s => timeDeriv h s z) (timeDeriv (timeDeriv h) η z) η ∧
      HasDerivAt (fun s => timeDeriv h η s) (spaceDeriv (timeDeriv h) η z) z) ∧
    (DifferentiableAt ℝ (fun q : ℝ × ℝ => spaceDeriv h q.1 q.2) (η, z) ∧
      HasDerivAt (fun s => spaceDeriv h s z) (spaceDeriv (timeDeriv h) η z) η ∧
      HasDerivAt (fun s => spaceDeriv h η s) (spaceDeriv (spaceDeriv h) η z) z) := by
  set U : Set (ℝ × ℝ) := a.times ×ˢ univ with hU
  have hUo : IsOpen U := a.isOpen_times.prod isOpen_univ
  set F : ℝ × ℝ → ℝ := fun p => h p.1 p.2 with hF
  have hmem : ∀ s ∈ a.times, ∀ t : ℝ, ((s, t) : ℝ × ℝ) ∈ U := fun s hs t => ⟨hs, mem_univ _⟩
  have hdiff : ∀ {G : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ G U → ∀ q ∈ U, DifferentiableAt ℝ G q :=
    fun hG q hq => (hG.contDiffAt (hUo.mem_nhds hq)).differentiableAt (by simp)
  have l1 : ∀ {G : ℝ × ℝ → ℝ} {s t : ℝ}, DifferentiableAt ℝ G (s, t) →
      HasDerivAt (fun s => G (s, t)) (fderiv ℝ G (s, t) (1, 0)) s := fun {G s t} hG =>
    hG.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  have l2 : ∀ {G : ℝ × ℝ → ℝ} {s t : ℝ}, DifferentiableAt ℝ G (s, t) →
      HasDerivAt (fun t => G (s, t)) (fderiv ℝ G (s, t) (0, 1)) t := fun {G s t} hG =>
    hG.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  have hdir : ∀ v : ℝ × ℝ, ContDiffOn ℝ ∞ (fun q => fderiv ℝ F q v) U := fun v q hq =>
    (((hh.contDiffAt (hUo.mem_nhds hq)).fderiv_right (m := ∞) le_rfl).clm_apply
      contDiffAt_const).contDiffWithinAt
  have ht : ∀ s ∈ a.times, ∀ t, timeDeriv h s t = fderiv ℝ F (s, t) (1, 0) := fun s hs t =>
    (l1 (hdiff hh _ (hmem s hs t))).deriv
  have hz : ∀ s ∈ a.times, ∀ t, spaceDeriv h s t = fderiv ℝ F (s, t) (0, 1) := fun s hs t =>
    (l2 (hdiff hh _ (hmem s hs t))).deriv
  have hnhds : U ∈ 𝓝 (η, z) := hUo.mem_nhds (hmem η hη z)
  have het : (fun q : ℝ × ℝ => timeDeriv h q.1 q.2) =ᶠ[𝓝 (η, z)] fun q => fderiv ℝ F q (1, 0) :=
    Filter.eventuallyEq_of_mem hnhds fun q hq => ht _ hq.1 _
  have hez : (fun q : ℝ × ℝ => spaceDeriv h q.1 q.2) =ᶠ[𝓝 (η, z)] fun q => fderiv ℝ F q (0, 1) :=
    Filter.eventuallyEq_of_mem hnhds fun q hq => hz _ hq.1 _
  have dt : DifferentiableAt ℝ (fun q : ℝ × ℝ => timeDeriv h q.1 q.2) (η, z) :=
    (hdiff (hdir (1, 0)) _ (hmem η hη z)).congr_of_eventuallyEq het
  have dz : DifferentiableAt ℝ (fun q : ℝ × ℝ => spaceDeriv h q.1 q.2) (η, z) :=
    (hdiff (hdir (0, 1)) _ (hmem η hη z)).congr_of_eventuallyEq hez
  have h0 := hdiff hh _ (hmem η hη z)
  -- the mixed derivatives agree
  have hmixed : deriv (fun s => spaceDeriv h s z) η = spaceDeriv (timeDeriv h) η z := by
    have h2 : ContDiffAt ℝ 2 F (η, z) :=
      (hh.contDiffAt hnhds).of_le (WithTop.coe_le_coe.2 le_top)
    have hsym := h2.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
    have hd : DifferentiableAt ℝ (fderiv ℝ F) (η, z) :=
      (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have happ : ∀ v w : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ F q v) (η, z) w
        = fderiv ℝ (fderiv ℝ F) (η, z) w v := fun v w => by
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    have e1 : (fun s => spaceDeriv h s z) =ᶠ[𝓝 η] fun s => fderiv ℝ F (s, z) (0, 1) :=
      Filter.eventuallyEq_of_mem (a.isOpen_times.mem_nhds hη) fun s hs => hz s hs z
    have e2 : (fun t => timeDeriv h η t) = fun t => fderiv ℝ F (η, t) (1, 0) :=
      funext fun t => ht η hη t
    rw [e1.deriv_eq, spaceDeriv, e2, (l1 (hdiff (hdir (0, 1)) _ (hmem η hη z))).deriv,
      (l2 (hdiff (hdir (1, 0)) _ (hmem η hη z))).deriv, happ, happ, hsym]
  exact ⟨⟨h0, (l1 h0).differentiableAt.hasDerivAt, (l2 h0).differentiableAt.hasDerivAt⟩,
    ⟨dt, (l1 (G := fun q => timeDeriv h q.1 q.2) dt).differentiableAt.hasDerivAt,
      (l2 (G := fun q => timeDeriv h q.1 q.2) dt).differentiableAt.hasDerivAt⟩,
    ⟨dz, hmixed ▸ (l1 (G := fun q => spaceDeriv h q.1 q.2) dz).differentiableAt.hasDerivAt,
      (l2 (G := fun q => spaceDeriv h q.1 q.2) dz).differentiableAt.hasDerivAt⟩⟩

variable {hh : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => h p.1 p.2) (a.times ×ˢ univ)}

private theorem christoffel_waveMetric (hy : y ∈ conformalDomain a) (c : Fin 4) :
    (waveMetric a h hh).christoffel y c
      = waveChristoffel (hubbleRate a (y 0)) (timeDeriv h (y 0) (y 3) / 2)
          (spaceDeriv h (y 0) (y 3) / 2) (Real.exp (h (y 0) (y 3))) c := by
  obtain ⟨⟨hd, ht, hz⟩, -, -⟩ := planeFunction_derivatives (z := y 3) hh hy
  have h0 := a.ne_zero hy
  have hd_entry : ∀ i c : Fin 4, partialDeriv c (waveDiagonal a h i) y
      = waveDiagonal a h i y
        * ![2 * hubbleRate a (y 0) + plusSign i * timeDeriv h (y 0) (y 3), 0, 0,
          plusSign i * spaceDeriv h (y 0) (y 3)] c := by
    intro i c
    set σ : ℝ := if i = 0 then 1 else -1 with hσ
    set f : ℝ → ℝ → ℝ := fun s t => σ * a.toFun s ^ 2 * Real.exp (plusSign i * h s t) with hf
    have e : waveDiagonal a h i = fun w => f (w 0) (w 3) := rfl
    have df : DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) (y 0, y 3) :=
      (((show DifferentiableAt ℝ (fun q : ℝ × ℝ => a.toFun q.1) (y 0, y 3) from
        (a.hasDerivAt hy).differentiableAt.comp (f := Prod.fst) (y 0, y 3)
          differentiableAt_fst).pow 2).const_mul σ).mul (hd.const_mul (plusSign i)).exp
    have d1 : HasDerivAt (fun s => f s (y 3))
        (f (y 0) (y 3)
          * (2 * hubbleRate a (y 0) + plusSign i * timeDeriv h (y 0) (y 3))) (y 0) := by
      refine ((((a.hasDerivAt hy).pow 2).const_mul σ).mul (ht.const_mul (plusSign i)).exp
        ).congr_deriv ?_
      simp only [hf, hubbleRate, Pi.pow_apply]
      push_cast
      field_simp
    have d2 : HasDerivAt (fun t => f (y 0) t)
        (f (y 0) (y 3) * (plusSign i * spaceDeriv h (y 0) (y 3))) (y 3) := by
      refine ((hz.const_mul (plusSign i)).exp.const_mul (σ * a.toFun (y 0) ^ 2)).congr_deriv ?_
      simp only [hf]
      ring
    rw [e, partialDeriv_planeFunction df d1 d2]
    fin_cases c <;> simp
  ext i b
  refine (ChartMetric.christoffel_ofDiagonal (h := waveDiagonal a h) hy c i b).trans ?_
  simp only [hd_entry]
  have hE := Real.exp_ne_zero (h (y 0) (y 3))
  fin_cases c <;> fin_cases i <;> fin_cases b <;>
    simp [waveChristoffel, waveDiagonal, conformalDiagonal, plusSign, Real.exp_neg] <;>
    field_simp <;> ring

/-- The **Ricci tensor** of the wave. -/
private theorem ricci_waveMetric (hy : y ∈ conformalDomain a) :
    let p := hubbleRate a (y 0)
    let pt := deriv (hubbleRate a) (y 0)
    let A := timeDeriv h (y 0) (y 3) / 2
    let B := spaceDeriv h (y 0) (y 3) / 2
    let At := timeDeriv (timeDeriv h) (y 0) (y 3) / 2
    let Bz := spaceDeriv (spaceDeriv h) (y 0) (y 3) / 2
    let E := Real.exp (h (y 0) (y 3))
    (waveMetric a h hh).ricci y
      = !![-3 * pt - 2 * A ^ 2, 0, 0, -2 * A * B;
          0, E * (pt + 2 * p ^ 2 + At + 2 * p * A - Bz), 0, 0;
          0, 0, E⁻¹ * (pt + 2 * p ^ 2 - At - 2 * p * A + Bz), 0;
          -2 * A * B, 0, 0, pt + 2 * p ^ 2 - 2 * B ^ 2] := by
  intro p pt A B At Bz E
  set C : ℝ := spaceDeriv (timeDeriv h) (y 0) (y 3) / 2 with hC
  refine Eq.trans ?_ (ricci_algebra (C := C) (Real.exp_ne_zero _))
  have hopen := isOpen_conformalDomain a
  have hΓ : ∀ c d : Fin 4, matrixDeriv c (fun w => (waveMetric a h hh).christoffel w d) y
      = waveChristoffelDeriv p A B E (![pt, 0, 0, 0] c) (![At, 0, 0, C] c) (![C, 0, 0, Bz] c)
          (![2 * A * E, 0, 0, 2 * B * E] c) d := by
    intro c d
    have he : (fun w => (waveMetric a h hh).christoffel w d) =ᶠ[𝓝 y] fun w =>
        waveChristoffel (hubbleRate a (w 0)) (timeDeriv h (w 0) (w 3) / 2)
          (spaceDeriv h (w 0) (w 3) / 2) (Real.exp (h (w 0) (w 3))) d :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) fun w hw => christoffel_waveMetric hw d
    rw [matrixDeriv_congr he]
    obtain ⟨⟨d0, t0, z0⟩, ⟨d1, t1, z1⟩, ⟨d2, t2, z2⟩⟩ := planeFunction_derivatives (z := y 3) hh hy
    have hp : HasDerivAt (hubbleRate a) pt (y 0) :=
      (Cosmology.hasDerivAt_hubbleRate a hy).differentiableAt.hasDerivAt
    -- the four scalar functions as functions on spacetime
    set P : (Fin 4 → ℝ) → ℝ := fun w => hubbleRate a (w 0) with hPdef
    set Q : (Fin 4 → ℝ) → ℝ := fun w => timeDeriv h (w 0) (w 3) / 2 with hQdef
    set R : (Fin 4 → ℝ) → ℝ := fun w => spaceDeriv h (w 0) (w 3) / 2 with hRdef
    set S : (Fin 4 → ℝ) → ℝ := fun w => Real.exp (h (w 0) (w 3)) with hSdef
    have dplane : ∀ {f : ℝ → ℝ → ℝ}, DifferentiableAt ℝ (fun q : ℝ × ℝ => f q.1 q.2) (y 0, y 3) →
        DifferentiableAt ℝ (fun w : Fin 4 → ℝ => f (w 0) (w 3)) y := fun hf =>
      hf.comp y (f := fun w : Fin 4 → ℝ => (w 0, w 3))
        ((differentiableAt_apply 0 y).prodMk (differentiableAt_apply 3 y))
    have dP : DifferentiableAt ℝ P y := hp.differentiableAt.comp y (differentiableAt_apply 0 y)
    have dQ : DifferentiableAt ℝ Q y := by
      simp only [hQdef, div_eq_mul_inv]
      exact (dplane (f := timeDeriv h) d1).mul_const _
    have dR : DifferentiableAt ℝ R y := by
      simp only [hRdef, div_eq_mul_inv]
      exact (dplane (f := spaceDeriv h) d2).mul_const _
    have dS : DifferentiableAt ℝ S y := (dplane (f := h) d0).exp
    have pP : partialDeriv c P y = ![pt, 0, 0, 0] c := by
      rw [hPdef, partialDeriv_coord (F := hubbleRate a) hp]
      fin_cases c <;> simp
    have pQ : partialDeriv c Q y = ![At, 0, 0, C] c :=
      partialDeriv_planeFunction (f := fun s t => timeDeriv h s t / 2)
        (by simp only [div_eq_mul_inv]; exact d1.mul_const _)
        (t1.div_const 2) (z1.div_const 2) c
    have pR : partialDeriv c R y = ![C, 0, 0, Bz] c :=
      partialDeriv_planeFunction (f := fun s t => spaceDeriv h s t / 2)
        (by simp only [div_eq_mul_inv]; exact d2.mul_const _)
        (t2.div_const 2) (z2.div_const 2) c
    have pS : partialDeriv c S y = ![2 * A * E, 0, 0, 2 * B * E] c := by
      have e1 : HasDerivAt (fun s => Real.exp (h s (y 3))) (2 * A * E) (y 0) := by
        refine t0.exp.congr_deriv ?_
        ring
      have e2 : HasDerivAt (fun t => Real.exp (h (y 0) t)) (2 * B * E) (y 3) := by
        refine z0.exp.congr_deriv ?_
        ring
      exact partialDeriv_planeFunction (f := fun s t => Real.exp (h s t)) d0.exp e1 e2 c
    have hS0 : S y ≠ 0 := Real.exp_ne_zero _
    have hp' : ∀ {f g : (Fin 4 → ℝ) → ℝ}, DifferentiableAt ℝ f y → DifferentiableAt ℝ g y →
        partialDeriv c (fun w => f w + g w) y = partialDeriv c f y + partialDeriv c g y ∧
        partialDeriv c (fun w => f w - g w) y = partialDeriv c f y - partialDeriv c g y ∧
        partialDeriv c (fun w => f w * g w) y
          = partialDeriv c f y * g y + f y * partialDeriv c g y := fun hf hg =>
      ⟨partialDeriv_add hf hg, partialDeriv_sub hf hg, partialDeriv_mul hf hg⟩
    have dSi : DifferentiableAt ℝ (fun w => (S w)⁻¹) y := dS.inv hS0
    have pSi : partialDeriv c (fun w => (S w)⁻¹) y = -partialDeriv c S y / S y ^ 2 := by
      rw [partialDeriv, show (fun w => (S w)⁻¹) = Inv.inv ∘ S from rfl,
        ((hasDerivAt_inv hS0).comp_hasFDerivAt y dS.hasFDerivAt).fderiv, _root_.smul_apply,
        smul_eq_mul, partialDeriv]
      ring
    ext i j
    rw [matrixDeriv_apply]
    change partialDeriv c (fun w => waveChristoffel (P w) (Q w) (R w) (S w) d i j) y
      = waveChristoffelDeriv (P y) (Q y) (R y) (S y) (![pt, 0, 0, 0] c) (![At, 0, 0, C] c)
          (![C, 0, 0, Bz] c) (![2 * A * E, 0, 0, 2 * B * E] c) d i j
    rw [← pP, ← pQ, ← pR, ← pS]
    have dPQ : DifferentiableAt ℝ (fun w => P w + Q w) y := dP.add dQ
    have dPQ' : DifferentiableAt ℝ (fun w => P w - Q w) y := dP.sub dQ
    have dSR : DifferentiableAt ℝ (fun w => S w * R w) y := dS.mul dR
    fin_cases d <;> fin_cases i <;> fin_cases j <;>
      simp [waveChristoffel, waveChristoffelDeriv, partialDeriv_neg, (hp' dP dQ).1,
        (hp' dP dQ).2.1, (hp' dS dPQ).2.2, (hp' dS dR).2.2, (hp' dSi dPQ').2.2,
        (hp' dSi dR).2.2, pSi]
  ext b d
  rw [ChartMetric.ricci, Matrix.of_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ChartMetric.riemann, hΓ, hΓ, christoffel_waveMetric hy, christoffel_waveMetric hy]

/-- **The scalar curvature** of the wave:
`R = -(6 (ℋ̇ + ℋ²) + (ḣ² - h'²)/2)/a²`. -/
theorem scalarCurvature_waveMetric (hy : y ∈ conformalDomain a) :
    (waveMetric a h hh).scalarCurvature y
      = -(6 * (deriv (hubbleRate a) (y 0) + hubbleRate a (y 0) ^ 2)
        + (timeDeriv h (y 0) (y 3) ^ 2 - spaceDeriv h (y 0) (y 3) ^ 2) / 2)
        / a.toFun (y 0) ^ 2 := by
  have hinv : (waveMetric a h hh).inverse y
      = Matrix.diagonal fun i => (waveDiagonal a h i y)⁻¹ := ChartMetric.inverse_ofDiagonal hy
  have h0 := a.ne_zero hy
  have hE := Real.exp_ne_zero (h (y 0) (y 3))
  rw [ChartMetric.scalarCurvature, hinv, ricci_waveMetric hy, Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one,
    Matrix.empty_val', waveDiagonal, conformalDiagonal, plusSign, Fin.reduceEq, ↓reduceIte,
    zero_mul, one_mul, neg_one_mul, Real.exp_zero, Real.exp_neg]
  field_simp
  ring

/-- **The Einstein tensor** of the wave, exactly. -/
theorem einstein_waveMetric (hy : y ∈ conformalDomain a) :
    let p := hubbleRate a (y 0)
    let q := -(2 * deriv (hubbleRate a) (y 0) + hubbleRate a (y 0) ^ 2)
    let ht := timeDeriv h (y 0) (y 3)
    let hz := spaceDeriv h (y 0) (y 3)
    let w := timeDeriv (timeDeriv h) (y 0) (y 3) + 2 * p * ht
      - spaceDeriv (spaceDeriv h) (y 0) (y 3)
    let E := Real.exp (h (y 0) (y 3))
    (waveMetric a h hh).einstein y
      = !![3 * p ^ 2 - (ht ^ 2 + hz ^ 2) / 4, 0, 0, -(ht * hz) / 2;
          0, E * (q + w / 2 - ht ^ 2 / 4 + hz ^ 2 / 4), 0, 0;
          0, 0, E⁻¹ * (q - w / 2 - ht ^ 2 / 4 + hz ^ 2 / 4), 0;
          -(ht * hz) / 2, 0, 0, q - (ht ^ 2 + hz ^ 2) / 4] := by
  intro p q ht hz w E
  have h0 := a.ne_zero hy
  have hg : (waveMetric a h hh).toFun y = Matrix.diagonal fun i => waveDiagonal a h i y := rfl
  have hE : E ≠ 0 := Real.exp_ne_zero _
  rw [ChartMetric.einstein, scalarCurvature_waveMetric hy, ricci_waveMetric hy, hg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [waveDiagonal, conformalDiagonal, plusSign, Real.exp_neg, p, q, ht, hz, w, E] <;>
    field_simp <;> ring

/-- The metric of the wave with `h = 0` is that of the universe without it. -/
theorem waveMetric_zero
    (h0 : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℝ)) (a.times ×ˢ univ)) :
    waveMetric a (fun _ _ => 0) h0 = conformalMetric a := by
  have e : waveDiagonal a (fun _ _ => 0) = conformalDiagonal a := by
    funext i y
    rw [waveDiagonal, mul_zero, Real.exp_zero, mul_one]
  simp only [waveMetric, conformalMetric, e]

/-- **The curvature of the expanding universe in conformal time**: `R = -6 a''/a³`. With the
conventions of this library `R = -12 H²` in de Sitter spacetime. -/
theorem scalarCurvature_conformalMetric (hy : y ∈ conformalDomain a) :
    (conformalMetric a).scalarCurvature y
      = -(6 * deriv (deriv a.toFun) (y 0)) / a.toFun (y 0) ^ 3 := by
  have h0 : ContDiffOn ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℝ)) (a.times ×ˢ univ) := contDiffOn_const
  have ht : timeDeriv (fun _ _ => 0) = fun _ _ => 0 := by
    funext s t
    rw [timeDeriv, deriv_const]
  have hz : spaceDeriv (fun _ _ => 0) = fun _ _ => 0 := by
    funext s t
    rw [spaceDeriv, deriv_const]
  have ha := a.ne_zero hy
  rw [← waveMetric_zero h0, scalarCurvature_waveMetric hy, ht, hz,
    (Cosmology.hasDerivAt_hubbleRate a hy).deriv]
  simp only [sub_add_cancel, zero_pow two_ne_zero, sub_zero, zero_div, add_zero]
  field_simp

end PhysicsMath.Relativity.Cosmology
