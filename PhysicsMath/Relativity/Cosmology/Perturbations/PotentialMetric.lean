module

public import PhysicsMath.Relativity.Cosmology.Fluctuations.WaveMetric

/-!
# The curvature of a metric with two potentials

The metric `g = diag(e^(2F), -e^(2G), -e^(2G), -e^(2G))` in the coordinates `(η, x, y, z)`, where
`F` and `G` are smooth functions of `(η, z)`. Its Einstein tensor is computed exactly, without any
approximation. With a dot for `∂_η`, a prime for `∂_z` and `q = e^(2G - 2F)`:

- `G_00 = 3 Ġ² - (2 G'' + G'²)/q`
- `G_03 = G_30 = -2 Ġ' + 2 F' Ġ`
- `G_11 = G_22 = q (-2 G̈ - 3 Ġ² + 2 Ḟ Ġ) + F'' + G'' + F'²`
- `G_33 = q (-2 G̈ - 3 Ġ² + 2 Ḟ Ġ) + 2 F' G' + G'²`

and the other components vanish. With `F = G = log a` this is a flat expanding universe in
conformal time, and `F = log a + Φ`, `G = log a - Ψ` is that universe with a potential.

## Inputs
The form of the metric. Pure geometry: no field equation is used here. The scale factor only
provides the set of times on which `F` and `G` are defined.

## Main definitions
- `potentialMetric a F G`

## Main results
- `einstein_potentialMetric`

## Not covered
Functions that depend on `x` or `y`, and metrics with off-diagonal terms (other gauges, vector
perturbations, gravitational waves).

## References
- E. Lifshitz, *On the gravitational stability of the expanding universe*, J. Phys. (USSR) 10, 116
  (1946)
- J. M. Bardeen, *Gauge-invariant cosmological perturbations*, Phys. Rev. D 22, 1882 (1980)
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.Cosmology

variable (a : ScaleFactor) (F G : ℝ → ℝ → ℝ)

/-- The diagonal entries `e^(2F), -e^(2G), -e^(2G), -e^(2G)`. -/
noncomputable def potentialDiagonal (i : Fin 4) (y : Fin 4 → ℝ) : ℝ :=
  (if i = 0 then 1 else -1) * Real.exp (2 * (if i = 0 then F else G) (y 0) (y 3))

variable {a F G} in
/-- The exponent of the `i`-th diagonal entry is smooth. -/
theorem contDiffOn_potential_ite
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) (a.times ×ˢ univ))
    (hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => G p.1 p.2) (a.times ×ˢ univ)) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (if i = 0 then F else G) p.1 p.2) (a.times ×ˢ univ) := by
  split
  exacts [hF, hG]

/-- The metric `diag(e^(2F), -e^(2G), -e^(2G), -e^(2G))` for smooth functions `F(η, z)` and
`G(η, z)`. -/
noncomputable def potentialMetric
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) (a.times ×ˢ univ))
    (hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => G p.1 p.2) (a.times ×ˢ univ)) : ChartMetric 4 :=
  ChartMetric.ofDiagonal (conformalDomain a) (isOpen_conformalDomain a) (potentialDiagonal F G)
    (fun i => contDiffOn_const.mul
      (contDiffOn_const.mul (contDiffOn_planeFunction (contDiffOn_potential_ite hF hG i))).exp)
    (fun _ _ _ => mul_ne_zero (by split <;> norm_num) (Real.exp_ne_zero _))

/-- The Christoffel symbols in terms of `Ḟ`, `F'`, `Ġ`, `G'` and `q = e^(2G - 2F)`. -/
private noncomputable def potChristoffel (Ft Fz Gt Gz q : ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![Ft, 0, 0, Fz; 0, Gt, 0, 0; 0, 0, Gt, 0; q⁻¹ * Fz, 0, 0, Gt],
    !![0, q * Gt, 0, 0; Gt, 0, 0, Gz; 0, 0, 0, 0; 0, -Gz, 0, 0],
    !![0, 0, q * Gt, 0; 0, 0, 0, 0; Gt, 0, 0, Gz; 0, 0, -Gz, 0],
    !![Fz, 0, 0, q * Gt; 0, Gz, 0, 0; 0, 0, Gz, 0; Gt, 0, 0, Gz]]

/-- The derivatives of `potChristoffel`; `dqF` is that of `q⁻¹ F'` and `dqG` that of `q Ġ`. -/
private noncomputable def potChristoffelDeriv (dFt dFz dGt dGz dqF dqG : ℝ) :
    Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![dFt, 0, 0, dFz; 0, dGt, 0, 0; 0, 0, dGt, 0; dqF, 0, 0, dGt],
    !![0, dqG, 0, 0; dGt, 0, 0, dGz; 0, 0, 0, 0; 0, -dGz, 0, 0],
    !![0, 0, dqG, 0; 0, 0, 0, 0; dGt, 0, 0, dGz; 0, 0, -dGz, 0],
    !![dFz, 0, 0, dqG; 0, dGz, 0, 0; 0, 0, dGz, 0; dGt, 0, 0, dGz]]

/-- The algebraic part of the computation of the Ricci tensor. -/
private theorem potRicci_algebra {Ft Fz Gt Gz q Ftt Ftz Fzz Gtt Gtz Gzz : ℝ} (hq : q ≠ 0) :
    let Γ := potChristoffel Ft Fz Gt Gz q
    let D : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun c =>
      potChristoffelDeriv (![Ftt, 0, 0, Ftz] c) (![Ftz, 0, 0, Fzz] c) (![Gtt, 0, 0, Gtz] c)
        (![Gtz, 0, 0, Gzz] c)
        (![q⁻¹ * (Ftz - 2 * (Gt - Ft) * Fz), 0, 0, q⁻¹ * (Fzz - 2 * (Gz - Fz) * Fz)] c)
        (![q * (Gtt + 2 * (Gt - Ft) * Gt), 0, 0, q * (Gtz + 2 * (Gz - Fz) * Gt)] c)
    let X := 3 * Gt ^ 2 - (2 * Gzz + Gz ^ 2) / q
    let S := q * (-2 * Gtt - 3 * Gt ^ 2 + 2 * Ft * Gt)
    let Y := S + Fzz + Gzz + Fz ^ 2
    let Z := S + 2 * Fz * Gz + Gz ^ 2
    let W := -2 * Gtz + 2 * Fz * Gt
    (Matrix.of fun b d => ∑ i, (D i d - D d i + Γ i * Γ d - Γ d * Γ i) i b)
      = !![X / 2 + (2 * Y + Z) / (2 * q), 0, 0, W;
          0, q * X / 2 - Z / 2, 0, 0;
          0, 0, q * X / 2 - Z / 2, 0;
          W, 0, 0, q * X / 2 + Z / 2 - Y] := by
  intro Γ D X S Y Z W
  ext b d
  fin_cases b <;> fin_cases d <;>
    simp [Γ, D, X, S, Y, Z, W, potChristoffel, potChristoffelDeriv, Fin.sum_univ_four,
      Matrix.mul_apply] <;>
    (field_simp; ring)

variable {a F G} {y : Fin 4 → ℝ}
  {hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) (a.times ×ˢ univ)}
  {hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => G p.1 p.2) (a.times ×ˢ univ)}

private theorem christoffel_potentialMetric (hy : y ∈ conformalDomain a) (c : Fin 4) :
    (potentialMetric a F G hF hG).christoffel y c
      = potChristoffel (timeDeriv F (y 0) (y 3)) (spaceDeriv F (y 0) (y 3))
          (timeDeriv G (y 0) (y 3)) (spaceDeriv G (y 0) (y 3))
          (Real.exp (2 * G (y 0) (y 3) - 2 * F (y 0) (y 3))) c := by
  have hd_entry : ∀ i c : Fin 4, partialDeriv c (potentialDiagonal F G i) y
      = potentialDiagonal F G i y
        * (2 * ![timeDeriv (if i = 0 then F else G) (y 0) (y 3), 0, 0,
          spaceDeriv (if i = 0 then F else G) (y 0) (y 3)] c) := by
    intro i c
    set K := if i = 0 then F else G with hK
    set σ : ℝ := if i = 0 then 1 else -1 with hσ
    obtain ⟨⟨hd, ht, hz⟩, -, -⟩ :=
      planeFunction_derivatives (z := y 3) (contDiffOn_potential_ite hF hG i) hy
    rw [← hK] at hd ht hz
    have e : potentialDiagonal F G i = fun w => σ * Real.exp (2 * K (w 0) (w 3)) := rfl
    have d1 : HasDerivAt (fun s => σ * Real.exp (2 * K s (y 3)))
        (σ * Real.exp (2 * K (y 0) (y 3)) * (2 * timeDeriv K (y 0) (y 3))) (y 0) := by
      refine ((ht.const_mul 2).exp.const_mul σ).congr_deriv ?_
      ring
    have d2 : HasDerivAt (fun t => σ * Real.exp (2 * K (y 0) t))
        (σ * Real.exp (2 * K (y 0) (y 3)) * (2 * spaceDeriv K (y 0) (y 3))) (y 3) := by
      refine ((hz.const_mul 2).exp.const_mul σ).congr_deriv ?_
      ring
    rw [e, partialDeriv_planeFunction (f := fun s t => σ * Real.exp (2 * K s t))
      ((hd.const_mul 2).exp.const_mul σ) d1 d2]
    fin_cases c <;> simp
  ext i b
  refine (ChartMetric.christoffel_ofDiagonal (h := potentialDiagonal F G) hy c i b).trans ?_
  simp only [hd_entry]
  have h1 := Real.exp_ne_zero (2 * F (y 0) (y 3))
  have h2 := Real.exp_ne_zero (2 * G (y 0) (y 3))
  fin_cases c <;> fin_cases i <;> fin_cases b <;>
    simp [potChristoffel, potentialDiagonal, Real.exp_sub] <;> field_simp

/-- The derivatives of the two products with `q = e^(2G - 2F)` among the Christoffel symbols. -/
private theorem partialDeriv_potential_products (hF : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2)
    (a.times ×ˢ univ)) (hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => G p.1 p.2) (a.times ×ˢ univ))
    (hy : y ∈ conformalDomain a) (c : Fin 4) :
    let Ft := timeDeriv F (y 0) (y 3)
    let Fz := spaceDeriv F (y 0) (y 3)
    let Gt := timeDeriv G (y 0) (y 3)
    let Gz := spaceDeriv G (y 0) (y 3)
    let q := Real.exp (2 * G (y 0) (y 3) - 2 * F (y 0) (y 3))
    partialDeriv c (fun w : Fin 4 → ℝ =>
          Real.exp (2 * G (w 0) (w 3) - 2 * F (w 0) (w 3)) * timeDeriv G (w 0) (w 3)) y
        = ![q * (timeDeriv (timeDeriv G) (y 0) (y 3) + 2 * (Gt - Ft) * Gt), 0, 0,
            q * (spaceDeriv (timeDeriv G) (y 0) (y 3) + 2 * (Gz - Fz) * Gt)] c
      ∧ partialDeriv c (fun w : Fin 4 → ℝ =>
          (Real.exp (2 * G (w 0) (w 3) - 2 * F (w 0) (w 3)))⁻¹ * spaceDeriv F (w 0) (w 3)) y
        = ![q⁻¹ * (spaceDeriv (timeDeriv F) (y 0) (y 3) - 2 * (Gt - Ft) * Fz), 0, 0,
            q⁻¹ * (spaceDeriv (spaceDeriv F) (y 0) (y 3) - 2 * (Gz - Fz) * Fz)] c := by
  intro Ft Fz Gt Gz q
  obtain ⟨⟨f0, ft, fz⟩, -, ⟨f2, fzt, fzz⟩⟩ := planeFunction_derivatives (z := y 3) hF hy
  obtain ⟨⟨g0, gt, gz⟩, ⟨g1, gtt, gtz⟩, -⟩ := planeFunction_derivatives (z := y 3) hG hy
  have eq1 : HasDerivAt (fun s => Real.exp (2 * G s (y 3) - 2 * F s (y 3)))
      (q * (2 * (Gt - Ft))) (y 0) := by
    refine ((gt.const_mul 2).sub (ft.const_mul 2)).exp.congr_deriv ?_
    simp only [Pi.sub_apply, q, Gt, Ft]
    ring
  have eq2 : HasDerivAt (fun t => Real.exp (2 * G (y 0) t - 2 * F (y 0) t))
      (q * (2 * (Gz - Fz))) (y 3) := by
    refine ((gz.const_mul 2).sub (fz.const_mul 2)).exp.congr_deriv ?_
    simp only [Pi.sub_apply, q, Gz, Fz]
    ring
  have dq := ((g0.const_mul 2).sub (f0.const_mul 2)).exp
  have pqG : partialDeriv c (fun w : Fin 4 → ℝ =>
        Real.exp (2 * G (w 0) (w 3) - 2 * F (w 0) (w 3)) * timeDeriv G (w 0) (w 3)) y
      = ![q * (timeDeriv (timeDeriv G) (y 0) (y 3) + 2 * (Gt - Ft) * Gt), 0, 0,
          q * (spaceDeriv (timeDeriv G) (y 0) (y 3) + 2 * (Gz - Fz) * Gt)] c := by
    refine partialDeriv_planeFunction
      (f := fun s t => Real.exp (2 * G s t - 2 * F s t) * timeDeriv G s t) (dq.mul g1)
      ((eq1.mul gtt).congr_deriv ?_) ((eq2.mul gtz).congr_deriv ?_) c
    · simp only [q, Gt]
      ring
    · simp only [q, Gt]
      ring
  have pqF : partialDeriv c (fun w : Fin 4 → ℝ =>
        (Real.exp (2 * G (w 0) (w 3) - 2 * F (w 0) (w 3)))⁻¹ * spaceDeriv F (w 0) (w 3)) y
      = ![q⁻¹ * (spaceDeriv (timeDeriv F) (y 0) (y 3) - 2 * (Gt - Ft) * Fz), 0, 0,
          q⁻¹ * (spaceDeriv (spaceDeriv F) (y 0) (y 3) - 2 * (Gz - Fz) * Fz)] c := by
    have hq : q ≠ 0 := Real.exp_ne_zero _
    refine partialDeriv_planeFunction
      (f := fun s t => (Real.exp (2 * G s t - 2 * F s t))⁻¹ * spaceDeriv F s t)
      ((dq.inv (Real.exp_ne_zero _)).mul f2)
      (((eq1.inv (Real.exp_ne_zero _)).mul fzt).congr_deriv ?_)
      (((eq2.inv (Real.exp_ne_zero _)).mul fzz).congr_deriv ?_) c
    · change -(q * (2 * (Gt - Ft))) / q ^ 2 * Fz + q⁻¹ * _ = _
      field_simp
      ring
    · change -(q * (2 * (Gz - Fz))) / q ^ 2 * Fz + q⁻¹ * _ = _
      field_simp
      ring
  exact ⟨pqG, pqF⟩

/-- The **Ricci tensor** of the metric with two potentials. -/
private theorem ricci_potentialMetric (hy : y ∈ conformalDomain a) :
    let Ft := timeDeriv F (y 0) (y 3)
    let Fz := spaceDeriv F (y 0) (y 3)
    let Gt := timeDeriv G (y 0) (y 3)
    let Gz := spaceDeriv G (y 0) (y 3)
    let q := Real.exp (2 * G (y 0) (y 3) - 2 * F (y 0) (y 3))
    let X := 3 * Gt ^ 2 - (2 * spaceDeriv (spaceDeriv G) (y 0) (y 3) + Gz ^ 2) / q
    let S := q * (-2 * timeDeriv (timeDeriv G) (y 0) (y 3) - 3 * Gt ^ 2 + 2 * Ft * Gt)
    let Y := S + spaceDeriv (spaceDeriv F) (y 0) (y 3) + spaceDeriv (spaceDeriv G) (y 0) (y 3)
      + Fz ^ 2
    let Z := S + 2 * Fz * Gz + Gz ^ 2
    let W := -2 * spaceDeriv (timeDeriv G) (y 0) (y 3) + 2 * Fz * Gt
    (potentialMetric a F G hF hG).ricci y
      = !![X / 2 + (2 * Y + Z) / (2 * q), 0, 0, W;
          0, q * X / 2 - Z / 2, 0, 0;
          0, 0, q * X / 2 - Z / 2, 0;
          W, 0, 0, q * X / 2 + Z / 2 - Y] := by
  intro Ft Fz Gt Gz q X S Y Z W
  refine Eq.trans ?_ (potRicci_algebra (Ft := Ft) (Fz := Fz) (Gt := Gt) (Gz := Gz) (q := q)
    (Ftt := timeDeriv (timeDeriv F) (y 0) (y 3)) (Ftz := spaceDeriv (timeDeriv F) (y 0) (y 3))
    (Fzz := spaceDeriv (spaceDeriv F) (y 0) (y 3)) (Gtt := timeDeriv (timeDeriv G) (y 0) (y 3))
    (Gtz := spaceDeriv (timeDeriv G) (y 0) (y 3))
    (Gzz := spaceDeriv (spaceDeriv G) (y 0) (y 3)) (Real.exp_ne_zero _))
  have hΓ : ∀ c d : Fin 4,
      matrixDeriv c (fun w => (potentialMetric a F G hF hG).christoffel w d) y
      = potChristoffelDeriv (![timeDeriv (timeDeriv F) (y 0) (y 3), 0, 0,
            spaceDeriv (timeDeriv F) (y 0) (y 3)] c)
          (![spaceDeriv (timeDeriv F) (y 0) (y 3), 0, 0,
            spaceDeriv (spaceDeriv F) (y 0) (y 3)] c)
          (![timeDeriv (timeDeriv G) (y 0) (y 3), 0, 0,
            spaceDeriv (timeDeriv G) (y 0) (y 3)] c)
          (![spaceDeriv (timeDeriv G) (y 0) (y 3), 0, 0,
            spaceDeriv (spaceDeriv G) (y 0) (y 3)] c)
          (![q⁻¹ * (spaceDeriv (timeDeriv F) (y 0) (y 3) - 2 * (Gt - Ft) * Fz), 0, 0,
            q⁻¹ * (spaceDeriv (spaceDeriv F) (y 0) (y 3) - 2 * (Gz - Fz) * Fz)] c)
          (![q * (timeDeriv (timeDeriv G) (y 0) (y 3) + 2 * (Gt - Ft) * Gt), 0, 0,
            q * (spaceDeriv (timeDeriv G) (y 0) (y 3) + 2 * (Gz - Fz) * Gt)] c) d := by
    intro c d
    have he : (fun w => (potentialMetric a F G hF hG).christoffel w d)
        =ᶠ[𝓝 y] fun w => potChristoffel (timeDeriv F (w 0) (w 3)) (spaceDeriv F (w 0) (w 3))
          (timeDeriv G (w 0) (w 3)) (spaceDeriv G (w 0) (w 3))
          (Real.exp (2 * G (w 0) (w 3) - 2 * F (w 0) (w 3))) d :=
      Filter.eventuallyEq_of_mem ((isOpen_conformalDomain a).mem_nhds hy) fun w hw =>
        christoffel_potentialMetric hw d
    rw [matrixDeriv_congr he]
    obtain ⟨⟨f0, ft, fz⟩, ⟨f1, ftt, ftz⟩, ⟨f2, fzt, fzz⟩⟩ :=
      planeFunction_derivatives (z := y 3) hF hy
    obtain ⟨⟨g0, gt, gz⟩, ⟨g1, gtt, gtz⟩, ⟨g2, gzt, gzz⟩⟩ :=
      planeFunction_derivatives (z := y 3) hG hy
    have pFt := partialDeriv_planeFunction (y := y) f1 ftt ftz c
    have pFz := partialDeriv_planeFunction (y := y) f2 fzt fzz c
    have pGt := partialDeriv_planeFunction (y := y) g1 gtt gtz c
    have pGz := partialDeriv_planeFunction (y := y) g2 gzt gzz c
    have pnGz : partialDeriv c (fun w : Fin 4 → ℝ => -spaceDeriv G (w 0) (w 3)) y
        = -![spaceDeriv (timeDeriv G) (y 0) (y 3), 0, 0,
            spaceDeriv (spaceDeriv G) (y 0) (y 3)] c := by
      rw [partialDeriv_neg, pGz]
    obtain ⟨pqG, pqF⟩ := partialDeriv_potential_products hF hG hy c
    ext i j
    rw [matrixDeriv_apply]
    fin_cases d <;> fin_cases i <;> fin_cases j <;>
      simp [potChristoffel, potChristoffelDeriv, partialDeriv_const, pFt, pFz, pGt, pGz, pnGz,
        pqG, pqF, q, Ft, Fz, Gt, Gz]
  ext b d
  rw [ChartMetric.ricci, Matrix.of_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ChartMetric.riemann, hΓ, hΓ, christoffel_potentialMetric hy, christoffel_potentialMetric hy]

/-- **The Einstein tensor of the metric with two potentials**, exactly. -/
theorem einstein_potentialMetric (hy : y ∈ conformalDomain a) :
    let Ft := timeDeriv F (y 0) (y 3)
    let Fz := spaceDeriv F (y 0) (y 3)
    let Gt := timeDeriv G (y 0) (y 3)
    let Gz := spaceDeriv G (y 0) (y 3)
    let q := Real.exp (2 * G (y 0) (y 3) - 2 * F (y 0) (y 3))
    let S := q * (-2 * timeDeriv (timeDeriv G) (y 0) (y 3) - 3 * Gt ^ 2 + 2 * Ft * Gt)
    let G00 := 3 * Gt ^ 2 - (2 * spaceDeriv (spaceDeriv G) (y 0) (y 3) + Gz ^ 2) / q
    let G03 := -2 * spaceDeriv (timeDeriv G) (y 0) (y 3) + 2 * Fz * Gt
    let G11 := S + spaceDeriv (spaceDeriv F) (y 0) (y 3) + spaceDeriv (spaceDeriv G) (y 0) (y 3)
      + Fz ^ 2
    let G33 := S + 2 * Fz * Gz + Gz ^ 2
    (potentialMetric a F G hF hG).einstein y
      = !![G00, 0, 0, G03;
          0, G11, 0, 0;
          0, 0, G11, 0;
          G03, 0, 0, G33] := by
  intro Ft Fz Gt Gz q S G00 G03 G11 G33
  have hg : (potentialMetric a F G hF hG).toFun y
      = Matrix.diagonal fun i => potentialDiagonal F G i y := rfl
  have hinv : (potentialMetric a F G hF hG).inverse y
      = Matrix.diagonal fun i => (potentialDiagonal F G i y)⁻¹ := ChartMetric.inverse_ofDiagonal hy
  have hq : q = Real.exp (2 * G (y 0) (y 3)) / Real.exp (2 * F (y 0) (y 3)) := Real.exp_sub _ _
  have h1 := Real.exp_ne_zero (2 * F (y 0) (y 3))
  have h2 := Real.exp_ne_zero (2 * G (y 0) (y 3))
  have hq0 : q ≠ 0 := Real.exp_ne_zero _
  have hR : (potentialMetric a F G hF hG).scalarCurvature y
      = (2 * G11 + G33) / Real.exp (2 * G (y 0) (y 3)) - G00 / Real.exp (2 * F (y 0) (y 3)) := by
    rw [ChartMetric.scalarCurvature, hinv, ricci_potentialMetric hy, Matrix.trace,
      Fin.sum_univ_four]
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one,
      Matrix.empty_val', potentialDiagonal, Fin.reduceEq, ↓reduceIte, one_mul, neg_one_mul,
      G00, G11, G33, S, Ft, Fz, Gt, Gz]
    generalize hq' : q = r at hq hq0 ⊢
    change Real.exp (2 * G (y 0) (y 3) - 2 * F (y 0) (y 3)) = r at hq'
    simp only [hq']
    rw [hq]
    field_simp
    ring
  rw [ChartMetric.einstein, hR, ricci_potentialMetric hy, hg]
  have e : Real.exp (2 * G (y 0) (y 3) - 2 * F (y 0) (y 3)) = q := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [potentialDiagonal, e, G00, G03, G11, G33, S, Ft, Fz, Gt, Gz] <;>
    rw [hq] <;> field_simp <;> ring

end PhysicsMath.Relativity.Cosmology
