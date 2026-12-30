module

public import PhysicsMath.Relativity.Cosmology.Perturbations.PotentialMetric

/-!
# A universe with a potential, to first order

The metric `g_ε = a(η)² diag(e^(2εΦ), -e^(-2εΨ), -e^(-2εΨ), -e^(-2εΨ))` of the longitudinal
gauge, with smooth potentials `Φ(η, z)` and `Ψ(η, z)`. To first order in `ε` it is
`a² diag(1 + 2εΦ, -(1 - 2εΨ), …)`. Its Einstein tensor at `ε = 0` and the derivative in `ε` there
follow from the exact one of `PotentialMetric.lean`. With `ℋ = a'/a`:

- `G = diag(3ℋ², -(2ℋ' + ℋ²), -(2ℋ' + ℋ²), -(2ℋ' + ℋ²))` at `ε = 0`
- `δG_00 = 2 ∂²Ψ - 6 ℋ Ψ̇`
- `δG_03 = 2 ∂_z (Ψ̇ + ℋ Φ)`
- `δG_33 = 2 (Φ + Ψ) (2ℋ' + ℋ²) + 2 Ψ̈ + 4 ℋ Ψ̇ + 2 ℋ Φ̇`
- `δG_11 = δG_22 = δG_33 + ∂²(Φ - Ψ)`

## Inputs
The form of the metric (the longitudinal gauge). Pure geometry. The values at `ε = 0` and the
derivative in `ε` are exact; that the derivative describes a small perturbation is the
approximation of linear perturbation theory.

## Main definitions
- `perturbedMetric a Φ Ψ ε`

## Main results
- `einstein_perturbedMetric_zero`
- `hasDerivAt_einstein_perturbedMetric`

## Not covered
Other gauges and the transformations between them, vector perturbations.

## References
- J. M. Bardeen, *Gauge-invariant cosmological perturbations*, Phys. Rev. D 22, 1882 (1980)
- V. F. Mukhanov, H. A. Feldman, R. H. Brandenberger, *Theory of cosmological perturbations*,
  Phys. Rep. 215, 203 (1992)
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter Set PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.Cosmology

variable (a : ScaleFactor) (Φ Ψ : ℝ → ℝ → ℝ)

/-- `log a(η) + ε Φ(η, z)`, the exponent of the metric. -/
noncomputable def logPerturbation (ε η z : ℝ) : ℝ := Real.log (a.toFun η) + ε * Φ η z

variable {a Φ Ψ}

theorem contDiffOn_logPerturbation
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Φ p.1 p.2) (a.times ×ˢ univ)) (ε : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => logPerturbation a Φ ε p.1 p.2) (a.times ×ˢ univ) :=
  ((a.smooth.log fun _ hs => a.ne_zero hs).comp
    (contDiffOn_fst (s := a.times ×ˢ (univ : Set ℝ))) fun _ hp => hp.1).add
    (contDiffOn_const.mul hΦ)

/-- The metric `a² diag(e^(2εΦ), -e^(-2εΨ), -e^(-2εΨ), -e^(-2εΨ))`. -/
noncomputable def perturbedMetric
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Φ p.1 p.2) (a.times ×ˢ univ))
    (hΨ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Ψ p.1 p.2) (a.times ×ˢ univ)) (ε : ℝ) :
    ChartMetric 4 :=
  potentialMetric a (logPerturbation a Φ ε) (logPerturbation a Ψ (-ε))
    (contDiffOn_logPerturbation hΦ ε) (contDiffOn_logPerturbation hΨ (-ε))

variable {hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Φ p.1 p.2) (a.times ×ˢ univ)}
  {hΨ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Ψ p.1 p.2) (a.times ×ˢ univ)} {y : Fin 4 → ℝ}

theorem perturbedMetric_toFun (hy : y ∈ conformalDomain a) (ε : ℝ) :
    (perturbedMetric hΦ hΨ ε).toFun y = Matrix.diagonal fun i =>
      if i = 0 then a.toFun (y 0) ^ 2 * Real.exp (2 * (ε * Φ (y 0) (y 3)))
      else -(a.toFun (y 0) ^ 2 * Real.exp (-(2 * (ε * Ψ (y 0) (y 3))))) := by
  have hlog : Real.exp (2 * Real.log (a.toFun (y 0))) = a.toFun (y 0) ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log (a.pos _ hy), sq]
  change Matrix.diagonal (fun i => potentialDiagonal _ _ i y) = _
  congr 1
  funext i
  unfold potentialDiagonal logPerturbation
  split
  · rw [one_mul, mul_add, Real.exp_add, hlog]
  · rw [neg_one_mul, mul_add, Real.exp_add, hlog, neg_mul, mul_neg]

/-- The derivatives of `log a + ε Φ`. -/
private theorem derivs_logPerturbation
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Φ p.1 p.2) (a.times ×ˢ univ)) (ε : ℝ) {η z : ℝ}
    (hη : η ∈ a.times) :
    timeDeriv (logPerturbation a Φ ε) η z = hubbleRate a η + ε * timeDeriv Φ η z ∧
    spaceDeriv (logPerturbation a Φ ε) η z = ε * spaceDeriv Φ η z ∧
    timeDeriv (timeDeriv (logPerturbation a Φ ε)) η z
      = deriv (hubbleRate a) η + ε * timeDeriv (timeDeriv Φ) η z ∧
    spaceDeriv (timeDeriv (logPerturbation a Φ ε)) η z = ε * spaceDeriv (timeDeriv Φ) η z ∧
    spaceDeriv (spaceDeriv (logPerturbation a Φ ε)) η z
      = ε * spaceDeriv (spaceDeriv Φ) η z := by
  have ht : ∀ s ∈ a.times, ∀ t,
      timeDeriv (logPerturbation a Φ ε) s t = hubbleRate a s + ε * timeDeriv Φ s t := by
    intro s hs t
    obtain ⟨⟨-, h, -⟩, -, -⟩ := planeFunction_derivatives (z := t) hΦ hs
    exact (((a.hasDerivAt hs).log (a.ne_zero hs)).add (h.const_mul ε)).deriv
  have hz : ∀ s ∈ a.times, ∀ t,
      spaceDeriv (logPerturbation a Φ ε) s t = ε * spaceDeriv Φ s t := by
    intro s hs t
    obtain ⟨⟨-, -, h⟩, -, -⟩ := planeFunction_derivatives (z := t) hΦ hs
    exact ((h.const_mul ε).const_add _).deriv
  obtain ⟨-, ⟨-, htt, htz⟩, ⟨-, -, hzz⟩⟩ := planeFunction_derivatives (z := z) hΦ hη
  refine ⟨ht η hη z, hz η hη z, ?_, ?_, ?_⟩
  · have e : (fun s => timeDeriv (logPerturbation a Φ ε) s z)
        =ᶠ[𝓝 η] fun s => hubbleRate a s + ε * timeDeriv Φ s z :=
      Filter.eventuallyEq_of_mem (a.isOpen_times.mem_nhds hη) fun s hs => ht s hs z
    exact e.deriv_eq.trans
      ((hasDerivAt_hubbleRate a hη).differentiableAt.hasDerivAt.add (htt.const_mul ε)).deriv
  · have e : (fun t => timeDeriv (logPerturbation a Φ ε) η t)
        = fun t => hubbleRate a η + ε * timeDeriv Φ η t := funext fun t => ht η hη t
    exact (congrArg (fun f => deriv f z) e).trans ((htz.const_mul ε).const_add _).deriv
  · have e : (fun t => spaceDeriv (logPerturbation a Φ ε) η t)
        = fun t => ε * spaceDeriv Φ η t := funext fun t => hz η hη t
    exact (congrArg (fun f => deriv f z) e).trans (hzz.const_mul ε).deriv

/-- The Einstein tensor of `perturbedMetric`, exactly, for every `ε`. -/
private theorem einstein_perturbedMetric (hy : y ∈ conformalDomain a) (ε : ℝ) :
    let H := hubbleRate a (y 0)
    let H' := deriv (hubbleRate a) (y 0)
    let Pt := timeDeriv Φ (y 0) (y 3)
    let Pz := spaceDeriv Φ (y 0) (y 3)
    let Pzz := spaceDeriv (spaceDeriv Φ) (y 0) (y 3)
    let St := timeDeriv Ψ (y 0) (y 3)
    let Sz := spaceDeriv Ψ (y 0) (y 3)
    let Stt := timeDeriv (timeDeriv Ψ) (y 0) (y 3)
    let Stz := spaceDeriv (timeDeriv Ψ) (y 0) (y 3)
    let Szz := spaceDeriv (spaceDeriv Ψ) (y 0) (y 3)
    let q := Real.exp (-(2 * (ε * (Φ (y 0) (y 3) + Ψ (y 0) (y 3)))))
    let q' := Real.exp (2 * (ε * (Φ (y 0) (y 3) + Ψ (y 0) (y 3))))
    let S := q * (-2 * (H' - ε * Stt) - 3 * (H - ε * St) ^ 2
      + 2 * (H + ε * Pt) * (H - ε * St))
    let G00 := 3 * (H - ε * St) ^ 2 - (-(2 * ε * Szz) + (ε * Sz) ^ 2) * q'
    let G03 := 2 * ε * Stz + 2 * (ε * Pz) * (H - ε * St)
    let G11 := S + ε * Pzz - ε * Szz + (ε * Pz) ^ 2
    let G33 := S - 2 * (ε * Pz) * (ε * Sz) + (ε * Sz) ^ 2
    (perturbedMetric hΦ hΨ ε).einstein y
      = !![G00, 0, 0, G03;
          0, G11, 0, 0;
          0, 0, G11, 0;
          G03, 0, 0, G33] := by
  intro H H' Pt Pz Pzz St Sz Stt Stz Szz q q' S G00 G03 G11 G33
  obtain ⟨p1, p2, -, -, p5⟩ := derivs_logPerturbation (z := y 3) hΦ ε hy
  obtain ⟨s1, s2, s3, s4, s5⟩ := derivs_logPerturbation (z := y 3) hΨ (-ε) hy
  have hq : Real.exp (2 * logPerturbation a Ψ (-ε) (y 0) (y 3)
      - 2 * logPerturbation a Φ ε (y 0) (y 3)) = q := by
    refine congrArg Real.exp ?_
    unfold logPerturbation
    ring
  have hq' : q' = q⁻¹ := by rw [← Real.exp_neg, neg_neg]
  refine (einstein_potentialMetric (hF := contDiffOn_logPerturbation hΦ ε)
    (hG := contDiffOn_logPerturbation hΨ (-ε)) hy).trans ?_
  have e00 : 3 * timeDeriv (logPerturbation a Ψ (-ε)) (y 0) (y 3) ^ 2
      - (2 * spaceDeriv (spaceDeriv (logPerturbation a Ψ (-ε))) (y 0) (y 3)
        + spaceDeriv (logPerturbation a Ψ (-ε)) (y 0) (y 3) ^ 2)
        / Real.exp (2 * logPerturbation a Ψ (-ε) (y 0) (y 3)
          - 2 * logPerturbation a Φ ε (y 0) (y 3)) = G00 := by
    rw [hq, s1, s2, s5, div_eq_mul_inv, ← hq']
    simp only [G00, H, St, Sz, Szz]
    ring
  have e03 : -2 * spaceDeriv (timeDeriv (logPerturbation a Ψ (-ε))) (y 0) (y 3)
      + 2 * spaceDeriv (logPerturbation a Φ ε) (y 0) (y 3)
        * timeDeriv (logPerturbation a Ψ (-ε)) (y 0) (y 3) = G03 := by
    rw [s4, p2, s1]
    simp only [G03, H, St, Stz, Pz]
    ring
  have eS : Real.exp (2 * logPerturbation a Ψ (-ε) (y 0) (y 3)
        - 2 * logPerturbation a Φ ε (y 0) (y 3))
      * (-2 * timeDeriv (timeDeriv (logPerturbation a Ψ (-ε))) (y 0) (y 3)
        - 3 * timeDeriv (logPerturbation a Ψ (-ε)) (y 0) (y 3) ^ 2
        + 2 * timeDeriv (logPerturbation a Φ ε) (y 0) (y 3)
          * timeDeriv (logPerturbation a Ψ (-ε)) (y 0) (y 3)) = S := by
    rw [hq, s1, s3, p1]
    simp only [S, H, H', St, Stt, Pt]
    ring
  have e11 : S + spaceDeriv (spaceDeriv (logPerturbation a Φ ε)) (y 0) (y 3)
      + spaceDeriv (spaceDeriv (logPerturbation a Ψ (-ε))) (y 0) (y 3)
      + spaceDeriv (logPerturbation a Φ ε) (y 0) (y 3) ^ 2 = G11 := by
    rw [p5, s5, p2]
    simp only [G11, Pzz, Szz, Pz]
    ring
  have e33 : S + 2 * spaceDeriv (logPerturbation a Φ ε) (y 0) (y 3)
        * spaceDeriv (logPerturbation a Ψ (-ε)) (y 0) (y 3)
      + spaceDeriv (logPerturbation a Ψ (-ε)) (y 0) (y 3) ^ 2 = G33 := by
    rw [p2, s2]
    simp only [G33, Pz, Sz]
    ring
  rw [eS, e00, e03, e11, e33]

/-- **The Einstein tensor of the universe without the potentials**. -/
theorem einstein_perturbedMetric_zero (hy : y ∈ conformalDomain a) :
    (perturbedMetric hΦ hΨ 0).einstein y = Matrix.diagonal fun i =>
      if i = 0 then 3 * hubbleRate a (y 0) ^ 2
      else -(2 * deriv (hubbleRate a) (y 0) + hubbleRate a (y 0) ^ 2) := by
  rw [einstein_perturbedMetric hy]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **The first order of the Einstein tensor** of the universe with two potentials. -/
theorem hasDerivAt_einstein_perturbedMetric (hy : y ∈ conformalDomain a) (b d : Fin 4) :
    let H := hubbleRate a (y 0)
    let H' := deriv (hubbleRate a) (y 0)
    let G00 := 2 * spaceDeriv (spaceDeriv Ψ) (y 0) (y 3) - 6 * H * timeDeriv Ψ (y 0) (y 3)
    let G03 := 2 * (spaceDeriv (timeDeriv Ψ) (y 0) (y 3) + H * spaceDeriv Φ (y 0) (y 3))
    let G33 := 2 * (Φ (y 0) (y 3) + Ψ (y 0) (y 3)) * (2 * H' + H ^ 2)
      + 2 * timeDeriv (timeDeriv Ψ) (y 0) (y 3) + 4 * H * timeDeriv Ψ (y 0) (y 3)
      + 2 * H * timeDeriv Φ (y 0) (y 3)
    let G11 := G33 + spaceDeriv (spaceDeriv Φ) (y 0) (y 3)
      - spaceDeriv (spaceDeriv Ψ) (y 0) (y 3)
    HasDerivAt (fun ε => (perturbedMetric hΦ hΨ ε).einstein y b d)
      (!![G00, 0, 0, G03;
          0, G11, 0, 0;
          0, 0, G11, 0;
          G03, 0, 0, G33] b d) 0 := by
  intro H H' G00 G03 G33 G11
  set Pt := timeDeriv Φ (y 0) (y 3)
  set Pz := spaceDeriv Φ (y 0) (y 3)
  set Pzz := spaceDeriv (spaceDeriv Φ) (y 0) (y 3)
  set St := timeDeriv Ψ (y 0) (y 3)
  set Sz := spaceDeriv Ψ (y 0) (y 3)
  set Stt := timeDeriv (timeDeriv Ψ) (y 0) (y 3)
  set Stz := spaceDeriv (timeDeriv Ψ) (y 0) (y 3)
  set Szz := spaceDeriv (spaceDeriv Ψ) (y 0) (y 3)
  set s := Φ (y 0) (y 3) + Ψ (y 0) (y 3)
  have hid := hasDerivAt_id (0 : ℝ)
  have hl : ∀ c : ℝ, HasDerivAt (fun ε : ℝ => ε * c) c 0 := fun c => by
    simpa using hid.mul_const c
  have dq : HasDerivAt (fun ε : ℝ => Real.exp (-(2 * (ε * s)))) (-(2 * s)) 0 := by
    simpa using (((hl s).const_mul 2).fun_neg).exp
  have dq' : HasDerivAt (fun ε : ℝ => Real.exp (2 * (ε * s))) (2 * s) 0 := by
    simpa using ((hl s).const_mul 2).exp
  have dHS : HasDerivAt (fun ε : ℝ => H - ε * St) (-St) 0 := (hl St).const_sub H
  have dHP : HasDerivAt (fun ε : ℝ => H + ε * Pt) Pt 0 := (hl Pt).const_add H
  have dH' : HasDerivAt (fun ε : ℝ => H' - ε * Stt) (-Stt) 0 := (hl Stt).const_sub H'
  have dS : HasDerivAt (fun ε : ℝ => Real.exp (-(2 * (ε * s)))
        * (-2 * (H' - ε * Stt) - 3 * (H - ε * St) ^ 2 + 2 * (H + ε * Pt) * (H - ε * St)))
      (2 * s * (2 * H' + H ^ 2) + 2 * Stt + 4 * H * St + 2 * H * Pt) 0 := by
    refine (dq.mul (((dH'.const_mul (-2)).sub ((dHS.pow 2).const_mul 3)).add
      ((dHP.const_mul 2).mul dHS))).congr_deriv ?_
    simp
    ring
  have d00 : HasDerivAt (fun ε : ℝ => 3 * (H - ε * St) ^ 2
      - (-(2 * ε * Szz) + (ε * Sz) ^ 2) * Real.exp (2 * (ε * s))) G00 0 := by
    have dm : HasDerivAt (fun ε : ℝ => -(2 * ε * Szz) + (ε * Sz) ^ 2) (-(2 * Szz)) 0 := by
      refine (((hid.const_mul 2).mul_const Szz).fun_neg.add ((hl Sz).pow 2)).congr_deriv ?_
      simp
    refine (((dHS.pow 2).const_mul 3).sub (dm.mul dq')).congr_deriv ?_
    simp [G00]
    ring
  have d03 : HasDerivAt (fun ε : ℝ => 2 * ε * Stz + 2 * (ε * Pz) * (H - ε * St)) G03 0 := by
    refine (((hid.const_mul 2).mul_const Stz).add (((hl Pz).const_mul 2).mul dHS)).congr_deriv ?_
    simp [G03]
    ring
  have d11 : HasDerivAt (fun ε : ℝ => Real.exp (-(2 * (ε * s)))
        * (-2 * (H' - ε * Stt) - 3 * (H - ε * St) ^ 2 + 2 * (H + ε * Pt) * (H - ε * St))
        + ε * Pzz - ε * Szz + (ε * Pz) ^ 2) G11 0 := by
    refine (((dS.add (hl Pzz)).sub (hl Szz)).add ((hl Pz).pow 2)).congr_deriv ?_
    simp [G11, G33, s, Pt, St, Stt, Pzz, Szz]
  have d33 : HasDerivAt (fun ε : ℝ => Real.exp (-(2 * (ε * s)))
        * (-2 * (H' - ε * Stt) - 3 * (H - ε * St) ^ 2 + 2 * (H + ε * Pt) * (H - ε * St))
        - 2 * (ε * Pz) * (ε * Sz) + (ε * Sz) ^ 2) G33 0 := by
    refine ((dS.sub (((hl Pz).const_mul 2).mul (hl Sz))).add ((hl Sz).pow 2)).congr_deriv ?_
    simp [G33, s, Pt, St, Stt]
  have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
  simp only [einstein_perturbedMetric (hΦ := hΦ) (hΨ := hΨ) hy]
  fin_cases b <;> fin_cases d
  exacts [d00, h0, h0, d03, h0, d11, h0, h0, h0, h0, d11, h0, d03, h0, h0, d33]

/-! ### Plane waves -/

/-- The wave `A(η) cos (k z)`. -/
noncomputable def cosWave (k : ℝ) (A : ℝ → ℝ) (η z : ℝ) : ℝ := A η * Real.cos (k * z)

/-- The wave `A(η) sin (k z)`. -/
noncomputable def sinWave (k : ℝ) (A : ℝ → ℝ) (η z : ℝ) : ℝ := A η * Real.sin (k * z)

/-- **The first order of `G - κ T`** over a background with `3ℋ² = κ ρ̄` and
`ℋ² - ℋ' = ½ κ (ρ̄ + p̄)`, where `ρ̄` and `p̄` are the density and pressure times `a²`, for a matter
tensor whose derivative has the density, pressure and momentum `dρ`, `dp`, `q`. -/
theorem hasDerivAt_einstein_sub_perturbed (hy : y ∈ conformalDomain a) {κ ρ p dρ dp q : ℝ}
    {T : ℝ → Matrix (Fin 4) (Fin 4) ℝ} (b d : Fin 4)
    (hT : HasDerivAt (fun ε => T ε b d)
      (!![dρ + 2 * Φ (y 0) (y 3) * ρ, 0, 0, -q;
          0, dp - 2 * Ψ (y 0) (y 3) * p, 0, 0;
          0, 0, dp - 2 * Ψ (y 0) (y 3) * p, 0;
          -q, 0, 0, dp - 2 * Ψ (y 0) (y 3) * p] b d) 0)
    (h1 : 3 * hubbleRate a (y 0) ^ 2 = κ * ρ)
    (h2 : hubbleRate a (y 0) ^ 2 - deriv (hubbleRate a) (y 0) = κ / 2 * (ρ + p)) :
    let H := hubbleRate a (y 0)
    let H' := deriv (hubbleRate a) (y 0)
    let E00 := spaceDeriv (spaceDeriv Ψ) (y 0) (y 3)
      - 3 * H * (timeDeriv Ψ (y 0) (y 3) + H * Φ (y 0) (y 3)) - κ / 2 * dρ
    let E03 := spaceDeriv (timeDeriv Ψ) (y 0) (y 3) + H * spaceDeriv Φ (y 0) (y 3) + κ / 2 * q
    let E33 := timeDeriv (timeDeriv Ψ) (y 0) (y 3)
      + H * (2 * timeDeriv Ψ (y 0) (y 3) + timeDeriv Φ (y 0) (y 3))
      + (2 * H' + H ^ 2) * Φ (y 0) (y 3) - κ / 2 * dp
    let E11 := E33
      + (spaceDeriv (spaceDeriv Φ) (y 0) (y 3) - spaceDeriv (spaceDeriv Ψ) (y 0) (y 3)) / 2
    HasDerivAt (fun ε => (perturbedMetric hΦ hΨ ε).einstein y b d - κ * T ε b d)
      (!![2 * E00, 0, 0, 2 * E03;
          0, 2 * E11, 0, 0;
          0, 0, 2 * E11, 0;
          2 * E03, 0, 0, 2 * E33] b d) 0 := by
  intro H H' E00 E03 E33 E11
  have dG := hasDerivAt_einstein_perturbedMetric (hΦ := hΦ) (hΨ := hΨ) hy b d
  refine (dG.sub (hT.const_mul κ)).congr_deriv ?_
  fin_cases b <;> fin_cases d <;> simp [E00, E03, E11, E33]
  · linear_combination (2 * Φ (y 0) (y 3)) * h1
  · ring
  · linear_combination (2 * Ψ (y 0) (y 3)) * h1 - (4 * Ψ (y 0) (y 3)) * h2
  · linear_combination (2 * Ψ (y 0) (y 3)) * h1 - (4 * Ψ (y 0) (y 3)) * h2
  · ring
  · linear_combination (2 * Ψ (y 0) (y 3)) * h1 - (4 * Ψ (y 0) (y 3)) * h2

variable {k : ℝ} {A : ℝ → ℝ}

theorem contDiffOn_cosWave (k : ℝ) (hA : ContDiffOn ℝ ∞ A a.times) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => cosWave k A p.1 p.2) (a.times ×ˢ univ) :=
  (hA.comp (contDiffOn_fst (s := a.times ×ˢ (univ : Set ℝ))) fun _ hp => hp.1).mul
    (contDiff_const.mul contDiff_snd).cos.contDiffOn

theorem contDiffOn_sinWave (k : ℝ) (hA : ContDiffOn ℝ ∞ A a.times) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => sinWave k A p.1 p.2) (a.times ×ˢ univ) :=
  (hA.comp (contDiffOn_fst (s := a.times ×ˢ (univ : Set ℝ))) fun _ hp => hp.1).mul
    (contDiff_const.mul contDiff_snd).sin.contDiffOn

theorem timeDeriv_cosWave (k : ℝ) (A : ℝ → ℝ) :
    timeDeriv (cosWave k A) = cosWave k (deriv A) := by
  funext η z
  exact deriv_mul_const_field _

theorem spaceDeriv_cosWave (k : ℝ) (A : ℝ → ℝ) :
    spaceDeriv (cosWave k A) = sinWave k fun η => -k * A η := by
  funext η z
  have h : HasDerivAt (fun t => A η * Real.cos (k * t))
      (A η * (-Real.sin (k * z) * (k * 1))) z :=
    (((hasDerivAt_id z).const_mul k).cos).const_mul (A η)
  refine h.deriv.trans ?_
  unfold sinWave
  ring

theorem spaceDeriv_sinWave (k : ℝ) (A : ℝ → ℝ) :
    spaceDeriv (sinWave k A) = cosWave k fun η => k * A η := by
  funext η z
  have h : HasDerivAt (fun t => A η * Real.sin (k * t))
      (A η * (Real.cos (k * z) * (k * 1))) z :=
    (((hasDerivAt_id z).const_mul k).sin).const_mul (A η)
  refine h.deriv.trans ?_
  unfold cosWave
  ring

end PhysicsMath.Relativity.Cosmology
