module

public import PhysicsMath.Mathematics.Antiderivative
public import PhysicsMath.Mathematics.PseudoRiemannian.CoordinateChange
public import PhysicsMath.Relativity.BlackHoles.Charged.ReissnerNordstrom
public import PhysicsMath.Relativity.BlackHoles.Horizons.EddingtonFinkelstein

/-!
# The charged black hole through its horizons

With `f = 1 - r_s/r + r_q²/r² - Λ r²/3` and `r_q² = κ Q²/(32 π²)`, the Eddington–Finkelstein metric
and the field `F_vr = Q/(4π r²)` solve the Einstein–Maxwell equations on all of `r > 0`: also at the
horizons, where `f = 0`, and inside. Where `f > 0` it is the Reissner–Nordström solution in other
coordinates, `v = x⁰ + r_*(r)` with `r_*' = 1/f`. The case `Q = 0`, `Λ = 0` is the Schwarzschild
black hole.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`), and Maxwell's equations without charges,
  `SolvesVacuumMaxwell`, which for a field with a potential follow from stationary action
  (`General/Electromagnetism/StationaryAction.lean`).

## Main results
- `solvesVacuumMaxwell_eddington`
- `satisfiesEinsteinEquation_eddington_reissnerNordstrom`
- `exists_coordChange_eddington`: outside, the metric and the field are those of
  `ReissnerNordstrom.lean`

## Not covered
The outgoing coordinates, the maximal extension and the singularity at `r = 0`.

## References
- D. Finkelstein, *Past-Future Asymmetry of the Gravitational Field of a Point Particle*,
  Phys. Rev. 110, 965 (1958)
- H. Reissner, *Über die Eigengravitation des elektrischen Feldes nach der Einsteinschen
  Theorie*, Ann. Phys. 355, 106 (1916)
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.BlackHoles

variable {f : ℝ → ℝ} {y : Fin 4 → ℝ}

/-- The Coulomb field in components. -/
private theorem coulombField_apply (Q : ℝ) (y : Fin 4 → ℝ) (a b : Fin 4) :
    coulombField Q y a b
      = (!![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) a b
        * (Q / (4 * Real.pi * (y 1) ^ 2)) := by
  fin_cases a <;> fin_cases b <;> simp [coulombField, radialField]

private theorem sin_nonneg_of_mem (hy : y ∈ eddingtonDomain) : 0 ≤ Real.sin (y 2) :=
  (Real.sin_pos_of_pos_of_lt_pi hy.2.1 hy.2.2).le

private theorem volumeDensity_eddington (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (hy : y ∈ eddingtonDomain) :
    (eddingtonMetric f hf).volumeDensity y = (y 1) ^ 2 * Real.sin (y 2) := by
  have h : ((eddingtonMetric f hf).toFun y).det = -((y 1) ^ 2 * Real.sin (y 2)) ^ 2 := by
    change (eddingtonMatrix f y).det = _
    rw [eddingtonMatrix]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [ChartMetric.volumeDensity, h, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq]
  exact mul_nonneg (sq_nonneg _) (sin_nonneg_of_mem hy)

/-- **The Coulomb field solves Maxwell's equations** in Eddington–Finkelstein coordinates, for any
metric function `f`. -/
theorem solvesVacuumMaxwell_eddington (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) (Q : ℝ) :
    SolvesVacuumMaxwell (eddingtonMetric f hf) (coulombField Q) := by
  set C : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] with hC
  set E : ℝ → ℝ := fun r => Q / (4 * Real.pi * r ^ 2) with hE
  have happ : ∀ a b : Fin 4, (fun z => coulombField Q z a b) = fun z => C a b * E (z 1) :=
    fun a b => funext fun z => coulombField_apply Q z a b
  have hden : ∀ r : ℝ, 0 < r → 4 * Real.pi * r ^ 2 ≠ 0 := fun r hr =>
    mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) (pow_ne_zero 2 hr.ne')
  have hEs : ∀ y ∈ eddingtonDomain, ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => E (z 1)) y :=
    fun y hy => contDiffAt_const.div
      (contDiffAt_const.mul (((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).contDiffAt).pow 2))
      (hden _ hy.1)
  refine ⟨fun y _ => radialField_transpose _ y, fun a b y hy => ?_,
    fun y hy a b c => ?_, fun y hy b => ?_⟩
  · rw [happ]
    exact (contDiffAt_const.mul (hEs y hy)).contDiffWithinAt
  · have hEd : HasDerivAt E (deriv E (y 1)) (y 1) :=
      (DifferentiableAt.div (by fun_prop) (by fun_prop) (hden _ hy.1) :
        DifferentiableAt ℝ (fun r => Q / (4 * Real.pi * r ^ 2)) (y 1)).hasDerivAt
    have hd : ∀ i j k : Fin 4, partialDeriv i (fun z => coulombField Q z j k) y
        = C j k * (if i = 1 then deriv E (y 1) else 0) := fun i j k => by
      rw [happ, partialDeriv_const_mul _ (differentiableAt_of_smooth (hEs y hy)),
        partialDeriv_coord hEd]
    rw [hd, hd, hd]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [hC]
  · have h : ∀ a, (fun z => (eddingtonMetric f hf).volumeDensity z
          * ((eddingtonMetric f hf).inverse z * coulombField Q z
            * (eddingtonMetric f hf).inverse z) a b)
        =ᶠ[𝓝 y] fun z => -C a b * (Q / (4 * Real.pi)) * Real.sin (z 2) := fun a => by
      filter_upwards [isOpen_eddingtonDomain.mem_nhds hy] with z hz
      have hr : z 1 ≠ 0 := hz.1.ne'
      have hF : eddingtonInverse f z * coulombField Q z * eddingtonInverse f z
          = -(coulombField Q z) := by
        ext i j
        rw [Matrix.neg_apply, Matrix.mul_apply]
        simp only [Matrix.mul_apply, Fin.sum_univ_four]
        fin_cases i <;> fin_cases j <;> simp [eddingtonInverse, coulombField, radialField]; ring
      rw [volumeDensity_eddington hf hz, eddingtonMetric_inverse hf hz, hF, Matrix.neg_apply,
        coulombField_apply, ← hC]
      field_simp
    have hs : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => Real.sin (z 2)) y := by fun_prop
    simp only [fun a => partialDeriv_congr (i := a) (h a), partialDeriv_const_mul _ hs,
      partialDeriv_coord (F := Real.sin) (Real.hasDerivAt_sin (y 2)), Fin.sum_univ_four]
    fin_cases b <;> simp [hC]

/-- **The charged black hole with a regular horizon**: on all of `r > 0` the Eddington–Finkelstein
metric with `f = 1 - r_s/r + r_q²/r² - Λ r²/3` solves Einstein's equation with the stress-energy
tensor of the Coulomb field, if `r_q² = κ Q²/(32 π²)`. -/
theorem satisfiesEinsteinEquation_eddington_reissnerNordstrom {rs rq Λ κ Q : ℝ}
    (h : rq ^ 2 = κ * Q ^ 2 / (32 * Real.pi ^ 2)) :
    SatisfiesEinsteinEquation
      (eddingtonMetric _ (contDiffOn_reissnerNordstromFunction rs rq Λ)) Λ κ
      (electromagneticStressEnergy
        (eddingtonMetric _ (contDiffOn_reissnerNordstromFunction rs rq Λ)) (coulombField Q)) := by
  intro y hy
  have hf := contDiffOn_reissnerNordstromFunction rs rq Λ
  have h1 : y 1 ≠ 0 := hy.1.ne'
  have h2 : Real.sin (y 2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hy.2.1 hy.2.2).ne'
  have hd : ∀ r : ℝ, 0 < r → HasDerivAt (reissnerNordstromFunction rs rq Λ)
      (rs / r ^ 2 - 2 * rq ^ 2 / r ^ 3 - 2 * Λ * r / 3) r := fun r hr => by
    have h0 : r ≠ 0 := hr.ne'
    refine (((((hasDerivAt_const r rs).fun_div (hasDerivAt_id r) h0).const_sub 1).fun_add
      ((hasDerivAt_const r (rq ^ 2)).fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 h0))).fun_sub
      (((hasDerivAt_pow 2 r).const_mul Λ).div_const 3)).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have hd' : HasDerivAt (fun r => rs / r ^ 2 - 2 * rq ^ 2 / r ^ 3 - 2 * Λ * r / 3)
      (-2 * rs / y 1 ^ 3 + 6 * rq ^ 2 / y 1 ^ 4 - 2 * Λ / 3) (y 1) := by
    refine ((((hasDerivAt_const (y 1) rs).fun_div (hasDerivAt_pow 2 (y 1))
      (pow_ne_zero 2 h1)).fun_sub ((hasDerivAt_const (y 1) (2 * rq ^ 2)).fun_div
      (hasDerivAt_pow 3 (y 1)) (pow_ne_zero 3 h1))).fun_sub
      (((hasDerivAt_id (y 1)).const_mul (2 * Λ)).div_const 3)).congr_deriv ?_
    push_cast
    field_simp
    ring
  have h' : deriv (reissnerNordstromFunction rs rq Λ)
      =ᶠ[𝓝 (y 1)] fun r => rs / r ^ 2 - 2 * rq ^ 2 / r ^ 3 - 2 * Λ * r / 3 :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hy.1) fun r hr => (hd r hr).deriv
  have hfr : reissnerNordstromFunction rs rq Λ (y 1)
      = 1 - rs / y 1 + rq ^ 2 / y 1 ^ 2 - Λ * y 1 ^ 2 / 3 := rfl
  have hT : electromagneticStressEnergy (eddingtonMetric _ hf) (coulombField Q) y
      = ((Q / (4 * Real.pi * y 1 ^ 2)) ^ 2 / 2)
        • !![reissnerNordstromFunction rs rq Λ (y 1), -1, 0, 0; -1, 0, 0, 0;
          0, 0, (y 1) ^ 2, 0; 0, 0, 0, (y 1) ^ 2 * Real.sin (y 2) ^ 2] := by
    set F := reissnerNordstromFunction rs rq Λ (y 1) with hF
    set E := Q / (4 * Real.pi * y 1 ^ 2) with hE
    have hmid : coulombField Q y * eddingtonInverse (reissnerNordstromFunction rs rq Λ) y
        * coulombField Q y = E ^ 2 • !![F, -1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;>
        simp [eddingtonInverse, coulombField, radialField, ← hE, ← hF] <;> ring
    have htr : (eddingtonInverse (reissnerNordstromFunction rs rq Λ) y * coulombField Q y
        * eddingtonInverse (reissnerNordstromFunction rs rq Λ) y * coulombField Q y).trace
        = 2 * E ^ 2 := by
      have e : eddingtonInverse (reissnerNordstromFunction rs rq Λ) y * coulombField Q y
          * eddingtonInverse (reissnerNordstromFunction rs rq Λ) y * coulombField Q y
          = eddingtonInverse (reissnerNordstromFunction rs rq Λ) y * (coulombField Q y
            * eddingtonInverse (reissnerNordstromFunction rs rq Λ) y * coulombField Q y) := by
        simp only [Matrix.mul_assoc]
      rw [e, hmid]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
      simp [eddingtonInverse]
      ring
    rw [electromagneticStressEnergy, electromagneticLagrangian, eddingtonMetric_inverse hf hy,
      hmid, htr]
    change _ - _ • eddingtonMatrix _ y = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eddingtonMatrix, ← hF] <;> ring_nf
    all_goals simp
  have hg : (eddingtonMetric _ hf).toFun y
      = eddingtonMatrix (reissnerNordstromFunction rs rq Λ) y := rfl
  have hQ : κ * Q ^ 2 = 32 * Real.pi ^ 2 * rq ^ 2 := by
    rw [h]
    field_simp
  have hsm : ∀ a : ℝ, κ * ((Q / (4 * Real.pi * y 1 ^ 2)) ^ 2 / 2 * a)
      = rq ^ 2 / y 1 ^ 4 * a := fun a => by
    have e : κ * ((Q / (4 * Real.pi * y 1 ^ 2)) ^ 2 / 2 * a)
        = κ * Q ^ 2 / (32 * Real.pi ^ 2) / y 1 ^ 4 * a := by
      field_simp
      ring
    rw [e, ← h]
  have hTT : 1 - reissnerNordstromFunction rs rq Λ (y 1)
        - y 1 * (rs / y 1 ^ 2 - 2 * rq ^ 2 / y 1 ^ 3 - 2 * Λ * y 1 / 3)
      = rq ^ 2 / y 1 ^ 2 + Λ * y 1 ^ 2 := by
    rw [hfr]
    field_simp
    ring
  have hH : (-2 * rs / y 1 ^ 3 + 6 * rq ^ 2 / y 1 ^ 4 - 2 * Λ / 3) / 2
        + (rs / y 1 ^ 2 - 2 * rq ^ 2 / y 1 ^ 3 - 2 * Λ * y 1 / 3) / y 1
      = rq ^ 2 / y 1 ^ 4 - Λ := by
    field_simp
    ring
  rw [einstein_eddingtonMetric hf hy, hT, hg]
  simp only [h'.eq_of_nhds, h'.deriv_eq, hd'.deriv, hTT, hH]
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hsm]
  generalize reissnerNordstromFunction rs rq Λ = F
  fin_cases a <;> fin_cases b <;> simp [eddingtonMatrix] <;> field_simp <;> ring

/-- **Outside the horizon the two metrics agree.** On an interval `J` of radii with `f > 0` there is
`r_*` with `r_*' = 1/f` such that the change of coordinates `x⁰ = v - r_*(r)` carries the metric
`f dt² - dr²/f - r² dΩ²` to the Eddington–Finkelstein metric and keeps the Coulomb field. -/
theorem exists_coordChange_eddington {J : Set ℝ} (hJ : IsOpen J) (hJ' : IsPreconnected J)
    (hr : ∀ r ∈ J, 0 < r) (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) (hpos : ∀ r ∈ J, 0 < f r) :
    ∃ rstar : ℝ → ℝ, (∀ r ∈ J, HasDerivAt rstar (f r)⁻¹ r) ∧
      ∃ φ : (sphericalMetric (staticProfile f J hJ hr (hf.mono hr) hpos)).CoordChange,
        φ.domain = {y | y ∈ eddingtonDomain ∧ y 1 ∈ J}
          ∧ (∀ y, φ.toFun y = Function.update y 0 (y 0 - rstar (y 1)))
          ∧ (∀ y ∈ φ.domain,
            ((sphericalMetric (staticProfile f J hJ hr (hf.mono hr) hpos)).pullback φ).toFun y
              = (eddingtonMetric f hf).toFun y)
          ∧ ∀ Q : ℝ, ∀ y ∈ φ.domain,
            (jacobian φ.toFun y)ᵀ * coulombField Q (φ.toFun y) * jacobian φ.toFun y
              = coulombField Q y := by
  obtain ⟨rstar, hs, hd⟩ := exists_hasDerivAt_of_contDiffOn hJ hJ'
    (g := fun r => (f r)⁻¹) ((hf.mono hr).inv fun r h => (hpos r h).ne')
  refine ⟨rstar, hd, ?_⟩
  set P := staticProfile f J hJ hr (hf.mono hr) hpos with hP
  set U : Set (Fin 4 → ℝ) := {y | y ∈ eddingtonDomain ∧ y 1 ∈ J} with hU
  have hUo : IsOpen U := isOpen_eddingtonDomain.inter (hJ.preimage (continuous_apply 1))
  set ψ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y => Function.update y 0 (y 0 - rstar (y 1)) with hψ
  have h1 : ∀ y, ψ y 1 = y 1 := fun y => Function.update_of_ne (by decide) _ _
  have h2 : ∀ y, ψ y 2 = y 2 := fun y => Function.update_of_ne (by decide) _ _
  set Jm : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ :=
    fun y => !![1, -(f (y 1))⁻¹, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] with hJm
  have hjac : ∀ y ∈ U, jacobian ψ y = Jm y := fun y hy => by
    have hrs : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => rstar (z 1)) y :=
      (hd _ hy.2).differentiableAt.comp y (differentiableAt_apply 1 y)
    ext a b
    rw [jacobian, Matrix.of_apply]
    by_cases ha : a = 0
    · subst ha
      have h : (fun z => ψ z 0) = fun z => z 0 - rstar (z 1) := by
        funext z
        rw [hψ]
        exact Function.update_self _ _ _
      have h0 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => z 0) y := differentiableAt_apply 0 y
      rw [h, partialDeriv_sub h0 hrs,
        partialDeriv_coord (F := fun s => s) (hasDerivAt_id (y 0)),
        partialDeriv_coord (hd _ hy.2)]
      fin_cases b <;> simp [hJm]
    · have h : (fun z => ψ z a) = fun z => z a := by
        funext z
        rw [hψ]
        exact Function.update_of_ne ha _ _
      rw [h, partialDeriv_coord (F := fun s => s) (hasDerivAt_id (y a))]
      fin_cases a <;> fin_cases b <;> simp [hJm] at ha ⊢
  have hsmooth : ∀ y ∈ U, SmoothVecAt ψ y := fun y hy a => by
    by_cases ha : a = 0
    · subst ha
      simp only [hψ, Function.update_self]
      exact ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0).contDiffAt).sub
        ((hs.contDiffAt (hJ.mem_nhds hy.2)).comp y
          (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).contDiffAt)
    · simp only [hψ, Function.update_of_ne ha]
      exact (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) a).contDiffAt
  have hmaps : ∀ y ∈ U, ψ y ∈ (sphericalMetric P).domain := fun y hy =>
    ⟨Set.mem_univ _, (h1 y).symm ▸ hy.2, (h2 y).symm ▸ hy.1.2.1, (h2 y).symm ▸ hy.1.2.2⟩
  have hdet : ∀ y ∈ U, (jacobian ψ y).det ≠ 0 := fun y hy => by
    rw [hjac y hy]
    have h : (Jm y).det = 1 := by
      simp [hJm, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    rw [h]
    exact one_ne_zero
  refine ⟨{
      domain := U
      isOpen_domain := hUo
      toFun := ψ
      smooth := hsmooth
      mapsTo := hmaps
      det_ne_zero := hdet }, rfl, fun _ => rfl, fun y hy => ?_, fun Q y hy => ?_⟩
  · have hf0 : f (y 1) ≠ 0 := (hpos _ hy.2).ne'
    have hg : (sphericalMetric P).toFun (ψ y)
        = Matrix.diagonal ![f (y 1), -(f (y 1))⁻¹, -(y 1) ^ 2,
          -(y 1) ^ 2 * Real.sin (y 2) ^ 2] := by
      rw [sphericalMetric_toFun, sphericalDiagonal_staticProfile (hmaps y hy), h1, h2]
    change (jacobian ψ y)ᵀ * (sphericalMetric P).toFun (ψ y) * jacobian ψ y = eddingtonMatrix f y
    rw [hjac y hy, hg]
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;> simp [hJm, eddingtonMatrix] <;> field_simp
    ring
  · change (jacobian ψ y)ᵀ * coulombField Q (ψ y) * jacobian ψ y = coulombField Q y
    rw [hjac y hy]
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;> simp [hJm, coulombField, radialField, h1]
    ring

end PhysicsMath.Relativity.BlackHoles
