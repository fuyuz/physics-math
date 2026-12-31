module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.ContinuumMechanics.Foundations.Basic
public import PhysicsMath.Mathematics.ProductRule
public import PhysicsMath.Mathematics.SpatialCurlCurl

/-!
# The dynamo of the mean field (the effect α)

In a turbulent conductor whose small motions have no mirror symmetry, the mean of `v × B` over the
small scales contains a part `α B` along the mean field (Steenbeck, Krause and Rädler). The mean
field then obeys `∂_t B = α ∇ × B + η ΔB`. A field with `∇ × B = kB` and `∇·B = 0`, a force-free
wave, is multiplied by `e^{(αk - ηk²)t}`: it grows for `0 < k < α/η`, fastest at `k = α/2η` with
the rate `α²/4η`. So in this model a flow without mirror symmetry can be a dynamo for fields of
large scale.

For `α = 0` the equation is the induction equation of a conductor at rest, whose periodic magnetic
fields of mean zero decay: see `EnergyBound.lean`.

## Physical assumptions
The equation describes a system (`SolvesMeanField`); it is not a postulate.
- The equation of the mean field with a constant, isotropic `α` and a constant diffusivity `η`.
  It is an **input**: neither the average over the small scales nor the value of `α` is derived.
- The field is weak: it does not act back on the small motions (no quenching).

## Main definitions
- `SolvesMeanField`, `beltramiWave`

## Main results
- `solvesMeanField_exp_of_curl_eq`: every force-free field grows at the rate `αk - ηk²`
- `solvesMeanField_exp_beltramiWave`: such a wave exists for every `k`
- `meanFieldRate_pos_iff`, `meanFieldRate_le`, `meanFieldRate_fastest`
- `tendsto_exp_beltramiWave`: the energy density grows beyond all bounds for `0 < k < α/η`

## References
- M. Steenbeck, F. Krause, K.-H. Rädler, *Berechnung der mittleren Lorentz-Feldstärke v × B für
  ein elektrisch leitendes Medium in turbulenter, durch Coriolis-Kräfte beeinflußter Bewegung*,
  Z. Naturforsch. A **21**, 369 (1966)
-/

@[expose] public section

open Real Filter Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped ContDiff

namespace PhysicsMath.PlasmaPhysics

/-- The equation of the **mean field** with the effect α: `∂_t B = α ∇ × B + η ΔB`. -/
structure SolvesMeanField (α η : ℝ) (B : VectorField) : Prop where
  contDiff_field : ContDiff ℝ 2 B
  eq : ∀ x i, partialDeriv 0 (fun y => B y i) x
    = α * spatialCurl B x i + η * spatialLaplacian (fun y => B y i) x

/-- The growth rate `αk - ηk²` of a force-free field with `∇ × B = kB`. -/
def meanFieldRate (α η k : ℝ) : ℝ := α * k - η * k ^ 2

variable {α η k : ℝ}

theorem meanFieldRate_pos_iff (hη : 0 < η) (hk : 0 < k) : 0 < meanFieldRate α η k ↔ k < α / η := by
  have e : meanFieldRate α η k = k * (α - k * η) := by
    unfold meanFieldRate
    ring
  rw [e, mul_pos_iff_of_pos_left hk, sub_pos, lt_div_iff₀ hη]

/-- No wave grows faster than `α²/4η`. -/
theorem meanFieldRate_le (hη : 0 < η) (α k : ℝ) : meanFieldRate α η k ≤ α ^ 2 / (4 * η) := by
  rw [meanFieldRate, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (α - 2 * η * k)]

/-- The rate `α²/4η` is reached at `k = α/2η`. -/
theorem meanFieldRate_fastest (hη : η ≠ 0) (α : ℝ) :
    meanFieldRate α η (α / (2 * η)) = α ^ 2 / (4 * η) := by
  unfold meanFieldRate
  field_simp
  ring

/-- **A force-free field grows at the rate `αk - ηk²`**: if `B₀` does not depend on time, has no
divergence and `∇ × B₀ = kB₀`, then `e^{(αk - ηk²)t} B₀` solves the equation of the mean field. -/
theorem solvesMeanField_exp_of_curl_eq (α η k : ℝ) {B₀ : VectorField} (hB : ContDiff ℝ 2 B₀)
    (ht : ∀ x i, partialDeriv 0 (fun y => B₀ y i) x = 0) (hdiv : ∀ x, spatialDiv B₀ x = 0)
    (hcurl : ∀ x, spatialCurl B₀ x = k • B₀ x) :
    SolvesMeanField α η fun x => exp (meanFieldRate α η k * x 0) • B₀ x := by
  set r := meanFieldRate α η k with hr
  set E : ScalarField := fun x => exp (r * x 0) with hE
  have hEc : ContDiff ℝ 2 E := (contDiff_const.mul (contDiff_pi.1 contDiff_id (0 : Fin 4))).exp
  have hEd : ∀ (κ : Fin 4) x, partialDeriv κ E x = r * E x * (Pi.single κ 1 : Event) 0 := by
    intro κ x
    have h := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x).const_mul r).exp
    rw [partialDeriv, hE, h.fderiv]
    simp
    ring
  have hc : ∀ i, ContDiff ℝ 2 fun y => B₀ y i := contDiff_pi.1 hB
  have hmul : ∀ (κ : Fin 4) (i : Fin 3) (f : ScalarField), Differentiable ℝ f → κ ≠ 0 →
      partialDeriv κ (fun y => E y * f y) = fun y => E y * partialDeriv κ f y := by
    intro κ i f hf hκ
    funext x
    rw [partialDeriv_mul (hEc.differentiable two_ne_zero x) (hf x), hEd,
      Pi.single_eq_of_ne' hκ]
    ring
  have hmulB : ∀ (j : Fin 3) (i : Fin 3), partialDeriv j.succ (fun y => E y * B₀ y i)
      = fun y => E y * partialDeriv j.succ (fun z => B₀ z i) y := fun j i =>
    hmul j.succ i _ ((hc i).differentiable two_ne_zero) (Fin.succ_ne_zero j)
  have hlap : ∀ x i, spatialLaplacian (fun y => B₀ y i) x = -(k ^ 2 * B₀ x i) := by
    intro x i
    have h := spatialCurl_spatialCurl hB x i
    have hd : spatialDiv B₀ = fun _ => 0 := funext hdiv
    have hcc : spatialCurl (spatialCurl B₀) x i = k * spatialCurl B₀ x i := by
      have e : spatialCurl B₀ = fun y => k • B₀ y := funext hcurl
      have s : ∀ (κ : Fin 4) (l : Fin 3), partialDeriv κ (fun y => k * B₀ y l) x
          = k * partialDeriv κ (fun y => B₀ y l) x := fun κ l =>
        partialDeriv_const_mul k ((hc l).differentiable two_ne_zero x)
      conv_lhs => rw [e]
      fin_cases i <;>
        simp only [spatialCurl, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero,
          cons_val_one, cons_val, Pi.smul_apply, smul_eq_mul, s] <;> ring
    rw [hd, partialDeriv_const, zero_sub, hcc, hcurl] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    linear_combination h
  have hfun : ∀ i, (fun y => (exp (r * y 0) • B₀ y) i) = fun y => E y * B₀ y i := fun i => rfl
  refine ⟨hEc.smul hB, fun x i => ?_⟩
  have hdt : partialDeriv 0 (fun y => E y * B₀ y i) x = r * (E x * B₀ x i) := by
    rw [partialDeriv_mul (hEc.differentiable two_ne_zero x)
      ((hc i).differentiable two_ne_zero x), hEd, ht, Pi.single_eq_same]
    ring
  have hL : spatialLaplacian (fun y => E y * B₀ y i) x
      = E x * spatialLaplacian (fun y => B₀ y i) x := by
    simp only [spatialLaplacian, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hmulB, hmul j.succ i _ ((contDiff_partialDeriv (n := 1) (hc i)).differentiable
      one_ne_zero) (Fin.succ_ne_zero j)]
  have hC : spatialCurl (fun y => exp (r * y 0) • B₀ y) x i = E x * spatialCurl B₀ x i := by
    have s : ∀ (j l : Fin 3), partialDeriv j.succ (fun y => (exp (r * y 0) • B₀ y) l) x
        = E x * partialDeriv j.succ (fun y => B₀ y l) x := fun j l => by
      rw [hfun, hmulB]
    have s1 := s 0
    have s2 := s 1
    have s3 := s 2
    have e1 : (0 : Fin 3).succ = 1 := rfl
    have e2 : (1 : Fin 3).succ = 2 := rfl
    have e3 : (2 : Fin 3).succ = 3 := rfl
    rw [e1] at s1
    rw [e2] at s2
    rw [e3] at s3
    fin_cases i <;>
      simp only [spatialCurl, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val_zero,
        cons_val_one, cons_val, s1, s2, s3] <;> ring
  rw [hfun, hdt, hC, hL, hlap, hcurl, hr, meanFieldRate]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The force-free wave `(sin kx₃, cos kx₃, 0)`. -/
noncomputable def beltramiWave (k : ℝ) : VectorField :=
  fun x => ![sin (k * x 3), cos (k * x 3), 0]

theorem contDiff_beltramiWave (k : ℝ) : ContDiff ℝ 2 (beltramiWave k) := by
  have h : ContDiff ℝ 2 fun x : Event => k * x 3 :=
    contDiff_const.mul (contDiff_pi.1 contDiff_id (3 : Fin 4))
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact h.sin
  · exact h.cos
  · exact contDiff_const

private theorem partialDeriv_beltramiWave (k : ℝ) (κ : Fin 4) (x : Event) :
    partialDeriv κ (fun y => beltramiWave k y 0) x
        = k * cos (k * x 3) * (Pi.single κ 1 : Event) 3 ∧
      partialDeriv κ (fun y => beltramiWave k y 1) x
        = -(k * sin (k * x 3)) * (Pi.single κ 1 : Event) 3 ∧
      partialDeriv κ (fun y => beltramiWave k y 2) x = 0 := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 4) x).const_mul k
  have e0 : (fun y => beltramiWave k y 0) = fun y : Event => sin (k * y 3) := rfl
  have e1 : (fun y => beltramiWave k y 1) = fun y : Event => cos (k * y 3) := rfl
  have e2 : (fun y => beltramiWave k y 2) = fun _ : Event => (0 : ℝ) := rfl
  refine ⟨?_, ?_, by rw [e2, partialDeriv_const]⟩
  · rw [e0, partialDeriv, h.sin.fderiv]
    simp
    ring
  · rw [e1, partialDeriv, h.cos.fderiv]
    simp
    ring

/-- The wave is force-free: `∇ × B = kB`. -/
theorem spatialCurl_beltramiWave (k : ℝ) (x : Event) :
    spatialCurl (beltramiWave k) x = k • beltramiWave k x := by
  funext i
  fin_cases i <;>
    simp [spatialCurl, (partialDeriv_beltramiWave k _ x).1, (partialDeriv_beltramiWave k _ x).2.1,
      (partialDeriv_beltramiWave k _ x).2.2] <;>
    simp [beltramiWave]

theorem spatialDiv_beltramiWave (k : ℝ) (x : Event) : spatialDiv (beltramiWave k) x = 0 := by
  have e1 : (0 : Fin 3).succ = 1 := rfl
  have e2 : (1 : Fin 3).succ = 2 := rfl
  simp [spatialDiv, Fin.sum_univ_three, e1, e2, (partialDeriv_beltramiWave k _ x).1,
    (partialDeriv_beltramiWave k _ x).2.1, (partialDeriv_beltramiWave k _ x).2.2]

/-- **The growing waves**: `e^{(αk - ηk²)t} (sin kx₃, cos kx₃, 0)` solves the equation of the mean
field, for every `k`. -/
theorem solvesMeanField_exp_beltramiWave (α η k : ℝ) :
    SolvesMeanField α η fun x => exp (meanFieldRate α η k * x 0) • beltramiWave k x :=
  solvesMeanField_exp_of_curl_eq α η k (contDiff_beltramiWave k)
    (fun x i => by
      fin_cases i
      · simpa using (partialDeriv_beltramiWave k 0 x).1
      · simpa using (partialDeriv_beltramiWave k 0 x).2.1
      · exact (partialDeriv_beltramiWave k 0 x).2.2)
    (spatialDiv_beltramiWave k) (spatialCurl_beltramiWave k)

/-- **The dynamo**: for `0 < k < α/η` the square of the field of the wave grows beyond all
bounds. -/
theorem tendsto_exp_beltramiWave (hη : 0 < η) (hk : 0 < k) (hkα : k < α / η) (q : Fin 3 → ℝ) :
    Tendsto (fun t => (exp (meanFieldRate α η k * t) • beltramiWave k (event t q))
        ⬝ᵥ (exp (meanFieldRate α η k * t) • beltramiWave k (event t q))) atTop atTop := by
  have hr := (meanFieldRate_pos_iff hη hk).2 hkα
  have e : ∀ t, (exp (meanFieldRate α η k * t) • beltramiWave k (event t q))
      ⬝ᵥ (exp (meanFieldRate α η k * t) • beltramiWave k (event t q))
      = exp (2 * meanFieldRate α η k * t) := by
    intro t
    have h3 : event t q 3 = q 2 := rfl
    have s := sin_sq_add_cos_sq (k * q 2)
    have ee : exp (2 * meanFieldRate α η k * t) = exp (meanFieldRate α η k * t) ^ 2 := by
      rw [sq, ← exp_add]
      congr 1
      ring
    rw [ee]
    simp only [beltramiWave, h3, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val]
    linear_combination exp (meanFieldRate α η k * t) ^ 2 * s
  simp only [e]
  exact tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))

end PhysicsMath.PlasmaPhysics
