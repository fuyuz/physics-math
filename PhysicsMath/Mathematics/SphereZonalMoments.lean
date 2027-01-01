module

public import PhysicsMath.Mathematics.SphereZonal

/-!
# Vector and tensor moments of a zonal function over the sphere

For a complex function `g` of `n·a`, with a unit vector `a`, the integrals of `g`, `g n_i` and
`g n_i n_j` over the unit sphere of `ℝ³`. Pure mathematics; no physical assumption is used.

## Main results
- `integral_sphere_zonal_complex`: `∫ g(n·a) dn = 2π ∫ g`
- `integral_sphere_zonal_apply`: `∫ g(n·a) n_i dn = a_i 2π ∫ g z`
- `integral_sphere_zonal_apply_mul`: the moment with `n_i n_j`
-/

@[expose] public section

open Real MeasureTheory Set Matrix
open scoped Real

namespace PhysicsMath.Mathematics

variable {a : Space3} {g : ℝ → ℂ}

/-- A formula for real functions of `n·a` holds for complex ones. -/
private theorem integral_zonal_ofReal_extend {h : Space3 → ℝ} (hh : Continuous h) {m : ℝ → ℝ}
    (hm : Continuous m)
    (H : ∀ f : ℝ → ℝ, Continuous f → ∫ n, f (n ⬝ᵥ a) * h n ∂sphereMeasure 3
      = 2 * π * ∫ z in (-1 : ℝ)..1, f z * m z) (hg : Continuous g) :
    ∫ n, g (n ⬝ᵥ a) * (h n : ℂ) ∂sphereMeasure 3
      = 2 * π * ∫ z in (-1 : ℝ)..1, g z * (m z : ℂ) := by
  set fr : ℝ → ℝ := fun z => (g z).re with hfr
  set fi : ℝ → ℝ := fun z => (g z).im with hfi
  have hfrc : Continuous fr := Complex.continuous_re.comp hg
  have hfic : Continuous fi := Complex.continuous_im.comp hg
  have hsplit : ∀ z, g z = (fr z : ℂ) + Complex.I * (fi z : ℂ) := fun z => by
    rw [hfr, hfi, mul_comm, Complex.re_add_im]
  have hint : ∀ f : ℝ → ℝ, Continuous f →
      Integrable (fun n => ((f (n ⬝ᵥ a) * h n : ℝ) : ℂ)) (sphereMeasure 3) := fun f hf =>
    (integrable_sphereMeasure_of_continuous
      ((hf.comp (continuous_id.dotProduct continuous_const)).mul hh)).ofReal
  have hiv : ∀ f : ℝ → ℝ, Continuous f →
      IntervalIntegrable (fun z => ((f z * m z : ℝ) : ℂ)) volume (-1) 1 := fun f hf =>
    (Complex.continuous_ofReal.comp (hf.mul hm)).intervalIntegrable _ _
  have e1 : ∀ n : Space3, g (n ⬝ᵥ a) * (h n : ℂ)
      = ((fr (n ⬝ᵥ a) * h n : ℝ) : ℂ) + Complex.I * ((fi (n ⬝ᵥ a) * h n : ℝ) : ℂ) := fun n => by
    rw [hsplit]
    push_cast
    ring
  have e2 : ∀ z : ℝ, g z * (m z : ℂ)
      = ((fr z * m z : ℝ) : ℂ) + Complex.I * ((fi z * m z : ℝ) : ℂ) := fun z => by
    rw [hsplit]
    push_cast
    ring
  simp only [e1, e2]
  rw [integral_add (hint fr hfrc) ((hint fi hfic).const_mul _), integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal,
    intervalIntegral.integral_add (hiv fr hfrc) ((hiv fi hfic).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, H fr hfrc, H fi hfic]
  push_cast
  ring

/-- `∫ g(n·a) dn = 2π ∫_{-1}^{1} g` for a complex function. -/
theorem integral_sphere_zonal_complex (ha : a ⬝ᵥ a = 1) (hg : Continuous g) :
    ∫ n, g (n ⬝ᵥ a) ∂sphereMeasure 3 = 2 * π * ∫ z in (-1 : ℝ)..1, g z := by
  have H : ∀ f : ℝ → ℝ, Continuous f → ∫ n, f (n ⬝ᵥ a) * 1 ∂sphereMeasure 3
      = 2 * π * ∫ z in (-1 : ℝ)..1, f z * 1 := fun f hf => by
    simp only [mul_one]
    exact integral_sphere_zonal ha hf
  simpa using integral_zonal_ofReal_extend (h := fun _ => 1) (m := fun _ => 1) continuous_const
    continuous_const H hg

/-- `∫ g(n·a) n_i dn = a_i 2π ∫_{-1}^{1} g(z) z dz`. -/
theorem integral_sphere_zonal_apply (ha : a ⬝ᵥ a = 1) (hg : Continuous g) (i : Fin 3) :
    ∫ n, g (n ⬝ᵥ a) * (n i : ℂ) ∂sphereMeasure 3
      = a i * (2 * π * ∫ z in (-1 : ℝ)..1, g z * z) := by
  have H : ∀ f : ℝ → ℝ, Continuous f → ∫ n, f (n ⬝ᵥ a) * n i ∂sphereMeasure 3
      = 2 * π * ∫ z in (-1 : ℝ)..1, f z * (a i * z) := fun f hf => by
    have h := integral_sphere_zonal_mul ha (Pi.single i 1) hf
    simp only [dotProduct_single_one] at h
    have e : ∀ z, f z * (a i * z) = a i * (f z * z) := fun z => by ring
    simp only [e]
    rw [h, intervalIntegral.integral_const_mul]
    ring
  rw [integral_zonal_ofReal_extend (continuous_apply i)
    (m := fun z => a i * z) (continuous_const.mul continuous_id) H hg]
  have e : ∀ z : ℝ, g z * ((a i * z : ℝ) : ℂ) = (a i : ℂ) * (g z * z) := fun z => by
    push_cast
    ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- `∫ g(n·a) n_i n_j dn = 2π ∫_{-1}^{1} g(z) [a_i a_j z² + (δ_ij - a_i a_j)(1 - z²)/2] dz`. -/
theorem integral_sphere_zonal_apply_mul (ha : a ⬝ᵥ a = 1) (hg : Continuous g) (i j : Fin 3) :
    ∫ n, g (n ⬝ᵥ a) * ((n i * n j : ℝ) : ℂ) ∂sphereMeasure 3
      = 2 * π * ∫ z in (-1 : ℝ)..1, g z * ((a i * a j * z ^ 2
        + ((Pi.single i 1 : Space3) j - a i * a j) * ((1 - z ^ 2) / 2) : ℝ) : ℂ) := by
  refine integral_zonal_ofReal_extend (h := fun n => n i * n j)
    ((continuous_apply i).mul (continuous_apply j))
    (m := fun z => a i * a j * z ^ 2
      + ((Pi.single i 1 : Space3) j - a i * a j) * ((1 - z ^ 2) / 2)) (by fun_prop)
    (fun f hf => ?_) hg
  have hint : ∀ e : Space3, Integrable (fun n => f (n ⬝ᵥ a) * (n ⬝ᵥ e) ^ 2) (sphereMeasure 3) :=
    fun e => integrable_sphereMeasure_of_continuous
      ((hf.comp (continuous_id.dotProduct continuous_const)).mul
        ((continuous_id.dotProduct continuous_const).pow 2))
  have hiv : ∀ e : Space3, IntervalIntegrable (fun z => f z * ((a ⬝ᵥ e) ^ 2 * z ^ 2
      + (e ⬝ᵥ e - (a ⬝ᵥ e) ^ 2) * ((1 - z ^ 2) / 2))) volume (-1) 1 := fun e =>
    Continuous.intervalIntegrable (hf.mul (by fun_prop)) _ _
  set ei : Space3 := Pi.single i 1 with hei
  set ej : Space3 := Pi.single j 1 with hej
  -- polarization
  have e : ∀ n : Space3, f (n ⬝ᵥ a) * (n i * n j)
      = 2⁻¹ * (f (n ⬝ᵥ a) * (n ⬝ᵥ (ei + ej)) ^ 2 - f (n ⬝ᵥ a) * (n ⬝ᵥ ei) ^ 2
        - f (n ⬝ᵥ a) * (n ⬝ᵥ ej) ^ 2) := fun n => by
    rw [dotProduct_add, hei, hej, dotProduct_single_one, dotProduct_single_one]
    ring
  simp only [e]
  rw [integral_const_mul, integral_sub, integral_sub (hint _) (hint _),
    integral_sphere_zonal_mul_sq ha _ hf, integral_sphere_zonal_mul_sq ha _ hf,
    integral_sphere_zonal_mul_sq ha _ hf, ← mul_sub, ← mul_sub,
    ← intervalIntegral.integral_sub (hiv _) (hiv _),
    ← intervalIntegral.integral_sub ((hiv _).sub (hiv _)) (hiv _), ← mul_assoc,
    mul_comm (2⁻¹ : ℝ) (2 * π), mul_assoc, ← intervalIntegral.integral_const_mul]
  · congr 1
    refine intervalIntegral.integral_congr fun z _ => ?_
    have h1 : ei ⬝ᵥ ej = ei j := by rw [hej, dotProduct_single_one]
    have h2 : a ⬝ᵥ ei = a i := by rw [hei, dotProduct_single_one]
    have h3 : a ⬝ᵥ ej = a j := by rw [hej, dotProduct_single_one]
    simp only [dotProduct_add, add_dotProduct, dotProduct_comm ej ei, h1, h2, h3]
    ring
  · exact (hint _).sub (hint _)
  · exact hint _

end PhysicsMath.Mathematics
