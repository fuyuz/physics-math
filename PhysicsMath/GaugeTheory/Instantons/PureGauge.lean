module

public import PhysicsMath.GaugeTheory.Instantons.Instanton
public import PhysicsMath.Mathematics.RadialLaplacianPointwise

/-!
# Far away the instanton is a pure gauge field

With `g(x) = (x⁰ - s i x⃗·σ)/|x| ∈ SU(2)` the instanton of `Instanton.lean` is
`A = |x|²/(|x|² + ρ²) · (-(∂g) g⁻¹)` for `x ≠ 0`. So for `|x| → ∞` it tends to the gauge
transform `-(∂g) g⁻¹` of the vacuum: the field is a map of the sphere at infinity into the gauge
group. No physical assumption beyond those of `Instanton.lean` is used.

## Main definitions
- `instantonGauge s x`

## Main results
- `instantonGauge_mem_specialUnitaryGroup`
- `instantonPotential_eq_smul_pureGauge`

## References
- A. A. Belavin, A. M. Polyakov, A. S. Schwartz, Yu. S. Tyupkin, *Pseudoparticle solutions of the
  Yang-Mills equations*, Phys. Lett. B **59**, 85 (1975)
- R. Jackiw, C. Rebbi, *Vacuum Periodicity in a Yang-Mills Quantum Theory*, Phys. Rev. Lett.
  **37**, 172 (1976)
-/

@[expose] public section

open Real Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.GaugeTheory.YangMills
open scoped ContDiff Matrix.Norms.Operator Topology

namespace PhysicsMath.GaugeTheory.Instantons

variable {s ρ : ℝ} {x : FourVector}

/-- The element `c 1 + ∑ u_a t_a`; with `c² + |u|²/4 = 1` it is an element of `SU(2)`. -/
private noncomputable def quaternion (c : ℝ) (u : Fin 3 → ℝ) : CMatrix 2 :=
  c • 1 + su2Combination u

private theorem quaternion_eq (c : ℝ) (u : Fin 3 → ℝ) :
    quaternion c u
      = !![(c : ℂ) - (u 2 / 2 : ℝ) * Complex.I, -(u 1 / 2 : ℝ) - (u 0 / 2 : ℝ) * Complex.I;
        (u 1 / 2 : ℝ) - (u 0 / 2 : ℝ) * Complex.I, (c : ℂ) + (u 2 / 2 : ℝ) * Complex.I] := by
  rw [quaternion, su2Combination_apply, Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [su2Generator, pauliBasis] <;> ring

private theorem star_quaternion (c : ℝ) (u : Fin 3 → ℝ) :
    star (quaternion c u) = quaternion c (-u) := by
  simp only [quaternion_eq, star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring

private theorem quaternion_mul (c d : ℝ) (u v : Fin 3 → ℝ) :
    quaternion c u * quaternion d v
      = quaternion (c * d - (∑ a, u a * v a) / 4) (c • v + d • u + (1 / 2 : ℝ) • crossProduct u v)
      := by
  simp only [quaternion_eq, Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [cross_apply] <;> ring

/-- The map `g(x) = (x⁰ - s i x⃗·σ)/|x|` of the sphere into `SU(2)`, for `x ≠ 0`. -/
noncomputable def instantonGauge (s : ℝ) (x : FourVector) : CMatrix 2 :=
  (x 0 * (radius x)⁻¹) • 1 + su2Combination fun a => 2 * s * x a.succ * (radius x)⁻¹

private theorem radiusSq_eq_time_add_space (x : FourVector) :
    radiusSq x = x 0 ^ 2 + ∑ a : Fin 3, x a.succ ^ 2 :=
  Fin.sum_univ_succ _

/-- `g(x)` is an element of `SU(2)`. -/
theorem instantonGauge_mem_specialUnitaryGroup (hs : s ^ 2 = 1) (hx : x ≠ 0) :
    instantonGauge s x ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have hr := (radius_pos hx).ne'
  have h : (x 0 * (radius x)⁻¹) ^ 2 + (∑ a : Fin 3, (2 * s * x a.succ * (radius x)⁻¹) ^ 2) / 4
      = 1 := by
    have h1 : (x 0 ^ 2 + ∑ a : Fin 3, x a.succ ^ 2) * (radius x)⁻¹ ^ 2 = 1 := by
      rw [← radiusSq_eq_time_add_space, ← radius_sq, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hr)]
    have h2 : ∀ a : Fin 3, (2 * s * x a.succ * (radius x)⁻¹) ^ 2
        = 4 * (x a.succ ^ 2 * (radius x)⁻¹ ^ 2) := fun a => by
      linear_combination (4 * x a.succ ^ 2 * (radius x)⁻¹ ^ 2) * hs
    simp only [h2, ← Finset.mul_sum, ← Finset.sum_mul]
    linear_combination h1
  set c := x 0 * (radius x)⁻¹ with hc
  set u : Fin 3 → ℝ := fun a => 2 * s * x a.succ * (radius x)⁻¹ with hu
  change quaternion c u ∈ specialUnitaryGroup (Fin 2) ℂ
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
  · rw [star_quaternion, quaternion_mul]
    have h1 : c * c - (∑ a, u a * (-u) a) / 4 = 1 := by
      simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, ← sq]
      linear_combination h
    have h2 : c • -u + c • u + (1 / 2 : ℝ) • crossProduct u (-u) = 0 := by
      rw [map_neg, cross_self, neg_zero, smul_zero, add_zero, smul_neg, neg_add_cancel]
    rw [h1, h2, quaternion, map_zero, add_zero, one_smul]
  · rw [quaternion_eq, det_fin_two_of]
    rw [Fin.sum_univ_three] at h
    have h' : ((c : ℂ)) ^ 2 + (((u 0 : ℂ)) ^ 2 + (u 1 : ℂ) ^ 2 + (u 2 : ℂ) ^ 2) / 4 = 1 := by
      exact_mod_cast h
    push_cast
    linear_combination h' - ((u 2 : ℂ) ^ 2 / 4 + (u 0 : ℂ) ^ 2 / 4) * Complex.I_sq

private theorem partialDeriv_apply_coordinate (μ κ : Fin 4) (x : FourVector) :
    partialDeriv μ (fun y : FourVector => y κ) x = (Pi.single μ 1 : FourVector) κ := by
  have h : HasFDerivAt (fun y : FourVector => y κ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) κ) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) κ).hasFDerivAt
  rw [partialDeriv, h.fderiv, ContinuousLinearMap.proj_apply]

private theorem partialDeriv_instantonGauge (s : ℝ) (hx : x ≠ 0) (μ : Fin 4) :
    let e : FourVector := Pi.single μ 1
    let d : ℝ := -(radius x ^ 2)⁻¹ * (x μ / radius x)
    partialDeriv μ (instantonGauge s) x
      = quaternion (1 * (e 0 * (radius x)⁻¹ + x 0 * d))
        (fun a => 2 * s * (e a.succ * (radius x)⁻¹ + x a.succ * d)) := by
  intro e' d'
  have hr := (radius_pos hx).ne'
  set e : FourVector := Pi.single μ 1 with he
  -- the radial factor and its derivative
  set ι : FourVector → ℝ := fun y => (radius y)⁻¹ with hι
  set d : ℝ := -(radius x ^ 2)⁻¹ * (x μ / radius x) with hd
  have hdι : DifferentiableAt ℝ ι x := (hasFDerivAt_radius hx).differentiableAt.inv hr
  have hιd : partialDeriv μ ι x = d := partialDeriv_comp_radius hx (hasDerivAt_inv hr) μ
  have hco : ∀ κ, DifferentiableAt ℝ (fun y : FourVector => y κ) x := fun κ =>
    differentiableAt_apply κ x
  have hcomp : ∀ (κ : Fin 4) (k : ℝ),
      DifferentiableAt ℝ (fun y => k * y κ * ι y) x ∧
      partialDeriv μ (fun y => k * y κ * ι y) x = k * (e κ * ι x + x κ * d) := by
    intro κ k
    have h1 : DifferentiableAt ℝ (fun y : FourVector => k * y κ) x := (hco κ).const_mul k
    refine ⟨h1.mul hdι, ?_⟩
    have h2 := partialDeriv_bilinearMap (LinearMap.mul ℝ ℝ) h1 hdι (i := μ)
    simp only [LinearMap.mul_apply'] at h2
    rw [h2, partialDeriv_const_mul _ (hco κ), partialDeriv_apply_coordinate, hιd, ← he]
    ring
  have hg : instantonGauge s = fun y => (1 * y 0 * ι y) • (1 : CMatrix 2)
      + su2Combination fun a => 2 * s * y a.succ * ι y := by
    funext y
    simp only [instantonGauge, hι, one_mul]
  have hc := hcomp 0 1
  have hu := fun a : Fin 3 => hcomp a.succ (2 * s)
  have hdg : partialDeriv μ (instantonGauge s) x
      = quaternion (1 * (e 0 * ι x + x 0 * d))
        (fun a => 2 * s * (e a.succ * ι x + x a.succ * d)) := by
    have h1 : DifferentiableAt ℝ (fun y => (1 * y 0 * ι y) • (1 : CMatrix 2)) x :=
      hc.1.smul_const _
    have h2 : DifferentiableAt ℝ
        (fun y => su2Combination fun a => 2 * s * y a.succ * ι y) x := by
      simp only [su2Combination_apply]
      exact DifferentiableAt.fun_sum fun a _ => (hu a).1.smul_const _
    have h3 : partialDeriv μ (fun y => (1 * y 0 * ι y) • (1 : CMatrix 2)) x
        = partialDeriv μ (fun y => 1 * y 0 * ι y) x • 1 := by
      have := partialDeriv_bilinearMap (LinearMap.lsmul ℝ (CMatrix 2)) hc.1
        (differentiableAt_const (1 : CMatrix 2)) (i := μ)
      simpa only [LinearMap.lsmul_apply, partialDeriv_const, smul_zero, add_zero] using this
    rw [hg, partialDeriv_add h1 h2, h3, hc.2,
      partialDeriv_su2Combination (u := fun y a => 2 * s * y a.succ * ι y) (fun a => (hu a).1)]
    simp only [(hu _).2]
    rfl
  exact hdg

/-- `-(∂_μ g) g⁻¹` in components: `(2/|x|²) (s ∂_μx⁰ x⃗ - s x⁰ ∂_μx⃗ + ∂_μx⃗ × x⃗)`. -/
private theorem neg_partialDeriv_instantonGauge_mul_star (hs : s ^ 2 = 1) (hx : x ≠ 0)
    (μ : Fin 4) :
    -(partialDeriv μ (instantonGauge s) x * star (instantonGauge s x))
      = su2Combination fun a => 2 * (thooftSymbol s a *ᵥ x) μ / radiusSq x := by
  have hr := (radius_pos hx).ne'
  have hR : radiusSq x = radius x ^ 2 := (radius_sq x).symm
  set e : FourVector := Pi.single μ 1 with he
  set ι : FourVector → ℝ := fun y => (radius y)⁻¹ with hι
  set d : ℝ := -(radius x ^ 2)⁻¹ * (x μ / radius x) with hd
  have hdg : partialDeriv μ (instantonGauge s) x
      = quaternion (1 * (e 0 * ι x + x 0 * d))
        (fun a => 2 * s * (e a.succ * ι x + x a.succ * d)) :=
    partialDeriv_instantonGauge s hx μ
  have hgx : instantonGauge s x
      = quaternion (x 0 * ι x) (fun a => 2 * s * x a.succ * ι x) := rfl
  have hιx : ι x = (radius x)⁻¹ := rfl
  have hsum : x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) = radius x ^ 2 := by
    rw [← hR, radiusSq_eq_time_add_space, Fin.sum_univ_three]
    rfl
  -- the scalar part vanishes since `|g|² = 1`
  have hscalar : 1 * (e 0 * ι x + x 0 * d) * (x 0 * ι x)
      - (∑ a : Fin 3, 2 * s * (e a.succ * ι x + x a.succ * d)
          * (-fun b : Fin 3 => 2 * s * x b.succ * ι x) a) / 4 = 0 := by
    have hxe : x 0 * e 0 + (x 1 * e 1 + x 2 * e 2 + x 3 * e 3) = x μ := by
      have h : ∑ κ, x κ * e κ = x μ := by
        simp [he, Pi.single_apply]
      rw [Fin.sum_univ_four] at h
      linear_combination h
    have hz : ι x * x μ + d * radius x ^ 2 = 0 := by
      rw [hιx, hd]
      field_simp
      ring
    have h1 : (Fin.succ 0 : Fin 4) = 1 := rfl
    have h2 : (Fin.succ 1 : Fin 4) = 2 := rfl
    have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
    simp only [Fin.sum_univ_three, Pi.neg_apply, h1, h2, h3]
    linear_combination ι x * hz + ι x ^ 2 * hxe + ι x * d * hsum
      + ((e 1 * ι x + x 1 * d) * x 1 * ι x + (e 2 * ι x + x 2 * d) * x 2 * ι x
        + (e 3 * ι x + x 3 * d) * x 3 * ι x) * hs
  rw [hdg, hgx, star_quaternion, quaternion_mul, hscalar, quaternion, zero_smul, zero_add,
    ← map_neg]
  congr 1
  funext a
  have h1 : (Fin.succ 0 : Fin 4) = 1 := rfl
  have h2 : (Fin.succ 1 : Fin 4) = 2 := rfl
  have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
  have hι2 : ι x ^ 2 = (radiusSq x)⁻¹ := by rw [hιx, hR, inv_pow]
  have hrhs : 2 * (thooftSymbol s a *ᵥ x) μ / radiusSq x
      = 2 * (thooftSymbol s a *ᵥ x) μ * ι x ^ 2 := by rw [hι2, div_eq_mul_inv]
  have hev : ∀ κ, e κ = if κ = μ then 1 else 0 := fun κ => Pi.single_apply μ 1 κ
  rw [hrhs]
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross_apply, hev]
  rcases sq_eq_one_iff.1 hs with rfl | rfl <;>
    fin_cases a <;> fin_cases μ <;>
    simp [thooftSymbol, mulVec, dotProduct, Fin.sum_univ_four, h1, h2, h3] <;> ring

/-- **The instanton in terms of the gauge transformation**:
`A = |x|²/(|x|² + ρ²) · (-(∂g) g⁻¹)`. -/
theorem instantonPotential_eq_smul_pureGauge (hs : s ^ 2 = 1) (hx : x ≠ 0) (μ : Fin 4) :
    instantonPotential s ρ x μ
      = (radiusSq x / (radiusSq x + ρ ^ 2))
        • -(partialDeriv μ (instantonGauge s) x * star (instantonGauge s x)) := by
  have hR : radiusSq x ≠ 0 := (radiusSq_pos hx).ne'
  rw [neg_partialDeriv_instantonGauge_mul_star hs hx, instantonPotential, su2Potential, ← map_smul]
  congr 1
  funext a
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

end PhysicsMath.GaugeTheory.Instantons
