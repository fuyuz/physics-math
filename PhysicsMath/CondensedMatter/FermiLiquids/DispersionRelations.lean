module

public import PhysicsMath.CondensedMatter.FermiLiquids.Collisionless
public import PhysicsMath.Mathematics.OrthonormalFrame
public import PhysicsMath.Mathematics.ResonanceIntegrals
public import PhysicsMath.Mathematics.SphereZonalMoments

/-!
# The dispersion relations of collisionless waves

For `F(x) = F₀ + F₁ x` and a phase velocity `s v_F` with `s` outside `[-1, 1]`, the equation
`(s - n·a) u = (n·a) ⟨F u⟩` of `Collisionless.lean` has a solution iff

`(F₀ + s² F₁/(1 + F₁/3)) I(s²) = 1`  (longitudinal)  or  `F₁ T(s²) = 1`  (transverse),

with `I(z) = ∫₀¹ x²/(z - x²) dx`, `T(z) = ∫₀¹ x²(1 - x²)/(2(z - x²)) dx`. The moments `⟨u⟩` and
`⟨u n⟩` of a solution obey `s ⟨u⟩ = (1 + F₁/3) a·⟨u n⟩` (conservation of the particles).

## Physical assumptions
- Those of `Collisionless.lean`, with Landau parameters `F_l = 0` for `l ≥ 2`.

## Main definitions
- `transverseResonance z`

## Main results
- `exists_isCollisionlessMode_iff`: **the two dispersion relations**
- `IsCollisionlessMode.dispersion_relation`, `exists_isCollisionlessMode_of_longitudinal`,
  `exists_isCollisionlessMode_of_transverse` (for every `F₁`, also `F₁ = -3`)

## Not covered
Landau parameters with `l ≥ 2`; azimuthal numbers `≥ 2`, which do not occur with `F₀` and `F₁`.

## References
- L. D. Landau, *Oscillations in a Fermi liquid*, Sov. Phys. JETP **5**, 101 (1957)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.FermiLiquids

open Real MeasureTheory Set Matrix Filter
open PhysicsMath.Mathematics
open scoped Real Topology

/-! ### The two dispersion relations -/

/-- `T(z) = ∫₀¹ x²(1 - x²)/(2(z - x²)) dx`, which decides the transverse waves. -/
noncomputable def transverseResonance (z : ℂ) : ℂ :=
  (resonanceIntegral 1 z - resonanceIntegral 2 z) / 2

section Moments

variable {F₀ F₁ : ℝ} {s : ℂ} {a : Space3} {g : ℝ → ℂ}

private theorem continuous_component (j : Fin 3) : Continuous fun n : Space3 => (n j : ℂ) :=
  Complex.continuous_ofReal.comp (continuous_apply j)

/-- The interaction `F₀ + F₁ x` of a displacement is determined by its average and its first
moments. -/
private theorem interaction_affine (F₀ F₁ : ℝ) {u : Space3 → ℂ} (hu : Continuous u)
    (n : Space3) :
    interaction (fun x => F₀ + F₁ * x) u n
      = F₀ * sphereAverage u
        + F₁ * ∑ i, (n i : ℂ) * sphereAverage (fun m => u m * (m i : ℂ)) := by
  have h : ∀ m : Space3, (F₀ + F₁ * (n ⬝ᵥ m)) • u m
      = (F₀ : ℂ) * u m + (F₁ : ℂ) * ∑ i, (n i : ℂ) * (u m * (m i : ℂ)) := fun m => by
    simp only [Complex.real_smul, dotProduct, Fin.sum_univ_three]
    push_cast
    ring
  have hi : ∀ i, Integrable (fun m : Space3 => (n i : ℂ) * (u m * (m i : ℂ))) (sphereMeasure 3) :=
    fun i => integrable_sphereMeasure_of_continuous
      (continuous_const.mul (hu.mul (continuous_component i)))
  simp only [interaction, sphereAverage, h]
  rw [integral_add ((integrable_sphereMeasure_of_continuous hu).const_mul _)
      ((integrable_finsetSum _ fun i _ => hi i).const_mul _), integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  simp only [integral_const_mul, Complex.real_smul, Finset.mul_sum, mul_add]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- A continuous function on the line that is `x/(s - x)` on `[-1, 1]`. -/
private theorem exists_continuous_modeFactor (hs : ∀ x ∈ Icc (-1 : ℝ) 1, s ≠ x) :
    ∃ g : ℝ → ℂ, Continuous g ∧ ∀ x ∈ Icc (-1 : ℝ) 1, g x = x / (s - x) := by
  have h1 : (-1 : ℝ) ≤ 1 := by norm_num
  have hc : ContinuousOn (fun x : ℝ => (x : ℂ) / (s - x)) (Icc (-1) 1) := by
    simpa using continuousOn_pow_div_sub hs 1
  exact ⟨IccExtend h1 ((Icc (-1) 1).domRestrict fun x : ℝ => (x : ℂ) / (s - x)),
    hc.domRestrict.Icc_extend', fun x hx => IccExtend_of_mem _ _ hx⟩

/-- The average and the first moments of `g(n·a) (A + B·n)`, with `g = x/(s - x)`. -/
private theorem moments_mode (hs : ∀ x ∈ Icc (-1 : ℝ) 1, s ≠ x) (ha : a ⬝ᵥ a = 1)
    (hg : Continuous g) (hgx : ∀ x ∈ Icc (-1 : ℝ) 1, g x = x / (s - x)) (A : ℂ) (B : Fin 3 → ℂ)
    {u : Space3 → ℂ}
    (hu : ∀ n : Space3, n ⬝ᵥ n = 1 → u n = g (n ⬝ᵥ a) * (A + ∑ i, (n i : ℂ) * B i)) :
    sphereAverage u = resonanceIntegral 1 (s ^ 2) * (A + s * ∑ i, (a i : ℂ) * B i) ∧
      ∀ j, sphereAverage (fun n => u n * (n j : ℂ))
        = a j * (A * s * resonanceIntegral 1 (s ^ 2)
            + (∑ i, (a i : ℂ) * B i) * resonanceIntegral 2 (s ^ 2))
          + (B j - a j * ∑ i, (a i : ℂ) * B i) * transverseResonance (s ^ 2) := by
  have hii : uIcc (-1 : ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
  have h0 : ∫ z in (-1 : ℝ)..1, g z = 2 * resonanceIntegral 1 (s ^ 2) := by
    rw [← integral_id_div_sub hs]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [hgx x (hii ▸ hx), pow_one]
  have h1 : ∫ z in (-1 : ℝ)..1, g z * z = 2 * s * resonanceIntegral 1 (s ^ 2) := by
    rw [← integral_sq_div_sub hs]
    refine intervalIntegral.integral_congr fun x hx => ?_
    simp only [hgx x (hii ▸ hx)]
    ring
  have h2 : ∫ z in (-1 : ℝ)..1, g z * (z : ℂ) ^ 2 = 2 * resonanceIntegral 2 (s ^ 2) := by
    rw [← integral_cube_div_sub hs]
    refine intervalIntegral.integral_congr fun x hx => ?_
    simp only [hgx x (hii ▸ hx)]
    ring
  have hgn : Continuous fun n : Space3 => g (n ⬝ᵥ a) :=
    hg.comp (continuous_id.dotProduct continuous_const)
  have hint : ∀ f : Space3 → ℂ, Continuous f → Integrable (fun n => g (n ⬝ᵥ a) * f n)
      (sphereMeasure 3) := fun f hf => integrable_sphereMeasure_of_continuous (hgn.mul hf)
  have m0 : ∫ n, g (n ⬝ᵥ a) ∂sphereMeasure 3 = 4 * π * resonanceIntegral 1 (s ^ 2) := by
    rw [integral_sphere_zonal_complex ha hg, h0]
    ring
  have m1 : ∀ i, ∫ n, g (n ⬝ᵥ a) * (n i : ℂ) ∂sphereMeasure 3
      = 4 * π * (a i * s * resonanceIntegral 1 (s ^ 2)) := fun i => by
    rw [integral_sphere_zonal_apply ha hg, h1]
    ring
  have m2 : ∀ i j, ∫ n, g (n ⬝ᵥ a) * ((n i : ℂ) * (n j : ℂ)) ∂sphereMeasure 3
      = 4 * π * (a i * a j * resonanceIntegral 2 (s ^ 2)
        + (((Pi.single i 1 : Space3) j : ℂ) - a i * a j) * transverseResonance (s ^ 2)) := by
    intro i j
    have h := integral_sphere_zonal_apply_mul ha hg i j
    simp only [Complex.ofReal_mul] at h
    rw [h]
    set d : ℂ := ((Pi.single i 1 : Space3) j : ℂ) - a i * a j with hd
    have e : ∀ z : ℝ, g z * ((a i * a j * z ^ 2
        + ((Pi.single i 1 : Space3) j - a i * a j) * ((1 - z ^ 2) / 2) : ℝ) : ℂ)
        = (a i * a j - d / 2) * (g z * (z : ℂ) ^ 2) + d / 2 * g z := fun z => by
      rw [hd]
      push_cast
      ring
    simp only [e]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, h0, h2, transverseResonance]
    · ring
    · exact Continuous.intervalIntegrable (continuous_const.mul
        (hg.mul (Complex.continuous_ofReal.pow 2))) _ _
    · exact Continuous.intervalIntegrable (continuous_const.mul hg) _ _
  have hsingle : ∀ j, ∑ i, B i * ((Pi.single i 1 : Space3) j : ℂ) = B j := fun j => by
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, Complex.ofReal_one, mul_one]
    · intro i _ hij
      rw [Pi.single_eq_of_ne (Ne.symm hij), Complex.ofReal_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  have hpi : (4 * π : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 pi_ne_zero)
  have avg : ∀ f : Space3 → ℂ, ∀ v : ℂ, ∫ n, f n ∂sphereMeasure 3 = 4 * π * v →
      sphereAverage f = v := by
    intro f v h
    rw [sphereAverage, h, Complex.real_smul]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  constructor
  · refine avg _ _ ?_
    have e : ∀ᵐ n ∂sphereMeasure 3, u n
        = A * g (n ⬝ᵥ a) + ∑ i, B i * (g (n ⬝ᵥ a) * (n i : ℂ)) :=
      (ae_dotProduct_self_eq_one (d := 3)).mono fun n hn => by
        rw [hu n hn, mul_add, Finset.mul_sum, mul_comm (g _) A]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
    have hA : Integrable (fun n => A * g (n ⬝ᵥ a)) (sphereMeasure 3) :=
      (integrable_sphereMeasure_of_continuous hgn).const_mul _
    have hB : ∀ i, Integrable (fun n => B i * (g (n ⬝ᵥ a) * (n i : ℂ))) (sphereMeasure 3) :=
      fun i => (hint _ (continuous_component i)).const_mul _
    rw [integral_congr_ae e, integral_add hA (integrable_finsetSum _ fun i _ => hB i),
      integral_finsetSum _ fun i _ => hB i]
    simp only [integral_const_mul, m0, m1, Fin.sum_univ_three]
    ring
  · intro j
    refine avg _ _ ?_
    have e : ∀ᵐ n ∂sphereMeasure 3, u n * (n j : ℂ)
        = A * (g (n ⬝ᵥ a) * (n j : ℂ))
          + ∑ i, B i * (g (n ⬝ᵥ a) * ((n i : ℂ) * (n j : ℂ))) :=
      (ae_dotProduct_self_eq_one (d := 3)).mono fun n hn => by
        rw [hu n hn]
        simp only [Fin.sum_univ_three]
        ring
    have hA : Integrable (fun n => A * (g (n ⬝ᵥ a) * (n j : ℂ))) (sphereMeasure 3) :=
      (hint _ (continuous_component j)).const_mul _
    have hB : ∀ i, Integrable (fun n => B i * (g (n ⬝ᵥ a) * ((n i : ℂ) * (n j : ℂ))))
        (sphereMeasure 3) := fun i =>
      (hint _ ((continuous_component i).mul (continuous_component j))).const_mul _
    rw [integral_congr_ae e, integral_add hA (integrable_finsetSum _ fun i _ => hB i),
      integral_finsetSum _ fun i _ => hB i]
    simp only [integral_const_mul, m1, m2]
    have h := hsingle j
    simp only [Fin.sum_univ_three] at h ⊢
    linear_combination (4 * π * transverseResonance (s ^ 2)) * h

/-- The equation of a mode off `[-1, 1]`, solved for the displacement. -/
private theorem mode_equation_iff (hs : ∀ x ∈ Icc (-1 : ℝ) 1, s ≠ x) (ha : a ⬝ᵥ a = 1)
    (hgx : ∀ x ∈ Icc (-1 : ℝ) 1, g x = x / (s - x)) (u K : Space3 → ℂ) :
    (∀ n : Space3, n ⬝ᵥ n = 1 → (s - (n ⬝ᵥ a : ℝ)) * u n = (n ⬝ᵥ a : ℝ) * K n)
      ↔ ∀ n : Space3, n ⬝ᵥ n = 1 → u n = g (n ⬝ᵥ a) * K n := by
  refine forall_congr' fun n => imp_congr_right fun hn => ?_
  have hm : n ⬝ᵥ a ∈ Icc (-1 : ℝ) 1 := dotProduct_mem_Icc_of_unit hn ha
  have h0 : s - (n ⬝ᵥ a : ℝ) ≠ 0 := sub_ne_zero.2 (hs _ hm)
  rw [hgx _ hm, div_mul_eq_mul_div, eq_div_iff h0, mul_comm (u n)]

private theorem sum_mul_self_eq_one (ha : a ⬝ᵥ a = 1) :
    (a 0 : ℂ) * a 0 + a 1 * a 1 + a 2 * a 2 = 1 := by
  have h := ha
  simp only [dotProduct, Fin.sum_univ_three] at h
  exact_mod_cast h

private theorem sq_mul_resonanceIntegral_one (hs : ∀ x ∈ Icc (-1 : ℝ) 1, s ≠ x) :
    s ^ 2 * resonanceIntegral 1 (s ^ 2) = 1 / 3 + resonanceIntegral 2 (s ^ 2) := by
  have h := mul_resonanceIntegral (sq_ne_sq_of_off_interval hs) 1
  norm_num at h
  exact h

end Moments

/-- A collisionless mode off `[-1, 1]` solves one of the two dispersion relations. -/
theorem IsCollisionlessMode.dispersion_relation {F₀ F₁ : ℝ} (hF : 1 + F₁ / 3 ≠ 0) {s : ℂ}
    (hs : ∀ x ∈ Icc (-1 : ℝ) 1, s ≠ x) {a : Space3} (ha : a ⬝ᵥ a = 1) {u : Space3 → ℂ}
    (h : IsCollisionlessMode (fun x => F₀ + F₁ * x) s a u) :
    (F₀ + s ^ 2 * (F₁ / (1 + F₁ / 3) : ℝ)) * resonanceIntegral 1 (s ^ 2) = 1
      ∨ F₁ * transverseResonance (s ^ 2) = 1 := by
  obtain ⟨g, hg, hgx⟩ := exists_continuous_modeFactor hs
  have hrec := sq_mul_resonanceIntegral_one hs
  set W := resonanceIntegral 1 (s ^ 2) with hW
  set I₂ := resonanceIntegral 2 (s ^ 2) with hI
  set T := transverseResonance (s ^ 2) with hT
  have hF' : (1 : ℂ) + F₁ / 3 ≠ 0 := by exact_mod_cast hF
  have hsum := sum_mul_self_eq_one ha
  set c := sphereAverage u with hc
  set d : Fin 3 → ℂ := fun i => sphereAverage fun m => u m * (m i : ℂ) with hd
  have hu : ∀ n : Space3, n ⬝ᵥ n = 1
      → u n = g (n ⬝ᵥ a) * (F₀ * c + ∑ i, (n i : ℂ) * (F₁ * d i)) := by
    refine (mode_equation_iff hs ha hgx u _).1 fun n hn => ?_
    rw [h.equation n hn, interaction_affine F₀ F₁ h.continuous, ← hc, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by
      simp only [hd]
      ring
  obtain ⟨hc', hd'⟩ := moments_mode hs ha hg hgx _ _ hu
  rw [← hc, ← hW] at hc'
  set q := ∑ i, (a i : ℂ) * d i with hq
  have hqF : ∑ i, (a i : ℂ) * (F₁ * d i) = F₁ * q := by
    rw [hq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hqF] at hc' hd'
  have hdj : ∀ j, d j = a j * (F₀ * c * s * W + F₁ * q * I₂) + (F₁ * d j - a j * (F₁ * q)) * T :=
    fun j => hd' j
  have hqq : q = F₀ * c * s * W + F₁ * q * I₂ := by
    have h3 : q = a 0 * d 0 + a 1 * d 1 + a 2 * d 2 := by rw [hq, Fin.sum_univ_three]
    linear_combination (norm := ring_nf) h3 + (a 0 : ℂ) * hdj 0 + (a 1 : ℂ) * hdj 1
      + (a 2 : ℂ) * hdj 2
      + (F₀ * c * s * W + F₁ * q * I₂ - F₁ * q * T) * hsum - (F₁ : ℂ) * T * h3
  have hsc : s * c = (1 + F₁ / 3) * q := by
    linear_combination s * hc' - hqq + (F₁ : ℂ) * q * hrec
  have hperp : ∀ j, d j - a j * q = F₁ * T * (d j - a j * q) := fun j => by
    linear_combination hdj j - (a j : ℂ) * hqq
  by_cases htr : ∃ j, d j - a j * q ≠ 0
  · obtain ⟨j, hj⟩ := htr
    refine Or.inr (mul_right_cancel₀ hj ?_)
    rw [one_mul]
    exact (hperp j).symm
  push Not at htr
  refine Or.inl ?_
  have hc0 : c ≠ 0 := by
    intro h0
    have hq0 : q = 0 := by
      rw [h0, mul_zero] at hsc
      exact (mul_eq_zero.1 hsc.symm).resolve_left hF'
    have hd0 : ∀ i, d i = 0 := fun i => by
      have := htr i
      rwa [hq0, mul_zero, sub_zero] at this
    obtain ⟨n, hn, hne⟩ := h.ne_zero
    refine hne ?_
    rw [hu n hn, h0]
    simp [hd0]
  have hqc : q = s * c / (1 + F₁ / 3) := by
    rw [hsc, mul_div_cancel_left₀ _ hF']
  refine mul_right_cancel₀ hc0 ?_
  rw [one_mul]
  conv_rhs => rw [hc', hqc]
  push_cast
  ring

/-- **Longitudinal waves**: a root of the longitudinal relation gives a collisionless mode. -/
theorem exists_isCollisionlessMode_of_longitudinal {F₀ F₁ : ℝ} (hF : 1 + F₁ / 3 ≠ 0) {s : ℂ}
    (hs : ∀ x ∈ Icc (-1 : ℝ) 1, s ≠ x) {a : Space3} (ha : a ⬝ᵥ a = 1)
    (hlong : (F₀ + s ^ 2 * (F₁ / (1 + F₁ / 3) : ℝ)) * resonanceIntegral 1 (s ^ 2) = 1) :
    ∃ u, IsCollisionlessMode (fun x => F₀ + F₁ * x) s a u := by
  obtain ⟨g, hg, hgx⟩ := exists_continuous_modeFactor hs
  have hrec := sq_mul_resonanceIntegral_one hs
  set W := resonanceIntegral 1 (s ^ 2) with hW
  set I₂ := resonanceIntegral 2 (s ^ 2) with hI
  have hF' : (1 : ℂ) + F₁ / 3 ≠ 0 := by exact_mod_cast hF
  have hsum := sum_mul_self_eq_one ha
  set t : ℂ := s / (1 + F₁ / 3) with ht
  have htF : t * (1 + F₁ / 3) = s := div_mul_cancel₀ s hF'
  have hlong' : W * (F₀ + s * (F₁ * t)) = 1 := by
    rw [← hlong, ht]
    push_cast
    ring
  set u : Space3 → ℂ := fun n => g (n ⬝ᵥ a) * (F₀ + ∑ i, (n i : ℂ) * (F₁ * t * a i)) with hu
  have huc : Continuous u :=
    (hg.comp (continuous_id.dotProduct continuous_const)).mul
      (continuous_const.add (continuous_finsetSum _ fun i _ =>
        (continuous_component i).mul continuous_const))
  obtain ⟨hc', hd'⟩ := moments_mode hs ha hg hgx (F₀ : ℂ) (fun i => F₁ * t * a i)
    (u := u) fun n _ => rfl
  have hq : ∑ i, (a i : ℂ) * (F₁ * t * a i) = F₁ * t := by
    simp only [Fin.sum_univ_three]
    linear_combination (F₁ : ℂ) * t * hsum
  rw [hq] at hc' hd'
  rw [← hW, hlong'] at hc'
  have hd : ∀ j, sphereAverage (fun n => u n * (n j : ℂ)) = a j * t := by
    intro j
    rw [hd' j, ← hW, ← hI]
    linear_combination (a j : ℂ) * s * hlong' - (a j : ℂ) * F₁ * t * hrec - (a j : ℂ) * htF
  refine ⟨u, huc, ?_, (mode_equation_iff hs ha hgx u _).2 fun n _ => ?_⟩
  · by_contra hcon
    push Not at hcon
    have h0 : sphereAverage u = sphereAverage fun _ : Space3 => (0 : ℂ) :=
      sphereAverage_congr hcon
    rw [hc', sphereAverage_const] at h0
    exact one_ne_zero h0
  · rw [interaction_affine F₀ F₁ huc, hc', mul_one]
    simp only [hd]
    simp only [hu]
    congr 2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **Transverse waves**: a root of `F₁ T(s²) = 1` gives a collisionless mode, whatever `F₀` is. -/
theorem exists_isCollisionlessMode_of_transverse {F₀ F₁ : ℝ} {s : ℂ}
    (hs : ∀ x ∈ Icc (-1 : ℝ) 1, s ≠ x) {a : Space3} (ha : a ⬝ᵥ a = 1)
    (htrans : F₁ * transverseResonance (s ^ 2) = 1) :
    ∃ u, IsCollisionlessMode (fun x => F₀ + F₁ * x) s a u := by
  obtain ⟨g, hg, hgx⟩ := exists_continuous_modeFactor hs
  set T := transverseResonance (s ^ 2) with hT
  obtain ⟨e, he2, -, -, -, horth⟩ := exists_rightHandedFrame a ha
  set b : Space3 := e 0 with hb
  have hbb : b ⬝ᵥ b = 1 := by simpa using horth 0 0
  have hab : a ⬝ᵥ b = 0 := by
    rw [← he2, hb]
    simpa using horth 2 0
  set u : Space3 → ℂ := fun n => g (n ⬝ᵥ a) * (0 + ∑ i, (n i : ℂ) * (b i : ℂ)) with hu
  have huc : Continuous u :=
    (hg.comp (continuous_id.dotProduct continuous_const)).mul
      (continuous_const.add (continuous_finsetSum _ fun i _ =>
        (continuous_component i).mul continuous_const))
  obtain ⟨hc', hd'⟩ := moments_mode hs ha hg hgx 0 (fun i => (b i : ℂ)) (u := u) fun n _ => rfl
  have hq : ∑ i, (a i : ℂ) * (b i : ℂ) = 0 := by
    simp only [dotProduct] at hab
    exact_mod_cast hab
  rw [hq] at hc' hd'
  have hc0 : sphereAverage u = 0 := by rw [hc', mul_zero, add_zero, mul_zero]
  have hd : ∀ j, sphereAverage (fun n => u n * (n j : ℂ)) = b j * T := fun j => by
    rw [hd' j, ← hT]
    ring
  refine ⟨u, huc, ?_, (mode_equation_iff hs ha hgx u _).2 fun n _ => ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [show b = 0 from funext hcon, zero_dotProduct] at hbb
      exact zero_ne_one hbb
    by_contra hcon
    push Not at hcon
    have h0 : sphereAverage (fun n => u n * (n j : ℂ))
        = sphereAverage fun _ : Space3 => (0 : ℂ) :=
      sphereAverage_congr fun n hn => by rw [hcon n hn, zero_mul]
    rw [hd, sphereAverage_const] at h0
    have hT0 : T ≠ 0 := right_ne_zero_of_mul_eq_one htrans
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hj) hT0 h0
  · rw [interaction_affine F₀ F₁ huc, hc0, mul_zero, zero_add]
    simp only [hd]
    simp only [hu, zero_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      linear_combination -(n i : ℂ) * (b i : ℂ) * htrans

/-- **The dispersion relations**: for `F = F₀ + F₁ x` with `F₁ ≠ -3` and a phase velocity `s`
outside `[-1, 1]`, there is a collisionless mode iff `s` solves the longitudinal relation
`(F₀ + s² F₁/(1 + F₁/3)) I(s²) = 1` or the transverse one `F₁ T(s²) = 1`. -/
theorem exists_isCollisionlessMode_iff {F₀ F₁ : ℝ} (hF : 1 + F₁ / 3 ≠ 0) {s : ℂ}
    (hs : ∀ x ∈ Icc (-1 : ℝ) 1, s ≠ x) {a : Space3} (ha : a ⬝ᵥ a = 1) :
    (∃ u, IsCollisionlessMode (fun x => F₀ + F₁ * x) s a u)
      ↔ (F₀ + s ^ 2 * (F₁ / (1 + F₁ / 3) : ℝ)) * resonanceIntegral 1 (s ^ 2) = 1
        ∨ F₁ * transverseResonance (s ^ 2) = 1 :=
  ⟨fun ⟨_, h⟩ => h.dispersion_relation hF hs ha, fun h => h.elim
    (exists_isCollisionlessMode_of_longitudinal hF hs ha)
    (exists_isCollisionlessMode_of_transverse hs ha)⟩

end PhysicsMath.CondensedMatter.FermiLiquids
