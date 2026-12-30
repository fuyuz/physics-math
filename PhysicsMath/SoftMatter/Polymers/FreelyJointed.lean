module

public import PhysicsMath.Mathematics.Langevin
public import PhysicsMath.Mathematics.SphereMoments
public import PhysicsMath.Mathematics.SphereZonal
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Gibbs
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Postulates
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The freely jointed chain

A polymer of `N` rigid links of length `ℓ`, joined by free hinges. A configuration is the list of
the directions `t i` of the links, `N` unit vectors, and the end-to-end vector is `R = ℓ ∑ t i`.
A force `F` pulls at the ends, with the energy `-F·R`. The chain pulls back although no
configuration has a lower internal energy than another: a stretched chain has fewer
configurations.

## Physical assumptions
- The principle of maximum entropy (`GrandCanonical/Postulates.lean`); the reference measure is
  the product of the surface measures of the unit spheres.
- The model is an **input**: rigid links, free hinges, no interaction between the links, and the
  energy `-F·R` of the force.

## Main definitions
- `chainMeasure`, `endToEnd`, `forceEnergy`
- `chainMean`: the mean value in the canonical state at the temperature `T` (with `k_B = 1`)
- `extension`: the mean of the component of `R` along the force

## Main results
- `isEquilibrium_chain`: the canonical density maximizes the entropy
- `chainPartitionFunction_eq`: `Z = (4π sinh x/x)^N` with `x = fℓ/T`
- `chainMean_endToEnd`: `⟨R⟩ = N ℓ (coth x - 1/x)` in the direction of the force
- `meanSquare_endToEnd`: `⟨R²⟩ = N ℓ²` without force
- `tendsto_extension_div_force`: **Hooke's law** with the spring constant `3T/(N ℓ²)`, which is
  proportional to the temperature
- `strictMono_extension`, `tendsto_extension_atTop`: the extension increases with the force and
  tends to `N ℓ`

## Not covered
Self-avoidance and Flory's exponent, interactions between the links, extensible links, the
ensemble with a fixed end-to-end vector, and dynamics.

## References
- H. M. James, E. Guth, *Theory of the elastic properties of rubber*, J. Chem. Phys. **11**, 455
  (1943)
-/

@[expose] public section

open Real MeasureTheory Set Matrix Filter
open PhysicsMath.Mathematics PhysicsMath.StatisticalMechanics.GrandCanonical
open scoped Topology

namespace PhysicsMath.SoftMatter.Polymers

variable {N : ℕ} {ℓ T : ℝ} {e : Space3}

/-- The reference measure of the configurations: every link direction is counted with the surface
measure of the unit sphere. -/
noncomputable def chainMeasure (N : ℕ) : Measure (Fin N → Space3) :=
  Measure.pi fun _ => sphereMeasure 3

/-- The end-to-end vector `R = ℓ ∑ t i`. -/
def endToEnd (ℓ : ℝ) (t : Fin N → Space3) : Space3 := ℓ • ∑ i, t i

/-- The energy `-F·R` of the force `F` at the ends. -/
def forceEnergy (ℓ : ℝ) (F : Space3) (t : Fin N → Space3) : ℝ := -(F ⬝ᵥ endToEnd ℓ t)

/-- The mean value of `A` in the canonical state of the chain at the temperature `T` under the
force `F`. -/
noncomputable def chainMean (N : ℕ) (ℓ T : ℝ) (F : Space3) (A : (Fin N → Space3) → ℝ) : ℝ :=
  expectation (chainMeasure N) (gibbsDensity (chainMeasure N) (forceEnergy ℓ F) T⁻¹) A

/-- The **extension**: the mean of the component of `R` along the direction `e` of the force
`f e`. -/
noncomputable def extension (N : ℕ) (ℓ T : ℝ) (e : Space3) (f : ℝ) : ℝ :=
  chainMean N ℓ T (f • e) fun t => e ⬝ᵥ endToEnd ℓ t

theorem endToEnd_dotProduct_self (ℓ : ℝ) (t : Fin N → Space3) :
    endToEnd ℓ t ⬝ᵥ endToEnd ℓ t = ℓ ^ 2 * ∑ i, ∑ j, t i ⬝ᵥ t j := by
  rw [endToEnd, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sum_dotProduct,
    ← mul_assoc, ← sq]
  simp only [dotProduct_sum]

/-- Almost every configuration consists of unit vectors. -/
theorem ae_dotProduct_self_chain (N : ℕ) : ∀ᵐ t ∂chainMeasure N, ∀ i, t i ⬝ᵥ t i = 1 :=
  Filter.eventually_all.2 fun i =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => sphereMeasure 3) (i := i)).eventually
      (ae_dotProduct_self_eq_one (d := 3))

theorem continuous_forceEnergy (ℓ : ℝ) (F : Space3) :
    Continuous (forceEnergy ℓ F : (Fin N → Space3) → ℝ) := by
  unfold forceEnergy endToEnd dotProduct
  simp only [Pi.smul_apply, Finset.sum_apply]
  fun_prop

/-- The canonical state exists for every force and every temperature. -/
theorem isGibbsIntegrable_forceEnergy (ℓ β : ℝ) (F : Space3) :
    IsGibbsIntegrable (chainMeasure N) (forceEnergy ℓ F) β := by
  have h := continuous_forceEnergy (N := N) ℓ F
  exact ⟨integrable_pi_sphereMeasure (by fun_prop), integrable_pi_sphereMeasure (by fun_prop)⟩

theorem neZero_chainMeasure (N : ℕ) : NeZero (chainMeasure N) := by
  refine ⟨Measure.measure_univ_ne_zero.1 ?_⟩
  rw [chainMeasure, Measure.pi_univ]
  exact Finset.prod_ne_zero_iff.2 fun _ _ => Measure.measure_univ_ne_zero.2 (NeZero.ne _)

/-- **The canonical density of the chain maximizes the entropy** at its mean energy. -/
theorem isEquilibrium_chain (ℓ β : ℝ) (F : Space3) :
    IsEquilibrium (chainMeasure N) (forceEnergy ℓ F)
      (expectation (chainMeasure N) (gibbsDensity (chainMeasure N) (forceEnergy ℓ F) β)
        (forceEnergy ℓ F))
      (gibbsDensity (chainMeasure N) (forceEnergy ℓ F) β) :=
  have := neZero_chainMeasure N
  isEquilibrium_gibbsDensity (isGibbsIntegrable_forceEnergy ℓ β F)

/-- The Boltzmann factor factorizes over the links. -/
private theorem exp_forceEnergy (ℓ T f : ℝ) (e : Space3) (t : Fin N → Space3) :
    exp (-T⁻¹ * forceEnergy ℓ (f • e) t) = ∏ i, exp (f * ℓ / T * (t i ⬝ᵥ e)) := by
  rw [← exp_sum, ← Finset.mul_sum, ← sum_dotProduct, forceEnergy, endToEnd, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm e]
  congr 1
  ring

private theorem statePartitionFunction_chain (he : e ⬝ᵥ e = 1) (f : ℝ) :
    statePartitionFunction (chainMeasure N) (forceEnergy ℓ (f • e)) T⁻¹
      = (2 * π * expMoment 0 (f * ℓ / T)) ^ N := by
  simp only [statePartitionFunction, exp_forceEnergy]
  rw [chainMeasure, integral_fintype_prod_eq_pow (ι := Fin N)
    (f := fun n : Space3 => exp (f * ℓ / T * (n ⬝ᵥ e))), integral_sphere_exp he, Fintype.card_fin]

/-- **The partition function** is `Z = (4π sinh x/x)^N` with `x = fℓ/T`, for `x ≠ 0`. -/
theorem chainPartitionFunction_eq (he : e ⬝ᵥ e = 1) {f : ℝ} (hx : f * ℓ / T ≠ 0) :
    statePartitionFunction (chainMeasure N) (forceEnergy ℓ (f • e)) T⁻¹
      = (4 * π * (sinh (f * ℓ / T) / (f * ℓ / T))) ^ N := by
  rw [statePartitionFunction_chain he, expMoment_zero_of_ne hx]
  ring

/-- The mean component of one link along `v`. -/
theorem chainMean_link (he : e ⬝ᵥ e = 1) (f : ℝ) (v : Space3) (i : Fin N) :
    chainMean N ℓ T (f • e) (fun t => t i ⬝ᵥ v) = langevin (f * ℓ / T) * (e ⬝ᵥ v) := by
  set x := f * ℓ / T with hx
  have hZ : (0 : ℝ) < 2 * π * expMoment 0 x := by
    have := expMoment_zero_pos x
    positivity
  have h1 : ∀ t : Fin N → Space3, (∏ j, exp (x * (t j ⬝ᵥ e))) * (t i ⬝ᵥ v)
      = ∏ j, exp (x * (t j ⬝ᵥ e)) * (if j = i then t j ⬝ᵥ v else 1) := fun t => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i fun j => t j ⬝ᵥ v]
    simp
  have h2 : ∫ t, (∏ j, exp (x * (t j ⬝ᵥ e))) * (t i ⬝ᵥ v) ∂chainMeasure N
      = (e ⬝ᵥ v) * (2 * π * expMoment 1 x) * (2 * π * expMoment 0 x) ^ (N - 1) := by
    simp only [h1]
    rw [chainMeasure, integral_fintype_prod_eq_prod (ι := Fin N)
      (f := fun j (n : Space3) => exp (x * (n ⬝ᵥ e)) * (if j = i then n ⬝ᵥ v else 1)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [ite_true, integral_sphere_exp_mul he]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => 2 * π * expMoment 0 x), Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    intro j hj
    simp only [Finset.ne_of_mem_erase hj, ite_false, mul_one, integral_sphere_exp he]
  have h3 : chainMean N ℓ T (f • e) (fun t => t i ⬝ᵥ v)
      = (∫ t, (∏ j, exp (x * (t j ⬝ᵥ e))) * (t i ⬝ᵥ v) ∂chainMeasure N)
        / (2 * π * expMoment 0 x) ^ N := by
    rw [chainMean, expectation, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [gibbsDensity, exp_forceEnergy, statePartitionFunction_chain he, ← hx]
    ring
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := i.pos; lia⟩
  rw [h3, h2, langevin_eq_div, show N - 1 = M by lia, show (2 * π * expMoment 0 x) ^ N
    = (2 * π * expMoment 0 x) ^ M * (2 * π * expMoment 0 x) by rw [hM, pow_succ]]
  have := (expMoment_zero_pos x).ne'
  field_simp

private theorem integrable_density_mul (ℓ β : ℝ) (F : Space3) {A : (Fin N → Space3) → ℝ}
    (hA : Continuous A) :
    Integrable (fun t => gibbsDensity (chainMeasure N) (forceEnergy ℓ F) β t * A t)
      (chainMeasure N) := by
  have := continuous_forceEnergy (N := N) ℓ F
  refine integrable_pi_sphereMeasure (Continuous.mul ?_ hA)
  unfold gibbsDensity
  fun_prop

private theorem chainMean_sum {κ : Type*} (s : Finset κ) (ℓ T : ℝ) (F : Space3)
    {A : κ → (Fin N → Space3) → ℝ} (hA : ∀ k, Continuous (A k)) :
    chainMean N ℓ T F (fun t => ∑ k ∈ s, A k t) = ∑ k ∈ s, chainMean N ℓ T F (A k) := by
  simp only [chainMean, expectation, Finset.mul_sum]
  exact integral_finsetSum _ fun k _ => integrable_density_mul _ _ _ (hA k)

private theorem chainMean_const_mul (ℓ T c : ℝ) (F : Space3) (A : (Fin N → Space3) → ℝ) :
    chainMean N ℓ T F (fun t => c * A t) = c * chainMean N ℓ T F A := by
  simp only [chainMean, expectation, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun t => by ring)

/-- **The mean end-to-end vector** is `N ℓ (coth x - 1/x)` in the direction of the force, with
`x = fℓ/T`. -/
theorem chainMean_endToEnd (he : e ⬝ᵥ e = 1) (f : ℝ) (v : Space3) :
    chainMean N ℓ T (f • e) (fun t => v ⬝ᵥ endToEnd ℓ t)
      = N * ℓ * langevin (f * ℓ / T) * (e ⬝ᵥ v) := by
  have h : (fun t : Fin N → Space3 => v ⬝ᵥ endToEnd ℓ t) = fun t => ℓ * ∑ i, t i ⬝ᵥ v := by
    funext t
    rw [endToEnd, dotProduct_smul, smul_eq_mul, dotProduct_comm, sum_dotProduct]
  rw [h, chainMean_const_mul, chainMean_sum]
  · simp only [chainMean_link he, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  · exact fun i => by unfold dotProduct; fun_prop

/-- The extension is `N ℓ (coth x - 1/x)` with `x = fℓ/T`. -/
theorem extension_eq (he : e ⬝ᵥ e = 1) (N : ℕ) (ℓ T f : ℝ) :
    extension N ℓ T e f = N * ℓ * langevin (f * ℓ / T) := by
  rw [extension, chainMean_endToEnd he, he, mul_one]

/-- Without force the links are independent and uniformly distributed, and the mean square of the
end-to-end vector is `N ℓ²`: the size of the coil grows like `√N`. -/
theorem meanSquare_endToEnd (N : ℕ) (ℓ T : ℝ) :
    chainMean N ℓ T 0 (fun t => endToEnd ℓ t ⬝ᵥ endToEnd ℓ t) = N * ℓ ^ 2 := by
  have he : (![0, 0, 1] : Space3) ⬝ᵥ ![0, 0, 1] = 1 := by simp [dotProduct, Fin.sum_univ_three]
  have hF : (0 : Space3) = (0 : ℝ) • ![0, 0, 1] := (zero_smul ℝ _).symm
  have h4 : ∫ _ : Space3, (1 : ℝ) ∂sphereMeasure 3 = 4 * π := by
    rw [integral_const, sphereMeasure_three_real_univ, smul_eq_mul, mul_one]
  have hvec : ∀ a : Fin 3, ∫ n : Space3, n a ∂sphereMeasure 3 = 0 := fun a => by
    have h := integral_sphere_exp_mul he 0 (Pi.single a 1)
    simpa [expMoment] using h
  -- at zero force the density is constant
  have hρ : ∀ A : (Fin N → Space3) → ℝ,
      chainMean N ℓ T 0 A = (∫ t, A t ∂chainMeasure N) / (4 * π) ^ N := by
    intro A
    rw [chainMean, expectation, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have h0 : forceEnergy ℓ 0 = fun _ : Fin N → Space3 => (0 : ℝ) := by
      funext t
      simp [forceEnergy]
    have hZ : statePartitionFunction (chainMeasure N) (forceEnergy ℓ 0) T⁻¹ = (4 * π) ^ N := by
      rw [hF, statePartitionFunction_chain he, zero_mul, zero_div]
      norm_num [expMoment]
      ring
    simp only [gibbsDensity, hZ]
    simp [h0, div_eq_inv_mul]
  have hpair : ∀ i j : Fin N, chainMean N ℓ T 0 (fun t => t i ⬝ᵥ t j)
      = if i = j then 1 else 0 := by
    intro i j
    rw [hρ]
    split_ifs with h
    · subst h
      have h1 : ∀ᵐ t ∂chainMeasure N, t i ⬝ᵥ t i = 1 :=
        (ae_dotProduct_self_chain N).mono fun _ ht => ht i
      rw [integral_congr_ae (g := fun _ => (1 : ℝ)) h1,
        show (fun _ : Fin N → Space3 => (1 : ℝ)) = fun t => ∏ _ : Fin N, (1 : ℝ) by simp,
        chainMeasure, integral_fintype_prod_eq_pow (ι := Fin N) (f := fun _ : Space3 => (1 : ℝ)),
        h4, Fintype.card_fin, div_self (by positivity)]
    · have h1 : ∀ a : Fin 3, ∫ t, t i a * t j a ∂chainMeasure N = 0 := by
        intro a
        have h2 : ∀ t : Fin N → Space3, t i a * t j a
            = ∏ k, (if k = i then t k a else 1) * (if k = j then t k a else 1) := fun t => by
          rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i fun k => t k a,
            Finset.prod_ite_eq' Finset.univ j fun k => t k a]
          simp
        simp only [h2]
        rw [chainMeasure, integral_fintype_prod_eq_prod (ι := Fin N)
          (f := fun k (n : Space3) => (if k = i then n a else 1) * (if k = j then n a else 1))]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp only [ite_true, ite_eq_right h, mul_one, hvec]
      have hi : ∀ a : Fin 3, Integrable (fun t : Fin N → Space3 => t i a * t j a)
          (chainMeasure N) := fun a => integrable_pi_sphereMeasure (by fun_prop)
      simp only [dotProduct]
      rw [integral_finsetSum _ fun a _ => hi a]
      simp [h1]
  have hc : ∀ i j : Fin N, Continuous fun t : Fin N → Space3 => t i ⬝ᵥ t j := fun i j => by
    unfold dotProduct; fun_prop
  simp only [endToEnd_dotProduct_self]
  rw [chainMean_const_mul, chainMean_sum _ _ _ _ fun i => continuous_finsetSum _ fun j _ =>
    hc i j]
  simp only [chainMean_sum _ _ _ _ (hc _), hpair, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- **The extension increases with the force.** -/
theorem strictMono_extension (he : e ⬝ᵥ e = 1) (hN : 0 < N) (hℓ : 0 < ℓ) (hT : 0 < T) :
    StrictMono (extension N ℓ T e) := by
  intro f g h
  rw [extension_eq he, extension_eq he]
  refine mul_lt_mul_of_pos_left (strictMono_langevin ?_) (by positivity)
  gcongr

/-- For large forces the extension tends to the contour length `N ℓ`. -/
theorem tendsto_extension_atTop (he : e ⬝ᵥ e = 1) (N : ℕ) (hℓ : 0 < ℓ) (hT : 0 < T) :
    Tendsto (extension N ℓ T e) atTop (𝓝 (N * ℓ)) := by
  have h : Tendsto (fun f => f * ℓ / T) atTop atTop :=
    (tendsto_id.atTop_mul_const hℓ).atTop_div_const hT
  have := (tendsto_langevin_atTop.comp h).const_mul (N * ℓ : ℝ)
  rw [mul_one] at this
  exact this.congr fun f => (extension_eq he N ℓ T f).symm

/-- **Hooke's law for small forces**: the extension per force tends to `N ℓ²/(3T)`, that is, the
spring constant is `3T/(N ℓ²)` and grows with the temperature. -/
theorem tendsto_extension_div_force (he : e ⬝ᵥ e = 1) (N : ℕ) (ℓ T : ℝ) :
    Tendsto (fun f => extension N ℓ T e f / f) (𝓝[≠] 0) (𝓝 (N * ℓ ^ 2 / (3 * T))) := by
  have h : HasDerivAt (fun f => N * ℓ * langevin (f * ℓ / T)) (N * ℓ * (1 / 3 * (ℓ / T))) 0 := by
    have h1 : HasDerivAt (fun f : ℝ => f * ℓ / T) (ℓ / T) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ℓ).div_const T
    have h2 : HasDerivAt langevin (1 / 3) (0 * ℓ / T) := by
      simpa using hasDerivAt_langevin_zero
    exact (h2.comp 0 h1).const_mul _
  have h3 := h.tendsto_slope_zero
  have hval : (N : ℝ) * ℓ * (1 / 3 * (ℓ / T)) = N * ℓ ^ 2 / (3 * T) := by ring
  rw [hval] at h3
  refine h3.congr fun f => ?_
  rw [extension_eq he, zero_add, zero_mul, zero_div, langevin_zero, mul_zero, sub_zero,
    smul_eq_mul, inv_mul_eq_div]

end PhysicsMath.SoftMatter.Polymers
