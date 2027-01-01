module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import PhysicsMath.Mathematics.LegendreGenerating
public import PhysicsMath.Mathematics.SphereHarmonicExpansion

/-!
# Deformations of the Fermi surface and Pomeranchuk's conditions

Landau's theory describes the low states of an interacting Fermi liquid by a few excitations near
a Fermi surface, with an interaction between them that depends on the angle of their momenta.
Displace the Fermi surface by the energy `u(n)` in the direction `n`. To second order the change of
`E - μN` is

`(N₀/2) [⟨u²⟩ + ⟨⟨F(n·n') u(n) u(n')⟩⟩]`,

with averages over the sphere, the density of states `N₀` at the Fermi surface, and
`F(x) = ∑ F_l P_l(x)`. The theorem of Funk and Hecke diagonalizes the form: a spherical harmonic
of degree `l` is an eigendeformation with the factor `1 + F_l/(2l+1)`. The Fermi surface is stable
against every deformation iff `F_l > -(2l+1)` for all `l` (**Pomeranchuk's conditions**).

## Physical assumptions
- **Landau's functional of the energy**, an input: `E - μN` is stationary at the Fermi surface, and
  its second order is `∑ (ε_p - μ) δn_p + (1/2) ∑∑ f(p, p') δn_p δn_p'`. For a surface displaced
  by `u(n)` the first term is `(N₀/2) ⟨u²⟩` and the second one is the term with `F = N₀ f`, which
  gives `fermiForm`.
- `u` and `F` are the parts that are symmetric in the spin, with the parameters `F_lˢ`, or the
  antisymmetric ones, with `F_lᵃ`: the form is the same.
- The parameters are absolutely summable, `∑ |F_l| < ∞`; all finite sets of parameters are.

## Main definitions
- `sphereAverage g`, `interaction F u`, `legendreKernel c`
- `fermiForm F u`, `deformationEnergy N₀ c u`

## Main results
- `interaction_sphericalHarmonic`: `F` acts on the degree `l` by the factor `F_l/(2l+1)`
- `fermiForm_sphericalHarmonic`
- `integral_mul_interaction_comm`: the interaction is a symmetric operator
- `mul_average_sq_le_fermiForm`: a lower bound for every continuous deformation
- `pomeranchuk`: **the form is positive for every continuous `u ≠ 0` iff `F_l > -(2l+1)`**
- `exists_deformationEnergy_neg`: if a condition is violated, a harmonic lowers the energy

## Not covered
Deformations that are only square integrable, kernels whose coefficients are not summable, terms of
higher order in `u` (and therefore what the liquid does after an instability).

## References
- L. D. Landau, *The theory of a Fermi liquid*, Sov. Phys. JETP **3**, 920 (1957)
- I. Ia. Pomeranchuk, *On the stability of a Fermi liquid*, Sov. Phys. JETP **8**, 361 (1958)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.FermiLiquids

open Real MeasureTheory Set Matrix Filter
open PhysicsMath.Mathematics
open scoped Real Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The average `⟨g⟩ = (1/4π) ∫ g(n) dn` over the directions. -/
noncomputable def sphereAverage (g : Space3 → E) : E := (4 * π)⁻¹ • ∫ n, g n ∂sphereMeasure 3

/-- The interaction of a deformation `u` with the direction `n`: `⟨F(n·n') u(n')⟩` over `n'`. -/
noncomputable def interaction (F : ℝ → ℝ) (u : Space3 → E) (n : Space3) : E :=
  sphereAverage fun n' => F (n ⬝ᵥ n') • u n'

/-- `F(x) = ∑ F_l P_l(x)`, the interaction with the **Landau parameters** `F_l`. -/
noncomputable def legendreKernel (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑' l, c l * (legendrePoly l).eval x

/-- The quadratic form `⟨u²⟩ + ⟨⟨F(n·n') u(n) u(n')⟩⟩` of a deformation of the Fermi surface. -/
noncomputable def fermiForm (F : ℝ → ℝ) (u : Space3 → ℝ) : ℝ :=
  sphereAverage fun n => u n * (u n + interaction F u n)

/-- The change `(N₀/2) [⟨u²⟩ + ⟨⟨F u u⟩⟩]` of `E - μN` under a deformation of the Fermi surface,
for the density of states `N₀`. -/
noncomputable def deformationEnergy (N₀ : ℝ) (c : ℕ → ℝ) (u : Space3 → ℝ) : ℝ :=
  N₀ / 2 * fermiForm (legendreKernel c) u

/-! ### Averages -/

theorem sphereAverage_congr {g h : Space3 → E} (e : ∀ n : Space3, n ⬝ᵥ n = 1 → g n = h n) :
    sphereAverage g = sphereAverage h := by
  rw [sphereAverage, sphereAverage]
  congr 1
  exact integral_congr_ae ((ae_dotProduct_self_eq_one (d := 3)).mono fun n hn => e n hn)

theorem sphereAverage_const [CompleteSpace E] (v : E) : sphereAverage (fun _ => v) = v := by
  have h : (sphereMeasure 3).real univ = 4 * π := by
    rw [measureReal_def, sphereMeasure_three_univ, ENNReal.toReal_ofReal (by positivity)]
  rw [sphereAverage, integral_const, h, inv_smul_smul₀ (by positivity)]

theorem sphereAverage_nonneg {g : Space3 → ℝ} (h : ∀ n, 0 ≤ g n) : 0 ≤ sphereAverage g :=
  mul_nonneg (by positivity) (integral_nonneg h)

/-- A continuous function that does not vanish on the sphere has a positive mean square. -/
theorem sphereAverage_sq_pos {u : Space3 → ℝ} (hu : Continuous u)
    (h : ∃ n : Space3, n ⬝ᵥ n = 1 ∧ u n ≠ 0) : 0 < sphereAverage fun n => u n ^ 2 := by
  obtain ⟨n, hn, h0⟩ := h
  refine mul_pos (by positivity) (lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _)
    fun e => h0 ?_)
  have hae := (integral_eq_zero_iff_of_nonneg (fun m => sq_nonneg (u m))
    (integrable_sphereMeasure_of_continuous (d := 3) (hu.pow 2))).1 e.symm
  exact mem_of_ae_sphereMeasure (S := {m | u m = 0}) (isClosed_eq hu continuous_const)
    (hae.mono fun m hm => pow_eq_zero_iff two_ne_zero |>.1 hm) hn

/-! ### The interaction -/

/-- A kernel on `[-1, 1]` may be replaced by a continuous function on the line. -/
theorem exists_continuous_interaction_eq {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-1) 1)) :
    ∃ G : ℝ → ℝ, Continuous G ∧ EqOn G F (Icc (-1) 1) ∧
      ∀ (u : Space3 → E) (n : Space3), n ⬝ᵥ n = 1 → interaction F u n = interaction G u n := by
  have h1 : (-1 : ℝ) ≤ 1 := by norm_num
  refine ⟨IccExtend h1 ((Icc (-1) 1).domRestrict F), hF.domRestrict.Icc_extend',
    fun x hx => IccExtend_of_mem _ _ hx, fun u n hn => sphereAverage_congr fun m hm => ?_⟩
  rw [IccExtend_of_mem h1 _ (show n ⬝ᵥ m ∈ Icc (-1 : ℝ) 1 from dotProduct_mem_Icc_of_unit hn hm)]
  rfl

theorem integrable_interaction_integrand {G : ℝ → ℝ} (hG : Continuous G) {u : Space3 → E}
    (hu : Continuous u) (n : Space3) :
    Integrable (fun m => G (n ⬝ᵥ m) • u m) (sphereMeasure 3) :=
  integrable_sphereMeasure_of_continuous
    ((hG.comp (continuous_const.dotProduct continuous_id)).smul hu)

theorem continuous_interaction {G : ℝ → ℝ} (hG : Continuous G) {u : Space3 → E}
    (hu : Continuous u) : Continuous (interaction G u) := by
  have hc : Continuous fun p : Space3 × Space3 => G (p.1 ⬝ᵥ p.2) • u p.2 :=
    (hG.comp (continuous_fst.dotProduct continuous_snd)).smul (hu.comp continuous_snd)
  refine continuous_iff_continuousAt.2 fun n => ?_
  exact (continuousAt_integral_sphereMeasure (d := 3) (U := univ) isOpen_univ hc.continuousOn
    (x₀ := n) fun _ _ => mem_univ _).const_smul _

/-- The interaction is a symmetric operator. -/
theorem integral_mul_interaction_comm {G : ℝ → ℝ} (hG : Continuous G) {f g : Space3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ∫ n, f n * interaction G g n ∂sphereMeasure 3
      = ∫ n, g n * interaction G f n ∂sphereMeasure 3 := by
  have hint : Integrable (Function.uncurry fun n m : Space3 => f n * (G (n ⬝ᵥ m) * g m))
      ((sphereMeasure 3).prod (sphereMeasure 3)) := by
    have hcont : Continuous fun p : Space3 × Space3 => f p.1 * (G (p.1 ⬝ᵥ p.2) * g p.2) :=
      (hf.comp continuous_fst).mul
        ((hG.comp (continuous_fst.dotProduct continuous_snd)).mul (hg.comp continuous_snd))
    have hS := isCompact_setOf_dotProduct_self_eq_one (d := 3)
    have h := hcont.continuousOn.integrableOn_compact
      (μ := (sphereMeasure 3).prod (sphereMeasure 3)) (hS.prod hS)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem] at h
    have h1 := ae_dotProduct_self_eq_one (d := 3)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_snd.ae h1] with p hp1 hp2 using ⟨hp1, hp2⟩
  have e : ∀ f g : Space3 → ℝ, ∫ n, f n * interaction G g n ∂sphereMeasure 3
      = (4 * π)⁻¹ * ∫ n, ∫ m, f n * (G (n ⬝ᵥ m) * g m) ∂sphereMeasure 3 ∂sphereMeasure 3 := by
    intro f g
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun n => ?_)
    simp only [interaction, sphereAverage, smul_eq_mul]
    rw [integral_const_mul]
    ring
  rw [e, e, integral_integral_swap hint]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun n => integral_congr_ae (ae_of_all _ fun m => ?_))
  dsimp only
  rw [dotProduct_comm m n]
  ring

/-- The interaction commutes with continuous linear maps of the values, for example with taking
real and imaginary parts. -/
theorem interaction_comp_continuousLinearMap {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [CompleteSpace E] [CompleteSpace E'] (L : E →L[ℝ] E') {G : ℝ → ℝ}
    (hG : Continuous G) {u : Space3 → E} (hu : Continuous u) (n : Space3) :
    interaction G (fun m => L (u m)) n = L (interaction G u n) := by
  rw [interaction, interaction, sphereAverage, sphereAverage, map_smul,
    ← L.integral_comp_comm (integrable_interaction_integrand hG hu n)]
  simp only [map_smul]

theorem continuous_legendreKernel_on {c : ℕ → ℝ} (hc : Summable fun l => |c l|) :
    ContinuousOn (legendreKernel c) (Icc (-1) 1) :=
  continuousOn_tsum (fun l => (continuous_const.mul (Polynomial.continuous _)).continuousOn) hc
    fun l x hx => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_eval_legendrePoly_le_one (abs_le.2 hx) l)

/-- `∫ F P_l = 2 F_l/(2l + 1)`. -/
theorem integral_legendreKernel_mul {c : ℕ → ℝ} (hc : Summable fun l => |c l|) (l : ℕ) :
    ∫ x in (-1 : ℝ)..1, legendreKernel c x * (legendrePoly l).eval x = c l * (2 / (2 * l + 1)) := by
  have hb : ∀ (m : ℕ), ∀ x ∈ uIoc (-1 : ℝ) 1,
      ‖c m * (legendrePoly m).eval x * (legendrePoly l).eval x‖ ≤ |c m| := by
    intro m x hx
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hx' : |x| ≤ 1 := abs_le.2 ⟨hx.1.le, hx.2⟩
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (by positivity) (abs_eval_legendrePoly_le_one hx' l)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (abs_eval_legendrePoly_le_one hx' m))
  have hcont : ∀ m : ℕ, Continuous fun x : ℝ =>
      c m * (legendrePoly m).eval x * (legendrePoly l).eval x := fun m =>
    (continuous_const.mul (legendrePoly m).continuous).mul (legendrePoly l).continuous
  have h : HasSum (fun m => ∫ x in (-1 : ℝ)..1,
        c m * (legendrePoly m).eval x * (legendrePoly l).eval x)
      (∫ x in (-1 : ℝ)..1, legendreKernel c x * (legendrePoly l).eval x) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun m x => c m * (legendrePoly m).eval x * (legendrePoly l).eval x)
      (f := fun x => legendreKernel c x * (legendrePoly l).eval x) (fun m _ => |c m|)
      (fun m => (hcont m).aestronglyMeasurable) (fun m => ae_of_all _ (hb m))
      (ae_of_all _ fun _ _ => hc) intervalIntegrable_const
      (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hs : Summable fun m => c m * (legendrePoly m).eval x := by
      refine Summable.of_norm_bounded hc fun m => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_eval_legendrePoly_le_one (abs_le.2 ⟨hx.1.le, hx.2⟩) m)
    exact hs.hasSum.mul_right ((legendrePoly l).eval x)
  have e : ∀ m, ∫ x in (-1 : ℝ)..1, c m * (legendrePoly m).eval x * (legendrePoly l).eval x
      = if m = l then c l * (2 / (2 * l + 1)) else 0 := by
    intro m
    simp only [mul_assoc]
    rw [intervalIntegral.integral_const_mul, integral_legendrePoly_mul]
    split_ifs with hm
    · rw [hm]
    · rw [mul_zero]
  rw [funext e] at h
  exact h.unique (hasSum_ite_eq l _)

/-- **The interaction acts on the spherical harmonics of degree `l` by the factor
`F_l/(2l + 1)`.** -/
theorem interaction_sphericalHarmonic {c : ℕ → ℝ} (hc : Summable fun l => |c l|) {l : ℕ}
    {v : Space3 → ℝ} (hv : IsSphericalHarmonic l v) {n : Space3} (hn : n ⬝ᵥ n = 1) :
    interaction (legendreKernel c) v n = c l / (2 * l + 1) * v n := by
  rw [interaction, sphereAverage]
  simp only [smul_eq_mul, dotProduct_comm n]
  rw [hv.funk_hecke hn (continuous_legendreKernel_on hc), integral_legendreKernel_mul hc]
  have := pi_pos
  field_simp
  ring

/-! ### The form -/

theorem fermiForm_congr {F : ℝ → ℝ} {u v : Space3 → ℝ}
    (e : ∀ n : Space3, n ⬝ᵥ n = 1 → u n = v n) : fermiForm F u = fermiForm F v := by
  refine sphereAverage_congr fun n hn => ?_
  have h : interaction F u n = interaction F v n :=
    sphereAverage_congr fun m hm => by rw [e m hm]
  rw [e n hn, h]

/-- The form of a finite sum of harmonics of different degrees is diagonal. -/
theorem fermiForm_sum {c : ℕ → ℝ} (hc : Summable fun l => |c l|) (s : Finset ℕ)
    {v : ℕ → Space3 → ℝ} (hv : ∀ l, IsSphericalHarmonic l (v l)) :
    fermiForm (legendreKernel c) (fun n => ∑ l ∈ s, v l n)
        = ∑ l ∈ s, (1 + c l / (2 * l + 1)) * sphereAverage (fun n => v l n ^ 2) ∧
      sphereAverage (fun n => (∑ l ∈ s, v l n) ^ 2)
        = ∑ l ∈ s, sphereAverage fun n => v l n ^ 2 := by
  obtain ⟨G, hG, hGF, hK⟩ := exists_continuous_interaction_eq (E := ℝ)
    (continuous_legendreKernel_on hc)
  have hint : ∀ l m, Integrable (fun n => v l n * v m n) (sphereMeasure 3) := fun l m =>
    integrable_sphereMeasure_of_continuous ((hv l).continuous.mul (hv m).continuous)
  have key : ∀ a : ℕ → ℝ, sphereAverage (fun n => (∑ l ∈ s, v l n) * ∑ m ∈ s, a m * v m n)
      = ∑ l ∈ s, a l * sphereAverage (fun n => v l n ^ 2) := by
    intro a
    have e : ∀ n : Space3, (∑ l ∈ s, v l n) * ∑ m ∈ s, a m * v m n
        = ∑ l ∈ s, ∑ m ∈ s, a m * (v l n * v m n) := fun n => by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
    have diag : ∀ l ∈ s, ∫ n, ∑ m ∈ s, a m * (v l n * v m n) ∂sphereMeasure 3
        = a l * ∫ n, v l n ^ 2 ∂sphereMeasure 3 := by
      intro l hl
      rw [integral_finsetSum _ fun m _ => (hint l m).const_mul (a m), Finset.sum_eq_single l]
      · rw [integral_const_mul]
        simp only [sq]
      · intro m _ hml
        rw [integral_const_mul, (hv l).integral_mul_eq_zero (hv m) (Ne.symm hml), mul_zero]
      · exact fun h => absurd hl h
    simp only [sphereAverage, e, smul_eq_mul]
    rw [integral_finsetSum, Finset.sum_congr rfl diag, Finset.mul_sum]
    · exact Finset.sum_congr rfl fun l _ => by ring
    · exact fun l _ => integrable_finsetSum _ fun m _ => (hint l m).const_mul (a m)
  have hsum : ∀ n : Space3, n ⬝ᵥ n = 1 →
      interaction (legendreKernel c) (fun n => ∑ l ∈ s, v l n) n
        = ∑ l ∈ s, c l / (2 * l + 1) * v l n := by
    intro n hn
    have h1 : ∀ l, interaction G (v l) n = c l / (2 * l + 1) * v l n := fun l => by
      rw [← hK _ _ hn, interaction_sphericalHarmonic hc (hv l) hn]
    rw [hK _ _ hn, ← Finset.sum_congr rfl fun l _ => h1 l]
    simp only [interaction, sphereAverage, Finset.smul_sum]
    rw [integral_finsetSum _ fun l _ => integrable_interaction_integrand hG (hv l).continuous n,
      Finset.smul_sum]
  constructor
  · rw [fermiForm, ← key]
    refine sphereAverage_congr fun n hn => ?_
    rw [hsum n hn, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  · have h := key fun _ => 1
    simp only [one_mul] at h
    rw [← h]
    simp only [sq]

/-- **A deformation of degree `l` costs the energy of the free gas times `1 + F_l/(2l + 1)`.** -/
theorem fermiForm_sphericalHarmonic {c : ℕ → ℝ} (hc : Summable fun l => |c l|) {l : ℕ}
    {v : Space3 → ℝ} (hv : IsSphericalHarmonic l v) :
    fermiForm (legendreKernel c) v
      = (1 + c l / (2 * l + 1)) * sphereAverage (fun n => v n ^ 2) := by
  have e : fermiForm (legendreKernel c) v
      = sphereAverage fun n => (1 + c l / (2 * l + 1)) * v n ^ 2 :=
    sphereAverage_congr fun n hn => by
      rw [interaction_sphericalHarmonic hc hv hn]
      ring
  rw [e, sphereAverage, sphereAverage, integral_const_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Uniform approximation on the sphere passes to the form and to the mean square. -/
private theorem tendsto_fermiForm {G : ℝ → ℝ} (hG : Continuous G) {u : Space3 → ℝ}
    (hu : Continuous u) {w : ℕ → Space3 → ℝ} (hw : ∀ k, Continuous (w k))
    (h : ∀ k (n : Space3), n ⬝ᵥ n = 1 → |u n - w k n| ≤ 1 / (k + 1)) :
    Tendsto (fun k => fermiForm G (w k)) atTop (𝓝 (fermiForm G u)) ∧
      Tendsto (fun k => sphereAverage fun n => w k n ^ 2) atTop
        (𝓝 (sphereAverage fun n => u n ^ 2)) := by
  obtain ⟨M, hM⟩ := (isCompact_setOf_dotProduct_self_eq_one (d := 3)).exists_bound_of_continuousOn
    hu.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hG.continuousOn
  have hM0 : 0 ≤ M :=
    (norm_nonneg _).trans (hM ![1, 0, 0] (by simp [dotProduct, Fin.sum_univ_three]))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by norm_num))
  have hwM : ∀ k (n : Space3), n ⬝ᵥ n = 1 → ‖w k n‖ ≤ M + 1 := by
    intro k n hn
    have h1 : |u n| ≤ M := hM n hn
    have h2 : (1 : ℝ) / (k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have h3 := abs_sub_abs_le_abs_sub (w k n) (u n)
    rw [abs_sub_comm] at h3
    rw [Real.norm_eq_abs]
    linarith [h k n hn]
  have hlim : ∀ n : Space3, n ⬝ᵥ n = 1 → Tendsto (fun k => w k n) atTop (𝓝 (u n)) := by
    intro n hn
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact h k n hn
  have dom : ∀ (f : ℕ → Space3 → ℝ) (g : Space3 → ℝ) (C : ℝ), (∀ k, Continuous (f k)) →
      (∀ k (n : Space3), n ⬝ᵥ n = 1 → ‖f k n‖ ≤ C) →
      (∀ n : Space3, n ⬝ᵥ n = 1 → Tendsto (fun k => f k n) atTop (𝓝 (g n))) →
      Tendsto (fun k => sphereAverage (f k)) atTop (𝓝 (sphereAverage g)) := by
    intro f g C hf hC hfg
    refine Tendsto.const_smul ?_ _
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun k => (hf k).aestronglyMeasurable)
      (integrable_sphereMeasure_of_continuous continuous_const)
      (fun k => (ae_dotProduct_self_eq_one (d := 3)).mono fun n hn => hC k n hn)
      ((ae_dotProduct_self_eq_one (d := 3)).mono fun n hn => hfg n hn)
  have hker : ∀ k (n m : Space3), n ⬝ᵥ n = 1 → m ⬝ᵥ m = 1 →
      ‖G (n ⬝ᵥ m) • w k m‖ ≤ B * (M + 1) := by
    intro k n m hn hm
    rw [norm_smul]
    exact mul_le_mul (hB _ (dotProduct_mem_Icc_of_unit hn hm)) (hwM k m hm) (norm_nonneg _) hB0
  have hK : ∀ n : Space3, n ⬝ᵥ n = 1 →
      Tendsto (fun k => interaction G (w k) n) atTop (𝓝 (interaction G u n)) := fun n hn =>
    dom _ _ _ (fun k => (hG.comp (continuous_const.dotProduct continuous_id)).smul (hw k))
      (fun k m hm => hker k n m hn hm) fun m hm => (hlim m hm).const_smul _
  have hKb : ∀ k (n : Space3), n ⬝ᵥ n = 1 → ‖interaction G (w k) n‖ ≤ B * (M + 1) := by
    intro k n hn
    have hb : ‖∫ m, G (n ⬝ᵥ m) • w k m ∂sphereMeasure 3‖
        ≤ ∫ _ : Space3, B * (M + 1) ∂sphereMeasure 3 :=
      norm_integral_le_of_norm_le (integrable_sphereMeasure_of_continuous continuous_const)
        ((ae_dotProduct_self_eq_one (d := 3)).mono fun m hm => hker k n m hn hm)
    have hc := sphereAverage_const (E := ℝ) (B * (M + 1))
    rw [sphereAverage, smul_eq_mul] at hc
    rw [interaction, sphereAverage, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq hc
  constructor
  · refine dom _ _ ((M + 1) * (M + 1 + B * (M + 1)))
      (fun k => (hw k).mul ((hw k).add (continuous_interaction hG (hw k))))
      (fun k n hn => ?_) fun n hn => (hlim n hn).mul ((hlim n hn).add (hK n hn))
    rw [norm_mul]
    exact mul_le_mul (hwM k n hn) ((norm_add_le _ _).trans (add_le_add (hwM k n hn) (hKb k n hn)))
      (norm_nonneg _) (by positivity)
  · refine dom _ _ ((M + 1) ^ 2) (fun k => (hw k).pow 2) (fun k n hn => ?_)
      fun n hn => (hlim n hn).pow 2
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hwM k n hn) 2

/-- **The lower bound**: if every factor `1 + F_l/(2l + 1)` is at least `δ`, then the form is at
least `δ ⟨u²⟩` for every continuous deformation. -/
theorem mul_average_sq_le_fermiForm {c : ℕ → ℝ} (hc : Summable fun l => |c l|) {δ : ℝ}
    (hδ : ∀ l : ℕ, δ ≤ 1 + c l / (2 * l + 1)) {u : Space3 → ℝ} (hu : Continuous u) :
    δ * (sphereAverage fun n => u n ^ 2) ≤ fermiForm (legendreKernel c) u := by
  obtain ⟨G, hG, -, hK⟩ := exists_continuous_interaction_eq (E := ℝ)
    (continuous_legendreKernel_on hc)
  have hGform : ∀ v : Space3 → ℝ, fermiForm (legendreKernel c) v = fermiForm G v := fun v =>
    sphereAverage_congr fun n hn => by rw [hK v n hn]
  choose P hP using fun k : ℕ => exists_polynomial_near_on_sphere hu
    (ε := 1 / (k + 1)) (by positivity)
  set w : ℕ → Space3 → ℝ := fun k n => MvPolynomial.eval n (P k) with hw
  have hwc : ∀ k, Continuous (w k) := fun k => MvPolynomial.continuous_eval _
  obtain ⟨h1, h2⟩ := tendsto_fermiForm hG hu hwc hP
  rw [hGform]
  refine le_of_tendsto_of_tendsto' (h2.const_mul δ) h1 fun k => ?_
  obtain ⟨s, v, hv, e⟩ := exists_sphericalHarmonic_expansion (P k)
  have hf := fermiForm_sum hc s hv
  have e1 : fermiForm G (w k) = fermiForm (legendreKernel c) fun n => ∑ l ∈ s, v l n := by
    rw [← hGform]
    exact fermiForm_congr e
  have e2 : (sphereAverage fun n => w k n ^ 2) = sphereAverage fun n => (∑ l ∈ s, v l n) ^ 2 :=
    sphereAverage_congr fun n hn => by rw [show w k n = _ from e n hn]
  rw [e1, e2, hf.1, hf.2, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (hδ l) (sphereAverage_nonneg fun _ => sq_nonneg _)

/-- If no factor `1 + F_l/(2l + 1)` is negative, then neither is the form. -/
theorem fermiForm_nonneg {c : ℕ → ℝ} (hc : Summable fun l => |c l|)
    (h : ∀ l : ℕ, 0 ≤ 1 + c l / (2 * l + 1)) {u : Space3 → ℝ} (hu : Continuous u) :
    0 ≤ fermiForm (legendreKernel c) u := by
  simpa using mul_average_sq_le_fermiForm hc h hu

/-- Under Pomeranchuk's conditions the factors `1 + F_l/(2l + 1)` have a positive lower bound. -/
theorem exists_pos_le_one_add {c : ℕ → ℝ} (hc : Summable fun l => |c l|)
    (h : ∀ l : ℕ, -(2 * (l : ℝ) + 1) < c l) :
    ∃ δ > 0, ∀ l : ℕ, δ ≤ 1 + c l / (2 * l + 1) := by
  have hpos : ∀ l : ℕ, 0 < 1 + c l / (2 * l + 1) := by
    intro l
    have h1 : (0 : ℝ) < 2 * l + 1 := by positivity
    have h2 : -1 < c l / (2 * l + 1) := by
      rw [lt_div_iff₀ h1]
      linarith [h l]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hc.tendsto_atTop_zero.eventually_le_const (u := 1 / 2) (by norm_num))
  set s := Finset.range (N + 1) with hs
  have hne : s.Nonempty := ⟨0, Finset.mem_range.2 N.succ_pos⟩
  refine ⟨min (1 / 2) (s.inf' hne fun l => 1 + c l / (2 * l + 1)), lt_min (by norm_num)
    ((Finset.lt_inf'_iff hne).2 fun l _ => hpos l), fun l => ?_⟩
  rcases lt_or_ge l (N + 1) with hl | hl
  · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.2 hl))
  refine (min_le_left _ _).trans ?_
  have h1 : (1 : ℝ) ≤ 2 * l + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  have h2 : |c l / (2 * l + 1)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * l + 1)]
    exact (div_le_self (abs_nonneg _) h1).trans (hN l (by omega))
  linarith [(abs_le.1 h2).1]

/-- In every degree there is a deformation with the form `(1 + F_l/(2l + 1)) ⟨u²⟩`, `⟨u²⟩ > 0`. -/
theorem exists_sphericalHarmonic_fermiForm {c : ℕ → ℝ} (hc : Summable fun l => |c l|) (l : ℕ) :
    ∃ u : Space3 → ℝ, IsSphericalHarmonic l u ∧ (∃ n : Space3, n ⬝ᵥ n = 1 ∧ u n ≠ 0) ∧
      0 < (sphereAverage fun n => u n ^ 2) ∧
      fermiForm (legendreKernel c) u
        = (1 + c l / (2 * l + 1)) * sphereAverage fun n => u n ^ 2 := by
  obtain ⟨u, hu, h1⟩ := exists_isSphericalHarmonic_ne_zero l
  have hne : ∃ n : Space3, n ⬝ᵥ n = 1 ∧ u n ≠ 0 :=
    ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three], by rw [h1]; exact one_ne_zero⟩
  exact ⟨u, hu, hne, sphereAverage_sq_pos hu.continuous hne, fermiForm_sphericalHarmonic hc hu⟩

/-- **Pomeranchuk's conditions**: the Fermi surface is stable against every continuous
deformation iff `F_l > -(2l + 1)` for every `l`. -/
theorem pomeranchuk {c : ℕ → ℝ} (hc : Summable fun l => |c l|) :
    (∀ u : Space3 → ℝ, Continuous u → (∃ n : Space3, n ⬝ᵥ n = 1 ∧ u n ≠ 0) →
        0 < fermiForm (legendreKernel c) u)
      ↔ ∀ l : ℕ, -(2 * (l : ℝ) + 1) < c l := by
  constructor
  · intro h l
    obtain ⟨u, hu, hne, hpos, e⟩ := exists_sphericalHarmonic_fermiForm hc l
    have h1 := h u hu.continuous hne
    rw [e] at h1
    have h2 := pos_of_mul_pos_left h1 hpos.le
    have h3 : (0 : ℝ) < 2 * l + 1 := by positivity
    have h4 : -1 < c l / (2 * l + 1) := by linarith
    rw [lt_div_iff₀ h3] at h4
    linarith
  · intro h u hu hne
    obtain ⟨δ, hδ, hle⟩ := exists_pos_le_one_add hc h
    exact (mul_pos hδ (sphereAverage_sq_pos hu hne)).trans_le
      (mul_average_sq_le_fermiForm hc hle hu)

/-- **Pomeranchuk's instability**: if `F_l < -(2l + 1)`, a deformation by a spherical harmonic of
degree `l` lowers the energy. -/
theorem exists_deformationEnergy_neg {c : ℕ → ℝ} (hc : Summable fun l => |c l|) {N₀ : ℝ}
    (hN : 0 < N₀) {l : ℕ} (hl : c l < -(2 * (l : ℝ) + 1)) :
    ∃ u : Space3 → ℝ, IsSphericalHarmonic l u ∧ deformationEnergy N₀ c u < 0 := by
  obtain ⟨u, hu, -, hpos, e⟩ := exists_sphericalHarmonic_fermiForm hc l
  refine ⟨u, hu, mul_neg_of_pos_of_neg (half_pos hN) ?_⟩
  rw [e]
  refine mul_neg_of_neg_of_pos ?_ hpos
  have h3 : (0 : ℝ) < 2 * l + 1 := by positivity
  have h4 : c l / (2 * l + 1) < -1 := by
    rw [div_lt_iff₀ h3]
    linarith
  linarith

end PhysicsMath.CondensedMatter.FermiLiquids
