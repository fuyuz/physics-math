module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import PhysicsMath.Mathematics.CoulombKernelPositivity
public import PhysicsMath.QuantumMechanics.ManyElectrons.ThomasFermi

/-!
# The functional of Thomas and Fermi is strictly convex

The kinetic energy `c∫ρ^{5/3}` is strictly convex, the attraction is linear and the repulsion is
convex, because the Coulomb kernel is positive. So there is **at most one minimizer**, among all
densities and among those with a given number of electrons. In particular the minimizer is as
symmetric as the problem.

## Physical assumptions
- Those of `ThomasFermi.lean` (**the approximation of Thomas and Fermi**).

## Main results
- `thomasFermiEnergy_midpoint_lt`
- `thomasFermi_minimizer_unique`: with a fixed number of electrons
- `IsThomasFermiMinimizer.unique`

## Not covered
Existence of a minimizer.

## References
- E. H. Lieb, B. Simon, *The Thomas-Fermi theory of atoms, molecules and solids*,
  Adv. Math. 23, 22 (1977)
-/

@[expose] public section

namespace PhysicsMath.QuantumMechanics.ManyElectrons

open MeasureTheory Set PhysicsMath.Mathematics

/-- Space. -/
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- The density half way between two densities. -/
noncomputable def midpointDensity (ρ σ : E₃ → ℝ) (x : E₃) : ℝ := (ρ x + σ x) / 2

private theorem rpow_midpoint_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a + b) / 2) ^ (5 / 3 : ℝ) ≤ (a ^ (5 / 3 : ℝ) + b ^ (5 / 3 : ℝ)) / 2 := by
  have h := (convexOn_rpow (p := 5 / 3) (by norm_num)).2 (show a ∈ Ici (0 : ℝ) from ha)
    (show b ∈ Ici (0 : ℝ) from hb) 
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (a + b) / 2 = 1 / 2 * a + 1 / 2 * b by ring]
  exact h.trans_eq (by ring)

private theorem rpow_midpoint_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≠ b) :
    ((a + b) / 2) ^ (5 / 3 : ℝ) < (a ^ (5 / 3 : ℝ) + b ^ (5 / 3 : ℝ)) / 2 := by
  have h := (strictConvexOn_rpow (p := 5 / 3) (by norm_num)).2 (show a ∈ Ici (0 : ℝ) from ha)
    (show b ∈ Ici (0 : ℝ) from hb) h 
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (a + b) / 2 = 1 / 2 * a + 1 / 2 * b by ring]
  exact h.trans_eq (by ring)

/-- The half-way density is admissible, its kinetic energy and its repulsion lie below the mean,
and the attraction and the number of electrons are the mean. -/
private theorem midpoint_terms {ρ σ : E₃ → ℝ} (hρ : IsAdmissibleDensity ρ)
    (hσ : IsAdmissibleDensity σ) :
    IsAdmissibleDensity (midpointDensity ρ σ)
      ∧ repulsionIntegral (midpointDensity ρ σ)
        ≤ (repulsionIntegral ρ + repulsionIntegral σ) / 2
      ∧ attractionIntegral (midpointDensity ρ σ)
        = (attractionIntegral ρ + attractionIntegral σ) / 2
      ∧ ∫ x, midpointDensity ρ σ x = ((∫ x, ρ x) + ∫ x, σ x) / 2 := by
  have nn : ∀ x, 0 ≤ midpointDensity ρ σ x := fun x =>
    div_nonneg (add_nonneg (hρ.nonneg x) (hσ.nonneg x)) zero_le_two
  have int : Integrable (midpointDensity ρ σ) := (hρ.integrable.add hσ.integrable).div_const 2
  have kin : Integrable fun x => midpointDensity ρ σ x ^ (5 / 3 : ℝ) := by
    refine ((hρ.integrable_rpow.add hσ.integrable_rpow).div_const 2).mono'
      ((int.1.aemeasurable.pow_const _).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (nn x) _)]
    exact rpow_midpoint_le (hρ.nonneg x) (hσ.nonneg x)
  have edi : (fun x => midpointDensity ρ σ x / ‖x‖)
      = fun x => (ρ x / ‖x‖ + σ x / ‖x‖) / 2 := by
    funext x
    rw [midpointDensity]
    ring
  have di : Integrable fun x => midpointDensity ρ σ x / ‖x‖ := by
    rw [edi]
    exact (hρ.integrable_div.add hσ.integrable_div).div_const 2
  obtain ⟨cross, le⟩ := integrable_mul_div_dist_of_nonneg hρ.nonneg hσ.nonneg hρ.integrable
    hσ.integrable hρ.integrable_pair hσ.integrable_pair
  obtain ⟨cross', _⟩ := integrable_mul_div_dist_of_nonneg hσ.nonneg hρ.nonneg hσ.integrable
    hρ.integrable hσ.integrable_pair hρ.integrable_pair
  have swap : ∫ p : E₃ × E₃, σ p.1 * ρ p.2 / ‖p.1 - p.2‖
      = ∫ p : E₃ × E₃, ρ p.1 * σ p.2 / ‖p.1 - p.2‖ := by
    rw [Measure.volume_eq_prod, ← integral_prod_swap]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [Prod.fst_swap, Prod.snd_swap, norm_sub_rev p.2 p.1, mul_comm]
  have epair : (fun p : E₃ × E₃ =>
        midpointDensity ρ σ p.1 * midpointDensity ρ σ p.2 / ‖p.1 - p.2‖)
      = fun p => (ρ p.1 * ρ p.2 / ‖p.1 - p.2‖ + ρ p.1 * σ p.2 / ‖p.1 - p.2‖
        + σ p.1 * ρ p.2 / ‖p.1 - p.2‖ + σ p.1 * σ p.2 / ‖p.1 - p.2‖) / 4 := by
    funext p
    simp only [midpointDensity]
    ring
  have s1 := hρ.integrable_pair.add cross
  have s2 := s1.add cross'
  have s3 := s2.add hσ.integrable_pair
  have pair : Integrable fun p : E₃ × E₃ =>
      midpointDensity ρ σ p.1 * midpointDensity ρ σ p.2 / ‖p.1 - p.2‖ := by
    rw [epair]
    exact s3.div_const 4
  refine ⟨⟨nn, int, kin, di, pair⟩, ?_, ?_, ?_⟩
  · have a := integral_add s2 hσ.integrable_pair
    have b := integral_add s1 cross'
    have c := integral_add hρ.integrable_pair cross
    simp only [Pi.add_apply] at a b c
    rw [repulsionIntegral, repulsionIntegral, repulsionIntegral, epair, integral_div, a, b, c,
      swap]
    linarith
  · rw [attractionIntegral, attractionIntegral, attractionIntegral, edi, integral_div,
      integral_add hρ.integrable_div hσ.integrable_div]
  · simp only [midpointDensity]
    rw [integral_div, integral_add hρ.integrable hσ.integrable]

/-- **The functional is strictly convex**: half way between two different admissible densities the
energy is below the mean of the two energies. -/
theorem thomasFermiEnergy_midpoint_lt {c : ℝ} (hc : 0 < c) (Z : ℝ) {ρ σ : E₃ → ℝ}
    (hρ : IsAdmissibleDensity ρ) (hσ : IsAdmissibleDensity σ) (ne : ¬ρ =ᵐ[volume] σ) :
    thomasFermiEnergy c Z (midpointDensity ρ σ)
      < (thomasFermiEnergy c Z ρ + thomasFermiEnergy c Z σ) / 2 := by
  obtain ⟨ad, rep, att, _⟩ := midpoint_terms hρ hσ
  have kin : kineticIntegral (midpointDensity ρ σ)
      < (kineticIntegral ρ + kineticIntegral σ) / 2 := by
    set g : E₃ → ℝ := fun x => (ρ x ^ (5 / 3 : ℝ) + σ x ^ (5 / 3 : ℝ)) / 2
      - midpointDensity ρ σ x ^ (5 / 3 : ℝ) with hg
    have gnn : 0 ≤ g := fun x => sub_nonneg.2 (rpow_midpoint_le (hρ.nonneg x) (hσ.nonneg x))
    have s := (hρ.integrable_rpow.add hσ.integrable_rpow).div_const 2
    have gi : Integrable g := s.sub ad.integrable_rpow
    have val : ∫ x, g x = (kineticIntegral ρ + kineticIntegral σ) / 2
        - kineticIntegral (midpointDensity ρ σ) := by
      have a := integral_sub s ad.integrable_rpow
      simp only [Pi.add_apply] at a
      rw [hg, a, integral_div, integral_add hρ.integrable_rpow hσ.integrable_rpow]
      rfl
    have pos : 0 < ∫ x, g x := by
      refine (integral_nonneg gnn).lt_of_ne' fun zero => ne ?_
      filter_upwards [(integral_eq_zero_iff_of_nonneg gnn gi).1 zero] with x hx
      by_contra h
      exact (sub_pos.2 (rpow_midpoint_lt (hρ.nonneg x) (hσ.nonneg x) h)).ne' hx
    rw [val] at pos
    exact sub_pos.1 pos
  have := mul_lt_mul_of_pos_left kin hc
  have e : Z * attractionIntegral (midpointDensity ρ σ)
      = (Z * attractionIntegral ρ + Z * attractionIntegral σ) / 2 := by
    rw [att]
    ring
  simp only [thomasFermiEnergy]
  linarith

/-- **With a given number `N` of electrons there is at most one minimizer.** -/
theorem thomasFermi_minimizer_unique {c : ℝ} (hc : 0 < c) (Z N : ℝ) {ρ σ : E₃ → ℝ}
    (hρ : IsAdmissibleDensity ρ) (hσ : IsAdmissibleDensity σ) (nρ : ∫ x, ρ x = N)
    (nσ : ∫ x, σ x = N)
    (mρ : ∀ τ, IsAdmissibleDensity τ → ∫ x, τ x = N →
      thomasFermiEnergy c Z ρ ≤ thomasFermiEnergy c Z τ)
    (mσ : ∀ τ, IsAdmissibleDensity τ → ∫ x, τ x = N →
      thomasFermiEnergy c Z σ ≤ thomasFermiEnergy c Z τ) :
    ρ =ᵐ[volume] σ := by
  by_contra ne
  obtain ⟨ad, _, _, num⟩ := midpoint_terms hρ hσ
  have n : ∫ x, midpointDensity ρ σ x = N := by
    rw [num, nρ, nσ]
    ring
  have := thomasFermiEnergy_midpoint_lt hc Z hρ hσ ne
  linarith [mρ _ ad n, mσ _ ad n]

/-- **The neutral atom is unique.** -/
theorem IsThomasFermiMinimizer.unique {c Z : ℝ} (hc : 0 < c) {ρ σ : E₃ → ℝ}
    (hρ : IsThomasFermiMinimizer c Z ρ) (hσ : IsThomasFermiMinimizer c Z σ) :
    ρ =ᵐ[volume] σ := by
  by_contra ne
  have ad := (midpoint_terms hρ.toIsAdmissibleDensity hσ.toIsAdmissibleDensity).1
  have := thomasFermiEnergy_midpoint_lt hc Z hρ.toIsAdmissibleDensity hσ.toIsAdmissibleDensity ne
  linarith [hρ.le _ ad, hσ.le _ ad]

end PhysicsMath.QuantumMechanics.ManyElectrons
