module

public import PhysicsMath.Mathematics.CoulombHalfLine
public import PhysicsMath.ParticlePhysics.DiracEquation.Hydrogen.BoundStates

/-!
# There are no other bound states of the radial equations

Let `G`, `F` solve the radial equations for an energy `|E| < M`, be bounded near `0`, square
integrable at infinity and not both zero. Then `E` is one of Sommerfeld's energies
`M / √(1 + ζ²/(N + s)²)`, with `N ≥ 1` if `κ > 0`. The proof uses no power series: the two
combinations of `G`, `F` that belong to the eigenvectors of `A` obey the radial equation of the
nonrelativistic atom, which has no solution of this kind off its quantization condition
(`Mathematics/CoulombHalfLine.lean`).

## Physical assumptions
The radial equations of `RadialEquation.lean`, that is, Dirac's equation in the field of a point
charge for the two ansatzes of `Reduction.lean`. The conditions at `0` and at infinity select the
bound states. For `ζ² < κ² - 1/4` every solution that is square integrable near `0` is also bounded
there; this is not proved here, so boundedness is part of the hypotheses.

## Main results
- `exists_eq_radialEnergy_of_solution`: the energies of the radial equations
- `energy_of_minusWave`, `energy_of_plusWave`: the same for the states of the atom of these forms

## What is not covered
That every bound state of the atom is a sum of states of these two forms.

## References
- W. Gordon, *Die Energieniveaus des Wasserstoffatoms nach der Diracschen Quantentheorie des
  Elektrons*, Z. Phys. 48, 11 (1928)
- C. G. Darwin, *The wave equations of the electron*, Proc. R. Soc. Lond. A 118, 654 (1928)
-/

@[expose] public section

open MeasureTheory Set

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Mathematics
open PhysicsMath.Electromagnetism.Electrostatics (Space)

variable {M ζ E κ : ℝ} {G F : ℝ → ℝ}

private theorem sq_linear_le (a b x y : ℝ) :
    (a * x + b * y) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (a * y - b * x)]

private theorem abs_linear_le (a b : ℝ) {x y C : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ C) :
    |a * x + b * y| ≤ (|a| + |b|) * C := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

/-- The combination `ζ G - (κ + μ) F` vanishes off the quantization condition. -/
private theorem combination_eq_zero (h : IsDiracRadialSolution M ζ E κ G F) (hE : |E| < M)
    {μ σ : ℝ} (hμ : μ ^ 2 = κ ^ 2 - ζ ^ 2) (hσ : 0 < σ) (hσμ : μ = σ ∨ 1 < σ)
    (hσ2 : σ * (σ - 1) = μ * (μ - 1))
    (h0 : ∃ C δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo 0 δ, |G r| ≤ C ∧ |F r| ≤ C)
    (hinf : IntegrableOn (fun r => G r ^ 2 + F r ^ 2) (Ioi 1))
    (hc : ∀ k : ℕ, √(M ^ 2 - E ^ 2) * (σ + k) ≠ ζ * E) {r : ℝ} (hr : 0 < r) :
    ζ * G r - (κ + μ) * F r = 0 := by
  have hsq : 0 < M ^ 2 - E ^ 2 := by
    have h1 : |E| ^ 2 < M ^ 2 := pow_lt_pow_left₀ hE (abs_nonneg _) two_ne_zero
    rw [sq_abs] at h1
    exact sub_pos.2 h1
  set u : ℝ → ℝ := fun r => ζ * G r - (κ + μ) * F r with hu
  set v : ℝ → ℝ := fun r => ζ * (E + M) * F r - (κ + μ) * (M - E) * G r with hv
  have hu1 : ∀ r, 0 < r → HasDerivAt u (μ / r * u r + v r) r := fun r hr =>
    h.hasDerivAt_combination hμ hr
  have hu2 : ∀ r, 0 < r → HasDerivAt (fun r => μ / r * u r + v r)
      ((√(M ^ 2 - E ^ 2) ^ 2 - 2 * (ζ * E) / r + σ * (σ - 1) / r ^ 2) * u r) r := by
    intro r hr
    rw [Real.sq_sqrt hsq.le, hσ2, ← mul_assoc]
    exact h.hasDerivAt_combination' hμ hr
  have hueq : ∀ r, u r = ζ * G r + -(κ + μ) * F r := fun r => by
    rw [neg_mul, ← sub_eq_add_neg]
  have hveq : ∀ r, v r = -((κ + μ) * (M - E)) * G r + ζ * (E + M) * F r := fun r => by
    rw [neg_mul, neg_add_eq_sub]
  obtain ⟨C, δ, hδ, hb⟩ := h0
  set K := max (|ζ| + |-(κ + μ)|) (|-((κ + μ) * (M - E))| + |ζ * (E + M)|) with hK
  have hbound : ∀ r ∈ Ioo 0 δ, |u r| ≤ K * C ∧ |v r| ≤ K * C := by
    intro r hr
    have hC : 0 ≤ C := (abs_nonneg _).trans (hb r hr).1
    rw [hueq, hveq]
    exact ⟨(abs_linear_le _ _ (hb r hr).1 (hb r hr).2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hC),
      (abs_linear_le _ _ (hb r hr).1 (hb r hr).2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hC)⟩
  have hint : IntegrableOn (fun r => u r ^ 2 + v r ^ 2) (Ioi 1) := by
    have hcont : ContinuousOn (fun r => u r ^ 2 + v r ^ 2) (Ioi 1) := by
      intro r (hr : 1 < r)
      have hr0 : 0 < r := one_pos.trans hr
      have hG := (h r hr0).1.continuousAt
      have hF := (h r hr0).2.continuousAt
      exact ((((continuousAt_const.mul hG).sub (continuousAt_const.mul hF)).pow 2).add
        (((continuousAt_const.mul hF).sub (continuousAt_const.mul hG)).pow 2)
        ).continuousWithinAt
    refine (hinf.const_mul ((ζ ^ 2 + (-(κ + μ)) ^ 2)
        + ((-((κ + μ) * (M - E))) ^ 2 + (ζ * (E + M)) ^ 2))).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) (Filter.Eventually.of_forall fun r => ?_)
    rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)), add_mul, hueq, hveq]
    exact add_le_add (sq_linear_le _ _ _ _) (sq_linear_le _ _ _ _)
  exact eq_zero_of_coulomb_equation (Real.sqrt_pos.2 hsq) hσ hσμ hu1 hu2 hδ hbound hint hc hr

/-- **There are no other bound states**: if `G`, `F` solve the radial equations with `|E| < M`, are
bounded near `0`, square integrable at infinity and not both zero, then
`E = M / √(1 + ζ²/(N + s)²)` with a natural number `N`, and `N ≠ 0` for `κ > 0`. -/
theorem exists_eq_radialEnergy_of_solution (hζ : 0 < ζ) (hκ : ζ < |κ|)
    (h : IsDiracRadialSolution M ζ E κ G F) (hE : |E| < M)
    (h0 : ∃ C δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo 0 δ, |G r| ≤ C ∧ |F r| ≤ C)
    (hinf : IntegrableOn (fun r => G r ^ 2 + F r ^ 2) (Ioi 1))
    (hne : ∃ r, 0 < r ∧ (G r ≠ 0 ∨ F r ≠ 0)) :
    ∃ N : ℕ, E = radialEnergy M ζ κ N ∧ (0 < κ → N ≠ 0) := by
  have hM : 0 < M := (abs_nonneg _).trans_lt hE
  set s := diracExponent κ ζ with hs
  set lam := √(M ^ 2 - E ^ 2) with hlam
  have hs0 : 0 < s := diracExponent_pos hζ.le hκ
  have hs2 : s ^ 2 = κ ^ 2 - ζ ^ 2 := diracExponent_sq hζ.le hκ
  have hsq : 0 < M ^ 2 - E ^ 2 := by
    have h1 : |E| ^ 2 < M ^ 2 := pow_lt_pow_left₀ hE (abs_nonneg _) two_ne_zero
    rw [sq_abs] at h1
    exact sub_pos.2 h1
  have hlam0 : 0 < lam := Real.sqrt_pos.2 hsq
  have hplus : (∀ k : ℕ, lam * (s + k) ≠ ζ * E) → ∀ r, 0 < r → ζ * G r - (κ + s) * F r = 0 :=
    fun hc r hr => combination_eq_zero h hE hs2 hs0 (Or.inl rfl) rfl h0 hinf hc hr
  have hminus : (∀ k : ℕ, lam * (s + 1 + k) ≠ ζ * E) →
      ∀ r, 0 < r → ζ * G r - (κ + -s) * F r = 0 :=
    fun hc r hr => combination_eq_zero h hE ((neg_sq s).trans hs2) (by linarith)
      (Or.inr (by linarith)) (by ring) h0 hinf hc hr
  obtain ⟨r₀, hr₀, hne⟩ := hne
  have hzero : ∀ r, F r = 0 → ζ * G r - (κ + -s) * F r = 0 → G r = 0 ∧ F r = 0 := by
    intro r hF h1
    rw [hF, mul_zero, sub_zero, mul_eq_zero] at h1
    exact ⟨h1.resolve_left hζ.ne', hF⟩
  have hnot : ¬(G r₀ = 0 ∧ F r₀ = 0) := fun h1 => by
    rcases hne with h2 | h2
    exacts [h2 h1.1, h2 h1.2]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, lam * (s + N) = ζ * E := by
    by_contra hc
    push Not at hc
    have h1 := hplus hc r₀ hr₀
    have h2 := hminus (fun k => by
      have := hc (k + 1)
      rwa [Nat.cast_add, Nat.cast_one, add_comm (k : ℝ), ← add_assoc] at this) r₀ hr₀
    refine hnot (hzero r₀ ?_ h2)
    have h3 : 2 * s * F r₀ = 0 := by linear_combination h2 - h1
    exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero hs0.ne')
  have hν : 0 < (N : ℝ) + s := add_pos_of_nonneg_of_pos N.cast_nonneg hs0
  have hE0 : 0 < E := by
    have h1 : 0 < ζ * E := hN ▸ mul_pos hlam0 (by rwa [add_comm])
    exact pos_of_mul_pos_right h1 hζ.le
  refine ⟨N, ?_, fun hκ0 hN0 => ?_⟩
  · have h1 : E ^ 2 * (((N : ℝ) + s) ^ 2 + ζ ^ 2) = (M * ((N : ℝ) + s)) ^ 2 := by
      have h2 := congrArg (· ^ 2) hN
      simp only [mul_pow, hlam, Real.sq_sqrt hsq.le] at h2
      linear_combination -h2
    have h3 : 0 < ((N : ℝ) + s) ^ 2 + ζ ^ 2 := by positivity
    rw [radialEnergy, ← hs, sommerfeldEnergy_eq hν,
      eq_div_iff (Real.sqrt_pos.2 h3).ne',
      ← pow_left_inj₀ (mul_nonneg hE0.le (Real.sqrt_nonneg _)) (mul_nonneg hM.le hν.le)
        two_ne_zero, mul_pow, Real.sq_sqrt h3.le]
    exact h1
  · rw [hN0, Nat.cast_zero, add_zero] at hN
    have hc : ∀ k : ℕ, lam * (s + 1 + k) ≠ ζ * E := by
      intro k
      rw [← hN]
      refine (mul_lt_mul_of_pos_left ?_ hlam0).ne'
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith
    have h1 := hminus hc r₀ hr₀
    -- the derivative of the vanishing combination gives a second linear relation
    have hd := h.hasDerivAt_combination ((neg_sq s).trans hs2) hr₀
    have h2 : ζ * (E + M) * F r₀ - (κ + -s) * (M - E) * G r₀ = 0 := by
      have h3 : HasDerivAt (fun r => ζ * G r - (κ + -s) * F r) 0 r₀ := by
        refine (hasDerivAt_const r₀ (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hr₀] with x hx using hminus hc x hx
      have h4 := hd.unique h3
      rwa [h1, mul_zero, zero_add] at h4
    have hsκ : s < κ := by
      refine (pow_lt_pow_iff_left₀ hs0.le hκ0.le two_ne_zero).1 ?_
      rw [hs2]
      exact sub_lt_self _ (pow_pos hζ 2)
    have h5 : 2 * (κ - s) * (κ * E + s * M) * F r₀ = 0 := by
      linear_combination ζ * h2 + (κ - s) * (M - E) * h1 - (E + M) * F r₀ * hs2
    have h6 : 0 < κ * E + s * M := add_pos (mul_pos hκ0 hE0) (mul_pos hs0 hM)
    exact hnot (hzero r₀ ((mul_eq_zero.1 h5).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero (sub_pos.2 hsκ).ne') h6.ne')) h1)

/-! ### The states of the atom -/

/-- **The energies of the states with `κ = -J`**: if `minusWave` with `Φ ≠ 0` of degree `J - 1`
solves the stationary Dirac equation for `x ≠ 0`, with `|E| < M` and radial functions that are
differentiable, bounded near `0`, square integrable at infinity and not both zero, then
`E = E(n, J)` for some `n ≥ J`. -/
theorem energy_of_minusWave {l : ℕ} {p : SpinorPoly} (hp : IsSpinorHarmonic l p) (hp0 : p ≠ 0)
    (hζ : 0 < ζ) (hζl : ζ < l + 1) (hE : |E| < M)
    (hG : DifferentiableOn ℝ G (Ioi 0)) (hF : DifferentiableOn ℝ F (Ioi 0))
    (heq : ∀ y : Space, y ≠ 0 → diracCoulombHamiltonian M ζ (minusWave l p G F) y
      = (E : ℂ) • minusWave l p G F y)
    (h0 : ∃ C δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo 0 δ, |G r| ≤ C ∧ |F r| ≤ C)
    (hinf : IntegrableOn (fun r => G r ^ 2 + F r ^ 2) (Ioi 1))
    (hne : ∃ r, 0 < r ∧ (G r ≠ 0 ∨ F r ≠ 0)) :
    ∃ n, l + 1 ≤ n ∧ E = diracAtomEnergy M ζ n (l + 1) := by
  have hκ : ζ < |-(l + 1 : ℝ)| := by
    rwa [abs_neg, abs_of_nonneg (by positivity)]
  have h : IsDiracRadialSolution M ζ E (-(l + 1 : ℝ)) G F := by
    intro r hr
    have hG' := ((hG r hr).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt
    have hF' := ((hF r hr).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt
    have h1 := (minusWave_solves_iff hp hp0 hr hG' hF').1 fun y hy =>
      heq y fun h => hr.ne' (by rw [← hy, h, radius_zero])
    exact ⟨h1.1 ▸ hG', h1.2 ▸ hF'⟩
  obtain ⟨N, hN, -⟩ := exists_eq_radialEnergy_of_solution hζ hκ h hE h0 hinf hne
  refine ⟨l + 1 + N, Nat.le_add_right _ _, hN.trans ?_⟩
  rw [radialEnergy, diracAtomEnergy, diracExponent, neg_sq]
  push_cast
  rw [add_sub_cancel_left]

/-- **The energies of the states with `κ = +J`**: the same for `plusWave`, with `n ≥ J + 1`. -/
theorem energy_of_plusWave {l : ℕ} {p : SpinorPoly} (hp : IsSpinorHarmonic l p) (hp0 : p ≠ 0)
    (hζ : 0 < ζ) (hζl : ζ < l + 1) (hE : |E| < M)
    (hG : DifferentiableOn ℝ G (Ioi 0)) (hF : DifferentiableOn ℝ F (Ioi 0))
    (heq : ∀ y : Space, y ≠ 0 → diracCoulombHamiltonian M ζ (plusWave l p G F) y
      = (E : ℂ) • plusWave l p G F y)
    (h0 : ∃ C δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo 0 δ, |G r| ≤ C ∧ |F r| ≤ C)
    (hinf : IntegrableOn (fun r => G r ^ 2 + F r ^ 2) (Ioi 1))
    (hne : ∃ r, 0 < r ∧ (G r ≠ 0 ∨ F r ≠ 0)) :
    ∃ n, l + 2 ≤ n ∧ E = diracAtomEnergy M ζ n (l + 1) := by
  have hκ : ζ < |(l + 1 : ℝ)| := by
    rwa [abs_of_nonneg (by positivity)]
  have h : IsDiracRadialSolution M ζ E (l + 1 : ℝ) G F := by
    intro r hr
    have hG' := ((hG r hr).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt
    have hF' := ((hF r hr).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt
    have h1 := (plusWave_solves_iff hp hp0 hr hG' hF').1 fun y hy =>
      heq y fun h => hr.ne' (by rw [← hy, h, radius_zero])
    exact ⟨h1.1 ▸ hG', h1.2 ▸ hF'⟩
  obtain ⟨N, hN, hN0⟩ := exists_eq_radialEnergy_of_solution hζ hκ h hE h0 hinf hne
  refine ⟨l + 1 + N, ?_, hN.trans ?_⟩
  · have := hN0 (by positivity)
    omega
  rw [radialEnergy, diracAtomEnergy, diracExponent]
  push_cast
  rw [add_sub_cancel_left]

end PhysicsMath.ParticlePhysics.DiracEquation
