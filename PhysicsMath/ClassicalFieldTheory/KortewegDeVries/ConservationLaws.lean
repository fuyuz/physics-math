module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.ClassicalFieldTheory.KortewegDeVries.SolitaryWave
public import PhysicsMath.Mathematics.SechIntegrals

/-!
# Conservation laws of the equation of Korteweg and de Vries

The first three conservation laws `ρ_t + j_x = 0` of `u_t + 6 u u_x + u_xxx = 0`, with the
densities `u`, `u²` and `2u³ - u_x²` (for water: the volume, the momentum and the energy of the
wave), and the constancy of `∫ρ dx` over a period, or over the whole line for solutions that decay.
All statements are exact statements about smooth solutions of the equation; the equation itself is
an approximation for water (`Basic.lean`).

## Main definitions
- `HasKdVDecay u`: on every bounded time interval `u` and four of its `x`-derivatives are bounded
  by one bounded integrable function that vanishes far away

## Main results
- `kdv_mass_law`, `kdv_momentum_law`, `kdv_energy_law`
- `kdv_integrals_periodic`, `kdv_integrals_decaying`
- `hasKdVDecay_kdvSoliton`: the solitary waves decay in this sense

## Not covered
That solutions with decaying initial values decay at later times. The infinitely many further
conservation laws are in `Miura.lean`.

## References
- R. M. Miura, C. S. Gardner, M. D. Kruskal, *Korteweg-de Vries Equation and Generalizations. II.
  Existence of Conservation Laws and Constants of Motion*, J. Math. Phys. **9**, 1204 (1968)
-/

@[expose] public section

open Real Filter MeasureTheory PhysicsMath.Mathematics
open scoped ContDiff Topology

namespace PhysicsMath.ClassicalFieldTheory.KortewegDeVries

/-! ### The local identities -/

/-- **Conservation of `u`**: `u_t + (3u² + u_xx)_x = 0`. -/
theorem kdv_mass_law (u : smoothPlane) (h : IsKdVSolution u) :
    dT u + dX (3 * u ^ 2 + dX (dX u)) = 0 := by
  rw [isKdVSolution_iff_smooth] at h
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    derivation_ofNat, mul_zero, add_zero]
  push_cast
  linear_combination h

/-- **Conservation of `u²`**: `(u²)_t + (4u³ + 2u u_xx - u_x²)_x = 0`. -/
theorem kdv_momentum_law (u : smoothPlane) (h : IsKdVSolution u) :
    dT (u ^ 2) + dX (4 * u ^ 3 + 2 * u * dX (dX u) - dX u ^ 2) = 0 := by
  rw [isKdVSolution_iff_smooth] at h
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul, derivation_ofNat, mul_zero, add_zero]
  push_cast
  linear_combination (2 * u) * h

/-- **Conservation of the energy**:
`(2u³ - u_x²)_t + (9u⁴ + 6u² u_xx - 12 u u_x² - 2 u_x u_xxx + u_xx²)_x = 0`. -/
theorem kdv_energy_law (u : smoothPlane) (h : IsKdVSolution u) :
    dT (2 * u ^ 3 - dX u ^ 2) + dX (9 * u ^ 4 + 6 * u ^ 2 * dX (dX u) - 12 * u * dX u ^ 2
      - 2 * dX u * dX (dX (dX u)) + dX (dX u) ^ 2) = 0 := by
  rw [isKdVSolution_iff_smooth] at h
  have h' := congrArg dX h
  simp only [map_add, map_zero, Derivation.leibniz, smul_eq_mul, derivation_ofNat, mul_zero,
    add_zero] at h'
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul, derivation_ofNat, mul_zero, add_zero, dX_dT_comm]
  push_cast
  linear_combination (6 * u ^ 2) * h - (2 * dX u) * h'

/-! ### The integrals over a period -/

private theorem continuous_slice (f : smoothPlane) (t : ℝ) : Continuous fun x => f.1 (x, t) :=
  (smoothPlane_contDiff f).continuous.comp (continuous_id.prodMk continuous_const)

private theorem hasDerivAt_dX (f : smoothPlane) (x t : ℝ) :
    HasDerivAt (fun x => f.1 (x, t)) ((dX f).1 (x, t)) x := by
  rw [coe_dX]
  exact hasDerivAt_fstDeriv (p := (x, t)) (smoothPlane_differentiable f _)

private theorem hasDerivAt_dT (f : smoothPlane) (x t : ℝ) :
    HasDerivAt (fun t => f.1 (x, t)) ((dT f).1 (x, t)) t := by
  rw [coe_dT]
  exact hasDerivAt_sndDeriv (p := (x, t)) (smoothPlane_differentiable f _)

private theorem time_eq_flux {ρ j : smoothPlane} (h : dT ρ + dX j = 0) (p : ℝ × ℝ) :
    (dT ρ).1 p = -(dX j).1 p := by
  have := congrFun (congrArg Subtype.val h) p
  exact eq_neg_of_add_eq_zero_left this

private theorem periodic_dX (f : smoothPlane) {L : ℝ} (hf : ∀ x t, f.1 (x + L, t) = f.1 (x, t))
    (x t : ℝ) : (dX f).1 (x + L, t) = (dX f).1 (x, t) :=
  periodic_of_hasDerivAt (fun x => hasDerivAt_dX f x t) (fun x => hf x t) x

private theorem integral_period_const {ρ j : smoothPlane} (h : dT ρ + dX j = 0) {L : ℝ}
    (hj : ∀ t, j.1 (L, t) = j.1 (0, t)) (s t : ℝ) :
    ∫ x in (0 : ℝ)..L, ρ.1 (x, s) = ∫ x in (0 : ℝ)..L, ρ.1 (x, t) := by
  have d : ∀ t, HasDerivAt (fun s => ∫ x in (0 : ℝ)..L, ρ.1 (x, s)) 0 t := by
    intro t
    have key := hasDerivAt_intervalIntegral_of_continuous (a := 0) (b := L)
      (F := fun s x => ρ.1 (x, s)) (F' := fun s x => (dT ρ).1 (x, s))
      (fun s => continuous_slice ρ s)
      ((smoothPlane_contDiff (dT ρ)).continuous.comp continuous_swap)
      (fun s x => hasDerivAt_dT ρ x s) t
    have flux : ∫ x in (0 : ℝ)..L, (dX j).1 (x, t) = j.1 (L, t) - j.1 (0, t) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_dX j x t)
        ((continuous_slice (dX j) t).intervalIntegrable _ _)
    have zero : ∫ x in (0 : ℝ)..L, (dT ρ).1 (x, t) = 0 := by
      simp only [time_eq_flux h]
      rw [intervalIntegral.integral_neg, flux, hj, sub_self, neg_zero]
    exact key.congr_deriv zero
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) s t

/-- **The integrals over a period are constant** for solutions that are periodic in `x`. -/
theorem kdv_integrals_periodic (u : smoothPlane) (h : IsKdVSolution u) {L : ℝ}
    (hu : ∀ x t, u.1 (x + L, t) = u.1 (x, t)) (s t : ℝ) :
    (∫ x in (0 : ℝ)..L, u.1 (x, s)) = (∫ x in (0 : ℝ)..L, u.1 (x, t)) ∧
      (∫ x in (0 : ℝ)..L, u.1 (x, s) ^ 2) = (∫ x in (0 : ℝ)..L, u.1 (x, t) ^ 2) ∧
      (∫ x in (0 : ℝ)..L, (2 * u.1 (x, s) ^ 3 - (dX u).1 (x, s) ^ 2))
        = ∫ x in (0 : ℝ)..L, (2 * u.1 (x, t) ^ 3 - (dX u).1 (x, t) ^ 2) := by
  have p1 := periodic_dX u hu
  have p2 := periodic_dX _ p1
  have p3 := periodic_dX _ p2
  have at0 : ∀ (f : smoothPlane), (∀ x t, f.1 (x + L, t) = f.1 (x, t)) →
      ∀ t, f.1 (L, t) = f.1 (0, t) := fun f hf t => by simpa using hf 0 t
  have e0 := at0 u hu
  have e1 := at0 _ p1
  have e2 := at0 _ p2
  have e3 := at0 _ p3
  refine ⟨integral_period_const (kdv_mass_law u h) (fun t => ?_) s t,
    integral_period_const (kdv_momentum_law u h) (fun t => ?_) s t,
    integral_period_const (kdv_energy_law u h) (fun t => ?_) s t⟩
  · change 3 * u.1 (L, t) ^ 2 + (dX (dX u)).1 (L, t)
      = 3 * u.1 (0, t) ^ 2 + (dX (dX u)).1 (0, t)
    rw [e0, e2]
  · change 4 * u.1 (L, t) ^ 3 + 2 * u.1 (L, t) * (dX (dX u)).1 (L, t) - (dX u).1 (L, t) ^ 2
      = 4 * u.1 (0, t) ^ 3 + 2 * u.1 (0, t) * (dX (dX u)).1 (0, t) - (dX u).1 (0, t) ^ 2
    rw [e0, e1, e2]
  · change 9 * u.1 (L, t) ^ 4 + 6 * u.1 (L, t) ^ 2 * (dX (dX u)).1 (L, t)
        - 12 * u.1 (L, t) * (dX u).1 (L, t) ^ 2
        - 2 * (dX u).1 (L, t) * (dX (dX (dX u))).1 (L, t) + (dX (dX u)).1 (L, t) ^ 2
      = 9 * u.1 (0, t) ^ 4 + 6 * u.1 (0, t) ^ 2 * (dX (dX u)).1 (0, t)
        - 12 * u.1 (0, t) * (dX u).1 (0, t) ^ 2
        - 2 * (dX u).1 (0, t) * (dX (dX (dX u))).1 (0, t) + (dX (dX u)).1 (0, t) ^ 2
    rw [e0, e1, e2, e3]

/-! ### The integrals over the whole line -/

/-- On every bounded time interval, `u` and its first four derivatives with respect to `x` are
bounded by one bounded integrable function that vanishes far away on both sides. -/
def HasKdVDecay (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ T : ℝ, ∃ g : ℝ → ℝ, Integrable g ∧ Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) ∧
    (∃ M, ∀ x, g x ≤ M) ∧ ∀ x t, |t| ≤ T → ∀ k ≤ 4, |fstDeriv^[k] u (x, t)| ≤ g x

private theorem integral_line_const {ρ j : smoothPlane} (h : dT ρ + dX j = 0)
    (bound : ∀ T : ℝ, ∃ g : ℝ → ℝ, Integrable g ∧ Tendsto g atTop (𝓝 0) ∧
      Tendsto g atBot (𝓝 0) ∧
      ∀ x t, |t| ≤ T → |ρ.1 (x, t)| ≤ g x ∧ |(dX j).1 (x, t)| ≤ g x ∧ |j.1 (x, t)| ≤ g x)
    (s t : ℝ) :
    (Integrable fun x => ρ.1 (x, s)) ∧ ∫ x, ρ.1 (x, s) = ∫ x, ρ.1 (x, t) := by
  have int : ∀ (f : smoothPlane) (g : ℝ → ℝ) (t : ℝ), Integrable g →
      (∀ x, |f.1 (x, t)| ≤ g x) → Integrable fun x => f.1 (x, t) := fun f g t hg hf =>
    hg.mono' (continuous_slice f t).aestronglyMeasurable (Eventually.of_forall hf)
  have d : ∀ t, HasDerivAt (fun s => ∫ x, ρ.1 (x, s)) 0 t := by
    intro t
    obtain ⟨g, hg, htop, hbot, hb⟩ := bound (|t| + 1)
    have near : ∀ s ∈ Metric.ball t 1, |s| ≤ |t| + 1 := fun s hs => by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      linarith [abs_sub_abs_le_abs_sub s t]
    have ht : |t| ≤ |t| + 1 := le_add_of_nonneg_right zero_le_one
    have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun s x => ρ.1 (x, s)) (F' := fun s x => (dT ρ).1 (x, s)) (bound := g) (x₀ := t)
      (Metric.ball_mem_nhds t one_pos)
      (Eventually.of_forall fun s => (continuous_slice ρ s).aestronglyMeasurable)
      (int ρ g t hg fun x => (hb x t ht).1)
      (continuous_slice (dT ρ) t).aestronglyMeasurable
      (Eventually.of_forall fun x s hs => by
        rw [time_eq_flux h, norm_neg]
        exact (hb x s (near s hs)).2.1) hg
      (Eventually.of_forall fun x s _ => hasDerivAt_dT ρ x s)).2
    have lim : ∀ l : Filter ℝ, Tendsto g l (𝓝 0) → Tendsto (fun x => j.1 (x, t)) l (𝓝 0) :=
      fun l hl => squeeze_zero_norm (fun x => (hb x t ht).2.2) hl
    have zero : ∫ x, (dT ρ).1 (x, t) = 0 := by
      simp only [time_eq_flux h]
      rw [integral_neg, integral_of_hasDerivAt_of_tendsto (fun x => hasDerivAt_dX j x t)
        (int (dX j) g t hg fun x => (hb x t ht).2.1) (lim _ hbot) (lim _ htop), sub_self,
        neg_zero]
    exact key.congr_deriv zero
  refine ⟨?_, is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) s t⟩
  obtain ⟨g, hg, -, -, hb⟩ := bound |s|
  exact int ρ g s hg fun x => (hb x s le_rfl).1

/-! ### Bounds of the densities and fluxes -/

private theorem abs_mul_le_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem abs_add_le_add {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
  (abs_add_le _ _).trans (add_le_add ha hb)

private theorem abs_sub_le_add {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B :=
  (abs_sub _ _).trans (add_le_add ha hb)

private theorem abs_natCast_le (n : ℕ) [n.AtLeastTwo] : |(ofNat(n) : ℝ)| ≤ ofNat(n) :=
  (Nat.abs_ofNat n).le

/-- If `u` and its first four derivatives in `x` are bounded by `G ≤ M` at a point, then each of
the derivatives is bounded by both. -/
private theorem abs_dX_le (u : smoothPlane) {p : ℝ × ℝ} {G M : ℝ} (hGM : G ≤ M)
    (hG : ∀ k ≤ 4, |fstDeriv^[k] u p| ≤ G) :
    0 ≤ G ∧ 0 ≤ M ∧ (|u.1 p| ≤ G ∧ |u.1 p| ≤ M) ∧
      (|(dX u).1 p| ≤ G ∧ |(dX u).1 p| ≤ M) ∧
      (|(dX (dX u)).1 p| ≤ G ∧ |(dX (dX u)).1 p| ≤ M) ∧
      (|(dX (dX (dX u))).1 p| ≤ G ∧ |(dX (dX (dX u))).1 p| ≤ M) ∧
      |(dX (dX (dX (dX u)))).1 p| ≤ G := by
  -- the derivatives of `u` as functions
  have v1 : ∀ p, (dX u).1 p = fstDeriv^[1] u p := fun p => by
    rw [coe_dX]
    rfl
  have v2 : ∀ p, (dX (dX u)).1 p = fstDeriv^[2] u p := fun p => by
    rw [coe_dX, coe_dX]
    rfl
  have v3 : ∀ p, (dX (dX (dX u))).1 p = fstDeriv^[3] u p := fun p => by
    rw [coe_dX, coe_dX, coe_dX]
    rfl
  have v4 : ∀ p, (dX (dX (dX (dX u)))).1 p = fstDeriv^[4] u p := fun p => by
    rw [coe_dX, coe_dX, coe_dX, coe_dX]
    rfl
  have h0 : |u.1 p| ≤ G := hG 0 (by norm_num)
  have h1 : |(dX u).1 p| ≤ G := v1 p ▸ hG 1 (by norm_num)
  have h2 : |(dX (dX u)).1 p| ≤ G := v2 p ▸ hG 2 (by norm_num)
  have h3 : |(dX (dX (dX u))).1 p| ≤ G := v3 p ▸ hG 3 (by norm_num)
  have h4 : |(dX (dX (dX (dX u)))).1 p| ≤ G := v4 p ▸ hG 4 le_rfl
  have G0 : 0 ≤ G := (abs_nonneg _).trans h0
  exact ⟨G0, G0.trans hGM, ⟨h0, h0.trans hGM⟩, ⟨h1, h1.trans hGM⟩, ⟨h2, h2.trans hGM⟩,
    ⟨h3, h3.trans hGM⟩, h4⟩

/-- The density and flux of the mass law are bounded by a multiple of the bound of `u` and
its derivatives. -/
private theorem exists_mass_bounds (u : smoothPlane) (M : ℝ) :
    ∃ C : ℝ, ∀ p : ℝ × ℝ, ∀ G ≤ M, (∀ k ≤ 4, |fstDeriv^[k] u p| ≤ G) →
      |(u : smoothPlane).1 p| ≤ C * G ∧
        |(dX (3 * u ^ 2 + dX (dX u))).1 p| ≤ C * G ∧
        |(3 * u ^ 2 + dX (dX u) : smoothPlane).1 p| ≤ C * G := by
  refine ⟨6 * M + 3 * M + 1, fun p G hGM hG => ?_⟩
  obtain ⟨G0, M0, ⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, a4⟩ := abs_dX_le u hGM hG
  have eflux : (dX (3 * u ^ 2 + dX (dX u))).1 p
      = 6 * (u.1 p * (dX u).1 p) + (dX (dX (dX u))).1 p := by
    have e : dX (3 * u ^ 2 + dX (dX u)) = 6 * (u * dX u) + dX (dX (dX u)) := by
      simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
        nsmul_eq_mul, derivation_ofNat, mul_zero, add_zero]
      push_cast
      ring
    rw [e]
    rfl
  have MG : 0 ≤ M * G := mul_nonneg M0 G0
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [a0]
  · rw [eflux]
    refine (abs_add_le_add (abs_mul_le_mul (abs_natCast_le 6) (abs_mul_le_mul b0 a1)) a3).trans ?_
    nlinarith
  · change |3 * u.1 p ^ 2 + (dX (dX u)).1 p| ≤ _
    rw [pow_two]
    refine (abs_add_le_add (abs_mul_le_mul (abs_natCast_le 3) (abs_mul_le_mul b0 a0)) a2).trans ?_
    nlinarith

/-- The density and flux of the momentum law are bounded by a multiple of the bound of `u` and
its derivatives. -/
private theorem exists_momentum_bounds (u : smoothPlane) (M : ℝ) :
    ∃ C : ℝ, ∀ p : ℝ × ℝ, ∀ G ≤ M, (∀ k ≤ 4, |fstDeriv^[k] u p| ≤ G) →
      |(u ^ 2 : smoothPlane).1 p| ≤ C * G ∧
        |(dX (4 * u ^ 3 + 2 * u * dX (dX u) - dX u ^ 2)).1 p| ≤ C * G ∧
        |(4 * u ^ 3 + 2 * u * dX (dX u) - dX u ^ 2 : smoothPlane).1 p| ≤ C * G := by
  refine ⟨12 * M ^ 2 + 6 * M + 1, fun p G hGM hG => ?_⟩
  obtain ⟨G0, M0, ⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, a4⟩ := abs_dX_le u hGM hG
  have eflux : (dX (4 * u ^ 3 + 2 * u * dX (dX u) - dX u ^ 2)).1 p
      = 12 * (u.1 p * (u.1 p * (dX u).1 p)) + 2 * (u.1 p * (dX (dX (dX u))).1 p) := by
    have e : dX (4 * u ^ 3 + 2 * u * dX (dX u) - dX u ^ 2)
        = 12 * (u * (u * dX u)) + 2 * (u * dX (dX (dX u))) := by
      simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
        nsmul_eq_mul, derivation_ofNat, mul_zero, add_zero]
      push_cast
      ring
    rw [e]
    rfl
  have MG : 0 ≤ M * G := mul_nonneg M0 G0
  have MMG : 0 ≤ M ^ 2 * G := mul_nonneg (sq_nonneg _) G0
  refine ⟨?_, ?_, ?_⟩
  · change |u.1 p ^ 2| ≤ _
    rw [pow_two]
    refine (abs_mul_le_mul b0 a0).trans ?_
    nlinarith
  · rw [eflux]
    refine
      (abs_add_le_add
        (abs_mul_le_mul (abs_natCast_le 12) (abs_mul_le_mul b0 (abs_mul_le_mul b0 a1)))
      (abs_mul_le_mul (abs_natCast_le 2) (abs_mul_le_mul b0 a3))).trans ?_
    nlinarith
  · change |4 * u.1 p ^ 3 + 2 * u.1 p * (dX (dX u)).1 p - (dX u).1 p ^ 2| ≤ _
    rw [show 4 * u.1 p ^ 3 = 4 * (u.1 p * (u.1 p * u.1 p)) by ring, pow_two, mul_assoc 2]
    refine
      (abs_sub_le_add
        (abs_add_le_add
          (abs_mul_le_mul (abs_natCast_le 4) (abs_mul_le_mul b0 (abs_mul_le_mul b0 a0)))
      (abs_mul_le_mul (abs_natCast_le 2) (abs_mul_le_mul b0 a2))) (abs_mul_le_mul b1 a1)).trans ?_
    nlinarith

/-- The density and flux of the energy law are bounded by a multiple of the bound of `u` and
its derivatives. -/
private theorem exists_energy_bounds (u : smoothPlane) (M : ℝ) :
    ∃ C : ℝ, ∀ p : ℝ × ℝ, ∀ G ≤ M, (∀ k ≤ 4, |fstDeriv^[k] u p| ≤ G) →
      |(2 * u ^ 3 - dX u ^ 2 : smoothPlane).1 p| ≤ C * G ∧
        |(dX (9 * u ^ 4 + 6 * u ^ 2 * dX (dX u) - 12 * u * dX u ^ 2
      - 2 * dX u * dX (dX (dX u)) + dX (dX u) ^ 2)).1 p| ≤ C * G ∧
        |(9 * u ^ 4 + 6 * u ^ 2 * dX (dX u) - 12 * u * dX u ^ 2
      - 2 * dX u * dX (dX (dX u)) + dX (dX u) ^ 2 : smoothPlane).1 p| ≤ C * G := by
  refine ⟨100 * M ^ 3 + 100 * M ^ 2 + 100 * M + 1, fun p G hGM hG => ?_⟩
  obtain ⟨G0, M0, ⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, a4⟩ := abs_dX_le u hGM hG
  have eflux : (dX (9 * u ^ 4 + 6 * u ^ 2 * dX (dX u) - 12 * u * dX u ^ 2
        - 2 * dX u * dX (dX (dX u)) + dX (dX u) ^ 2)).1 p
      = 36 * (u.1 p * (u.1 p * (u.1 p * (dX u).1 p)))
        + 6 * (u.1 p * (u.1 p * (dX (dX (dX u))).1 p))
        - 12 * (u.1 p * ((dX u).1 p * (dX (dX u)).1 p))
        - 12 * ((dX u).1 p * ((dX u).1 p * (dX u).1 p))
        - 2 * ((dX u).1 p * (dX (dX (dX (dX u)))).1 p) := by
    have e : dX (9 * u ^ 4 + 6 * u ^ 2 * dX (dX u) - 12 * u * dX u ^ 2
          - 2 * dX u * dX (dX (dX u)) + dX (dX u) ^ 2)
        = 36 * (u * (u * (u * dX u))) + 6 * (u * (u * dX (dX (dX u))))
          - 12 * (u * (dX u * dX (dX u))) - 12 * (dX u * (dX u * dX u))
          - 2 * (dX u * dX (dX (dX (dX u)))) := by
      simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
        nsmul_eq_mul, derivation_ofNat, mul_zero, add_zero]
      push_cast
      ring
    rw [e]
    rfl
  have MG : 0 ≤ M * G := mul_nonneg M0 G0
  have MMG : 0 ≤ M ^ 2 * G := mul_nonneg (sq_nonneg _) G0
  have MMMG : 0 ≤ M ^ 3 * G := mul_nonneg (pow_nonneg M0 _) G0
  refine ⟨?_, ?_, ?_⟩
  · change |2 * u.1 p ^ 3 - (dX u).1 p ^ 2| ≤ _
    rw [show 2 * u.1 p ^ 3 = 2 * (u.1 p * (u.1 p * u.1 p)) by ring, pow_two]
    refine
      (abs_sub_le_add (abs_mul_le_mul (abs_natCast_le 2) (abs_mul_le_mul b0 (abs_mul_le_mul b0 a0)))
        (abs_mul_le_mul b1 a1)).trans ?_
    nlinarith
  · rw [eflux]
    refine (abs_sub_le_add (abs_sub_le_add (abs_sub_le_add (abs_add_le_add
      (abs_mul_le_mul (abs_natCast_le 36)
        (abs_mul_le_mul b0 (abs_mul_le_mul b0 (abs_mul_le_mul b0 a1))))
      (abs_mul_le_mul (abs_natCast_le 6) (abs_mul_le_mul b0 (abs_mul_le_mul b0 a3))))
      (abs_mul_le_mul (abs_natCast_le 12) (abs_mul_le_mul b0 (abs_mul_le_mul b1 a2))))
      (abs_mul_le_mul (abs_natCast_le 12) (abs_mul_le_mul b1 (abs_mul_le_mul b1 a1))))
      (abs_mul_le_mul (abs_natCast_le 2) (abs_mul_le_mul b1 a4))).trans ?_
    nlinarith
  · change |9 * u.1 p ^ 4 + 6 * u.1 p ^ 2 * (dX (dX u)).1 p
        - 12 * u.1 p * (dX u).1 p ^ 2
        - 2 * (dX u).1 p * (dX (dX (dX u))).1 p + (dX (dX u)).1 p ^ 2| ≤ _
    rw [show 9 * u.1 p ^ 4 = 9 * (u.1 p * (u.1 p * (u.1 p * u.1 p))) by ring,
      show 6 * u.1 p ^ 2 * (dX (dX u)).1 p
        = 6 * (u.1 p * (u.1 p * (dX (dX u)).1 p)) by ring,
      show 12 * u.1 p * (dX u).1 p ^ 2 = 12 * (u.1 p * ((dX u).1 p * (dX u).1 p)) by ring,
      mul_assoc 2, pow_two]
    refine (abs_add_le_add (abs_sub_le_add (abs_sub_le_add (abs_add_le_add
      (abs_mul_le_mul (abs_natCast_le 9)
        (abs_mul_le_mul b0 (abs_mul_le_mul b0 (abs_mul_le_mul b0 a0))))
      (abs_mul_le_mul (abs_natCast_le 6) (abs_mul_le_mul b0 (abs_mul_le_mul b0 a2))))
      (abs_mul_le_mul (abs_natCast_le 12) (abs_mul_le_mul b0 (abs_mul_le_mul b1 a1))))
      (abs_mul_le_mul (abs_natCast_le 2) (abs_mul_le_mul b1 a3))) (abs_mul_le_mul b2 a2)).trans ?_
    nlinarith

/-- **The integrals over the whole line are constant** for solutions that decay; the integrals
exist. -/
theorem kdv_integrals_decaying (u : smoothPlane) (h : IsKdVSolution u) (hu : HasKdVDecay u)
    (s t : ℝ) :
    ((Integrable fun x => u.1 (x, s)) ∧ ∫ x, u.1 (x, s) = ∫ x, u.1 (x, t)) ∧
      ((Integrable fun x => u.1 (x, s) ^ 2) ∧ ∫ x, u.1 (x, s) ^ 2 = ∫ x, u.1 (x, t) ^ 2) ∧
      (Integrable fun x => 2 * u.1 (x, s) ^ 3 - (dX u).1 (x, s) ^ 2) ∧
        ∫ x, (2 * u.1 (x, s) ^ 3 - (dX u).1 (x, s) ^ 2)
          = ∫ x, (2 * u.1 (x, t) ^ 3 - (dX u).1 (x, t) ^ 2) := by
  -- a common form of the three bounds
  have common : ∀ (ρ j : smoothPlane), dT ρ + dX j = 0 →
      (∀ M : ℝ, ∃ C : ℝ, ∀ p : ℝ × ℝ, ∀ G ≤ M, (∀ k ≤ 4, |fstDeriv^[k] u p| ≤ G) →
        |ρ.1 p| ≤ C * G ∧ |(dX j).1 p| ≤ C * G ∧ |j.1 p| ≤ C * G) →
      (Integrable fun x => ρ.1 (x, s)) ∧ ∫ x, ρ.1 (x, s) = ∫ x, ρ.1 (x, t) := by
    intro ρ j hρ hC
    refine integral_line_const hρ (fun T => ?_) s t
    obtain ⟨g, hg, htop, hbot, ⟨M, hM⟩, hb⟩ := hu T
    obtain ⟨C, hC⟩ := hC M
    refine ⟨fun x => C * g x, hg.const_mul C, by simpa using htop.const_mul C,
      by simpa using hbot.const_mul C, fun x t ht => hC (x, t) (g x) (hM x) (hb x t ht)⟩
  exact ⟨common u _ (kdv_mass_law u h) (exists_mass_bounds u),
    common (u ^ 2) _ (kdv_momentum_law u h) (exists_momentum_bounds u),
    common _ _ (kdv_energy_law u h) (exists_energy_bounds u)⟩

/-! ### The solitary waves decay -/

private theorem iterate_fstDeriv_kdvSoliton (c x₀ : ℝ) (k : ℕ) :
    fstDeriv^[k] (kdvSoliton c x₀) = fun p => c / 2 * (√c / 2) ^ k
      * iteratedDeriv k (fun y => (cosh y ^ 2)⁻¹) (√c / 2 * (p.1 - c * p.2 - x₀)) := by
  induction k with
  | zero =>
    funext p
    simp [kdvSoliton, div_eq_mul_inv]
  | succ k ih =>
    have smooth : ContDiff ℝ ∞ fun y : ℝ => (cosh y ^ 2)⁻¹ :=
      (contDiff_cosh.pow 2).inv fun y => pow_ne_zero 2 (cosh_pos y).ne'
    have diff : Differentiable ℝ (iteratedDeriv k fun y => (cosh y ^ 2)⁻¹) :=
      smooth.differentiable_iteratedDeriv k (mod_cast ENat.natCast_lt_top k)
    rw [Function.iterate_succ_apply', ih]
    funext p
    have inner : HasDerivAt (fun s => √c / 2 * (s - c * p.2 - x₀)) (√c / 2) p.1 := by
      simpa using (((hasDerivAt_id p.1).sub_const (c * p.2)).sub_const x₀).const_mul (√c / 2)
    refine fstDeriv_eq_of_hasDerivAt ?_ ?_
    · refine (diff.comp ?_).const_mul _ p
      exact ((differentiable_fst.sub (differentiable_snd.const_mul c)).sub_const x₀).const_mul _
    · refine (((diff _).hasDerivAt.comp p.1 inner).const_mul _).congr_deriv ?_
      rw [iteratedDeriv_succ, pow_succ]
      ring

/-- **The solitary waves decay** in the sense of `HasKdVDecay`. -/
theorem hasKdVDecay_kdvSoliton {c : ℝ} (hc : 0 < c) (x₀ : ℝ) : HasKdVDecay (kdvSoliton c x₀) := by
  intro T
  set κ := √c / 2 with hκ
  have κ0 : 0 < κ := div_pos (sqrt_pos.2 hc) two_pos
  choose C C0 hC using fun k => exists_abs_iteratedDeriv_inv_cosh_pow_le 2 k
  set B := ∑ k ∈ Finset.range 5, c / 2 * κ ^ k * C k with hB
  set A := κ * (c * T + |x₀|) with hA
  have term : ∀ k, 0 ≤ c / 2 * κ ^ k * C k := fun k =>
    mul_nonneg (mul_nonneg (by linarith) (pow_nonneg κ0.le _)) (C0 k)
  have B0 : 0 ≤ B := Finset.sum_nonneg fun k _ => term k
  set K := B * (2 * cosh A) ^ 2 with hK
  refine ⟨fun x => K * (cosh (κ * x) ^ 2)⁻¹, ?_, ?_, ?_, ⟨K, fun x => ?_⟩,
    fun x t ht k hk => ?_⟩
  · refine ((integrable_inv_cosh_sq (inv_pos.2 κ0) 0).const_mul K).congr
      (Eventually.of_forall fun x => ?_)
    simp only [sub_zero, div_inv_eq_mul, mul_comm x]
  · simpa using ((tendsto_inv_cosh_sq_cocompact κ0.ne').mono_left atTop_le_cocompact).const_mul K
  · simpa using ((tendsto_inv_cosh_sq_cocompact κ0.ne').mono_left atBot_le_cocompact).const_mul K
  · exact mul_le_of_le_one_right (mul_nonneg B0 (sq_nonneg _))
      (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_cosh _)))
  · set a := κ * (c * t + x₀) with ha
    have arg : κ * (x - c * t - x₀) = κ * x - a := by
      rw [ha]
      ring
    have aA : |a| ≤ |A| := by
      have T0 : 0 ≤ T := (abs_nonneg t).trans ht
      rw [ha, hA, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (abs_add_le _ _).trans (le_trans ?_ (le_abs_self _))
      rw [abs_mul, abs_of_pos hc]
      exact add_le_add (mul_le_mul_of_nonneg_left ht hc.le) le_rfl
    have shift : (cosh (κ * x - a) ^ 2)⁻¹ ≤ (2 * cosh A) ^ 2 * (cosh (κ * x) ^ 2)⁻¹ := by
      have h := (inv_cosh_sub_le (κ * x) a).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cosh_le_cosh.2 aA) zero_le_two)
          (inv_nonneg.2 (cosh_pos _).le))
      have := pow_le_pow_left₀ (inv_nonneg.2 (cosh_pos _).le) h 2
      rwa [mul_pow, inv_pow, inv_pow] at this
    have coef : c / 2 * κ ^ k * C k ≤ B :=
      Finset.single_le_sum (fun k _ => term k) (Finset.mem_range.2 (by omega))
    have pos : 0 ≤ c / 2 * κ ^ k := mul_nonneg (by linarith) (pow_nonneg κ0.le _)
    rw [iterate_fstDeriv_kdvSoliton, ← hκ]
    simp only [arg]
    rw [abs_mul, abs_of_nonneg pos]
    refine (mul_le_mul_of_nonneg_left (hC k _) pos).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul coef shift (inv_nonneg.2 (sq_nonneg _)) B0).trans (le_of_eq ?_)
    rw [hK, mul_assoc]

end PhysicsMath.ClassicalFieldTheory.KortewegDeVries
