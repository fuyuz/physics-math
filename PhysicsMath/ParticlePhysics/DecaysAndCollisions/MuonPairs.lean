module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.GoldenRuleFrames
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.VMinusA

/-!
# Pairs of muons from electrons and positrons, `e⁺e⁻ → μ⁺μ⁻`

The exchange of one photon between the current of the electrons, which have no mass here, and the
current of the produced pair gives the amplitude

`(e²/s) [v̄(b) γ^α u(a)] [ū(c) γ_α v(d)]`,

where `a`, `b` are the momenta of the electron and the positron, `s = (a + b)²`, and `c`, `d` those
of the pair of mass `μ`. In the centre of momentum frame `a = (√s/2, k)` and `b = (√s/2, -k)`.
For massless particles the average of the square over the initial spins is `e⁴ (1 + cos² θ)`, the
distribution of a spin ½. The cross section is

`σ = (4πα²/(3s)) √(1 - 4μ²/s) (1 + 2μ²/s)`, `α = e²/(4π)`.

## Physical assumptions
The golden rule (`Postulates.lean`); the free Dirac equation for the four particles. The amplitude
`photonAmplitude`, the exchange of one photon, is an input.

## Main definitions
- `photonAmplitude`, `photonSquare`

## Main results
- `photonSquare_eq`: `¼ ∑ |amplitude|² = (8e⁴/s²) [(a·c)(b·d) + (a·d)(b·c) + μ² (a·b)]`
- `photonSquare_massless`: `e⁴ (1 + cos² θ)`
- `isCrossSection_muonPair_iff`: **the cross section**

## Not covered
The mass of the electron, radiative corrections, the exchange of the Z boson, which matters near
and above its mass, and polarized beams.

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §5.1
- J. D. Bjorken, S. D. Drell, *Relativistic Quantum Mechanics*, Ch. 7
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex MeasureTheory Filter Set Metric Real PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
open scoped Topology ComplexConjugate RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The amplitude of one photon, `g [v̄_b γ^α u_a] [ū_c γ_α v_d]`, with `g = e²/s` for
`e⁺e⁻ → μ⁺μ⁻`. -/
noncomputable def photonAmplitude (γ : Fin 4 → Matrix n n ℂ) (g : ℝ) (vb ua uc vd : n → ℂ) :
    ℂ :=
  (g : ℂ) * ∑ α, (metricSign α : ℂ) * diracBar γ vb (γ α) ua * diracBar γ uc (γ α) vd

/-- The square of the amplitude, averaged over the spins of the electron and the positron and
summed over those of the final particles, of momenta `p` and `q`. -/
noncomputable def photonSquare (γ : Fin 4 → Matrix n n ℂ) (g : ℝ) (vb ua : Fin 2 → n → ℂ)
    (uc vd : Momentum → Fin 2 → n → ℂ) (p q : Momentum) : ℝ :=
  4⁻¹ * ∑ a, ∑ b, ∑ c, ∑ d, normSq (photonAmplitude γ g (vb a) (ua b) (uc p c) (vd q d))

/-- **The sum over the spins**: `¼ ∑ |amplitude|² =
8 g² [(a·c)(b·d) + (a·d)(b·c) + μ² (a·b)]`. -/
theorem photonSquare_eq (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (g μ : ℝ)
    (k : Momentum) {ua vb : Fin 2 → n → ℂ} (hua : IsSpinorPair γ 0 (fourMomentum 0 k) ua)
    (hvb : IsSpinorPair γ 0 (fourMomentum 0 (-k)) vb) {uc vd : Momentum → Fin 2 → n → ℂ}
    (huc : ∀ p, IsSpinorPair γ μ (fourMomentum μ p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ (-μ) (fourMomentum μ q) (vd q)) (p q : Momentum) :
    photonSquare γ g vb ua uc vd p q
      = 8 * g ^ 2 *
        (minkowski (fourMomentum 0 k) (fourMomentum μ p)
            * minkowski (fourMomentum 0 (-k)) (fourMomentum μ q)
          + minkowski (fourMomentum 0 k) (fourMomentum μ q)
            * minkowski (fourMomentum 0 (-k)) (fourMomentum μ p)
          + μ ^ 2 * minkowski (fourMomentum 0 k) (fourMomentum 0 (-k))) := by
  set a := fourMomentum 0 k with ha
  set b := fourMomentum 0 (-k) with hb
  set c := fourMomentum μ p with hc
  set d := fourMomentum μ q with hd
  set S : ℝ := ∑ i, ∑ j, ∑ l, ∑ m, normSq (∑ α, (metricSign α : ℂ)
    * diracBar γ (vb i) (γ α) (ua j) * diracBar γ (uc p l) (γ α) (vd q m)) with hS
  have h1 : photonSquare γ g vb ua uc vd p q = 4⁻¹ * (g ^ 2 * S) := by
    have hg : ∀ z : ℂ, normSq ((g : ℂ) * z) = g ^ 2 * normSq z := fun z => by
      rw [normSq_mul, normSq_ofReal, sq]
    simp only [photonSquare, photonAmplitude, hg]
    simp only [hS, Finset.mul_sum]
  have h2 : S = 32 * (minkowski a c * minkowski b d + minkowski a d * minkowski b c
      + μ ^ 2 * minkowski a b) := by
    apply ofReal_injective
    rw [hS, sum_normSq_current_mul_current h]
    have ea := spinSum_fourMomentum h hcard (by rfl) hua
    have eb := spinSum_fourMomentum h hcard (by rfl) hvb
    have ec := spinSum_fourMomentum h hcard (by rfl) (huc p)
    have ed := spinSum_fourMomentum h hcard (by rw [neg_sq]) (hvd q)
    rw [← ha] at ea
    rw [← hb] at eb
    rw [← hc] at ec
    rw [← hd] at ed
    rw [← contract_vector a b c d μ]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    have hm : ∀ ν : Fin 4, metricSign ν * metricSign ν = 1 := fun ν => by
      fin_cases ν <;> simp [metricSign]
    have key : ∀ c X Y : ℂ, c * c = 1 → c * (c * X) * (c * Y) = c * X * Y :=
      fun c X Y hc => by linear_combination (c * X * Y) * hc
    have hab : ((metricSign α * metricSign β : ℝ) : ℂ)
        * ((metricSign α * metricSign β : ℝ) : ℂ) = 1 := by
      rw [← ofReal_mul, mul_mul_mul_comm, hm, hm, one_mul, ofReal_one]
    have e1 : (γ α * spinSum γ ua * diracAdjoint γ (γ β) * spinSum γ vb).trace
        = ((metricSign α * metricSign β : ℝ) : ℂ)
          * (slash γ (unitFour α) * (slash γ a + ((0 : ℝ) : ℂ) • 1) * slash γ (unitFour β)
            * (slash γ b + ((0 : ℝ) : ℂ) • 1)).trace := by
      rw [diracAdjoint_gamma h, ea, eb, gamma_eq_smul_slash (γ := γ) α,
        gamma_eq_smul_slash (γ := γ) β, unitFour, unitFour]
      simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, ofReal_mul]
      ring
    have e2 : (γ α * spinSum γ (vd q) * diracAdjoint γ (γ β) * spinSum γ (uc p)).trace
        = ((metricSign α * metricSign β : ℝ) : ℂ)
          * (slash γ (unitFour α) * (slash γ d + (-(μ : ℂ)) • 1) * slash γ (unitFour β)
            * (slash γ c + (μ : ℂ) • 1)).trace := by
      rw [diracAdjoint_gamma h, ec, ed, gamma_eq_smul_slash (γ := γ) α,
        gamma_eq_smul_slash (γ := γ) β, unitFour, unitFour, ofReal_neg]
      simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, ofReal_mul]
      ring
    rw [e1, e2, trace_vector_current h.toIsClifford hcard,
      trace_vector_current h.toIsClifford hcard, ofReal_zero, mul_zero, zero_mul, add_zero]
    exact key _ _ _ hab
  rw [h1, h2]
  ring

/-- The square of the amplitude in the centre of momentum frame:
`(4e⁴/s) (E² + μ² + (n·p)²)` for the final momenta `p`, `-p` and the direction `n` of the
beam. -/
theorem photonSquare_cm (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (e μ : ℝ) {s : ℝ}
    (hs : 0 < s) {k : Momentum} (hk : ‖k‖ = √s / 2) {ua vb : Fin 2 → n → ℂ}
    (hua : IsSpinorPair γ 0 (fourMomentum 0 k) ua)
    (hvb : IsSpinorPair γ 0 (fourMomentum 0 (-k)) vb) {uc vd : Momentum → Fin 2 → n → ℂ}
    (huc : ∀ p, IsSpinorPair γ μ (fourMomentum μ p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ (-μ) (fourMomentum μ q) (vd q)) (p : Momentum) :
    photonSquare γ (e ^ 2 / s) vb ua uc vd p (-p)
      = 4 * e ^ 4 / s * (particleEnergy μ p ^ 2 + μ ^ 2 + ⟪(√s / 2)⁻¹ • k, p⟫ ^ 2) := by
  have hw : 0 < √s / 2 := div_pos (sqrt_pos.2 hs) two_pos
  have hsq : (√s) ^ 2 = s := sq_sqrt hs.le
  have hE : particleEnergy 0 k = √s / 2 := by
    rw [particleEnergy, shellEnergy_zero_left (norm_nonneg _), hk]
  rw [photonSquare_eq h hcard _ μ k hua hvb huc hvd]
  simp only [minkowski_fourMomentum, particleEnergy_neg, hE, inner_neg_left, inner_neg_right,
    neg_neg, real_inner_self_eq_norm_sq, hk, real_inner_smul_left, sub_neg_eq_add]
  have hsq0 : √s ≠ 0 := (sqrt_pos.2 hs).ne'
  have hs2 : s = √s ^ 2 := hsq.symm
  generalize √s = w at hs2 hsq0 ⊢
  subst hs2
  field_simp
  ring

/-- **The distribution of spin ½**: for massless particles the square of the amplitude is
`e⁴ (1 + cos² θ)`, where `θ` is the angle between the beam and the produced particles. -/
theorem photonSquare_massless (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (e : ℝ)
    {s : ℝ} (hs : 0 < s) {k p : Momentum} (hk : ‖k‖ = √s / 2) (hp : ‖p‖ = √s / 2)
    {ua vb : Fin 2 → n → ℂ} (hua : IsSpinorPair γ 0 (fourMomentum 0 k) ua)
    (hvb : IsSpinorPair γ 0 (fourMomentum 0 (-k)) vb) {uc vd : Momentum → Fin 2 → n → ℂ}
    (huc : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (vd q)) :
    photonSquare γ (e ^ 2 / s) vb ua uc vd p (-p)
      = e ^ 4 * (1 + (⟪k, p⟫ / (‖k‖ * ‖p‖)) ^ 2) := by
  have hsq : (√s) ^ 2 = s := sq_sqrt hs.le
  have hsq0 : √s ≠ 0 := (sqrt_pos.2 hs).ne'
  rw [photonSquare_cm h hcard e 0 hs hk hua hvb huc (by simpa only [neg_zero] using hvd),
    particleEnergy, shellEnergy_zero_left (norm_nonneg _), hp, hk, real_inner_smul_left]
  have hs2 : s = √s ^ 2 := hsq.symm
  generalize √s = w at hs2 hsq0 ⊢
  subst hs2
  field_simp
  ring

/-- The golden rule for a multiple `K` of the square of the amplitude. -/
theorem isCrossSection_photon_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (e K : ℝ) {s μ σ : ℝ} (hμ : 0 ≤ μ) (hs : 4 * μ ^ 2 < s) {k : Momentum}
    (hk : ‖k‖ = √s / 2) {ua vb : Fin 2 → n → ℂ}
    (hua : IsSpinorPair γ 0 (fourMomentum 0 k) ua)
    (hvb : IsSpinorPair γ 0 (fourMomentum 0 (-k)) vb) {uc vd : Momentum → Fin 2 → n → ℂ}
    (huc : ∀ p, IsSpinorPair γ μ (fourMomentum μ p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ (-μ) (fourMomentum μ q) (vd q)) :
    IsCrossSection s μ μ (fun p q => K * photonSquare γ (e ^ 2 / s) vb ua uc vd p q) σ
      ↔ σ = K * (4 * π * (e ^ 2 / (4 * π)) ^ 2 / (3 * s) * √(1 - 4 * μ ^ 2 / s)
          * (1 + 2 * μ ^ 2 / s)) := by
  have hs0 : 0 < s := (mul_nonneg (by norm_num) (sq_nonneg μ)).trans_lt hs
  have hsq : (√s) ^ 2 = s := sq_sqrt hs0.le
  have hrt : 0 < √s := sqrt_pos.2 hs0
  have hμs : 2 * μ < √s := by
    refine (pow_lt_pow_iff_left₀ (mul_nonneg zero_le_two hμ) hrt.le two_ne_zero).1 ?_
    rw [hsq, mul_pow]
    linarith
  set c : ℝ := K * e ^ 4 / s with hc
  set u : Momentum := (√s / 2)⁻¹ • k with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, hk, norm_inv, Real.norm_of_nonneg (div_pos hrt two_pos).le,
      inv_mul_cancel₀ (div_pos hrt two_pos).ne']
  set f : ℝ → ℝ := fun r => c * (shellEnergy μ r ^ 2 + μ ^ 2 + r ^ 2 / 3) / shellEnergy μ r ^ 2
    with hf
  set R : ℝ → ℝ := fun E => √(E ^ 2 / 4 - μ ^ 2) with hR
  set density : Momentum → ℝ := fun p =>
    c * (shellEnergy μ ‖p‖ ^ 2 + μ ^ 2 + ⟪u, p⟫ ^ 2) / shellEnergy μ ‖p‖ ^ 2 with hdensity
  have hdens : ∀ p : Momentum, K * photonSquare γ (e ^ 2 / s) vb ua uc vd p (-p)
      / (4 * particleEnergy μ p * particleEnergy μ (-p)) = density p := by
    intro p
    rw [photonSquare_cm h hcard e μ hs0 hk hua hvb huc hvd, particleEnergy_neg, particleEnergy,
      hdensity, hc]
    simp only [hu]
    rcases eq_or_ne (shellEnergy μ ‖p‖) 0 with h0 | h0
    · simp [h0]
    · field_simp
  have hfr : Continuous fun r => r ^ 2 * f r := by
    rcases eq_or_ne μ 0 with h0 | h0
    · have : (fun r => r ^ 2 * f r) = fun r => c * (4 / 3) * r ^ 2 := by
        funext r
        have h1 : shellEnergy μ r ^ 2 = r ^ 2 := by rw [shellEnergy_sq, h0]; ring
        simp only [hf, h1]
        rcases eq_or_ne r 0 with hr | hr
        · simp [hr]
        · rw [h0]
          field_simp
          ring
      rw [this]
      fun_prop
    · have hpos : ∀ r, shellEnergy μ r ^ 2 ≠ 0 := fun r => by
        rw [shellEnergy_sq]
        exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero h0)).ne'
      rw [hf]
      exact (continuous_pow 2).mul (Continuous.div (by fun_prop) (by fun_prop) hpos)
  -- the density as a function of the length of the momentum and of the angle
  set g : ℝ → ℝ → ℝ := fun r z =>
    c * (shellEnergy μ r ^ 2 + μ ^ 2 + r ^ 2 * z ^ 2) / shellEnergy μ r ^ 2 with hg
  have hgm : Measurable (Function.uncurry g) := by
    have h1 : Measurable fun x : ℝ × ℝ => shellEnergy μ x.1 ^ 2 :=
      Continuous.measurable (by fun_prop)
    have h2 : Measurable fun x : ℝ × ℝ => x.1 ^ 2 * x.2 ^ 2 :=
      Continuous.measurable (by fun_prop)
    exact (((h1.add_const _).add h2).const_mul _).div h1
  have hgb : ∀ ρ, ∃ C, ∀ r z, 0 < r → r ≤ ρ → z ∈ Icc (-1 : ℝ) 1 → r ^ 2 * |g r z| ≤ C := by
    refine fun ρ => ⟨ρ ^ 2 * (3 * |c|), fun r z hr hrρ hz => ?_⟩
    have h1 : r ^ 2 ≤ shellEnergy μ r ^ 2 := by
      rw [shellEnergy_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have h2 : μ ^ 2 ≤ shellEnergy μ r ^ 2 := by
      rw [shellEnergy_sq]
      exact le_add_of_nonneg_left (sq_nonneg _)
    have h3 : r ^ 2 * z ^ 2 ≤ r ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one z).2 (abs_le.2 hz))
    have h4 : (shellEnergy μ r ^ 2 + μ ^ 2 + r ^ 2 * z ^ 2) / shellEnergy μ r ^ 2 ≤ 3 :=
      div_le_of_le_mul₀ (sq_nonneg _) (by norm_num) (by linarith)
    have h5 : 0 ≤ (shellEnergy μ r ^ 2 + μ ^ 2 + r ^ 2 * z ^ 2) / shellEnergy μ r ^ 2 := by
      positivity
    have h6 : g r z
        = c * ((shellEnergy μ r ^ 2 + μ ^ 2 + r ^ 2 * z ^ 2) / shellEnergy μ r ^ 2) :=
      mul_div_assoc _ _ _
    rw [h6, abs_mul, abs_of_nonneg h5, mul_comm 3]
    exact mul_le_mul (pow_le_pow_left₀ hr.le hrρ 2) (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) h5) (sq_nonneg _)
  have hgd : ∀ p : Momentum, p ≠ 0 → density p = g ‖p‖ (⟪u, p⟫ / ‖p‖) := by
    intro p hp
    have h : ‖p‖ ^ 2 * (⟪u, p⟫ / ‖p‖) ^ 2 = ⟪u, p⟫ ^ 2 := by
      rw [← mul_pow, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hp)]
    simp only [hdensity, hg, h]
  have hang : ∀ r, ∫ z in (-1 : ℝ)..1, g r z = 2 * f r := by
    intro r
    simp only [hg, hf, div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    ring
  have hG : ContinuousAt (fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, g r z) (R (√s)) := by
    have h : (fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, g r z) = fun r => 2 * (r ^ 2 * f r) := by
      funext r
      rw [hang, mul_left_comm]
    rw [h]
    exact (continuous_const.mul hfr).continuousAt
  have hstates : ∀ᶠ E in 𝓝 (√s),
      {p : Momentum | particleEnergy μ p + particleEnergy μ (-p) ≤ E} = closedBall 0 (R E) := by
    filter_upwards [eventually_gt_nhds hμs] with E hE
    have hE0 : 0 < E := (mul_nonneg zero_le_two hμ).trans_lt hE
    have hE2 : 0 ≤ E ^ 2 / 4 - μ ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg zero_le_two hμ) hE.le 2
      rw [mul_pow] at this
      linarith
    ext p
    rw [mem_ofPred_eq, mem_closedBall_zero_iff, particleEnergy_neg, ← two_mul,
      ← le_div_iff₀' two_pos, particleEnergy, shellEnergy, sqrt_le_iff, hR]
    simp only
    rw [le_sqrt (norm_nonneg _) hE2, div_pow, le_sub_iff_add_le]
    norm_num
    exact fun _ => (half_pos hE0).le
  have hR2 : 0 < (√s) ^ 2 / 4 - μ ^ 2 := by
    rw [hsq]
    linarith
  have hR0 : 0 < R (√s) := sqrt_pos.2 hR2
  have hderiv : HasDerivAt R (√s / (4 * R (√s))) (√s) := by
    have h1 := (((hasDerivAt_pow 2 (√s)).div_const 4).sub_const (μ ^ 2)).sqrt hR2.ne'
    refine h1.congr_deriv ?_
    simp only [hR, Nat.cast_ofNat]
    rw [show 2 - 1 = 1 from rfl, pow_one]
    have := (sqrt_pos.2 hR2).ne'
    field_simp
  have hrule : IsCrossSection s μ μ (fun p q => K * photonSquare γ (e ^ 2 / s) vb ua uc vd p q)
      ((2 * s)⁻¹ * ((2 * π) ^ 2)⁻¹
        * (4 * π * (R (√s) ^ 2 * f (R (√s)) * (√s / (4 * R (√s)))))) := by
    have h := isGoldenRate_two_body_angle (F := 2 * s) (E₀ := √s)
      (total := fun p : Momentum => particleEnergy μ p + particleEnergy μ (-p))
      (density := density) (g := g) hu1 hgm hgb hgd hG hderiv hR0 hstates fun E => ⟨E, fun p hp => by
        rw [mem_closedBall_zero_iff]
        have h1 := norm_le_particleEnergy μ p
        have h2 := particleEnergy_nonneg μ (-p)
        exact (le_add_of_le_of_nonneg h1 h2).trans hp⟩
    rw [hang] at h
    have e : (2 * s)⁻¹ * ((2 * π) ^ 2)⁻¹
          * (2 * π * (R (√s) ^ 2 * (2 * f (R (√s))) * (√s / (4 * R (√s)))))
        = (2 * s)⁻¹ * ((2 * π) ^ 2)⁻¹
          * (4 * π * (R (√s) ^ 2 * f (R (√s)) * (√s / (4 * R (√s))))) := by ring
    rw [e] at h
    unfold IsCrossSection
    rw [funext hdens]
    exact h
  have hval : (2 * s)⁻¹ * ((2 * π) ^ 2)⁻¹
        * (4 * π * (R (√s) ^ 2 * f (R (√s)) * (√s / (4 * R (√s)))))
      = K * (4 * π * (e ^ 2 / (4 * π)) ^ 2 / (3 * s) * √(1 - 4 * μ ^ 2 / s)
          * (1 + 2 * μ ^ 2 / s)) := by
    have hRs : R (√s) ^ 2 = s / 4 - μ ^ 2 := by
      rw [hR]
      simp only
      rw [sq_sqrt hR2.le, hsq]
    have hE : shellEnergy μ (R (√s)) ^ 2 = s / 4 := by
      rw [shellEnergy_sq, hRs, sub_add_cancel]
    have hβ : √(1 - 4 * μ ^ 2 / s) = 2 * R (√s) / √s := by
      have h1 : 1 - 4 * μ ^ 2 / s = (2 * R (√s) / √s) ^ 2 := by
        rw [div_pow, mul_pow, hRs, hsq]
        field_simp
        ring
      rw [h1, sqrt_sq (div_nonneg (mul_nonneg zero_le_two hR0.le) hrt.le)]
    have hfR : f (R (√s)) = c * (s / 4 + μ ^ 2 + (s / 4 - μ ^ 2) / 3) / (s / 4) := by
      simp only [hf, hE, hRs]
    have hR0' := hR0.ne'
    have hrt' := hrt.ne'
    rw [hfR, hβ, hc]
    have h1 : R (√s) ^ 2 * (K * e ^ 4 / s * (s / 4 + μ ^ 2 + (s / 4 - μ ^ 2) / 3) / (s / 4))
          * (√s / (4 * R (√s)))
        = R (√s) * (K * e ^ 4 / s * (s / 4 + μ ^ 2 + (s / 4 - μ ^ 2) / 3) / (s / 4))
          * √s / 4 := by
      field_simp
    have h2 : (2 * R (√s) / √s) = 2 * R (√s) * √s / s := by
      rw [div_eq_div_iff hrt' hs0.ne', mul_assoc (2 * R (√s)), ← sq, hsq]
    rw [h1, h2]
    field_simp
    ring
  rw [hval] at hrule
  exact ⟨fun h1 => h1.hasDerivAt.unique hrule.hasDerivAt, fun h1 => h1 ▸ hrule⟩

/-- **The cross section of `e⁺e⁻ → μ⁺μ⁻`**: for `s > 4μ²` the golden rule holds exactly for
`σ = (4πα²/(3s)) √(1 - 4μ²/s) (1 + 2μ²/s)` with `α = e²/(4π)`. -/
theorem isCrossSection_muonPair_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (e : ℝ) {s μ σ : ℝ} (hμ : 0 ≤ μ) (hs : 4 * μ ^ 2 < s) {k : Momentum} (hk : ‖k‖ = √s / 2)
    {ua vb : Fin 2 → n → ℂ} (hua : IsSpinorPair γ 0 (fourMomentum 0 k) ua)
    (hvb : IsSpinorPair γ 0 (fourMomentum 0 (-k)) vb) {uc vd : Momentum → Fin 2 → n → ℂ}
    (huc : ∀ p, IsSpinorPair γ μ (fourMomentum μ p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ (-μ) (fourMomentum μ q) (vd q)) :
    IsCrossSection s μ μ (photonSquare γ (e ^ 2 / s) vb ua uc vd) σ
      ↔ σ = 4 * π * (e ^ 2 / (4 * π)) ^ 2 / (3 * s) * √(1 - 4 * μ ^ 2 / s)
          * (1 + 2 * μ ^ 2 / s) := by
  have h1 := isCrossSection_photon_iff (σ := σ) h hcard e 1 hμ hs hk hua hvb huc hvd
  simp only [one_mul] at h1
  exact h1

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
