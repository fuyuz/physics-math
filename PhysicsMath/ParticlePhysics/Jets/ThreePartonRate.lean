module

public import PhysicsMath.Mathematics.ThreeShellFractions
public import PhysicsMath.ParticlePhysics.Jets.ThreePartons

/-!
# The rate of `γ* → q q̄ g` and the distribution of the energies

The golden rule with the squared amplitude of `ThreePartons.lean`. The rate without gluon of a
virtual photon of the energy `√s` is `Γ₀ = 3 (eQ)² √s/(4π)`. With a gluon the states are
described by the fractions `xᵢ = 2Eᵢ/√s` of the energy, `x₁ + x₂ + x₃ = 2`; the phase space is
uniform in the triangle `xᵢ ≤ 1`, and the rate to final states with `(x₁, x₂)` in a set `S` is

`Γ₀ (C_F α_s/2π) ∫_S (x₁² + x₂²)/((1-x₁)(1-x₂)) dx₁ dx₂`, `α_s = g²/4π`, `C_F = 4/3`.

For `x₂ → 1`, the gluon parallel to the quark, the integrand becomes that of the branching
`q → q g` (`Partons/Splitting.lean`) with a pole `1/(1-x₂)`; for a soft gluon it is a product of
two poles. Its integral over the whole triangle diverges. For a gluon of spin zero, with the
coupling `g'`, the distribution is `(C_F α'/4π) x₃²/((1-x₁)(1-x₂))`, which has no soft
divergence.

## Physical assumptions
The golden rule (`DecaysAndCollisions/Postulates.lean`), the free Dirac equation, and the
amplitudes of `ThreePartons.lean` (inputs).

## Main definitions
- `bornRate`, `partonTriangle`, `gluonSquare`

## Main results
- `isDecayRate_quarkPair_iff`: `Γ₀`
- `isDecayRate_threePartons_iff`: **the distribution of the energies**
- `isDecayRate_scalarGluon_iff`: the same for spin zero
- `isDecayRate_massiveGluon_iff`: the rate for a gluon with a mass, in closed form
- `tendsto_collinear`, `tendsto_soft`, `tendsto_soft_scalar`, `not_integrableOn_vectorPoles`

## Not covered
Hadronization, higher orders, the running of `α_s`, polarized beams and the orientation of the
plane of the event with respect to them, the masses of the quarks.

## References
- J. Ellis, M. K. Gaillard, G. G. Ross, *Search for gluons in e⁺e⁻ annihilation*,
  Nucl. Phys. B **111**, 253 (1976)
- R. Brandelik et al. (TASSO), *Evidence for planar events in e⁺e⁻ annihilation at high
  energies*, Phys. Lett. B **86**, 243 (1979)
- R. K. Ellis, W. J. Stirling, B. R. Webber, *QCD and Collider Physics* (1996)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Jets

open Matrix Complex MeasureTheory Filter Set Metric Real PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions PhysicsMath.ParticlePhysics.Partons
open scoped Topology ENNReal

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The rate without gluon, of the virtual photon of energy `√s` into a quark of charge `eQ`
(`e` stands for the product) and its antiquark, with three colours. -/
noncomputable def bornRate (e s : ℝ) : ℝ := 3 * e ^ 2 * √s / (4 * π)

/-- The triangle `x₁, x₂, x₃ ≤ 1` of the fractions of three massless particles. -/
def partonTriangle : Set (ℝ × ℝ) := regulatedTriangle 0

theorem mem_partonTriangle {x : ℝ × ℝ} :
    x ∈ partonTriangle ↔ x.1 ≤ 1 ∧ x.2 ≤ 1 ∧ 1 ≤ x.1 + x.2 := by
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [and_iff_right (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))]
  constructor <;> intro h <;> linarith

theorem cutTriangle_subset_partonTriangle {y : ℝ} (hy : 0 ≤ y) :
    cutTriangle y ⊆ partonTriangle := fun x ⟨h1, h2, h3⟩ =>
  mem_partonTriangle.2 ⟨by linarith, by linarith, by linarith⟩

/-! ### The golden rule -/

/-- **The rate without gluon** is `Γ₀ = 3 (eQ)² √s/(4π)`. -/
theorem isDecayRate_quarkPair_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (e : ℝ)
    {s Γ : ℝ} (hs : 0 < s) {u v : Momentum → Fin 2 → n → ℂ}
    (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hv : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (v p)) :
    IsDecayRate₂ (√s) 0 0 (fun p q => quarkPairSquare γ e (u p) (v q)) Γ ↔ Γ = bornRate e s := by
  have hsq : ∀ p : Momentum, quarkPairSquare γ e (u p) (v (-p)) = 48 * e ^ 2 * ‖p‖ ^ 2 :=
    fun p => quarkPairSquare_momenta h hcard e (spinSum_massless h hcard (hu p))
      (spinSum_massless h hcard (hv (-p)))
  set density : Momentum → ℝ := fun p => quarkPairSquare γ e (u p) (v (-p))
    / (4 * particleEnergy 0 p * particleEnergy 0 (-p)) with hdensity
  have hd : ∀ p, density p = if p = 0 then 0 else 12 * e ^ 2 := by
    intro p
    simp only [hdensity, hsq, particleEnergy_massless, norm_neg]
    split_ifs with hp
    · simp [hp]
    · have := (norm_pos_iff.2 hp).ne'
      field_simp
      ring
  have hrule : IsDecayRate₂ (√s) 0 0 (fun p q => quarkPairSquare γ e (u p) (v q))
      (bornRate e s) := by
    have key := isGoldenRate_two_body (F := 2 * √s) (E₀ := √s) (R' := 1 / 2) (C := 12 * e ^ 2)
      (total := fun p => particleEnergy 0 p + particleEnergy 0 (-p)) (density := density)
      (f := fun _ => 12 * e ^ 2) (R := fun E => E / 2) ?_ ?_ ?_ (by fun_prop)
      ((hasDerivAt_id (√s)).div_const 2) (half_pos (sqrt_pos.2 hs)) ?_ ?_
    · refine (?_ : _ = bornRate e s) ▸ key
      have hr : √s ^ 2 = s := sq_sqrt hs.le
      have := (sqrt_pos.2 hs).ne'
      have := pi_ne_zero
      rw [bornRate]
      field_simp
      ring_nf
    · intro p
      simp only [particleEnergy_massless, norm_neg]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [funext hd]
      exact Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
    · intro p
      rw [hd]
      split_ifs
      · rw [norm_zero]
        positivity
      · rw [Real.norm_of_nonneg (by positivity)]
    · filter_upwards with E
      ext p
      rw [mem_ofPred_eq, mem_closedBall_zero_iff, particleEnergy_massless,
        particleEnergy_massless, norm_neg]
      constructor <;> intro h <;> linarith
    · intro r hr
      have hae : ∀ᵐ p : Momentum ∂volume.restrict (closedBall 0 r), density p = 12 * e ^ 2 := by
        refine ae_restrict_of_ae ?_
        filter_upwards [Measure.ae_ne volume (0 : Momentum)] with p hp
        rw [hd, ite_eq_right hp]
      rw [integral_congr_ae hae, setIntegral_const, Measure.real,
        EuclideanSpace.volume_closedBall_fin_three,
        intervalIntegral.integral_mul_const, integral_pow, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr,
        ENNReal.toReal_ofReal (by positivity)]
      push_cast
      ring
  exact hrule.iff_eq

/-- **The golden rule for two massless particles and one of mass `μ`** in the fractions of the
energy: if the squared amplitude is `f E x` for the total energy `E` and the fractions `x`, and
`h E = (E²/4) ∫ f E x dx` over the region of the fractions is continuous, then the rate is
`h(√s)/(64 π³ √s)`. -/
theorem isDecayRate₃_of_fractions {s μ : ℝ} (hμ : 0 ≤ μ) (hμs : μ < √s)
    {f : ℝ → ℝ × ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    {W : Momentum → Momentum → ℝ}
    (hW : ∀ p q, 0 < totalEnergy μ p q → W p q = f (totalEnergy μ p q) (energyFractions μ p q))
    (hf0 : ∀ T, 0 < T → μ ≤ T → ∀ x ∈ regulatedTriangle (μ ^ 2 / T ^ 2), 0 ≤ f T x)
    (hint : ∀ T, 0 < T → μ ≤ T → IntegrableOn (f T) (regulatedTriangle (μ ^ 2 / T ^ 2)))
    {h : ℝ → ℝ} (hh : Continuous h) (hhf : ∀ T, 0 < T → μ ≤ T →
      h T = T ^ 2 / 4 * ∫ x in regulatedTriangle (μ ^ 2 / T ^ 2), f T x) :
    IsDecayRate₃ (√s) 0 0 μ W (h (√s) / (64 * π ^ 3 * √s)) := by
  set total : Momentum × Momentum → ℝ := fun x =>
    particleEnergy 0 x.1 + particleEnergy 0 x.2 + particleEnergy μ (-x.1 - x.2) with htotal
  set den : Momentum × Momentum → ℝ := fun x =>
    8 * particleEnergy 0 x.1 * particleEnergy 0 x.2 * particleEnergy μ (-x.1 - x.2) with hden
  set density : Momentum × Momentum → ℝ := fun x => W x.1 x.2 / den x with hdensity
  set G : ℝ × ℝ × ℝ → ℝ := fun e => f (e.1 + e.2.1 + e.2.2)
    (2 * e.1 / (e.1 + e.2.1 + e.2.2), 2 * e.2.1 / (e.1 + e.2.1 + e.2.2)) with hG
  have hGm : Measurable G := by
    refine hf.comp (Measurable.prodMk (by fun_prop) ?_)
    exact Measurable.prodMk (Measurable.div (by fun_prop) (by fun_prop))
      (Measurable.div (by fun_prop) (by fun_prop))
  have htm : Measurable total := Continuous.measurable (by fun_prop)
  have hdenm : Measurable den := Continuous.measurable (by fun_prop)
  have hn : ∀ x : Momentum × Momentum,
      particleEnergy μ (-x.1 - x.2) = shellEnergy μ ‖x.1 + x.2‖ := fun x => by
    rw [particleEnergy, neg_sub_left, norm_neg, add_comm]
  have htot : ∀ x, total x = ‖x.1‖ + ‖x.2‖ + shellEnergy μ ‖x.1 + x.2‖ := fun x => by
    simp only [htotal, particleEnergy_massless, hn]
  -- the density as a function of the energies
  have hdG : ∀ x, density x = G (‖x.1‖, ‖x.2‖, shellEnergy μ ‖x.1 + x.2‖) / den x := by
    intro x
    rcases eq_or_ne (den x) 0 with h0 | h0
    · simp only [hdensity, h0, div_zero]
    have hp : ‖x.1‖ ≠ 0 := fun e => h0 (by
      simp only [hden, particleEnergy_massless, e, mul_zero, zero_mul])
    have hT : 0 < totalEnergy μ x.1 x.2 :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (by rw [particleEnergy_massless]; exact (norm_nonneg _).lt_of_ne' hp)
        (particleEnergy_nonneg _ _)) (particleEnergy_nonneg _ _)
    have e : totalEnergy μ x.1 x.2 = ‖x.1‖ + ‖x.2‖ + shellEnergy μ ‖x.1 + x.2‖ := htot x
    simp only [hdensity, hW _ _ hT, energyFractions, e, hG]
  have hshell : ∀ x : Momentum × Momentum, 0 < total x →
      (‖x.1‖, ‖x.2‖, shellEnergy μ ‖x.1 + x.2‖) ∈ energyTriangle 0 0 μ ∧ μ ≤ total x := by
    intro x _
    have h0 : ∀ r : ℝ, 0 ≤ r → shellRadius 0 r = r := fun r hr => by
      rw [shellRadius, zero_pow two_ne_zero, sub_zero, sqrt_sq hr]
    have h3 : μ ≤ shellEnergy μ ‖x.1 + x.2‖ :=
      le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    refine ⟨⟨norm_nonneg _, norm_nonneg _, h3, ?_, ?_⟩, ?_⟩
    · dsimp only
      rw [h0 _ (norm_nonneg _), h0 _ (norm_nonneg _), shellRadius_shellEnergy μ (norm_nonneg _),
        ← norm_neg x.2, ← sub_neg_eq_add]
      exact abs_norm_sub_norm_le _ _
    · dsimp only
      rw [h0 _ (norm_nonneg _), h0 _ (norm_nonneg _), shellRadius_shellEnergy μ (norm_nonneg _)]
      exact norm_add_le _ _
    · rw [htot]
      exact h3.trans (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have h0 : ∀ x, 0 ≤ density x := by
    intro x
    have hden0 : 0 ≤ den x := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (particleEnergy_nonneg _ _)) (particleEnergy_nonneg _ _)) (particleEnergy_nonneg _ _)
    rcases eq_or_ne (den x) 0 with hz | hz
    · simp only [hdensity, hz, div_zero, le_refl]
    have hp : ‖x.1‖ ≠ 0 := fun e => hz (by
      simp only [hden, particleEnergy_massless, e, mul_zero, zero_mul])
    have hT : 0 < total x := by
      rw [htot]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        ((norm_nonneg _).lt_of_ne' hp) (norm_nonneg _)) (shellEnergy_nonneg _ _)
    obtain ⟨hmem, hμT⟩ := hshell x hT
    rw [hdG]
    refine div_nonneg ?_ hden0
    have e : total x = ‖x.1‖ + ‖x.2‖ + shellEnergy μ ‖x.1 + x.2‖ := htot x
    rw [hG]
    simp only [← e]
    refine hf0 _ hT hμT _ ((mem_energyTriangle_fractions_iff hμ hT hμT _ _).1 ?_)
    have e1 : total x / 2 * (2 * ‖x.1‖ / total x) = ‖x.1‖ := by field_simp
    have e2 : total x / 2 * (2 * ‖x.2‖ / total x) = ‖x.2‖ := by field_simp
    rw [e1, e2, show total x - ‖x.1‖ - ‖x.2‖ = shellEnergy μ ‖x.1 + x.2‖ by rw [e]; ring]
    exact hmem
  have hdm : Measurable density := by
    rw [funext hdG]
    exact (hGm.comp (Continuous.measurable (by fun_prop))).div hdenm
  -- the integral over the states below the energy `E`
  have hlint : ∀ E, μ ≤ E → ∫⁻ x in {x | total x ≤ E}, ENNReal.ofReal (density x)
      = ENNReal.ofReal (π ^ 2 * ∫ T in μ..E, h T) := by
    intro E hE
    set F : ℝ × ℝ × ℝ → ℝ≥0∞ := fun e => ENNReal.ofReal (G e) with hF
    have hFm : Measurable F := hGm.ennreal_ofReal
    have hTm : MeasurableSet {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E} :=
      measurableSet_le (by fun_prop) measurable_const
    have h1 : ∫⁻ x in {x | total x ≤ E}, ENNReal.ofReal (density x)
        = ∫⁻ x : Momentum × Momentum,
          {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E}.indicator F
            (shellEnergy 0 ‖x.1‖, shellEnergy 0 ‖x.2‖, shellEnergy μ ‖x.1 + x.2‖)
          * ENNReal.ofReal (8 * shellEnergy 0 ‖x.1‖ * shellEnergy 0 ‖x.2‖
            * shellEnergy μ ‖x.1 + x.2‖)⁻¹ := by
      rw [← lintegral_indicator (measurableSet_le htm measurable_const)]
      refine lintegral_congr fun x => ?_
      simp only [shellEnergy_zero_left (norm_nonneg _)]
      have e : den x = 8 * ‖x.1‖ * ‖x.2‖ * shellEnergy μ ‖x.1 + x.2‖ := by
        simp only [hden, particleEnergy_massless, hn]
      by_cases hx : total x ≤ E
      · rw [indicator_of_mem (show x ∈ {x | total x ≤ E} from hx),
          indicator_of_mem (show (‖x.1‖, ‖x.2‖, shellEnergy μ ‖x.1 + x.2‖)
            ∈ {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E} from (htot x).symm.trans_le hx),
          hdG, ← e, div_eq_mul_inv, ENNReal.ofReal_mul' (inv_nonneg.2 (e ▸ mul_nonneg
            (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _))
            (shellEnergy_nonneg _ _)))]
      · rw [indicator_of_notMem (show x ∉ {x | total x ≤ E} from hx),
          indicator_of_notMem (show (‖x.1‖, ‖x.2‖, shellEnergy μ ‖x.1 + x.2‖)
            ∉ {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E} from
              fun h => hx ((htot x).trans_le h)), zero_mul]
    have hh0 : ∀ T ∈ Ioc μ E, 0 ≤ h T := fun T hT => by
      have hT0 : 0 < T := hμ.trans_lt hT.1
      rw [hhf T hT0 hT.1.le]
      exact mul_nonneg (by positivity) (setIntegral_nonneg
        (isClosed_regulatedTriangle _).measurableSet (hf0 T hT0 hT.1.le))
    have h2 : ∫⁻ T in Ioc μ E, ENNReal.ofReal (T ^ 2 / 4)
          * ∫⁻ x in regulatedTriangle (μ ^ 2 / T ^ 2),
            F (T / 2 * x.1, T / 2 * x.2, T - T / 2 * x.1 - T / 2 * x.2)
        = ∫⁻ T in Ioc μ E, ENNReal.ofReal (h T) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun T hT => ?_
      have hT0 : 0 < T := hμ.trans_lt hT.1
      have e : ∀ x : ℝ × ℝ, F (T / 2 * x.1, T / 2 * x.2, T - T / 2 * x.1 - T / 2 * x.2)
          = ENNReal.ofReal (f T x) := fun x => by
        have e1 : T / 2 * x.1 + T / 2 * x.2 + (T - T / 2 * x.1 - T / 2 * x.2) = T := by ring
        have e2 : 2 * (T / 2 * x.1) / T = x.1 := by field_simp
        have e3 : 2 * (T / 2 * x.2) / T = x.2 := by field_simp
        simp only [hF, hG, e1, e2, e3]
      simp only [e]
      rw [hhf T hT0 hT.1.le, ENNReal.ofReal_mul (by positivity),
        ofReal_integral_eq_lintegral_ofReal (hint T hT0 hT.1.le)
          ((ae_restrict_iff' (isClosed_regulatedTriangle _).measurableSet).2
            (ae_of_all _ (hf0 T hT0 hT.1.le)))]
    rw [h1, lintegral_three_shells le_rfl le_rfl hμ (hFm.indicator hTm),
      setLIntegral_indicator hTm, inter_comm, setLIntegral_energyTriangle_fractions hμ hFm, h2,
      ← ofReal_integral_eq_lintegral_ofReal (hh.integrableOn_Ioc)
        ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hh0)),
      intervalIntegral.integral_of_le hE, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hh0' : ∀ E, μ ≤ E → 0 ≤ ∫ T in μ..E, h T := fun E hE => by
    rw [intervalIntegral.integral_of_le hE]
    refine setIntegral_nonneg measurableSet_Ioc fun T hT => ?_
    have hT0 : 0 < T := hμ.trans_lt hT.1
    rw [hhf T hT0 hT.1.le]
    exact mul_nonneg (by positivity) (setIntegral_nonneg
      (isClosed_regulatedTriangle _).measurableSet (hf0 T hT0 hT.1.le))
  have hInt : ∀ E, IntegrableOn density {x | total x ≤ E} := by
    intro E
    have hbig : IntegrableOn density {x | total x ≤ max E μ} := by
      refine ⟨hdm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0), hlint _ (le_max_right _ _)]
      exact ENNReal.ofReal_lt_top
    exact hbig.mono_set fun x (hx : _ ≤ E) => hx.trans (le_max_left _ _)
  refine ⟨hInt, ?_⟩
  have hd := ((hh.integral_hasStrictDerivAt μ (√s)).hasDerivAt.const_mul (π ^ 2)).const_mul
    ((2 * √s)⁻¹ * ((2 * π) ^ (3 * 3 - 4))⁻¹)
  refine HasDerivAt.congr_deriv (hd.congr_of_eventuallyEq ?_) ?_
  · filter_upwards [eventually_gt_nhds hμs] with E hE
    change (2 * √s)⁻¹ * ((2 * π) ^ (3 * 3 - 4))⁻¹ * ∫ x in {x | total x ≤ E}, density x = _
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hdm.aestronglyMeasurable,
      hlint E hE.le, ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) (hh0' E hE.le))]
  · have := pi_ne_zero
    have := (hμ.trans_lt hμs).ne'
    rw [show 3 * 3 - 4 = 5 from rfl]
    field_simp
    ring

/-! ### Three partons -/

/-- The squared amplitude of `γ* → q q̄ g` for the momenta `p` of the quark and `q` of the
antiquark, the gluon of mass `μ` having `-p - q`; `u`, `v` are the spinors and `c = eQg`. -/
noncomputable def gluonSquare (γ : Fin 4 → Matrix n n ℂ) (c μ : ℝ)
    (u v : Momentum → Fin 2 → n → ℂ) (p q : Momentum) : ℝ :=
  threePartonSquare γ c (fourMomentum 0 p) (fourMomentum 0 q) (fourMomentum μ (-p - q)) (u p) (v q)

/-- The rate with the shape `κ G` of massless partons restricted to the fractions in `S`. -/
private theorem isDecayRate₃_cut {s κ Γ : ℝ} (hs : 0 < s) (hκ : 0 ≤ κ) {G : ℝ × ℝ → ℝ}
    (hG : Measurable G) (hG0 : ∀ x ∈ partonTriangle, 0 ≤ G x) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) [DecidablePred (· ∈ S)] (hint : IntegrableOn G (partonTriangle ∩ S))
    {W : Momentum → Momentum → ℝ}
    (hW : ∀ p q, 0 < totalEnergy 0 p q → W p q
      = if energyFractions 0 p q ∈ S then κ * G (energyFractions 0 p q) else 0) :
    IsDecayRate₃ (√s) 0 0 0 W Γ
      ↔ Γ = κ * √s / (256 * π ^ 3) * ∫ x in partonTriangle ∩ S, G x := by
  set I := ∫ x in partonTriangle ∩ S, G x with hI
  have hr : 0 < √s := sqrt_pos.2 hs
  have e0 : ∀ T : ℝ, (0 : ℝ) ^ 2 / T ^ 2 = 0 := fun T => by
    rw [zero_pow two_ne_zero, zero_div]
  have key := isDecayRate₃_of_fractions (s := s) (μ := 0) le_rfl hr
    (f := fun _ x => S.indicator (fun x => κ * G x) x) (W := W)
    (h := fun T => T ^ 2 / 4 * (κ * I))
    (((hG.const_mul κ).indicator hS).comp measurable_snd)
    (fun p q hE => by rw [hW p q hE, indicator_apply])
    (fun T _ _ x hx => by
      rw [e0] at hx
      exact indicator_apply_nonneg fun _ => mul_nonneg hκ (hG0 x hx))
    (fun T _ _ => by
      rw [e0, IntegrableOn, integrable_indicator_iff hS, IntegrableOn,
        Measure.restrict_restrict hS, inter_comm]
      exact hint.const_mul κ)
    (by fun_prop)
    (fun T _ _ => by
      rw [e0, setIntegral_indicator hS, integral_const_mul]
      rfl)
  have e : (√s) ^ 2 / 4 * (κ * I) / (64 * π ^ 3 * √s) = κ * √s / (256 * π ^ 3) * I := by
    have := hr.ne'
    field_simp
    ring
  rw [e] at key
  exact key.iff_eq

theorem measurable_vectorPoles : Measurable vectorPoles := by
  unfold vectorPoles
  fun_prop

theorem measurable_scalarPoles : Measurable scalarPoles := by
  unfold scalarPoles
  fun_prop

theorem vectorPoles_nonneg {x : ℝ × ℝ} (hx : x ∈ partonTriangle) : 0 ≤ vectorPoles x := by
  obtain ⟨h1, h2, -⟩ := mem_partonTriangle.1 hx
  exact div_nonneg (by positivity) (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))

theorem scalarPoles_nonneg {x : ℝ × ℝ} (hx : x ∈ partonTriangle) : 0 ≤ scalarPoles x := by
  obtain ⟨h1, h2, -⟩ := mem_partonTriangle.1 hx
  exact div_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))

/-- **The distribution of the energies of the three partons**: the rate to final states with the
fractions `(x₁, x₂)` in `S`, away from the edges `xᵢ = 1`, is
`Γ₀ (C_F α_s/2π) ∫_S (x₁² + x₂²)/((1-x₁)(1-x₂))`. -/
theorem isDecayRate_threePartons_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (e g : ℝ) {s Γ : ℝ} (hs : 0 < s) {u v : Momentum → Fin 2 → n → ℂ}
    (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hv : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (v p)) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) [DecidablePred (· ∈ S)] (hS1 : ∀ x ∈ S, x.1 ≠ 1 ∧ x.2 ≠ 1)
    (hint : IntegrableOn vectorPoles (partonTriangle ∩ S)) :
    IsDecayRate₃ (√s) 0 0 0 (fun p q => if energyFractions 0 p q ∈ S
        then gluonSquare γ (e * g) 0 u v p q else 0) Γ
      ↔ Γ = bornRate e s * (colourFactor * (g ^ 2 / (4 * π)) / (2 * π)
        * ∫ x in partonTriangle ∩ S, vectorPoles x) := by
  rw [isDecayRate₃_cut hs (κ := 32 * (e * g) ^ 2) (by positivity) measurable_vectorPoles
    (fun x => vectorPoles_nonneg) hS hint fun p q hE => ?_]
  · refine Eq.congr_right ?_
    have := pi_ne_zero
    rw [bornRate, colourFactor]
    field_simp
    ring
  · split_ifs with hx
    · obtain ⟨h1, h2⟩ := hS1 _ hx
      rw [gluonSquare, threePartonSquare_momenta h hcard _ (spinSum_massless h hcard (hu p))
        (spinSum_massless h hcard (hv q)) hE h1 h2, zero_pow two_ne_zero, zero_div]
      simp only [regulatedPoles, vectorPoles, add_zero, zero_mul, sub_zero]
    · rfl

/-- **The gluon of spin zero**, with the coupling `g'`: the distribution is
`(C_F α'/4π) x₃²/((1-x₁)(1-x₂))`. -/
theorem isDecayRate_scalarGluon_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (e g : ℝ) {s Γ : ℝ} (hs : 0 < s) {u v : Momentum → Fin 2 → n → ℂ}
    (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hv : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (v p)) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) [DecidablePred (· ∈ S)] (hS1 : ∀ x ∈ S, x.1 ≠ 1 ∧ x.2 ≠ 1)
    (hint : IntegrableOn scalarPoles (partonTriangle ∩ S)) :
    IsDecayRate₃ (√s) 0 0 0 (fun p q => if energyFractions 0 p q ∈ S
        then scalarPartonSquare γ (e * g) (fourMomentum 0 p) (fourMomentum 0 q)
          (fourMomentum 0 (-p - q)) (u p) (v q) else 0) Γ
      ↔ Γ = bornRate e s * (colourFactor * (g ^ 2 / (4 * π)) / (4 * π)
        * ∫ x in partonTriangle ∩ S, scalarPoles x) := by
  rw [isDecayRate₃_cut hs (κ := 16 * (e * g) ^ 2) (by positivity) measurable_scalarPoles
    (fun x => scalarPoles_nonneg) hS hint fun p q hE => ?_]
  · refine Eq.congr_right ?_
    have := pi_ne_zero
    rw [bornRate, colourFactor]
    field_simp
    ring
  · split_ifs with hx
    · obtain ⟨h1, h2⟩ := hS1 _ hx
      rw [scalarPartonSquare_momenta h hcard _ (spinSum_massless h hcard (hu p))
        (spinSum_massless h hcard (hv q)) hE h1 h2]
    · rfl

/-- **The rate with a gluon of mass `μ`**: finite without a cut,
`Γ₀ (C_F α_s/2π) regulatedCut(μ²/s)`. -/
theorem isDecayRate_massiveGluon_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (e g : ℝ) {s μ Γ : ℝ} (hμ : 0 < μ) (hμs : μ < √s) {u v : Momentum → Fin 2 → n → ℂ}
    (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hv : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (v p)) :
    IsDecayRate₃ (√s) 0 0 μ (gluonSquare γ (e * g) μ u v) Γ
      ↔ Γ = bornRate e s * (colourFactor * (g ^ 2 / (4 * π)) / (2 * π)
        * regulatedCut (μ ^ 2 / s)) := by
  have hr : 0 < √s := hμ.trans hμs
  have hs : 0 < s := sqrt_pos.1 hr
  set κ := 32 * (e * g) ^ 2 with hκ
  have hβ : ∀ T : ℝ, 0 < T → μ ≤ T → 0 < μ ^ 2 / T ^ 2 ∧ μ ^ 2 / T ^ 2 ≤ 1 :=
    fun T hT hμT => ⟨div_pos (pow_pos hμ 2) (pow_pos hT 2),
      (div_le_one (pow_pos hT 2)).2 (pow_le_pow_left₀ hμ.le hμT 2)⟩
  have hM : ∀ T : ℝ, 0 < max T μ := fun T => hμ.trans_le (le_max_right _ _)
  have key := isDecayRate₃_of_fractions (s := s) (μ := μ) hμ.le hμs
    (f := fun T x => κ * regulatedPoles (μ ^ 2 / T ^ 2) x) (W := gluonSquare γ (e * g) μ u v)
    (h := fun T => max T μ ^ 2 / 4 * (κ * regulatedCut (μ ^ 2 / max T μ ^ 2)))
    (by
      unfold regulatedPoles Function.uncurry
      fun_prop)
    (fun p q hE => by
      -- a massive gluon keeps both quarks below half of the energy
      have hlt : ∀ r r' : Momentum, ‖r + r'‖ = ‖p + q‖ → ‖r‖ + ‖r'‖ = ‖p‖ + ‖q‖ →
          2 * ‖r‖ / totalEnergy μ p q ≠ 1 := by
        intro r r' h1 h2 hc
        rw [div_eq_one_iff_eq hE.ne'] at hc
        have h3 : ‖p + q‖ < particleEnergy μ (-p - q) := by
          rw [particleEnergy, neg_sub_left, norm_neg, add_comm q]
          refine lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (pow_pos hμ 2))
        have h4 : ‖r‖ - ‖r'‖ ≤ ‖p + q‖ := by
          have := norm_sub_norm_le r (-r')
          rwa [norm_neg, sub_neg_eq_add, h1] at this
        rw [totalEnergy, particleEnergy_massless, particleEnergy_massless] at hc
        linarith
      exact threePartonSquare_momenta h hcard _ (spinSum_massless h hcard (hu p))
        (spinSum_massless h hcard (hv q)) hE (hlt p q rfl rfl)
        (hlt q p (by rw [add_comm]) (add_comm _ _)))
    (fun T hT hμT x hx => mul_nonneg (by positivity) (regulatedPoles_nonneg (hβ T hT hμT).1.le hx))
    (fun T hT hμT => (integrableOn_regulatedPoles (hβ T hT hμT).1).const_mul κ)
    (by
      have h1 : Continuous fun T : ℝ => max T μ ^ 2 := by fun_prop
      refine (h1.div_const 4).mul (continuous_const.mul ?_)
      exact continuousOn_regulatedCut.comp_continuous
        (continuous_const.div h1 fun T => (pow_pos (hM T) 2).ne')
        fun T => div_pos (pow_pos hμ 2) (pow_pos (hM T) 2))
    (fun T hT hμT => by
      rw [max_eq_left hμT, integral_const_mul,
        integral_regulatedTriangle (hβ T hT hμT).1 (hβ T hT hμT).2])
  have e : max (√s) μ ^ 2 / 4 * (κ * regulatedCut (μ ^ 2 / max (√s) μ ^ 2))
      / (64 * π ^ 3 * √s) = bornRate e s * (colourFactor * (g ^ 2 / (4 * π)) / (2 * π)
        * regulatedCut (μ ^ 2 / s)) := by
    rw [max_eq_left hμs.le, sq_sqrt hs.le]
    have := pi_ne_zero
    have := hr.ne'
    have hsr : s = √s ^ 2 := (sq_sqrt hs.le).symm
    generalize regulatedCut (μ ^ 2 / s) = R
    rw [bornRate, colourFactor, hκ]
    field_simp
    rw [← hsr]
    ring
  rw [e] at key
  exact key.iff_eq

/-! ### The limits of the distribution -/

/-- **The collinear limit**: for `x₂ → 1`, the gluon parallel to the quark, `(1-x₂)` times the
distribution tends to `(α_s/2π) P(x₁)`, the rate of the branching `q → q g`. -/
theorem tendsto_collinear (α : ℝ) {z : ℝ} (hz : z ≠ 1) :
    Tendsto (fun x₂ => (1 - x₂) * (colourFactor * α / (2 * π) * vectorPoles (z, x₂)))
      (𝓝[≠] 1) (𝓝 (α / (2 * π) * splittingKernel z)) := by
  have hz' : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
  have h : Tendsto (fun x₂ : ℝ => colourFactor * α / (2 * π) * ((z ^ 2 + x₂ ^ 2) / (1 - z)))
      (𝓝[≠] 1) (𝓝 (colourFactor * α / (2 * π) * ((z ^ 2 + 1 ^ 2) / (1 - z)))) :=
    (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
  have e : colourFactor * α / (2 * π) * ((z ^ 2 + 1 ^ 2) / (1 - z))
      = α / (2 * π) * splittingKernel z := by
    rw [splittingKernel]
    ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x₂ (hx : x₂ ≠ 1)
  have : 1 - x₂ ≠ 0 := sub_ne_zero.2 hx.symm
  rw [vectorPoles]
  field_simp

private theorem tendsto_mul_poles (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    Tendsto (fun x : ℝ × ℝ => (1 - x.1) * (1 - x.2) * (F x / ((1 - x.1) * (1 - x.2))))
      (𝓝[{x | x.1 ≠ 1 ∧ x.2 ≠ 1}] (1, 1)) (𝓝 (F (1, 1))) := by
  refine (hF.tendsto (1, 1) |>.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x.1 ≠ 1 ∧ x.2 ≠ 1)
  rw [mul_div_cancel₀]
  exact mul_ne_zero (sub_ne_zero.2 hx.1.symm) (sub_ne_zero.2 hx.2.symm)

/-- **A soft gluon**, `x₁, x₂ → 1`: the distribution is a product of two poles. -/
theorem tendsto_soft :
    Tendsto (fun x : ℝ × ℝ => (1 - x.1) * (1 - x.2) * vectorPoles x)
      (𝓝[{x | x.1 ≠ 1 ∧ x.2 ≠ 1}] (1, 1)) (𝓝 2) := by
  have := tendsto_mul_poles (fun x => x.1 ^ 2 + x.2 ^ 2) (by fun_prop)
  norm_num at this
  exact this

/-- For spin zero the coefficient of the two poles vanishes: no soft divergence. -/
theorem tendsto_soft_scalar :
    Tendsto (fun x : ℝ × ℝ => (1 - x.1) * (1 - x.2) * scalarPoles x)
      (𝓝[{x | x.1 ≠ 1 ∧ x.2 ≠ 1}] (1, 1)) (𝓝 0) := by
  have := tendsto_mul_poles (fun x => (2 - x.1 - x.2) ^ 2) (by fun_prop)
  norm_num at this
  exact this

/-- The integral of the vector shape over the cut triangle grows without bound as the cut is
removed. -/
theorem tendsto_vectorCut_atTop : Tendsto vectorCut (𝓝[>] 0) atTop := by
  have hl : Tendsto (fun y => -Real.log y) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h1 : Tendsto (fun y => -Real.log y * (2 * -Real.log y - 3)) (𝓝[>] (0 : ℝ)) atTop :=
    hl.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _ (hl.const_mul_atTop two_pos))
  have h2 := (h1.atTop_add (tendsto_const_nhds (x := 5 / 2 - π ^ 2 / 3))).atTop_add
    tendsto_vectorCut_sub_logs
  refine h2.congr fun y => ?_
  ring

/-- **The distribution is not integrable**: without a cut the rate diverges. -/
theorem not_integrableOn_vectorPoles : ¬IntegrableOn vectorPoles partonTriangle := by
  intro h
  have hbig := tendsto_vectorCut_atTop.eventually_gt_atTop (∫ x in partonTriangle, vectorPoles x)
  obtain ⟨y, hy, hy'⟩ := (hbig.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num))).exists
  rw [← integral_cutTriangle_vectorPoles hy'.1 hy'.2.le] at hy
  refine hy.not_ge (setIntegral_mono_set h ?_
    (ae_of_all _ (cutTriangle_subset_partonTriangle hy'.1.le)))
  exact (ae_restrict_iff' (isClosed_regulatedTriangle 0).measurableSet).2
    (ae_of_all _ fun x => vectorPoles_nonneg)

end PhysicsMath.ParticlePhysics.Jets
