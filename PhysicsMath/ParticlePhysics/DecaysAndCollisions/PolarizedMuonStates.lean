module

public import PhysicsMath.Mathematics.AngleAveraging
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.PolarizedMuon
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.PolarizedMuonDalitz

/-!
# The final states of the decay of the polarized muon

The integral of the squared amplitude over the final states below a total energy, as an integral
over Dalitz's triangle, split into the parts with the angular factors `1 + cos θ` and
`1 - cos θ`, and these integrals. The mass of the electron is neglected. Preparation for
`PolarizedMuonRate.lean`.

## Physical assumptions
Those of `PolarizedMuon.lean`.

## Main definitions
- `polarizedMuonSquareOn S c`

## Main results
- `polarized_states_integral`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex MeasureTheory Filter Set Metric Real PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
open scoped Topology ENNReal RealInnerProductSpace

variable {m : Type*} [Fintype m] [DecidableEq m] {γ : Fin 4 → Matrix m m ℂ} {M : ℝ}
  {n : Momentum} {u : m → ℂ}

/-- The squared amplitude of the polarized muon restricted to the final states in which the energy
of the electron lies in `S` and the cosine of its angle to the spin is at most `c`. -/
noncomputable def polarizedMuonSquareOn (S : Set ℝ) [DecidablePred (· ∈ S)] (c : ℝ)
    (γ : Fin 4 → Matrix m m ℂ) (G : ℝ) (u : m → ℂ) (uν ue v : Momentum → Fin 2 → m → ℂ)
    (n p q : Momentum) : ℝ :=
  if particleEnergy 0 q ∈ S ∧ ⟪n, q⟫ / ‖q‖ ≤ c
  then polarizedMuonSquare γ G u uν ue v p q else 0

/-- The density of states of the decay, as a function of the momenta `p` of the muon neutrino
and `q` of the electron: the energies of the three particles are `|p|`, `|q|` and `|p + q|`. -/
private noncomputable def polarizedDensity (k c : ℝ) (S : Set ℝ) [DecidablePred (· ∈ S)]
    (n : Momentum) (x : Momentum × Momentum) : ℝ :=
  (if ‖x.2‖ ∈ S ∧ ⟪n, x.2⟫ / ‖x.2‖ ≤ c then
      k * (‖x.1‖ + ⟪n, x.1⟫) * ((‖x.2‖ + ‖x.1 + x.2‖) ^ 2 - ‖x.1‖ ^ 2)
    else 0) / (8 * ‖x.1‖ * ‖x.2‖ * ‖x.1 + x.2‖)

/-- The weight of the energies in the part `1 ± cos θ`, over the product of the energies. -/
private noncomputable def energyWeight (k σ : ℝ) (S : Set ℝ) (E : ℝ) (e : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  spinWeight k σ S E e * ENNReal.ofReal (8 * e.1 * e.2.1 * e.2.2)⁻¹

/-- The angular factor `(1 ± z)/2` of the electron, for the cosines `z ≤ c`. -/
private noncomputable def angleWeight (c σ : ℝ) : ℝ → ℝ≥0∞ :=
  (Iic c).indicator fun z => ENNReal.ofReal ((1 + σ * z) / 2)

private theorem measurable_energyWeight (k σ : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (E : ℝ) :
    Measurable (energyWeight k σ S E) :=
  (measurable_spinWeight k σ hS E).mul (by fun_prop)

private theorem measurable_angleWeight (c σ : ℝ) : Measurable (angleWeight c σ) :=
  Measurable.indicator (by fun_prop) measurableSet_Iic

/-- The three momenta form a triangle. -/
private theorem norm_fst_le (x : Momentum × Momentum) : ‖x.1‖ ≤ ‖x.2‖ + ‖x.1 + x.2‖ := by
  have := norm_sub_le (x.1 + x.2) x.2
  rw [add_sub_cancel_right] at this
  linarith

private theorem sq_sum_sub_sq_nonneg (x : Momentum × Momentum) :
    0 ≤ (‖x.2‖ + ‖x.1 + x.2‖) ^ 2 - ‖x.1‖ ^ 2 :=
  sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le x) 2)

private theorem norm_add_inner_bounds {n : Momentum} (hn : ‖n‖ = 1) (p : Momentum) :
    0 ≤ ‖p‖ + ⟪n, p⟫ ∧ ‖p‖ + ⟪n, p⟫ ≤ 2 * ‖p‖ := by
  have h1 := abs_le.1 (abs_real_inner_le_norm n p)
  rw [hn, one_mul] at h1
  constructor <;> linarith [h1.1, h1.2]

private theorem polarizedDensity_nonneg {k c : ℝ} (hk : 0 ≤ k) {S : Set ℝ}
    [DecidablePred (· ∈ S)] (hn : ‖n‖ = 1) (x : Momentum × Momentum) :
    0 ≤ polarizedDensity k c S n x := by
  refine div_nonneg ?_ (by positivity)
  split_ifs
  exacts [mul_nonneg (mul_nonneg hk (norm_add_inner_bounds hn x.1).1) (sq_sum_sub_sq_nonneg x),
    le_rfl]

private theorem measurable_polarizedDensity (k c : ℝ) {S : Set ℝ} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) (n : Momentum) : Measurable (polarizedDensity k c S n) := by
  refine (Measurable.ite ?_ (Continuous.measurable (by fun_prop))
    measurable_const).div (Continuous.measurable (by fun_prop))
  exact (hS.preimage (by fun_prop)).inter
    (measurableSet_le (by fun_prop : Measurable fun x : Momentum × Momentum =>
      ⟪n, x.2⟫ / ‖x.2‖) measurable_const)

/-- The density is bounded: the singularities at vanishing energies cancel. -/
private theorem polarizedDensity_le {k c : ℝ} (hk : 0 ≤ k) {S : Set ℝ} [DecidablePred (· ∈ S)]
    (hn : ‖n‖ = 1) (x : Momentum × Momentum) : polarizedDensity k c S n x ≤ k := by
  refine div_le_of_le_mul₀ (by positivity) hk ?_
  split_ifs
  swap
  · positivity
  have h1 : (‖x.2‖ + ‖x.1 + x.2‖) ^ 2 - ‖x.1‖ ^ 2 ≤ 4 * (‖x.2‖ * ‖x.1 + x.2‖) := by
    have h2 : ‖x.1 + x.2‖ - ‖x.2‖ ≤ ‖x.1‖ := by linarith [norm_add_le x.1 x.2]
    have h3 : ‖x.2‖ - ‖x.1 + x.2‖ ≤ ‖x.1‖ := by
      have := norm_sub_le (x.1 + x.2) x.1
      rw [add_sub_cancel_left] at this
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)]
  calc _ ≤ k * (2 * ‖x.1‖) * (4 * (‖x.2‖ * ‖x.1 + x.2‖)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (norm_add_inner_bounds hn x.1).2 hk) h1
          (sq_sum_sub_sq_nonneg x) (by positivity)
    _ = k * (8 * ‖x.1‖ * ‖x.2‖ * ‖x.1 + x.2‖) := by ring

/-- The weight of the lengths `(|p|, |p + q|)` of the momenta of the neutrinos at a fixed
momentum of length `b` of the electron, whose direction has the cosine `z` with the spin. -/
private noncomputable def neutrinoWeight (k c : ℝ) (S : Set ℝ) [DecidablePred (· ∈ S)]
    (E b z : ℝ) : ℝ × ℝ → ℝ≥0∞ :=
  {w : ℝ × ℝ | w.1 + b + w.2 ≤ E}.indicator fun w =>
    if b ∈ S ∧ z ≤ c then ENNReal.ofReal (k * ((b + w.2) ^ 2 - w.1 ^ 2))
      * ENNReal.ofReal (8 * w.1 * b * w.2)⁻¹ else 0

private theorem measurable_neutrinoWeight (k c : ℝ) (S : Set ℝ) [DecidablePred (· ∈ S)]
    (E b z : ℝ) : Measurable (neutrinoWeight k c S E b z) := by
  refine Measurable.indicator ?_ (measurableSet_le (by fun_prop) measurable_const)
  split_ifs
  · exact (Measurable.ennreal_ofReal (by fun_prop)).mul (by fun_prop)
  · exact measurable_const

/-- The density at a fixed momentum `q` of the electron is a function of the lengths `|p|` and
`|p + q|` times `|p| + n·p`. -/
private theorem indicator_polarizedDensity_eq {k c : ℝ} (hk0 : 0 ≤ k) {S : Set ℝ}
    [DecidablePred (· ∈ S)] (hn : ‖n‖ = 1) (E : ℝ) (p q : Momentum) :
    {x : Momentum × Momentum | ‖x.1‖ + ‖x.2‖ + ‖x.1 + x.2‖ ≤ E}.indicator
        (fun x => ENNReal.ofReal (polarizedDensity k c S n x)) (p, q)
      = neutrinoWeight k c S E ‖q‖ (⟪n, q⟫ / ‖q‖) (‖p‖, ‖p + q‖)
        * ENNReal.ofReal (‖p‖ + ⟪n, p⟫) := by
  set z : ℝ := ⟪n, q⟫ / ‖q‖ with hz
  unfold neutrinoWeight
  by_cases hx : ‖p‖ + ‖q‖ + ‖p + q‖ ≤ E
  swap
  · rw [indicator_of_notMem (show (p, q) ∉ {x : Momentum × Momentum |
        ‖x.1‖ + ‖x.2‖ + ‖x.1 + x.2‖ ≤ E} from hx)]
    rw [indicator_of_notMem (show (‖p‖, ‖p + q‖) ∉ {w : ℝ × ℝ | w.1 + ‖q‖ + w.2 ≤ E}
      from hx), zero_mul]
  rw [indicator_of_mem (show (p, q) ∈ {x : Momentum × Momentum |
      ‖x.1‖ + ‖x.2‖ + ‖x.1 + x.2‖ ≤ E} from hx)]
  rw [indicator_of_mem (show (‖p‖, ‖p + q‖) ∈ {w : ℝ × ℝ | w.1 + ‖q‖ + w.2 ≤ E} from hx),
    polarizedDensity]
  dsimp only
  rw [← hz]
  split_ifs with hcond
  swap
  · rw [zero_div, ENNReal.ofReal_zero, zero_mul]
  have h1 := (norm_add_inner_bounds hn p).1
  have h2 := sq_sum_sub_sq_nonneg (p, q)
  dsimp only at h2
  rw [← ENNReal.ofReal_mul (mul_nonneg hk0 h2), ← ENNReal.ofReal_mul
    (mul_nonneg (mul_nonneg hk0 h2) (by positivity))]
  congr 1
  ring

/-- The same with `n·p` replaced by the component along the momentum `q` of the electron is the
sum of the parts `1 ± cos θ`. -/
private theorem neutrinoWeight_mul_ofReal {k c z : ℝ} (hk0 : 0 ≤ k) {S : Set ℝ}
    [DecidablePred (· ∈ S)] (E : ℝ) {q : Momentum} (hq : q ≠ 0) (hz1 : -1 ≤ z ∧ z ≤ 1)
    (p : Momentum) :
    neutrinoWeight k c S E ‖q‖ z (‖p‖, ‖p + q‖)
        * ENNReal.ofReal (‖p‖ + z * ((‖p + q‖ ^ 2 - ‖p‖ ^ 2 - ‖q‖ ^ 2) / (2 * ‖q‖)))
      = energyWeight k 1 S E (‖p‖, ‖q‖, ‖p + q‖) * angleWeight c 1 z
        + energyWeight k (-1) S E (‖p‖, ‖q‖, ‖p + q‖) * angleWeight c (-1) z := by
  have hq0 : 0 < ‖q‖ := norm_pos_iff.2 hq
  set β : Momentum → ℝ := fun p => (‖p + q‖ ^ 2 - ‖p‖ ^ 2 - ‖q‖ ^ 2) / (2 * ‖q‖) with hβ
  change neutrinoWeight k c S E ‖q‖ z (‖p‖, ‖p + q‖) * ENNReal.ofReal (‖p‖ + z * β p) = _
  unfold neutrinoWeight
  by_cases hx : ‖p‖ + ‖q‖ + ‖p + q‖ ≤ E
  swap
  · have h1 : ∀ σ, spinWeight k σ S E (‖p‖, ‖q‖, ‖p + q‖) = 0 := fun σ =>
      indicator_of_notMem (show (‖p‖, ‖q‖, ‖p + q‖)
        ∉ {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E} from hx) _
    simp only [energyWeight, h1, zero_mul, add_zero]
    rw [indicator_of_notMem (show (‖p‖, ‖p + q‖) ∉ {w : ℝ × ℝ | w.1 + ‖q‖ + w.2 ≤ E}
      from hx), zero_mul]
  by_cases hcond : ‖q‖ ∈ S ∧ z ≤ c
  swap
  · have h1 : ∀ σ, energyWeight k σ S E (‖p‖, ‖q‖, ‖p + q‖) * angleWeight c σ z = 0 := by
      intro σ
      by_cases hS2 : ‖q‖ ∈ S
      · have : z ∉ Iic c := fun hz' => hcond ⟨hS2, hz'⟩
        simp only [angleWeight, indicator_of_notMem this, mul_zero]
      · have : spinWeight k σ S E (‖p‖, ‖q‖, ‖p + q‖) = 0 := by
          rw [spinWeight, indicator_of_mem (show (‖p‖, ‖q‖, ‖p + q‖)
              ∈ {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E} from hx),
            indicator_of_notMem (show (‖p‖, ‖q‖, ‖p + q‖)
              ∉ Prod.snd ⁻¹' (Prod.fst ⁻¹' S) from hS2)]
        simp only [energyWeight, this, zero_mul]
    rw [h1, h1, add_zero]
    rw [indicator_of_mem (show (‖p‖, ‖p + q‖) ∈ {w : ℝ × ℝ | w.1 + ‖q‖ + w.2 ≤ E}
      from hx), ite_eq_right hcond, zero_mul]
  have hβp : |β p| ≤ ‖p‖ := by
    have h1 : β p = ⟪q, p⟫ / ‖q‖ := by
      simp only [hβ, norm_add_sq_real, real_inner_comm q p]
      field_simp
      ring
    rw [h1, abs_div, abs_norm, div_le_iff₀ hq0, mul_comm]
    exact abs_real_inner_le_norm q p
  have hb := abs_le.1 hβp
  have h2 := sq_sum_sub_sq_nonneg (p, q)
  dsimp only at h2
  have hA : 0 ≤ k * ((‖q‖ + ‖p + q‖) ^ 2 - ‖p‖ ^ 2) := mul_nonneg hk0 h2
  have hG'eq : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      energyWeight k σ S E (‖p‖, ‖q‖, ‖p + q‖) * angleWeight c σ z
      = ENNReal.ofReal (k * ((‖q‖ + ‖p + q‖) ^ 2 - ‖p‖ ^ 2))
        * ENNReal.ofReal (8 * ‖p‖ * ‖q‖ * ‖p + q‖)⁻¹
        * ENNReal.ofReal ((‖p‖ + σ * β p) * ((1 + σ * z) / 2)) := by
    intro σ hσ
    have h3 : 0 ≤ ‖p‖ + σ * β p := by
      rcases hσ with h | h <;> rw [h] <;> linarith [hb.1, hb.2]
    have h4 : spinWeight k σ S E (‖p‖, ‖q‖, ‖p + q‖)
        = ENNReal.ofReal (k * ((‖q‖ + ‖p + q‖) ^ 2 - ‖p‖ ^ 2) * (‖p‖ + σ * β p)) := by
      rw [spinWeight, indicator_of_mem (show (‖p‖, ‖q‖, ‖p + q‖)
          ∈ {e : ℝ × ℝ × ℝ | e.1 + e.2.1 + e.2.2 ≤ E} from hx),
        indicator_of_mem (show (‖p‖, ‖q‖, ‖p + q‖)
          ∈ Prod.snd ⁻¹' (Prod.fst ⁻¹' S) from hcond.1)]
    simp only [energyWeight, angleWeight, h4, indicator_of_mem (show z ∈ Iic c from hcond.2)]
    rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul h3]
    ring
  rw [hG'eq 1 (Or.inl rfl), hG'eq (-1) (Or.inr rfl), ← mul_add, ← ENNReal.ofReal_add]
  · rw [indicator_of_mem (show (‖p‖, ‖p + q‖) ∈ {w : ℝ × ℝ | w.1 + ‖q‖ + w.2 ≤ E}
      from hx), ite_eq_left hcond]
    congr 2
    ring
  · exact mul_nonneg (by linarith [hb.1]) (by linarith [hz1.1])
  · exact mul_nonneg (by linarith [hb.2]) (by linarith [hz1.2])

/-- **Averaging over the direction of the neutrino**: in the integral over the momenta, the
component of `p` along the spin can be replaced by its component along the momentum `q` of the
electron, which splits the density into the parts `1 ± cos θ` of the electron. -/
private theorem lintegral_polarizedDensity {k c : ℝ} (hk0 : 0 ≤ k) {S : Set ℝ}
    [DecidablePred (· ∈ S)] (hS : MeasurableSet S) (hn : ‖n‖ = 1) (E : ℝ) :
    ∫⁻ x in {x : Momentum × Momentum | ‖x.1‖ + ‖x.2‖ + ‖x.1 + x.2‖ ≤ E},
        ENNReal.ofReal (polarizedDensity k c S n x)
      = ∫⁻ x : Momentum × Momentum,
        (energyWeight k 1 S E (‖x.1‖, ‖x.2‖, ‖x.1 + x.2‖) * angleWeight c 1 (⟪n, x.2⟫ / ‖x.2‖)
          + energyWeight k (-1) S E (‖x.1‖, ‖x.2‖, ‖x.1 + x.2‖)
            * angleWeight c (-1) (⟪n, x.2⟫ / ‖x.2‖)) := by
  have htm : MeasurableSet {x : Momentum × Momentum | ‖x.1‖ + ‖x.2‖ + ‖x.1 + x.2‖ ≤ E} :=
    measurableSet_le (Continuous.measurable (by fun_prop)) measurable_const
  have hmeas : ∀ σ, Measurable fun x : Momentum × Momentum =>
      energyWeight k σ S E (‖x.1‖, ‖x.2‖, ‖x.1 + x.2‖) * angleWeight c σ (⟪n, x.2⟫ / ‖x.2‖) :=
    fun σ => ((measurable_energyWeight k σ hS E).comp (by fun_prop)).mul
      ((measurable_angleWeight c σ).comp (by fun_prop))
  have hdm := (measurable_polarizedDensity k c hS n).ennreal_ofReal
  rw [← lintegral_indicator htm, Measure.volume_eq_prod,
    lintegral_prod_symm _ ((hdm.indicator htm).aemeasurable), lintegral_prod_symm]
  swap
  · exact ((hmeas 1).add (hmeas (-1))).aemeasurable
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : Momentum)] with q hq
  have hq0 : 0 < ‖q‖ := norm_pos_iff.2 hq
  set z : ℝ := ⟪n, q⟫ / ‖q‖ with hz
  have hz1 : -1 ≤ z ∧ z ≤ 1 := by
    have h1 := abs_real_inner_le_norm n q
    rw [hn, one_mul] at h1
    have h2 := abs_le.1 h1
    rw [hz, le_div_iff₀ hq0, div_le_one hq0]
    exact ⟨by linarith [h2.1], h2.2⟩
  simp only [indicator_polarizedDensity_eq hk0 hn, ← hz]
  rw [lintegral_inner_projection (measurable_neutrinoWeight k c S E ‖q‖ z) hn hq]
  exact lintegral_congr (neutrinoWeight_mul_ofReal hk0 E hq hz1)

/-- The integral of the angular factor over the cosines up to `c`. -/
private theorem setLIntegral_angleWeight {c σ : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1)
    (hσ : σ = 1 ∨ σ = -1) :
    ∫⁻ z in Ioo (-1 : ℝ) 1, angleWeight c σ z
      = ENNReal.ofReal ((c + 1) * (2 + σ * (c - 1)) / 4) := by
  have h1 : Ioo (-1 : ℝ) 1 ∩ Iic c =ᵐ[volume] Icc (-1) c := by
    rcases hc2.lt_or_eq with h | h
    · have : Ioo (-1 : ℝ) 1 ∩ Iic c = Ioc (-1) c := by
        ext z
        exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, hz.2.trans_lt h⟩, hz.2⟩⟩
      rw [this]
      exact Ioc_ae_eq_Icc
    · have : Ioo (-1 : ℝ) 1 ∩ Iic c = Ioo (-1) 1 := by
        refine inter_eq_left.2 fun z hz => ?_
        rw [h]
        exact hz.2.le
      rw [this, h]
      exact Ioo_ae_eq_Icc
  have hf : Continuous fun z : ℝ => (1 + σ * z) / 2 := by fun_prop
  rw [angleWeight]
  rw [setLIntegral_indicator measurableSet_Iic, inter_comm,
    setLIntegral_congr h1, setLIntegral_ofReal_Icc hf hc1]
  swap
  · intro z hz
    have h2 := hz.1
    have h3 := hz.2.trans hc2
    rcases hσ with h | h <;> rw [h] <;> linarith
  congr 1
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

/-- The integral of one of the parts `1 ± cos θ` over all momenta. -/
private theorem lintegral_energyWeight_mul_angleWeight (k : ℝ) {c σ : ℝ} (hc1 : -1 ≤ c)
    (hc2 : c ≤ 1) (hσ : σ = 1 ∨ σ = -1) {S : Set ℝ} (hS : MeasurableSet S) (hn : ‖n‖ = 1)
    (E : ℝ) :
    ∫⁻ x : Momentum × Momentum, energyWeight k σ S E (‖x.1‖, ‖x.2‖, ‖x.1 + x.2‖)
        * angleWeight c σ (⟪n, x.2⟫ / ‖x.2‖)
      = ENNReal.ofReal ((c + 1) * (2 + σ * (c - 1)) / 8) * ENNReal.ofReal (π ^ 2)
        * ∫⁻ e in energyTriangle 0 0 0, spinWeight k σ S E e := by
  have hcoef : ENNReal.ofReal ((c + 1) * (2 + σ * (c - 1)) / 4) * ENNReal.ofReal 2⁻¹
      = ENNReal.ofReal ((c + 1) * (2 + σ * (c - 1)) / 8) := by
    rw [← ENNReal.ofReal_mul' (by norm_num)]
    congr 1
    ring
  rw [lintegral_three_angle (measurable_energyWeight k σ hS E) (measurable_angleWeight c σ) hn,
    setLIntegral_angleWeight hc1 hc2 hσ, hcoef, mul_assoc,
    ← lintegral_three_shells le_rfl le_rfl le_rfl (measurable_spinWeight k σ hS E)]
  refine congrArg _ (lintegral_congr fun x => ?_)
  simp only [energyWeight, shellEnergy_zero_left (norm_nonneg _)]

/-- **The states of the decay of the polarized muon**: the squared amplitude is integrable over
the states below any energy, and its integral splits into the parts `1 ± cos θ`. -/
theorem polarized_states_integral (h : IsGammaFamily γ) (hcard : Fintype.card m = 4)
    (G : ℝ) {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) (hM : 0 < M) (hn : ‖n‖ = 1)
    (hu : slash γ (fourMomentum M 0) *ᵥ u = (M : ℂ) • u)
    (hu2 : star u ⬝ᵥ u = ((2 * M : ℝ) : ℂ))
    (hspin : (gamma5 γ * slash γ (spinVector n)) *ᵥ u = u)
    {uν ue v : Momentum → Fin 2 → m → ℂ}
    (hν : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (uν k))
    (he : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (ue q))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) {S : Set ℝ} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) (E : ℝ) :
    IntegrableOn (fun x : Momentum × Momentum =>
        polarizedMuonSquareOn S c γ G u uν ue v n x.1 x.2
          / (8 * particleEnergy 0 x.1 * particleEnergy 0 x.2 * particleEnergy 0 (-x.1 - x.2)))
        {x | particleEnergy 0 x.1 + particleEnergy 0 x.2 + particleEnergy 0 (-x.1 - x.2) ≤ E} ∧
      ∫ x in {x : Momentum × Momentum | particleEnergy 0 x.1 + particleEnergy 0 x.2
          + particleEnergy 0 (-x.1 - x.2) ≤ E}, polarizedMuonSquareOn S c γ G u uν ue v n x.1 x.2
          / (8 * particleEnergy 0 x.1 * particleEnergy 0 x.2 * particleEnergy 0 (-x.1 - x.2))
        = π ^ 2 * (ENNReal.ofReal ((c + 1) ^ 2 / 8)
              * (∫⁻ e in energyTriangle 0 0 0, spinWeight (32 * G ^ 2 * M) 1 S E e)
            + ENNReal.ofReal ((c + 1) * (3 - c) / 8)
              * ∫⁻ e in energyTriangle 0 0 0, spinWeight (32 * G ^ 2 * M) (-1) S E e).toReal := by
  set k : ℝ := 32 * G ^ 2 * M with hk
  have hk0 : 0 ≤ k := by positivity
  have hneg : ∀ x : Momentum × Momentum, ‖-x.1 - x.2‖ = ‖x.1 + x.2‖ := fun x => by
    rw [← norm_neg, neg_sub, sub_neg_eq_add, add_comm]
  have hon : ∀ x : Momentum × Momentum, polarizedMuonSquareOn S c γ G u uν ue v n x.1 x.2
      / (8 * particleEnergy 0 x.1 * particleEnergy 0 x.2 * particleEnergy 0 (-x.1 - x.2))
      = polarizedDensity k c S n x := by
    intro x
    simp only [polarizedMuonSquareOn, polarizedDensity, particleEnergy_massless, hneg]
    rw [polarizedMuonSquare_eq h hcard G 0 hM hn hu hu2 hspin hν he hv]
    simp only [particleEnergy_massless, hneg, hk, zero_pow two_ne_zero, sub_zero]
  simp only [hon]
  simp only [particleEnergy_massless, hneg]
  have h0 := polarizedDensity_nonneg (c := c) (S := S) hk0 hn
  have hdm := measurable_polarizedDensity k c hS n
  refine ⟨?_, ?_⟩
  · refine integrableOn_sublevel_of_bounded (fun x => ?_) hdm (C := k) (fun x => ?_) E
    · simp only [Prod.norm_def]
      have h1 := norm_nonneg x.1
      have h2 := norm_nonneg x.2
      have h3 := norm_nonneg (x.1 + x.2)
      exact max_le (by linarith) (by linarith)
    · rw [Real.norm_of_nonneg (h0 x)]
      exact polarizedDensity_le hk0 hn x
  have e1 : (c + 1) * (2 + 1 * (c - 1)) / 8 = (c + 1) ^ 2 / 8 := by ring
  have e2 : (c + 1) * (2 + -1 * (c - 1)) / 8 = (c + 1) * (3 - c) / 8 := by ring
  have hm1 : Measurable fun x : Momentum × Momentum =>
      energyWeight k 1 S E (‖x.1‖, ‖x.2‖, ‖x.1 + x.2‖) * angleWeight c 1 (⟪n, x.2⟫ / ‖x.2‖) :=
    ((measurable_energyWeight k 1 hS E).comp (by fun_prop)).mul
      ((measurable_angleWeight c 1).comp (by fun_prop))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hdm.aestronglyMeasurable,
    ← ENNReal.toReal_ofReal_mul _ _ (sq_nonneg π), lintegral_polarizedDensity hk0 hS hn,
    lintegral_add_left hm1,
    lintegral_energyWeight_mul_angleWeight k hc1 hc2 (Or.inl rfl) hS hn,
    lintegral_energyWeight_mul_angleWeight k hc1 hc2 (Or.inr rfl) hS hn, e1, e2]
  congr 1
  ring

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
