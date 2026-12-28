module

public import Mathlib.MeasureTheory.Measure.Tilted
public import PhysicsMath.Mathematics.GaussianProduct
public import PhysicsMath.Mathematics.HamiltonianFlow
public import PhysicsMath.Mathematics.LawLimit
public import PhysicsMath.StatisticalMechanics.BrownianMotion.FluctuationDissipation
public import PhysicsMath.StatisticalMechanics.BrownianMotion.ForceField.Equilibrium

/-!
# A particle in equilibrium stays in equilibrium

If the initial state of a Brownian particle in a potential has the Boltzmann distribution and the
noise has the strength `σ² = 2γT`, then the state has the Boltzmann distribution at all times.

The proof does not use uniqueness for the Fokker–Planck equation. The motion is split into three
steps that each preserve the distribution `∝ e^{-(m|v|²/2 + U)/T}`: the motion without friction and
noise (Liouville's theorem and conservation of energy), the damping of the velocity, and the
addition of an independent Gaussian velocity (together: the Ornstein–Uhlenbeck process for one time
step). With `N` steps of length `t/N` the law is exactly the Boltzmann distribution, and the scheme
converges to the solution for every path of the noise.

The statement for strong friction follows in `InvarianceStrongFriction`.

## Physical assumptions
The Langevin equation and the isotropic random force (`Postulates.lean`), `F = -∇U` with `U` of
class `C¹` and `F` Lipschitz continuous, `T > 0`, `σ² = 2γT`, and `∫ e^{-U/T} < ∞`.

Not covered: convergence to equilibrium from other initial distributions, and uniqueness of the
stationary distribution. For strong friction and a uniformly convex potential see
`BrownianMotion/Relaxation/Exponential.lean`.

## Main definitions
- `positionGibbs`, `velocityGibbs`, `phaseSpaceGibbs`: the Boltzmann distributions

## Main results
- `VectorEnsemble.hasLaw_state_of_hasLaw_gibbs`

## References
- H. A. Kramers, *Brownian motion in a field of force and the diffusion model of chemical
  reactions*, Physica **7**, 284 (1940)
- E. Nelson, *Dynamical Theories of Brownian Motion*, Princeton University Press (1967)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter PhysicsMath.Mathematics
open scoped NNReal ENNReal Topology

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

variable {d : ℕ} {U : (Fin d → ℝ) → ℝ} {F : (Fin d → ℝ) → Fin d → ℝ} {K : ℝ≥0} {T : ℝ}
  {S : Particle}

/-- The Boltzmann distribution of the position, `∝ e^{-U/T}`. -/
noncomputable def positionGibbs (T : ℝ) (U : (Fin d → ℝ) → ℝ) : Measure (Fin d → ℝ) :=
  volume.tilted fun x => -U x / T

/-- The Maxwell distribution of the velocity: independent components of variance `T/m`. -/
noncomputable def velocityGibbs (S : Particle) (T : ℝ) (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ => maxwell T S.mass

/-- The Boltzmann distribution in phase space, `∝ e^{-(m|v|²/2 + U)/T}`. -/
noncomputable def phaseSpaceGibbs (S : Particle) (T : ℝ) (U : (Fin d → ℝ) → ℝ) :
    Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
  (positionGibbs T U).prod (velocityGibbs S T d)

instance (S : Particle) (T : ℝ) (d : ℕ) : IsProbabilityMeasure (velocityGibbs S T d) := by
  unfold velocityGibbs maxwell
  infer_instance

theorem isProbabilityMeasure_positionGibbs (hint : Integrable (boltzmannWeight T U)) :
    IsProbabilityMeasure (positionGibbs T U) :=
  isProbabilityMeasure_tilted hint

/-- The distribution `phaseSpaceGibbs` has the density `∝ e^{-(m|v|²/2 + U)/T}`. -/
theorem exists_phaseSpaceGibbs_eq_withDensity (S : Particle) (hT : 0 < T) (hU : Continuous U)
    (hint : Integrable (boltzmannWeight T U)) :
    ∃ c > 0, phaseSpaceGibbs S T U
      = volume.withDensity fun z => ENNReal.ofReal (c * phaseSpaceWeight S T U z) := by
  have hv : (T / S.mass).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 (div_pos hT S.mass_pos)).ne'
  have hvr : (((T / S.mass).toNNReal : ℝ≥0) : ℝ) = T / S.mass :=
    Real.coe_toNNReal _ (div_pos hT S.mass_pos).le
  set Z := ∫ x, boltzmannWeight T U x with hZ
  have hZ0 : 0 < Z := integral_exp_pos hint
  set N := (√(2 * Real.pi * (T / S.mass)))⁻¹ with hN
  have hN0 : 0 < N := by
    have := div_pos hT S.mass_pos
    positivity
  refine ⟨Z⁻¹ * N ^ d, by positivity, ?_⟩
  have hprod : ∀ v : Fin d → ℝ, ∏ i, gaussianPDFReal 0 (T / S.mass).toNNReal (v i)
      = N ^ d * Real.exp (-(S.mass * (∑ i, v i ^ 2) / 2) / T) := by
    intro v
    simp only [gaussianPDFReal, hvr, sub_zero, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← hN]
    congr 2
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := S.mass_pos.ne'
    have := hT.ne'
    field_simp
  have hm1 : Measurable fun x => ENNReal.ofReal (boltzmannWeight T U x / Z) := by
    unfold boltzmannWeight
    have := hU.measurable
    fun_prop
  have hm2 : Measurable fun v : Fin d → ℝ =>
      ENNReal.ofReal (∏ i, gaussianPDFReal 0 (T / S.mass).toNNReal (v i)) := by
    have := measurable_gaussianPDFReal 0 (T / S.mass).toNNReal
    fun_prop
  have h1 : positionGibbs T U
      = volume.withDensity fun x => ENNReal.ofReal (boltzmannWeight T U x / Z) := rfl
  have h2 : velocityGibbs S T d = volume.withDensity fun v =>
      ENNReal.ofReal (∏ i, gaussianPDFReal 0 (T / S.mass).toNNReal (v i)) :=
    pi_gaussianReal_eq_withDensity hv
  rw [phaseSpaceGibbs, h1, h2, prod_withDensity hm1 hm2, ← Measure.volume_eq_prod]
  congr 1
  funext z
  rw [← ENNReal.ofReal_mul (div_nonneg
    (show 0 ≤ boltzmannWeight T U z.1 from (Real.exp_pos _).le) hZ0.le), hprod]
  congr 1
  have h3 : phaseSpaceWeight S T U z
      = boltzmannWeight T U z.1 * Real.exp (-(S.mass * (∑ i, z.2 i ^ 2) / 2) / T) := by
    rw [phaseSpaceWeight, boltzmannWeight, ← Real.exp_add]
    congr 1
    ring
  rw [h3]
  ring

/-- **The motion without friction and noise preserves the Boltzmann distribution.** -/
theorem measurePreserving_hamiltonianFlow_gibbs (S : Particle) (hT : 0 < T)
    (hU : ContDiff ℝ 1 U) (hF : LipschitzWith K F)
    (hFU : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1))
    (hint : Integrable (boltzmannWeight T U)) {h : ℝ} (hh : 0 ≤ h) :
    MeasurePreserving (hamiltonianFlow (fun x => S.mass⁻¹ • F x) h) (phaseSpaceGibbs S T U)
      (phaseSpaceGibbs S T U) := by
  have hG : LipschitzWith _ fun x => S.mass⁻¹ • F x := (lipschitzWith_smul (S.mass⁻¹)).comp hF
  have hΦ := (continuous_hamiltonianFlow hG hh).measurable
  have := isProbabilityMeasure_positionGibbs hint
  have : IsProbabilityMeasure (phaseSpaceGibbs S T U) := by
    unfold phaseSpaceGibbs
    infer_instance
  refine ⟨hΦ, ?_⟩
  have := Measure.isFiniteMeasure_map (phaseSpaceGibbs S T U)
    (hamiltonianFlow (fun x => S.mass⁻¹ • F x) h)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have hf : Continuous f := f.continuous
  rw [integral_map hΦ.aemeasurable hf.aestronglyMeasurable]
  obtain ⟨c, hc, heq⟩ := exists_phaseSpaceGibbs_eq_withDensity S hT hU.continuous hint
  have hρc : Continuous (phaseSpaceWeight S T U) := (contDiff_phaseSpaceWeight S T hU).continuous
  have hdens : ∀ g : (Fin d → ℝ) × (Fin d → ℝ) → ℝ, ∫ z, g z ∂(phaseSpaceGibbs S T U)
      = c * ∫ z, g z * phaseSpaceWeight S T U z := by
    intro g
    rw [heq, integral_withDensity_eq_integral_toReal_smul
      (by have := hρc.measurable; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [ENNReal.toReal_ofReal (mul_nonneg hc.le
      (show 0 ≤ phaseSpaceWeight S T U z from (Real.exp_pos _).le)), smul_eq_mul]
    ring
  rw [hdens, hdens]
  congr 1
  -- conservation of energy
  have henergy : ∀ z, phaseSpaceWeight S T U (hamiltonianFlow (fun x => S.mass⁻¹ • F x) h z)
      = phaseSpaceWeight S T U z := by
    intro z
    have := energy_hamiltonianFlow hG S.mass_pos.ne' hU (fun x i => by
      rw [Pi.smul_apply, hFU, smul_eq_mul, inv_mul_eq_div]) hh z
    simp only [phaseSpaceWeight, this]
  have h1 := integral_comp_hamiltonianFlow hG hh
    (f := fun z => f z * phaseSpaceWeight S T U z) (hf.mul hρc) f.hasCompactSupport.mul_right
  simpa only [henergy] using h1

/-- The damping of the velocity together with a Gaussian kick, `v ↦ a v + c ξ`, preserves the
Boltzmann distribution if `a² T/m + c² h = T/m`. -/
theorem measurePreserving_kick (S : Particle) (hT : 0 < T)
    (hint : Integrable (boltzmannWeight T U)) {a c : ℝ} {h : ℝ≥0}
    (hac : a ^ 2 * (T / S.mass) + c ^ 2 * h = T / S.mass) :
    MeasurePreserving
      (fun p : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) => (p.1.1, a • p.1.2 + c • p.2))
      ((phaseSpaceGibbs S T U).prod (Measure.pi fun _ => gaussianReal 0 h))
      (phaseSpaceGibbs S T U) := by
  have := isProbabilityMeasure_positionGibbs hint
  have hv : (((T / S.mass).toNNReal : ℝ≥0) : ℝ) = T / S.mass :=
    Real.coe_toNNReal _ (div_pos hT S.mass_pos).le
  have hmix : MeasurePreserving (fun p : (Fin d → ℝ) × (Fin d → ℝ) => a • p.1 + c • p.2)
      ((velocityGibbs S T d).prod (Measure.pi fun _ => gaussianReal 0 h))
        (velocityGibbs S T d) := by
    unfold velocityGibbs maxwell
    exact measurePreserving_gaussian_mix (d := d) (s := (T / S.mass).toNNReal) (h := h)
      (by rw [hv]; exact hac)
  exact ((MeasurePreserving.id (positionGibbs T U)).prod hmix).comp
    (measurePreserving_prodAssoc (positionGibbs T U) (velocityGibbs S T d)
      (Measure.pi fun _ => gaussianReal 0 h))

/-- The random force is preserved by a measure-preserving change of the probability space. -/
theorem IsVectorRandomForce.comp_measurePreserving {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} {W : ℝ≥0 → Ω → Fin d → ℝ}
    (hW : IsVectorRandomForce W P) {g : Ω' → Ω} (hg : MeasurePreserving g P' P) :
    IsVectorRandomForce (fun t ω => W t (g ω)) P' where
  component i :=
    { brownian :=
        { hasLaw := fun I => ((hW.component i).brownian.hasLaw I).comp hg.hasLaw
          cont := ae_of_all _ fun ω => (hW.component i).continuous (g ω) }
      measurable := fun t => ((hW.component i).measurable t).comp hg.measurable
      continuous := fun ω => (hW.component i).continuous (g ω)
      start := fun ω => (hW.component i).start (g ω) }
  independent := by
    have := hW.isVectorBrownian.isProbabilityMeasure
    have : IsProbabilityMeasure P' := by
      refine (Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).1 ?_
      rw [hg.map_eq]
      exact this
    have hm : ∀ i : Fin d, Measurable fun ω (t : ℝ≥0) => W t ω i := fun i =>
      Measurable.of_eval fun t => (hW.component i).measurable t
    have hm' : ∀ i : Fin d, AEMeasurable (fun ω (t : ℝ≥0) => W t (g ω) i) P' := fun i =>
      ((hm i).comp hg.measurable).aemeasurable
    have h := (iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable).1 hW.independent
    have hmap : ∀ {β : Type} [MeasurableSpace β] (f : Ω → β), Measurable f →
        P'.map (fun ω => f (g ω)) = P.map f := by
      intro β _ f hf
      rw [show (fun ω => f (g ω)) = f ∘ g from rfl, ← Measure.map_map hf hg.measurable, hg.map_eq]
    rw [iIndepFun_iff_map_fun_eq_pi_map hm', hmap (fun ω i t => W t ω i) (Measurable.of_eval hm), h]
    congr 1
    exact funext fun i => (hmap _ (hm i)).symm

namespace VectorEnsemble

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **A particle in equilibrium stays in equilibrium**: if `σ² = 2γT` and `(x(0), v(0))` has the
Boltzmann distribution, then so does `(x(t), v(t))` for every `t ≥ 0`. -/
theorem hasLaw_state_of_hasLaw_gibbs (E : VectorEnsemble P d) (S : Particle) (hT : 0 < T)
    (hσ : S.noise ^ 2 = 2 * S.friction * T) (hU : ContDiff ℝ 1 U) (hF : LipschitzWith K F)
    (hFU : ∀ x i, F x i = -fderiv ℝ U x (Pi.single i 1))
    (hint : Integrable (boltzmannWeight T U))
    (h0 : HasLaw (fun ω => (E.initialPosition ω, E.initialVelocity ω)) (phaseSpaceGibbs S T U) P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun ω => (E.position S F t ω, E.velocity S F t ω)) (phaseSpaceGibbs S T U) P := by
  have hP := E.isProbabilityMeasure
  have := isProbabilityMeasure_positionGibbs hint
  have hπ : IsProbabilityMeasure (phaseSpaceGibbs S T U) := by
    unfold phaseSpaceGibbs
    infer_instance
  rcases ht.eq_or_lt with rfl | htpos
  · refine h0.congr (ae_of_all _ fun ω => ?_)
    exact Prod.ext (forcePosition_zero S hF (E.continuous_noisePath ω) (E.noisePath_zero ω) _ _)
      (forceVelocity_zero S hF (E.continuous_noisePath ω) (E.noisePath_zero ω) _ _)
  have hW := E.isRandomForce.isVectorBrownian
  have hm := S.mass_pos.ne'
  set κ := S.rate with hκ
  have hκ0 : 0 < κ := S.rate_pos
  set G : (Fin d → ℝ) → Fin d → ℝ := fun x => S.mass⁻¹ • F x with hGdef
  have hG : LipschitzWith _ G := (lipschitzWith_smul (S.mass⁻¹)).comp hF
  set τ : ℝ≥0 := t.toNNReal with hτ
  have hτt : (τ : ℝ) = t := Real.coe_toNNReal t ht
  -- the splitting scheme with `N` steps of length `h N`
  set h : ℕ → ℝ≥0 := fun N => τ / N with hh
  have hhr : ∀ N, (h N : ℝ) = t / N := fun N => by simp [hh, hτt]
  set a : ℕ → ℝ := fun N => Real.exp (-κ * h N) with ha
  set c : ℕ → ℝ := fun N =>
    S.noise / S.mass * √((1 - Real.exp (-(2 * κ * h N))) / (2 * κ * h N)) with hc
  set kick : ℕ → ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun N p => (p.1.1, a N • p.1.2 + c N • p.2) with hkick
  set Δ : ℕ → ℕ → Ω → Fin d → ℝ := fun N n ω =>
    E.force ((n : ℝ≥0) * h N + h N) ω - E.force ((n : ℝ≥0) * h N) ω with hΔ
  set X : Ω → (Fin d → ℝ) × (Fin d → ℝ) := fun ω => (E.initialPosition ω, E.initialVelocity ω)
    with hX
  set Z : ℕ → ℕ → Ω → (Fin d → ℝ) × (Fin d → ℝ) := fun N =>
    Nat.rec X fun n Zn ω => kick N (hamiltonianFlow G (h N) (Zn ω), Δ N n ω) with hZ
  have hZ0 : ∀ N, Z N 0 = X := fun N => rfl
  have hZs : ∀ N n ω, Z N (n + 1) ω = kick N (hamiltonianFlow G (h N) (Z N n ω), Δ N n ω) :=
    fun N n ω => rfl
  have hΦm : ∀ N, Measurable (hamiltonianFlow G (h N)) := fun N =>
    (continuous_hamiltonianFlow hG (h N).coe_nonneg).measurable
  have hkickm : ∀ N, Measurable (kick N) := fun N => by
    simp only [hkick]
    fun_prop
  -- `Z N n` depends only on the initial state and on the path up to time `n h`
  have hdep : ∀ N n : ℕ, ∃ Ψ : ((Fin d → ℝ) × (Fin d → ℝ)) × (Iic ((n : ℝ≥0) * h N) → Fin d → ℝ)
        → (Fin d → ℝ) × (Fin d → ℝ),
      Measurable Ψ ∧ ∀ ω, Z N n ω = Ψ (X ω, fun s => E.force s ω) := by
    intro N n
    induction n with
    | zero => exact ⟨Prod.fst, measurable_fst, fun ω => rfl⟩
    | succ n ih =>
      obtain ⟨Ψ, hΨ, hrep⟩ := ih
      have hle : (n : ℝ≥0) * h N ≤ ((n + 1 : ℕ) : ℝ≥0) * h N := by
        gcongr
        exact n.le_succ
      have hle' : (n : ℝ≥0) * h N + h N ≤ ((n + 1 : ℕ) : ℝ≥0) * h N := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      set r : (Iic (((n + 1 : ℕ) : ℝ≥0) * h N) → Fin d → ℝ)
          → (Iic ((n : ℝ≥0) * h N) → Fin d → ℝ) :=
        fun p s => p ⟨s.1, le_trans s.2 hle⟩ with hr
      have hrm : Measurable r := Measurable.of_eval fun _ => measurable_pi_apply _
      refine ⟨fun q => kick N (hamiltonianFlow G (h N) (Ψ (q.1, r q.2)),
        q.2 ⟨_, hle'⟩ - q.2 ⟨_, hle⟩), ?_, fun ω => ?_⟩
      · refine (hkickm N).comp (Measurable.prodMk ?_ ?_)
        · exact (hΦm N).comp (hΨ.comp (measurable_fst.prodMk (hrm.comp measurable_snd)))
        · exact ((measurable_pi_apply _).comp measurable_snd).sub
            ((measurable_pi_apply _).comp measurable_snd)
      · rw [hZs, hrep]
  -- hence the law is the Boltzmann distribution after every step
  have hlaw : ∀ N n : ℕ, HasLaw (Z N n) (phaseSpaceGibbs S T U) P := by
    intro N n
    rcases eq_or_ne N 0 with hN | hN
    · -- for `N = 0` the steps have length `0`
      induction n with
      | zero => exact h0
      | succ n ih =>
        have h00 : h N = 0 := by simp [hh, hN]
        refine ih.congr (ae_of_all _ fun ω => ?_)
        have hΦ0 : ∀ z, hamiltonianFlow G (h N) z = z := fun z => by
          have := (isDrivenSolution_hamiltonianFlow hG z).eq 0 le_rfl
          simpa [h00] using this
        have hΔ0 : Δ N n ω = 0 := by simp [hΔ, h00]
        rw [hZs, hΦ0, hΔ0]
        simp [hkick, ha, h00]
    have hhpos : (0 : ℝ) < h N := by
      rw [hhr]
      exact div_pos htpos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))
    induction n with
    | zero => exact h0
    | succ n ih =>
      obtain ⟨Ψ, hΨ, hrep⟩ := hdep N n
      have hind : IndepFun (Z N n) (Δ N n) P := by
        have h1 := hW.indepFun_prod_increment (X := X)
          (E.aemeasurable_initialPosition.prodMk E.aemeasurable_initialVelocity) E.independent
          ((n : ℝ≥0) * h N) (h N)
        have h2 := h1.comp hΨ measurable_id
        have h3 : Z N n = Ψ ∘ fun ω => (X ω, fun s : Iic ((n : ℝ≥0) * h N) => E.force s ω) :=
          funext hrep
        rw [h3]
        exact h2
      have hΔm : Measurable (Δ N n) := (hW.measurable _).sub (hW.measurable _)
      have hΔlaw : HasLaw (Δ N n) (Measure.pi fun _ => gaussianReal 0 (h N)) P := by
        have hi : iIndepFun (fun i ω => Δ N n ω i) P :=
          hW.independent.comp (fun _ (p : ℝ≥0 → ℝ) => p ((n : ℝ≥0) * h N + h N)
            - p ((n : ℝ≥0) * h N)) fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)
        have hmi : ∀ i, AEMeasurable (fun ω => Δ N n ω i) P := fun i =>
          ((measurable_pi_apply i).comp hΔm).aemeasurable
        refine ⟨hΔm.aemeasurable, ?_⟩
        rw [(iIndepFun_iff_map_fun_eq_pi_map hmi).1 hi]
        congr 1
        exact funext fun i => (hW.hasLaw_increment _ _ i).map_eq
      have hjoint : HasLaw (fun ω => (Z N n ω, Δ N n ω))
          ((phaseSpaceGibbs S T U).prod (Measure.pi fun _ => gaussianReal 0 (h N))) P := by
        refine ⟨ih.aemeasurable.prodMk hΔm.aemeasurable, ?_⟩
        rw [(indepFun_iff_map_prod_eq_prod_map_map ih.aemeasurable hΔm.aemeasurable).1 hind,
          ih.map_eq, hΔlaw.map_eq]
      have hflow := (measurePreserving_hamiltonianFlow_gibbs S hT hU hF hFU hint
        (h N).coe_nonneg).prod
        (MeasurePreserving.id (Measure.pi fun _ : Fin d => gaussianReal 0 (h N)))
      have hac : a N ^ 2 * (T / S.mass) + c N ^ 2 * h N = T / S.mass := by
        have hu : 0 < 2 * κ * h N := by positivity
        have h1 : 0 ≤ (1 - Real.exp (-(2 * κ * h N))) / (2 * κ * h N) :=
          div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))) hu.le
        have h2 : a N ^ 2 = Real.exp (-(2 * κ * h N)) := by
          simp only [ha]
          rw [sq, ← Real.exp_add]
          congr 1
          ring
        have h3 : c N ^ 2 * h N = T / S.mass * (1 - Real.exp (-(2 * κ * h N))) := by
          simp only [hc]
          rw [mul_pow, Real.sq_sqrt h1, div_pow, hσ, hκ, Particle.rate]
          have := hhpos.ne'
          have := S.friction_pos.ne'
          field_simp
        rw [h2, h3]
        ring
      have hstep := (measurePreserving_kick (d := d) (U := U) S hT hint hac).comp hflow
      refine ⟨(hstep.measurable.comp_aemeasurable hjoint.aemeasurable), ?_⟩
      have h4 : Z N (n + 1) = (kick N ∘ Prod.map (hamiltonianFlow G (h N)) id)
          ∘ fun ω => (Z N n ω, Δ N n ω) := rfl
      rw [h4, ← AEMeasurable.map_map_of_aemeasurable hstep.measurable.aemeasurable
        hjoint.aemeasurable, hjoint.map_eq]
      exact hstep.map_eq
  -- convergence of the scheme for every path of the noise
  have hconv : ∀ ω, Tendsto (fun N => Z N N ω) atTop
      (𝓝 (E.position S F t ω, E.velocity S F t ω)) := by
    intro ω
    obtain ⟨K', hK'⟩ := exists_lipschitzWith_langevinDrift S hF
    obtain ⟨C, hC0, hC⟩ := exists_norm_hamiltonianFlow_sub_le hG
    set B := ‖hamiltonianDrift G 0‖ + (exists_lipschitzWith_hamiltonianDrift hG).choose with hB
    have hBK := (exists_lipschitzWith_hamiltonianDrift hG).choose_spec
    have hsol := isDrivenSolution_forceFieldState S hF (E.continuous_noisePath ω) (X ω)
    have hsmall : Tendsto (fun N : ℕ => t / N) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat t
    have hsmallκ : Tendsto (fun N : ℕ => 2 * κ * (t / N)) atTop (𝓝 0) := by
      simpa using hsmall.const_mul (2 * κ)
    refine tendsto_of_oneStepScheme hsol hK' ht (by simp [E.noisePath_zero])
      (G := fun N x => ((hamiltonianFlow G (h N) x).1, a N • (hamiltonianFlow G (h N) x).2))
      (η := fun N i => (0, c N • Δ N i ω)) (z := fun N i => Z N i ω)
      (C := C + κ ^ 2 + κ * C + κ * B) (by positivity) ?_ ?_ (fun _ => rfl) ?_
    · filter_upwards [hsmall.eventually_le_const one_pos, hsmallκ.eventually_le_const one_pos]
        with N hτ1 hτκ x
      set u := t / N with hu
      have hu0 : 0 ≤ u := div_nonneg ht N.cast_nonneg
      have haN : a N = Real.exp (-(κ * u)) := by simp [ha, hhr, ← hu]
      have hhN : (h N : ℝ) = u := hhr N
      have hκu0 : 0 ≤ κ * u := mul_nonneg hκ0.le hu0
      have hκu1 : κ * u ≤ 1 := by linarith
      have hΦ := hC u hu0 hτ1 x
      set Φ := hamiltonianFlow G u x with hΦdef
      set e := Φ - x - u • hamiltonianDrift G x with he
      have he1 : ‖e.1‖ ≤ C * u ^ 2 * (1 + ‖x‖) := (norm_fst_le e).trans hΦ
      have he2 : ‖e.2‖ ≤ C * u ^ 2 * (1 + ‖x‖) := (norm_snd_le e).trans hΦ
      have hx2 : ‖x.2‖ ≤ 1 + ‖x‖ := (norm_snd_le x).trans (by linarith)
      have hGx : ‖G x.1‖ ≤ B * (1 + ‖x‖) := by
        have h1 := hBK.norm_sub_le x 0
        rw [sub_zero] at h1
        have h2 := norm_le_norm_add_norm_sub' (hamiltonianDrift G x) (hamiltonianDrift G 0)
        have h3 : ‖G x.1‖ ≤ ‖hamiltonianDrift G x‖ := norm_snd_le (hamiltonianDrift G x)
        rw [hB]
        nlinarith [norm_nonneg x, norm_nonneg (hamiltonianDrift G 0),
          (exists_lipschitzWith_hamiltonianDrift hG).choose.coe_nonneg,
          mul_nonneg (norm_nonneg (hamiltonianDrift G 0)) (norm_nonneg x)]
      have ha1 : |a N - 1| ≤ κ * u := by
        rw [haN, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith)))]
        linarith [Real.add_one_le_exp (-(κ * u))]
      have ha2 : |a N - 1 + κ * u| ≤ (κ * u) ^ 2 := by
        have := Real.abs_exp_sub_one_sub_id_le (x := -(κ * u))
              (by rwa [abs_neg, abs_of_nonneg hκu0])
        rwa [neg_sq, sub_neg_eq_add, ← haN] at this
      have haa : ‖a N‖ ≤ 1 := by
        rw [haN, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.2 (by linarith)
      have hC' : 0 ≤ C + κ ^ 2 + κ * C + κ * B := by
        have : 0 ≤ B := by positivity
        positivity
      have hB0 : 0 ≤ B := by positivity
      rw [hhN, ← hΦdef]
      have hdrift : langevinDrift S F x = (x.2, G x.1 - κ • x.2) := by
        refine Prod.ext rfl ?_
        simp only [langevinDrift, hGdef, hκ, Particle.rate, smul_sub, smul_smul, div_eq_inv_mul]
      rw [hdrift, Prod.norm_def]
      refine max_le ?_ ?_
      · have h1 : ((Φ.1, a N • Φ.2) - x - u • (x.2, G x.1 - κ • x.2)).1 = e.1 := rfl
        rw [h1]
        refine he1.trans ?_
        have : C ≤ C + κ ^ 2 + κ * C + κ * B := by
          have := mul_nonneg hκ0.le hC0
          have := mul_nonneg hκ0.le hB0
          nlinarith [sq_nonneg κ]
        gcongr
      · have h1 : ((Φ.1, a N • Φ.2) - x - u • (x.2, G x.1 - κ • x.2)).2
            = (a N - 1 + κ * u) • x.2 + a N • e.2 + ((a N - 1) * u) • G x.1 := by
          have h2 : e.2 = Φ.2 - x.2 - u • G x.1 := rfl
          rw [h2]
          change a N • Φ.2 - x.2 - u • (G x.1 - κ • x.2) = _
          module
        rw [h1]
        refine (norm_add₃_le).trans ?_
        have t1 : ‖(a N - 1 + κ * u) • x.2‖ ≤ κ ^ 2 * u ^ 2 * (1 + ‖x‖) := by
          rw [norm_smul, Real.norm_eq_abs, ← mul_pow]
          exact mul_le_mul ha2 hx2 (norm_nonneg _) (sq_nonneg _)
        have t2 : ‖a N • e.2‖ ≤ C * u ^ 2 * (1 + ‖x‖) := by
          rw [norm_smul]
          exact (mul_le_of_le_one_left (norm_nonneg _) haa).trans he2
        have t3 : ‖((a N - 1) * u) • G x.1‖ ≤ κ * B * u ^ 2 * (1 + ‖x‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu0]
          calc |a N - 1| * u * ‖G x.1‖ ≤ (κ * u) * u * (B * (1 + ‖x‖)) := by gcongr
            _ = κ * B * u ^ 2 * (1 + ‖x‖) := by ring
        refine (add_le_add (add_le_add t1 t2) t3).trans ?_
        have : 0 ≤ κ * C * (u ^ 2 * (1 + ‖x‖)) := by
          have := mul_nonneg hκ0.le hC0
          positivity
        nlinarith
    · intro ε hε
      set M := |S.noise / S.mass| * (2 * κ) with hM
      have hM0 : 0 ≤ M := by positivity
      -- uniform continuity of the path on `[0, t]`
      have huc := (isCompact_Icc (a := (0 : ℝ)) (b := t)).uniformContinuousOn_of_continuous
        (E.continuous_noisePath ω).continuousOn
      obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (M + 1)) (by positivity)
      filter_upwards [hsmall.eventually_lt_const hδ, hsmallκ.eventually_le_const one_pos,
        eventually_gt_atTop 0] with N hNδ hNκ hN i hi
      set u := t / N with hu
      have hu0 : 0 < u := div_pos htpos (Nat.cast_pos.2 hN)
      have hNu : (N : ℝ) * u = t := by
        rw [hu]
        field_simp
      have hmem : ∀ j : ℕ, j ≤ N → (j : ℝ) * u ∈ Icc 0 t := fun j hj =>
        ⟨by positivity, hNu ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hu0.le⟩
      have hhu : (h N : ℝ) = u := hhr N
      have hincr : Δ N i ω
          = E.noisePath ω (((i + 1 : ℕ) : ℝ) * u) - E.noisePath ω ((i : ℝ) * u) := by
        have h1 : (((i + 1 : ℕ) : ℝ) * u).toNNReal = (i : ℝ≥0) * h N + h N := by
          rw [← hhu, show (((i + 1 : ℕ) : ℝ) * (h N : ℝ))
            = (((i : ℝ≥0) * h N + h N : ℝ≥0) : ℝ) by push_cast; ring, Real.toNNReal_coe]
        have h2 : ((i : ℝ) * u).toNNReal = (i : ℝ≥0) * h N := by
          rw [← hhu, show ((i : ℝ) * (h N : ℝ)) = (((i : ℝ≥0) * h N : ℝ≥0) : ℝ) by
            push_cast; ring, Real.toNNReal_coe]
        simp only [hΔ, noisePath, h1, h2]
      have hsize : ‖Δ N i ω‖ ≤ ε / (M + 1) := by
        rw [hincr, ← dist_eq_norm]
        refine (hmod _ (hmem _ hi) _ (hmem _ hi.le) ?_).le
        rw [Real.dist_eq, show ((i + 1 : ℕ) : ℝ) * u - (i : ℝ) * u = u by push_cast; ring,
          abs_of_pos hu0]
        exact hNδ
      have hnoise : (0, c N • Δ N i ω) - (langevinNoise S d (E.noisePath ω (((i + 1 : ℕ) : ℝ) * u))
            - langevinNoise S d (E.noisePath ω ((i : ℝ) * u)))
          = ((0 : Fin d → ℝ), (c N - S.noise / S.mass) • Δ N i ω) := by
        rw [← map_sub, ← hincr, langevinNoise_apply]
        refine Prod.ext (by simp) ?_
        simp [sub_smul]
      have hr : |c N - S.noise / S.mass| ≤ M * u := by
        set y := 2 * κ * u with hy
        have hy0 : 0 < y := by positivity
        set q := (1 - Real.exp (-y)) / y with hq
        have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))) hy0.le
        have hq1 : |q - 1| ≤ y := by
          have h1 := Real.abs_exp_sub_one_sub_id_le (x := -y) (by rwa [abs_neg, abs_of_pos hy0])
          rw [neg_sq, sub_neg_eq_add] at h1
          have h2 : q - 1 = -(Real.exp (-y) - 1 + y) / y := by
            rw [hq]
            field_simp
            ring
          rw [h2, abs_div, abs_neg, abs_of_pos hy0, div_le_iff₀ hy0]
          nlinarith
        have hsq : |√q - 1| ≤ |q - 1| := by
          have h1 : q - 1 = (√q - 1) * (√q + 1) := by
            nlinarith [Real.sq_sqrt hq0]
          rw [h1, abs_mul]
          refine le_mul_of_one_le_right (abs_nonneg _) ?_
          rw [abs_of_nonneg (by positivity)]
          linarith [Real.sqrt_nonneg q]
        have hcN : c N = S.noise / S.mass * √q := by simp only [hc, hhr, ← hu, ← hy, ← hq]
        rw [hcN, ← mul_sub_one, abs_mul, hM, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hsq.trans hq1) (abs_nonneg _)
      rw [hnoise, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul,
        Real.norm_eq_abs]
      calc |c N - S.noise / S.mass| * ‖Δ N i ω‖ ≤ M * u * (ε / (M + 1)) :=
            mul_le_mul hr hsize (norm_nonneg _) (by positivity)
        _ = ε * u * (M / (M + 1)) := by ring
        _ ≤ ε * u :=
            mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    · intro N i _
      rw [hZs]
      refine Prod.ext ?_ rfl
      simp [hkick]
  -- pass to the limit in the law
  exact hasLaw_of_tendsto (fun N => hlaw N N) (E.aemeasurable_state S hF ht) hconv

end VectorEnsemble

end PhysicsMath.StatisticalMechanics.BrownianMotion
