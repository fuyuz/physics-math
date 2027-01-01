module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.DalitzTriangle
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.MuonDecay

/-!
# The lifetime of the muon and the spectrum of the electron

With the electron and the neutrinos without mass the golden rule and Fermi's coupling give the
rate of the decay of the muon,

`Γ = G² m⁵/(192π³)`,

and Michel's spectrum of the electron: the part of the rate with electron energy at most `x m/2`
is `Γ ∫₀ˣ 2y²(3 - 2y) dy`, so that the most probable energy is the largest possible one. For the
same coupling `G` the rates of other leptons scale as the fifth power of their mass.

## Physical assumptions
The golden rule (`Postulates.lean`), the free Dirac equation and Fermi's `V - A` coupling
(`muonAmplitude`), with massless electron and neutrinos.

## Main definitions
- `muonSquareOn me S`: the squared amplitude restricted to electron energies in `S`

## Main results
- `muon_states_integral`: the states by their energies, also for a massive electron
- `isDecayRate_muon_iff`: **`Γ = G² m⁵/(192π³)`**
- `isDecayRate_muon_below_iff`: **Michel's spectrum**
- `strictMonoOn_michelSpectrum`
- `universality_ratio`: `Γ(τ)/Γ(μ) = (m_τ/m_μ)⁵`

## Not covered
The mass of the electron in the rate and the spectrum (the rate is in `MuonElectronMass.lean`),
radiative corrections (they lengthen the lifetime by about half a percent), polarized muons, the
exchange of the W boson.

## References
- E. Fermi, *Versuch einer Theorie der β-Strahlen. I*, Z. Phys. **88**, 161 (1934)
- L. Michel, *Interaction between four half-spin particles and the decay of the μ-meson*,
  Proc. Phys. Soc. A **63**, 514 (1950)
- R. P. Feynman, M. Gell-Mann, *Theory of the Fermi interaction*, Phys. Rev. **109**, 193 (1958)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex MeasureTheory Filter Set Metric Real PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
open scoped Topology ENNReal RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The squared amplitude restricted to the final states in which the energy of the electron, of
mass `me`, lies in `S`. -/
noncomputable def muonSquareOn (me : ℝ) (S : Set ℝ) [DecidablePred (· ∈ S)]
    (γ : Fin 4 → Matrix n n ℂ)
    (G : ℝ) (uμ : Fin 2 → n → ℂ) (uν ue v : Momentum → Fin 2 → n → ℂ) (p q : Momentum) : ℝ :=
  if particleEnergy me q ∈ S then muonSquare γ G uμ uν ue v p q else 0

private theorem muon_integrand_nonneg {c T s : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T) (hs0 : 0 ≤ s)
    (hsT : s ≤ T / 2) : 0 ≤ c * (T ^ 2 * s ^ 3 - T * s ^ 4) / 6 := by
  have h1 : T ^ 2 * s ^ 3 - T * s ^ 4 = T * s ^ 3 * (T - s) := by ring
  have h2 : 0 ≤ T - s := by linarith
  rw [h1]
  positivity

/-- The squared amplitude of the muon is bounded by `c/2` times the normalization `8abd` of the
states: `a`, `b`, `d` are the energies, `r` is the length of the momentum of the electron, and
the momenta form a triangle, `|d - r| ≤ a`. -/
private theorem muon_weight_le {c me a b d r : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hrb : r ≤ b) (hb : b ^ 2 = me ^ 2 + r ^ 2) (h : |d - r| ≤ a) :
    c * a * ((b + d) ^ 2 - a ^ 2 - me ^ 2) ≤ c / 2 * (8 * a * b * d) := by
  have h4 : (d - r) ^ 2 ≤ a ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  have h5 : d * r ≤ d * b := mul_le_mul_of_nonneg_left hrb hd
  have h1 : (b + d) ^ 2 - a ^ 2 - me ^ 2 ≤ 4 * (b * d) := by nlinarith
  exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg hc ha)).trans_eq (by ring)

/-- The integral over Dalitz's triangle of the squared amplitude of the muon, for electron
energies `a` in `S`, where `[0, s T] = [0, T/2] ∩ S`. -/
private theorem dalitz_integral {c : ℝ} (hc : 0 ≤ c) {S : Set ℝ} (hS : MeasurableSet S)
    {s : ℝ → ℝ} (hs : Continuous s) (hs0 : ∀ T, 0 ≤ T → 0 ≤ s T)
    (hsT : ∀ T, 0 ≤ T → s T ≤ T / 2)
    (hSs : ∀ T, 0 ≤ T → Icc 0 (T / 2) ∩ S = Icc 0 (s T)) {E : ℝ} (hE : 0 ≤ E) :
    ∫⁻ e in energyTriangle 0 0 0 ∩ {e | e.1 + e.2.1 + e.2.2 ≤ E},
        (Prod.snd ⁻¹' (Prod.fst ⁻¹' S)).indicator
          (fun e => ENNReal.ofReal (c * e.1 * ((e.2.1 + e.2.2) ^ 2 - e.1 ^ 2))) e
      = ENNReal.ofReal (∫ T in (0 : ℝ)..E, c * (T ^ 2 * s T ^ 3 - T * s T ^ 4) / 6) := by
  have hF : Measurable ((Prod.snd ⁻¹' (Prod.fst ⁻¹' S)).indicator
      fun e : ℝ × ℝ × ℝ => ENNReal.ofReal (c * e.1 * ((e.2.1 + e.2.2) ^ 2 - e.1 ^ 2))) :=
    (Measurable.ennreal_ofReal (by fun_prop)).indicator
      (hS.preimage (measurable_fst.comp measurable_snd))
  have hg0 : ∀ T, 0 ≤ T → 0 ≤ c * (T ^ 2 * s T ^ 3 - T * s T ^ 4) / 6 := fun T hT =>
    muon_integrand_nonneg hc hT (hs0 T hT) (hsT T hT)
  rw [setLIntegral_energyTriangle_zero hF, ← setLIntegral_ofReal_Icc (by fun_prop) hE
    fun T hT => hg0 T hT.1]
  refine setLIntegral_congr_fun measurableSet_Icc fun T hT => ?_
  have hT0 : 0 ≤ T := hT.1
  -- the integral over the energy of the antineutrino
  have hb : ∀ a ∈ Icc 0 (T / 2), ∫⁻ b in Icc (T / 2 - a) (T / 2),
      (Prod.snd ⁻¹' (Prod.fst ⁻¹' S)).indicator
        (fun e => ENNReal.ofReal (c * e.1 * ((e.2.1 + e.2.2) ^ 2 - e.1 ^ 2))) (b, a, T - a - b)
      = S.indicator (fun a => ENNReal.ofReal (c * (T ^ 2 * a ^ 2 / 2 - 2 * T * a ^ 3 / 3)))
          a := by
    intro a ha
    by_cases haS : a ∈ S
    · rw [indicator_of_mem haS]
      have h1 : ∀ b : ℝ, (Prod.snd ⁻¹' (Prod.fst ⁻¹' S)).indicator
          (fun e => ENNReal.ofReal (c * e.1 * ((e.2.1 + e.2.2) ^ 2 - e.1 ^ 2))) (b, a, T - a - b)
          = ENNReal.ofReal (c * b * (T ^ 2 - 2 * T * b)) := by
        intro b
        rw [indicator_of_mem (show (b, a, T - a - b) ∈ Prod.snd ⁻¹' (Prod.fst ⁻¹' S) from haS)]
        congr 1
        ring
      simp only [h1]
      rw [setLIntegral_ofReal_Icc (by fun_prop) (by linarith [ha.1])]
      · have h2 : (fun b => c * b * (T ^ 2 - 2 * T * b))
            = fun b => (c * T ^ 2) * b - (2 * c * T) * b ^ 2 := by
          funext b
          ring
        rw [h2, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
          integral_pow]
        congr 1
        push_cast
        ring
      · intro b hb
        have hb0 : 0 ≤ b := by linarith [hb.1, ha.2]
        have hbT : 0 ≤ T - 2 * b := by linarith [hb.2]
        have h2 : c * b * (T ^ 2 - 2 * T * b) = c * b * T * (T - 2 * b) := by ring
        rw [h2]
        positivity
    · rw [indicator_of_notMem haS]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun b => ?_)
      exact indicator_of_notMem (show (b, a, T - a - b) ∉ Prod.snd ⁻¹' (Prod.fst ⁻¹' S) from haS)
        _
  -- the integral over the energy of the electron
  rw [setLIntegral_congr_fun measurableSet_Icc hb, setLIntegral_indicator hS, inter_comm,
    hSs T hT0, setLIntegral_ofReal_Icc (by fun_prop) (hs0 T hT0)]
  · congr 1
    have h2 : (fun a => c * (T ^ 2 * a ^ 2 / 2 - 2 * T * a ^ 3 / 3))
        = fun a => (c * T ^ 2 / 2) * a ^ 2 - (2 * c * T / 3) * a ^ 3 := by
      funext a
      ring
    rw [h2, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    push_cast
    ring
  · intro a ha
    have ha0 : 0 ≤ a := ha.1
    have h1 : 0 ≤ 3 * T - 4 * a := by linarith [ha.2, hsT T hT0]
    have h2 : c * (T ^ 2 * a ^ 2 / 2 - 2 * T * a ^ 3 / 3)
        = c * T * a ^ 2 * (3 * T - 4 * a) / 6 := by ring
    rw [h2]
    positivity

/-- **The states of the decay of the muon by the energies**: the squared amplitude is integrable
over the states below any energy, and its integral is `π²` times an integral over the triangle of
the energies. Here the electron has the mass `m_e`, and `S` restricts its energy. -/
theorem muon_states_integral (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (G : ℝ)
    {M me : ℝ} (hM : 0 < M) (hme : 0 ≤ me) {uμ : Fin 2 → n → ℂ}
    {uν ue v : Momentum → Fin 2 → n → ℂ} (hμ : IsSpinorPair γ M (fourMomentum M 0) uμ)
    (hν : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (uν k))
    (he : ∀ q, IsSpinorPair γ me (fourMomentum me q) (ue q))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) {S : Set ℝ} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) (E : ℝ) :
    IntegrableOn (fun x : Momentum × Momentum => muonSquareOn me S γ G uμ uν ue v x.1 x.2
        / (8 * particleEnergy 0 x.1 * particleEnergy me x.2 * particleEnergy 0 (-x.1 - x.2)))
        {x | particleEnergy 0 x.1 + particleEnergy me x.2 + particleEnergy 0 (-x.1 - x.2) ≤ E} ∧
      ∫ x in {x : Momentum × Momentum | particleEnergy 0 x.1 + particleEnergy me x.2
          + particleEnergy 0 (-x.1 - x.2) ≤ E}, muonSquareOn me S γ G uμ uν ue v x.1 x.2
          / (8 * particleEnergy 0 x.1 * particleEnergy me x.2 * particleEnergy 0 (-x.1 - x.2))
        = π ^ 2 * (∫⁻ e in energyTriangle 0 me 0 ∩ {e | e.1 + e.2.1 + e.2.2 ≤ E},
            (Prod.snd ⁻¹' (Prod.fst ⁻¹' S)).indicator (fun e => ENNReal.ofReal
              (32 * G ^ 2 * M * e.1 * ((e.2.1 + e.2.2) ^ 2 - e.1 ^ 2 - me ^ 2))) e).toReal := by
  set c : ℝ := 32 * G ^ 2 * M with hc
  have hc0 : 0 ≤ c := by positivity
  set total : Momentum × Momentum → ℝ := fun x =>
    particleEnergy 0 x.1 + particleEnergy me x.2 + particleEnergy 0 (-x.1 - x.2) with htotal
  set density : Momentum × Momentum → ℝ := fun x => muonSquareOn me S γ G uμ uν ue v x.1 x.2
    / (8 * particleEnergy 0 x.1 * particleEnergy me x.2 * particleEnergy 0 (-x.1 - x.2))
    with hdensity
  have hn : ∀ x : Momentum × Momentum, ‖-x.1 - x.2‖ = ‖x.1 + x.2‖ := fun x => by
    rw [neg_sub_left, norm_neg, add_comm]
  -- the squared amplitude as a function of the energies
  set W : ℝ × ℝ × ℝ → ℝ := fun e => c * e.1 * ((e.2.1 + e.2.2) ^ 2 - e.1 ^ 2 - me ^ 2) with hW
  set F : ℝ × ℝ × ℝ → ℝ := (Prod.snd ⁻¹' (Prod.fst ⁻¹' S)).indicator W with hF
  have hFm : Measurable F := by
    refine Measurable.indicator ?_ (hS.preimage (measurable_fst.comp measurable_snd))
    rw [hW]
    fun_prop
  have hon : ∀ x : Momentum × Momentum, muonSquareOn me S γ G uμ uν ue v x.1 x.2
      = F (particleEnergy 0 x.1, particleEnergy me x.2, particleEnergy 0 (-x.1 - x.2)) := by
    intro x
    have hsq : muonSquare γ G uμ uν ue v x.1 x.2
        = W (particleEnergy 0 x.1, particleEnergy me x.2, particleEnergy 0 (-x.1 - x.2)) := by
      rw [muonSquare_eq h hcard G M me hM.le hμ hν he hv, hW, hc]
    rw [muonSquareOn, hsq, hF]
    by_cases hS2 : particleEnergy me x.2 ∈ S
    · rw [ite_eq_left hS2, indicator_of_mem
        (show (_, particleEnergy me x.2, _) ∈ Prod.snd ⁻¹' (Prod.fst ⁻¹' S) from hS2)]
    · rw [ite_eq_right hS2, indicator_of_notMem
        (show (_, particleEnergy me x.2, _) ∉ Prod.snd ⁻¹' (Prod.fst ⁻¹' S) from hS2)]
  have h0 : ∀ x, 0 ≤ density x := by
    intro x
    refine div_nonneg ?_ (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (particleEnergy_nonneg _ _)) (particleEnergy_nonneg _ _)) (particleEnergy_nonneg _ _))
    rw [muonSquareOn]
    split_ifs
    · exact muonSquare_nonneg _ _ _ _ _ _ _
    · exact le_rfl
  have hdm : Measurable density := by
    simp only [hdensity, hon]
    exact (hFm.comp (Continuous.measurable (by fun_prop))).div
      (Continuous.measurable (by fun_prop))
  have hbound : ∀ x, ‖density x‖ ≤ c / 2 := by
    intro x
    rw [Real.norm_of_nonneg (h0 x)]
    simp only [hdensity, muonSquareOn, particleEnergy_massless, hn x]
    refine div_le_of_le_mul₀ (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
      (particleEnergy_nonneg _ _)) (norm_nonneg _)) (by positivity) ?_
    split_ifs
    swap
    · exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (norm_nonneg _)) (particleEnergy_nonneg _ _)) (norm_nonneg _))
    rw [muonSquare_eq h hcard G M me hM.le hμ hν he hv]
    simp only [particleEnergy_massless, hn x]
    rw [← hc]
    refine muon_weight_le hc0 (norm_nonneg _) (norm_nonneg _) (norm_le_particleEnergy me x.2)
      (particleEnergy_sq _ _) (abs_le.2 ⟨?_, ?_⟩)
    · have := norm_sub_le (x.1 + x.2) x.1
      rw [add_sub_cancel_left] at this
      linarith
    · linarith [norm_add_le x.1 x.2]
  have hint : IntegrableOn density {x | total x ≤ E} := by
    refine integrableOn_sublevel_of_bounded (fun x => ?_) hdm hbound E
    simp only [htotal, particleEnergy_massless, Prod.norm_def]
    have h1 := norm_nonneg x.1
    have h2 := norm_nonneg x.2
    have h3 := norm_nonneg (-x.1 - x.2)
    have h4 := norm_le_particleEnergy me x.2
    exact max_le (by linarith) (by linarith)
  refine ⟨hint, ?_⟩
  have e : (fun e => ENNReal.ofReal (F e))
      = (Prod.snd ⁻¹' (Prod.fst ⁻¹' S)).indicator fun e => ENNReal.ofReal (W e) :=
    funext fun _ => (indicator_comp_of_zero ENNReal.ofReal_zero).symm ▸ rfl
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hdm.aestronglyMeasurable]
  simp only [hdensity, hon]
  rw [lintegral_three_body_states le_rfl hme le_rfl hFm, e, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _)]

/-- The golden rule for the states with electron energy in `S`, where
`[0, s T] = [0, T/2] ∩ S`. -/
private theorem isDecayRate_muonOn_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (G : ℝ) {M Γ : ℝ} (hM : 0 < M) {uμ : Fin 2 → n → ℂ} {uν ue v : Momentum → Fin 2 → n → ℂ}
    (hμ : IsSpinorPair γ M (fourMomentum M 0) uμ)
    (hν : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (uν k))
    (he : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (ue q))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) {S : Set ℝ} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) {s : ℝ → ℝ} (hs : Continuous s) (hs0 : ∀ T, 0 ≤ T → 0 ≤ s T)
    (hsT : ∀ T, 0 ≤ T → s T ≤ T / 2)
    (hSs : ∀ T, 0 ≤ T → Icc 0 (T / 2) ∩ S = Icc 0 (s T)) :
    IsDecayRate₃ M 0 0 0 (muonSquareOn 0 S γ G uμ uν ue v) Γ
      ↔ Γ = G ^ 2 * (M ^ 2 * s M ^ 3 - M * s M ^ 4) / (12 * π ^ 3) := by
  set c : ℝ := 32 * G ^ 2 * M with hc
  have hc0 : 0 ≤ c := by positivity
  -- the integral over the states below the energy `E`
  set g : ℝ → ℝ := fun T => c * (T ^ 2 * s T ^ 3 - T * s T ^ 4) / 6 with hg
  have hgc : Continuous g := by
    rw [hg]
    fun_prop
  have hg0 : ∀ T, 0 ≤ T → 0 ≤ g T := fun T hT =>
    muon_integrand_nonneg hc0 hT (hs0 T hT) (hsT T hT)
  have hstates := muon_states_integral h hcard G hM le_rfl hμ hν he hv hS
  have hW : ∀ E, 0 ≤ E → π ^ 2 * (∫⁻ e in energyTriangle 0 0 0 ∩ {e | e.1 + e.2.1 + e.2.2 ≤ E},
        (Prod.snd ⁻¹' (Prod.fst ⁻¹' S)).indicator (fun e => ENNReal.ofReal
          (32 * G ^ 2 * M * e.1 * ((e.2.1 + e.2.2) ^ 2 - e.1 ^ 2 - 0 ^ 2))) e).toReal
      = π ^ 2 * ∫ T in (0 : ℝ)..E, g T := by
    intro E hE
    simp only [zero_pow two_ne_zero, sub_zero]
    rw [← hc, dalitz_integral hc0 hS hs hs0 hsT hSs hE, ENNReal.toReal_ofReal]
    exact intervalIntegral.integral_nonneg hE fun T hT => hg0 T hT.1
  have hrule := isGoldenRate_of_integral_eq (n := 3) (F := 2 * M) (fun E => (hstates E).1) hM
    hgc.continuousOn fun E hE => (hstates E).2.trans (hW E hE.le)
  have h2 : (2 * M)⁻¹ * ((2 * π) ^ (3 * 3 - 4))⁻¹ * (π ^ 2 * g M)
      = G ^ 2 * (M ^ 2 * s M ^ 3 - M * s M ^ 4) / (12 * π ^ 3) := by
    have := pi_ne_zero
    have := hM.ne'
    rw [show 3 * 3 - 4 = 5 from rfl, hg, hc]
    simp only
    field_simp
    ring
  rw [h2] at hrule
  exact hrule.iff_eq

/-- **The lifetime of the muon**: the golden rule holds exactly for `Γ = G² m⁵/(192π³)`. -/
theorem isDecayRate_muon_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (G : ℝ)
    {M Γ : ℝ} (hM : 0 < M) {uμ : Fin 2 → n → ℂ} {uν ue v : Momentum → Fin 2 → n → ℂ}
    (hμ : IsSpinorPair γ M (fourMomentum M 0) uμ)
    (hν : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (uν k))
    (he : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (ue q))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) :
    IsDecayRate₃ M 0 0 0 (muonSquare γ G uμ uν ue v) Γ
      ↔ Γ = G ^ 2 * M ^ 5 / (192 * π ^ 3) := by
  classical
  have h1 := isDecayRate_muonOn_iff (Γ := Γ) h hcard G hM hμ hν he hv (S := univ)
    MeasurableSet.univ (s := fun T => T / 2) (by fun_prop) (fun T hT => by positivity)
    (fun T _ => le_rfl) (fun T _ => inter_univ _)
  have h2 : muonSquareOn 0 univ γ G uμ uν ue v = muonSquare γ G uμ uν ue v := by
    funext p q
    exact ite_eq_left (mem_univ _)
  have h3 : G ^ 2 * (M ^ 2 * (M / 2) ^ 3 - M * (M / 2) ^ 4) / (12 * π ^ 3)
      = G ^ 2 * M ^ 5 / (192 * π ^ 3) := by
    have := pi_ne_zero
    field_simp
    ring
  rwa [h2, h3] at h1

/-- **Michel's spectrum of the electron**: the part of the rate with electron energy at most
`x m/2` is `Γ ∫₀ˣ 2y²(3 - 2y) dy`, with `Γ = G² m⁵/(192π³)`. -/
theorem isDecayRate_muon_below_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (G : ℝ)
    {M Γ x : ℝ} (hM : 0 < M) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {uμ : Fin 2 → n → ℂ}
    {uν ue v : Momentum → Fin 2 → n → ℂ} (hμ : IsSpinorPair γ M (fourMomentum M 0) uμ)
    (hν : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (uν k))
    (he : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (ue q))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) :
    IsDecayRate₃ M 0 0 0 (muonSquareOn 0 (Iic (x * M / 2)) γ G uμ uν ue v) Γ
      ↔ Γ = G ^ 2 * M ^ 5 / (192 * π ^ 3) * ∫ y in (0 : ℝ)..x, 2 * y ^ 2 * (3 - 2 * y) := by
  have hxM : 0 ≤ x * M / 2 := by positivity
  have h1 := isDecayRate_muonOn_iff (Γ := Γ) h hcard G hM hμ hν he hv
    (S := Iic (x * M / 2)) measurableSet_Iic (s := fun T => min (T / 2) (x * M / 2))
    (by fun_prop) (fun T hT => le_min (by positivity) hxM) (fun T _ => min_le_left _ _)
    (fun T _ => by
      ext a
      simp only [mem_inter_iff, mem_Icc, mem_Iic, le_min_iff, and_assoc])
  have h2 : min (M / 2) (x * M / 2) = x * M / 2 := by
    refine min_eq_right ?_
    have := mul_le_of_le_one_left hM.le hx1
    linarith
  have h3 : ∫ y in (0 : ℝ)..x, 2 * y ^ 2 * (3 - 2 * y) = 2 * x ^ 3 - x ^ 4 := by
    have h4 : (fun y : ℝ => 2 * y ^ 2 * (3 - 2 * y)) = fun y => 6 * y ^ 2 - 4 * y ^ 3 := by
      funext y
      ring
    rw [h4, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    push_cast
    ring
  have h5 : G ^ 2 * (M ^ 2 * (x * M / 2) ^ 3 - M * (x * M / 2) ^ 4) / (12 * π ^ 3)
      = G ^ 2 * M ^ 5 / (192 * π ^ 3) * (2 * x ^ 3 - x ^ 4) := by
    have := pi_ne_zero
    field_simp
    ring
  simp only [h2, h5] at h1
  rw [h3]
  exact h1

/-- The density `2y²(3 - 2y)` of the spectrum increases up to the largest energy `y = 1`: the
most probable energy of the electron is the largest possible one. -/
theorem strictMonoOn_michelSpectrum :
    StrictMonoOn (fun y : ℝ => 2 * y ^ 2 * (3 - 2 * y)) (Icc 0 1) := by
  intro a ha b hb hab
  have h1 : 0 < b - a := sub_pos.2 hab
  have h2 : 0 < 3 * (a + b) - 2 * (a ^ 2 + a * b + b ^ 2) := by
    have hb0 : 0 < b := ha.1.trans_lt hab
    have ha1 : a < 1 := hab.trans_le hb.2
    nlinarith [mul_nonneg ha.1 (sub_nonneg.2 ha1.le), mul_nonneg hb0.le (sub_nonneg.2 hb.2),
      mul_nonneg ha.1 (sub_nonneg.2 hb.2), mul_nonneg hb0.le (sub_nonneg.2 ha1.le)]
  have h3 := mul_pos h1 h2
  simp only
  nlinarith

/-- **Universality**: for the same coupling the rates of the decays `ℓ → e ν̄ ν` scale as the fifth
power of the mass of the lepton `ℓ`. -/
theorem universality_ratio (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) {G : ℝ}
    (hG : G ≠ 0) {mμ mτ Γμ Γτ : ℝ} (hmμ : 0 < mμ) (hmτ : 0 < mτ) {uμ uτ : Fin 2 → n → ℂ}
    {uν ue v : Momentum → Fin 2 → n → ℂ}
    (hμ : IsSpinorPair γ mμ (fourMomentum mμ 0) uμ)
    (hτ : IsSpinorPair γ mτ (fourMomentum mτ 0) uτ)
    (hν : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (uν k))
    (he : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (ue q))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k))
    (h1 : IsDecayRate₃ mμ 0 0 0 (muonSquare γ G uμ uν ue v) Γμ)
    (h2 : IsDecayRate₃ mτ 0 0 0 (muonSquare γ G uτ uν ue v) Γτ) :
    Γτ / Γμ = (mτ / mμ) ^ 5 := by
  rw [isDecayRate_muon_iff h hcard G hmμ hμ hν he hv] at h1
  rw [isDecayRate_muon_iff h hcard G hmτ hτ hν he hv] at h2
  have := pi_ne_zero
  have := hmμ.ne'
  rw [h1, h2, div_pow]
  field_simp

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
