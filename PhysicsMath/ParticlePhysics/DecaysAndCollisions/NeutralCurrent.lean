module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Contractions
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.NeutrinoElectron

/-!
# The neutral current in neutrino–electron scattering

The exchange of a Z boson between a muon neutrino and an electron gives at small momentum transfer
the amplitude `(G/√2) [ν̄ γ^α (1-γ⁵) ν] [ē γ_α (g_L (1-γ⁵) + g_R (1+γ⁵)) e]` with
`g_L = -½ + sin²θ_W` and `g_R = sin²θ_W`. Neglecting the mass of the electron,

`σ(ν_μ e) = (G² s/π)(g_L² + g_R²/3)`, `σ(ν̄_μ e) = (G² s/π)(g_L²/3 + g_R²)`,

and the ratio of the two cross sections determines `sin²θ_W`.

## Physical assumptions
The free Dirac equation; the amplitude `neutralAmplitude`, an input, whose couplings are those of
the Z boson of `Electroweak/` (`T₃ - Q sin²θ_W`); the golden rule; `s ≪ M_Z²`.

## Main definitions
- `neutralAmplitude`, `neutrinoSquare`, `antineutrinoSquare`, `neutralCoupling g g' t₃ y`

## Main results
- `sum_normSq_neutralAmplitude`: **`128 G² (g_L² (p·k')(q·k) + g_R² (p·q)(k·k'))`**
- `isCrossSection_neutrino_iff`, `isCrossSection_antineutrino_iff`
- `zExchange_left`, `zExchange_right`: the couplings from the Z boson
- `strictAntiOn_neutralRatio`: the ratio determines `sin²θ_W` in `[0, ½]`

## References
- S. Weinberg, *Effects of a neutral intermediate boson in semileptonic processes*, Phys. Rev.
  D **5**, 1412 (1972)
- F. J. Hasert et al., *Search for elastic muon-neutrino electron scattering*, Phys. Lett. B
  **46**, 121 (1973)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex MeasureTheory Set Real PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.Electroweak
open scoped ComplexConjugate RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The part of the neutral current amplitude with the right handed current of the electron:
`(G/√2) [ū' γ^α (1-γ⁵) u] [v̄' γ_α (1+γ⁵) v]`. -/
noncomputable def rightAmplitude (γ : Fin 4 → Matrix n n ℂ) (G : ℝ) (uν' uν ue' ue : n → ℂ) : ℂ :=
  ((G / √2 : ℝ) : ℂ) * ∑ α, (metricSign α : ℂ) * diracBar γ uν' (γ α * (1 - gamma5 γ)) uν
    * diracBar γ ue' (γ α * (1 + gamma5 γ)) ue

/-- The amplitude of the neutral current with the couplings `g_L`, `g_R` of the electron. -/
noncomputable def neutralAmplitude (γ : Fin 4 → Matrix n n ℂ) (G gL gR : ℝ)
    (uν' uν ue' ue : n → ℂ) : ℂ :=
  (gL : ℂ) * muonAmplitude γ G uν' uν ue' ue + (gR : ℂ) * rightAmplitude γ G uν' uν ue' ue

/-- `γ^β (1+γ⁵)` is its own Dirac adjoint. -/
theorem diracAdjoint_gamma_antichiral (h : IsGammaFamily γ) (β : Fin 4) :
    diracAdjoint γ (γ β * (1 + gamma5 γ)) = γ β * (1 + gamma5 γ) := by
  have e : γ β * (1 + gamma5 γ)
      = ((2 : ℝ) : ℂ) • γ β + ((-1 : ℝ) : ℂ) • (γ β * (1 - gamma5 γ)) := by
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, ofReal_neg, ofReal_one,
      show ((2 : ℝ) : ℂ) = 2 from rfl]
    module
  rw [e, diracAdjoint_add, diracAdjoint_smul, diracAdjoint_smul, diracAdjoint_gamma h,
    diracAdjoint_gamma_chiral h]

/-- The traces with `1+γ⁵` are those with `1-γ⁵` with the momenta exchanged. -/
private theorem trace_antichiral_current (h : IsClifford γ) (hcard : Fintype.card n = 4)
    (a b p k : FourVector) :
    (slash γ a * (1 + gamma5 γ) * slash γ p * (slash γ b * (1 + gamma5 γ)) * slash γ k).trace
      = (slash γ a * (1 - gamma5 γ) * (slash γ k + (0 : ℂ) • 1) * (slash γ b * (1 - gamma5 γ))
        * (slash γ p + (0 : ℂ) • 1)).trace := by
  set G := gamma5 γ with hG
  have hGG : G * G = 1 := h.gamma5_mul_self
  have hsw : ∀ x, slash γ x * G = -(G * slash γ x) := h.slash_mul_gamma5
  have hPS : (1 + G) * slash γ p = slash γ p * (1 - G) := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsw, sub_neg_eq_add]
  have hQS : (1 - G) * slash γ b = slash γ b * (1 + G) := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hsw, sub_eq_add_neg]
  have hsq : (1 + G) * (1 + G) = (2 : ℂ) • (1 + G) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hGG]
    simp only [Matrix.one_mul, Matrix.mul_one]
    module
  have h1 : slash γ a * (1 + G) * slash γ p * (slash γ b * (1 + G)) * slash γ k
      = (2 : ℂ) • (slash γ a * slash γ p * slash γ b * slash γ k * (1 - G)) := by
    have e1 : slash γ a * (1 + G) * slash γ p * (slash γ b * (1 + G))
        = slash γ a * slash γ p * ((1 - G) * slash γ b) * (1 + G) := by
      rw [Matrix.mul_assoc (slash γ a) (1 + G), hPS]
      simp only [Matrix.mul_assoc]
    have e2 : (1 + G) * slash γ k = slash γ k * (1 - G) := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hsw, sub_neg_eq_add]
    rw [e1, hQS]
    have e3 : slash γ a * slash γ p * (slash γ b * (1 + G)) * (1 + G)
        = (2 : ℂ) • (slash γ a * slash γ p * slash γ b * (1 + G)) := by
      rw [Matrix.mul_assoc (slash γ a * slash γ p), Matrix.mul_assoc (slash γ b), hsq,
        Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc (slash γ a * slash γ p)]
    rw [e3, Matrix.smul_mul, Matrix.mul_assoc (slash γ a * slash γ p * slash γ b), e2,
      ← Matrix.mul_assoc]
  have htr : ∀ X : Matrix n n ℂ, (X * (1 - G)).trace = X.trace - (G * X).trace := fun X => by
    rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, trace_mul_comm X G]
  rw [h1, trace_smul, htr, trace_four_slash h hcard, trace_gamma5_four_slash h hcard,
    trace_chiral_current h hcard]
  have hdet : fourDet a k b p = -fourDet a p b k := by
    simp [fourDet, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [hdet, smul_eq_mul, minkowski_comm k p, minkowski_comm b p, minkowski_comm k b]
  push_cast
  ring

omit [DecidableEq n] in
private theorem sum_mul_conj_sum (x : ℂ) (a b b' : Fin 4 → Fin 2 → Fin 2 → ℂ)
    (h0 : ∀ α β, ∑ c, ∑ d, b α c d * conj (b' β c d) = 0) :
    ∑ i, ∑ j, ∑ c, ∑ d, (x * ∑ α, a α i j * b α c d)
      * conj (x * ∑ β, a β i j * b' β c d) = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have h1 : ∀ c d, (x * ∑ α, a α i j * b α c d) * conj (x * ∑ β, a β i j * b' β c d)
      = ∑ α, ∑ β, (x * conj x * (a α i j * conj (a β i j))) * (b α c d * conj (b' β c d)) := by
    intro c d
    rw [map_mul, map_sum, mul_mul_mul_comm, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, map_mul]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  simp only [h1]
  have h2 : ∀ f : Fin 2 → Fin 2 → Fin 4 → Fin 4 → ℂ,
      ∑ c, ∑ d, ∑ α, ∑ β, f c d α β = ∑ α, ∑ β, ∑ c, ∑ d, f c d α β := fun f => by
    simp only [Fin.sum_univ_two, ← Finset.sum_add_distrib]
  rw [h2]
  refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
  simp only [← Finset.mul_sum, h0, mul_zero]

/-- **The sum over all spins** for the neutral current with all masses zero:
`128 G² (g_L² (p·k')(q·k) + g_R² (p·q)(k·k'))`, where `p`, `k` are the momenta of the spinors
`uν`, `uν'` of the neutrino and `q`, `k'` those of `ue'`, `ue` of the electron. -/
theorem sum_normSq_neutralAmplitude (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (G gL gR : ℝ) (p k q k' : Momentum) {uν uν' ue' ue : Fin 2 → n → ℂ}
    (hν : IsSpinorPair γ 0 (fourMomentum 0 p) uν)
    (hν' : IsSpinorPair γ 0 (fourMomentum 0 k) uν')
    (he' : IsSpinorPair γ 0 (fourMomentum 0 q) ue')
    (he : IsSpinorPair γ 0 (fourMomentum 0 k') ue) :
    ∑ a, ∑ b, ∑ c, ∑ d, normSq (neutralAmplitude γ G gL gR (uν' a) (uν b) (ue' c) (ue d))
      = 128 * G ^ 2 * (gL ^ 2 * (minkowski (fourMomentum 0 p) (fourMomentum 0 k')
            * minkowski (fourMomentum 0 q) (fourMomentum 0 k))
          + gR ^ 2 * (minkowski (fourMomentum 0 p) (fourMomentum 0 q)
            * minkowski (fourMomentum 0 k) (fourMomentum 0 k'))) := by
  have hL := sum_normSq_muonAmplitude h hcard G 0 0 p k q k' hν hν' he' he
  set P := fourMomentum 0 p with hP
  set K := fourMomentum 0 k with hK
  set Q := fourMomentum 0 q with hQ
  set K' := fourMomentum 0 k' with hK'
  have eν := spinSum_fourMomentum h hcard (by rfl) hν
  have eν' := spinSum_fourMomentum h hcard (by rfl) hν'
  have ee' := spinSum_fourMomentum h hcard (by rfl) he'
  have ee := spinSum_fourMomentum h hcard (by rfl) he
  rw [← hP, ofReal_zero, zero_smul, add_zero] at eν
  rw [← hK, ofReal_zero, zero_smul, add_zero] at eν'
  rw [← hQ, ofReal_zero, zero_smul, add_zero] at ee'
  rw [← hK', ofReal_zero, zero_smul, add_zero] at ee
  -- the right handed current
  have hR : ∑ a, ∑ b, ∑ c, ∑ d, normSq (rightAmplitude γ G (uν' a) (uν b) (ue' c) (ue d))
      = 128 * G ^ 2 * (minkowski P Q * minkowski K K') := by
    set S : ℝ := ∑ a, ∑ b, ∑ c, ∑ d, normSq (∑ α, (metricSign α : ℂ)
      * diracBar γ (uν' a) (γ α * (1 - gamma5 γ)) (uν b)
      * diracBar γ (ue' c) (γ α * (1 + gamma5 γ)) (ue d)) with hS
    have h1 : ∑ a, ∑ b, ∑ c, ∑ d, normSq (rightAmplitude γ G (uν' a) (uν b) (ue' c) (ue d))
        = G ^ 2 / 2 * S := by
      have hg : ∀ z : ℂ, normSq (((G / √2 : ℝ) : ℂ) * z) = G ^ 2 / 2 * normSq z := fun z => by
        rw [normSq_mul, normSq_ofReal, ← sq, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [rightAmplitude, hg]
      simp only [hS, Finset.mul_sum]
    have h2 : S = 256 * (minkowski P Q * minkowski K K') := by
      apply ofReal_injective
      rw [hS, sum_normSq_current_mul_current h, ← contract_chiral P K K' Q]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      have hm : ∀ ν : Fin 4, metricSign ν * metricSign ν = 1 := fun ν => by
        fin_cases ν <;> simp [metricSign]
      have key : ∀ c X Y : ℂ, c * c = 1 → c * (c * X) * (c * Y) = c * X * Y :=
        fun c X Y hc => by linear_combination (c * X * Y) * hc
      have hab : ((metricSign α * metricSign β : ℝ) : ℂ)
          * ((metricSign α * metricSign β : ℝ) : ℂ) = 1 := by
        rw [← ofReal_mul, mul_mul_mul_comm, hm, hm, one_mul, ofReal_one]
      have hg : ∀ μ : Fin 4, γ μ = (metricSign μ : ℂ) • slash γ (unitFour μ) := fun μ => by
        rw [gamma_eq_smul_slash (γ := γ) μ, unitFour]
      have e1 : (γ α * (1 - gamma5 γ) * spinSum γ uν * diracAdjoint γ (γ β * (1 - gamma5 γ))
            * spinSum γ uν').trace
          = ((metricSign α * metricSign β : ℝ) : ℂ)
            * (slash γ (unitFour α) * (1 - gamma5 γ) * (slash γ P + (0 : ℂ) • 1)
              * (slash γ (unitFour β) * (1 - gamma5 γ)) * (slash γ K + (0 : ℂ) • 1)).trace := by
        rw [diracAdjoint_gamma_chiral h, eν, eν', hg α, hg β]
        simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, ofReal_mul,
          zero_smul, add_zero]
        ring
      have e2 : (γ α * (1 + gamma5 γ) * spinSum γ ue * diracAdjoint γ (γ β * (1 + gamma5 γ))
            * spinSum γ ue').trace
          = ((metricSign α * metricSign β : ℝ) : ℂ)
            * (slash γ (unitFour α) * (1 - gamma5 γ) * (slash γ Q + (0 : ℂ) • 1)
              * (slash γ (unitFour β) * (1 - gamma5 γ)) * (slash γ K' + (0 : ℂ) • 1)).trace := by
        rw [diracAdjoint_gamma_antichiral h,
          ← trace_antichiral_current h.toIsClifford hcard, ee, ee', hg α, hg β]
        simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, ofReal_mul]
        ring
      rw [e1, e2, trace_chiral_current h.toIsClifford hcard,
        trace_chiral_current h.toIsClifford hcard]
      exact key _ _ _ hab
    rw [h1, h2]
    ring
  -- the two parts do not interfere
  have hzero : ∀ α β : Fin 4, ∑ c, ∑ d, diracBar γ (ue' c) (γ α * (1 - gamma5 γ)) (ue d)
      * conj (diracBar γ (ue' c) (γ β * (1 + gamma5 γ)) (ue d)) = 0 := by
    intro α β
    have h0 : γ α * (1 - gamma5 γ) * slash γ K' * (γ β * (1 + gamma5 γ)) = 0 := by
      have h1 : (1 - gamma5 γ) * slash γ K' = slash γ K' * (1 + gamma5 γ) := by
        rw [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          h.toIsClifford.slash_mul_gamma5, sub_eq_add_neg]
      have h2 : (1 + gamma5 γ) * γ β = γ β * (1 - gamma5 γ) := by
        rw [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          h.toIsClifford.gamma_mul_gamma5, sub_neg_eq_add]
      have h3 : (1 - gamma5 γ) * (1 + gamma5 γ) = 0 := by
        rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, h.gamma5_mul_self]
        simp only [Matrix.one_mul, Matrix.mul_one]
        abel
      rw [Matrix.mul_assoc (γ α), h1, ← Matrix.mul_assoc (γ α), Matrix.mul_assoc (γ α * _),
        ← Matrix.mul_assoc (1 + gamma5 γ), h2, Matrix.mul_assoc (γ β), h3, Matrix.mul_zero,
        Matrix.mul_zero]
    rw [sum_diracBar_mul_star h, diracAdjoint_gamma_antichiral h, ee, h0, Matrix.zero_mul,
      trace_zero]
  have hcross : ∑ a, ∑ b, ∑ c, ∑ d, muonAmplitude γ G (uν' a) (uν b) (ue' c) (ue d)
      * conj (rightAmplitude γ G (uν' a) (uν b) (ue' c) (ue d)) = 0 :=
    sum_mul_conj_sum ((G / √2 : ℝ) : ℂ)
      (fun α a b => (metricSign α : ℂ) * diracBar γ (uν' a) (γ α * (1 - gamma5 γ)) (uν b))
      (fun α c d => diracBar γ (ue' c) (γ α * (1 - gamma5 γ)) (ue d))
      (fun α c d => diracBar γ (ue' c) (γ α * (1 + gamma5 γ)) (ue d)) hzero
  have hsplit : ∀ x y : ℂ, normSq ((gL : ℂ) * x + (gR : ℂ) * y)
      = gL ^ 2 * normSq x + gR ^ 2 * normSq y + 2 * gL * gR * (x * conj y).re := by
    intro x y
    rw [normSq_add, normSq_mul, normSq_mul, normSq_ofReal, normSq_ofReal, map_mul, conj_ofReal,
      mul_mul_mul_comm, ← ofReal_mul, re_ofReal_mul]
    ring
  have hre : ∑ a, ∑ b, ∑ c, ∑ d, (muonAmplitude γ G (uν' a) (uν b) (ue' c) (ue d)
      * conj (rightAmplitude γ G (uν' a) (uν b) (ue' c) (ue d))).re = 0 := by
    simp only [← re_sum, hcross, zero_re]
  simp only [neutralAmplitude, hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hL, hR, hre]
  ring

/-! ### The cross sections -/

/-- The square of the amplitude of `ν_μ e⁻ → ν_μ e⁻`, averaged over the spin of the electron, in
the centre of momentum frame: the outgoing neutrino has momentum `p`, the electron `q`; `uν`, `ue`
are the incoming spinors. -/
noncomputable def neutrinoSquare (γ : Fin 4 → Matrix n n ℂ) (G gL gR : ℝ)
    (uν' : Momentum → Fin 2 → n → ℂ) (uν : Fin 2 → n → ℂ) (ue' : Momentum → Fin 2 → n → ℂ)
    (ue : Fin 2 → n → ℂ) (p q : Momentum) : ℝ :=
  2⁻¹ * ∑ a, ∑ b, ∑ c, ∑ d, normSq (neutralAmplitude γ G gL gR (uν' p a) (uν b) (ue' q c) (ue d))

/-- The same for the antineutrino: the spinor of its momentum in the initial state stands on the
left of the current, that of the final state on the right. -/
noncomputable def antineutrinoSquare (γ : Fin 4 → Matrix n n ℂ) (G gL gR : ℝ)
    (vν : Fin 2 → n → ℂ) (vν' : Momentum → Fin 2 → n → ℂ) (ue' : Momentum → Fin 2 → n → ℂ)
    (ue : Fin 2 → n → ℂ) (p q : Momentum) : ℝ :=
  2⁻¹ * ∑ a, ∑ b, ∑ c, ∑ d, normSq (neutralAmplitude γ G gL gR (vν a) (vν' p b) (ue' q c) (ue d))

/-- A cross section of the form `|amp|² = |p|² (a + b (1 + cos θ)²)`. -/
private theorem isCrossSection_quadratic_iff {s a b σ : ℝ} (hs : 0 < s) {u : Momentum}
    (hu : ‖u‖ = 1) {W : Momentum → Momentum → ℝ}
    (hW : ∀ p : Momentum, p ≠ 0 → W p (-p) = ‖p‖ ^ 2 * (a + b * (1 + ⟪u, p⟫ / ‖p‖) ^ 2)) :
    IsCrossSection s 0 0 W σ ↔ σ = (a + 4 / 3 * b) / (64 * π) := by
  set g : ℝ → ℝ → ℝ := fun _ z => (a + b * (1 + z) ^ 2) / 4 with hg
  have hgm : Measurable (Function.uncurry g) :=
    Continuous.measurable (by simp only [hg, Function.uncurry_def]; fun_prop)
  have hC : ∀ ρ, ∃ C, ∀ r z, 0 < r → r ≤ ρ → z ∈ Icc (-1 : ℝ) 1 → r ^ 2 * |g r z| ≤ C := by
    intro ρ
    refine ⟨ρ ^ 2 * ((|a| + |b| * 4) / 4), fun r z h0 hr hz => ?_⟩
    have h1 : |(1 + z) ^ 2| ≤ 4 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [hz.1, hz.2]
    have h2 : |g r z| ≤ (|a| + |b| * 4) / 4 := by
      simp only [hg, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num)]
      refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl ?_))
        (by norm_num)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    exact mul_le_mul (pow_le_pow_left₀ h0.le hr 2) h2 (abs_nonneg _) (sq_nonneg _)
  rw [isCrossSection_massless_angle_iff hs hu (g := g) hgm hC (fun p hp => ?_) (by fun_prop)]
  · have hint : ∫ z in (-1 : ℝ)..1, g (√s / 2) z = (a + 4 / 3 * b) / 2 := by
      have h1 : ∫ z in (-1 : ℝ)..1, (1 + z) ^ 2 = 8 / 3 := by
        rw [intervalIntegral.integral_comp_add_left (fun x => x ^ 2), integral_pow]
        norm_num
      simp only [hg]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, h1, smul_eq_mul]
      ring
    rw [hint, show (a + 4 / 3 * b) / 2 / (32 * π) = (a + 4 / 3 * b) / (64 * π) by ring]
  · have := norm_ne_zero_iff.2 hp
    rw [hW p hp]
    simp only [hg]
    field_simp

/-- The scalar products in the centre of momentum frame of particles without mass. -/
private theorem minkowski_massless (x y : Momentum) :
    minkowski (fourMomentum 0 x) (fourMomentum 0 y) = ‖x‖ * ‖y‖ - ⟪x, y⟫ := by
  have h : ∀ x : Momentum, particleEnergy 0 x = ‖x‖ := fun x =>
    shellEnergy_zero_left (norm_nonneg _)
  rw [minkowski_fourMomentum, h, h]

/-- **The cross section of `ν_μ e⁻ → ν_μ e⁻`**: `σ = (G² s/π)(g_L² + g_R²/3)`. -/
theorem isCrossSection_neutrino_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (G gL gR : ℝ) {s σ : ℝ} (hs : 0 < s) {k : Momentum} (hk : ‖k‖ = √s / 2)
    {uν' ue' : Momentum → Fin 2 → n → ℂ} {uν ue : Fin 2 → n → ℂ}
    (hν' : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (uν' p))
    (hν : IsSpinorPair γ 0 (fourMomentum 0 k) uν)
    (he' : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (ue' q))
    (he : IsSpinorPair γ 0 (fourMomentum 0 (-k)) ue) :
    IsCrossSection s 0 0 (neutrinoSquare γ G gL gR uν' uν ue' ue) σ
      ↔ σ = G ^ 2 * s / π * (gL ^ 2 + gR ^ 2 / 3) := by
  have hk0 : 0 < ‖k‖ := hk ▸ div_pos (sqrt_pos.2 hs) two_pos
  set u : Momentum := ‖k‖⁻¹ • k with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hk0.ne']
  have hks : ‖k‖ ^ 2 = s / 4 := by
    rw [hk, div_pow, sq_sqrt hs.le]
    ring
  rw [isCrossSection_quadratic_iff (a := 64 * G ^ 2 * s * gL ^ 2)
    (b := 16 * G ^ 2 * s * gR ^ 2) hs hu1 (fun p hp => ?_),
    show (64 * G ^ 2 * s * gL ^ 2 + 4 / 3 * (16 * G ^ 2 * s * gR ^ 2)) / (64 * π)
      = G ^ 2 * s / π * (gL ^ 2 + gR ^ 2 / 3) by ring]
  have h1 := sum_normSq_neutralAmplitude h hcard G gL gR k p (-p) (-k) hν (hν' p) (he' (-p)) he
  have hc : ⟪u, p⟫ / ‖p‖ = ⟪k, p⟫ / (‖k‖ * ‖p‖) := by
    rw [hu, real_inner_smul_left]
    ring
  rw [neutrinoSquare, h1, hc]
  simp only [minkowski_massless, norm_neg, inner_neg_right, inner_neg_left,
    real_inner_self_eq_norm_sq, real_inner_comm k p]
  have := norm_ne_zero_iff.2 hp
  have := hk0.ne'
  rw [show s = 4 * ‖k‖ ^ 2 by rw [hks]; ring]
  field_simp
  ring

/-- **The cross section of `ν̄_μ e⁻ → ν̄_μ e⁻`**: `σ = (G² s/π)(g_L²/3 + g_R²)`. -/
theorem isCrossSection_antineutrino_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (G gL gR : ℝ) {s σ : ℝ} (hs : 0 < s) {k : Momentum} (hk : ‖k‖ = √s / 2)
    {vν' ue' : Momentum → Fin 2 → n → ℂ} {vν ue : Fin 2 → n → ℂ}
    (hν' : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (vν' p))
    (hν : IsSpinorPair γ 0 (fourMomentum 0 k) vν)
    (he' : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (ue' q))
    (he : IsSpinorPair γ 0 (fourMomentum 0 (-k)) ue) :
    IsCrossSection s 0 0 (antineutrinoSquare γ G gL gR vν vν' ue' ue) σ
      ↔ σ = G ^ 2 * s / π * (gL ^ 2 / 3 + gR ^ 2) := by
  have hk0 : 0 < ‖k‖ := hk ▸ div_pos (sqrt_pos.2 hs) two_pos
  set u : Momentum := ‖k‖⁻¹ • k with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hk0.ne']
  have hks : ‖k‖ ^ 2 = s / 4 := by
    rw [hk, div_pow, sq_sqrt hs.le]
    ring
  rw [isCrossSection_quadratic_iff (a := 64 * G ^ 2 * s * gR ^ 2)
    (b := 16 * G ^ 2 * s * gL ^ 2) hs hu1 (fun p hp => ?_),
    show (64 * G ^ 2 * s * gR ^ 2 + 4 / 3 * (16 * G ^ 2 * s * gL ^ 2)) / (64 * π)
      = G ^ 2 * s / π * (gL ^ 2 / 3 + gR ^ 2) by ring]
  have h1 := sum_normSq_neutralAmplitude h hcard G gL gR p k (-p) (-k) (hν' p) hν (he' (-p)) he
  have hc : ⟪u, p⟫ / ‖p‖ = ⟪k, p⟫ / (‖k‖ * ‖p‖) := by
    rw [hu, real_inner_smul_left]
    ring
  rw [antineutrinoSquare, h1, hc]
  simp only [minkowski_massless, norm_neg, inner_neg_right, inner_neg_left,
    real_inner_self_eq_norm_sq, real_inner_comm k p]
  have := norm_ne_zero_iff.2 hp
  have := hk0.ne'
  rw [show s = 4 * ‖k‖ ^ 2 by rw [hks]; ring]
  field_simp
  ring

/-! ### The couplings of the Z boson -/

/-- The coupling of the Z boson to a particle of weak isospin `t₃` and hypercharge `y`. -/
noncomputable def neutralCoupling (g g' t₃ y : ℝ) : ℝ :=
  g * cosWeinberg g g' * t₃ - g' * sinWeinberg g g' * y

/-- The coupling of the Z boson is `(g/cos θ_W)(T₃ - Q sin²θ_W)` with the charge `Q = T₃ + Y`. -/
theorem neutralCoupling_eq {g : ℝ} (hg : g ≠ 0) (g' t₃ y : ℝ) :
    neutralCoupling g g' t₃ y
      = g / cosWeinberg g g' * (t₃ - sinWeinberg g g' ^ 2 * (t₃ + y)) := by
  have h0 : 0 < g ^ 2 + g' ^ 2 := add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
  have h1 : √(g ^ 2 + g' ^ 2) ≠ 0 := (sqrt_pos.2 h0).ne'
  have h2 : √(g ^ 2 + g' ^ 2) ^ 2 = g ^ 2 + g' ^ 2 := sq_sqrt h0.le
  rw [neutralCoupling, cosWeinberg, sinWeinberg]
  field_simp
  rw [h2]
  ring

/-- The exchange of the Z boson between the neutrino (`T₃ = ½`, `Y = -½`) and a part of the
electron: the coefficient of `[ν̄ γ^α (1-γ⁵) ν][ē γ_α (1∓γ⁵) e]`, each vertex carrying
`(1∓γ⁵)/2` and the propagator `1/M_Z²`. -/
private theorem zExchange {g v : ℝ} (hg : g ≠ 0) (hv : v ≠ 0) (g' t₃ y : ℝ) :
    neutralCoupling g g' (1 / 2) (-1 / 2) * neutralCoupling g g' t₃ y
        / (4 * zMass g g' v ^ 2)
      = fermiCouplingOfW g v / √2 * (t₃ - sinWeinberg g g' ^ 2 * (t₃ + y)) := by
  have h0 : 0 < g ^ 2 + g' ^ 2 := add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
  have h1 : √(g ^ 2 + g' ^ 2) ≠ 0 := (sqrt_pos.2 h0).ne'
  have h2 : (√2 : ℝ) ≠ 0 := (sqrt_pos.2 two_pos).ne'
  rw [neutralCoupling_eq hg, neutralCoupling_eq hg, fermiCouplingOfW, zMass, wMass, cosWeinberg]
  have h3 : (1 / 2 - sinWeinberg g g' ^ 2 * (1 / 2 + -1 / 2) : ℝ) = 1 / 2 := by ring
  rw [h3]
  field_simp
  ring

/-- **`g_L = -½ + sin²θ_W`**: the exchange of the Z boson with the left handed electron
(`T₃ = -½`, `Y = -½`) is `(G/√2) g_L`. -/
theorem zExchange_left {g v : ℝ} (hg : g ≠ 0) (hv : v ≠ 0) (g' : ℝ) :
    neutralCoupling g g' (1 / 2) (-1 / 2) * neutralCoupling g g' (-1 / 2) (-1 / 2)
        / (4 * zMass g g' v ^ 2)
      = fermiCouplingOfW g v / √2 * (-1 / 2 + sinWeinberg g g' ^ 2) := by
  rw [zExchange hg hv]
  ring

/-- **`g_R = sin²θ_W`**: the exchange of the Z boson with the right handed electron (`T₃ = 0`,
`Y = -1`) is `(G/√2) g_R`. -/
theorem zExchange_right {g v : ℝ} (hg : g ≠ 0) (hv : v ≠ 0) (g' : ℝ) :
    neutralCoupling g g' (1 / 2) (-1 / 2) * neutralCoupling g g' 0 (-1)
        / (4 * zMass g g' v ^ 2)
      = fermiCouplingOfW g v / √2 * sinWeinberg g g' ^ 2 := by
  rw [zExchange hg hv]
  ring

/-- **The ratio of the neutrino and antineutrino cross sections determines `sin²θ_W`**: as a
function of `x = sin²θ_W` it decreases strictly on `[0, ½]`. -/
theorem strictAntiOn_neutralRatio :
    StrictAntiOn (fun x : ℝ => ((-1 / 2 + x) ^ 2 + x ^ 2 / 3) / ((-1 / 2 + x) ^ 2 / 3 + x ^ 2))
      (Icc 0 (1 / 2)) := by
  intro a ha b hb hab
  have hD : ∀ x : ℝ, 0 < (-1 / 2 + x) ^ 2 / 3 + x ^ 2 := fun x => by
    nlinarith [sq_nonneg (x - 1 / 8)]
  dsimp only
  rw [div_lt_div_iff₀ (hD b) (hD a)]
  have key : 0 < (a + b) / 4 - a * b := by
    rcases le_or_gt a (1 / 4) with h | h
    · nlinarith [mul_nonneg hb.1 (sub_nonneg.2 h), ha.1]
    · nlinarith [mul_le_mul_of_nonneg_right hb.2 (show 0 ≤ a - 1 / 4 by linarith), hb.2]
  nlinarith [mul_pos (sub_pos.2 hab) key]

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
