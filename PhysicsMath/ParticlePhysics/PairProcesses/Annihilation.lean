module

public import PhysicsMath.Mathematics.HyperboloidAffine
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.ComptonSquare

/-!
# Annihilation of an electron and a positron into two photons

An electron of momentum `a` and a positron of momentum `b`, both of mass `m`, annihilate into two
photons of momenta `k₁`, `k₂` and polarizations `ε₁`, `ε₂`. The amplitude of second order is

`e² v̄(b) [ε̸₂ (a̸ - k̸₁ + m) ε̸₁ / (-2 a·k₁) + ε̸₁ (a̸ - k̸₂ + m) ε̸₂ / (-2 a·k₂)] u(a)`.

It is Compton's amplitude with the incoming photon `-k₁` and the outgoing electron `-b`
(crossing). The square, averaged over the four spin states of the pair and summed over the
polarizations of the two photons, is

`2e⁴ [y/x + x/y + 2m² (1/x + 1/y) - m⁴ (1/x + 1/y)²]`, `x = a·k₁`, `y = a·k₂`.

## Physical assumptions
The free Dirac equation for the electron and the positron, `(a̸ - m) u = 0`, `(b̸ + m) v = 0`. The
amplitude `annihilationAmplitude`, the two diagrams of second order, is an input. The
polarization vectors are real.

## Main definitions
- `annihilationAmplitude`, `annihilationSquare`

## Main results
- `annihilationAmplitude_eq_compton`: **crossing**
- `annihilationAmplitude_gauge_one`, `annihilationAmplitude_gauge_two`: **gauge invariance** in
  both photons
- `annihilationSquare_eq_poly`: the square for momenta that do not add up, which the golden rule
  needs off the energy shell
- `annihilationSquare_eq`: **the square** (Dirac)
- `annihilationSquare_eq_physical`: the same with the two physical polarizations of each photon

## References
- P. A. M. Dirac, *On the Annihilation of Electrons and Protons*, Proc. Camb. Phil. Soc. **26**,
  361 (1930)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.PairProcesses

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- **The amplitude of `e⁻ e⁺ → γ γ`** of second order: electron `a` with spinor `u`, positron `b`
with spinor `v`, photons `k₁`, `k₂` with the polarizations `ε₁`, `ε₂`. -/
noncomputable def annihilationAmplitude (γ : Fin 4 → Matrix n n ℂ) (e m : ℝ)
    (a k₁ k₂ ε₁ ε₂ : FourVector) (v u : n → ℂ) : ℂ :=
  ((e ^ 2 : ℝ) : ℂ)
    * (((-(2 * minkowski a k₁))⁻¹ : ℝ)
        * diracBar γ v (slash γ ε₂ * (slash γ (a - k₁) + (m : ℂ) • 1) * slash γ ε₁) u
      + ((-(2 * minkowski a k₂))⁻¹ : ℝ)
        * diracBar γ v (slash γ ε₁ * (slash γ (a - k₂) + (m : ℂ) • 1) * slash γ ε₂) u)

/-- **Crossing**: the amplitude of annihilation is Compton's amplitude with the incoming photon
`-k₁` and the outgoing electron described by the spinor of the positron. -/
theorem annihilationAmplitude_eq_compton (e m : ℝ) (a k₁ k₂ ε₁ ε₂ : FourVector)
    (v u : n → ℂ) :
    annihilationAmplitude γ e m a k₁ k₂ ε₁ ε₂ v u
      = comptonAmplitude γ e m a (-k₁) k₂ ε₂ ε₁ v u := by
  rw [annihilationAmplitude, comptonAmplitude, comptonTermS, comptonTermU]
  rw [map_neg, mul_neg, ← sub_eq_add_neg, inv_neg (a := 2 * minkowski a k₂), ofReal_neg,
    neg_mul, ← sub_eq_add_neg]

/-! ### Gauge invariance -/

variable {m e : ℝ} {a b k₁ k₂ : FourVector} {u v : n → ℂ}

omit [Fintype n] [DecidableEq n] in
/-- The spinor of the positron solves the equation of the electron for the momentum `-b`. -/
private theorem solves_neg [Fintype n] (hv : slash γ b *ᵥ v = -(m : ℂ) • v) :
    slash γ (-b) *ᵥ v = (m : ℂ) • v := by
  rw [← neg_one_smul ℝ b, slash_smul, smul_mulVec, hv, smul_smul]
  push_cast
  rw [neg_one_mul, neg_neg]

private theorem crossed (ha : minkowski a a = m ^ 2) (hb : minkowski b b = m ^ 2)
    (hmom : a + b = k₁ + k₂) :
    minkowski a a = m ^ 2 ∧ minkowski (-b) (-b) = m ^ 2 ∧ a + -k₁ = -b + k₂ := by
  refine ⟨ha, by simpa using hb, ?_⟩
  rw [← sub_eq_add_neg, sub_eq_iff_eq_add, add_assoc, add_comm k₂, ← sub_eq_neg_add,
    eq_sub_iff_add_eq]
  exact hmom

/-- **Gauge invariance in the first photon**: with `ε₁` replaced by `k₁` the amplitude
vanishes. -/
theorem annihilationAmplitude_gauge_one (h : IsGammaFamily γ) (ha : minkowski a a = m ^ 2)
    (hb : minkowski b b = m ^ 2) (hk₁ : minkowski k₁ k₁ = 0) (hk₂ : minkowski k₂ k₂ = 0)
    (hmom : a + b = k₁ + k₂) (hx : minkowski a k₁ ≠ 0) (hy : minkowski a k₂ ≠ 0)
    (hu : slash γ a *ᵥ u = (m : ℂ) • u) (hv : slash γ b *ᵥ v = -(m : ℂ) • v)
    (ε₂ : FourVector) : annihilationAmplitude γ e m a k₁ k₂ k₁ ε₂ v u = 0 := by
  obtain ⟨c1, c2, c3⟩ := crossed ha hb hmom
  have h1 := comptonAmplitude_gauge_in (e := e) h c1 c2 (k := -k₁) (k' := k₂) (by simpa using hk₁)
    hk₂ c3 (by simpa using hx) hy hu (solves_neg hv) ε₂
  have h2 : comptonFormIn γ e m a (-k₁) k₂ ε₂ v u k₁ = 0 := by
    have h3 : comptonFormIn γ e m a (-k₁) k₂ ε₂ v u (-k₁) = 0 := h1
    rwa [map_neg, neg_eq_zero] at h3
  rw [annihilationAmplitude_eq_compton]
  exact h2

/-- **Gauge invariance in the second photon**. -/
theorem annihilationAmplitude_gauge_two (h : IsGammaFamily γ) (ha : minkowski a a = m ^ 2)
    (hb : minkowski b b = m ^ 2) (hk₁ : minkowski k₁ k₁ = 0) (hk₂ : minkowski k₂ k₂ = 0)
    (hmom : a + b = k₁ + k₂) (hx : minkowski a k₁ ≠ 0) (hy : minkowski a k₂ ≠ 0)
    (hu : slash γ a *ᵥ u = (m : ℂ) • u) (hv : slash γ b *ᵥ v = -(m : ℂ) • v)
    (ε₁ : FourVector) : annihilationAmplitude γ e m a k₁ k₂ ε₁ k₂ v u = 0 := by
  obtain ⟨c1, c2, c3⟩ := crossed ha hb hmom
  rw [annihilationAmplitude_eq_compton]
  exact comptonAmplitude_gauge_out h c1 c2 (by simpa using hk₁) hk₂ c3 (by simpa using hx) hy hu
    (solves_neg hv) ε₁

/-! ### The square -/

/-- The square of the amplitude, averaged over the two spin states of the electron (spinors `u`)
and of the positron (spinors `v`) and summed over the polarizations of both photons, with `-η_μν`
for the sums over the polarizations. -/
noncomputable def annihilationSquare (γ : Fin 4 → Matrix n n ℂ) (e m : ℝ) (a k₁ k₂ : FourVector)
    (v u : Fin 2 → n → ℂ) : ℝ :=
  comptonSquare γ e m a (-k₁) k₂ v u

/-- The square is the average of `|amplitude|²`. -/
theorem annihilationSquare_eq_sum (e m : ℝ) (a k₁ k₂ : FourVector) (v u : Fin 2 → n → ℂ) :
    annihilationSquare γ e m a k₁ k₂ v u
      = 4⁻¹ * ∑ s, ∑ t, ∑ μ, ∑ ν, metricSign μ * metricSign ν
        * normSq (annihilationAmplitude γ e m a k₁ k₂ (unitFour ν) (unitFour μ) (v s) (u t)) := by
  simp only [annihilationSquare, comptonSquare, annihilationAmplitude_eq_compton]

/-- The sum over the spins of the second particle enters the square of Compton's amplitude
linearly, through its matrix `∑ u' ū'`. -/
private theorem exists_comptonSquare_eq_trace (h : IsGammaFamily γ) (e m : ℝ)
    (p k k' : FourVector) (u : Fin 2 → n → ℂ) :
    ∃ K : Matrix n n ℂ, ∀ u' : Fin 2 → n → ℂ,
      (comptonSquare γ e m p k k' u' u : ℂ) = (K * spinSum γ u').trace := by
  set O : Fin 4 → Fin 4 → Matrix n n ℂ := fun μ ν =>
    ((e ^ 2 : ℝ) : ℂ) • (((2 * minkowski p k)⁻¹ : ℝ)
        • (slash γ (unitFour μ) * (slash γ (p + k) + (m : ℂ) • 1) * slash γ (unitFour ν))
      - (((2 * minkowski p k')⁻¹ : ℝ) : ℂ)
        • (slash γ (unitFour ν) * (slash γ (p - k') + (m : ℂ) • 1) * slash γ (unitFour μ)))
    with hO
  have hamp : ∀ (μ ν : Fin 4) (x y : n → ℂ),
      comptonAmplitude γ e m p k k' (unitFour μ) (unitFour ν) x y = diracBar γ x (O μ ν) y := by
    intro μ ν x y
    rw [hO, comptonAmplitude, comptonTermS, comptonTermU]
    simp only [diracBar_smul, diracBar_sub, ← Complex.coe_smul]
  refine ⟨(4 : ℂ)⁻¹ • ∑ μ, ∑ ν, ((metricSign μ * metricSign ν : ℝ) : ℂ)
    • (O μ ν * spinSum γ u * diracAdjoint γ (O μ ν)), fun u' => ?_⟩
  have h1 : ∀ μ ν : Fin 4, ∑ s, ∑ t,
      ((normSq (comptonAmplitude γ e m p k k' (unitFour μ) (unitFour ν) (u' s) (u t)) : ℝ) : ℂ)
        = (O μ ν * spinSum γ u * diracAdjoint γ (O μ ν) * spinSum γ u').trace := by
    intro μ ν
    simp only [← mul_conj, hamp]
    exact sum_diracBar_mul_star h u' u _ _
  have hcomm : ∀ f : Fin 2 → Fin 2 → Fin 4 → Fin 4 → ℂ,
      ∑ s, ∑ t, ∑ μ, ∑ ν, f s t μ ν = ∑ μ, ∑ ν, ∑ s, ∑ t, f s t μ ν := fun f => by
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))
      (t := (Finset.univ : Finset (Fin 4)))]
  rw [comptonSquare, Matrix.smul_mul, trace_smul, smul_eq_mul, ofReal_mul, ofReal_inv,
    ofReal_ofNat]
  congr 1
  simp only [ofReal_sum]
  rw [hcomm, Matrix.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => ofReal_mul _ _

/-- `comptonPoly` is affine in its last three arguments. -/
private theorem comptonPoly_affine (e m x y w α β δ : ℝ) :
    comptonPoly e m x y w α β δ
      = comptonPoly e m x y w 0 0 0
        + (comptonPoly e m x y w 1 0 0 - comptonPoly e m x y w 0 0 0) * α
        + (comptonPoly e m x y w 0 1 0 - comptonPoly e m x y w 0 0 0) * β
        + (comptonPoly e m x y w 0 0 1 - comptonPoly e m x y w 0 0 0) * δ := by
  simp only [comptonPoly]
  ring

/-- **The square for momenta that need not add up**: it is minus Compton's polynomial with the
outgoing electron `-b`. -/
theorem annihilationSquare_eq_poly (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (hm : 0 < m) (b : FourVector) (ha : minkowski a a = m ^ 2) (hk₁ : minkowski k₁ k₁ = 0)
    (hk₂ : minkowski k₂ k₂ = 0) {u v : Fin 2 → n → ℂ}
    (hu : spinSum γ u = slash γ a + (m : ℂ) • 1) (hv : spinSum γ v = slash γ b - (m : ℂ) • 1) :
    annihilationSquare γ e m a k₁ k₂ v u
      = -comptonPoly e m (-minkowski a k₁) (minkowski a k₂) (-minkowski k₁ k₂)
          (-minkowski a b) (minkowski k₁ b) (-minkowski k₂ b) := by
  set x := -minkowski a k₁ with hx
  set y := minkowski a k₂ with hy
  set w := -minkowski k₁ k₂ with hw
  obtain ⟨K, hK⟩ := exists_comptonSquare_eq_trace h e m a (-k₁) k₂ u
  set P : ℝ → ℝ → ℝ → ℝ := comptonPoly e m x y w with hP
  set c₁ := P 1 0 0 - P 0 0 0 with hc₁
  set c₂ := P 0 1 0 - P 0 0 0 with hc₂
  set c₃ := P 0 0 1 - P 0 0 0 with hc₃
  -- the difference of the two sides, as an affine function of the momentum `q`
  set L : FourVector →ₗ[ℝ] ℂ :=
    ((Matrix.traceLinearMap n ℝ ℂ).comp ((LinearMap.mulLeft ℝ K).comp (slashLinear γ)))
      - Complex.ofRealCLM.toLinearMap.comp
        (c₁ • minkowski a + c₂ • minkowski (-k₁) + c₃ • minkowski k₂) with hL
  set c : ℂ := (K * ((m : ℂ) • 1)).trace - (P 0 0 0 : ℂ) with hc
  have hLc : ∀ q, L q + c = (K * (slash γ q + (m : ℂ) • 1)).trace
      - (P (minkowski a q) (minkowski (-k₁) q) (minkowski k₂ q) : ℂ) := by
    intro q
    rw [hP, comptonPoly_affine, ← hP, ← hc₁, ← hc₂, ← hc₃, Matrix.mul_add, trace_add, hc, hL]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, Matrix.traceLinearMap_apply, LinearMap.mulLeft_apply,
      ContinuousLinearMap.coe_coe, Complex.ofRealCLM_apply]
    push_cast [slashLinear, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have hzero : L = 0 ∧ c = 0 := by
    refine affine_eq_zero_of_hyperboloid L c hm fun q hq0 hq => ?_
    have hqq : minkowski q q = m ^ 2 := by
      rw [minkowski_apply]
      linear_combination hq
    obtain ⟨u', hu'⟩ := exists_isSpinorPair h.toIsClifford hcard hqq (Or.inl hq0)
    have hs' := hu'.spinSum_eq h hcard hqq (Or.inl hq0)
    have h1 := comptonSquare_eq_poly (e := e) h hcard (p' := q) (k := -k₁) (k' := k₂) ha
      (by simpa using hk₁) hk₂ hu hs'
    have e1 : minkowski a (-k₁) = x := by rw [map_neg]
    have e2 : minkowski (-k₁) k₂ = w := by rw [map_neg, LinearMap.neg_apply]
    rw [hLc, ← hs', ← hK, h1, e1, e2, sub_self]
  have h2 := hLc (-b)
  rw [hzero.1, hzero.2, LinearMap.zero_apply, add_zero] at h2
  have h3 : slash γ (-b) + (m : ℂ) • 1 = -spinSum γ v := by
    rw [hv, ← neg_one_smul ℝ b, slash_smul, ofReal_neg, ofReal_one, neg_one_smul, neg_sub,
      sub_eq_add_neg, add_comm]
  rw [h3, Matrix.mul_neg, trace_neg, ← hK] at h2
  have e3 : minkowski a (-b) = -minkowski a b := by rw [map_neg]
  have e4 : minkowski (-k₁) (-b) = minkowski k₁ b := by
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  have e5 : minkowski k₂ (-b) = -minkowski k₂ b := by rw [map_neg]
  rw [e3, e4, e5] at h2
  rw [annihilationSquare]
  apply ofReal_injective
  rw [ofReal_neg]
  linear_combination h2

/-- **The square of the amplitude of `e⁻ e⁺ → γ γ`** (Dirac), averaged over the spins of the pair
and summed over the polarizations of the photons:
`2e⁴ [y/x + x/y + 2m² (1/x + 1/y) - m⁴ (1/x + 1/y)²]` with `x = a·k₁`, `y = a·k₂`. -/
theorem annihilationSquare_eq (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (hm : 0 < m)
    (ha : minkowski a a = m ^ 2) (hb : minkowski b b = m ^ 2) (hk₁ : minkowski k₁ k₁ = 0)
    (hk₂ : minkowski k₂ k₂ = 0) (hmom : a + b = k₁ + k₂) (hx : minkowski a k₁ ≠ 0)
    (hy : minkowski a k₂ ≠ 0) {u v : Fin 2 → n → ℂ}
    (hu : spinSum γ u = slash γ a + (m : ℂ) • 1) (hv : spinSum γ v = slash γ b - (m : ℂ) • 1) :
    annihilationSquare γ e m a k₁ k₂ v u
      = 2 * e ^ 4 * (minkowski a k₂ / minkowski a k₁ + minkowski a k₁ / minkowski a k₂
        + 2 * m ^ 2 * (1 / minkowski a k₁ + 1 / minkowski a k₂)
        - m ^ 4 * (1 / minkowski a k₁ + 1 / minkowski a k₂) ^ 2) := by
  obtain ⟨c1, c2, c3⟩ := crossed ha hb hmom
  obtain ⟨e1, e2, e3⟩ := compton_minkowski c1 c2 (k := -k₁) (k' := k₂) (by simpa using hk₁)
    hk₂ c3
  have e4 : minkowski a (-b) = m ^ 2 + minkowski a (-k₁) - minkowski a k₂ := by
    have : -b = a + -k₁ - k₂ := by rw [c3, add_sub_cancel_right]
    rw [this, map_sub, map_add, ha]
  have f1 : minkowski (-k₁) (-b) = minkowski a k₂ := by rw [minkowski_comm, e1]
  have f2 : minkowski k₂ (-b) = minkowski a (-k₁) := by rw [minkowski_comm, e2]
  rw [annihilationSquare_eq_poly h hcard hm b ha hk₁ hk₂ hu hv]
  have g1 : -minkowski a k₁ = minkowski a (-k₁) := by rw [map_neg]
  have g2 : -minkowski k₁ k₂ = minkowski (-k₁) k₂ := by rw [map_neg, LinearMap.neg_apply]
  have g3 : -minkowski a b = minkowski a (-b) := by rw [map_neg]
  have g4 : minkowski k₁ b = minkowski (-k₁) (-b) := by
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  have g5 : -minkowski k₂ b = minkowski k₂ (-b) := by rw [map_neg]
  have g0 : minkowski a (-k₁) = -minkowski a k₁ := map_neg _ _
  rw [g1, g2, g3, g4, g5, e3, e4, f1, f2, g0,
    comptonPoly_onShell e m (neg_ne_zero.2 hx) hy]
  field_simp
  ring

/-- **The same with the two physical polarizations of each photon**, by gauge invariance. -/
theorem annihilationSquare_eq_physical (h : IsGammaFamily γ) (ha : minkowski a a = m ^ 2)
    (hb : minkowski b b = m ^ 2) (hk₁ : minkowski k₁ k₁ = 0) (hk₂ : minkowski k₂ k₂ = 0)
    (hmom : a + b = k₁ + k₂) (hx : minkowski a k₁ ≠ 0) (hy : minkowski a k₂ ≠ 0)
    {u v : Fin 2 → n → ℂ} (hu : ∀ t, slash γ a *ᵥ u t = (m : ℂ) • u t)
    (hv : ∀ s, slash γ b *ᵥ v s = -(m : ℂ) • v s) {ε₁ ε₂ : Fin 2 → FourVector}
    (hε₁ : ∀ i j, minkowski (ε₁ i) (ε₁ j) = if i = j then -1 else 0)
    (hε₂ : ∀ i j, minkowski (ε₂ i) (ε₂ j) = if i = j then -1 else 0)
    (htr₁ : ∀ i, minkowski (ε₁ i) k₁ = 0) (htr₂ : ∀ i, minkowski (ε₂ i) k₂ = 0) :
    annihilationSquare γ e m a k₁ k₂ v u
      = 4⁻¹ * ∑ s, ∑ t, ∑ i, ∑ j,
        normSq (annihilationAmplitude γ e m a k₁ k₂ (ε₁ j) (ε₂ i) (v s) (u t)) := by
  obtain ⟨c1, c2, c3⟩ := crossed ha hb hmom
  rw [annihilationSquare, comptonSquare_eq_physical h c1 c2 (by simpa using hk₁) hk₂ c3
    (by simpa using hx) hy hu (fun s => solves_neg (hv s)) hε₁ hε₂
    (fun i => by rw [map_neg, htr₁, neg_zero]) htr₂]
  simp only [annihilationAmplitude_eq_compton]

end PhysicsMath.ParticlePhysics.PairProcesses
