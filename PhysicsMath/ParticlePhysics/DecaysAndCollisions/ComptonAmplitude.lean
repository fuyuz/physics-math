module

public import PhysicsMath.Mathematics.TransversePolarizations
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Contractions

/-!
# The amplitude of Compton scattering, `γ e → γ e`, and gauge invariance

A photon of momentum `k` and polarization `ε` hits an electron of momentum `p` and mass `m`; the
outgoing momenta are `k'`, `p'`, the outgoing polarization `ε'`. The amplitude of second order is

`e² ū(p') [ε̸' (p̸+k̸+m) ε̸ / (2p·k) - ε̸ (p̸-k̸'+m) ε̸' / (2p·k')] u(p)`.

Replacing `ε` by `k`, or `ε'` by `k'`, gives zero, although each of the two terms alone does not:
this is gauge invariance. It follows that the sum over the two physical polarizations of each
photon may be replaced by `-η_μν`.

## Physical assumptions
The free Dirac equation for the electron. The amplitude `comptonAmplitude`, the two diagrams of
second order, is an input. The polarization vectors are real.

## Main definitions
- `comptonTermS`, `comptonTermU`, `comptonAmplitude`

## Main results
- `comptonAmplitude_gauge_in`, `comptonAmplitude_gauge_out`: **gauge invariance**
- `comptonTermS_gauge`, `sum_normSq_diracBar_slash`, `exists_comptonTermS_gauge_ne_zero`: one term
  alone is not gauge invariant
- `sum_physical_polarizations`: **the sum over the polarizations is `-η_μν`**

## References
- O. Klein, Y. Nishina, *Über die Streuung von Strahlung durch freie Elektronen nach der neuen
  relativistischen Quantendynamik von Dirac*, Z. Phys. **52**, 853 (1929)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §5.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation
open scoped ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The diagram in which the photon is absorbed first: `ū' ε̸' (p̸+k̸+m) ε̸ u / (2p·k)`. -/
noncomputable def comptonTermS (γ : Fin 4 → Matrix n n ℂ) (m : ℝ) (p k ε' ε : FourVector)
    (u' u : n → ℂ) : ℂ :=
  ((2 * minkowski p k)⁻¹ : ℝ)
    * diracBar γ u' (slash γ ε' * (slash γ (p + k) + (m : ℂ) • 1) * slash γ ε) u

/-- The diagram in which the photon is emitted first: `ū' ε̸ (p̸-k̸'+m) ε̸' u / (2p·k')`, without
its sign. -/
noncomputable def comptonTermU (γ : Fin 4 → Matrix n n ℂ) (m : ℝ) (p k' ε' ε : FourVector)
    (u' u : n → ℂ) : ℂ :=
  ((2 * minkowski p k')⁻¹ : ℝ)
    * diracBar γ u' (slash γ ε * (slash γ (p - k') + (m : ℂ) • 1) * slash γ ε') u

/-- **The amplitude of Compton scattering.** -/
noncomputable def comptonAmplitude (γ : Fin 4 → Matrix n n ℂ) (e m : ℝ)
    (p k k' ε' ε : FourVector) (u' u : n → ℂ) : ℂ :=
  ((e ^ 2 : ℝ) : ℂ) * (comptonTermS γ m p k ε' ε u' u - comptonTermU γ m p k' ε' ε u' u)

/-- The amplitude as a linear form of the incoming polarization. -/
noncomputable def comptonFormIn (γ : Fin 4 → Matrix n n ℂ) (e m : ℝ) (p k k' ε' : FourVector)
    (u' u : n → ℂ) : FourVector →ₗ[ℝ] ℂ where
  toFun ε := comptonAmplitude γ e m p k k' ε' ε u' u
  map_add' x y := by
    simp only [comptonAmplitude, comptonTermS, comptonTermU, diracBar, slash_add, Matrix.mul_add,
      Matrix.add_mul, add_mulVec, dotProduct_add]
    ring
  map_smul' c x := by
    simp only [comptonAmplitude, comptonTermS, comptonTermU, diracBar, slash_smul,
      Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, dotProduct_smul, smul_eq_mul,
      RingHom.id_apply, Complex.real_smul]
    ring

/-- The amplitude as a linear form of the outgoing polarization. -/
noncomputable def comptonFormOut (γ : Fin 4 → Matrix n n ℂ) (e m : ℝ) (p k k' ε : FourVector)
    (u' u : n → ℂ) : FourVector →ₗ[ℝ] ℂ where
  toFun ε' := comptonAmplitude γ e m p k k' ε' ε u' u
  map_add' x y := by
    simp only [comptonAmplitude, comptonTermS, comptonTermU, diracBar, slash_add, Matrix.mul_add,
      Matrix.add_mul, add_mulVec, dotProduct_add]
    ring
  map_smul' c x := by
    simp only [comptonAmplitude, comptonTermS, comptonTermU, diracBar, slash_smul,
      Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, dotProduct_smul, smul_eq_mul,
      RingHom.id_apply, Complex.real_smul]
    ring

/-! ### Gauge invariance -/

variable {m e : ℝ} {p p' k k' : FourVector} {u u' : n → ℂ}

/-- The kinematics of `p + k = p' + k'` on the mass shell: `p'·k = p·k'` and `p'·k' = p·k`. -/
theorem compton_minkowski (hp : minkowski p p = m ^ 2) (hp' : minkowski p' p' = m ^ 2)
    (hk : minkowski k k = 0) (hk' : minkowski k' k' = 0) (hmom : p + k = p' + k') :
    minkowski p' k = minkowski p k' ∧ minkowski p' k' = minkowski p k
      ∧ minkowski k k' = minkowski p k - minkowski p k' := by
  have e : p' = p + k - k' := by rw [hmom, add_sub_cancel_right]
  have h1 : minkowski k k' = minkowski p k - minkowski p k' := by
    rw [e] at hp'
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hp, hk, hk',
      minkowski_comm k p, minkowski_comm k' p, minkowski_comm k' k] at hp'
    linear_combination -(1 / 2 : ℝ) * hp'
  refine ⟨?_, ?_, h1⟩
  · rw [e, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hk,
      minkowski_comm k' k, h1]
    ring
  · rw [e, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hk', h1]
    ring

/-- The first diagram with `ε` replaced by `k` is `ū' ε̸' u`. -/
theorem comptonTermS_gauge (h : IsClifford γ) (hk : minkowski k k = 0) (hpk : minkowski p k ≠ 0)
    (hu : slash γ p *ᵥ u = (m : ℂ) • u) (ε' : FourVector) (u' : n → ℂ) :
    comptonTermS γ m p k ε' k u' u = diracBar γ u' (slash γ ε') u := by
  have hkk : slash γ k * slash γ k = 0 := by
    rw [h.slash_mul_self, hk, ofReal_zero, zero_smul]
  have hswap : slash γ p * slash γ k
      = ((2 * minkowski p k : ℝ) : ℂ) • 1 - slash γ k * slash γ p :=
    eq_sub_of_add_eq (h.slash_mul_slash_add p k)
  have h1 : ((slash γ (p + k) + (m : ℂ) • 1) * slash γ k) *ᵥ u
      = ((2 * minkowski p k : ℝ) : ℂ) • u := by
    rw [slash_add, Matrix.add_mul, Matrix.add_mul, hkk, add_zero, Matrix.smul_mul,
      Matrix.one_mul, hswap, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
      ← mulVec_mulVec, hu, mulVec_smul, sub_add_cancel]
  rw [comptonTermS, diracBar, diracBar, Matrix.mul_assoc (slash γ ε'), ← Matrix.mul_assoc (γ 0),
    ← mulVec_mulVec u, h1, mulVec_smul, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← ofReal_mul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero hpk), ofReal_one, one_mul]

/-- **Gauge invariance for the incoming photon**: with `ε` replaced by `k` the amplitude
vanishes, whatever `ε'`. -/
theorem comptonAmplitude_gauge_in (h : IsGammaFamily γ) (hp : minkowski p p = m ^ 2)
    (hp' : minkowski p' p' = m ^ 2) (hk : minkowski k k = 0) (hk' : minkowski k' k' = 0)
    (hmom : p + k = p' + k') (hpk : minkowski p k ≠ 0) (hpk' : minkowski p k' ≠ 0)
    (hu : slash γ p *ᵥ u = (m : ℂ) • u) (hu' : slash γ p' *ᵥ u' = (m : ℂ) • u')
    (ε' : FourVector) : comptonAmplitude γ e m p k k' ε' k u' u = 0 := by
  have hkin := (compton_minkowski hp hp' hk hk' hmom).1
  have hkk : slash γ k * slash γ k = 0 := by
    rw [h.slash_mul_self, hk, ofReal_zero, zero_smul]
  have hsw : slash γ k * slash γ p'
      = ((2 * minkowski p k' : ℝ) : ℂ) • 1 - slash γ p' * slash γ k :=
    eq_sub_of_add_eq (by rw [← hkin, minkowski_comm]; exact h.slash_mul_slash_add k p')
  have hq : p - k' = p' - k := by rw [sub_eq_sub_iff_add_eq_add]; exact hmom
  have h1 : slash γ k * (slash γ (p - k') + (m : ℂ) • 1) * slash γ ε'
      = ((2 * minkowski p k' : ℝ) : ℂ) • slash γ ε'
        - slash γ p' * (slash γ k * slash γ ε')
        + (m : ℂ) • (slash γ k * slash γ ε') := by
    rw [hq, sub_eq_add_neg p', slash_add, ← neg_one_smul ℝ k, slash_smul, ofReal_neg, ofReal_one,
      neg_one_smul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_neg, hkk, neg_zero, add_zero,
      hsw, Matrix.mul_smul, Matrix.mul_one, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have h2 : comptonTermU γ m p k' ε' k u' u = diracBar γ u' (slash γ ε') u := by
    have h3 : diracBar γ u' (slash γ k * (slash γ (p - k') + (m : ℂ) • 1) * slash γ ε') u
        = ((2 * minkowski p k' : ℝ) : ℂ) * diracBar γ u' (slash γ ε') u := by
      have h4 := diracBar_slash_mul h hu' (slash γ k * slash γ ε') u
      rw [h1]
      simp only [diracBar, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, add_mulVec,
        sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
        smul_eq_mul] at h4 ⊢
      rw [h4, sub_add_cancel]
    rw [comptonTermU, h3, ← mul_assoc, ← ofReal_mul,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero hpk'), ofReal_one, one_mul]
  rw [comptonAmplitude, comptonTermS_gauge h.toIsClifford hk hpk hu, h2, sub_self, mul_zero]

/-- **Gauge invariance for the outgoing photon**: with `ε'` replaced by `k'` the amplitude
vanishes, whatever `ε`. -/
theorem comptonAmplitude_gauge_out (h : IsGammaFamily γ) (hp : minkowski p p = m ^ 2)
    (hp' : minkowski p' p' = m ^ 2) (hk : minkowski k k = 0) (hk' : minkowski k' k' = 0)
    (hmom : p + k = p' + k') (hpk : minkowski p k ≠ 0) (hpk' : minkowski p k' ≠ 0)
    (hu : slash γ p *ᵥ u = (m : ℂ) • u) (hu' : slash γ p' *ᵥ u' = (m : ℂ) • u')
    (ε : FourVector) : comptonAmplitude γ e m p k k' k' ε u' u = 0 := by
  have hkin := (compton_minkowski hp hp' hk hk' hmom).2.1
  have hkk : slash γ k' * slash γ k' = 0 := by
    rw [h.slash_mul_self, hk', ofReal_zero, zero_smul]
  have hswap : slash γ p * slash γ k'
      = ((2 * minkowski p k' : ℝ) : ℂ) • 1 - slash γ k' * slash γ p :=
    eq_sub_of_add_eq (h.slash_mul_slash_add p k')
  have hsw : slash γ k' * slash γ p'
      = ((2 * minkowski p k : ℝ) : ℂ) • 1 - slash γ p' * slash γ k' :=
    eq_sub_of_add_eq (by rw [← hkin, minkowski_comm]; exact h.slash_mul_slash_add k' p')
  have h1 : comptonTermU γ m p k' k' ε u' u = diracBar γ u' (slash γ ε) u := by
    have h2 : ((slash γ (p - k') + (m : ℂ) • 1) * slash γ k') *ᵥ u
        = ((2 * minkowski p k' : ℝ) : ℂ) • u := by
      rw [sub_eq_add_neg, slash_add, ← neg_one_smul ℝ k', slash_smul, ofReal_neg, ofReal_one,
        neg_one_smul, Matrix.add_mul, Matrix.add_mul, Matrix.neg_mul, hkk, neg_zero, add_zero,
        Matrix.smul_mul, Matrix.one_mul, hswap, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
        smul_mulVec, ← mulVec_mulVec, hu, mulVec_smul, sub_add_cancel]
    rw [comptonTermU, diracBar, diracBar, Matrix.mul_assoc (slash γ ε),
      ← Matrix.mul_assoc (γ 0), ← mulVec_mulVec u, h2, mulVec_smul, dotProduct_smul,
      smul_eq_mul, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hpk'),
      ofReal_one, one_mul]
  have h3 : comptonTermS γ m p k k' ε u' u = diracBar γ u' (slash γ ε) u := by
    have h4 : slash γ k' * (slash γ (p + k) + (m : ℂ) • 1) * slash γ ε
        = ((2 * minkowski p k : ℝ) : ℂ) • slash γ ε
          - slash γ p' * (slash γ k' * slash γ ε)
          + (m : ℂ) • (slash γ k' * slash γ ε) := by
      rw [hmom, slash_add, Matrix.mul_add, Matrix.mul_add, hkk, add_zero, hsw, Matrix.mul_smul,
        Matrix.mul_one, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mul, Matrix.mul_assoc]
    have h5 : diracBar γ u' (slash γ k' * (slash γ (p + k) + (m : ℂ) • 1) * slash γ ε) u
        = ((2 * minkowski p k : ℝ) : ℂ) * diracBar γ u' (slash γ ε) u := by
      have h6 := diracBar_slash_mul h hu' (slash γ k' * slash γ ε) u
      rw [h4]
      simp only [diracBar, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, add_mulVec,
        sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
        smul_eq_mul] at h6 ⊢
      rw [h6, sub_add_cancel]
    rw [comptonTermS, h5, ← mul_assoc, ← ofReal_mul,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero hpk), ofReal_one, one_mul]
  rw [comptonAmplitude, h3, h1, sub_self, mul_zero]

/-! ### One diagram alone is not gauge invariant -/

/-- The square of `ū' ε̸ u` summed over the spins:
`4 [2 (ε·p)(ε·p') - (ε·ε)(p·p' - m²)]`. -/
theorem sum_normSq_diracBar_slash (h : IsGammaFamily γ) (ε : FourVector)
    {u u' : Fin 2 → n → ℂ} (hu : spinSum γ u = slash γ p + (m : ℂ) • 1)
    (hu' : spinSum γ u' = slash γ p' + (m : ℂ) • 1) (hcard : Fintype.card n = 4) :
    ∑ s, ∑ t, normSq (diracBar γ (u' s) (slash γ ε) (u t))
      = 4 * (2 * (minkowski ε p * minkowski ε p')
          - minkowski ε ε * (minkowski p p' - m ^ 2)) := by
  apply ofReal_injective
  simp only [ofReal_sum, ← mul_conj]
  rw [sum_diracBar_mul_star h, diracAdjoint_slash h, hu, hu',
    trace_vector_current h.toIsClifford hcard, minkowski_comm p ε]
  push_cast
  ring

/-- **The first diagram alone is not gauge invariant**: for an outgoing polarization with
`ε'·p = 0` and `ε'·ε' = -1`, and `p'` with `p·p' ≠ m²` (a photon that is scattered), there are
spin states for which the diagram with `ε = k` does not vanish. -/
theorem exists_comptonTermS_gauge_ne_zero (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (hk : minkowski k k = 0) (hpk : minkowski p k ≠ 0) {ε' : FourVector}
    (hε : minkowski ε' p = 0) (hε' : minkowski ε' ε' = -1) (hpp : minkowski p p' ≠ m ^ 2)
    {u u' : Fin 2 → n → ℂ} (hu : ∀ t, slash γ p *ᵥ u t = (m : ℂ) • u t)
    (hsu : spinSum γ u = slash γ p + (m : ℂ) • 1)
    (hsu' : spinSum γ u' = slash γ p' + (m : ℂ) • 1) :
    ∃ s t, comptonTermS γ m p k ε' k (u' s) (u t) ≠ 0 := by
  by_contra hc
  push Not at hc
  have h1 := sum_normSq_diracBar_slash h ε' hsu hsu' hcard
  rw [Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => by
    rw [← comptonTermS_gauge h.toIsClifford hk hpk (hu t), hc s t, map_zero], hε, hε',
    zero_mul, mul_zero, zero_sub, neg_one_mul, neg_neg] at h1
  exact hpp (sub_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left four_ne_zero))

/-! ### The sum over the polarizations -/

/-- **The sum over the two physical polarizations of each photon may be replaced by `-η_μν`**,
because the amplitude is gauge invariant. -/
theorem sum_physical_polarizations (h : IsGammaFamily γ) (hp : minkowski p p = m ^ 2)
    (hp' : minkowski p' p' = m ^ 2) (hk : minkowski k k = 0) (hk' : minkowski k' k' = 0)
    (hmom : p + k = p' + k') (hpk : minkowski p k ≠ 0) (hpk' : minkowski p k' ≠ 0)
    (hu : slash γ p *ᵥ u = (m : ℂ) • u) (hu' : slash γ p' *ᵥ u' = (m : ℂ) • u')
    {ε ε' : Fin 2 → FourVector} (hε : ∀ i j, minkowski (ε i) (ε j) = if i = j then -1 else 0)
    (hε' : ∀ i j, minkowski (ε' i) (ε' j) = if i = j then -1 else 0)
    (htr : ∀ i, minkowski (ε i) k = 0) (htr' : ∀ i, minkowski (ε' i) k' = 0) :
    ∑ i, ∑ j, normSq (comptonAmplitude γ e m p k k' (ε' i) (ε j) u' u)
      = ∑ μ, ∑ ν, metricSign μ * metricSign ν
        * normSq (comptonAmplitude γ e m p k k' (unitFour μ) (unitFour ν) u' u) := by
  have hk0 : k ≠ 0 := fun h0 => hpk (by rw [h0, map_zero])
  have hk0' : k' ≠ 0 := fun h0 => hpk' (by rw [h0, map_zero])
  have hin : ∀ x : FourVector, ∑ j, normSq (comptonAmplitude γ e m p k k' x (ε j) u' u)
      = -∑ ν, metricSign ν * normSq (comptonAmplitude γ e m p k k' x (unitFour ν) u' u) := by
    intro x
    rw [Fin.sum_univ_two]
    exact sum_sq_transverse hk0 hk (by simp [hε]) (by simp [hε]) (by simp [hε]) (htr 0) (htr 1)
      (comptonFormIn γ e m p k k' x u' u)
      (comptonAmplitude_gauge_in h hp hp' hk hk' hmom hpk hpk' hu hu' x)
  have hout : ∀ y : FourVector, ∑ i, normSq (comptonAmplitude γ e m p k k' (ε' i) y u' u)
      = -∑ μ, metricSign μ * normSq (comptonAmplitude γ e m p k k' (unitFour μ) y u' u) := by
    intro y
    rw [Fin.sum_univ_two]
    exact sum_sq_transverse hk0' hk' (by simp [hε']) (by simp [hε']) (by simp [hε']) (htr' 0)
      (htr' 1) (comptonFormOut γ e m p k k' y u' u)
      (comptonAmplitude_gauge_out h hp hp' hk hk' hmom hpk hpk' hu hu' y)
  simp only [hin]
  rw [Finset.sum_neg_distrib, Finset.sum_comm]
  simp only [← Finset.mul_sum, hout, mul_neg, Finset.sum_neg_distrib, neg_neg]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
