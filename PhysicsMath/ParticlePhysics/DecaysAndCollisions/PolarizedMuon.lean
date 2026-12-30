module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Contractions
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.PolarizedSpinor

/-!
# The polarized muon

A muon at rest with its spin along the unit vector `n` is described by the spinor `u` with
`γ⁵ s̸ u = u`, `s = (0, n)`, that is, `(Σ·n) u = u` with the generator `Σ/2` of the rotations
(`gamma5_slash_spinVector_mulVec`): the spin is `+½` along `n`. In Fermi's `V - A` coupling the sum of the square of the amplitude
over the other spins is

`64 G² ((p - M s)·k')(q·k)`,

half of the unpolarized one with `p` replaced by `p - M s`. At rest it is proportional to
`|k'| + n·k'`.

## Physical assumptions
The free Dirac equation for the four particles; the amplitude `muonAmplitude`, Fermi's `V - A`
coupling, an input.

## Main definitions
- `polarizedMuonSquare`

## Main results
- `sum_normSq_muonAmplitude_polarized`: **`64 G² ((p - M s)·k')(q·k)`**
- `polarizedMuonSquare_eq`: at rest

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation
open scoped ComplexConjugate ComplexOrder RealInnerProductSpace

variable {m : Type*} [Fintype m] [DecidableEq m] {γ : Fin 4 → Matrix m m ℂ} {M : ℝ}
  {n : Momentum} {u : m → ℂ}

/-! ### The square of the amplitude -/

omit [Fintype m] [DecidableEq m] in
/-- A sum over the pair `(u, 0)` for a function that vanishes at `0`. -/
theorem sum_pair_zero (F : (m → ℂ) → ℝ) (u : m → ℂ) (hF : F 0 = 0) :
    ∑ b : Fin 2, F (![u, 0] b) = F u := by
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hF,
    add_zero]

omit [DecidableEq m] in
theorem diracBar_zero_right (x : m → ℂ) (X : Matrix m m ℂ) : diracBar γ x X 0 = 0 := by
  rw [diracBar, mulVec_zero, dotProduct_zero]

/-- Between two factors `1 - γ⁵` the density matrix of the polarized particle acts as half of the
slash of `p - M s`. -/
private theorem chiral_polarized (h : IsGammaFamily γ) (n : Momentum) (M : ℝ)
    (b : FourVector) :
    (1 - gamma5 γ) * ((slash γ (fourMomentum M 0) + (M : ℂ) • 1)
        * (1 + gamma5 γ * slash γ (spinVector n))) * (slash γ b * (1 - gamma5 γ))
      = (1 - gamma5 γ) * slash γ (fourMomentum M 0 - M • spinVector n)
        * (slash γ b * (1 - gamma5 γ)) := by
  set s := spinVector n with hs
  set p := fourMomentum M 0 with hp
  set G := gamma5 γ with hG
  have hGG : G * G = 1 := h.gamma5_mul_self
  have hsw : ∀ x, slash γ x * G = -(G * slash γ x) := h.toIsClifford.slash_mul_gamma5
  have hsw' : ∀ (x : FourVector) (X : Matrix m m ℂ),
      slash γ x * (G * X) = -(G * (slash γ x * X)) := fun x X => by
    rw [← Matrix.mul_assoc, hsw, Matrix.neg_mul, Matrix.mul_assoc]
  set E : Matrix m m ℂ := (M : ℂ) • 1 + slash γ p * (G * slash γ s) with hE
  have hsplit : (slash γ p + (M : ℂ) • 1) * (1 + G * slash γ s)
      = E + (slash γ p + (M : ℂ) • (G * slash γ s)) := by
    simp only [hE, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul]
    abel
  have hEG : E * G = G * E := by
    have h1 : slash γ p * (G * slash γ s) * G = G * (slash γ p * (G * slash γ s)) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hsw s, Matrix.mul_neg, Matrix.mul_neg,
        hsw' p (G * slash γ s), neg_neg]
    simp only [hE, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, h1]
  have hEP : (1 - G) * E = E * (1 - G) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hEG]
  have hbQ : (1 - G) * (slash γ b * (1 - G)) = 0 := by
    have h1 : (1 - G) * slash γ b = slash γ b * (1 + G) := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hsw, sub_eq_add_neg]
    have h2 : (1 + G) * (1 - G) = 0 := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hGG]
      simp only [Matrix.one_mul, Matrix.mul_one]
      abel
    rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, Matrix.mul_zero]
  have hE0 : (1 - G) * E * (slash γ b * (1 - G)) = 0 := by
    rw [hEP, Matrix.mul_assoc, hbQ, Matrix.mul_zero]
  have hodd : (1 - G) * (slash γ p + (M : ℂ) • (G * slash γ s))
      = (1 - G) * slash γ (p - M • s) := by
    have h1 : (1 - G) * G = -(1 - G) := by
      rw [Matrix.sub_mul, Matrix.one_mul, hGG, neg_sub]
    have h2 : slash γ (p - M • s) = slash γ p - (M : ℂ) • slash γ s := by
      rw [sub_eq_add_neg, slash_add, ← neg_smul, slash_smul, ofReal_neg, neg_smul,
        ← sub_eq_add_neg]
    rw [h2, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      ← Matrix.mul_assoc (1 - G), h1, Matrix.neg_mul, smul_neg, ← sub_eq_add_neg]
  rw [hsplit, Matrix.mul_add, Matrix.add_mul, hE0, zero_add, hodd]

/-- **The sum over the other spins** for a muon at rest with the spin along `n`:
`64 G² ((p - M s)·k')(q·k)`. -/
theorem sum_normSq_muonAmplitude_polarized (h : IsGammaFamily γ) (hcard : Fintype.card m = 4)
    (G me : ℝ) (hM : 0 < M) (hn : ‖n‖ = 1) (k q k' : Momentum)
    (hu : slash γ (fourMomentum M 0) *ᵥ u = (M : ℂ) • u)
    (hu2 : star u ⬝ᵥ u = ((2 * M : ℝ) : ℂ))
    (hspin : (gamma5 γ * slash γ (spinVector n)) *ᵥ u = u) {uν ue v : Fin 2 → m → ℂ}
    (hν : IsSpinorPair γ 0 (fourMomentum 0 k) uν)
    (he : IsSpinorPair γ me (fourMomentum me q) ue)
    (hv : IsSpinorPair γ 0 (fourMomentum 0 k') v) :
    ∑ a, ∑ c, ∑ d, normSq (muonAmplitude γ G (uν a) u (ue c) (v d))
      = 64 * G ^ 2 * (minkowski (fourMomentum M 0 - M • spinVector n) (fourMomentum 0 k')
          * minkowski (fourMomentum me q) (fourMomentum 0 k)) := by
  set P := fourMomentum M 0 - M • spinVector n with hP
  set K := fourMomentum 0 k with hK
  set Q := fourMomentum me q with hQ
  set K' := fourMomentum 0 k' with hK'
  set U : Fin 2 → m → ℂ := ![u, 0] with hU
  set S : ℝ := ∑ a, ∑ b, ∑ c, ∑ d, normSq (∑ α, (metricSign α : ℂ)
    * diracBar γ (uν a) (γ α * (1 - gamma5 γ)) (U b)
    * diracBar γ (ue c) (γ α * (1 - gamma5 γ)) (v d)) with hS
  have h1 : ∑ a, ∑ c, ∑ d, normSq (muonAmplitude γ G (uν a) u (ue c) (v d))
      = G ^ 2 / 2 * S := by
    have hg : ∀ z : ℂ, normSq (((G / √2 : ℝ) : ℂ) * z) = G ^ 2 / 2 * normSq z := fun z => by
      rw [normSq_mul, normSq_ofReal, ← sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hb : ∀ a, (∑ b, ∑ c, ∑ d, normSq (∑ α, (metricSign α : ℂ)
          * diracBar γ (uν a) (γ α * (1 - gamma5 γ)) (U b)
          * diracBar γ (ue c) (γ α * (1 - gamma5 γ)) (v d)))
        = ∑ c, ∑ d, normSq (∑ α, (metricSign α : ℂ)
          * diracBar γ (uν a) (γ α * (1 - gamma5 γ)) u
          * diracBar γ (ue c) (γ α * (1 - gamma5 γ)) (v d)) := fun a =>
      sum_pair_zero (fun x => ∑ c, ∑ d, normSq (∑ α, (metricSign α : ℂ)
        * diracBar γ (uν a) (γ α * (1 - gamma5 γ)) x
        * diracBar γ (ue c) (γ α * (1 - gamma5 γ)) (v d))) u
        (by simp only [diracBar_zero_right, mul_zero, zero_mul, Finset.sum_const_zero, map_zero])
    rw [hS, Finset.sum_congr rfl fun a _ => hb a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => hg _
  have h2 : S = 128 * (minkowski P K' * minkowski K Q) := by
    apply ofReal_injective
    rw [hS, sum_normSq_current_mul_current h]
    have eU : spinSum γ U = (2 : ℂ)⁻¹ • ((slash γ (fourMomentum M 0) + (M : ℂ) • 1)
        * (1 + gamma5 γ * slash γ (spinVector n))) := by
      rw [← vecMulVec_polarizedSpinor h hcard hM hn hu hu2 hspin, spinSum, Fin.sum_univ_two]
      simp [hU]
    have eν := spinSum_fourMomentum h hcard (by rfl) hν
    have ee := spinSum_fourMomentum h hcard (by rfl) he
    have ev := spinSum_fourMomentum h hcard (by rfl) hv
    rw [← hK] at eν
    rw [← hQ] at ee
    rw [← hK'] at ev
    have htot : ((128 * (minkowski P K' * minkowski K Q) : ℝ) : ℂ)
        = 2⁻¹ * ((256 * (minkowski P K' * minkowski K Q) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [htot, ← contract_chiral P K Q K']
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    have hm' : ∀ ν : Fin 4, metricSign ν * metricSign ν = 1 := fun ν => by
      fin_cases ν <;> simp [metricSign]
    have key : ∀ c X Y : ℂ, c * c = 1 → c * (c * (2⁻¹ * X)) * (c * Y) = 2⁻¹ * (c * X * Y) :=
      fun c X Y hc => by linear_combination (c * X * Y * 2⁻¹) * hc
    have hab : ((metricSign α * metricSign β : ℝ) : ℂ)
        * ((metricSign α * metricSign β : ℝ) : ℂ) = 1 := by
      rw [← ofReal_mul, mul_mul_mul_comm, hm', hm', one_mul, ofReal_one]
    have hvert : ∀ (μ : Fin 4), γ μ * (1 - gamma5 γ)
        = (metricSign μ : ℂ) • (slash γ (unitFour μ) * (1 - gamma5 γ)) := fun μ => by
      rw [gamma_eq_smul_slash (γ := γ) μ, Matrix.smul_mul, unitFour]
    have e1 : (γ α * (1 - gamma5 γ) * spinSum γ U * diracAdjoint γ (γ β * (1 - gamma5 γ))
          * spinSum γ (uν)).trace
        = ((metricSign α * metricSign β : ℝ) : ℂ) * (2⁻¹
          * (slash γ (unitFour α) * (1 - gamma5 γ) * (slash γ P + ((0 : ℝ) : ℂ) • 1)
            * (slash γ (unitFour β) * (1 - gamma5 γ))
            * (slash γ K + ((0 : ℝ) : ℂ) • 1)).trace) := by
      have h3 := chiral_polarized h n M (unitFour β)
      rw [← hP] at h3
      have h4 : slash γ (unitFour α) * (1 - gamma5 γ)
            * ((slash γ (fourMomentum M 0) + (M : ℂ) • 1)
              * (1 + gamma5 γ * slash γ (spinVector n)))
            * (slash γ (unitFour β) * (1 - gamma5 γ))
          = slash γ (unitFour α) * (1 - gamma5 γ) * slash γ P
            * (slash γ (unitFour β) * (1 - gamma5 γ)) := by
        have h5 := congrArg (fun X => slash γ (unitFour α) * X) h3
        simpa only [Matrix.mul_assoc] using h5
      rw [diracAdjoint_gamma_chiral h, eU, eν, hvert, hvert]
      simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, ofReal_zero,
        zero_smul, add_zero]
      rw [h4, ofReal_mul]
      ring
    have e2 : (γ α * (1 - gamma5 γ) * spinSum γ v * diracAdjoint γ (γ β * (1 - gamma5 γ))
          * spinSum γ ue).trace
        = ((metricSign α * metricSign β : ℝ) : ℂ)
          * (slash γ (unitFour α) * (1 - gamma5 γ) * (slash γ K' + ((0 : ℝ) : ℂ) • 1)
            * (slash γ (unitFour β) * (1 - gamma5 γ)) * (slash γ Q + (me : ℂ) • 1)).trace := by
      rw [diracAdjoint_gamma_chiral h, ev, ee, hvert, hvert]
      simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, ofReal_mul]
      ring
    rw [e1, e2, trace_chiral_current h.toIsClifford hcard,
      trace_chiral_current h.toIsClifford hcard]
    exact key _ _ _ hab
  rw [h1, h2, minkowski_comm K Q]
  ring

/-- The square of the amplitude of the polarized muon at rest (spinor `u`; for
`γ⁵ s̸ u = u` its spin is `+½` along `n`, by `gamma5_slash_spinVector_mulVec`), summed over the
spins of the final particles, for the momenta `p` of `ν̄_e` and `q` of the electron. -/
noncomputable def polarizedMuonSquare (γ : Fin 4 → Matrix m m ℂ) (G : ℝ) (u : m → ℂ)
    (uν ue v : Momentum → Fin 2 → m → ℂ) (p q : Momentum) : ℝ :=
  ∑ a, ∑ c, ∑ d, normSq (muonAmplitude γ G (uν (-p - q) a) u (ue q c) (v p d))

/-- **The squared amplitude of the polarized muon at rest**:
`32 G² M (E₁ + n·p) ((E₂+E₃)² - E₁² - m_e²)`, where `p` is the momentum of `ν̄_e`. -/
theorem polarizedMuonSquare_eq (h : IsGammaFamily γ) (hcard : Fintype.card m = 4) (G me : ℝ)
    (hM : 0 < M) (hn : ‖n‖ = 1) (hu : slash γ (fourMomentum M 0) *ᵥ u = (M : ℂ) • u)
    (hu2 : star u ⬝ᵥ u = ((2 * M : ℝ) : ℂ))
    (hspin : (gamma5 γ * slash γ (spinVector n)) *ᵥ u = u)
    {uν ue v : Momentum → Fin 2 → m → ℂ}
    (hν : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (uν k))
    (he : ∀ q, IsSpinorPair γ me (fourMomentum me q) (ue q))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) (p q : Momentum) :
    polarizedMuonSquare γ G u uν ue v p q
      = 32 * G ^ 2 * M * (particleEnergy 0 p + ⟪n, p⟫)
        * ((particleEnergy me q + particleEnergy 0 (-p - q)) ^ 2 - particleEnergy 0 p ^ 2
          - me ^ 2) := by
  have h1 : minkowski (fourMomentum M 0 - M • spinVector n) (fourMomentum 0 p)
      = M * (particleEnergy 0 p + ⟪n, p⟫) := by
    have h2 : particleEnergy M 0 = M := by
      rw [particleEnergy, norm_zero, shellEnergy, zero_pow two_ne_zero, zero_add,
        Real.sqrt_sq hM.le]
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, minkowski_spinVector,
      minkowski_fourMomentum, inner_zero_left, sub_zero, h2, smul_eq_mul]
    ring
  rw [polarizedMuonSquare, sum_normSq_muonAmplitude_polarized h hcard G me hM hn (-p - q) q p hu
    hu2 hspin (hν _) (he _) (hv _), h1, minkowski_electron_neutrino]
  ring

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
