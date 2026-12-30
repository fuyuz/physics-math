module

public import PhysicsMath.ParticlePhysics.ChiralSymmetry.LinearSigmaModel
public import PhysicsMath.ParticlePhysics.ChiralSymmetry.PionQuartic

/-!
# The scattering of two pions in the linear sigma model

At tree level two terms contribute: the contact term `-(λ/4)(π²)²` of the Lagrangian and the
exchange of the particle `σ`, which couples to the pions through `-λ f s π²`
(`sigmaPotential_expand`). The sum is `A(s) = -2λ - (2λf)²/(s - m_σ²)`, which for the masses of
the model equals `((m_σ² - m_π²)/f²)(s - m_π²)/(m_σ² - s)`. For a heavy `σ`, at fixed `f` and
`m_π`, it tends to `(s - m_π²)/f²`: the coupling `λ` grows without bound, and the interaction of
pions at low energy stays weak.

## Physical assumptions
**Tree level**, an approximation. The rules that give the amplitude from the Lagrangian are inputs:
the contact term as in `QuarticAmplitude.lean`, and for the exchange of a scalar particle of mass
`m` with momentum `q` between two vertices `g` the term `g²/(m² - q²)` (`scalarExchange`).

## Main definitions
- `scalarExchange g mSq qSq`
- `sigmaModelAmplitude lam f mSq p a`, `sigmaModelA`

## Main results
- `sigmaModelAmplitude_eq`: the form `δ_ab δ_cd A(s) + δ_ac δ_bd A(t) + δ_ad δ_bc A(u)`
- `sigmaModelA_eq`: the form of `A(s)` with the masses
- `tendsto_heavySigma`: the limit of a heavy `σ`

## Not covered
Loops; the width of `σ`, so that the formula has a pole at `s = m_σ²`.

## References
- M. Gell-Mann, M. Lévy, *The axial vector current in beta decay*, Nuovo Cimento 16, 705 (1960)
- S. Weinberg, *Pion Scattering Lengths*, Phys. Rev. Lett. 17, 616 (1966)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ChiralSymmetry

open Filter PhysicsMath.SpaceTime.Minkowski
open scoped Topology

/-- The exchange of a scalar particle with the square `mSq` of the mass and the square `qSq` of the
momentum, between two vertices with the coupling `g`. -/
noncomputable def scalarExchange (g mSq qSq : ℝ) : ℝ := g ^ 2 / (mSq - qSq)

/-- `A(s) = -2λ + (2λf)²/(m_σ² - s)`. -/
noncomputable def sigmaModelA (lam f mSq s : ℝ) : ℝ :=
  -(2 * lam) + scalarExchange (2 * lam * f) mSq s

/-- **The tree amplitude** of the linear sigma model: the contact term of the Lagrangian
`-(λ/4)(π²)²` and the exchange of `σ` in the three channels. -/
noncomputable def sigmaModelAmplitude (lam f mSq : ℝ) (p : Fin 4 → FourVector)
    (a : Fin 4 → Fin 3) : ℂ :=
  quarticAmplitude ((-(lam / 4) : ℂ) • pionQuartic) (pionWaves p a)
    + isospinSum a (scalarExchange (2 * lam * f) mSq (mandelstamS p))
        (scalarExchange (2 * lam * f) mSq (mandelstamT p))
        (scalarExchange (2 * lam * f) mSq (mandelstamU p))

/-- The amplitude has the form `δ_ab δ_cd A(s) + δ_ac δ_bd A(t) + δ_ad δ_bc A(u)`. -/
theorem sigmaModelAmplitude_eq (lam f mSq : ℝ) (p : Fin 4 → FourVector) (a : Fin 4 → Fin 3) :
    sigmaModelAmplitude lam f mSq p a
      = isospinSum a (sigmaModelA lam f mSq (mandelstamS p))
          (sigmaModelA lam f mSq (mandelstamT p)) (sigmaModelA lam f mSq (mandelstamU p)) := by
  rw [sigmaModelAmplitude, quarticAmplitude_smul, quarticAmplitude_pionQuartic, mul_isospinSum,
    isospinSum_add]
  simp only [sigmaModelA]
  push_cast
  congr 1 <;> ring

/-- **The amplitude with the masses of the model**: `A(s) = -2λ - (2λf)²/(s - m_σ²)`
`= ((m_σ² - m_π²)/f²) (s - m_π²)/(m_σ² - s)` for `m_σ² = 2λf² + m_π²`. -/
theorem sigmaModelA_eq {lam f mpiSq msSq s : ℝ} (hf : f ≠ 0) (hs : s ≠ msSq)
    (h : msSq = 2 * lam * f ^ 2 + mpiSq) :
    sigmaModelA lam f msSq s = (msSq - mpiSq) / f ^ 2 * ((s - mpiSq) / (msSq - s)) := by
  have hd : msSq - s ≠ 0 := sub_ne_zero.2 hs.symm
  have h2 : (msSq - mpiSq) / f ^ 2 = 2 * lam := by
    rw [div_eq_iff (pow_ne_zero 2 hf)]
    linear_combination h
  have hmpi : mpiSq = msSq - 2 * lam * f ^ 2 := by linear_combination -h
  rw [h2, sigmaModelA, scalarExchange, hmpi]
  field_simp
  ring

/-- The model at its vacuum: the amplitude with the masses `pionMassSq` and `sigmaMassSq`. -/
theorem sigmaModelA_vacuum {lam v c s : ℝ} (hlam : 0 < lam) (hv : 0 < v) (hc : 0 ≤ c)
    (hs : s ≠ sigmaMassSq lam v c) :
    sigmaModelA lam (vacuumValue lam v c) (sigmaMassSq lam v c) s
      = (sigmaMassSq lam v c - pionMassSq lam v c) / vacuumValue lam v c ^ 2
        * ((s - pionMassSq lam v c) / (sigmaMassSq lam v c - s)) :=
  sigmaModelA_eq (vacuumValue_pos hlam hv hc).ne' hs (sigmaMassSq_eq lam v c)

/-- **A heavy `σ`**: at fixed `f` and `m_π` the amplitude tends to `(s - m_π²)/f²` for
`m_σ → ∞`, where the coupling `λ = (m_σ² - m_π²)/(2f²)` grows without bound. -/
theorem tendsto_heavySigma {f : ℝ} (hf : f ≠ 0) (mpiSq s : ℝ) :
    Tendsto (fun msSq => sigmaModelA ((msSq - mpiSq) / (2 * f ^ 2)) f msSq s) atTop
      (𝓝 ((s - mpiSq) / f ^ 2)) := by
  have hlim : Tendsto (fun msSq : ℝ => (s - mpiSq) / f ^ 2 * (1 + (s - mpiSq) / (msSq - s))) atTop
      (𝓝 ((s - mpiSq) / f ^ 2 * (1 + 0))) := by
    refine tendsto_const_nhds.mul (tendsto_const_nhds.add ?_)
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-s) tendsto_id)
  rw [add_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop s] with msSq hm
  have h : msSq = 2 * ((msSq - mpiSq) / (2 * f ^ 2)) * f ^ 2 + mpiSq := by
    field_simp
    ring
  have hd : msSq - s ≠ 0 := (sub_pos.2 hm).ne'
  rw [sigmaModelA_eq hf hm.ne h]
  field_simp
  ring

end PhysicsMath.ParticlePhysics.ChiralSymmetry
