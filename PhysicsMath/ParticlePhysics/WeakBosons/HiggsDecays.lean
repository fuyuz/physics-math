module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Contractions
public import PhysicsMath.ParticlePhysics.Electroweak.Masses
public import PhysicsMath.ParticlePhysics.WeakBosons.Polarizations
public import PhysicsMath.ParticlePhysics.WeakBosons.TwoBodyRates

/-!
# The decays of the Higgs boson into two fermions and into two vector bosons

With the replacement `v → v + h` in the mass terms of `Electroweak/Masses.lean`, the Higgs boson
couples to a fermion with `m/v`, to `W⁺W⁻` with `2 m_W²/v` and to `ZZ` with `m_Z²/v`, which counts
twice in the amplitude because the two particles are equal. The rates at lowest order are

`Γ(H → f f̄) = (m² M/(8π v²)) (1 - 4m²/M²)^{3/2}`,
`Γ(H → W⁺W⁻) = (M³/(16π v²)) √(1 - x) (1 - x + ¾x²)`, `x = 4m_W²/M²`,

and `Γ(H → ZZ)` is half of the latter with `m_Z`. The rates into fermions are proportional to the
squares of their masses, apart from the phase space; for a heavy Higgs boson the rate into vector
bosons grows as `M³`, and the longitudinal polarizations dominate.

## Physical assumptions
The golden rule; the free Dirac equation for the fermions; the polarizations of a massive vector
particle. The amplitudes are inputs: their couplings are read off the Lagrangian density of
`Electroweak/` (`norm_sq_ewRep_vacuum_add`, `leptonYukawa_vacuum_add_mass`). That the rate into two
equal particles is half of that of the golden rule for distinct ones is an input too.

## Main definitions
- `higgsFermionAmplitude`, `higgsFermionSquare`, `higgsVectorSquare`, `higgsLongitudinalSquare`

## Main results
- `norm_sq_ewRep_vacuum_add`, `leptonYukawa_vacuum_add_mass`: **the couplings**
- `isDecayRate_higgsFermion_iff`: **`H → f f̄`**
- `isDecayRate_higgsVector_iff`: **`H → W⁺W⁻`**; `isDecayRate_higgsZZ_iff`: `H → ZZ`
- `isDecayRate_higgsLongitudinal_iff`, `tendsto_higgsLongitudinal_fraction`
- `tendsto_higgsVectorRate_div_cube`: `Γ/M³ → 1/(16π v²)`

## Not covered
Decays through loops (into two photons or two gluons), decays with one vector boson off the mass
shell, which are important below `2 m_W`, the running of the quark masses, radiative corrections.

## References
- S. Weinberg, *A Model of Leptons*, Phys. Rev. Lett. **19**, 1264 (1967)
- J. Ellis, M. K. Gaillard, D. V. Nanopoulos, *A phenomenological profile of the Higgs boson*,
  Nucl. Phys. B **106**, 292 (1976)
- B. W. Lee, C. Quigg, H. B. Thacker, *Weak interactions at very high energies: The role of the
  Higgs-boson mass*, Phys. Rev. D **16**, 1519 (1977)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.WeakBosons

open Matrix Complex Filter Real PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.Electroweak
open scoped Topology

/-! ### The couplings -/

/-- **The couplings to the vector bosons**: the term `|D_μ φ|²` of the field `(0, (v + h)/√2)` is
the mass term plus `h [(2m_W²/v) (W¹² + W²²)/2 + (m_Z²/v) Z²]` plus terms with `h²`. -/
theorem norm_sq_ewRep_vacuum_add {v : ℝ} (hv : v ≠ 0) (g g' h : ℝ) (W : Fin 3 → ℝ) (B : ℝ) :
    ‖ewRep (coupled g g' W B) (vacuum (v + h))‖ ^ 2
      = 1 / 2 * (wMass g v ^ 2 * (W 0 ^ 2 + W 1 ^ 2)
          + zMass g g' v ^ 2 * zField g g' (W 2) B ^ 2)
        + h * (2 * wMass g v ^ 2 / v * ((W 0 ^ 2 + W 1 ^ 2) / 2)
          + zMass g g' v ^ 2 / v * zField g g' (W 2) B ^ 2)
        + h ^ 2 / (2 * v ^ 2) * (wMass g v ^ 2 * (W 0 ^ 2 + W 1 ^ 2)
          + zMass g g' v ^ 2 * zField g g' (W 2) B ^ 2) := by
  have hw : wMass g (v + h) = wMass g v * (1 + h / v) := by
    rw [wMass, wMass]
    field_simp
  have hz : zMass g g' (v + h) = zMass g g' v * (1 + h / v) := by
    rw [zMass, zMass]
    field_simp
  rw [norm_sq_ewRep_vacuum_coupled, hw, hz]
  field_simp
  ring

/-- **The coupling to a fermion** of mass `m = y v/√2` is `m/v`. -/
theorem leptonYukawa_vacuum_add_mass {v : ℝ} (hv : v ≠ 0) (y h : ℝ) (L : Fin 2 → ℂ) (e : ℂ) :
    leptonYukawa y L e (vacuum (v + h)).ofLp
      = ((y * v / √2 + y * v / √2 / v * h : ℝ) : ℂ) * (starRingEnd ℂ (L 1) * e) := by
  rw [leptonYukawa_vacuum_add, show y * v / √2 / v = y / √2 by field_simp]

/-! ### Two fermions -/

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The amplitude `(m/v) ū w` of `H → f f̄`. -/
noncomputable def higgsFermionAmplitude (γ : Fin 4 → Matrix n n ℂ) (m v : ℝ) (u w : n → ℂ) : ℂ :=
  ((m / v : ℝ) : ℂ) * diracBar γ u 1 w

/-- Its square summed over the spins of the fermion (momentum `p`) and the antifermion
(momentum `q`). -/
noncomputable def higgsFermionSquare (γ : Fin 4 → Matrix n n ℂ) (m v : ℝ)
    (u w : Momentum → Fin 2 → n → ℂ) (p q : Momentum) : ℝ :=
  ∑ s, ∑ t, normSq (higgsFermionAmplitude γ m v (u p s) (w q t))

/-- **The sum over the spins**: `4 (m/v)² (p·q - m²)`. -/
theorem higgsFermionSquare_eq (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (m v : ℝ)
    {u w : Momentum → Fin 2 → n → ℂ} (hu : ∀ p, IsSpinorPair γ m (fourMomentum m p) (u p))
    (hw : ∀ q, IsSpinorPair γ (-m) (fourMomentum m q) (w q)) (p q : Momentum) :
    higgsFermionSquare γ m v u w p q
      = 4 * (m / v) ^ 2 * (minkowski (fourMomentum m p) (fourMomentum m q) - m ^ 2) := by
  have hodd : ∀ a : FourVector, (slash γ a).trace = 0 := fun a => by
    simpa using (trace_prod_slash_of_odd h.toIsClifford (l := [a]) (by simp)).1
  have htr : ∑ s, ∑ t, diracBar γ (u p s) 1 (w q t)
        * starRingEnd ℂ (diracBar γ (u p s) 1 (w q t))
      = ((4 * (minkowski (fourMomentum m p) (fourMomentum m q) - m ^ 2) : ℝ) : ℂ) := by
    rw [sum_diracBar_mul_star h, diracAdjoint_one h.toIsClifford,
      spinSum_fourMomentum h hcard (by rfl) (hu p),
      spinSum_fourMomentum h hcard (by rw [neg_sq]) (hw q), Matrix.one_mul, Matrix.mul_one,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, trace_add,
      trace_smul, hodd, trace_slash_mul_slash h.toIsClifford hcard, trace_one, hcard,
      smul_eq_mul]
    rw [minkowski_comm]
    push_cast
    ring
  apply ofReal_injective
  have h1 : ((higgsFermionSquare γ m v u w p q : ℝ) : ℂ) = (((m / v) ^ 2 : ℝ) : ℂ)
      * ∑ s, ∑ t, diracBar γ (u p s) 1 (w q t)
        * starRingEnd ℂ (diracBar γ (u p s) 1 (w q t)) := by
    simp only [higgsFermionSquare, higgsFermionAmplitude, ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_conj, map_mul, conj_ofReal, ofReal_pow]
    ring
  rw [h1, htr, ← ofReal_mul]
  congr 1
  ring

/-- **The rate of `H → f f̄`** for `0 < 2m < M`, multiplied by `K` (the number of colours):
`Γ = K (m² M/(8π v²)) (1 - 4m²/M²)^{3/2}`. -/
theorem isDecayRate_higgsFermion_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    {m M v Γ : ℝ} (hm : 0 < m) (hM : 2 * m < M) (hv : v ≠ 0) (K : ℝ)
    {u w : Momentum → Fin 2 → n → ℂ} (hu : ∀ p, IsSpinorPair γ m (fourMomentum m p) (u p))
    (hw : ∀ q, IsSpinorPair γ (-m) (fourMomentum m q) (w q)) :
    IsDecayRate₂ M m m (fun p q => K * higgsFermionSquare γ m v u w p q) Γ
      ↔ Γ = K * (m ^ 2 * M / (8 * π * v ^ 2) * √(1 - 4 * m ^ 2 / M ^ 2) ^ 3) := by
  have hM0 : 0 < M := (mul_pos two_pos hm).trans hM
  rw [isDecayRate₂_equal_iff (g := fun r => K * (8 * (m / v) ^ 2 * r ^ 2)) hm hM (by fun_prop)
    (fun p _ => ?_)]
  · have hR : √(M ^ 2 / 4 - m ^ 2) = M / 2 * √(1 - 4 * m ^ 2 / M ^ 2) := by
      rw [show M ^ 2 / 4 - m ^ 2 = (M / 2) ^ 2 * (1 - 4 * m ^ 2 / M ^ 2) by
          field_simp
          ring,
        sqrt_mul (sq_nonneg _), sqrt_sq (half_pos hM0).le]
    have key : ∀ b : ℝ, M / 2 * b * (K * (8 * (m / v) ^ 2 * (M / 2 * b) ^ 2)) / (8 * π * M ^ 2)
        = K * (m ^ 2 * M / (8 * π * v ^ 2) * b ^ 3) := fun b => by
      have := pi_ne_zero
      have := hM0.ne'
      field_simp
      ring
    rw [hR, key]
  · rw [higgsFermionSquare_eq h hcard m v hu hw, minkowski_fourMomentum, particleEnergy_neg,
      inner_neg_right, real_inner_self_eq_norm_sq, ← sq, particleEnergy,
      Mathematics.shellEnergy_sq]
    ring

/-! ### Two vector bosons -/

/-- The square of the amplitude `(2m²/v) ε·ε'` of `H → V V`, summed over the polarizations of the
two bosons of momenta `p` and `q`. -/
noncomputable def higgsVectorSquare (m v : ℝ) (ε : Momentum → Fin 3 → FourVector)
    (p q : Momentum) : ℝ :=
  ∑ i, ∑ j, (2 * m ^ 2 / v * minkowski (ε p i) (ε q j)) ^ 2

/-- The same for two longitudinal bosons. -/
noncomputable def higgsLongitudinalSquare (m v : ℝ) (p q : Momentum) : ℝ :=
  (2 * m ^ 2 / v
    * minkowski (longitudinalPolarization m p) (longitudinalPolarization m q)) ^ 2

/-- **The sum over the polarizations**: `(4m⁴/v²) (2 + (P·Q)²/m⁴)`. -/
theorem higgsVectorSquare_eq {m : ℝ} (hm : m ≠ 0) (v : ℝ) {ε : Momentum → Fin 3 → FourVector}
    (hε : ∀ p, IsPolarizationTriple (fourMomentum m p) m (ε p)) (p q : Momentum) :
    higgsVectorSquare m v ε p q
      = (2 * m ^ 2 / v) ^ 2
        * (2 + minkowski (fourMomentum m p) (fourMomentum m q) ^ 2 / m ^ 4) := by
  set P := fourMomentum m p with hP
  set Q := fourMomentum m q with hQ
  have hPP : minkowski P P = m ^ 2 := minkowski_fourMomentum_self _ _
  have hQQ : minkowski Q Q = m ^ 2 := minkowski_fourMomentum_self _ _
  have h1 : ∀ i, ∑ j, minkowski (ε p i) (ε q j) ^ 2 = 1 + minkowski Q (ε p i) ^ 2 / m ^ 2 := by
    intro i
    rw [(hε q).sum_sq_minkowski hm hQQ, ← hQ, (hε p).orthonormal, ite_eq_left rfl, neg_neg,
      minkowski_comm Q]
  have h2 : ∑ i, ∑ j, minkowski (ε p i) (ε q j) ^ 2
      = 2 + minkowski P Q ^ 2 / m ^ 4 := by
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← Finset.sum_div,
      (hε p).sum_sq_minkowski hm hPP, hQQ, minkowski_comm Q, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
    field_simp
    ring
  simp only [higgsVectorSquare, mul_pow _ (minkowski _ _), ← Finset.mul_sum, h2]

/-- The product `P·Q` of two particles of mass `m` with the momenta `p`, `-p`. -/
private theorem minkowski_back_to_back (m : ℝ) (p : Momentum) :
    minkowski (fourMomentum m p) (fourMomentum m (-p)) = 2 * ‖p‖ ^ 2 + m ^ 2 := by
  rw [minkowski_fourMomentum, particleEnergy_neg, inner_neg_right, real_inner_self_eq_norm_sq,
    ← sq, particleEnergy, Mathematics.shellEnergy_sq]
  ring

/-- The momentum of the decay, `|p| = (M/2) √(1 - x)`, and `2|p|² + m² = M²/2 - m²`. -/
private theorem decay_momentum {m M : ℝ} (hm : 0 < m) (hM : 2 * m < M) :
    √(M ^ 2 / 4 - m ^ 2) = M / 2 * √(1 - 4 * m ^ 2 / M ^ 2)
      ∧ 2 * √(M ^ 2 / 4 - m ^ 2) ^ 2 + m ^ 2 = M ^ 2 / 2 - m ^ 2 := by
  have hM0 : 0 < M := (mul_pos two_pos hm).trans hM
  have h0 : 0 ≤ M ^ 2 / 4 - m ^ 2 := by
    have := pow_le_pow_left₀ (mul_nonneg zero_le_two hm.le) hM.le 2
    rw [mul_pow] at this
    linarith
  constructor
  · rw [show M ^ 2 / 4 - m ^ 2 = (M / 2) ^ 2 * (1 - 4 * m ^ 2 / M ^ 2) by
        field_simp
        ring,
      sqrt_mul (sq_nonneg _), sqrt_sq (half_pos hM0).le]
  · rw [sq_sqrt h0]
    ring

/-- **The rate of `H → W⁺W⁻`** for `0 < 2m < M`, multiplied by `K`:
`Γ = K (M³/(16π v²)) √(1 - x) (1 - x + ¾x²)` with `x = 4m²/M²`. -/
theorem isDecayRate_higgsVector_iff {m M v Γ : ℝ} (hm : 0 < m) (hM : 2 * m < M) (hv : v ≠ 0)
    (K : ℝ) {ε : Momentum → Fin 3 → FourVector}
    (hε : ∀ p, IsPolarizationTriple (fourMomentum m p) m (ε p)) :
    IsDecayRate₂ M m m (fun p q => K * higgsVectorSquare m v ε p q) Γ
      ↔ Γ = K * (M ^ 3 / (16 * π * v ^ 2) * √(1 - 4 * m ^ 2 / M ^ 2)
          * (1 - 4 * m ^ 2 / M ^ 2 + 3 / 4 * (4 * m ^ 2 / M ^ 2) ^ 2)) := by
  have hM0 : 0 < M := (mul_pos two_pos hm).trans hM
  rw [isDecayRate₂_equal_iff
    (g := fun r => K * ((2 * m ^ 2 / v) ^ 2 * (2 + (2 * r ^ 2 + m ^ 2) ^ 2 / m ^ 4)))
    hm hM (by fun_prop) (fun p _ => by
      rw [higgsVectorSquare_eq hm.ne' v hε, minkowski_back_to_back])]
  obtain ⟨hR, hPQ⟩ := decay_momentum hm hM
  have key : ∀ b : ℝ, M / 2 * b
        * (K * ((2 * m ^ 2 / v) ^ 2 * (2 + (M ^ 2 / 2 - m ^ 2) ^ 2 / m ^ 4))) / (8 * π * M ^ 2)
      = K * (M ^ 3 / (16 * π * v ^ 2) * b
          * (1 - 4 * m ^ 2 / M ^ 2 + 3 / 4 * (4 * m ^ 2 / M ^ 2) ^ 2)) := fun b => by
    have := pi_ne_zero
    have := hM0.ne'
    have := hm.ne'
    field_simp
    ring
  simp only [hPQ]
  rw [hR, key]

/-- **`H → ZZ`** is half of the formula for distinct bosons: the factor `½` for two equal
particles, whose states with the momenta `p`, `-p` and `-p`, `p` are the same, is an input of the
golden rule. -/
theorem isDecayRate_higgsZZ_iff {m M v Γ : ℝ} (hm : 0 < m) (hM : 2 * m < M) (hv : v ≠ 0)
    {ε : Momentum → Fin 3 → FourVector}
    (hε : ∀ p, IsPolarizationTriple (fourMomentum m p) m (ε p)) :
    IsDecayRate₂ M m m (fun p q => 2⁻¹ * higgsVectorSquare m v ε p q) Γ
      ↔ Γ = M ^ 3 / (32 * π * v ^ 2) * √(1 - 4 * m ^ 2 / M ^ 2)
          * (1 - 4 * m ^ 2 / M ^ 2 + 3 / 4 * (4 * m ^ 2 / M ^ 2) ^ 2) := by
  rw [isDecayRate_higgsVector_iff hm hM hv _ hε]
  refine Eq.congr_right ?_
  ring

/-- **Two longitudinal bosons**: `Γ_L = (M³/(16π v²)) √(1 - x) (1 - x/2)²`. -/
theorem isDecayRate_higgsLongitudinal_iff {m M v Γ : ℝ} (hm : 0 < m) (hM : 2 * m < M)
    (hv : v ≠ 0) :
    IsDecayRate₂ M m m (higgsLongitudinalSquare m v) Γ
      ↔ Γ = M ^ 3 / (16 * π * v ^ 2) * √(1 - 4 * m ^ 2 / M ^ 2)
          * (1 - 4 * m ^ 2 / M ^ 2 / 2) ^ 2 := by
  have hM0 : 0 < M := (mul_pos two_pos hm).trans hM
  rw [isDecayRate₂_equal_iff
    (g := fun r => (2 * m ^ 2 / v) ^ 2 * ((2 * r ^ 2 + m ^ 2) / m ^ 2) ^ 2)
    hm hM (by fun_prop) (fun p hp => by
      rw [higgsLongitudinalSquare, minkowski_longitudinal_neg hm.ne' hp, minkowski_back_to_back,
        mul_pow])]
  obtain ⟨hR, hPQ⟩ := decay_momentum hm hM
  have key : ∀ b : ℝ, M / 2 * b * ((2 * m ^ 2 / v) ^ 2 * ((M ^ 2 / 2 - m ^ 2) / m ^ 2) ^ 2)
        / (8 * π * M ^ 2)
      = M ^ 3 / (16 * π * v ^ 2) * b * (1 - 4 * m ^ 2 / M ^ 2 / 2) ^ 2 := fun b => by
    have := pi_ne_zero
    have := hM0.ne'
    have := hm.ne'
    field_simp
    ring
  simp only [hPQ]
  rw [hR, key]

private theorem tendsto_massRatio (m : ℝ) :
    Tendsto (fun M : ℝ => 4 * m ^ 2 / M ^ 2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)

/-- **For a heavy Higgs boson** the rate into vector bosons grows as `M³`:
`Γ/M³ → 1/(16π v²)`. -/
theorem tendsto_higgsVectorRate_div_cube (m v : ℝ) :
    Tendsto (fun M : ℝ => M ^ 3 / (16 * π * v ^ 2) * √(1 - 4 * m ^ 2 / M ^ 2)
      * (1 - 4 * m ^ 2 / M ^ 2 + 3 / 4 * (4 * m ^ 2 / M ^ 2) ^ 2) / M ^ 3) atTop
      (𝓝 (1 / (16 * π * v ^ 2))) := by
  have h := tendsto_massRatio m
  have h1 : Tendsto (fun M : ℝ => 1 / (16 * π * v ^ 2) * √(1 - 4 * m ^ 2 / M ^ 2)
      * (1 - 4 * m ^ 2 / M ^ 2 + 3 / 4 * (4 * m ^ 2 / M ^ 2) ^ 2)) atTop
      (𝓝 (1 / (16 * π * v ^ 2) * √(1 - 0) * (1 - 0 + 3 / 4 * 0 ^ 2))) :=
    (((h.const_sub 1).sqrt).const_mul _).mul ((h.const_sub 1).add ((h.pow 2).const_mul _))
  rw [show 1 / (16 * π * v ^ 2) * √(1 - 0) * (1 - 0 + 3 / 4 * (0 : ℝ) ^ 2)
    = 1 / (16 * π * v ^ 2) by rw [sub_zero, sqrt_one]; ring] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  have := hM.ne'
  field_simp

/-- **The longitudinal polarizations dominate**: the fraction `Γ_L/Γ` tends to one. -/
theorem tendsto_higgsLongitudinal_fraction (m : ℝ) :
    Tendsto (fun M : ℝ => (1 - 4 * m ^ 2 / M ^ 2 / 2) ^ 2
      / (1 - 4 * m ^ 2 / M ^ 2 + 3 / 4 * (4 * m ^ 2 / M ^ 2) ^ 2)) atTop (𝓝 1) := by
  have h := tendsto_massRatio m
  have h1 := (((h.div_const 2).const_sub 1).pow 2).div
    ((h.const_sub 1).add ((h.pow 2).const_mul (3 / 4))) (by norm_num)
  rwa [show ((1 : ℝ) - 0 / 2) ^ 2 / (1 - 0 + 3 / 4 * 0 ^ 2) = 1 by norm_num] at h1

end PhysicsMath.ParticlePhysics.WeakBosons
