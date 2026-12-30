module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.NeutralCurrent
public import PhysicsMath.ParticlePhysics.WeakBosons.Chirality
public import PhysicsMath.ParticlePhysics.WeakBosons.Polarizations
public import PhysicsMath.ParticlePhysics.WeakBosons.TwoBodyRates

/-!
# The decays of the W and Z bosons into two fermions

A vector particle of mass `M` at rest decays into two fermions without mass with the amplitude
`ε_μ ū(p) γ^μ (c_L P_L + c_R P_R) v(k)`. The average of its square over the three polarizations is
`(2/3)(c_L² + c_R²) M²` on the energy shell, and the rate is `Γ = M (c_L² + c_R²)/(24π)`. For the
W boson `c_L = g/√2`, `c_R = 0`; for the Z boson the couplings are those of `Electroweak/`,
`(g/cos θ_W)(T₃ - Q sin²θ_W)` for the two chiralities.

## Physical assumptions
The golden rule; the free Dirac equation for the two fermions, which have no mass. The amplitude
`vertexAmplitude` with its couplings is an input. The vacuum value `v` and the couplings `g`, `g'`
are those of `Electroweak/`, and `G = 1/(√2 v²)` is `fermiCouplingOfW`.

## Main definitions
- `vertexAmplitude`, `vectorFermionSquare`

## Main results
- `vectorFermionSquare_eq`, `vectorFermionSquare_on_shell`: **`(2/3)(c_L² + c_R²) M²`**
- `isDecayRate_vectorFermion_iff`: **`Γ = M (c_L² + c_R²)/(24π)`**
- `isDecayRate_wLepton_iff`: **`Γ(W → ℓν) = G m_W³/(6√2 π)`**
- `isDecayRate_zFermion_iff`: **`Γ(Z → f f̄) = G m_Z³ (g_L² + g_R²)/(3√2 π)`**
- `sum_vectorFermionSquare_colour`: `N` colours multiply the square by `N`

## Not covered
The masses of the fermions and the radiative corrections.

## References
- S. Weinberg, *A Model of Leptons*, Phys. Rev. Lett. **19**, 1264 (1967)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §20.2
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.WeakBosons

open Matrix Complex Real PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.Electroweak

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The amplitude `ε_μ ū γ^μ (c_L P_L + c_R P_R) v`. -/
noncomputable def vertexAmplitude (γ : Fin 4 → Matrix n n ℂ) (cL cR : ℝ) (ε : FourVector)
    (u v : n → ℂ) : ℂ :=
  diracBar γ u (slash γ ε * chiralVertex γ cL cR) v

/-- The square of the amplitude, averaged over the three polarizations `ε` of the boson and summed
over the spins of the fermion (momentum `p`) and of the antifermion (momentum `q`). -/
noncomputable def vectorFermionSquare (γ : Fin 4 → Matrix n n ℂ) (cL cR : ℝ)
    (ε : Fin 3 → FourVector) (u v : Momentum → Fin 2 → n → ℂ) (p q : Momentum) : ℝ :=
  3⁻¹ * ∑ i, ∑ s, ∑ t, normSq (vertexAmplitude γ cL cR (ε i) (u p s) (v q t))

/-- **The average over the polarizations**, for any momenta of the fermions and the momentum `P`
of the boson: `(2/3)(c_L² + c_R²)(a·b + 2 (a·P)(b·P)/M²)`. -/
theorem vectorFermionSquare_eq (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (cL cR : ℝ)
    {P : FourVector} {M : ℝ} (hM : M ≠ 0) (hP : minkowski P P = M ^ 2)
    {ε : Fin 3 → FourVector} (hε : IsPolarizationTriple P M ε)
    {u v : Momentum → Fin 2 → n → ℂ} (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) (p q : Momentum) :
    vectorFermionSquare γ cL cR ε u v p q
      = 2 / 3 * (cL ^ 2 + cR ^ 2)
        * (minkowski (fourMomentum 0 p) (fourMomentum 0 q)
          + 2 * (minkowski (fourMomentum 0 p) P * minkowski (fourMomentum 0 q) P) / M ^ 2) := by
  set a := fourMomentum 0 p with ha
  set b := fourMomentum 0 q with hb
  have h1 : ∀ i, ∑ s, ∑ t, normSq (vertexAmplitude γ cL cR (ε i) (u p s) (v q t))
      = 2 * (cL ^ 2 + cR ^ 2)
        * (2 * (minkowski a (ε i) * minkowski b (ε i)) - minkowski (ε i) (ε i) * minkowski a b) := by
    intro i
    simp only [vertexAmplitude]
    rw [sum_normSq_chiralVertex h hcard cL cR (ε i) a b (spinSum_massless h hcard (hu p))
      (spinSum_massless h hcard (hv q)), minkowski_comm a (ε i), minkowski_comm b (ε i)]
  have h2 : ∑ i, (2 * (minkowski a (ε i) * minkowski b (ε i))
        - minkowski (ε i) (ε i) * minkowski a b)
      = minkowski a b + 2 * (minkowski a P * minkowski b P) / M ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hε.sum_minkowski_mul hM hP,
      hε.sum_minkowski_self]
    ring
  rw [vectorFermionSquare, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, h2]
  ring

/-- The boson at rest, on all momenta `p`, `-p` of the fermions: `(8/3)(c_L² + c_R²)|p|²`. -/
theorem vectorFermionSquare_rest (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (cL cR : ℝ)
    {M : ℝ} (hM : 0 < M) {ε : Fin 3 → FourVector}
    (hε : IsPolarizationTriple (fourMomentum M 0) M ε)
    {u v : Momentum → Fin 2 → n → ℂ} (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) (p : Momentum) :
    vectorFermionSquare γ cL cR ε u v p (-p) = 8 / 3 * (cL ^ 2 + cR ^ 2) * ‖p‖ ^ 2 := by
  have hP : ∀ q : Momentum, minkowski (fourMomentum 0 q) (fourMomentum M 0) = ‖q‖ * M := by
    intro q
    rw [minkowski_fourMomentum, particleEnergy_massless, particleEnergy_at_rest hM.le,
      inner_zero_right, sub_zero]
  rw [vectorFermionSquare_eq h hcard cL cR hM.ne' (minkowski_fourMomentum_self M 0) hε hu hv,
    hP, hP, norm_neg, minkowski_massless, norm_neg, inner_neg_right, real_inner_self_eq_norm_sq]
  have := hM.ne'
  field_simp
  ring

/-- **On the energy shell** `|p| = M/2` the average of the square is `(2/3)(c_L² + c_R²) M²`. -/
theorem vectorFermionSquare_on_shell (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (cL cR : ℝ) {M : ℝ} (hM : 0 < M) {ε : Fin 3 → FourVector}
    (hε : IsPolarizationTriple (fourMomentum M 0) M ε)
    {u v : Momentum → Fin 2 → n → ℂ} (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) {p : Momentum} (hp : ‖p‖ = M / 2) :
    vectorFermionSquare γ cL cR ε u v p (-p) = 2 / 3 * (cL ^ 2 + cR ^ 2) * M ^ 2 := by
  rw [vectorFermionSquare_rest h hcard cL cR hM hε hu hv, hp]
  ring

/-- **The rate of the decay into two fermions**, for a multiple `K` of the square (a number of
colours, a mixing element): `Γ = K M (c_L² + c_R²)/(24π)`. -/
theorem isDecayRate_vectorFermion_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (cL cR K : ℝ) {M Γ : ℝ} (hM : 0 < M) {ε : Fin 3 → FourVector}
    (hε : IsPolarizationTriple (fourMomentum M 0) M ε)
    {u v : Momentum → Fin 2 → n → ℂ} (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hv : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (v k)) :
    IsDecayRate₂ M 0 0 (fun p q => K * vectorFermionSquare γ cL cR ε u v p q) Γ
      ↔ Γ = K * (M * (cL ^ 2 + cR ^ 2) / (24 * π)) := by
  rw [isDecayRate₂_massless_iff (h := fun _ => K * (2 / 3 * (cL ^ 2 + cR ^ 2))) hM
    continuous_const (fun p _ => by rw [vectorFermionSquare_rest h hcard cL cR hM hε hu hv]; ring)]
  rw [show M * (K * (2 / 3 * (cL ^ 2 + cR ^ 2))) / (16 * π)
    = K * (M * (cL ^ 2 + cR ^ 2) / (24 * π)) by ring]

omit [DecidableEq n] in
/-- The vertex does not change the colour: the sum over the `N` colours of the fermion and of the
antifermion multiplies the square by `N`. -/
theorem sum_vectorFermionSquare_colour [DecidableEq n] (cL cR : ℝ) (N : ℕ)
    (ε : Fin 3 → FourVector) (u v : Momentum → Fin 2 → n → ℂ) (p q : Momentum) :
    ∑ i : Fin N, ∑ j : Fin N, vectorFermionSquare γ (if i = j then cL else 0)
        (if i = j then cR else 0) ε u v p q
      = N * vectorFermionSquare γ cL cR ε u v p q := by
  have h0 : vectorFermionSquare γ 0 0 ε u v p q = 0 := by
    have : chiralVertex γ 0 0 = 0 := by
      simp [chiralVertex]
    simp [vectorFermionSquare, vertexAmplitude, this, diracBar]
  have h : ∀ i j : Fin N, vectorFermionSquare γ (if i = j then cL else 0)
        (if i = j then cR else 0) ε u v p q
      = if i = j then vectorFermionSquare γ cL cR ε u v p q else 0 := by
    intro i j
    split_ifs
    · rfl
    · exact h0
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-! ### The W and the Z boson -/

/-- `g² = 4√2 G m_W²`. -/
theorem sq_coupling_eq_fermi {g v : ℝ} (hg : g ≠ 0) (hv : v ≠ 0) :
    g ^ 2 = 4 * √2 * fermiCouplingOfW g v * wMass g v ^ 2 := by
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
  have hm : wMass g v ≠ 0 := div_ne_zero (mul_ne_zero hg hv) two_ne_zero
  rw [fermiCouplingOfW]
  field_simp
  rw [h2]
  ring

/-- **`Γ(W → ℓν) = G m_W³/(6√2 π)`**, with `c_L = g/√2`; multiplied by `K`. -/
theorem isDecayRate_wLepton_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) {g v : ℝ}
    (hg : 0 < g) (hv : 0 < v) (K : ℝ) {Γ : ℝ} {ε : Fin 3 → FourVector}
    (hε : IsPolarizationTriple (fourMomentum (wMass g v) 0) (wMass g v) ε)
    {u w : Momentum → Fin 2 → n → ℂ} (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hw : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (w k)) :
    IsDecayRate₂ (wMass g v) 0 0 (fun p q => K * vectorFermionSquare γ (g / √2) 0 ε u w p q) Γ
      ↔ Γ = K * (fermiCouplingOfW g v * wMass g v ^ 3 / (6 * √2 * π)) := by
  have hm : 0 < wMass g v := div_pos (mul_pos hg hv) two_pos
  rw [isDecayRate_vectorFermion_iff h hcard _ _ K hm hε hu hw]
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
  have h0 : (√2 : ℝ) ≠ 0 := (sqrt_pos.2 two_pos).ne'
  have key : wMass g v * ((g / √2) ^ 2 + 0 ^ 2) / (24 * π)
      = fermiCouplingOfW g v * wMass g v ^ 3 / (6 * √2 * π) := by
    have hg2 := sq_coupling_eq_fermi hg.ne' hv.ne'
    have := pi_ne_zero
    rw [div_pow, h2, zero_pow two_ne_zero, add_zero, hg2]
    field_simp
    rw [h2]
    ring
  rw [key]

/-- The coupling of the Z boson to a fermion, squared:
`(g/cos θ_W)² = 4√2 G m_Z²`. -/
theorem sq_neutralCharge_eq_fermi {g v : ℝ} (hg : g ≠ 0) (hv : v ≠ 0) (g' : ℝ) :
    (g / cosWeinberg g g') ^ 2 = 4 * √2 * fermiCouplingOfW g v * zMass g g' v ^ 2 := by
  have h0 : 0 < g ^ 2 + g' ^ 2 := add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
  have h1 : √(g ^ 2 + g' ^ 2) ≠ 0 := (sqrt_pos.2 h0).ne'
  have hc : cosWeinberg g g' ≠ 0 := div_ne_zero hg h1
  rw [div_pow, sq_coupling_eq_fermi hg hv, wMass_eq_zMass_mul_cos g g' v]
  field_simp

/-- **`Γ(Z → f f̄) = (G m_Z³/(3√2 π)) (g_L² + g_R²)`** for a fermion of weak isospin `T₃` and
charge `Q`, with `g_L = T₃ - Q sin²θ_W` and `g_R = -Q sin²θ_W`; multiplied by `K`. The couplings
are those of the left handed fermion (`Y = Q - T₃`) and of the right handed one (`T₃ = 0`,
`Y = Q`) to the Z boson. -/
theorem isDecayRate_zFermion_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    {g g' v : ℝ} (hg : g ≠ 0) (hv : 0 < v) (T₃ Q K : ℝ) {Γ : ℝ} {ε : Fin 3 → FourVector}
    (hε : IsPolarizationTriple (fourMomentum (zMass g g' v) 0) (zMass g g' v) ε)
    {u w : Momentum → Fin 2 → n → ℂ} (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hw : ∀ k, IsSpinorPair γ 0 (fourMomentum 0 k) (w k)) :
    IsDecayRate₂ (zMass g g' v) 0 0 (fun p q => K * vectorFermionSquare γ
        (neutralCoupling g g' T₃ (Q - T₃)) (neutralCoupling g g' 0 Q) ε u w p q) Γ
      ↔ Γ = K * (fermiCouplingOfW g v * zMass g g' v ^ 3 / (3 * √2 * π)
        * ((T₃ - Q * sinWeinberg g g' ^ 2) ^ 2 + (Q * sinWeinberg g g' ^ 2) ^ 2)) := by
  have h0 : 0 < g ^ 2 + g' ^ 2 := add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
  have hm : 0 < zMass g g' v := div_pos (mul_pos hv (sqrt_pos.2 h0)) two_pos
  rw [isDecayRate_vectorFermion_iff h hcard _ _ K hm hε hu hw]
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
  have h3 : (√2 : ℝ) ≠ 0 := (sqrt_pos.2 two_pos).ne'
  have key : zMass g g' v * (neutralCoupling g g' T₃ (Q - T₃) ^ 2
        + neutralCoupling g g' 0 Q ^ 2) / (24 * π)
      = fermiCouplingOfW g v * zMass g g' v ^ 3 / (3 * √2 * π)
        * ((T₃ - Q * sinWeinberg g g' ^ 2) ^ 2 + (Q * sinWeinberg g g' ^ 2) ^ 2) := by
    have e1 : neutralCoupling g g' T₃ (Q - T₃)
        = g / cosWeinberg g g' * (T₃ - Q * sinWeinberg g g' ^ 2) := by
      rw [neutralCoupling_eq hg]
      ring
    have e2 : neutralCoupling g g' 0 Q
        = g / cosWeinberg g g' * -(Q * sinWeinberg g g' ^ 2) := by
      rw [neutralCoupling_eq hg]
      ring
    have := pi_ne_zero
    rw [e1, e2, mul_pow, mul_pow, sq_neutralCharge_eq_fermi hg hv.ne']
    field_simp
    rw [h2]
    ring
  rw [key]

end PhysicsMath.ParticlePhysics.WeakBosons
