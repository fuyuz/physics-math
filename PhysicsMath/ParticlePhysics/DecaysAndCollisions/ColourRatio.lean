module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.MuonPairs
public import PhysicsMath.ParticlePhysics.QuarkModel.Quarks

/-!
# The number of colours, `R = σ(e⁺e⁻ → hadrons)/σ(e⁺e⁻ → μ⁺μ⁻)`

A quark of charge `Q` couples to the photon with `Q` times the charge of the muon, and the vertex
does not change its colour. The pairs `q q̄` of all flavours and of `N` colours are produced with
the cross section `N ∑ Q²` times that of muon pairs, if the masses can be neglected. For the
quarks `u, d, s` with three colours `R = 2`, with `c` it is `10/3`, with `b` it is `11/3`; without
colour it would be a third of that.

## Physical assumptions
The golden rule (`Postulates.lean`); the free Dirac equation; the exchange of one photon. Inputs:
the charges of the quarks, the `N` colours, and that **a pair of quarks turns into hadrons with
probability one**, so that the cross section of hadrons is that of the quark pairs.

## Main definitions
- `hadronSquare`: the squared amplitude summed over flavours and colours

## Main results
- `isCrossSection_hadrons_iff`: `σ(hadrons) = N ∑ Q² · 4πα²/(3s)`
- `colour_ratio`: **`R = N ∑ Q²`**
- `ratio_uds`, `ratio_udsc`, `ratio_udscb`

## Not covered
The masses of the quarks, the formation of hadrons, the corrections of the strong interaction
(a factor `1 + α_s/π`) and resonances. For the Z boson see `WeakBosons/ZResonance.lean`.

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §5.1
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex Real PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.ParticlePhysics.QuarkModel

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ} {ι : Type*}
  [Fintype ι]

/-- The squared amplitude for the production of quark pairs, summed over the flavours `f` of
charge `Q f` and over the `N` colours of the quark and of the antiquark; the vertex contains
`Q f · e²/s` and the unit matrix in colour. -/
noncomputable def hadronSquare (γ : Fin 4 → Matrix n n ℂ) (e s : ℝ) (Q : ι → ℝ) (N : ℕ)
    (vb ua : Fin 2 → n → ℂ) (uc vd : Momentum → Fin 2 → n → ℂ) (p q : Momentum) : ℝ :=
  ∑ f, ∑ i : Fin N, ∑ j : Fin N,
    photonSquare γ (if i = j then Q f * (e ^ 2 / s) else 0) vb ua uc vd p q

omit [DecidableEq n] in
/-- The square of the amplitude of one photon is quadratic in the coupling. -/
theorem photonSquare_mul (c g : ℝ) (vb ua : Fin 2 → n → ℂ) (uc vd : Momentum → Fin 2 → n → ℂ)
    (p q : Momentum) :
    photonSquare γ (c * g) vb ua uc vd p q = c ^ 2 * photonSquare γ g vb ua uc vd p q := by
  have h : ∀ a b c' d, photonAmplitude γ (c * g) (vb a) (ua b) (uc p c') (vd q d)
      = (c : ℂ) * photonAmplitude γ g (vb a) (ua b) (uc p c') (vd q d) := by
    intro a b c' d
    rw [photonAmplitude, photonAmplitude, ofReal_mul, mul_assoc]
  simp only [photonSquare, h, normSq_mul, normSq_ofReal, ← sq, ← Finset.mul_sum]
  ring

omit [DecidableEq n] in
/-- The sum over the colours gives the factor `N`. -/
theorem hadronSquare_eq (e s : ℝ) (Q : ι → ℝ) (N : ℕ) (vb ua : Fin 2 → n → ℂ)
    (uc vd : Momentum → Fin 2 → n → ℂ) (p q : Momentum) :
    hadronSquare γ e s Q N vb ua uc vd p q
      = (N * ∑ f, Q f ^ 2) * photonSquare γ (e ^ 2 / s) vb ua uc vd p q := by
  have h : ∀ (f : ι) (i j : Fin N),
      photonSquare γ (if i = j then Q f * (e ^ 2 / s) else 0) vb ua uc vd p q
        = if i = j then Q f ^ 2 * photonSquare γ (e ^ 2 / s) vb ua uc vd p q else 0 := by
    intro f i j
    split_ifs
    · rw [photonSquare_mul]
    · have h0 := photonSquare_mul (γ := γ) 0 (e ^ 2 / s) vb ua uc vd p q
      rwa [zero_mul, zero_pow two_ne_zero, zero_mul] at h0
  simp only [hadronSquare, h, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun f _ => by ring

/-- **The cross section of the production of hadrons** by one photon, for massless quarks. -/
theorem isCrossSection_hadrons_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (e : ℝ)
    (Q : ι → ℝ) (N : ℕ) {s σ : ℝ} (hs : 0 < s) {k : Momentum} (hk : ‖k‖ = √s / 2)
    {ua vb : Fin 2 → n → ℂ} (hua : IsSpinorPair γ 0 (fourMomentum 0 k) ua)
    (hvb : IsSpinorPair γ 0 (fourMomentum 0 (-k)) vb) {uc vd : Momentum → Fin 2 → n → ℂ}
    (huc : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (vd q)) :
    IsCrossSection s 0 0 (hadronSquare γ e s Q N vb ua uc vd) σ
      ↔ σ = (N * ∑ f, Q f ^ 2) * (4 * π * (e ^ 2 / (4 * π)) ^ 2 / (3 * s)) := by
  have h1 := isCrossSection_photon_iff (σ := σ) (μ := 0) h hcard e (N * ∑ f, Q f ^ 2) le_rfl
    (by simpa using hs) hk hua hvb huc (by simpa only [neg_zero] using hvd)
  have h2 : (fun p q => (N * ∑ f, Q f ^ 2) * photonSquare γ (e ^ 2 / s) vb ua uc vd p q)
      = hadronSquare γ e s Q N vb ua uc vd := by
    funext p q
    rw [hadronSquare_eq]
  rw [h2, zero_pow two_ne_zero, mul_zero, zero_div, sub_zero, sqrt_one, mul_one, mul_zero,
    zero_div, add_zero, mul_one] at h1
  exact h1

/-- **`R = N ∑ Q²`**: the ratio of the cross sections of hadrons and of muon pairs counts the
colours. -/
theorem colour_ratio (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) {e : ℝ} (he : e ≠ 0)
    (Q : ι → ℝ) (N : ℕ) {s σh σμ : ℝ} (hs : 0 < s) {k : Momentum} (hk : ‖k‖ = √s / 2)
    {ua vb : Fin 2 → n → ℂ} (hua : IsSpinorPair γ 0 (fourMomentum 0 k) ua)
    (hvb : IsSpinorPair γ 0 (fourMomentum 0 (-k)) vb) {uc vd : Momentum → Fin 2 → n → ℂ}
    (huc : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (uc p))
    (hvd : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (vd q))
    (hh : IsCrossSection s 0 0 (hadronSquare γ e s Q N vb ua uc vd) σh)
    (hμ : IsCrossSection s 0 0 (photonSquare γ (e ^ 2 / s) vb ua uc vd) σμ) :
    σh / σμ = N * ∑ f, Q f ^ 2 := by
  rw [isCrossSection_hadrons_iff h hcard e Q N hs hk hua hvb huc hvd] at hh
  rw [isCrossSection_muonPair_iff (μ := 0) h hcard e le_rfl (by simpa using hs) hk hua hvb huc
    (by simpa only [neg_zero] using hvd), zero_pow two_ne_zero, mul_zero, zero_div, sub_zero,
    sqrt_one, mul_one, mul_zero, zero_div, add_zero, mul_one] at hμ
  have h0 : 4 * π * (e ^ 2 / (4 * π)) ^ 2 / (3 * s) ≠ 0 := by
    have := pi_ne_zero
    have := hs.ne'
    positivity
  rw [hh, hμ, mul_div_cancel_right₀ _ h0]

/-- With the quarks `u, d, s` and three colours `R = 2`. -/
theorem ratio_uds : ((3 : ℕ) : ℝ) * ∑ f, quarkCharge f ^ 2 = 2 := by
  norm_num [Fin.sum_univ_three, quarkCharge]

/-- With the charm quark, of charge `2/3`, `R = 10/3`. -/
theorem ratio_udsc :
    ((3 : ℕ) : ℝ) * ∑ f, (![2 / 3, -(1 / 3), -(1 / 3), 2 / 3] : Fin 4 → ℝ) f ^ 2 = 10 / 3 := by
  norm_num [Fin.sum_univ_four]

/-- With the bottom quark, of charge `-1/3`, `R = 11/3`; without colour it would be `11/9`. -/
theorem ratio_udscb :
    ((3 : ℕ) : ℝ) * ∑ f, (![2 / 3, -(1 / 3), -(1 / 3), 2 / 3, -(1 / 3)] : Fin 5 → ℝ) f ^ 2
      = 11 / 3 := by
  norm_num [Fin.sum_univ_five]

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
