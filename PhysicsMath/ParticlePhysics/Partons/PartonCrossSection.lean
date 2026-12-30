module

public import PhysicsMath.ParticlePhysics.Partons.PartonScattering
public import PhysicsMath.ParticlePhysics.Partons.TransferWindow

/-!
# The cross section of an electron on a parton

With `Q²` the negative square of the momentum transferred, the cross section of an electron on a
parton without mass into `Q² ∈ [a, b] ⊂ (0, s]` is `∫_a^b dσ/dQ²` with the rates of
`PartonScattering.lean`.

## Physical assumptions
The golden rule `IsCrossSection`; the free Dirac equation; the amplitudes of the exchange of one
photon of `PartonScattering.lean`. The mass of the electron is neglected.

The golden rule needs the amplitude also away from the conservation of the energy. There the spin 0
amplitude, as written, grows at small momenta of the final electron; the restriction to
`Q² ≥ a > 0` excludes them.

## Main definitions
- `diracPartonSquare`, `scalarPartonSquare`: the squared amplitudes restricted to `Q² ∈ [a, b]`

## Main results
- `isCrossSection_diracParton_iff`, `isCrossSection_scalarParton_iff`: **the cross sections**

## Not covered
Partons with mass or with a transverse momentum, the exchange of a `Z` boson.

## References
- J. D. Bjorken, E. A. Paschos, *Inelastic Electron-Proton and γ-Proton Scattering and the
  Structure of the Nucleon*, Phys. Rev. 185, 1975 (1969)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Partons

open Matrix Complex MeasureTheory Set Filter Real PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped Topology RealInnerProductSpace ComplexConjugate

variable {m : Type*} [Fintype m] [DecidableEq m] {γ : Fin 4 → Matrix m m ℂ}

/-! ### The cross sections -/

/-- The squared amplitude for spin ½ in the centre of momentum frame, restricted to
`Q² = -(k - p)² ∈ [a, b]`: the electron comes in with `k` and leaves with `p`, the parton comes in
with `-k` and leaves with `q`. -/
noncomputable def diracPartonSquare (a b : ℝ) (γ : Fin 4 → Matrix m m ℂ) (e eq : ℝ)
    (k : Momentum) (u U : Fin 2 → m → ℂ) (u' U' : Momentum → Fin 2 → m → ℂ)
    (p q : Momentum) : ℝ :=
  (Icc a b).indicator (fun _ => 4⁻¹ * ∑ i, ∑ j, ∑ c, ∑ d,
    normSq (photonAmplitude γ (e ^ 2 * eq / transfer k p) (u' p c) (u i) (U' q d) (U j)))
    (-transfer k p)

/-- The squared amplitude for spin 0, restricted to `Q² ∈ [a, b]`. -/
noncomputable def scalarPartonSquare (a b : ℝ) (γ : Fin 4 → Matrix m m ℂ) (e eq : ℝ)
    (k : Momentum) (u : Fin 2 → m → ℂ) (u' : Momentum → Fin 2 → m → ℂ) (p q : Momentum) : ℝ :=
  (Icc a b).indicator (fun _ => 2⁻¹ * ∑ i, ∑ c,
    normSq ((e ^ 2 * eq / transfer k p : ℝ) * diracBar γ (u' p c)
      (slash γ (fourMomentum 0 (-k) + fourMomentum 0 q)) (u i))) (-transfer k p)

/-- `(k - p)² = -2 |k| |p| (1 - cos θ)`. -/
private theorem transfer_eq {k p : Momentum} (hk : k ≠ 0) (hp : p ≠ 0) :
    transfer k p = -(2 * ‖k‖ * ‖p‖ * (1 - ⟪k, p⟫ / (‖k‖ * ‖p‖))) := by
  have h1 := norm_ne_zero_iff.2 hk
  have h2 := norm_ne_zero_iff.2 hp
  rw [transfer, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
    minkowski_fourMomentum_self, minkowski_fourMomentum_self,
    minkowski_comm (fourMomentum 0 p), minkowski_massless]
  field_simp
  ring

/-- **The cross section of an electron on a parton of spin ½** into `Q² ∈ [a, b] ⊂ (0, s]`. -/
theorem isCrossSection_diracParton_iff (h : IsGammaFamily γ) (hcard : Fintype.card m = 4)
    (e eq : ℝ) {s σ a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a < b) (hb : b ≤ s)
    {k : Momentum} (hk : ‖k‖ = √s / 2) {u U : Fin 2 → m → ℂ}
    {u' U' : Momentum → Fin 2 → m → ℂ} (hu : IsSpinorPair γ 0 (fourMomentum 0 k) u)
    (hU : IsSpinorPair γ 0 (fourMomentum 0 (-k)) U)
    (hu' : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u' p))
    (hU' : ∀ q, IsSpinorPair γ 0 (fourMomentum 0 q) (U' q)) :
    IsCrossSection s 0 0 (diracPartonSquare a b γ e eq k u U u' U') σ
      ↔ σ = ∫ Q2 in a..b, diracPartonRate (e ^ 2 / (4 * π)) eq s Q2 := by
  have hk0 : k ≠ 0 := norm_pos_iff.1 (hk ▸ div_pos (sqrt_pos.2 hs) two_pos)
  set F : ℝ → ℝ → ℝ := fun _ z => 2 * e ^ 4 * eq ^ 2 * (4 + (1 + z) ^ 2) / (1 - z) ^ 2 with hF
  have hFm : Measurable (Function.uncurry F) := by
    simp only [hF, Function.uncurry_def]
    fun_prop
  have hFc : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ Iio 1) := by
    simp only [hF, Function.uncurry_def]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    exact pow_ne_zero _ (sub_ne_zero.2 (ne_of_gt hx.2))
  have hW : ∀ p : Momentum, p ≠ 0 → diracPartonSquare a b γ e eq k u U u' U' p (-p)
      = (Icc a b).indicator (fun _ => F ‖p‖ (⟪k, p⟫ / (‖k‖ * ‖p‖)))
        (2 * ‖k‖ * ‖p‖ * (1 - ⟪k, p⟫ / (‖k‖ * ‖p‖))) := by
    intro p hp
    have ht := transfer_eq hk0 hp
    rw [diracPartonSquare, ht, neg_neg]
    simp only [indicator_apply]
    split_ifs with hw
    swap
    · rfl
    have hz : 1 - ⟪k, p⟫ / (‖k‖ * ‖p‖) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hw
      exact ha.not_ge hw.1
    have hk' := norm_ne_zero_iff.2 hk0
    have hp' := norm_ne_zero_iff.2 hp
    have hin : ⟪k, p⟫ = ‖k‖ * ‖p‖ * (⟪k, p⟫ / (‖k‖ * ‖p‖)) := by
      field_simp
    generalize ⟪k, p⟫ / (‖k‖ * ‖p‖) = z at hz hin ⊢
    have hsum := sum_diracPartonAmplitude h hcard e eq (k₁ := k) (k₂ := -k) (k₃ := p)
      (k₄ := -p) (s := 4 * ‖k‖ * ‖p‖) (t := -(2 * ‖k‖ * ‖p‖ * (1 - z)))
      (u := -(2 * ‖k‖ * ‖p‖ * (1 + z)))
    have h12 : minkowski (fourMomentum 0 k) (fourMomentum 0 (-k)) = 2 * ‖k‖ ^ 2 := by
      rw [minkowski_massless, norm_neg, inner_neg_right, real_inner_self_eq_norm_sq]
      ring
    have h34 : minkowski (fourMomentum 0 p) (fourMomentum 0 (-p)) = 2 * ‖p‖ ^ 2 := by
      rw [minkowski_massless, norm_neg, inner_neg_right, real_inner_self_eq_norm_sq]
      ring
    have h14 : minkowski (fourMomentum 0 k) (fourMomentum 0 (-p)) = ‖k‖ * ‖p‖ * (1 + z) := by
      rw [minkowski_massless, norm_neg, inner_neg_right, hin]
      ring
    have h23 : minkowski (fourMomentum 0 p) (fourMomentum 0 (-k)) = ‖k‖ * ‖p‖ * (1 + z) := by
      rw [minkowski_massless, norm_neg, inner_neg_right, real_inner_comm, hin]
      ring
    have e0 : ∀ x y w v : m → ℂ, photonAmplitude γ
        (e ^ 2 * eq / -(2 * ‖k‖ * ‖p‖ * (1 - z))) x y w v
        = exchangeAmplitude γ (e ^ 2 * eq / -(2 * ‖k‖ * ‖p‖ * (1 - z))) 0 y v x w := by
      intro x y w v
      simp [exchangeAmplitude, photonAmplitude]
    simp only [e0]
    rw [sum_normSq_exchangeAmplitude h hcard _ _ hu hU (hu' p) (hU' (-p)), h12, h34, h14, h23]
    simp only [hF]
    field_simp
    ring
  rw [isCrossSection_transfer_window_iff hs ha hab hb hk hFm hFc hW]
  have hval : (∫ Q2 in a..b, F (√s / 2) (1 - 2 * Q2 / s)) / (16 * π * s ^ 2)
      = ∫ Q2 in a..b, diracPartonRate (e ^ 2 / (4 * π)) eq s Q2 := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun Q2 hQ => ?_
    rw [uIcc_of_le hab.le] at hQ
    have hQ0 : Q2 ≠ 0 := (ha.trans_le hQ.1).ne'
    have := hs.ne'
    have := pi_ne_zero
    simp only [hF, diracPartonRate, sub_sub_cancel]
    field_simp
    ring
  rw [hval]

/-- **The cross section of an electron on a parton of spin 0** into `Q² ∈ [a, b] ⊂ (0, s]`. -/
theorem isCrossSection_scalarParton_iff (h : IsGammaFamily γ) (hcard : Fintype.card m = 4)
    (e eq : ℝ) {s σ a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a < b) (hb : b ≤ s)
    {k : Momentum} (hk : ‖k‖ = √s / 2) {u : Fin 2 → m → ℂ}
    {u' : Momentum → Fin 2 → m → ℂ} (hu : IsSpinorPair γ 0 (fourMomentum 0 k) u)
    (hu' : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u' p)) :
    IsCrossSection s 0 0 (scalarPartonSquare a b γ e eq k u u') σ
      ↔ σ = ∫ Q2 in a..b, scalarPartonRate (e ^ 2 / (4 * π)) eq s Q2 := by
  have hk0 : k ≠ 0 := norm_pos_iff.1 (hk ▸ div_pos (sqrt_pos.2 hs) two_pos)
  set κ := √s / 2 with hκ
  have hκ0 : 0 < κ := div_pos (sqrt_pos.2 hs) two_pos
  set F : ℝ → ℝ → ℝ := fun r z =>
    2 * e ^ 4 * eq ^ 2 * (1 + z) * (κ + r) ^ 2 / (κ * r * (1 - z) ^ 2) with hF
  have hFm : Measurable (Function.uncurry F) := by
    simp only [hF, Function.uncurry_def]
    fun_prop
  have hFc : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ Iio 1) := by
    simp only [hF, Function.uncurry_def]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    exact mul_ne_zero (mul_ne_zero hκ0.ne' (ne_of_gt hx.1))
      (pow_ne_zero _ (sub_ne_zero.2 (ne_of_gt hx.2)))
  have hW : ∀ p : Momentum, p ≠ 0 → scalarPartonSquare a b γ e eq k u u' p (-p)
      = (Icc a b).indicator (fun _ => F ‖p‖ (⟪k, p⟫ / (‖k‖ * ‖p‖)))
        (2 * ‖k‖ * ‖p‖ * (1 - ⟪k, p⟫ / (‖k‖ * ‖p‖))) := by
    intro p hp
    have ht := transfer_eq hk0 hp
    rw [scalarPartonSquare, ht, neg_neg]
    simp only [indicator_apply]
    split_ifs with hw
    swap
    · rfl
    have hz : 1 - ⟪k, p⟫ / (‖k‖ * ‖p‖) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hw
      exact ha.not_ge hw.1
    have hk' := norm_ne_zero_iff.2 hk0
    have hp' := norm_ne_zero_iff.2 hp
    have hin : ⟪k, p⟫ = ‖k‖ * ‖p‖ * (⟪k, p⟫ / (‖k‖ * ‖p‖)) := by
      field_simp
    generalize ⟪k, p⟫ / (‖k‖ * ‖p‖) = z at hz hin ⊢
    simp only [normSq_mul, normSq_ofReal, ← Finset.mul_sum]
    rw [sum_normSq_slashCurrent h hcard _ hu (hu' p)]
    have self : ∀ x : Momentum, minkowski (fourMomentum 0 x) (fourMomentum 0 x) = 0 := fun x => by
      rw [minkowski_fourMomentum_self, zero_pow two_ne_zero]
    have e1 : minkowski (fourMomentum 0 (-k) + fourMomentum 0 (-p)) (fourMomentum 0 k)
        = 2 * ‖k‖ ^ 2 + ‖k‖ * ‖p‖ * (1 + z) := by
      rw [map_add, LinearMap.add_apply, minkowski_massless, minkowski_massless, norm_neg,
        norm_neg, inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq,
        real_inner_comm, hin]
      ring
    have e2 : minkowski (fourMomentum 0 (-k) + fourMomentum 0 (-p)) (fourMomentum 0 p)
        = 2 * ‖p‖ ^ 2 + ‖k‖ * ‖p‖ * (1 + z) := by
      rw [map_add, LinearMap.add_apply, minkowski_massless, minkowski_massless, norm_neg,
        norm_neg, inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq, hin]
      ring
    have e3 : minkowski (fourMomentum 0 (-k) + fourMomentum 0 (-p))
        (fourMomentum 0 (-k) + fourMomentum 0 (-p)) = 2 * (‖k‖ * ‖p‖ * (1 - z)) := by
      simp only [map_add, LinearMap.add_apply, self,
        minkowski_comm (fourMomentum 0 (-p)) (fourMomentum 0 (-k))]
      rw [minkowski_massless, norm_neg, norm_neg, inner_neg_left, inner_neg_right, neg_neg, hin]
      ring
    have e4 : minkowski (fourMomentum 0 k) (fourMomentum 0 p) = ‖k‖ * ‖p‖ * (1 - z) := by
      rw [minkowski_massless, hin]
      ring
    rw [e1, e2, e3, e4]
    simp only [hF, ← hk]
    field_simp
    ring
  rw [isCrossSection_transfer_window_iff hs ha hab hb hk hFm hFc hW]
  have hval : (∫ Q2 in a..b, F (√s / 2) (1 - 2 * Q2 / s)) / (16 * π * s ^ 2)
      = ∫ Q2 in a..b, scalarPartonRate (e ^ 2 / (4 * π)) eq s Q2 := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun Q2 hQ => ?_
    rw [uIcc_of_le hab.le] at hQ
    have hQ0 : Q2 ≠ 0 := (ha.trans_le hQ.1).ne'
    have hs4 : s = 4 * κ ^ 2 := by
      rw [hκ, div_pow, sq_sqrt hs.le]
      ring
    have := hκ0.ne'
    have := pi_ne_zero
    simp only [hF, scalarPartonRate, ← hκ, sub_sub_cancel]
    rw [hs4]
    field_simp
    ring
  rw [hval]

end PhysicsMath.ParticlePhysics.Partons
