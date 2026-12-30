module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.ElectronScattering

/-!
# The elastic scattering of an electron on a parton

An electron scatters elastically on a particle without mass and of charge `e_q` (in units of `e`)
by the exchange of one photon, at the squared centre of momentum energy `s`. With `Q²` the negative
square of the momentum transferred, the cross section into `Q² ∈ [a, b] ⊂ (0, s]` is `∫_a^b dσ` with

`dσ/dQ² = (2πα² e_q²/Q⁴) (1 + (1 - y)²)` for a parton of spin ½,
`dσ/dQ² = (4πα² e_q²/Q⁴) (1 - y)` for a parton of spin 0, `y = Q²/s`.

## Physical assumptions
The golden rule `IsCrossSection`; the free Dirac equation; the exchange of one photon (input):
for spin ½ the amplitude `(e² e_q/t) [ū(k') γ^α u(k)] [ū(P') γ_α u(P)]`, for spin 0 the amplitude
`(e² e_q/t) ū(k') (P̸ + P̸') u(k)`, `t = (k - k')²`. The mass of the electron is neglected.

The golden rule needs the amplitude also away from the conservation of the energy. There the spin 0
amplitude, as written, grows at small momenta of the final electron; the restriction to
`Q² ≥ a > 0` excludes them.

## Main definitions
- `diracPartonRate`, `scalarPartonRate`: `dσ/dQ²`
- `diracPartonSquare`, `scalarPartonSquare`: the squared amplitudes restricted to `Q² ∈ [a, b]`

## Main results
- `sum_diracPartonAmplitude`, `sum_scalarPartonAmplitude`: the sums over the spins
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

/-- `dσ/dQ²` of an electron on a parton of spin ½ and charge `eq` at the squared energy `s`. -/
noncomputable def diracPartonRate (α eq s Q2 : ℝ) : ℝ :=
  2 * π * α ^ 2 * eq ^ 2 / Q2 ^ 2 * (1 + (1 - Q2 / s) ^ 2)

/-- `dσ/dQ²` of an electron on a parton of spin 0 and charge `eq` at the squared energy `s`. -/
noncomputable def scalarPartonRate (α eq s Q2 : ℝ) : ℝ :=
  4 * π * α ^ 2 * eq ^ 2 / Q2 ^ 2 * (1 - Q2 / s)

/-! ### The sums over the spins -/

/-- **Spin ½**: `¼ ∑ |amplitude|² = 2 e⁴ e_q² (s² + u²)/t²`. The momenta are those of the electron
before and after, `k₁`, `k₃`, and of the parton before and after, `k₂`, `k₄`. -/
theorem sum_diracPartonAmplitude (h : IsGammaFamily γ) (hcard : Fintype.card m = 4) (e eq : ℝ)
    {k₁ k₂ k₃ k₄ : Momentum} {s t u : ℝ}
    (h12 : minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₂) = s / 2)
    (h34 : minkowski (fourMomentum 0 k₃) (fourMomentum 0 k₄) = s / 2)
    (h14 : minkowski (fourMomentum 0 k₁) (fourMomentum 0 k₄) = -u / 2)
    (h23 : minkowski (fourMomentum 0 k₃) (fourMomentum 0 k₂) = -u / 2)
    {u₁ u₂ u₃ u₄ : Fin 2 → m → ℂ} (h₁ : IsSpinorPair γ 0 (fourMomentum 0 k₁) u₁)
    (h₂ : IsSpinorPair γ 0 (fourMomentum 0 k₂) u₂)
    (h₃ : IsSpinorPair γ 0 (fourMomentum 0 k₃) u₃)
    (h₄ : IsSpinorPair γ 0 (fourMomentum 0 k₄) u₄) :
    4⁻¹ * ∑ a, ∑ b, ∑ c, ∑ d,
        normSq (photonAmplitude γ (e ^ 2 * eq / t) (u₃ c) (u₁ a) (u₄ d) (u₂ b))
      = 2 * e ^ 4 * eq ^ 2 * (s ^ 2 + u ^ 2) / t ^ 2 := by
  have e0 : ∀ x y z w : m → ℂ, photonAmplitude γ (e ^ 2 * eq / t) x y z w
      = exchangeAmplitude γ (e ^ 2 * eq / t) 0 y w x z := by
    intro x y z w
    simp [exchangeAmplitude, photonAmplitude]
  simp only [e0]
  rw [sum_normSq_exchangeAmplitude h hcard _ _ h₁ h₂ h₃ h₄, h12, h34, h14, h23]
  ring

/-- **The square of a current `ū' K̸ u`**, summed over both spins:
`4 (2 (K·k)(K·k') - K² (k·k'))`. -/
theorem sum_normSq_slashCurrent (h : IsGammaFamily γ) (hcard : Fintype.card m = 4)
    (K : FourVector) {k k' : Momentum} {u u' : Fin 2 → m → ℂ}
    (hu : IsSpinorPair γ 0 (fourMomentum 0 k) u)
    (hu' : IsSpinorPair γ 0 (fourMomentum 0 k') u') :
    ∑ a, ∑ c, normSq (diracBar γ (u' c) (slash γ K) (u a))
      = 4 * (2 * minkowski K (fourMomentum 0 k) * minkowski K (fourMomentum 0 k')
        - minkowski K K * minkowski (fourMomentum 0 k) (fourMomentum 0 k')) := by
  have hK : diracAdjoint γ (slash γ K) = slash γ K := by
    rw [diracAdjoint, conjTranspose_slash h, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      h.gamma_zero_mul_self, Matrix.one_mul, Matrix.mul_assoc, h.gamma_zero_mul_self,
      Matrix.mul_one]
  apply ofReal_injective
  rw [Finset.sum_comm]
  simp only [ofReal_sum, ← mul_conj]
  rw [sum_diracBar_mul_star h, hK, spinSum_massless h hcard hu, spinSum_massless h hcard hu',
    trace_four_slash h.toIsClifford hcard]
  congr 1
  rw [minkowski_comm (fourMomentum 0 k) K]
  ring

/-- **Spin 0**: the average over the spins of the electron is `-4 e⁴ e_q² s u/t²`. -/
theorem sum_scalarPartonAmplitude (h : IsGammaFamily γ) (hcard : Fintype.card m = 4) (e eq : ℝ)
    {k k' P P' : Momentum} {s t u : ℝ} (hstu : s + t + u = 0)
    (h12 : minkowski (fourMomentum 0 k) (fourMomentum 0 P) = s / 2)
    (h34 : minkowski (fourMomentum 0 k') (fourMomentum 0 P') = s / 2)
    (h14 : minkowski (fourMomentum 0 k) (fourMomentum 0 P') = -u / 2)
    (h23 : minkowski (fourMomentum 0 k') (fourMomentum 0 P) = -u / 2)
    (hPP : minkowski (fourMomentum 0 P) (fourMomentum 0 P') = -t / 2)
    (hkk : minkowski (fourMomentum 0 k) (fourMomentum 0 k') = -t / 2)
    {u₁ u₃ : Fin 2 → m → ℂ} (h₁ : IsSpinorPair γ 0 (fourMomentum 0 k) u₁)
    (h₃ : IsSpinorPair γ 0 (fourMomentum 0 k') u₃) :
    2⁻¹ * ∑ a, ∑ c, normSq ((e ^ 2 * eq / t : ℝ)
        * diracBar γ (u₃ c) (slash γ (fourMomentum 0 P + fourMomentum 0 P')) (u₁ a))
      = -4 * e ^ 4 * eq ^ 2 * (s * u) / t ^ 2 := by
  simp only [normSq_mul, normSq_ofReal, ← Finset.mul_sum]
  rw [sum_normSq_slashCurrent h hcard _ h₁ h₃]
  have self : ∀ x : Momentum, minkowski (fourMomentum 0 x) (fourMomentum 0 x) = 0 := fun x => by
    rw [minkowski_fourMomentum_self, zero_pow two_ne_zero]
  have e1 : minkowski (fourMomentum 0 P + fourMomentum 0 P') (fourMomentum 0 k)
      = (s - u) / 2 := by
    rw [map_add, LinearMap.add_apply, minkowski_comm (fourMomentum 0 P),
      minkowski_comm (fourMomentum 0 P'), h12, h14]
    ring
  have e2 : minkowski (fourMomentum 0 P + fourMomentum 0 P') (fourMomentum 0 k')
      = (s - u) / 2 := by
    rw [map_add, LinearMap.add_apply, minkowski_comm (fourMomentum 0 P),
      minkowski_comm (fourMomentum 0 P'), h23, h34]
    ring
  have e3 : minkowski (fourMomentum 0 P + fourMomentum 0 P')
      (fourMomentum 0 P + fourMomentum 0 P') = -t := by
    simp only [map_add, LinearMap.add_apply, self,
      minkowski_comm (fourMomentum 0 P') (fourMomentum 0 P), hPP]
    ring
  rw [e1, e2, e3, hkk]
  have ht : t = -(s + u) := by linear_combination hstu
  rcases eq_or_ne t 0 with h0 | h0
  · simp [h0]
  field_simp
  rw [ht]
  ring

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

/-- **The golden rule for a window of `Q²`**: if the squared amplitude is `F(|p|, cos θ)` for
`Q² = 2|k||p|(1 - cos θ) ∈ [a, b]` and zero otherwise, then
`σ = ∫_a^b F(√s/2, 1 - 2Q²/s) dQ² / (16 π s²)`. -/
theorem isCrossSection_transfer_window_iff {s σ a b : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hab : a < b) (hb : b ≤ s) {k : Momentum} (hk : ‖k‖ = √s / 2)
    {W : Momentum → Momentum → ℝ} {F : ℝ → ℝ → ℝ} (hFm : Measurable (Function.uncurry F))
    (hF : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ Iio 1))
    (hW : ∀ p : Momentum, p ≠ 0 → W p (-p) = (Icc a b).indicator
      (fun _ => F ‖p‖ (⟪k, p⟫ / (‖k‖ * ‖p‖)))
      (2 * ‖k‖ * ‖p‖ * (1 - ⟪k, p⟫ / (‖k‖ * ‖p‖)))) :
    IsCrossSection s 0 0 W σ
      ↔ σ = (∫ Q2 in a..b, F (√s / 2) (1 - 2 * Q2 / s)) / (16 * π * s ^ 2) := by
  set κ := √s / 2 with hκ
  have hκ0 : 0 < κ := div_pos (sqrt_pos.2 hs) two_pos
  have hsκ : s = 4 * κ ^ 2 := by
    rw [hκ, div_pow, sq_sqrt hs.le]
    ring
  have has : a < s := hab.trans_le hb
  set u : Momentum := ‖k‖⁻¹ • k with hu
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1 (hk ▸ hκ0))
  set g : ℝ → ℝ → ℝ := fun r z =>
    (Icc a b).indicator (fun _ => F r z / (4 * r ^ 2)) (2 * κ * r * (1 - z)) with hg
  have hgm : Measurable (Function.uncurry g) := by
    have : Function.uncurry g = {x : ℝ × ℝ | 2 * κ * x.1 * (1 - x.2) ∈ Icc a b}.indicator
        (fun x => F x.1 x.2 / (4 * x.1 ^ 2)) := by
      funext ⟨r, z⟩
      simp only [hg, Function.uncurry_apply_pair, indicator_apply, Set.mem_ofPred_eq]
    rw [this]
    refine Measurable.indicator ?_ (measurableSet_Icc.preimage (by fun_prop))
    exact hFm.div (by fun_prop)
  -- on the window the momentum is bounded from below and the angle from the forward direction
  have hmem : ∀ r z, 0 < r → z ∈ Icc (-1 : ℝ) 1 → 2 * κ * r * (1 - z) ∈ Icc a b →
      a / (4 * κ) ≤ r ∧ ∀ ρ, r ≤ ρ → z ≤ 1 - a / (2 * κ * ρ) := by
    intro r z hr hz hw
    have h1 : 1 - z ≤ 2 := by linarith [hz.1]
    have h2 : 0 ≤ 1 - z := by linarith [hz.2]
    refine ⟨?_, fun ρ hρ => ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      calc a ≤ 2 * κ * r * (1 - z) := hw.1
        _ ≤ 2 * κ * r * 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = r * (4 * κ) := by ring
    · have hρ0 : 0 < ρ := hr.trans_le hρ
      have : a / (2 * κ * ρ) ≤ 1 - z := by
        rw [div_le_iff₀ (by positivity)]
        calc a ≤ 2 * κ * r * (1 - z) := hw.1
          _ ≤ 2 * κ * ρ * (1 - z) := by gcongr
          _ = (1 - z) * (2 * κ * ρ) := by ring
      linarith
  have hbound : ∀ ρ, ∃ C, ∀ r z, 0 < r → r ≤ ρ → z ∈ Icc (-1 : ℝ) 1 → r ^ 2 * |g r z| ≤ C := by
    intro ρ
    rcases le_or_gt ρ 0 with hρ | hρ
    · exact ⟨0, fun r z hr hrρ _ => absurd (hr.trans_le (hrρ.trans hρ)) (lt_irrefl 0)⟩
    set K : Set (ℝ × ℝ) := Icc (a / (4 * κ)) ρ ×ˢ Icc (-1) (1 - a / (2 * κ * ρ))
    have hK : K ⊆ Ioi 0 ×ˢ Iio 1 := prod_mono
      (fun r hr => lt_of_lt_of_le (div_pos ha (by positivity)) hr.1)
      (fun z hz => lt_of_le_of_lt hz.2 (sub_lt_self _ (div_pos ha (by positivity))))
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).exists_bound_of_continuousOn
      (hF.mono hK)
    refine ⟨max (C / 4) 0, fun r z hr hrρ hz => ?_⟩
    simp only [hg, indicator_apply]
    split_ifs with hw
    swap
    · rw [abs_zero, mul_zero]
      exact le_max_right _ _
    have h := hmem r z hr hz hw
    have h' := hC (r, z) ⟨⟨h.1, hrρ⟩, hz.1, h.2 ρ hrρ⟩
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs] at h'
    refine le_max_of_le_left ?_
    rw [abs_div, abs_of_nonneg (show 0 ≤ 4 * r ^ 2 by positivity)]
    have : r ^ 2 * (|F r z| / (4 * r ^ 2)) = |F r z| / 4 := by
      have := hr.ne'
      field_simp
    rw [this]
    linarith
  -- the integral over the angle is that over the window
  set lo : ℝ → ℝ := fun r => max (-1) (1 - b / (2 * κ * r)) with hlo
  set hi : ℝ → ℝ := fun r => 1 - a / (2 * κ * r) with hhi
  have hlohi : ∀ r, a < 4 * κ * r → lo r ≤ hi r ∧ hi r ≤ 1 := by
    intro r hr
    have hr0 : 0 < r := pos_of_mul_pos_right (ha.trans hr) (by positivity)
    have h2 : 0 < 2 * κ * r := by positivity
    refine ⟨max_le ?_ ?_, sub_le_self _ (div_nonneg ha.le h2.le)⟩
    · have : a / (2 * κ * r) ≤ 2 := by
        rw [div_le_iff₀ h2]
        linarith
      simp only [hhi]
      linarith
    · exact sub_le_sub_left (div_le_div_of_nonneg_right hab.le h2.le) 1
  have hint : ∀ r, a < 4 * κ * r →
      r ^ 2 * ∫ z in (-1 : ℝ)..1, g r z = (∫ z in lo r..hi r, F r z) / 4 := by
    intro r hr
    have hr0 : 0 < r := pos_of_mul_pos_right (ha.trans hr) (by positivity)
    have h2 : 0 < 2 * κ * r := by positivity
    obtain ⟨h1, h1'⟩ := hlohi r hr
    have hset : ∀ z, 2 * κ * r * (1 - z) ∈ Icc a b
        ↔ z ∈ Icc (1 - b / (2 * κ * r)) (hi r) := by
      intro z
      simp only [hhi, mem_Icc]
      rw [sub_le_comm, le_sub_comm, div_le_iff₀' h2, le_div_iff₀' h2, and_comm]
    have hg' : g r = (Icc (1 - b / (2 * κ * r)) (hi r)).indicator
        (fun z => F r z / (4 * r ^ 2)) := by
      funext z
      simp only [hg, indicator_apply, hset]
    have hinter : Icc (-1 : ℝ) 1 ∩ Icc (1 - b / (2 * κ * r)) (hi r) = Icc (lo r) (hi r) := by
      rw [Icc_inter_Icc]
      exact congrArg₂ Icc rfl (min_eq_right h1')
    rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le h1,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, hg',
      setIntegral_indicator measurableSet_Icc, hinter, integral_div]
    have := hr0.ne'
    field_simp
  have haκ : a < 4 * κ * κ := by
    refine has.trans_eq ?_
    rw [hsκ]
    ring
  have hcont : ContinuousAt (fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, g r z) κ := by
    set z0 : ℝ := 1 - a / (4 * κ * κ) with hz0
    have hz01 : z0 < 1 := sub_lt_self _ (div_pos ha (by positivity))
    set G : ℝ → ℝ → ℝ := fun r z => F (max r (κ / 2)) (min z z0) with hG
    have hGc : Continuous (Function.uncurry G) := by
      have : Function.uncurry G = Function.uncurry F ∘ fun x => (max x.1 (κ / 2), min x.2 z0) := rfl
      rw [this]
      refine hF.comp_continuous (by fun_prop) fun x => ?_
      exact ⟨lt_of_lt_of_le (half_pos hκ0) (le_max_right _ _),
        lt_of_le_of_lt (min_le_right _ _) hz01⟩
    have hloc : ContinuousAt lo κ ∧ ContinuousAt hi κ := by
      have h0 : 2 * κ * κ ≠ 0 := by positivity
      constructor
      · exact continuousAt_const.max (continuousAt_const.sub
          (continuousAt_const.div (by fun_prop) h0))
      · exact continuousAt_const.sub (continuousAt_const.div (by fun_prop) h0)
    have hprim : Continuous fun x : ℝ × ℝ => ∫ z in (0 : ℝ)..x.2, G x.1 z :=
      intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) hGc
    have h1 : ContinuousAt (fun r => ((∫ z in (0 : ℝ)..hi r, G r z)
        - ∫ z in (0 : ℝ)..lo r, G r z) / 4) κ :=
      ((hprim.continuousAt.comp (continuousAt_id.prodMk hloc.2)).sub
        (hprim.continuousAt.comp (continuousAt_id.prodMk hloc.1))).div_const 4
    refine h1.congr ?_
    have hev : ∀ᶠ r in 𝓝 κ, κ / 2 < r ∧ r < 2 * κ ∧ a < 4 * κ * r := by
      refine (eventually_gt_nhds (half_lt_self hκ0)).and
        ((eventually_lt_nhds (by linarith)).and ?_)
      exact (continuous_const.mul continuous_id).continuousAt.eventually (eventually_gt_nhds haκ)
    filter_upwards [hev] with r ⟨hr1, hr2, hr3⟩
    have hr0 : 0 < r := (half_pos hκ0).trans hr1
    have hGc' : Continuous (G r) := hGc.comp (by fun_prop : Continuous fun z : ℝ => (r, z))
    rw [hint r hr3, intervalIntegral.integral_interval_sub_left (hGc'.intervalIntegrable _ _)
      (hGc'.intervalIntegrable _ _)]
    congr 1
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le (hlohi r hr3).1] at hz
    have hhiz : hi r ≤ z0 := by
      refine sub_le_sub_left (div_le_div_of_nonneg_left ha.le (by positivity) ?_) 1
      calc 2 * κ * r ≤ 2 * κ * (2 * κ) := by gcongr
        _ = 4 * κ * κ := by ring
    simp only [hG, max_eq_left hr1.le, min_eq_left (hz.2.trans hhiz)]
  have hd : ∀ p : Momentum, p ≠ 0 → W p (-p) / (4 * ‖p‖ * ‖p‖) = g ‖p‖ (⟪u, p⟫ / ‖p‖) := by
    intro p hp
    have hc : ⟪u, p⟫ / ‖p‖ = ⟪k, p⟫ / (‖k‖ * ‖p‖) := by
      rw [hu, real_inner_smul_left]
      ring
    rw [hW p hp, hc]
    simp only [hg, indicator_apply, ← hk]
    split_ifs
    · ring
    · rw [zero_div]
  rw [isCrossSection_massless_angle_iff hs hu1 (g := g) hgm hbound hd hcont]
  have hval : (∫ z in (-1 : ℝ)..1, g κ z) / (32 * π)
      = (∫ Q2 in a..b, F κ (1 - 2 * Q2 / s)) / (16 * π * s ^ 2) := by
    have h1 := hint κ haκ
    have hloκ : lo κ = 1 - 2 * b / s := by
      have e : b / (2 * κ * κ) = 2 * b / s := by
        rw [hsκ]
        field_simp
        ring
      have : 2 * b / s ≤ 2 := by
        rw [div_le_iff₀ hs]
        linarith
      simp only [hlo, e]
      exact max_eq_right (by linarith)
    have hhiκ : hi κ = 1 - 2 * a / s := by
      simp only [hhi]
      rw [hsκ]
      field_simp
      ring
    have hsub : ∫ Q2 in a..b, F κ (1 - 2 * Q2 / s)
        = s / 2 * ∫ z in (1 - 2 * b / s)..(1 - 2 * a / s), F κ z := by
      have e : ∀ Q2 : ℝ, 1 - 2 * Q2 / s = 1 - (2 / s) * Q2 := fun Q2 => by ring
      simp only [e]
      rw [intervalIntegral.integral_comp_sub_mul (F κ) (div_ne_zero two_ne_zero hs.ne'),
        smul_eq_mul, inv_div]
    rw [hsub, ← hloκ, ← hhiκ]
    have e2 : ∫ z in (-1 : ℝ)..1, g κ z = (∫ z in lo κ..hi κ, F κ z) / s := by
      have hs4 : s / 4 = κ ^ 2 := by
        rw [hsκ]
        ring
      have h3 : (s / 4) * ∫ z in (-1 : ℝ)..1, g κ z = (∫ z in lo κ..hi κ, F κ z) / 4 := by
        rw [hs4]
        exact h1
      have := hs.ne'
      field_simp
      field_simp at h3
      linear_combination h3
    rw [e2]
    have := hs.ne'
    field_simp
    ring
  rw [hval]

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
