module

public import PhysicsMath.Mathematics.WindowIntegrals
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.ComptonFrame
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.ComptonShift
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.GoldenRuleFrames

/-!
# The distribution of Klein and Nishina

The golden rule in the centre of momentum frame, applied to Compton scattering, gives the part of
the cross section with the cosine of the angle of the photon **in the rest frame of the electron**
in `[c₁, c₂]`:

`(π α²/m²) ∫_{c₁}^{c₂} r² (r + 1/r - sin² θ) d(cos θ)`, `r = ω'/ω = 1/(1 + (ω/m)(1 - cos θ))`.

Here `ω` is the energy of the incoming photon in that frame, so that `s = m² + 2mω`. The angle is
given by the invariants, `comptonCos m (p·k) (p·k')`. The final states are restricted to
`cos θ ∈ [c₁, c₂] ⊆ [-1, 1]`, also for the total cross section (`[c₁, c₂] = [-1, 1]`): the
golden rule needs the states of every total energy, and off the energy shell the propagator
`1/(p·k')` is not integrable at `k' = 0`. The restriction excludes this region and changes nothing
on the energy shell, where `cos θ` lies in `[-1, 1]`.

## Physical assumptions
The golden rule (`Postulates.lean`), the free Dirac equation and the amplitude `comptonAmplitude`,
an input.

## Main definitions
- `comptonSquareOn`

## Main results
- `isCrossSection_compton_iff`: **the distribution of Klein and Nishina**

## References
- O. Klein, Y. Nishina, *Über die Streuung von Strahlung durch freie Elektronen nach der neuen
  relativistischen Quantendynamik von Dirac*, Z. Phys. **52**, 853 (1929)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §5.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open Matrix Complex MeasureTheory Filter Set Metric Real PhysicsMath.Mathematics
  PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
open scoped Topology RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The squared amplitude of Compton scattering in the centre of momentum frame, restricted to the
final states with `comptonCos` in `S`: the incoming photon has the momentum `k` and the electron
`-k` (spinors `u`), the final photon has `p` and the electron `q` (spinors `u' q`). -/
noncomputable def comptonSquareOn (m e : ℝ) (S : Set ℝ) [DecidablePred (· ∈ S)]
    (γ : Fin 4 → Matrix n n ℂ) (k : Momentum) (u : Fin 2 → n → ℂ)
    (u' : Momentum → Fin 2 → n → ℂ) (p q : Momentum) : ℝ :=
  if comptonCos m (minkowski (fourMomentum m (-k)) (fourMomentum 0 k))
      (minkowski (fourMomentum m (-k)) (fourMomentum 0 p)) ∈ S then
    comptonSquare γ e m (fourMomentum m (-k)) (fourMomentum 0 k) (fourMomentum 0 p) (u' q) u
  else 0

/-- **The distribution of Klein and Nishina**: for the energy `ω` of the photon in the rest frame
of the electron, `s = m² + 2mω`, the part of the cross section with
`c₁ ≤ cos θ ≤ c₂` in that frame is
`(π α²/m²) ∫_{c₁}^{c₂} r² (r + 1/r - sin² θ) d(cos θ)`, `α = e²/(4π)`. -/
theorem isCrossSection_compton_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (e : ℝ) {m ω c₁ c₂ σ : ℝ} (hm : 0 < m) (hω : 0 < ω) (h1 : -1 ≤ c₁) (h12 : c₁ ≤ c₂)
    (h2 : c₂ ≤ 1) {k : Momentum} (hk : ‖k‖ = m * ω / √(m ^ 2 + 2 * m * ω))
    {u : Fin 2 → n → ℂ} (hu : IsSpinorPair γ m (fourMomentum m (-k)) u)
    {u' : Momentum → Fin 2 → n → ℂ}
    (hu' : ∀ q, IsSpinorPair γ m (fourMomentum m q) (u' q)) :
    IsCrossSectionCM (m ^ 2 + 2 * m * ω) m 0 0 m
        (comptonSquareOn m e (Icc c₁ c₂) γ k u u') σ
      ↔ σ = π * (e ^ 2 / (4 * π)) ^ 2 / m ^ 2
          * ∫ c in c₁..c₂, kleinNishinaIntegrand (ω / m) c := by
  obtain ⟨s, hs⟩ : ∃ s, s = m ^ 2 + 2 * m * ω := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = m * ω := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x / √s := ⟨_, rfl⟩
  rw [← hs]
  rw [← hx, ← hs, ← hq] at hk
  have hx0 : 0 < x := hx ▸ mul_pos hm hω
  have hsx : s = m ^ 2 + 2 * x := by rw [hs, hx]; ring
  have hs0 : 0 < s := by
    rw [hsx]
    positivity
  have hrt : 0 < √s := sqrt_pos.2 hs0
  have hsq : (√s) ^ 2 = s := sq_sqrt hs0.le
  have hq0 : 0 < q := hq ▸ div_pos hx0 hrt
  obtain ⟨E, hE⟩ : ∃ E, E = shellEnergy m q := ⟨_, rfl⟩
  have hE0' : 0 < E := hE ▸ shellEnergy_pos m hq0
  have hm' : m ≠ 0 := hm.ne'
  -- the energy of the electron in the centre of momentum frame
  have hEval : E = (s + m ^ 2) / (2 * √s) := by
    have h3 : q ^ 2 + m ^ 2 = ((s + m ^ 2) / (2 * √s)) ^ 2 := by
      rw [hq, div_pow, div_pow, mul_pow, hsq]
      have := hs0.ne'
      field_simp
      linear_combination (-(s - m ^ 2 + 2 * x)) * hsx
    rw [hE, shellEnergy, h3, sqrt_sq (by positivity)]
  have hEq : E + q = √s := by
    rw [hEval, hq]
    field_simp
    linear_combination (-1 : ℝ) * hsx - 2 * hsq
  have hqE : q * (E + q) = x := by
    rw [hEq, hq, div_mul_cancel₀ _ hrt.ne']
  have hEm : m < E := by
    have h3 : m ^ 2 < E ^ 2 := by
      rw [hE, shellEnergy_sq]
      exact lt_add_of_pos_left _ (pow_pos hq0 2)
    exact (pow_lt_pow_iff_left₀ hm.le hE0'.le two_ne_zero).1 h3
  have hEq0 : q < E := by
    have h3 : q ^ 2 < E ^ 2 := by
      rw [hE, shellEnergy_sq]
      exact lt_add_of_pos_right _ (pow_pos hm 2)
    exact (pow_lt_pow_iff_left₀ hq0.le hE0'.le two_ne_zero).1 h3
  -- the range of `y = p·k'`
  set Y : ℝ → ℝ := comptonY m x with hY
  have hY0 : ∀ c, c ≤ 1 → 0 < Y c := fun c hc => comptonY_pos hm hx0 hc
  have hYmono : ∀ a b, a ≤ b → b ≤ 1 → Y a ≤ Y b := fun a b hab hb =>
    comptonY_mono hm hx0 hab hb
  have hYx : Y 1 = x := by simp [hY, comptonY]
  have hYm : Y (-1) = q * (E - q) := by
    have h3 : (E - q) * (E + q) = m ^ 2 := by
      have : E ^ 2 = q ^ 2 + m ^ 2 := by rw [hE, shellEnergy_sq]
      linear_combination this
    have h4 : 0 < E - q := sub_pos.2 hEq0
    have h5 : 0 < E + q := by positivity
    have h6 : (E - q) + 2 * q = E + q := by ring
    simp only [hY, comptonY]
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← hqE, ← h3]
    have := hq0.ne'
    have := h4.ne'
    have := h5.ne'
    field_simp
    linear_combination h6
  have hy₀0 : 0 < Y (-1) := hY0 _ (by norm_num)
  -- the four-momenta of the initial state
  set a := fourMomentum m (-k) with ha
  set b := fourMomentum 0 k with hb
  have haa : minkowski a a = m ^ 2 := minkowski_fourMomentum_self _ _
  have hbb : minkowski b b = 0 := by
    rw [hb, minkowski_fourMomentum_self, zero_pow two_ne_zero]
  have hkq : ‖k‖ = q := by rw [hk, hq]
  have hEk : particleEnergy m (-k) = E := by rw [particleEnergy, norm_neg, hkq, hE]
  have hab : minkowski a b = x := by
    rw [ha, hb, minkowski_fourMomentum, hEk, particleEnergy_massless, inner_neg_left,
      real_inner_self_eq_norm_sq,
      hkq, ← hqE]
    ring
  set w : Momentum := q⁻¹ • k with hw
  have hw1 : ‖w‖ = 1 := by
    rw [hw, norm_smul, hkq, norm_inv, Real.norm_of_nonneg hq0.le, inv_mul_cancel₀ hq0.ne']
  -- the density as a function of the radius and of the angle
  set r₀ : ℝ := Y (-1) / (E + q) with hr₀
  set r₁ : ℝ := x / (E - q) with hr₁
  have hr₀0 : 0 < r₀ := div_pos hy₀0 (by positivity)
  set f : ℝ → ℝ → ℝ := comptonDensity e m x q E r₀ with hf
  set z₁ : ℝ → ℝ := fun r => (Y c₁ / r - E) / q with hz₁
  set z₂ : ℝ → ℝ := fun r => (Y c₂ / r - E) / q with hz₂
  set g : ℝ → ℝ → ℝ := fun r z => if z₁ r ≤ z ∧ z ≤ z₂ r then f r z else 0 with hg
  have hfc : Continuous (Function.uncurry f) := continuous_comptonDensity hm hx0 hr₀0
  -- on the support, `r₀ ≤ r ≤ r₁`
  have hsupp : ∀ r z, 0 < r → z ∈ Icc (-1 : ℝ) 1 → z₁ r ≤ z → z ≤ z₂ r →
      r ∈ Icc r₀ r₁ ∧ Y (-1) ≤ r * (E + q * z) := by
    intro r z hr hz hl hu
    have hl' : Y c₁ ≤ r * (E + q * z) := by
      rw [hz₁] at hl
      simp only [div_le_iff₀ hq0, sub_le_iff_le_add, div_le_iff₀ hr] at hl
      linarith
    have hu' : r * (E + q * z) ≤ Y c₂ := by
      rw [hz₂] at hu
      simp only [le_div_iff₀ hq0, le_sub_iff_add_le, le_div_iff₀ hr] at hu
      linarith
    have hyl : Y (-1) ≤ r * (E + q * z) := (hYmono _ _ h1 (h12.trans h2)).trans hl'
    refine ⟨⟨?_, ?_⟩, hyl⟩
    · rw [hr₀, div_le_iff₀ (by positivity)]
      refine hyl.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hr.le)
      exact mul_le_of_le_one_right hq0.le hz.2
    · rw [hr₁, le_div_iff₀ (sub_pos.2 hEq0)]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hr.le) (hu'.trans (hYx ▸ hYmono _ _ h2 le_rfl))
      have := mul_le_mul_of_nonneg_left hz.1 hq0.le
      linarith
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := r₀) (b := r₁)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) |>.exists_bound_of_continuousOn
    (f := fun v : ℝ × ℝ => v.1 ^ 2 * f v.1 v.2)
    (((continuous_fst.pow 2).mul hfc).continuousOn)
  have hgm : Measurable (Function.uncurry g) := by
    refine Measurable.ite ?_ hfc.measurable measurable_const
    have m1 : Measurable fun v : ℝ × ℝ => z₁ v.1 :=
      ((measurable_const.div measurable_fst).sub_const _).div_const _
    have m2 : Measurable fun v : ℝ × ℝ => z₂ v.1 :=
      ((measurable_const.div measurable_fst).sub_const _).div_const _
    exact (measurableSet_le m1 measurable_snd).inter (measurableSet_le measurable_snd m2)
  have hgC : ∀ r z, 0 < r → z ∈ Icc (-1 : ℝ) 1 → r ^ 2 * |g r z| ≤ max C 0 := by
    intro r z hr hz
    simp only [hg]
    split_ifs with hc
    · have h3 := hC (r, z) ⟨(hsupp r z hr hz hc.1 hc.2).1, hz⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)] at h3
      exact h3.trans (le_max_left _ _)
    · rw [abs_zero, mul_zero]
      exact le_max_right _ _
  -- the density is this function
  have hd : ∀ p : Momentum, p ≠ 0 →
      comptonSquareOn m e (Icc c₁ c₂) γ k u u' p (-p)
        / (4 * particleEnergy 0 p * particleEnergy m (-p)) = g ‖p‖ (⟪w, p⟫ / ‖p‖) := by
    intro p hp
    set r := ‖p‖ with hr
    set z := ⟪w, p⟫ / r with hz
    have hr0 : 0 < r := norm_pos_iff.2 hp
    have hzm : z ∈ Icc (-1 : ℝ) 1 := by
      have h3 := abs_real_inner_le_norm w p
      rw [hw1, one_mul, ← hr] at h3
      rw [mem_Icc, ← abs_le, hz, abs_div, abs_of_pos hr0, div_le_one hr0]
      exact h3
    have hkp : ⟪k, p⟫ = q * r * z := by
      rw [hz, hw, real_inner_smul_left]
      have := hq0.ne'
      have := hr0.ne'
      field_simp
    set c := fourMomentum 0 p with hc
    set d := fourMomentum m (-p) with hd
    have hEp : particleEnergy m (-p) = shellEnergy m r := by
      rw [particleEnergy, norm_neg]
    have hac : minkowski a c = r * (E + q * z) := by
      rw [ha, hc, minkowski_fourMomentum, hEk, particleEnergy_massless, inner_neg_left, hkp, ← hr]
      ring
    have hbc : minkowski b c = q * r * (1 - z) := by
      rw [hb, hc, minkowski_fourMomentum, particleEnergy_massless, particleEnergy_massless, hkp,
        hkq, ← hr]
      ring
    have had : minkowski a d = E * shellEnergy m r - q * r * z := by
      rw [ha, hd, minkowski_fourMomentum, hEk, hEp, inner_neg_neg, hkp]
    have hbd : minkowski b d = q * shellEnergy m r + q * r * z := by
      rw [hb, hd, minkowski_fourMomentum, particleEnergy_massless, hEp, inner_neg_right, hkp, hkq,
        sub_neg_eq_add]
    have hcd : minkowski c d = r * shellEnergy m r + r ^ 2 := by
      rw [hc, hd, minkowski_fourMomentum, particleEnergy_massless, hEp, inner_neg_right,
        real_inner_self_eq_norm_sq, sub_neg_eq_add, ← hr]
    have hy : 0 < r * (E + q * z) := by
      refine mul_pos hr0 ?_
      have := mul_le_mul_of_nonneg_left hzm.1 hq0.le
      linarith
    have hcos : comptonCos m x (r * (E + q * z)) ∈ Icc c₁ c₂ ↔ z₁ r ≤ z ∧ z ≤ z₂ r := by
      have key : ∀ c', c' ≤ 1 →
          (c' ≤ comptonCos m x (r * (E + q * z)) ↔ Y c' ≤ r * (E + q * z)) ∧
          (comptonCos m x (r * (E + q * z)) ≤ c' ↔ r * (E + q * z) ≤ Y c') := by
        intro c' hc'
        have e1 : comptonCos m x (r * (E + q * z)) - c'
            = m ^ 2 * (1 / Y c' - 1 / (r * (E + q * z))) := by
          simp only [comptonCos, hY, comptonY, one_div, inv_inv]
          field_simp
          ring
        have m2 : (0 : ℝ) < m ^ 2 := pow_pos hm 2
        constructor
        · rw [← sub_nonneg, e1, mul_nonneg_iff_of_pos_left m2, sub_nonneg,
            one_div_le_one_div hy (hY0 c' hc')]
        · rw [← sub_nonpos, e1, ← neg_nonneg, ← mul_neg, mul_nonneg_iff_of_pos_left m2,
            neg_nonneg, sub_nonpos, one_div_le_one_div (hY0 c' hc') hy]
      rw [mem_Icc, (key c₁ (h12.trans h2)).1, (key c₂ h2).2, hz₁, hz₂]
      simp only [div_le_iff₀ hq0, le_div_iff₀ hq0, sub_le_iff_le_add, le_sub_iff_add_le,
        div_le_iff₀ hr0, le_div_iff₀ hr0]
      constructor <;> intro ⟨u1, u2⟩ <;> constructor <;> linarith
    rw [comptonSquareOn, ← ha, ← hb, ← hc, hab, hac, particleEnergy_massless, hEp, ← hr]
    simp only [hg, ← hcos]
    split_ifs with hcS
    · obtain ⟨hz1, hz2⟩ := hcos.1 hcS
      obtain ⟨hrm, hyl⟩ := hsupp r z hr0 hzm hz1 hz2
      have hcc : minkowski c c = 0 := by
        rw [hc, minkowski_fourMomentum_self, zero_pow two_ne_zero]
      have h3 := spinSum_fourMomentum h hcard (by rfl) hu
      have h4 := spinSum_fourMomentum h hcard (by rfl) (hu' (-p))
      rw [comptonSquare_eq_poly h hcard haa hbb hcc h3 h4, hab, hac, hbc, had, hbd, hcd]
      simp only [hf, comptonDensity, ← hY, max_eq_left hyl, max_eq_left hrm.1]
    · rw [zero_div]
  -- the values on the energy shell
  have hR : HasDerivAt (fun x => (x ^ 2 - m ^ 2) / (2 * x)) (E / √s) (√s) := by
    have h3 := ((hasDerivAt_pow 2 (√s)).sub_const (m ^ 2)).div ((hasDerivAt_id (√s)).const_mul 2)
      (by simpa using hrt.ne')
    refine h3.congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, mul_one]
    rw [show 2 - 1 = 1 from rfl, hEval, pow_one, hsq]
    have := hrt.ne'
    field_simp
    rw [hsq]
    ring
  have hRs : ((√s) ^ 2 - m ^ 2) / (2 * √s) = q := by
    rw [hsq, hq, hsx]
    ring
  set ζ : ℝ → ℝ := fun c => (Y c / q - E) / q with hζ
  have hζ1 : ζ (-1) = -1 := by
    have h3 : Y (-1) / q = E - q := by
      rw [hYm, mul_div_cancel_left₀ _ hq0.ne']
    simp only [hζ, h3]
    have := hq0.ne'
    field_simp
    ring
  have hζ2 : ζ 1 = 1 := by
    have h3 : Y 1 / q = E + q := by
      rw [hYx, ← hqE, mul_div_cancel_left₀ _ hq0.ne']
    simp only [hζ, h3]
    have := hq0.ne'
    field_simp
    ring
  have hζmono : ∀ a b, a ≤ b → b ≤ 1 → ζ a ≤ ζ b := fun a b hab' hb =>
    div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right
      (hYmono a b hab' hb) hq0.le) _) hq0.le
  have hζmem : ∀ c ∈ Icc (-1 : ℝ) 1, ζ c ∈ Icc (-1 : ℝ) 1 := fun c hc =>
    ⟨hζ1.ge.trans (hζmono _ _ hc.1 hc.2), (hζmono _ _ hc.2 le_rfl).trans hζ2.le⟩
  -- the angular integral near the energy shell
  have hz12 : ∀ r, 0 < r → z₁ r ≤ z₂ r := fun r hr => by
    simp only [hz₁, hz₂]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right
      (hYmono _ _ h12 h2) hr.le) _) hq0.le
  have hzq₁ : z₁ q = ζ c₁ := by simp only [hz₁, hζ]
  have hzq₂ : z₂ q = ζ c₂ := by simp only [hz₂, hζ]
  have hinner : ∫ z in (-1 : ℝ)..1, g q z = ∫ z in ζ c₁..ζ c₂, f q z := by
    have h3 := integral_window_eq (f q) (hz12 q hq0)
    rw [hzq₁, hzq₂, clampUnit_of_mem (hζmem _ ⟨h1, h12.trans h2⟩),
      clampUnit_of_mem (hζmem _ ⟨h1.trans h12, h2⟩)] at h3
    simp only [hg, hzq₁, hzq₂]
    exact h3
  have hG : ContinuousAt (fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, g r z) q := by
    have hz₁c : ContinuousAt z₁ q := by
      rw [hz₁]
      exact ((continuousAt_const.div continuousAt_id hq0.ne').sub continuousAt_const).div_const _
    have hz₂c : ContinuousAt z₂ q := by
      rw [hz₂]
      exact ((continuousAt_const.div continuousAt_id hq0.ne').sub continuousAt_const).div_const _
    simp only [hg]
    refine (continuousAt_id.pow 2).mul (continuousAt_integral_window hfc hz₁c hz₂c ?_)
    filter_upwards [eventually_gt_nhds hq0] with r hr
    exact hz12 r hr
  -- the states below the energy `E`
  have hstates : ∀ᶠ E' in 𝓝 (√s), {p : Momentum | particleEnergy 0 p + particleEnergy m (-p) ≤ E'}
      = closedBall 0 ((E' ^ 2 - m ^ 2) / (2 * E')) := by
    have hms : m < √s := by
      refine (pow_lt_pow_iff_left₀ hm.le hrt.le two_ne_zero).1 ?_
      rw [hsq, hsx]
      linarith
    filter_upwards [eventually_gt_nhds hms] with E' hE'
    have hE'0 : 0 < E' := hm.trans hE'
    ext p
    rw [mem_ofPred_eq, mem_closedBall_zero_iff, particleEnergy_massless, particleEnergy_neg,
      particleEnergy,
      shellEnergy, ← le_sub_iff_add_le', le_div_iff₀ (mul_pos two_pos hE'0)]
    have hr := norm_nonneg p
    constructor
    · intro h3
      have h4 := (sqrt_le_iff.1 h3).2
      nlinarith
    · intro h3
      refine sqrt_le_iff.2 ⟨?_, by nlinarith⟩
      nlinarith [sq_nonneg m, sq_nonneg (E' - ‖p‖)]
  have hball : ∀ E' : ℝ, ∃ r, {p : Momentum | particleEnergy 0 p + particleEnergy m (-p) ≤ E'}
      ⊆ closedBall 0 r := fun E' => ⟨E', fun p hp => by
    rw [mem_closedBall_zero_iff]
    exact (le_add_of_le_of_nonneg (norm_le_particleEnergy _ _)
      (particleEnergy_nonneg _ _)).trans hp⟩
  have hrule := isGoldenRate_two_body_angle (F := 4 * √(((s - m ^ 2 - 0 ^ 2) / 2) ^ 2
      - m ^ 2 * 0 ^ 2)) (E₀ := √s) (R := fun x => (x ^ 2 - m ^ 2) / (2 * x))
    (total := fun p : Momentum => particleEnergy 0 p + particleEnergy m (-p))
    (density := fun p => comptonSquareOn m e (Icc c₁ c₂) γ k u u' p (-p)
      / (4 * particleEnergy 0 p * particleEnergy m (-p)))
    (g := g) (u := w) hw1 hgm (fun _ => ⟨_, fun r z h0 _ hz => hgC r z h0 hz⟩) hd
    (by rw [hRs]; exact hG) hR (by rw [hRs]; exact hq0)
    hstates hball
  -- the integral on the energy shell
  have hrq : r₀ ≤ q := by
    rw [hr₀, div_le_iff₀ (by positivity), hqE, ← hYx]
    exact hYmono _ _ (by norm_num) le_rfl
  have hshellint : (∫ z in (-1 : ℝ)..1, g q z)
      = e ^ 4 * x ^ 2 / (2 * q ^ 3 * E * m ^ 2)
        * ∫ c in c₁..c₂, kleinNishinaIntegrand (ω / m) c := by
    rw [hinner]
    exact comptonDensity_integral hm hω hx h1 h12 h2 hq0 hE hqE hrq
  have hval : (4 * √(((s - m ^ 2 - 0 ^ 2) / 2) ^ 2 - m ^ 2 * 0 ^ 2))⁻¹ * ((2 * π) ^ 2)⁻¹
        * (2 * π * ((((√s) ^ 2 - m ^ 2) / (2 * √s)) ^ 2
          * (∫ z in (-1 : ℝ)..1, g (((√s) ^ 2 - m ^ 2) / (2 * √s)) z) * (E / √s)))
      = π * (e ^ 2 / (4 * π)) ^ 2 / m ^ 2
          * ∫ c in c₁..c₂, kleinNishinaIntegrand (ω / m) c := by
    have hF : 4 * √(((s - m ^ 2 - 0 ^ 2) / 2) ^ 2 - m ^ 2 * 0 ^ 2) = 4 * x := by
      have h3 : ((s - m ^ 2 - 0 ^ 2) / 2) ^ 2 - m ^ 2 * 0 ^ 2 = x ^ 2 := by
        rw [hsx]
        ring
      rw [h3, sqrt_sq hx0.le]
    rw [hF, hRs, hshellint]
    have hqs : q * √s = x := by rw [hq, div_mul_cancel₀ _ hrt.ne']
    have hE' : E ≠ 0 := (hm.trans hEm).ne'
    have := pi_ne_zero
    have := hm.ne'
    have := hx0.ne'
    have := hq0.ne'
    have := hrt.ne'
    rw [← hqs]
    field_simp
    ring
  rw [hval] at hrule
  exact ⟨fun h3 => h3.hasDerivAt.unique hrule.hasDerivAt, fun h3 => h3 ▸ hrule⟩

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
